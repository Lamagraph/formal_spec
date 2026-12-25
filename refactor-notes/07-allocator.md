# 07 — Allocator Module (abstract interface)

The **allocator** manages free cells over a virtual address range. This file
records the design decisions locked in the 2026-12-03 design discussion.

> **Source-of-truth note.** The *formal specification* — the `AllocatorSig`
> module type and its laws — lives in the `.v` source (rocqdoc is the spec, per
> the project's "the code is the specification" principle). This file holds the
> **decisions and rationale only**; where it sketches the interface, that sketch
> is informal and the `.v` is authoritative.

## Decisions locked

- **DECIDE-13 (state ownership) — LOCKED.** Modules own their state. The
  allocator owns the allocation metadata (`AllocState`); the data regions are
  shared (the reducer reads them, the allocator writes them via the
  `SpliceDesc`). This is the **data / allocator-metadata split**.
- **DECIDE-15 (granularity) — LOCKED.** One **block-allocator** for the
  block-allocated regions (IN, wires, types); the region is a *parameter*
  (`RegionCfg`), not a separate module. The active-pairs region is a separate,
  simpler **stack** abstraction (not a block-allocator) — deferred.
- **DECIDE-17 (two-port clocked machine over `t`, no separate machine state) —
  LOCKED.** The allocator's machine is a **Mealy** transition (A1: pure
  `(state, input) → (next-state, output)`) over the allocation metadata `t` —
  the state the allocator **already owns** (P4 locality). There is **no
  separate machine state** and **no `init`-into-state**: the two request ports
  *are* the per-cycle inputs. Two ports: the **alloc port** (input `option nat`
  = a requested size, `None` = no request; output `option AllocRes` = a
  response) and the **free port** (input `option (nat * nat)` = a `(base,
  size)`, `None` = no request; output `bool` = an ack, **no response value**).
  The **response asymmetry** (allocation requires a response, free does not) is
  carried by the two output windows.
- **DECIDE-18 (local progress law, per-request, uniformly bounded) — LOCKED.**
  Two progress laws, one per port (`progress_alloc`, `progress_free`): from any
  state with a request presented on the port, the request is **handled**
  (response produced / acked) within `cycle_bound` cycles. The laws are
  **local** — over the allocator's own `t` + ports, **no** net/memory/global
  state in the contract (mirrors DECIDE-R7). Because the state is `t` (not a
  state carrying the in-flight request), the laws are predicates on `(t,
  ports)`, not pure state predicates as in the reducer — the direct
  consequence of "no machine state" + "two-port", exactly what A1 (Mealy)
  prescribes. The laws assume the **held-request handshake**: the request is
  held on the port across the `n` cycles; the implementation guarantees it is
  handled (and not double-processed) within the bound.
- **DECIDE-19 (shared `ClockCfg` + `iter`; loss of Stdlib-only) — LOCKED.**
  `ClockCfg` (the clock-domain module-type wrapper) relocates from `Reducer.v`
  to `ClockDomain.v`, and `iter` (the n-fold iteration helper) relocates from
  `Reducer.v` to `Util.v` — shared with the reducer rather than duplicated
  (single source of truth). `AllocatorSig` gains the `ClockCfg` clock-domain
  parameter; the module is **no longer Stdlib-only**.

## The abstract interface

The allocator is an **abstract module type** (`AllocatorSig`), not a concrete
implementation. The goal is *one interface, swappable internals*: the machine
is a **functor** over `AllocatorSig`, and different implementations (e.g. a
bitmap-based first-fit for wires, a best-fit pool for IN) plug in without
changing the machine. **Policy, coalescing, and state layout are
implementation details** — they are how an implementation discharges the
contract, not part of it. (This is what keeps the interface swappable.)

As of #49 (DECIDE-17/18), the interface is a **clocked two-port machine** over
the opaque state `t` — the pure core is kept, the machine is added (the same
direction as the reducer extension, #47 / DECIDE-R8).

Informal sketch (the `.v` is authoritative):

```
RegionCfg := { lo; hi : nat;  cell_bits : nat }   (* virtual range [lo,hi) + layout *)

(* ClockCfg packages the clock domain (DECIDE-19, A4): a bare ClockDomain
   record cannot be a module-type parameter (module-type parameters must be
   module types), so it is wrapped in ClockCfg — shared with the reducer
   (relocated to ClockDomain.v). Every inhabitant is clock-parametrized by
   clk.dom. *)
Module Type ClockCfg.
  dom : ClockDomain
End ClockCfg.

Module Type AllocatorSig (clk : ClockCfg) (cfg : RegionCfg).
  (* pure core — unchanged *)
  Parameter t : Type.
  Parameter is_free : t -> nat -> bool.
  Parameter init : t.
  Parameter alloc : t -> nat -> t * AllocRes.
  Parameter free  : t -> nat -> nat -> t.
  (* the six laws: alloc_from_free / alloc_now_live / free_restores /
     no_overlap / conserve / adequate — unchanged *)

  (* machine — added (DECIDE-17/18) *)
  Parameter step : t -> option nat -> option (nat * nat) -> t.
  Parameter alloc_out : t -> option nat -> option (nat * nat) -> option AllocRes.
  Parameter free_out  : t -> option nat -> option (nat * nat) -> bool.
  Parameter cycle_bound : t -> option nat -> option (nat * nat) -> nat.
  Parameter progress_alloc : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
    ar <> None -> exists n, n <= cycle_bound s ar fr /\
      alloc_out (iter (fun s' => step s' ar fr) n s) ar fr <> None.
  Parameter progress_free : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
    fr <> None -> exists n, n <= cycle_bound s ar fr /\
      free_out (iter (fun s' => step s' ar fr) n s) ar fr = true.
End AllocatorSig.
```

## Layering

`Allocator` sits at the **bottom** of the `Arch` layer. As of DECIDE-19 it is
**no longer Stdlib-only**: it `Require Import`s `ClockDomain` (for `ClockCfg`)
and `Util` (for `iter`). This is Arch→Arch, a valid downward dependency.

## The contract (six laws)

- **`alloc_from_free`** — `alloc n = AOk b` ⇒ `[b, b+n)` was free.
- **`alloc_now_live`** — `alloc n = AOk b` ⇒ `[b, b+n)` is live after.
- **`free_restores`** — `[b,b+n)` live ⇒ `free b n` makes it free.
- **`no_overlap`** — live blocks are pairwise disjoint, within `[lo,hi)`.
- **`conserve`** — `#free + #live = hi - lo`, always.
- **`adequate` (contiguous-run)** — a contiguous run of `n` free cells exists
  ⇒ `alloc n <> AOom`.

### Why contiguous-run, not total-available

`adequate` is stated as *contiguous-run*, deliberately **not** "total free < n".
A non-compacting block allocator can OOM with total free ≥ n (fragmentation:
two runs of 3, ask for 4). Contiguous-run is the honest common denominator that
every block-allocator implementation (first-fit, best-fit, pool) can discharge.

### `AOk` carries only the base

`alloc n` is all-or-nothing and cell-fine, so the size on success *is* `n`.
Echoing a length would be redundant and would require an extra `alloc_exact`
law; dropping it keeps the contract minimal. `free b n` takes the same `n`.

## What is NOT the allocator's job

- **No-spurious-OOM is a correctness-layer property, not the allocator's.**
  The allocator's entire contract is *"hand out a contiguous run of n if one
  exists."* Whether the math model's abstract "room" implies the RTL has a
  contiguous run is a **top-level correctness theorem** — it must relate the
  math model's room to the RTL's largest free run *through the encoder's
  layout*. Keeping it out is what lets the allocator stay standalone and
  region-agnostic.
- **No I/O.** The allocator manages free cells only; it never reads or writes
  memory contents. In-place rewiring (`SpliceDesc.rewired`) is not its job.

## Room semantics — direction locked, reformulation deferred

The top-level properties (no-spurious-OOM and the others that reason about
"room") will be **reformulated to the *largest-contiguous-run* framing**,
matching the allocator's `adequate` law. This is a **correctness-layer
refactoring, marked for future work.** Sub-question it must pin down: the math
model is abstract (no layout), so "largest contiguous run" is an
RTL/encoder-side notion — the property relates the math model's abstract room
to the RTL's largest free run through the encoder's layout. B1's current
total-available framing is re-derived under the new one as part of this.

## Scope of the implementation task

**Signature only** (decided 2026-12-03): implement the `AllocatorSig` module
type + the supporting definitions (`RegionCfg`, `AllocRes`) + the law
statements, with rocqdoc. **No concrete implementation** — the laws remain
declarations (the signature's satisfiability is established when a
region-specific implementation is built). All implementations deferred.
Task #49 extends the signature with the two-port machine block (DECIDE-17/18)
and the `ClockCfg` clock-domain parameter (DECIDE-19) — still signature only.

## Deferred (out of scope for the abstract interface)

- **Concrete implementations** — bitmap first-fit (wires), best-fit pool (IN).
  Plug into `AllocatorSig` when the regions are designed. The **concrete
  two-port machine** (the per-cycle `step` + the discharge of the two
  `progress` laws) is deferred with them: the signature's satisfiability is
  established when a region-specific implementation is built.
- **Region instantiations** — IN / wires / types.
- **The AP stack** — a separate, simpler LIFO abstraction (not a block-allocator).
- **Top-level property reformulation** — to the largest-contiguous-run framing.
