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

## The abstract interface

The allocator is an **abstract module type** (`AllocatorSig`), not a concrete
implementation. The goal is *one interface, swappable internals*: the machine
is a **functor** over `AllocatorSig`, and different implementations (e.g. a
bitmap-based first-fit for wires, a best-fit pool for IN) plug in without
changing the machine. **Policy, coalescing, and state layout are
implementation details** — they are how an implementation discharges the
contract, not part of it. (This is what keeps the interface swappable.)

Informal sketch (the `.v` is authoritative):

```
RegionCfg := { lo; hi : nat;  cell_bits : nat }   (* virtual range [lo,hi) + layout *)

Module Type AllocatorSig (cfg : RegionCfg).
  Type t                                       (* opaque state: bitmap / pool / free-list *)
  is_free : t -> nat -> bool                   (* the only window into the state *)
  init    : t                                 (* [lo,hi) all free *)
  alloc   : t -> nat -> t * AllocRes          (* AOk base | AOom; size = requested n *)
  free    : t -> nat -> nat -> t
  (* the contract — each implementation proves these: *)
  (* alloc_from_free / alloc_now_live / free_restores / no_overlap / conserve / adequate *)
End AllocatorSig.
```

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

## Deferred (out of scope for the abstract interface)

- **Concrete implementations** — bitmap first-fit (wires), best-fit pool (IN).
  Plug into `AllocatorSig` when the regions are designed.
- **Region instantiations** — IN / wires / types.
- **The AP stack** — a separate, simpler LIFO abstraction (not a block-allocator).
- **Top-level property reformulation** — to the largest-contiguous-run framing.
