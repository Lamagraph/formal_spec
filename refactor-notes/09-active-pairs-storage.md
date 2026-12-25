# 09 — Active-Pairs Storage Module (abstract interface)

The **active-pairs storage** holds the active pairs (pairs of addresses) that
the machine has discovered and not yet reduced. This file records the design
decisions locked in the 2026-12-04 design discussion, as reworked in task #66
(2026-12-07) to be **backed by** the active-pairs allocator + memory (the
storage has no state of its own; the capacity parameter is removed).

> **Source-of-truth note.** The *formal specification* — the
> `ActivePairsStorageSig` module type and its laws — lives in the `.v` source
> (rocqdoc is the spec, per the project's "the code is the specification"
> principle). This file holds the **decisions and rationale only**; where it
> sketches the interface, that sketch is informal and the `.v` is authoritative.

## Relationship to the concrete stack

The existing **concrete** active-pairs stack (`ap_push`/`ap_pop` in
`Control.v`, over the `Memory` bundle: a LIFO over words `[1, ap_depth-1]` with
a reserved head cell, a 3-field `ap_cell` record, capacity `ap_depth-1`) is a
*specific implementation* of the active-pairs region. This module is a **fresh
abstract interface** for the same role — deliberately **not** tied to the
`Memory` bundle, the reserved head cell, the LIFO order, or the 3-field record.
A future concrete implementation of `ActivePairsStorageSig` may or may not be
built on the existing stack; the interface is the contract, the stack is one
possible (policy-specific) realization.

## Decisions locked

- **DECIDE-AP1 (order-agnostic bag) — LOCKED.** The contract is stated **up to
  `Permutation`**: `get_pair` may return *any* stored pair, and the laws speak
  of the **multiset** of stored pairs, not their order. Order is a **policy
  detail** (an implementation detail), not part of the contract. Rationale: the
  top-level correctness is **order-independent** (strong confluence / unique
  normal forms, #9), so pinning an order (LIFO/FIFO) in the contract would
  commit to a policy the correctness proof does not need. This is the honest
  common denominator every storage implementation (LIFO, FIFO, priority, …) can
  discharge — the same philosophy as the allocator's contiguous-run `adequate`.
  It also honors "do not align with existing restrictions": the existing
  concrete stack is LIFO, but LIFO is a policy, not a requirement.
- **DECIDE-AP2 (window = multiset of stored pairs) — LOCKED.** The only window
  into the state `t` is `stored : t -> list (nat * nat)` — the **list of
  stored pairs** (a multiset; order is a policy detail, so the laws use
  `Permutation`). It **subsumes the count** (`length (stored s)`) and is what
  makes "no loss / no duplication" stateable. A count-only window would be too
  weak (it could not say *which* pairs are stored). This mirrors the
  allocator's `is_free` (the only window into its opaque state). Since the
  rework (task #66), `stored` is **derived** (a `Definition`, not a
  `Parameter`): it decodes the pairs from the backing memory at the allocator's
  **live** (non-free) addresses, over the region — so the window is a pure
  function of the backing components' state (the storage owns no state of its
  own).
- **DECIDE-AP3 (capacity is the allocator's region size) — REVISED (task #66,
  2026-12-07).** The storage's capacity is **not** a separate parameter: it is
  **subsumed** by the backing allocator's region size
  (`alloc_cfg.rc_hi - alloc_cfg.rc_lo`). Each live address contributes at most
  one pair, so the number of stored pairs is bounded by the number of cells in
  the region. The OOM condition is the allocator's **region-full** condition
  (no free cell in the region). This **removes** the former `CapCfg`
  module-type parameter (the 2026-12-04 decision to package `cap : nat` in a
  `CapCfg` module type, itself a revision of the original infeasible "direct
  `nat` parameter"): the capacity is a property of the backing allocator, not
  of the storage, so a separate capacity parameter is redundant.
- **DECIDE-AP4 (two-port Mealy machine) — LOCKED.** The machine is a **Mealy**
  transition (A1: pure `(state, input) → (next-state, output)`) over the opaque
  state `t` — the state the storage **already owns** (P4 locality); there is
  **no separate machine state**. The two request ports are the per-cycle
  **inputs**: the **get port** (input `option unit` = a get request, `None` =
  no request; output `option GetRes` = a response) and the **save port**
  (input `option (nat * nat)` = a pair to save, `None` = no request; output
  `option SaveRes` = a response). The two ports are **independent** and may be
  requested in the same cycle (mirrors `AllocatorSig`'s alloc/free ports).
  `GetRes` (`GPair`/`GEmpty`) and `SaveRes` (`SaveOk`/`SaveOom`) distinguish
  "**handled**" (a response value) from "**not handled yet**" (`None`).
- **DECIDE-AP5 (backed by the active-pairs allocator + memory) — LOCKED (task
  #66, 2026-12-07).** The storage is **backed by** an `AllocatorSig` (the
  active-pairs allocator, e.g. a stack allocator) and a `MemSig` (the
  active-pairs memory, e.g. register-based). It has **no state of its own**:
  its state `t` is the **combined state** of the backing components
  (`Alloc.t * Mem.t`), and the `stored` window is **derived** from them (the
  pairs decoded from the memory at the allocator's live addresses, over the
  region `range_cells alloc_cfg.rc_lo alloc_cfg.rc_hi`). The get/save protocol
  is a **wrapper** over the backing components: its behavior (`get_pair` /
  `save_pair` / the machine) is a `Parameter` constrained by the laws, so
  different wrappers (a LIFO stack, a FIFO queue, …) plug in without changing
  the machine. The swappable `decode_pair : mem_cfg.D -> option (nat * nat)`
  parameter decodes a memory word into a pair (the encoding is an
  implementation detail, mirroring the reader's `decode`). *Why:* the active
  pairs need a different allocation policy and a different memory technology
  than the agents, so the storage is backed by its own allocator + memory
  instances (the two extra components of the compute unit) rather than sharing
  the agents'.

## The abstract interface

The storage is an **abstract module type** (`ActivePairsStorageSig`), not a
concrete implementation. The goal is *one interface, swappable internals*: the
machine is a **functor** over `ActivePairsStorageSig`, and different
implementations (a LIFO stack, a FIFO queue, a bitmap-backed pool) plug in
without changing the machine. **Ordering policy, state layout, and the
concrete buffer are implementation details** — they are how an implementation
discharges the contract, not part of it.

Since the rework (task #66), the storage is **backed by** the active-pairs
allocator + memory (DECIDE-AP5): it has **no state of its own** — its state
`t` is the combined state of the backing components, and the `stored` window
is derived from them. The exact signature — the module-type parameter list,
the `Definition`s (`t` / `stored` / `init`), the `Parameter`s (`decode_pair` /
`get_pair` / `save_pair` / the machine), and the full body of the laws — lives
in `src/Arch/ActivePairsStorage.v` (rocqdoc is the spec; the `.v` is
authoritative). The shape:

```
SaveRes := SaveOk | SaveOom
GetRes  := GPair a1 a2 | GEmpty

Module Type ActivePairsStorageSig (clk : ClockCfg)
    (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
    (mem_cfg : MemCfg) (Mem : MemSig clk mem_cfg).
  Definition t : Type := Alloc.t * Mem.t.             (* the combined state *)
  Parameter decode_pair : mem_cfg.D -> option (nat * nat).
  Definition stored (s : t) : list (nat * nat) := ... (* derived *)
  Definition init : t := (Alloc.init, Mem.init).
  Parameter get_pair  : t -> t * option (nat * nat).
  Parameter save_pair : t -> nat -> nat -> t * SaveRes.
  (* the eight laws (re-stated) + the two-port Mealy machine (DECIDE-AP4) +
     the correspondence / in-flight / joint / stable laws — see the .v *)
End ActivePairsStorageSig.
```

## Layering

`ActivePairsStorage` sits at the **bottom of the `Arch` layer** (the same level
as `Allocator` and `Util`). It is **not Stdlib-only**: it `Require Import`s
`ClockDomain` (for `ClockCfg`), `Util` (for `iter`), `Allocator` (for
`RegionCfg` / `AllocatorSig` / `range_cells`), and `Mem` (for `MemCfg` /
`MemSig`) in addition to Rocq Stdlib (`PeanoNat`, `Lists`,
`Sorting.Permutation`). This is Arch→Arch, a valid downward dependency. It is
**region-agnostic** and **encoding-agnostic** — the element is a bare pair of
addresses `(nat * nat)`, with no `EncParams`, no `Layout`, no `Memory` bundle;
the backing components' word type (`mem_cfg.D`) is decoded by the swappable
`decode_pair` parameter.

## The contract (eight laws)

- **`init_empty`** — `stored init = []` (the storage starts empty).
- **`capacity`** — `length (stored s) <= alloc_cfg.rc_hi - alloc_cfg.rc_lo`,
  for every state (the counting invariant; the storage never overflows the
  region — the capacity is the allocator's region size, DECIDE-AP3).
- **`save_ok_adds`** — `save_pair s a1 a2 = (s', SaveOk)` ⇒ `stored s'` is a
  permutation of `stored s ++ [(a1, a2)]` (the saved pair is added; everything
  else preserved, up to order).
- **`save_oom_full`** — `snd (save_pair s a1 a2) = SaveOom` ⇔ the backing
  allocator is **full** (no free cell in the region: `forall i,
  alloc_cfg.rc_lo <= i < alloc_cfg.rc_hi -> Alloc.is_free (fst s) i = false`)
  (OOM **iff** the region is full — DECIDE-AP3).
- **`save_oom_unchanged`** — `save_pair s a1 a2 = (s', SaveOom)` ⇒
  `stored s' = stored s` (a failed save is a no-op).
- **`get_some_removes`** — `get_pair s = (s', Some (a1, a2))` ⇒ `stored s' ++
  [(a1, a2)]` is a permutation of `stored s` (the returned pair was stored and
  is removed; everything else preserved, up to order).
- **`get_none_empty`** — `snd (get_pair s) = None` ⇔ `stored s = []` (get
  returns `None` **iff** the storage is empty).
- **`get_none_unchanged`** — `get_pair s = (s', None)` ⇒ `stored s' = []` (a
  failed get leaves the storage empty).

### Why the failure laws are split (detection vs. effect)

Each operation's failure case is stated as **two** laws: a **detection** law
(`save_oom_full` / `get_none_empty` — *when* it fails) and an **effect** law
(`save_oom_unchanged` / `get_none_unchanged` — *what* it does on failure). This
mirrors the allocator's explicit-consequence style (e.g. `no_overlap` is
declared separately although it follows from `alloc_from_free` +
`alloc_now_live`): the effect-on-failure is load-bearing for the correctness
proof (a failed save/get must not corrupt or lose stored pairs), so it is
stated rather than left implicit.

## What is NOT the storage's job

- **No ordering policy.** The contract is order-agnostic (DECIDE-AP1); choosing
  LIFO/FIFO/priority is the implementation's business.
- **No address validity.** The storage holds bare `(nat * nat)` pairs; whether
  the addresses are live/valid agents is the caller's (the machine's) concern.
- **No I/O.** The storage manages the pair buffer only; it never reads or writes
  the agent/wire memory regions.
- **No reduction.** The storage holds pairs; it does not reduce them (that is
  the reducer's job, #46/#47).

## Scope of the implementation task

**Signature only** (decided 2026-12-04): implement the `ActivePairsStorageSig`
module type + the supporting definitions (`SaveRes`, `GetRes`) + the law
statements, with rocqdoc. **No concrete implementation** — the laws remain
declarations (the signature's satisfiability is established when an
implementation is built). All implementations deferred.

## Deferred (out of scope for the abstract interface)

- **Concrete implementations** — a LIFO stack, a FIFO queue, a bitmap-backed
  pool. The **concrete two-port machine** (the per-cycle `step` + the discharge
  of the two `progress` laws) is deferred with them: the signature's
  satisfiability is established when an implementation is built.
- **Relation to the existing concrete stack** — whether/how a future
  `ActivePairsStorageSig` implementation is built on `Control.v`'s
  `ap_push`/`ap_pop` (and how the 3-field `ap_cell` maps to the 2-address pair)
  is a machine-level concern, deferred.
- **Capacity sizing** — the concrete region size (`alloc_cfg.rc_hi -
  alloc_cfg.rc_lo`, how many pairs the buffer holds) is a layout decision,
  deferred to the machine task. (The former `cap` parameter is removed — the
  capacity is the allocator's region size, DECIDE-AP3.)
