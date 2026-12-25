# 15 — Computation-Unit Signature

Task #56 adds `src/Arch/ComputeUnit.v` — the **computation-unit signature**:
the interface of the whole unit composed from the part signatures, with the
unit-level ("basic") properties as **guardrails** for module developers. Each
developer provides an implementation of a particular module; the unit signature
**guarantees that the global important properties are not violated** — because
the unit laws are proved (in #57) **black-box from the part contracts** (the
parts' opaque `t` is invisible to the composition functor, so the proof
necessarily goes through the contracts and transfers to any implementation).
This file records the design decisions locked in the 2026-12-05 design
discussion.

> **Source-of-truth note.** The *formal specification* — the `cu_status` type,
> the `ComputeUnitSig` module type, and the core-three laws — lives in the `.v`
> source (rocqdoc is the spec, per the project's "the code is the specification"
> principle). This file holds the **decisions and rationale only**; where it
> sketches the interface, that sketch is informal and the `.v` is authoritative.

## The role: the computation-unit signature (the guardrails)

The computation-unit signature is the **interface of the whole unit composed
from the part signatures**. It is a single module type — `ComputeUnitSig` —
parameterized by the six part signatures + the two seams + the two
active-pairs components (the active-pairs allocator + memory), declaring the
composite machine (the opaque state, the scheduler-driven `step`, the status
window), the auxiliary predicates, the representation invariant, and the
**core-three unit laws**.

The core-three laws are the **guardrails** for module developers. Each
developer provides an implementation of a particular module; the unit signature
**guarantees that the global important properties are not violated** — because
the unit laws are proved (in #57) **black-box from the part contracts**. The
parts' opaque `t` is invisible to the composition functor, so the proof
necessarily goes through the contracts and transfers to any implementation.
Developers implement the *parts*; the architect builds the *composition* (#57)
that discharges the laws from the part contracts.

Because the signature is a module type over the abstract part Sigs, it is
implementation-detail-free: it names only the parts' windows and assumes only
their contracts, so the unit laws transfer to any conforming part.

## Decisions locked

- **D1 — the status type.** The `status` window reports the co-processor's
  result state: a 5-constructor inductive
  `cu_status := CuIdle | CuReducing | CuSucceeded | CuOom | CuNoRule`. No
  data-carrying (the composition can refine it in #57). The **terminal** states
  for a single reduction are `CuSucceeded` / `CuOom` / `CuNoRule`; `CuIdle` /
  `CuReducing` are non-terminal. There is **no existing abstract status type**
  to reuse (the concrete `Control.status` / `err_code` are concrete-layer and
  `EncParams`-parameterized; they are the naming precedent only).
- **D2 — the composite state is opaque.** The composite state is an opaque
  `t`. The composition (#57) defines it as a product of the part states +
  controller state; the parts' states are opaque, so the composition can't name
  them in the signature — the signature carries a single opaque `t`.
- **D3 — the representation invariant (P4).** `rep_inv : t -> Net A -> Prop` —
  the state represents a net. Stated (in #57) in terms of the parts' windows:
  the memory contents represent a well-formed net under the encoding ∧ the
  allocator state is consistent with the live agents ∧ the storage holds exactly
  the net's active pairs. A `Parameter` (the composition defines it).
- **D4 — the core-three unit laws.** (1) **Unit progress (liveness):** from a
  state with a reducible pair, one reduction completes within a bounded number
  of global cycles (the bound = the sum of the per-transaction part bounds).
  (2) **One-step soundness (partial correctness):** from a state representing
  `N` with a reducible pair, after one completed reduction the new state
  represents `N'` with `N → N'` one abstract step (`N'` isomorphic to
  `raw_splice N a1 a2 r` — encapsulated by the `step` relation). This is the
  global soundness law DECIDE-R7 deferred to "where the composition is built".
  (3) **Invariant preservation:** the representation invariant is preserved by
  every `step` (including error paths). All `Parameter` declarations.
- **D5 — auxiliary predicates.** The laws reference three auxiliary predicates
  that the composition defines: `has_reducible_pair : t -> Prop` (the storage
  contains a reducible pair), `completed_reduction : t -> t -> Prop` (the state
  `s'` is reached from `s` by one completed reduction), `global_cycle_bound :
  t -> nat` (the global bound for one reduction, the sum of the per-transaction
  part bounds).
- **D6 — the two active-pairs components (task #66).** The compute unit
  carries **two allocator instances** (the agents allocator `alloc` + the
  active-pairs allocator `ap_alloc`) and **two memory instances** (the agents
  memory `mem` + the active-pairs memory `ap_mem`). The active-pairs storage is
  **backed by** the two active-pairs components (`ap_alloc` + `ap_mem`): it has
  **no state of its own** — its state is the combined state of the backing
  components, and its `stored` window is derived from them. The storage's
  former fixed capacity (`cap : CapCfg`) is **removed**: capacity is the
  allocator's region size, and OOM is the region-full condition. *Why:* the
  active pairs need a different allocation policy and a different memory
  technology than the agents, so the storage is backed by its own allocator +
  memory instances. See `09-active-pairs-storage.md` (DECIDE-AP5) for the
  storage-side decision.

## The design (informal sketch)

The `.v` is authoritative; the sketches below show the **shape** of the
interface, not the full statements.

### The status type (global)

`cu_status` is a 5-constructor inductive, defined **globally** in
`ComputeUnit.v` (not a parameter of the module type):

```
Inductive cu_status := CuIdle | CuReducing | CuSucceeded | CuOom | CuNoRule.
```

- `CuIdle` — no reduction in progress (initial state, or between reductions).
- `CuReducing` — a reduction is in progress.
- `CuSucceeded` — a reduction completed successfully.
- `CuOom` — a reduction failed due to OOM (allocation failed).
- `CuNoRule` — a reduction failed due to no applicable rule.

The **terminal** states for a single reduction are `CuSucceeded` / `CuOom` /
`CuNoRule`; `CuIdle` / `CuReducing` are non-terminal. (No `is_terminal`
definition in the signature — no core-three law references it; the composition
(#57) derives terminality from the `status` window as needed.)

### The `ComputeUnitSig` module type

`ComputeUnitSig` is parameterized by the **six part signatures** + the **two
seams** + the **two active-pairs components** (the active-pairs allocator +
memory), all clock-pinned via `ClockCfg` (18 module-type parameters; the config
module types are declared as separate parameters because Rocq module-type
parameters must be module types):

```
Module Type ComputeUnitSig
    (clk : ClockCfg)
    (alloc_cfg : RegionCfg) (alloc : AllocatorSig clk alloc_cfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (storage : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (loader_cfg : LoaderParams) (rd : MemoryReaderSig loader_cfg)
    (loader : LoaderSig clk loader_cfg rd)
    (reducer_cfg : ReducerParams) (reducer : ReducerSig clk reducer_cfg)
    (proc_cfg : ProcessorParams) (wr : MemoryWriterSig proc_cfg)
    (processor : ReductionResultProcessorSig clk proc_cfg wr
                 ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem storage)
    (mem_cfg : MemCfg) (mem : MemSig clk mem_cfg).
```

Note the **shared** parameters: `storage` (and its backing `ap_alloc` /
`ap_mem`) is used by both the composition and the processor
(`ReductionResultProcessorSig` takes the same `storage` + backing components);
`clk` is threaded through every part. The two active-pairs components
(`ap_alloc` + `ap_mem`) are the **backing** of the active-pairs storage: the
storage has **no state of its own** — its state is the combined state of the
backing components, and its `stored` window is derived from them. The storage's
capacity is the allocator's region size (the former `cap` parameter is removed,
task #66). The `cfg.D` word type appears in `LoaderParams.D` /
`ProcessorParams.D` / `MemCfg.D` — the composition (#57) instantiates them
consistently; the signature does not enforce it (it is a parameterization, not
a unification).

The module type declares (all `Parameter`s):

- `t : Type` — the **opaque composite state** (D2).
- `init : t` — the initial state.
- `step : t -> t` — the **scheduler-driven** per-cycle transition (the fixed
  combinator, DECIDE-16).
- `status : t -> cu_status` — the **status window** (D1).
- `has_reducible_pair : t -> Prop` — the storage contains a reducible pair (D5).
- `completed_reduction : t -> t -> Prop` — `s'` is reached from `s` by one
  completed reduction (D5).
- `global_cycle_bound : t -> nat` — the global bound for one reduction (D5).
- `rep_inv : t -> Net reducer_cfg.A -> Prop` — the **representation invariant**
  (P4, D3).
- The **core-three laws** (D4) — see below.

### The core-three laws

The three unit laws (D4), stated informally (the `.v` is authoritative):

- `unit_progress : forall (s : t), has_reducible_pair s ->
    exists (n : nat), n <= global_cycle_bound s /\
      completed_reduction s (iter step n s).`
  (Liveness: from a state with a reducible pair, **one reduction completes**
  within `global_cycle_bound s` global cycles — the state reached from `s` in
  `n` cycles is related to `s` by `completed_reduction`. This is *not* "the
  status becomes terminal": one reduction completing leaves the unit possibly
  still reducing (more reducible pairs may remain).)
- `one_step_soundness : forall (s s' : t) (N : Net reducer_cfg.A),
    rep_inv s N -> has_reducible_pair s -> completed_reduction s s' ->
    exists (N' : Net reducer_cfg.A)
      (w : Rewrite.step reducer_cfg.A reducer_cfg.S N N'), rep_inv s' N'.`
  (The abstract one-step relation is qualified as `Rewrite.step` to avoid
  shadowing by the module type's concrete `Parameter step : t -> t`.)
- `inv_preservation : forall (s : t) (N : Net reducer_cfg.A),
    rep_inv s N -> exists (N' : Net reducer_cfg.A), rep_inv (step s) N'.`

The `Rewrite.step` in `one_step_soundness` is the **abstract** one-step
relation from `INet.Rewrite` (`step (A : Type) (S : System A) : Net A -> Net A
-> Type`, `Type`-sorted, carrying the `net_iso` witness + the fired `Rule`);
`A := reducer_cfg.A`, `S := reducer_cfg.S`. It is qualified as `Rewrite.step`
because the module type's concrete `Parameter step : t -> t` (the scheduler
transition) otherwise shadows it. The dependent existential
`exists (N' : …) (w : Rewrite.step … N N'), …` states that `N'` is reachable
from `N` by one abstract step (which entails `N'` isomorphic to
`raw_splice N a1 a2 r`).

## Layering

`ComputeUnit` sits in `Arch`, above the part Sigs it is parameterized by. It
`Require Import`s the six part Sigs + the two seams + `INet` (for `Net A` /
`step A S` in the one-step soundness law) + `Util` (for `iter`) + Rocq Stdlib.
**Arch→INet is a valid downward dependency** (the dependency direction is
acyclic and points downward: `Basics` ← `INet` ← `Arch`); the one-step
soundness law is a **correctness law** relating the concrete unit to the
abstract model, so referencing `INet` from `Arch` is appropriate (and required).

## Deferred (out of scope)

- **The composition** — the `MakeComputeUnit` functor that instantiates the
  protocols (adapting the 2-port modules to `ResponderSig`), defines the
  controller/scheduler, and **discharges the core-three laws from the part
  contracts** (the guardrail) is #57.
- **Termination / empty-stack-on-success / no-spurious-OOM** — B5-level,
  deferred.
- **The concrete status refinement** — the `cu_status` type is a 5-constructor
  inductive with no data; the composition can refine it in #57 (e.g. carry the
  result / error code).
- **The `cfg.D` unification** — the word type appears in three config module
  types; the composition instantiates them consistently. The signature does not
  enforce it.
