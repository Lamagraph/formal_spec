# 16 — The Composition Functor

Task #57 adds `src/Arch/MakeComputeUnit.v` — the **`MakeComputeUnit`
composition functor**: the composition that takes the six part modules
(inhabiting their Sigs) + the two seams + the two active-pairs components
(the active-pairs allocator + memory, added in task #66) and constructs the
composite machine, **proving the unit laws from the part contracts** (the
guardrail). Each
developer provides an implementation of a particular module; the composition
**guarantees that the global important properties are not violated** — because
the unit laws are proved **black-box from the part contracts** (the parts'
opaque `t` is invisible to the composition functor, so the proof necessarily
goes through the contracts and transfers to any implementation). This file
records the design decisions locked in the 2026-12-07 design discussion.

> **Source-of-truth note.** The *formal specification* — the `ctl_phase`
> inductive, the `ResponderSig` / `RequesterSig` adapters, the `MakeProtocol`
> instantiations, the `MakeComputeUnit` functor, and the three guardrail
> proofs — lives in the `.v` source (rocqdoc is the spec, per the project's
> "the code is the specification" principle). This file holds the **decisions
> and rationale only**; where it sketches the composition, that sketch is
> informal and the `.v` is authoritative.

## The role: the composition functor (the guardrail)

The `MakeComputeUnit` functor is the **composition** that takes the six part
modules (inhabiting their Sigs) + the two seams + the two active-pairs
components (the active-pairs allocator + memory) and constructs the composite
machine, **proving the unit laws from the part contracts** (the guardrail).
This is the only non-signature task in the unit series: #56 provided the
signature (`ComputeUnitSig`); #57 provides the composition that inhabits it.

The unit laws (`unit_progress`, `one_step_soundness`, `inv_preservation`) are
proved **black-box from the part contracts**. The parts' opaque `t` is
invisible to the composition functor, so the proof necessarily goes through
the contracts and transfers to any implementation. Developers implement the
*parts*; the composition discharges the laws from the part contracts.

Because the functor is **parametric** over the part Sigs — it does not
reference `Memory`/`Control`/`Datapath` at all — the guardrail is established
by **parametricity**: the laws are proved from the abstract part contracts, so
they transfer to any future inhabitant. Satisfiability is "the functor is
parametric" (not "here's a concrete inhabitant"). The one exception:
`EncParams` + `port_field` (currently in `Memory.v`) are strictly necessary
for the part Sigs (via `LoaderParams.P` / `ReducerParams.P` /
`ProcessorParams.P` and `PreparedAgent.pa_ports`), so S2 moves them to
`Agent.v` (the shared type home).

## Decisions locked

- **D1 — The unique-handling law (option a).** Add a `stable_*` law to each
  2-port Sig (`AllocatorSig`, `ActivePairsStorageSig`, `MemSig`): on a
  held-request trajectory, the response, once it appears, is **stable** (same
  value at all later cycles). Combined with `corr_*` (which pins the response
  to the pure core at the handling cycle), this makes the adapter's `correct`
  obligation provable. The proof: at any cycle `m` where the response appears,
  if `m >= k` (the handling cycle from `corr_*`), stability gives the response
  = `snd (pure_core s0 r)`; if `m < k`, stability at `m` + `corr_*` at `k`
  gives the same result.

- **D2 — The adapter is a functor over the initial state.** The `ResponderSig`
  adapter for a 2-port part is parameterized by the initial state `s0` of the
  transaction. The adapter's `resp_valid s' (Some r) resp := resp = snd
  (pure_core s0 r)` (where `pure_core` is the part's pure function, `s0` is the
  state at the start of the transaction). This is provable from `corr_*` +
  `stable_*` (D1) and is useful in the guardrail proof: `pcorrect` applied to
  this adapter gives `resp = snd (pure_core s0 r)` — exactly the relation the
  guardrail proof needs.

- **D3 — The representation invariant.** `rep_inv s N` is defined in terms of
  the parts' windows: the memory contents represent a well-formed net `N` under
  the encoding ∧ the allocator state is consistent with the live agents of `N`
  ∧ the storage holds exactly the active pairs of `N`. The exact formalization
  is worked out in S6 (the composite machine subtask).

- **D4 — The controller FSM.** The controller is a fixed combinator (DECIDE-16)
  that sequences the transactions: `get → prepare → alloc×2 → reduce → apply →
  free×2 → save`. The controller ticks the active part every cycle until its
  transaction completes (P5: no intra-transaction interleaving) ⇒ part bound =
  global bound.

- **D5 — The composite state.** `t` is a product of the controller FSM state +
  the six part states + the protocol phases. The parts' states are opaque (from
  the composition's perspective), so the product is over the opaque types.

## The design (informal sketch)

The `.v` is authoritative; the sketches below show the **shape** of the
composition, not the full statements.

### The controller FSM

The controller is a fixed combinator (DECIDE-16, D4) — a phase inductive that
sequences the transactions of one reduction:

```
Inductive ctl_phase :=
  CtlIdle | CtlGet | CtlPrepare | CtlAlloc1 | CtlAlloc2
  | CtlReduce | CtlApply | CtlFree1 | CtlFree2 | CtlSave.
```

The transaction sequence: `Idle → Get → Prepare → Alloc1 → Alloc2 → Reduce →
Apply → Free1 → Free2 → Save → Idle`. Each phase drives one transaction (a
protocol or an internal operation). The controller ticks the active part every
cycle until the transaction completes (no intra-transaction interleaving) ⇒
part bound = global bound.

The next phase is determined by the completion of the current transaction:

- `CtlGet` → `CtlPrepare` when the `get` protocol reaches `Done` (the loader
  has the pair).
- `CtlPrepare` → `CtlAlloc1` when the loader's `out <> None` (the pair is
  prepared).
- `CtlAlloc1` → `CtlAlloc2` when the first `alloc` protocol reaches `Done`.
- `CtlAlloc2` → `CtlReduce` when the second `alloc` protocol reaches `Done`.
- `CtlReduce` → `CtlApply` when the reducer's `done = true`.
- `CtlApply` → `CtlFree1` when the processor's `done = true`.
- `CtlFree1` → `CtlFree2` when the first `free` protocol reaches `Done`.
- `CtlFree2` → `CtlSave` when the second `free` protocol reaches `Done`.
- `CtlSave` → `CtlIdle` when the `save` protocol reaches `Done`.
- `CtlIdle` → `CtlGet` when `has_reducible_pair` (the storage has a pair).

**Error paths:** if a transaction fails (e.g. `get` returns `GEmpty`, `alloc`
returns `AOom`, `prepare` returns `PFail`), the controller transitions to the
appropriate terminal status (`CuOom` / `CuNoRule`) and halts.

### The protocol instantiations

The 2-port parts (Allocator, Storage, Mem) speak the peer-to-peer protocol
([14](14-protocol.md)): each driven port is wrapped in a `ResponderSig`
adapter, the Moore parts that initiate a protocol (Loader, Reducer, Processor)
are wrapped in `RequesterSig` adapters, and `MakeProtocol` joins each pair.

- **`ResponderSig` adapters** (one per 2-port part × driven port,
  parameterized by the transaction's initial state `s0` — D2):
  `MakeAllocResponder` (alloc port driven, free port idle; `resp_valid s'
  (Some n) resp := resp = snd (Alloc.alloc s0 n)`), `MakeFreeResponder`
  (symmetric; the free response is an ack), `MakeGetResponder` (`resp_valid`
  keyed on `snd (Stor.get_pair s0)`), `MakeSaveResponder` (keyed on `snd
  (Stor.save_pair s0 a1 a2)`), `MakeReadResponder` (`resp_valid s' (Some a) d
  := d = Mem.mem s0 a`; `MemSig` has no `cycle_bound` window, so `cfg.read_lat`
  is supplied as a constant), `MakeWriteResponder` (keyed on the ack;
  `cfg.write_lat` as the constant bound). Each adapter's `correct` obligation
  is proved from the part's `corr_*` + `stable_*` laws (D1+D2).
- **`RequesterSig` adapters** (one per Moore part that initiates a protocol):
  the loader as requester for the `get` protocol, the reducer as requester for
  the `alloc` protocol, the processor as requester for the `save` protocol.
  The exact `req` / `consume` definitions depend on the parts' internal state
  structure (which is opaque); the adapters may carry auxiliary state
  alongside the part state.
- **`MakeProtocol` instantiations** (one per protocol channel): `ProtoGet`,
  `ProtoAlloc`, `ProtoSave` (the `free` protocol reuses `ProtoAlloc`'s
  structure with `MakeFreeResponder`).

The `correct` proof sketch (for `MakeAllocResponder`): given `Hout :
Alloc.alloc_out s' (Some n) None = Some resp` where `s' = iter (fun s'' =>
Alloc.step s'' (Some n) None) m s0`, prove `resp = snd (Alloc.alloc s0 n)`.
By `Alloc.corr_alloc s0 n`: ∃ k ≤ bound, at cycle k the response = `snd
(Alloc.alloc s0 n)`. Case `m >= k`: by `Alloc.stable_alloc`, the response at
`m` = the response at `k` = `snd (Alloc.alloc s0 n)`. Case `m < k`: by
`Alloc.stable_alloc` at `m`, the response at `k` = the response at `m` =
`resp`; but by `corr_alloc`, the response at `k` = `snd (Alloc.alloc s0 n)`.
So `resp = snd (Alloc.alloc s0 n)`. ∎

### The composite machine

The `MakeComputeUnit` functor (the shape of the signature; the `.v` is
authoritative):

```
Module MakeComputeUnit
    (clk : ClockCfg)
    (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
    (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
    (loader_cfg : LoaderParams) (Rd : MemoryReaderSig loader_cfg)
    (Loader : LoaderSig clk loader_cfg Rd)
    (reducer_cfg : ReducerParams) (Reducer : ReducerSig clk reducer_cfg)
    (proc_cfg : ProcessorParams) (Wr : MemoryWriterSig proc_cfg)
    (Processor : ReductionResultProcessorSig clk proc_cfg Wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (mem_cfg : MemCfg) (Mem : MemSig clk mem_cfg)
  : ComputeUnitSig clk alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem
    Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    mem_cfg Mem.
```

- **The composite state `t`** (D5): a product of the controller phase
  (`ctl_phase`) + the six part states + the protocol phases. The parts' states
  are opaque (from the composition's perspective), so the product is over the
  opaque types. The storage state (`cu_stor`) is the reworked `Stor.t`
  (= `ApAlloc.t * ApMem.t`) — the **combined state** of the two active-pairs
  components (the active-pairs allocator + memory); the storage has no state of
  its own, so the two component states are **folded into** `cu_stor` (not
  carried separately, task #66).
- **`init`:** all parts in their `init` state, controller in `CtlIdle`.
- **`step`:** the scheduler-driven per-cycle transition — drive the active
  part (via the protocol's `pstep` or the part's `step`) and update the
  controller phase.
- **`status`:** derived from the controller phase and the parts' output
  windows (e.g. `CtlIdle` → `CuIdle`; `CtlReduce`/`CtlApply` → `CuReducing`;
  terminal error → `CuOom`/`CuNoRule`; successful completion → `CuSucceeded`).
- **The auxiliary predicates** (declared in `ComputeUnitSig`, #56 D5):
  `has_reducible_pair s` (the storage contains a reducible pair — defined in
  terms of `Stor.stored s`), `completed_reduction s s'` (`s'` is reached from
  `s` by one completed reduction — the controller has traversed the full
  transaction sequence `Get → … → Save` in between), `global_cycle_bound s`
  (the sum of the per-transaction part bounds).

### The representation invariant

(D3) `rep_inv s N` is defined in terms of the parts' windows: the memory
contents represent a well-formed net `N` under the encoding ∧ the allocator
state is consistent with the live agents of `N` ∧ the storage holds exactly
the active pairs of `N`. The exact formalization is worked out in S6 (it
depends on the parts' windows and the encoding).

### The three guardrail proofs

The three unit laws (#56 D4), discharged black-box from the part contracts
(the informal strategy; the `.v` is authoritative):

- **`inv_preservation`** — case analysis over the controller phase: for each
  phase, show that `rep_inv` is preserved by one `step`. Most phases leave the
  net unchanged (the pair is still logically present until the reduction
  completes); the **`Apply` phase is where the net changes** — the old agents
  are removed and the new agents are inserted, and the new net `N'` is the
  `raw_splice` of the old net. This case uses the processor's `corr_apply` +
  `boundary_pairs_saved` + `no_fabrication` laws.
- **`unit_progress`** — from a state `s` with a reducible pair, the controller
  traverses the transaction sequence `Get → … → Save`. Each transaction
  completes within its part's `cycle_bound` (by the part's `progress_*` law +
  the protocol's `pprogress`); the total bound is the sum of the
  per-transaction bounds = `global_cycle_bound s`. After the full sequence,
  the controller is back in `CtlIdle` and `completed_reduction s s'` holds.
- **`one_step_soundness`** — from a state `s` representing `N` with a
  reducible pair, after one completed reduction the new state `s'` represents
  `N'` where `N'` is the result of splicing the reduced pair into `N`:
  (1) extract the reduced pair `(a1, a2)` and the rule `r` from the
  transaction (the loader's `prepare` output + the reducer's `reduce`
  output); (2) show that `N'` is `net_iso` to `raw_splice A Ar N a1 a2 r`
  (using the processor's `corr_apply` + `boundary_pairs_saved` +
  `no_fabrication` + the memory's `ryw` to bridge the concrete state to the
  abstract net); (3) apply `step_intro` to get `Rewrite.step A S N N'`
  (using `raw_splice_wf` for well-formedness); (4) show that `rep_inv s' N'`
  (from the `Apply` phase case of `inv_preservation`).

## Layering

`MakeComputeUnit` sits in `Arch`, above the part Sigs it is parameterized by.
It `Require Import`s the six part Sigs + the two seams + `Protocol` (for
`MakeProtocol`) + `ComputeUnit` (for `ComputeUnitSig`) + `INet` (for `Net A` /
`Rewrite.step A S`) + `Util` (for `iter`) + Rocq Stdlib. **Arch→INet is a
valid downward dependency** (the dependency direction is acyclic and points
downward: `Basics` ← `INet` ← `Arch`); the one-step soundness law is a
**correctness law** relating the concrete unit to the abstract model, so
referencing `INet` from `Arch` is appropriate (and required).

## Deferred (out of scope)

- **Concrete part inhabitants** — building concrete modules that inhabit the
  part Sigs (the `Memory`/`Control`/`Datapath` modules are pre-signature and do
  not claim the Sigs). The guardrail is established by parametricity (the laws
  are proved from the abstract contracts, so they transfer to any future
  inhabitant).
- **Termination / empty-stack-on-success / no-spurious-OOM** — B5-level,
  deferred.
- **The `cfg.D` unification** — the word type appears in three config module
  types; the composition instantiates them consistently. The signature does not
  enforce it.
