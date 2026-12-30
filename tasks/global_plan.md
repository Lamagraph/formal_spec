# Global Plan — Interaction-net computing unit (hub #13)

High-level plan for the tasks aggregated by hub [#13](https://github.com/Lamagraph/formal_spec/issues/13):
a single-core, cycle-precise/cycle-accurate RTL-like computing unit that reduces an
interaction net held in memory, related to the abstract `INet` math model by the
correctness properties (progress, partial correctness, result correctness,
reachability-on-success, empty-stack-on-success, no-spurious-OOM — local
per-allocator in B1 + generalized machine-level in B5).

Phase 2 (hubs [#33](https://github.com/Lamagraph/formal_spec/issues/33) and
[#38](https://github.com/Lamagraph/formal_spec/issues/38)) adds the RTL
primitive layer and the restructure of the per-cycle components on top of it —
the foundation for the explicit per-cycle machine that refines `reduce_step`.

## Tasks

| ID | Issue | Description |
|----|-------|-------------|
| A1 | #14 | Wires in the math model: `nt_wires` in `Net`, `wf_wires` in `well_formed`, `ni_wires` in `net_iso`, transitive reduction, `is_free`/`interface` unchanged, `net_iso` wire-preservation, wire-free carry-over. *(Merged the former A2 #15 — the two are coupled.)* |
| A3 | #16 | `raw_splice`/`step`/`step_star` carry N's wires + mint the RHS's wires (freshened); confluence + unique-NF for nets with wires (up to wire-end renaming). |
| B1 | #17 | RTL memory layout (four BRAM regions: IN, active-pairs, wires, isolated-agent-types) + section-6 agent encoding + memory managers (IN/wires/types) + active-pairs OOM-detecting unit + no-spurious-OOM proofs. |
| B2 | #18 | Channel abstraction (width param) + active-pairs stack (push/pop, head cell) + status region (three states + four error codes). |
| B3 | #19 | Reducer: multi-cycle step state machine (load pair → load agents → apply rule → write result → update stack; mints RHS wires; halts on OOM). |
| B4 | #20 | Encoder (math `Net A` → RTL memory; transitive reduction on wires) + decoder (RTL memory → math `Net A`) + round-trip + correspondence lemma (one RTL reduction = one math `step`). |
| B5 | #21 | Correctness theorems: progress, partial correctness, result correctness, reachability-on-success (no leaked memory), empty-stack-on-success, generalized no-spurious-OOM (machine-level). |

## Phase 2 — RTL primitive layer + restructure (hubs #33, #38)

Foundation for the explicit per-cycle machine (Option B,
`docs/explicit-datapath-machine.md`): a generic RTL primitive layer
(`Rtl.v`) and the restructure of the existing per-cycle components
(`Bram.v`, `Channel.v`, `Datapath.v`) on top of it. Slot: after B3, before
B4 (no rework — B4/B5 consume the logical machine, which the restructure
leaves untouched).

| ID | Issue | Description |
|----|-------|-------------|
| Hub A | #33 | RTL primitive layer (`src/Arch/Rtl.v`): waveforms, `unfold` (the one sequential core), registers, FSM primitives, clock-domain placement; `cd_uniform` in `ClockDomain.v`. All new, all proved, zero churn to existing code. |
| A-S1 | #34 | Waveform algebra (`sig`, `sig_const`, `sig_map`, `sig_zip`, `sig_fst`, `sig_snd`) + specs. |
| A-S2 | #35 | Sequential core: `unfold` + `reg_init`/`reg_en` as instances + specs. |
| A-S3 | #36 | FSM primitives: `Fsm`/`fsm_at`, `Mealy`/`Moore` + `mealy_at`/`moore_at` + specs. |
| A-S4 | #37 | Clock-domain placement: `Actor`/`actor_at`/`sig_gated` + specs; `cd_uniform` in `ClockDomain.v`. |
| Hub B | #38 | Restructure Arch components on the primitives: extract `Channel.v` + real tx/rx FSMs with proved conformance; rewrite `Bram.v` list-based (one unfolding, read latency as an explicit register); slim `Datapath.v` to the reducer. |
| B-S1 | #39 | Extract `Channel.v` (move; chunk algebra made public; `ctrl_*` dropped per D2). |
| B-S2 | #40 | Channel FSMs + conformance (`TxState`/`tx_fsm`, `RxState`/`rx_fsm`). |
| B-S3 | #41 | Bram core rewrite (list-based unification; single-port storage re-proved). |
| B-S4 | #42 | Bram dual-port + multi-domain theorems on the new core. |
| B-S5 | #43 | Integration + docs + `REFAC-DISABLED` registry. |

**Dependencies.** Hub A depends only on `ClockDomain` (since #12) —
schedulable now. Hub B needs B2 (#18) + B3 (#19) (both on `dev`) and is
blocked by Hub A. The explicit machine task (to be created; draft in
`docs/explicit-datapath-machine.md` §6) is blocked by Hub B.

**Conflicts.** Hub A creates `Rtl.v` + adds `cd_uniform` to `ClockDomain.v`;
Hub B rewrites `Bram.v`, creates `Channel.v`, slims `Datapath.v`. Strictly
sequential (Hub A → Hub B), one module-group per hub. No overlap with B4
(converter module; consumes `Memory.v`, untouched by Hub B).

**Workflow amendment** (recorded in #33): a `hub`-labeled issue groups its
`task`-labeled sub-issues on a single feature branch (one
`tasks/detailed_plan.md`, one merge to `dev` per hub); commit scope = the
hub's issue number.

## Phase 3 — Computation unit (modular composition, #54–#58)

The part signatures (#45–#53: Allocator, Reducer, ActivePairsStorage,
Loader, Mem, ReductionResultProcessor) are the six parts of the computation
unit. Phase 3 composes them into a unit whose laws are proved **black-box
from the part contracts** (the guardrail): each developer implements one
part; the unit signature guarantees the global properties hold for any
conforming implementation.

**Design decisions** (2026-12-05 discussion; recorded in the issue bodies):
communication = **peer-to-peer protocols** (each a state machine over the
joint state of the two modules; serialized for v1); unit-law scope = the
**core three** (progress, one-step soundness, invariant preservation);
machine↔core correspondence = **propositional equality**; **wires unified
with the rewiring** (RHS-only, no isolated nodes) — the reducer's
`ReductionResult` and the processor's `ApplyDesc` align 1:1 (no converter).
All signature extensions are **implementation-detail-free** (windows / laws /
swappable parameters only).

| ID | Issue | Description |
|----|-------|-------------|
| T2 | #54 | Complete the part contracts (signature only): machine↔core correspondence (5 parts), result/projection windows (Reducer/Loader/Processor), seam contracts (reader + writer), busy/in-flight windows (4 parts), unified delta type (P10), joint-port behavior (Allocator, Storage). *(done)* |
| T1 | #55 | `Protocol.v` — generic peer-to-peer protocol template (joint-state machine + phases + `pstep` + `pprogress` + `pcorrect`). Signature + small lemmas. *(done)* |
| T3 | #56 | `ComputeUnit.v` — `ComputeUnitSig` (6 parts + 2 seams as module-type params) + composite machine + representation invariant + core-three unit laws. Signature only. *(done)* |
| T4 | #57 | `MakeComputeUnit` functor: protocol instantiations + controller + schedule + error policy + region linkage; **prove the unit laws from the part contracts** (the guardrail). Concrete + proofs. *(done — composition structure; guardrail proofs split to #65)* |
| T4a | #66 | Mem-backed active-pairs storage + the two extra components: rework `ActivePairsStorageSig` to be backed by (`AllocatorSig` + `MemSig`) — no state of its own, get/save as a wrapper; add a 2nd `AllocatorSig` (active-pairs, e.g. stack) + 2nd `MemSig` (active-pairs, e.g. register-based) to the compute-unit component list; update the loader/processor contracts + #57 adapters. Signature-only. *(done — merged to dev at 6d7a6d2; prerequisite for #65)* |
| T4b | #65 | `MakeComputeUnit` guardrail proofs: implement `cu_step` (drive the parts via the protocol channels), prove `unit_progress` + `one_step_soundness`, package a real `ComputeUnitSig`. Concrete + proofs. |
| T5 | #58 | INet math model: wires unified with rewiring (RHS-only), no isolated nodes, re-establish the dependent results. Planned; done if necessary. |

**Dependencies.** #54 → #56 → #57; #55 → #57 (parallel with #54 — it needs
only the `in_flight` windows from #54). #66 → #65 (the guardrail proofs build
on the settled Mem-backed storage + the two extra components). #58 is
independent of the Arch series (the delta types live in the Arch layer) but
implements the same design decision as #54's P10.

**Conflicts.** #54 touches all six part-sig files (one module per subtask,
sequential). #55 creates `Protocol.v` (new). #56 creates `ComputeUnit.v`
(new). #57 creates the composition module (new). #58 touches `src/INet/`
(`Net.v`, `Rewrite.v`) — no overlap with the Arch files.

**Execution order.** #54 → #55 (starts once #54's in-flight windows land) →
#56 → #57 → #66 (Mem-backed storage + the two extra components) → #65 (the
guardrail proofs, split from #57). #58 is scheduled separately (different
layer; after or in parallel with the Arch series).

## Phase 4 — LTL spec surface (#77, #79, #80)

The concrete LTL layer (#77) makes LTL the specification language for the
co-processor's single-trace temporal properties (safety, bounded liveness,
response). Phase 4 builds the proof automation on top of it (#79) and then
migrates the spec surface to it (#80).

| ID | Issue | Description |
|----|-------|-------------|
| L1 | #77 | Concrete LTL layer over the `Rtl` waveform model: operators + laws (`Ltl.v`) + compute-unit application (`LtlCu.v`). *(done on `feature/77-ltl-layer`; merge gated on S6a)* |
| L2 | #79 | LTL proof-automation layer: `ltl_auto` driver + skeleton tactics (`ltl_always`/`ltl_balways`/`ltl_beven`/`ltl_buntil`/`ltl_leadsto`) + `ltl_simpl` + the `ltl_db` hint database (`LtlTac.v`); validated by rewriting the three `LtlCu` laws to use the tactics. |
| L3 | #80 | LTL as the main frame: full migration of the co-processor's temporal properties (~45–47 lemmas: top laws, per-phase, CU-level trajectory facts, sub-component `*_traj_*` lemmas, B5 statements) to their definitionally-equal LTL forms; applies `ltl_auto`; measures the proof-line reduction. |

**Dependencies.** #77 → #79 → #80 (strict chain; each branch cuts from the
previous). All three are gated on S6a (`baa6f23`) landing on `dev` first
(same gate as #78).

**Conflicts.** #79 touches `Ltl.v` (law completion + notation scope) and
creates `LtlTac.v` + `LtlTacSelfTest.v`; #80 touches `MakeComputeUnit.v`,
`Infra.v`, `LtlCu.v` (statement migration). The only shared file is `LtlCu.v`
(#79 rewrites its three proofs; #80 re-states its laws) — hence the strict
order.

## Dependencies

```
A1 (#14) ──> A3 (#16)
B1 (#17) ──> B2 (#18) ──> B3 (#19) ──> B4 (#20) ──> B5 (#21)
                                   A1,A3 ──────────┘
```

- **A1 → A3**: A3's `raw_splice`/`step` operate on the wire-extended `Net`/`well_formed`/`net_iso` that A1 introduces.
- **B1 → B2 → B3 → B4 → B5**: strict chain (each builds on the prior's memory/control/datapath).
- **B4 needs A1 + A3**: the encoder/decoder convert between the math model (with wires) and the RTL memory; the correspondence lemma relates a B3 reduction to an A3 `step`.
- **B5 needs A1 + A3 + B1–B4**: the correctness theorems use the math model (confluence/unique-NF) and the full RTL unit.

Groups A and B are independent until B4.

## Conflicts / overlapping changes

- **A1 and A3 both touch `src/INet/`**: A1 modifies `Net.v` (record fields, `well_formed`, `net_iso`) and the `mkNet`/`mkWellFormed`/`mkNetIso` call sites in `Rewrite.v`; A3 modifies `Rewrite.v` (`raw_splice`, `step`, confluence). They are **sequential** (A1 → A3), so no concurrent conflict — but A3 must build on A1's committed wire model.
- **B1–B5 all create/extend `src/Arch/`**: B1 creates `Arch/Memory.v`; B2 creates `Arch/Control.v` + the channel in `Arch/Datapath.v`; B3 extends `Arch/Datapath.v` (reducer) + `Arch/Schedule.v`; B4 creates the converter module; B5 creates `Correctness.v`. Strictly sequential, one module-group per task.

## Shared infrastructure

- **A1's wire model** (`nt_wires`, `wf_wires`, `ni_wires`, `wire_tr_reduct`) is consumed by A3 (step carries/mints wires) and B4 (encoder applies the transitive reduction; decoder reads the wires region).
- **B1's four-region memory layout** is the substrate for B2 (stack/status), B3 (reducer reads/writes regions), B4 (encoder/decoder target), B5 (correctness).
- **`Arch.Bram`** (dual-port BRAM, 1-cycle read latency / read-old) and **`Arch.ClockDomain`** (pure clock-domain time) — existing, reused (not redefined) by B1–B5.

## Reusable abstractions (do not reinvent)

- `LamaGraph.Arch.Bram` — dual-port BRAM storage + domain-crossing correctness (task #12).
- `LamaGraph.Arch.ClockDomain` — clock-domain time abstraction (task #12).
- `LamaGraph.INet.{Agent,Net,Rewrite}` — the math model; A1/A3 extend additively, B4 reuses.
- `LamaGraph.Basics` — shared notations/imports (leaf).
- Stdlib `Lists.Permutation`, `Sorting.Mergesort`, `Arith`/`micromega` — already used by `Net.v`/`Rewrite.v`; reuse for the wire extensions.

## Alignment with `docs/design.md`

- `INet/Net.v` (nets, redexes, the rewrite step) ← A1 extends with wires; A3 extends the step.
- `INet/Rewrite.v` (rewrite relation + properties) ← A3.
- `Arch/Memory.v` (net/agent storage, built on Bram) ← B1.
- `Arch/Control.v` (control state and transitions) ← B2 (status region, stack).
- `Arch/Datapath.v` (datapath / rule application) ← B2 (channel), B3 (reducer).
- `Arch/Schedule.v` (scheduling of redex firing) ← B3 (cycle timing).
- `Correctness.v` (Arch execution ≡ INet rewriting) ← B5.
- The converter (encoder/decoder) placement is decided in B4 per `docs/design.md` (likely a new `Arch/Convert.v` or within `Correctness.v`).

Layering preserved: `Basics` (leaf) → `INet` → `Arch` → `Correctness.v`; `INet` never depends on `Arch`.

## Execution order

One task at a time, feature branch per task (per hub for hub-structured work —
see the Phase 2 amendment), merge to `dev` after each:

1. **A1 (#14)** — math-model wires (foundation for A3 and B4). *(done)*
2. **A3 (#16)** — step/confluence with wires. *(done)*
3. **B1 (#17)** — memory layout + managers. *(done)*
4. **B2 (#18)** — channels + stack + status. *(done)*
5. **B3 (#19)** — reducer. *(done)*
6. **Hub A (#33)** — RTL primitive layer (`Rtl.v`). *(done)*
7. **Hub B (#38)** — restructure Arch components on the primitives. *(done)*
8. **Phase 0 (#44)** — prerequisites (cleanup + encoding) for the explicit
   per-cycle machine: extract `Arch/Util.v` (#28), remove dead code, asymmetric
   port-field encoding (#30), BRAM read-data reset + `read_data_at` A9, and the
   `conflict_resolution` lemma. *(done; migration plan in
   `refactor-notes/05-migration-plan.md`)*
9. **Part signatures (#45–#53)** — the modular decomposition
   (`refactor-notes/06-modular-decomposition.md`): the six abstract part
   signatures (Allocator, Reducer, ActivePairsStorage, Loader, Mem,
   ReductionResultProcessor) + the modularity principles (#48). *(done;
   supersedes the single explicit-machine task — the unit is now composed
   from the parts in Phase 3.)*
10. **B4 (#20)** — encoder/decoder + correspondence.
11. **B5 (#21)** — correctness theorems.
12. **T2 (#54)** — complete the part contracts (signature only). *(done)*
13. **T1 (#55)** — peer-to-peer protocol template. *(done)*
14. **T3 (#56)** — the computation-unit signature. *(done)*
15. **T4 (#57)** — the composition structure. *(done; guardrail proofs split
    to #65)*
16. **T4a (#66)** — Mem-backed active-pairs storage + the two extra
    components (2nd allocator, 2nd memory). *(prerequisite for #65)*
17. **T4b (#65)** — the guardrail proofs (`cu_step` + `unit_progress` +
    `one_step_soundness` + `ComputeUnitSig`).
18. **T5 (#58)** — INet math-model cleanup (wires unified, no isolated
    nodes). *(scheduled separately; different layer.)*
19. **L1 (#77)** — concrete LTL layer. *(done on `feature/77-ltl-layer`;
    merge gated on S6a)*
20. **L2 (#79)** — LTL proof-automation layer (`LtlTac.v`).
21. **L3 (#80)** — LTL as the main frame (full migration).

(Group A first, then Group B; within each group, dependency order. This
minimizes context switching and keeps each task's prerequisites on `dev`. The
Phase 2 hubs slot in after B3 — before B4 — without rework. Phase 3 slots in
after the part signatures — before B4/B5, which consume the composed unit.
Phase 4 is a strict chain (#77 → #79 → #80), each gated on the previous
merging, and all gated on S6a.)

## Completion pair: #70 (AgentSizeSig free side) + #65 (guardrail proofs)

**Status (2026-12-28): both complete and merged to `dev`** — #70
(`0487849`, oracle-sized `free_target`) and #65 (`c875e9f`,
phase-aware `rep_inv`, `inv_preservation`, `one_step_soundness`,
`MakeComputeUnitImpl` packaging). Both issues closed manually
(`Closes` fires only on the `dev → main` release merge).

| Order | Issue | Work delivered |
|-------|-------|----------------|
| 1 | #70 | `free_target` from `agent_size.size (agent_tag.tag (pa_label _))` instead of `AgentSizeOne.size tt`; free-side acceptance sweep. Alloc-side sizing was **superseded by #76** (`RhsShapeSig`/`alloc_sizes`), not by `AgentSizeSig`. |
| 2 | #65 | Strengthened `rep_inv` to relate `s` and `N` (address-based, per-write allocation); re-proved `inv_preservation`; proved `one_step_soundness`; packaged a `ComputeUnitSig` implementation. |

**Dependencies.** #70 first: it is small and self-contained (the PF protocol
is already generic in `(base, size)` and all free bounds are size-uniform via
`AllocatorSig.cycle_bound_free_uniform`), and #65's `rep_inv` design can then
state the allocator-consistency component using `agent_size` sizes directly.
#65's `one_step_soundness` terminal argument also needs the free phase to
free oracle-sized targets, which #70 delivers.

**Conflicts.** Both touch `src/Arch/ComputeUnitProto.v` (`free_target` in
#70; none in #65) and `src/Arch/Core.v` (none in #70; `rep_inv` in #65).
Sequential feature branches (`feature/70-free-oracle` → merge → 
`feature/65-guardrail-complete`) avoid any overlap; no shared helper lemmas
are needed between the two.

**Shared infrastructure / reuse.** #70 reuses the existing `PF` requester
(`FreePending (base, size)`), `free1_progress`/`free2_progress`,
`free_traj_phase_inflight`, and `cycle_bound_free_uniform` — no new protocol
machinery. #65 reuses `ReducerSig.result_nodes`/`result_rewire`,
`ReductionResultProcessorSig.nodes_written`/`encode_correct`/
`boundary_pairs_saved`/`no_fabrication`, `MemSig.ryw`, the per-phase
progress lemmas (`CU*`), and `INet.Rewrite.step_intro`/`raw_splice_wf`.
No new modules are needed for #70; #65 adds one packaging module
(`src/Arch/ComputeUnitImpl.v`).

**Open design decisions (to be settled before #65 decomposition is final).**
1. Shape of the strengthened `rep_inv`: phase-indexed representation
   (storage lags during CtlApply/CtlFree) vs. a single "represented net"
   with an in-flight-pair field. See `tasks/detailed_plan_65.md`, 65-S1.
2. Bridge for the `unit_progress` premise gap: the functor's `unit_progress`
   needs `Hrhs_total`/`Hppair`, the signature's does not. Options: add
   `rhs_map_total` to `RhsShapeSig` + a first-output law to `LoaderSig`;
   strengthen `ComputeUnitSig.unit_progress` with the premises; or derive
   `Hppair` from a strengthened `rep_inv` + a new loader correctness law.
   See `tasks/detailed_plan_65.md`, 65-S5.

## Hub #98 — whole-`Arch` proof dedup (complete; #98 stays open)

**Status (2026-12-28): dedup work complete and merged to `dev`** from
`feature/98-arch-dedup` (S1–S13, `tasks/detailed_plan_98.md`):
`CoreDefs` single-sourcing, stay/progress/bridge/first-witness/channel
schemes, hotspot cleanups, and a measured golf pass; final quality gate
(`dune build` + `rocqchk` + `dune build @doc`) green, pinned-law
axiom audit unchanged except the accepted S6 `done_sticky` strengthening.
**#98 itself remains open** as the tracker for the remaining adopted
sub-issues: #89 (partial — `pprogress` and snapshot responders done;
`progress`-transfer / `pcorrect` schemes outstanding), #90 (LTL `Wait`,
code pre-existing on `dev`), and #83 (LTL/CTL unification).
