# Arch → Rtl Migration: Design & Analysis (temp workspace)

**Task:** design a fresh, clean, strong step-by-step migration of the `Arch`
layer onto the `Rtl` basic primitives — closing the two-layer gap (making the
`Bram`/`Channel`/`ClockDomain` per-cycle layers *live* inside an explicit
per-cycle machine that refines `reduce_step`) — plus the full list of design
details to discuss/clarify/redesign. Incorporates issues **#28** (shared
`Util.v`) and **#30** (asymmetric port-field encoding).

**Constraint honored:** NO source code was modified. Everything below is
analysis/design, logged to temp files so nothing is lost.

**Status of the codebase:** `dev` is at `f6f7b59` — Hub A (#33), Hub B (#38),
and **Phase 0 (#44)** (prerequisites: `Util.v`/#28, dead-code removal,
asymmetric port-field encoding/#30, BRAM read-data reset + A9,
`conflict_resolution`) are complete and merged. `Rtl.v`/`Bram.v`/`Channel.v`
are restructured on the `Rtl` primitives. The **allocator** abstract interface
is designed (locked, `07-allocator.md`) and its signature is being implemented
(#45). The next task in the global plan is the **explicit per-cycle machine**
(draft in `docs/explicit-datapath-machine.md` §6).

---

## Files

| File | What it is |
|---|---|
| `00-context.md` | Task framing, the two-layer gap, the `Rtl` primitive inventory, #28/#30, the guardrails (A1–A13/P1–P3/M1–M2), the target layout, the file inventory. |
| `01-current-state.md` | Per-file deep analysis (Schedule, Channel, Bram, Datapath, Memory): public API, the logical-vs-per-cycle split, local helpers, design smells. **The evidence base.** |
| `02-known-issues.md` | Every known defect the redesign must absorb (not carry forward): GI-1 (two-layer gap, MASTER), GI-2 (#28), GI-3 (#30), GI-4 (read-reset quirk), GI-5 (status encoding), GI-6 (misnomer), GI-7 (open questions), GI-8 (smells from the file analyses), GI-9 (reduction/allocation coupling in `rd_write_result`). |
| `03-design-details.md` | **Deliverable 3** — ALL design details to discuss/clarify/redesign, grouped by theme (A–I), each with the question, the evidence, and a recommendation. `[BLOCKING]` items gate the design. |
| `04-target-design.md` | **Deliverable 1** — the strong clean target design: the explicit per-cycle machine on the `Rtl` primitives, **decomposed into independent modules** (allocator, reducer core, active-pair mgr, scheduler, memory, bus) with fixed interfaces and parameterized implementations, composed as a synchronous datapath of waveform transformers; the **implementation-independent** refinement theorem, quiescence, the B5 properties, what's new vs reused, and the key decisions (DECIDE-1…16). |
| `05-migration-plan.md` | **Deliverable 2** — the step-by-step migration plan: 6 phases (prerequisites → substrate → components → correctness → B5 → integration), atomic verifiable subtasks (S0.1…S5.3), a dependency graph, and a risk register. |
| `06-modular-decomposition.md` | The **module-level** design that 04 is built on: the six modules' interfaces, contracts, and the `SpliceDesc` membrane between the reducer core (abstract) and the allocator (concrete); the forks DECIDE-12…16 (12/13/15 locked, 14/16 open). |
| `07-allocator.md` | The **allocator module** design (locked 2026-12-03): the abstract `AllocatorSig` interface (one interface, swappable internals), the six-law contract (contiguous-run `adequate`), the data / allocator-metadata split (DECIDE-13), one block-allocator with regions as a parameter (DECIDE-15), the no-spurious-OOM separation, and the largest-contiguous-run room-semantics direction (reformulation deferred). |
| `08-reducer.md` | The **reducer module** design (locked 2026-12-03): the abstract `ReducerSig` interface (single pure operation, no state), the prepared agent (full decoded agent), the 3-field result (no `freed`), the range bases (aligned with the allocator), the five-law contract + the deferred `soundness` law, and the ⚑ points for future discussion. |
| `09-active-pairs-storage.md` | The **active-pairs storage** design (locked 2026-12-04, reworked task #66): the abstract `ActivePairsStorageSig` interface (one interface, swappable internals), the order-agnostic bag contract (DECIDE-AP1), the multiset window (DECIDE-AP2), the capacity as the allocator's region size (DECIDE-AP3, revised), the two-port Mealy machine (DECIDE-AP4), the backing by the active-pairs allocator + memory (DECIDE-AP5), and the eight-law contract. |
| `10-active-pairs-loader.md` | The **active-pairs loader** design (locked 2026-12-04): the abstract `LoaderSig` interface (one interface, swappable internals), the out-of-reducer preparer role (DECIDE-L1), the single pure operation (DECIDE-L2), the reader as an external module (DECIDE-L3), orientation by agent type (DECIDE-L4), the Moore machine with a result window (DECIDE-L5), the `PreparedAgent` move to `Agent.v` (DECIDE-L6), and the three-law contract. |
| `11-memory.md` | The **memory reader/writer** design (locked 2026-12-04): the abstract `MemSig` interface (one interface, swappable internals), the two-port Mealy machine with the held-request handshake (DECIDE-M7), the generic word type (DECIDE-M2), the latencies as parameters (DECIDE-M3), the contents window (DECIDE-M4), no default value (DECIDE-M5), all addresses valid (DECIDE-M6), read-at-complete / read-old (DECIDE-M8), and the full-case RYW law (DECIDE-M9). |
| `12-reduction-result-processor.md` | The **reduction-result processor** design (locked 2026-12-05): the abstract `ReductionResultProcessorSig` interface (one interface, swappable internals), the delta-applier + encoding-boundary + boundary-detector role (DECIDE-P1), the two seams — the pure as-is writer + the reused storage (DECIDE-P2), the symmetric input re-encoded at the boundary (DECIDE-P3), the exact main-port→main-port boundary detection on the symmetric form (DECIDE-P4), and the Moore machine with the seven relational laws (DECIDE-P5). |
| `13-part-contracts.md` | The **part-contracts completion** design (locked 2026-12-05): the six extensions that complete the part contracts so the computation-unit composition (#56/#57) is provable **black-box from the part contracts** (the guardrail) — P1 machine↔core correspondence (5 parts), P2 result/projection windows (3 parts), P3 seam contracts (both seams), busy/in-flight windows (4 parts, the A10 quiescence predicate), P10 unified delta type (wires unified with the rewiring), and F joint-port behavior (Allocator + Storage); the implementation-detail-free constraint (windows / laws / swappable parameters only — never a mechanism); and the per-part extension list. |
| `14-protocol.md` | The **peer-to-peer protocol template** design (locked 2026-12-05): the abstract `RequesterSig`/`ResponderSig` role interfaces, the fixed-construction protocol functor (`pstep` over the joint state + phase, `pprogress`/`pcorrect` derived from the responder's contract), the per-port `in_flight` revision, and the serialized-for-v1 scope. |
| `15-compute-unit.md` | The **computation-unit signature** design (locked 2026-12-05, reworked task #66): the `cu_status` type, the `ComputeUnitSig` module type (6 parts + 2 seams + 2 active-pairs components as module-type params, opaque composite state, scheduler-driven `step`, status window), the representation invariant (P4), and the core-three unit laws (progress / one-step soundness / invariant preservation) as guardrails discharged in #57. |
| `16-composition.md` | The **composition functor** design (locked 2026-12-07): the `MakeComputeUnit` functor (controller FSM, protocol instantiations, composite machine), the unique-handling law (option a), the adapter-as-functor pattern, the representation invariant, and the three guardrail proofs (progress / one-step soundness / invariant preservation) discharged black-box from the part contracts. |

---

## The three deliverables, in one paragraph each

**1. Target design (04).** The machine is a *synchronous datapath* composed of
*waveform transformers*, **decomposed into independent modules with fixed
interfaces and parameterized implementations** (module-level detail in 06): a
**scheduler** (the fixed combinator / reducer FSM) wires an **allocator**
(free-list management), a **reducer core** (the pure abstract splice, emitting
the `SpliceDesc`), an **active-pair manager** (the stack), the REUSED **memory**
(`Bram`), and the REUSED **bus** (`Channel`). The `SpliceDesc` is the membrane
between the reducer core (abstract, `INet` level) and the allocator (concrete,
`Arch` level) — this is what breaks the reduction/allocation coupling (GI-9)
that the earlier monolithic controller welded together. The combinational core
(`machine_next`) is pure and time-free (A1); the sequential lifting
(`machine_at`) is the one generic `Rtl.unfold` (A2/A3). The **refinement
theorem** is stated against the modules' *contracts*, so it is
**implementation-independent** — it holds for any allocator/reducer that meets
its contract: from a quiescent state, the machine executes one logical step and
returns to quiescence after exactly `step_cycles` ticks, with the memory/status
matching. "Cycle-accurate" becomes a *proved property of the trajectory* (A11),
and B5's per-cycle properties (Progress, Status stability, No-in-flight-at-
success) become *stateable* (A10). #28 (Util.v) and #30 (asymmetric port fields)
are folded in as prerequisites.

**2. Migration plan (05).** Six phases of atomic, build-green subtasks:
**Phase 0** prerequisites (S0.1 Util.v/#28, S0.2 dead code, S0.3 #30 encoding,
S0.4 BRAM reset fix, S0.5 conflict lemma); **Phase 1** the channel substrate
(S1.1 stream conformance, S1.2 duplex mode, S1.3 request/response protocol);
**Phase 2** the modules (S2.1 the parameterized modules — reducer core /
allocator / APM / memory, S2.2 scheduler, S2.3 `machine_next`, S2.4
`machine_at`); **Phase 3** the correctness (S3.1
quiescence, S3.2 simulation invariant, S3.3 *incremental* refinement one phase
at a time, S3.4 full refinement theorem, S3.5 data integrity + no-in-flight);
**Phase 4** the B5 properties (S4.1 Progress, S4.2 Status stability);
**Phase 5** integration + docs (S5.1 B4 wiring, S5.2 headers/rocqdoc, S5.3
record the descoping + update #13/#21). The refinement (Phase 3) is the
riskiest and is staged incrementally to spread the proof burden.

**3. Design details (03).** ~45 items across 9 themes: **A** overall
architecture (component decomposition, channel role, the request/response
protocol, autonomy, clock domain, static-vs-dynamic); **B** the scheduler
(phase set, in-flight context, how it drives/consumes the bus, quiescence and
success detection); **C** the memory module + BRAM (its state/protocol,
multi-region, the read-reset quirk, the `read_data_at` A9 inconsistency,
conflict resolution); **D** timing (read-latency placement — the single most
important decision, the cycle count emerging from the trajectory, the
apply-rule off-by-one, `Schedule.v`'s fate); **E** correctness (the refinement
statement, the simulation invariant, quiescence/no-in-flight, the B5
properties, data integrity); **F** #28/#30 (the Util.v grouping, the asymmetric
encoding + two-case type recovery, the scheduler's impact); **G** cleanup (dead
code, the inert `ch_dir`, over-strong hypotheses, dead parameters, duplication,
the misnomer); **H** documentation/process (record the descoping, update
#13/#21, the module headers); **I** the modular decomposition (the module-level
forks: `SpliceDesc` shape, state ownership, bus vs shared state, granularity,
scheduler's status — DECIDE-12…16).

---

## The 16 key decisions (DECIDE-*, detail in 03/04)

1. **Bus role** → the fabric between the scheduler-driven modules and the memory.
2. **Request/response protocol** → opcode + address [+ data]; multi-word reads
   as a sequence; OOM as an error opcode.
3. **Multi-region BRAM** → one `PortOp` list per cycle (region = address space).
4. **Channel conformance** → extend to **stream** (back-to-back) level.
5. **Clock domain** → **single** for now (multi-domain is a parameterization).
6. **Static vs dynamic domain** → keep the **dynamic** `ClockDomain` embedding.
7. **#30 residual-case type recovery** → aux-field scan, else active-pair
   partner / `ap_hint`, else the retained main-port `pf_type`.
8. **Read-latency placement** → **subsumed into the channel protocol** (keeps
   `step_cycles` unchanged).
9. **OOM mid-step** → **pre-check availability** (credit-based), no rollback.
10. **Status encoding** → the status is a **register**; pin the physical
    encoding.
11. **BRAM read-data reset** → resolve the `m0 0` quirk (uniform sample or
    `None` at cycle 0).
12. **`SpliceDesc` shape** → **LOCKED:** the 4-field delta record (new_agents /
    rewired / new_wires / freed) — no `kept`; O(local) across the membrane,
    keeps `raw_splice`'s internals private.
13. **State ownership** → **LOCKED:** modules own their state (allocator owns
    `AllocState`; data / allocator-metadata split). Detail in `07-allocator.md`.
14. **Bus vs shared state** → bus as a real module (waveform transformers, A7/A8). *(open)*
15. **Granularity** → **LOCKED:** one block-allocator (regions are a `RegionCfg`
    parameter); AP is a separate stack; one Reducer core. Detail in `07-allocator.md`.
16. **Scheduler's status** → the fixed combinator (the composition, not a
    swappable policy).

## The master structural problem (GI-1)

The `Arch` layer is **two disconnected layers** joined only by a scalar
cycle-count formula. **Layer 1** (per-cycle primitives: `Bram`/`Channel`/
`ClockDomain`/`Rtl`) is proved but **dead** w.r.t. the machine. **Layer 2**
(the logical machine: `reduce_step`) is a big-step function of five
*instantaneous* phases that reads/writes memory with zero latency; the
`Channel` is used only for the scalar `step_cycles`. There is **no per-cycle
trajectory**, so "cycle-accurate" is only a count, and B5's per-cycle
properties aren't stateable. The redesign **closes this gap**: the per-cycle
layers become *live* inside an explicit per-cycle machine that refines
`reduce_step`.
