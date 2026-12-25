# 05 — Step-by-Step Migration Plan

How to get from the current `dev` state to the target design (04), in small,
**independently-verifiable** steps. Every step keeps the build green
(`dune build` + `rocqchk` + `rocqdoc` — the quality gate). Each subtask is
atomic (one feature branch, one commit, merged to `dev`). Cross-refs: D* =
`04-target-design.md`; A*/B*/… = `03-design-details.md`; GI-* =
`02-known-issues.md`.

**Ordering principle:** prerequisites first (cleanup + encoding), then the
machine substrate, then the components, then the correctness (hardest last),
then the B5 properties, then integration. The refinement theorem (Phase 3) is
the riskiest — it is staged as an *incremental* refinement (one phase at a time)
so the proof burden is spread out.

**Branching:** one feature branch per subtask (`feature/<id>-<slug>`), merged to
`dev` after the quality gate. The whole migration is a *task* in the global
plan (call it **B3.5**, inserted between B3 and B4, per the draft §6).

---

## Phase 0 — Prerequisites (cleanup + encoding)

These are **hygiene + encoding** subtasks. They reduce the surface the machine
must refine and fix the semantic warts. None builds the machine; all are
prerequisites.

### S0.1 — Extract `src/Arch/Util.v` (#28)
- **What:** create `LamaGraph.Arch.Util` (bottom of `Arch`, Stdlib-only). Move
  Group A generic nat/bit/list helpers (GI-2) from `Memory`/`Datapath`/
  `Schedule`/`Channel` into it. Delete Group B (Stdlib dupes: `pow2_pos`,
  `mod_lt`, `mul_lt_mono`/`mul_lt_cancel`, `even_2_1pn`/`even_2_1pnl`,
  `In_decomp_app`/`In_app2`, `xorb_false_r`, `range_lt`→`Nat.range`,
  `inb_nat`→`list_elemb`, `rep_pf`→`repeat`, …). Keep Group C local.
- **Files:** new `src/Arch/Util.v` + `dune`; edit `Memory.v`, `Datapath.v`,
  `Schedule.v`, `Channel.v` to `Require Import Util.` and drop the moved/deleted
  helpers.
- **Verify:** build green; the moved lemmas are provable in `Util.v` (Stdlib-only);
  no duplicate generic facts remain.
- **Depends:** nothing. **Detail:** F-1, GI-2, GI-8v.

### S0.2 — Remove dead code
- **What:** remove the orphan `Schedule.v` (or rework into a derived trajectory
  view — D-4); remove `Memory.v` dead public API (GI-8b: `valid_payload`,
  `pf_flag_off`/`pf_type_off`/`pf_addr_off`, `valid_ap_cell`, `valid_type_entry`,
  `ref_type`+`ref_type_sound`); remove `Channel.v` low-value lemmas (GI-8c:
  `chan_dir_cases`, `transfer_cycles_sane`, `tx_start`/`tx_stop`/`tx_data_quiet`);
  drop `Datapath.v` vestigial deps (GI-8d: `Bram`/`mem_update`, `INet.Net`).
- **Files:** `Schedule.v` (delete/rework), `Memory.v`, `Channel.v`, `Datapath.v`,
  `dune`.
- **Verify:** build green; no dangling references; `rocqdoc` renders.
- **Depends:** S0.1 (the `Schedule.v` helpers move to `Util.v` first).
  **Detail:** G-1, D-4, GI-8a/b/c/d.

### S0.3 — #30 asymmetric port-field encoding
- **What:** make the IN-region agent encoding asymmetric: main port (j=0) =
  `(pf_flag, pf_type)` [`1+n` bits]; aux ports (j≥1) = full quadruple
  [`1+n+l+p` bits]. Update `ep_b`→`ep_b_main`/`ep_b_aux`, `agent_bits`,
  `agent_words`, `agent_pf`, `agent_write`, `pack_pf`/`unpack_pf` (main/aux
  variants), `valid_pf`, `in_wf`. Add the **two-case type-recovery** proof
  (DECIDE-7): (1) address-keyed scan over AUX fields only; (2) fallback for the
  residual case via active-pair partner / `ap_hint` / the retained main-port
  `pf_type`.
- **Files:** `Memory.v` (the encoding + type recovery), `Datapath.v` (the
  `agent_pf`/`agent_bits` consumers), `Control.v` (if it touches the encoding).
- **Verify:** build green; the round-trip (`unpack_pack_pf`/`pack_unpack_pf`)
  holds for both main and aux; the two-case type recovery is proved; the IN
  region shrinks by `N·(l+p)` bits (a sizing lemma).
- **Depends:** S0.1. **Detail:** F-2, F-3, GI-3, DECIDE-7.
- **NOTE:** this is the highest-risk prerequisite (it changes the encoding the
  whole machine relies on). Do it carefully and prove the equivalence (M1).

### S0.4 — Resolve the BRAM read-data reset + `read_data_at` A9 inconsistency
- **What:** fix the `read_data` cycle-0 reset quirk (DECIDE-11, GI-4/B8): make
  the reset the uniform sample `m0 (po_raddr op)` (or `None` at cycle 0). Make
  `read_data_at` (multi-domain) `reg_init`-based (GI-8r/B1), consistent with
  `read_data` (shift the multi-domain theorems by one global step).
- **Files:** `Bram.v`.
- **Verify:** build green; the storage theorems still hold (with the shifted
  multi-domain statements); the single-port equivalence (D3) is re-checked.
- **Depends:** nothing (independent of S0.1–S0.3). **Detail:** C-3, C-4.

### S0.5 — Add the `conflict_resolution` lemma (A12)
- **What:** characterize the observable outcome of a same-cycle same-address
  write conflict (the `apply_ops` "later overrides" rule) — a small
  `conflict_resolution` lemma (GI-8s/B2).
- **Files:** `Bram.v`.
- **Verify:** build green; the lemma states the priority outcome.
- **Depends:** nothing. **Detail:** C-5.

---

## Phase 1 — The machine substrate (channel extensions)

The machine does **back-to-back** transfers, so the channel needs stream-level
conformance. These subtasks extend the channel (and settle its duplex mode).

### S1.1 — Channel stream-level conformance (DECIDE-4)
- **What:** extend the channel conformance from single-transfer to **stream**
  (back-to-back transfers). Prove that a sequence of transfers, driven by a
  request *stream* waveform, is cycle-accurate (each transfer's rx output is the
  sent value, at the right cycle).
- **Files:** `Channel.v`.
- **Verify:** build green; the stream conformance lemma holds (induction over
  consecutive transfers, reusing the single-transfer `tx_fsm_conformance`/
  `rx_fsm_conformance` as the step).
- **Depends:** S0.1, S0.2. **Detail:** A-3, E-5, GI-8e/C5.
- **NOTE:** this is a prerequisite for the machine (the machine's scheduler
  issues back-to-back transactions).

### S1.2 — Settle the channel duplex mode (G-2, DECIDE-1)
- **What:** decide the channel's duplex mode. If the bus is full-duplex, drop the
  inert `ch_dir` field (+ `chan_dir` + `chan_dir_cases`). If half-duplex (one
  direction at a time), model the direction-control-line arbitration in the
  channel FSM.
- **Files:** `Channel.v`.
- **Verify:** build green; the channel FSM reflects the chosen duplex mode.
- **Depends:** S1.1. **Detail:** G-2, A-2.
- **NOTE:** this interacts with the request/response protocol (S1.3). A
  half-duplex bus makes a read = send address (tx) → switch → receive data (rx),
  which is slower but simpler to arbitrate.

### S1.3 — The request/response protocol (A-3, DECIDE-2)
- **What:** define the channel transaction framing: an opcode (read/write/pop/
  push/error) + address [+ data]; a multi-word read is a *sequence* of
  single-word transactions; OOM is an error opcode. Specify the framing as a
  waveform (A13) and prove its correctness (the rx reconstructs the framed
  request/response).
- **Files:** `Channel.v` (or a new `src/Arch/Proto.v` if it grows).
- **Verify:** build green; the framing round-trips (the rx reconstructs the
  framed value); the OOM opcode is detectable.
- **Depends:** S1.1, S1.2. **Detail:** A-3, DECIDE-2.
- **NOTE:** this is the biggest new *protocol* design. Pin the exact framing
  (opcode width, address width, data framing) before implementing.

---

## Phase 2 — The modules (the fresh design)

Build the machine's **modules**, each with a fixed interface and a proved
combinational core, verified in isolation (unit-level, against its contract)
before composition. The module interfaces and contracts are in
`06-modular-decomposition.md`.

### S2.1 — The parameterized modules (reducer core, allocator, APM, memory)
- **What:** the four parameterized modules, each with a fixed interface and a
  proved contract:
  - **Reducer core** (pure): computes the abstract splice, emits the
    `SpliceDesc` (DECIDE-12). Implementation: `raw_splice`.
  - **Allocator**: manages the free-lists (`in_free`/`wires_free`/`types_free`).
    Implementation: first-fit.
  - **Active-pair mgr**: the active-pairs stack. Implementation: LIFO.
  - **Memory module**: wraps `Bram` behind the `read(region, idx)` /
    `write(region, idx, v)` interface (the request→port-op translation that was
    the "memory unit"); the bus is the `Channel` extended to stream
    conformance (S1.1) + the request/response protocol (S1.3).
- **Files:** new `src/Arch/ReducerCore.v`, `src/Arch/Allocator.v`,
  `src/Arch/ActivePairMgr.v`, `src/Arch/MemModule.v`; `Channel.v` (extended).
- **Verify:** build green; each module's combinatorial core is pure (A1); each
  module's contract lemmas hold — reducer core: applying the `SpliceDesc` to
  `N` yields a net isomorphic to `raw_splice`'s output; allocator: fresh idx +
  well-formed free-list; APM: height invariant + LIFO discipline; memory:
  read/write via the `Bram` storage theorems.
- **Depends:** S0.3 (the asymmetric encoding), S0.4, S0.5, S1.1, S1.2, S1.3.
  **Detail:** 06 §2–§5, DECIDE-12/13/15.
- **NOTE:** build each module in its own subtask if needed (one per module) so
  each is verifiable in isolation.

### S2.2 — The scheduler (the fixed combinator)
- **What:** the scheduler: the reducer FSM that sequences the phases (idle →
  load pair → load agents → apply rule → write result → update stack), wires the
  modules, and detects quiescence/success. It is the *composition*, not a
  swappable policy (DECIDE-16).
- **Files:** new `src/Arch/Scheduler.v`.
- **Verify:** build green; the scheduler's combinatorial core is pure (A1);
  unit lemmas: each phase's transition is correct.
- **Depends:** S2.1. **Detail:** 04 §1/§2, DECIDE-16.

### S2.3 — The machine state + combinational core
- **What:** the `MachineState` record (scheduler + allocator + APM + memory +
  bus) and the `machine_next` combinational core (the composition of the module
  cores, wired by the scheduler, 04 §3). Pure, time-free (A1).
- **Files:** new `src/Arch/Machine.v`.
- **Verify:** build green; `machine_next` is pure (A1); a unit lemma: one
  `machine_next` step updates each module correctly (the composition is
  correct).
- **Depends:** S2.1, S2.2. **Detail:** 04 §3.

### S2.4 — The sequential lifting
- **What:** `machine_at := unfold st0 machine_next (sig_const ())` (the one
  sequential primitive, A2/A3). The machine trajectory.
- **Files:** `src/Arch/Machine.v`.
- **Verify:** build green; `machine_at 0 = st0` and `machine_at (S k) =
  machine_next (machine_at k)` (the unfolding laws, by `Rtl.unfold_0`/
  `unfold_step`).
- **Depends:** S2.3. **Detail:** 04 §4.

---

## Phase 3 — The correctness (the refinement, HARDEST)

The refinement theorem is the A11 payoff and the riskiest part. It is staged as
an **incremental refinement**: prove the machine does ONE phase correctly, then
two, …, then the whole step. This spreads the proof burden.

### S3.1 — The quiescence predicate + characterization
- **What:** define `quiescent : MachineState -> Prop` (scheduler PhIdle ∧ tx
  idle ∧ rx idle/done ∧ no BRAM write pending, A10). Prove the characterization:
  the machine is quiescent exactly at step boundaries.
- **Files:** `src/Arch/Machine.v`.
- **Verify:** build green; the quiescence predicate is a state predicate (A10);
  the characterization lemma holds.
- **Depends:** S2.4. **Detail:** E-3, D§6.

### S3.2 — The simulation invariant
- **What:** the invariant that relates the machine trajectory to the logical
  step: "at cycle `t`, the machine's (phase, accumulated data, memory)
  corresponds to the logical step's (phase, partial result, memory)." This is
  the backbone of the refinement proof.
- **Files:** `src/Arch/Machine.v` (or a new `src/Arch/Refine.v`).
- **Verify:** build green; the invariant holds at cycle 0 (the quiescent
  initial state) and is preserved by `machine_next` (the step case).
- **Depends:** S3.1. **Detail:** E-2.
- **NOTE:** this is the heaviest proof. The invariant must be strong enough to
  drive the refinement but weak enough to be preservable. Iterate on its form.

### S3.3 — The incremental refinement (one phase at a time)
- **What:** prove the machine refines `reduce_step` **phase by phase**:
  - S3.3a: PhIdle → PhLoadPair (the pop is correct).
  - S3.3b: PhLoadPair → PhLoadAgents (the agent loads are correct).
  - S3.3c: PhLoadAgents → PhApplyRule (the rule lookup is correct).
  - S3.3d: PhApplyRule → PhWriteResult (the RHS splice is correct).
  - S3.3e: PhWriteResult → PhUpdateStack (the stack update is correct).
  - S3.3f: PhUpdateStack → PhIdle (the step is done, quiescent).
  Each sub-lemma: "starting from the quiescent state at the phase boundary, the
  machine executes the phase and reaches the next phase boundary, with the
  memory/status matching the logical phase's result."
- **Files:** `src/Arch/Refine.v`.
- **Verify:** build green; each phase-refinement lemma holds (by the simulation
  invariant + the component unit lemmas + the channel/BRAM conformance).
- **Depends:** S3.2. **Detail:** E-1, E-2, D§6.
- **NOTE:** the off-by-one from the apply-rule phase's cycle cost (D-3) must be
  pinned down here so the count matches `step_cycles`.

### S3.4 — The full refinement theorem
- **What:** compose the phase-refinement lemmas into the full refinement
  theorem: "starting from a quiescent state, the machine executes exactly one
  logical `reduce_step` and reaches a quiescent state after exactly
  `step_cycles` ticks, with the memory/status matching the logical result"
  (D§6, A11).
- **Files:** `src/Arch/Refine.v`.
- **Verify:** build green; the refinement theorem holds; the trajectory length
  EQUALS `step_cycles` (the A11 payoff — the count is a theorem, not an
  assertion).
- **Depends:** S3.3. **Detail:** E-1, D§6, D-2.

### S3.5 — Data integrity + no-in-flight-at-success
- **What:** prove data integrity (the rx reconstructs the tx value; a write is
  observed by a later read) by composing `Channel.transfer_correct` + the
  `Bram` storage theorems + the stream conformance (S1.1). Prove
  no-in-flight-at-success: at the first `st_succeeded` tick, the quiescence
  predicate holds (B5 property 10).
- **Files:** `src/Arch/Refine.v`.
- **Verify:** build green; the data-integrity and no-in-flight lemmas hold.
- **Depends:** S3.4. **Detail:** E-5, E-3, D§6.

---

## Phase 4 — The B5 per-cycle properties

Now stateable (A10) as trajectory predicates. Prove them.

### S4.1 — Progress
- **What:** prove Progress: `∀ t, ∃ t' ≥ t, t' - t ≤ K ∧ a reduction completes
  at t'` (a reduction completes = the scheduler returns to PhIdle with the
  reduction count incremented). `K` = the worst-case step length.
- **Files:** `src/Arch/Progress.v` (or `Refine.v`).
- **Verify:** build green; the Progress lemma holds.
- **Depends:** S3.4. **Detail:** E-4, D§7.
- **NOTE:** clarify whether `K` is a fixed constant (the worst-case step) or a
  per-step bound (E-4).

### S4.2 — Status stability
- **What:** prove Status stability: the status waveform is `in_progress^k · T^ω`
  over any execution.
- **Files:** `src/Arch/Progress.v`.
- **Verify:** build green; the Status-stability lemma holds.
- **Depends:** S3.4. **Detail:** E-4, D§7.

### S4.3 — No-in-flight-at-success (if not done in S3.5)
- **What:** (covered in S3.5; this is a placeholder if it is split out.)
- **Depends:** S3.5. **Detail:** E-4, D§7.

---

## Phase 5 — Integration + documentation

### S5.1 — Wire the machine into the correctness layer (B4)
- **What:** connect the machine to the B4 correspondence (the machine's memory
  encoding ↔ the `INet` reference model). The refinement theorem (S3.4) + the
  encoding equivalence (S0.3, M1) give the bridge.
- **Files:** `src/Correctness.v` (or the B4 module).
- **Verify:** build green; the B4 correspondence holds via the machine.
- **Depends:** S3.4, S0.3. **Detail:** D§8.

### S5.2 — Update the module headers / rocqdoc
- **What:** write the headers for the new modules (Scheduler, ReducerCore,
  Allocator, ActivePairMgr, MemModule, Machine, Refine) explaining the design
  decisions (DECIDE-*) — the rendered code is the spec (self-contained, H-3).
  Update the `Datapath.v` header to rename
  `reduce_step` as the **functional abstraction** (resolving the P3 misnomer,
  G-6).
- **Files:** the new modules' headers, `Datapath.v` header.
- **Verify:** `rocqdoc` renders; the headers are self-contained.
- **Depends:** S2.1–S3.5. **Detail:** H-3, G-6.

### S5.3 — Record the descoping + update #13/#21
- **What:** record the silent descoping in `docs/design.md` + a comment on #19
  (H-1). Update the hub (#13) / B5 (#21) to reflect that the per-cycle
  properties are now proved about the explicit machine (H-2).
- **Files:** `docs/design.md`, issue comments.
- **Verify:** the decision record exists; #13/#21 are updated.
- **Depends:** S3.4 (the refinement is proved). **Detail:** H-1, H-2.

---

## Dependency graph (summary)

```
S0.1 (Util.v) ─┬─► S0.2 (dead code) ─► S1.1 (stream conformance) ─► S1.2 (duplex) ─► S1.3 (protocol)
               └─► S0.3 (#30 encoding)                                              │
S0.4 (reset) ─────────────────────────────────────────────────────────────────────┤
S0.5 (conflict) ───────────────────────────────────────────────────────────────────┤
                                                                                     ▼
                                                              S2.1 (modules) ◄───────┤
                                                              S2.2 (scheduler) ◄─────┘
                                                                      │
                                                                      ▼
                                                              S2.3 (machine_next)
                                                                      │
                                                                      ▼
                                                              S2.4 (machine_at)
                                                                      │
                                                                      ▼
                                                              S3.1 (quiescence)
                                                                      │
                                                                      ▼
                                                              S3.2 (sim invariant)
                                                                      │
                                                                      ▼
                                                              S3.3 (incr refine)
                                                                      │
                                                                      ▼
                                                              S3.4 (full refine)
                                                                      │
                                                                      ▼
                                                              S3.5 (data integrity)
                                                                      │
                                                                      ▼
                                                        S4.1/S4.2 (B5 properties)
                                                                      │
                                                                      ▼
                                                        S5.1/S5.2/S5.3 (integration)
```

## Risk register

| Risk | Where | Mitigation |
|---|---|---|
| The `SpliceDesc` shape leaks `raw_splice` internals across the membrane | S2.1 | DECIDE-12 is LOCKED (the 4-field delta, no `kept`); the reducer core's contract (the `SpliceDesc` applied to `N` is isomorphic to `raw_splice`'s output) is the check. |
| The modular contracts are too weak to drive the implementation-independent refinement | S2.1/S3.2 | Iterate on the contract form; 04 §6 requires the contracts to be precise enough that the refinement holds for *any* conforming implementation. |
| The refinement proof is intractable (heavy simulation invariant) | S3.2/S3.3 | Stage it incrementally (one phase at a time); iterate on the invariant's form; the module unit lemmas + channel/BRAM conformance are the building blocks. |
| #30's two-case type recovery is subtle | S0.3 | Prove the equivalence (M1) carefully; the residual case is the tricky part — pin DECIDE-7 first. |
| The request/response protocol framing is underspecified | S1.3 | Pin the exact framing (opcode/address/data widths) BEFORE implementing; specify it as a waveform (A13). |
| The apply-rule phase's cycle cost causes an off-by-one | S3.3 | Pin D-3 (1 cycle vs fused) early; the refinement count must match `step_cycles`. |
| The channel stream conformance is hard (back-to-back) | S1.1 | Reuse the single-transfer conformance as the induction step; the transfers are independent (no overlap). |
| The read-latency placement changes `step_cycles` | D-1 | Use the recommended resolution (subsumed into the channel protocol) so `step_cycles` is unchanged. |
