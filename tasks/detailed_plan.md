# Detailed Plan — Task #65: `MakeComputeUnit` guardrail proofs

## Context

Task #65 implements the guardrail proofs for the compute unit: a real `cu_step`
(drive the active part via the protocol channels each cycle), `unit_progress`,
`one_step_soundness`, and a real `ComputeUnitSig` packaging (all three core laws
proved, `init` made concrete). #66 (Mem-backed storage + the two extra
components) is the merged prerequisite.

**Standing user directive (#65):** preserve signatures (including the compute
unit) as abstract as possible — the properties are guardrails, not an
implementation proposal. No shared storage; the compute unit is combined from
abstract modules; all memory operations go through the `Mem` signature
(read/write).

## Locked design decisions (user, 2026-12-07)

The `Proto*` functors from #57 take the per-transaction values (storage/reader
init states, reducer inputs, boundary pair) as **fixed packaging modules**
(`S0Of` / `ReducerInit` / `AddrPair`). In a multi-transaction machine these
values change every transaction and are only available at runtime, and Rocq
module functors cannot take term parameters — so the `Proto*` functors cannot be
instantiated per-transaction as-is. Two decisions resolve this:

- **D1 — Generalize the `Proto*` functors.** The per-transaction values become
  part of the **joint state** (not fixed packaging modules). The adapters'
  `resp_valid` / `consume` key on the **transaction-start state** (a snapshot
  carried in the joint state), not on a fixed `S0.s0`. The `MakeProtocol`
  template is re-derived for the standalone `Proto*` functors (the `pprogress` /
  `pcorrect` proofs are re-done). A `ProtoFree` is added (the free protocol: a
  small aux-state requester presenting `Some (base, size)` twice + the existing
  `MakeFreeResponder`).
- **D2 — `pstep` takes the part state.** `cu_state` carries each **live** part
  state **exactly once**. The `Proto*` joint state carries only the **protocol
  phase + the requester aux state + the per-transaction snapshot** (a frozen
  copy of the transaction-start part state — **not** the live part state).
  `pstep` is a function of **(joint state, live part state)** that computes the
  next joint state (and the input to present on the responder's port); `cu_step`
  drives the part transitions **separately** (applying that input to the part's
  `step`). No duplication of the live part state across protocols; the
  storage/allocator state is reachable from two protocols only via the live
  copy in `cu_state`.

**Consequence for the adapters:** the `RequesterSig` adapters' `t` no longer
*wraps* the part's machine state (e.g. the loader requester's `t` becomes
`NotLoaded | Loaded` rather than `NotLoaded | Loaded of Loader.state`); the
part's machine state lives in `cu_state` and is advanced/initialized by
`cu_step`. The `ResponderSig` adapters' `resp_valid` keys on the snapshot
(transaction-start part state) carried in the joint state.

## Per-transaction values (the snapshot)

| Protocol | Snapshot (per-transaction values) |
|---|---|
| `ProtoGet`  | storage state at tx-start + reader state at tx-start |
| `ProtoAlloc`| allocator state at tx-start + reducer inputs `(pa1, pa2, n)` |
| `ProtoSave` | storage state at tx-start + boundary pair `(a1, a2)` |
| `ProtoFree` | allocator state at tx-start + `(base, size)` |

The part-state entries are **frozen copies** taken when the transaction begins;
the non-part-state entries (reducer inputs, boundary pair, `(base, size)`) are
carried directly.

## Subtasks

Each subtask is an atomic increment that compiles under `dune build` (zero
`Admitted`/`Abort`). Order respects the dependency chain.

### S1 — Rework the adapters + generalize `ProtoGet` (establish the pattern) `[done]` bc64c46
- Rework the `RequesterSig` adapters (`MakeLoaderRequester`,
  `MakeReducerRequester`, `MakeProcessorRequester`): `t` no longer wraps the
  part's machine state; `step` no longer advances it; `consume` transitions the
  aux state **and exposes the transaction result** (the loaded pair / allocated
  base / reduction inputs) so `cu_step` can initialize the dependent part in a
  later subtask.
- Rework the `ResponderSig` adapters (`MakeGetResponder`, `MakeAllocResponder`,
  `MakeSaveResponder`, `MakeFreeResponder`): `resp_valid` keys on the
  transaction-start snapshot (a parameter of the adapter / joint state), not a
  fixed `S0.s0`. Drop the `S0 : S0Of _` packaging-module param.
- Generalize **`ProtoGet`** (snapshot: storage state at tx-start + reader state
  at tx-start): the per-transaction values are part of the joint state (drop the
  `S0Of` packaging-module params); `pstep` takes the live part state as an
  argument and returns the next joint state + the responder-port input. Re-prove
  `pprogress` / `pcorrect` for `ProtoGet`. **This establishes the pattern** for
  the other protocols.
- **Gate:** `dune build` green. `ProtoAlloc` / `ProtoSave` still use the old
  fixed-packaging form for this increment (reworked in S2); the `S0Of` /
  `ReducerInit` / `AddrPair` packaging modules are kept until S2 drops them.

### S2 — Generalize `ProtoAlloc` / `ProtoSave` + add `ProtoFree` `[done]` 177f9df
- Generalize **`ProtoAlloc`** (snapshot: allocator state at tx-start + reducer
  inputs `(pa1, pa2, n)`) and **`ProtoSave`** (snapshot: storage state at
  tx-start + boundary pair `(a1, a2)`) following the `ProtoGet` pattern from S1.
  Re-prove `pprogress` / `pcorrect` for each.
- Add **`ProtoFree`** (snapshot: allocator state at tx-start + `(base, size)`):
  a small aux-state requester (presents `Some (base, size)` twice, for Free1 and
  Free2) + the existing `MakeFreeResponder`. Prove its `pprogress` / `pcorrect`.
- Drop the now-unused `S0Of` / `ReducerInit` / `AddrPair` packaging modules (and
  the old fixed-packaging `ProtoAlloc` / `ProtoSave`).
- **Gate:** `dune build` green. All four `Proto*` functors are now generalized.

### S3 — Rework `cu_state` to carry protocol-local state `[done]` ca5a885
- Extend `cu_state` with the protocol-local state: the generalized `Proto*`
  joint state for the **active** protocol (phase + requester aux + snapshot).
  The live part states (`cu_alloc`, `cu_stor`, `cu_load`, `cu_red`, `cu_proc`,
  `cu_mem`) are carried **once** each.
- Update `cu_init` to initialize the protocol-local state (the controller starts
  in `CtlIdle`; the active protocol's joint state is in its initial phase).
- Replace the five `false`-placeholder completion predicates
  (`ctl_get_done`, `ctl_alloc1_done`, `ctl_alloc2_done`, `ctl_free1_done`,
  `ctl_free2_done`) with real definitions in terms of the protocol-local state
  (the protocol phase reached `Done` / the aux state indicates completion).
- **Gate:** `dune build` green. `cu_step` remains the phase-advance placeholder
  for this increment.

### S4 — Implement `cu_step` (drive the active part) `[done]` b3d18f0
- `cu_step` drives the **active** part each cycle: for a protocol phase
  (`CtlGet`, `CtlAlloc1`, `CtlAlloc2`, `CtlFree1`, `CtlFree2`, `CtlSave`) it
  applies the generalized `pstep` (computing the next joint state + the
  responder-port input) and steps the responder part with that input; for a
  direct-drive phase (`CtlPrepare` loader, `CtlReduce` reducer, `CtlApply`
  processor) it steps the part's own `step`.
- On protocol completion, `cu_step` initializes the dependent part's machine
  state from the transaction result (e.g. the get protocol completes → the
  loader is initialized with the loaded pair + the current reader state; the
  alloc protocol completes → the reducer is initialized with `(pa1, pa2, base)`;
  the reduce protocol completes → the processor is initialized with the
  reduction result + the current writer/storage state).
- The controller phase advances via `ctl_next_phase` (unchanged).
- **Gate:** `dune build` green. `step_ctl` (the phase-advance invariant) is
  re-proved for the real `cu_step`.

### S5 — Prove `unit_progress` `[done]` e404084
- **Design decision (user, #65):** `unit_progress` is missing the
  `rep_inv s N` precondition its two sibling laws (`one_step_soundness`,
  `inv_preservation`) both carry. Without it the statement is **false** for
  unreachable/stuck states (e.g. protocol in `CheckReady` while the storage
  thinks a get is in flight — the fields are independent, so such a state is
  constructible). Fix: keep `rep_inv` as the **pure representation invariant**
  and add a **new** signature element `well_configured : t -> Prop` capturing
  the **phase-aware part preconditions** (the entry condition for a
  transaction). `unit_progress` gains the precondition
  `rep_inv s N -> well_configured s -> has_reducible_pair s -> …`.
- Statement: `forall (s : t) (N : Net reducer_cfg.A), rep_inv s N ->
  well_configured s -> has_reducible_pair s -> exists (n : nat),
  n <= global_cycle_bound s /\ completed_reduction s (iter step n s)`.
- `well_configured s` is a **phase-aware** predicate: for each `cu_ctl s`
  phase it asserts the part precondition that phase's `progress` lemma needs
  (e.g. `CtlGet`/`CtlSave` → storage `in_flight = false`; `CtlAlloc1`/`2`,
  `CtlFree1`/`2` → allocator `in_flight = false`; `CtlReduce` → reducer
  `busy = true`; `CtlPrepare`/`CtlApply` → the loader/processor entry
  preconditions; `CtlIdle` → the quiescent entry condition). Read each
  per-part `progress` lemma's EXACT premise and mirror it. `well_configured`
  is the **entry** condition — it need not be preserved by a single `step`
  (stepping changes the phase and the parts' states); the proof tracks
  progress with per-phase helpers instead.
- **Definitions (DONE, uncommitted at `b3d18f0`+):** `well_configured`
  (phase-aware, mirrors each part's `progress` premise), `completed_reduction`
  (`cu_ctl s' = CtlIdle /\ s <> s'`), `global_cycle_bound` (sum of
  per-transaction bounds), and the `unit_progress` statement (with the
  `rep_inv s N -> well_configured s ->` preconditions) are all written in
  `MakeComputeUnit.v` / `ComputeUnit.v`. Build green. **Only the proof remains.**
- **Why the proof is hard (the crux):** the per-part `progress` lemmas
  (`PG.pprogress`, `Loader.progress`, …) are stated about each part's **internal
  state machine** (e.g. the protocol's `PQ` fixpoint, the loader's own `step`),
  NOT about the composite `step`. So for each phase we need a **bridge lemma**
  relating "n composite `step`s while in phase P" to "n iterations of P's part
  state machine", then chain the bridges across the phase sequence
  `CtlGet → CtlPrepare → CtlAlloc1 → CtlAlloc2 → CtlReduce → CtlApply →
  CtlFree1 → CtlFree2 → CtlSave → CtlIdle`. Four whole-subtask subagent attempts
  died on this (long proof, context exhaustion), so S5 is decomposed into the
  atomic sub-steps below — **one fresh subagent each, sequential, depth 1**.
- **Shared bridge fact (establish in S5a, reuse everywhere):** in a protocol
  phase the composite drive steps the responder by `Resp.step (live) (resp_in)
  None`, and the part's `PQ` threads its live state by `Resp.step (live)
  (resp_in)` — the same `Resp.step`, so the composite responder trajectory
  equals the `PQ` live-state trajectory. In a direct-drive phase the composite
  drive steps the part by its own `step`, so the part trajectory is just
  `iter (part.step) n`.

#### S5a — Get-phase bridge + progress (the model for all protocol phases)

**Status:** DONE (`0e6a54b`, `e825136`, `00b8ffc`).

- **Bridge (DONE, `0e6a54b`):** `get_traj` fixpoint + `step_get_eval` + `get_bridge`.
- **Helpers (DONE, `e825136`):** `get_traj_from_request`, `pg_aux` / `pg_is_loaded` /
  `pg_is_loaded_mono`, `get_traj_S` / `PQ_S`, `get_traj_from_checkready`,
  `get_stay_when_notloaded`, `first_true`.
- **Groundwork (in worktree, uncommitted):**
  - `ActivePairsStorage.v`: `idle_noop` + `idle_preserves_stored` (quiescent
    idle-cycle conservation laws — the "no-out-of-thin-air" principle).
  - `well_configured` CtlGet case: added `Ctrl.PS.Rp.in_flight (cu_stor s) = false`
    (save-port quiescence, needed for the conservation law).
  - `get_response_gpair`: from a quiescent storage with a reducible pair, the get
    response at the post-CheckReady live storage is `GPair`.

- **`get_progress` lemma (REMAINING — the active subtask):**
  Statement:
  ```
  Lemma get_progress (s : t) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s) ->
    has_reducible_pair s ->
    exists n,
      n <= Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt) + 5
      /\ Ctrl.cu_ctl (iter step n s) = CtlPrepare.
  ```
  **Proof recipe:**
  1. `intros Hwc Hctl Hproto Hred.` Set `gst := Ctrl.init_get_proto s` (so
     `Hproto : cu_proto s = PLGet gst`).
  2. Extract quiescence from `Hwc`: `unfold well_configured in Hwc. cbn in Hwc.
     rewrite Hctl in Hwc. cbn in Hwc. destruct Hwc as [Hidle [Hidle2 [Hsave_idle _]]].`
     (`Hidle : in_flight (cu_stor s) = false`, `Hidle2 : in_flight (Rp.step (cu_stor s) None) = false`,
     `Hsave_idle : PS.Rp.in_flight (cu_stor s) = false`.)
  3. `Hreq : Rq.req NotLoaded = Some tt` (cbn).
  4. `pose proof (Ctrl.PG.pprogress NotLoaded (Ctrl.cu_stor s) (Loader.rd_state (Ctrl.cu_load s))
       (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) tt Hreq Hidle2) as Hprog.`
     `destruct Hprog as [c [Hcb Hdone]].` (`Hcb : c <= cycle_bound (Rp.step (cu_stor s) None) (Some tt) + 1`,
     `Hdone : PQ NotLoaded (cu_stor s) (rd_state) (Rp.step (cu_stor s) None) c` is Done.)
  5. Define `P j := pg_is_loaded (fst (get_traj gst (Ctrl.cu_stor s) j))`.
  6. Show `P (c + 2) = true`:
     - `get_traj gst (cu_stor s) (c+2) = PQ NotLoaded (cu_stor s) (rd_state) (Rp.step (cu_stor s) None) (c+1)`
       (by `get_traj_from_checkready`, since `gst = (CheckReady, NotLoaded, cu_stor s, rd_state)`
       and `c+2 = S (c+1)`).
     - `PQ (c+1) = pstep (PQ c)`; `PQ c` is Done (Hdone). Processing the Done sets the aux to
       Loaded: if the aux at PQ c is NotLoaded, the response is `Rp.out (live at PQ c) (Some tt)`
       = `get_res_of (Rp.step (cu_stor s) None)` (by `get_out_correct_on_traj`) = `GPair` (by
       `get_response_gpair`), so `consume NotLoaded (GPair a1 a2) = Loaded (a1, a2)`; if the aux at
       PQ c is Loaded, it stays Loaded. Either way the aux is Loaded at PQ (c+1).
  7. `P 0 = false` (the aux is NotLoaded at step 0).
  8. `Hmono : forall k, P k = true -> P (S k) = true` (by `pg_is_loaded_mono` + the `get_traj`
     recurrence).
  9. `pose proof (first_true P (c + 2) Hmono H0 Hloaded) as Hfirst.`
     `destruct Hfirst as [m [Hm [Hpm Hj]]].` (`Hm : m <= c+2`, `Hpm : P m = true`,
     `Hj : forall j, j < m -> P j = false`.)
  10. By `get_stay_when_notloaded s gst (m-1) Hctl Hproto (fun j Hj => Hj j (by lia))`:
      `forall j, j <= m-1 -> cu_ctl (iter step j s) = CtlGet`.
  11. Show `cu_ctl (iter step m s) = CtlPrepare`:
      - At step m-1 the controller is in CtlGet.
      - `ctl_get_done (cu_drive (iter step (m-1) s)) = true` (since `P m = true`, the aux after
        one pstep from step m-1's joint state is Loaded, so `1 <=? 1 = true`).
      - By `step_get_eval`, `step (iter step (m-1) s) = mkCuState CtlPrepare …`.
      - Hence `cu_ctl (iter step m s) = CtlPrepare`.
  12. `exists m. split. { lia. (m <= c+2 <= cycle_bound + 3 <= cycle_bound + 5) } { … }.`

  **Gate:** `dune build` green; `get_progress` proved (no `Admitted`). Commit
  `feat(65-S5a): Get-phase progress lemma (get_progress) + storage idle-cycle laws`.

#### S5b — Remaining protocol-phase bridges (by analogy with S5a)
- Prove the **Alloc1 / Alloc2 / Free1 / Free2 / Save-phase** bridge + progress
  lemmas by analogy with S5a (responder = allocator for Alloc/Free, storage for
  Save; `PA.pprogress` / `PF.pprogress` / `PS.pprogress`). Note Alloc1→Alloc2
  and Free1→Free2 **carry** the joint state (the protocol continues), so the
  bridge spans both phases of a carried protocol.
- **Gate:** `dune build` green; all lemmas proved. Commit `feat(65-S5b): …`.

#### S5c — Direct-drive-phase bridges (Prepare / Reduce / Apply)
- Prove the **Prepare / Reduce / Apply-phase** bridge + progress lemmas: while
  the controller stays in the phase, the part (loader / reducer / processor)
  state after n `step`s equals `iter (part.step) n` of the entry part state;
  then the phase's `progress` lemma (`Loader.progress` / `Reducer.progress` /
  `Processor.progress`) bounds the steps to the next phase.
- **Gate:** `dune build` green; all lemmas proved. Commit `feat(65-S5c): …`.

#### S5d — Prove `unit_progress` (chain the bridges)
**Status:** IN PROGRESS. All 7 per-phase progress lemmas + `save_progress`
proved; `well_configured` carry-through strengthening done (`4e0d227`);
GAP-F endpoint strengthening done for `alloc1_progress` (`df267b9`) and
`free1_progress` (`3f8e280`).

**Status (2026-12-16):** All 7 per-phase progress lemmas + `save_progress`
proved. Carry-through helpers H4/H8/H10/H11 merged (`55703ff`). Unified bridge
`alloc_bridge_alloc12` (`560acfb`) + `in_flight_open_until_handling` (`4e29f99`)
+ `traj_alloc_shape` (`af7ae48`) committed. **Crux `alloc1_endpoint_alloc_state`
DONE (`a40e2f1`):** G2 fixed (stabilize from `S k`, the quiescent post-handling
state); added `alloc_result_quiescent` + `quiescent_no_response` laws; all 3
gaps filled (Haux_pre induction, Hqf_all S-case via `iter_comm`, Hqa_m via 3rd
conjunct + `m >= 2`).

**Crux `alloc1_endpoint_alloc_state` (THE crux: `cu_alloc s4 = A1`):**
skeleton in the working tree (UNCOMMITTED, +159 lines after `traj_alloc_shape`'s
Qed at L6784). **Entry-premise design:** the crux carries the premise
`(forall k, k < n -> cu_ctl (iter step k s) = CtlAlloc1)` pinning `n` to the
first `CtlAlloc2` cycle (the controller leaves `CtlAlloc1` exactly when the aux
passes `Waiting1`). This directly yields `traj_alloc_shape`'s Haux_pre premise
(non-circularly, via the controller↔aux fact). **3 gaps remain** (2 `admit`s +
1 probe `exact _.`):
- **Gap 1 (Haux_pre, the `admit` in the `Haux_pre` assert, ~L6858):** prove
  `forall k, k < n -> pa_aux (fst (alloc_traj ast0 A0 k)) = Waiting1 1` from
  `Hentry` + the bridge + the controller↔aux fact (induction on `k`; the aux
  advances Waiting1→Waiting2 only on a Done→CheckReady `consume` with `AOk`,
  which sets `ctl_alloc1_done = true` → the controller leaves `CtlAlloc1` at
  `S k'`, contradicting `Hentry (S k')`).
- **Gap 2 (Hqf_all S-case, the probe `exact _.`, ~L6924):** the free-quiescence
  forall-lemma's S-case. KEY: `iter` is a RIGHT-FOLD, so the S-case goal is
  `in_flight_free (iter f j' (f A0))` (base `f A0`) while `IH` is
  `in_flight_free (iter f j' A0)` (base `A0`). Fix: assert a local `iter_comm`
  (`iter g k (g a) = g (iter g k a)`), `rewrite` the goal to left-fold, then
  `exact (Alloc.idle_free_preserves_quiescence (iter f j' A0) (Some 1) IH)`.
- **Gap 3 (Hqa_m, the `admit`, ~L6933):** prove `in_flight_alloc (iter f m A0)
  = false` (the alloc in-flight clears at `m`, one step after the response at
  `m-1`).

**Remaining S5d subtasks (sequential, one fresh subagent each, depth 1):**
- **S5d-1 [DONE `a40e2f1`]:** crux complete. G2 fixed (stabilize from `S k`);
  added `alloc_result_quiescent` + `quiescent_no_response` laws (both user-
  approved); all 3 gaps filled. Commit `feat(65-S5d): alloc1_endpoint_alloc_state
  (crux) + G2 fix + quiescence laws`.
- **S5d-2 [DONE `d4dfb11`]:** `alloc2_entry_oom_guard` (via `Ha2ok` + the
  crux). Commit `feat(65-S5d): alloc2_entry_oom_guard`.
- **S5d-3 [DONE `bb49d43`]:** carry-through helpers H2/H3 (via the crux +
  `alloc_result_quiescent`) + H5/H6/H7 (simple `well_configured`-based one-liners
  — each target phase already carries the exact quiescence conjunct). Commit
  `feat(65-S5d): carry-through helpers H2-H7`.
- **S5d-3b [DONE `089b1cb`]:** Strengthened `well_configured` with a
  **phase↔proto consistency clause** per phase (rules out stuck states like
  `CtlFree2`+`PLNone`, a fixed point of `step`). CtlAlloc2/CtlFree2 pin the
  aux to `Waiting2 _`/`FreePending2 _` at `CheckReady`. **Finding:** the full
  `well_configured` is **NOT** preserved by `step` (the CtlAlloc1/CtlFree1
  phases span the protocol's Request/Wait cycles, during which the driven port
  is legitimately in-flight, violating the quiescence conjuncts). This is
  fine: `well_configured` is an **entry-state** invariant (established at
  phase entries by the carry-through helpers), and the **step-level** invariant
  is the separate `proto_consistent` (L2741) with `proto_consistent_preserved`
  (L3530), which IS preserved per-step. User endorsed this split (2026-12-17).
- **S5d-3c [DONE `5d58fee`]:** **Pinned** the CtlGet/CtlAlloc1/CtlFree1 proto
  clauses to the **init proto** (`cu_proto s = PLGet (init_get_proto s)` etc.)
  instead of re-stating the progress lemmas. Valid because at each phase entry
  the controller re-initializes the active protocol to its init proto and the
  driving phase leaves the relevant fields (`cu_alloc`/`cu_load`/`cu_red`)
  unchanged, so `init_*_proto s_new = cu_proto s_new`. The pin is a
  *strengthening* (implies the old existential), so no destruct-pattern
  breakage (the proto conjunct was matched by a trailing `_`). The
  `get_progress`/`alloc1_progress`/`free1_progress` lemmas keep their
  init-proto premises; `well_configured s` now yields that premise directly.
 - **S5d-4 [IN PROGRESS — PARENT-EXECUTES]:** `unit_progress` (10-case split
   on `cu_ctl s`). **Parallel workers FAILED** (7 silent failures + 1
   build-error skeleton); parent executes directly. Per-phase helpers:
   CtlSave (`5374f3d`), CtlFree2 (`150559b`) DONE. CtlFree1 skeleton in tree
   (`9dadeb6`+`6c8837c`+`6e0a46c`: 2 admits: carry-through + T1 chain).
   **CtlApply skeleton** (`b26dcf0`→`68132b7`): bound + completed_reduction
   DONE; carry-throughs to CtlFree1/CtlFree2 skeletoned (6 sub-admits:
   Halloc_unchanged, proto, 2× PF in-flight, Halloc_s1/s2). CtlApply
   `well_configured` strengthened with PA in-flight (`43e3b49`).
   **STATUS (2026-12-18):** CtlSave/CtlFree2/CtlFree1/CtlApply/CtlReduce all
   FULLY PROVEN. CtlAlloc2 (`baafa6e`+`a0c3ff1`): carry-through (well_configured
   s1, 7 conjuncts) + completed_reduction DONE; helpers `alloc2_not_ready_at_1` +
   `alloc2_ready_at_transition` DONE. CtlAlloc1 (`9736def`): skeleton + carry-through
   7/10 (PA/PF quiescence + OOM + proto/existential via alloc2_entry_* +
   ctl_alloc12_range); 3 red/proc admits + final suffix/bound deferred.
   **BOUND STRATEGY (verified, applies to all early phases CtlAlloc2/CtlAlloc1/
   CtlPrepare/CtlGet):** do NOT use `unit_progress_CtlReduce s1` (loose
   `n2 <= global_cycle_bound s1`, re-counts spent alloc budgets). Instead chain the
   5 per-phase PROGRESS lemmas from the CtlReduce entry (reduce_progress +
   apply_to_free1 + free1_progress + free2_progress + save_progress) with TIGHT
   bounds. Key facts: (a) alloc2 prefix `n <= CBA1 + 3` (CBA1 = PA cb of one alloc
   from cu_alloc s); (b) cu_red/cu_proc preserved s->s1 so CBr'=CBr, CBa'=CBa;
   (c) free budget monotone X'<=X (s1's allocator is ahead of s's). Total
   `(CBA1+3)+(CBr+CBa+2*X+7) <= 19+CBg+CBp+CBA1+CBA2+CBr+CBa+2*X` since
   `10 <= 19+CBg+CBp+CBA2`. **KEY REUSABLE PIECE:** a `reduce_suffix_tight` lemma
   (from a CtlReduce entry, complete a reduction within `CBr+CBa+2*X+7`), adapted
   from `unit_progress_CtlReduce`'s internal chaining. Remaining: build
   `reduce_suffix_tight` -> CtlAlloc2 bound -> CtlAlloc1 (3 red/proc admits + bound)
   -> CtlPrepare -> CtlGet -> CtlIdle -> assemble `unit_progress`.

    **PARALLEL WORKERS — INCIDENT + FIX (2026-12-18):** first dispatch of 3
    worktree workers FAILED. Root cause (investigated via rocq-mcp docs +
    `rocq_diag`): the worktrees' `rocq_start` failed with "Required library
    Agent matches several files" — the bare `Require Import Agent.` in
    MakeComputeUnit.v relies on dune's library-relative resolution, which
    rocq-mcp's `-R` load paths do NOT replicate (both Arch/Agent.vo and
    INet/Agent.vo match the short name `Agent`). A stale pyrocq cache masked
    it in the main repo until a `force_restart` exposed it systemically.
    **FIX (committed `84bbbc1`):** qualify the import to
    `Require Import LamaGraph.Arch.Agent.` (the INet agent is already imported
    qualified at L61; consistent with the codebase). **Skills updated
    (`b5ccc60`):** proving "Worktree setup" + "verify before proving";
    proof-strategy Worker-protocol step 2 (verify worktree rocq-mcp before
    proving) + refined Shared-MCP-backend note. Worktrees re-cut from
    `84bbbc1`, built, and `rocq_start`-verified before re-dispatch.
    **RE-DISPATCHED (2 workers, fresh verified worktrees):**
    - **A** `wt-endpoint`: `alloc2_endpoint_alloc_state` (pins cu_alloc at the
      CtlAlloc2->CtlReduce exit to one alloc ahead; yields X'<=X for the bound).
    - **B** `wt-alloc1rp`: `step_preserves_red_proc_stor_in_alloc1` +
      `alloc1_red_proc_stor_invariant_lt` + fills the 3 red/proc admits in
      `unit_progress_CtlAlloc1` (prior draft at /tmp/unitB_draft.v: single-step
      lemma likely correct, lt-invariant induction had a bug).
    - **C** `unit_progress_CtlIdle` — DEFERRED TO LAST: the CtlIdle case is the

    **STATUS (2026-12-18, post-fix):** **Unit B DONE inline** (committed
    `f865b10`): `step_preserves_red_proc_stor_in_alloc1` +
    `alloc1_red_proc_stor_invariant_lt` (TWO-premise, no endpoint — mirrors
    the CtlAlloc2 analogue; the draft's 3-premise version broke the induction
    because the IH's endpoint premise is false at n') + the 3 red/proc admits
    in `unit_progress_CtlAlloc1` filled. (The subagent hit a hard model
    context-window limit on the 15.5k-line file, so the parent did it inline.)
    **Unit A still running** (wt-endpoint, `alloc2_endpoint_alloc_state`).
    Critical path: Unit A -> CtlAlloc2 bound -> CtlAlloc1 bound -> CtlPrepare
    -> CtlGet -> CtlIdle -> assemble unit_progress.
      FULL pipeline (CtlIdle->CtlGet->...->CtlSave->CtlIdle); from CtlIdle WITH a
      reducible pair, `step s` goes to CtlGet (ctl_next_phase L3063), and
      `s <> s'` is via Loader.out stickiness. It DEPENDS on all other per-phase
      lemmas, so it is done LAST, not as an independent unit.
    Parent ingests each report (squash-merge worktree -> feature branch), then
    finishes the CtlAlloc2 bound (reduce_suffix_tight + alloc2_endpoint_alloc_state
    + arithmetic) and the CtlAlloc1 bound. Order: CtlAlloc2 -> CtlAlloc1 ->
    CtlPrepare -> CtlGet -> CtlIdle (full pipeline) -> assemble unit_progress.

     **STATUS (2026-12-18, reorg + context-economy):** subagent context-limit
     blocker RESOLVED — the large-file context-economy workflow (committed
     `0bdddfd`; `proving` skill "Large files") is pilot-validated (a subagent
     worked the 15.7k-line file reading only ~39 lines). Reorg #71 (a)+(b) DONE:
     `ComputeUnitProto.v` (3124 lines) split out of `MakeComputeUnit.v`
     (15717->12629, flat same-theory; sub-theory rejected for theory-level
     circular dep) + 6 region banners. (c) reorder + partial #68 deferred.
     Branch `feature/71-arch-split` (carries #65 work + reorg), tip `04216dd`
     (green). Crux `alloc2_endpoint_alloc_state` now being proved by a subagent
     (fresh context + context-economy); critical path unchanged.
  - **S5d-4 CtlAlloc2 design decision (user, 2026-12-17):** the CtlAlloc2
    `well_configured` case is strengthened with `snd p = 1` (the size in
    `Waiting2 (a1, n)` is pinned to `1`), matching the size-1 placeholder the rest
    of the pipeline already assumes (a well-configured CtlAlloc2 is only reachable
    from a well-configured CtlAlloc1, which forces `alloc_size = 1`). The real
    (non-placeholder) agent size is a separate design change tracked in **#70**
    (`AgentSizeSig`: abstract agent-size oracle, size by agent type tag). User
    guidance (verbatim): *"agent description is just type tag. It muat be anuogh
    to compute size of agent. Well, let option B for now. Create separated linked
    issue on AgentSizeSig and move forward with placeholder."*
- **S5d-5:** mark S5 `[done]` + hash; `python3 scripts/sync_plan_comment.py 65`.

Full analysis in `/tmp/opencode/s5d_analysis.md`; OOM-guard + unit_progress
design in `/tmp/opencode/oom_unit_progress_analysis.md`; crux proof sketch in
`/tmp/opencode/alloc1_endpoint_proof_sketch.md`.

- Prove `unit_progress` by case-splitting on `cu_ctl s` and chaining the
  per-phase progress lemmas (S5a–S5c) across the phase sequence; the total
  bound is `global_cycle_bound s` (the sum of the per-phase bounds, an upper
  bound for the suffix starting at the current phase). Use
  `proto_consistent_preserved` (S4) to maintain consistency and `step_ctl` (S4)
  to track phase transitions.
- **Gate:** `dune build` green; `unit_progress` proved (no `Admitted`). Commit
  `feat(65-S5d): …`. Mark S5 `[done]` + hash; run
  `python3 scripts/sync_plan_comment.py 65`.

### S6 — Prove `one_step_soundness`
- Statement: `forall (s s' : t) (N : Net reducer_cfg.A), rep_inv s N ->
  has_reducible_pair s -> completed_reduction s s' -> exists (N' : Net
  reducer_cfg.A) (w : Rewrite.step reducer_cfg.A reducer_cfg.S N N'), rep_inv
  s' N'`.
- Chain: the transaction completes → `corr_get` / `corr_prepare` / `corr_alloc`
  / `corr_reduce` / `corr_apply` / `corr_free` pin each part's post-transaction
  state to the pure-core result → the reducer's six local-refinement laws
  characterize `reduce`'s output → the processor's `boundary_pairs_saved` /
  `no_fabrication` bound what changed in memory/storage → `Mem.ryw` recovers the
  written values across the trajectory → the composed net is `net_iso` to
  `raw_splice` → `step_intro` (with `raw_splice_wf` for the wf premise and
  `sys_valid_*` for the RHS premises) yields `w : Rewrite.step`.
- `rep_inv` is refined from well-formedness-only to the real representation
  invariant (the concrete net is `net_iso` to the abstract net `N`);
  `inv_preservation` is re-proved for the real `cu_step` + `rep_inv`.
- **Gate:** `dune build` green; `one_step_soundness` + `inv_preservation`
  proved (no `Admitted`).

#### S6 design gaps (analysis: `/tmp/opencode/s6_analysis.md`)
**S6 is NOT startable as scoped.** Blocking gaps found by read-only analysis:
- **G1 (REFRAMED 2026-12-16 — see S5.5a below):** the "well-configured"
  state must be **detailed with fine-grained net-level initialization laws**
  (scoped to time 0) that the proofs need — e.g. the input interaction net
  is a single connected component, the network is correctly aligned in memory
  (`rep_inv`), the active pairs are correctly saved — and we must prove the
  resulting "consistent-enough" invariant is **preserved** across `cu_step`.
  The per-transaction init in `cu_step` (threading `Loader.init` /
  `Reducer.init` / `Processor.init` at the phase boundaries) is the *mechanism*
  that makes preservation go through, not the deliverable. Does **not** block
  S5d (`unit_progress` is one-shot; the first transaction is well-configured at
  every phase entry) — it is a prerequisite for S6c (`one_step_soundness` /
  `inv_preservation`).
- **G2 (RESOLVED 2026-12-16 — see S6 design decisions below):** no concrete-net
  reconstruction exists (no `concrete_net` / `decode_net` / `mem_represents`).
  Resolved by the **component-law-first** approach (no monolithic decoder;
  representation properties are component laws, composed at the net level).
- **G3 (RESOLVED 2026-12-16 — see S6 design decisions below):** the processor
  drives the **pure writer seam** `Wr` (state inside `cu_proc`), not the
  clocked `Mem` (`cu_mem` is carried but never driven; the
  `MakeRead/WriteResponder` adapters are defined but unused). Resolved by
  **re-wiring the processor to the clocked `Mem`**.
- **G4:** the three direct-drive correspondence laws are `init`-anchored
  (not any-state), forcing a 10-way start-phase case split.
- **G5:** the no-rule case (`reduce = None`) is not excluded; the orientation
  fact (`ru_lhs r = (α, β)` with `a` first) is pinned nowhere — both needed
  for `step_intro`.
- **G6:** single-step part invariants (for the refined `inv_preservation`)
  are missing.
- **G7 (decision):** the refined `rep_inv` must hold mid-transaction
  ("in-flux" nets) ⇒ must be phase-aware / staged.
#### S6 design decisions (user, 2026-12-16) — RESOLVE G2 / G3 + sequencing
- **G2 RESOLVED — component-law-first (no monolithic decoder).** Representation
  properties are expressed as **laws of the respective components** (e.g. "the
  reducer's core step performs exactly the rule application", "the processor's
  writes are exactly the RHS agents", "the allocator's live region is the net's
  agent ids"); the net-level soundness **composes** those component laws (the
  existing `corr_*` + the reducer's six local-refinement laws + the processor's
  `nodes_written` / `rewire_applied` / `boundary_pairs_saved` /
  `no_fabrication`). **No** monolithic `concrete_net` / `mem_represents`. Only
  where a concrete-implementation fact is genuinely required and not derivable
  abstractly is it **pinned as a compute-unit law** (a `Parameter` in
  `ComputeUnitSig` each implementation must prove) — a developer guardrail,
  never the main path. **Abstract first:** if it can be proved abstractly, it
  must be.
- **G3 RESOLVED — re-wire the processor to the clocked `Mem`.** The processor's
  writes go through the `Mem` signature (via the existing `MakeWriteResponder`);
  `cu_mem` is driven in `CtlApply`; `Mem.ryw` applies. Changes the processor
  component contract + re-proofs.
- **Sequencing RESOLVED (CORRECTED 2026-12-16).** G1 does **not** block S5d
  (`unit_progress` is one-shot; the first transaction is well-configured at
  every phase entry). Corrected order: S5d-1..3 (crux, oom-guard, carry-through
  — DONE) → S5d-4 (`unit_progress`, machine-level `well_configured` only)
  → S5d-5 (mark S5 done) → S6a (G2/G7: per-component representation laws +
  refined phase-aware `rep_inv` + G3 re-wire) → **S5.5a (reframed G1: detail
  the "well-configured" state with fine-grained net-level init laws + prove
  preservation across `cu_step`)** → S6b (net-composition lemma from the
  component laws) → S6c (`one_step_soundness` + re-proved
  `inv_preservation`, using the detailed well-configured state).
- **Guardrail-shape RESOLVED (2026-12-16) — swappable decodes, never concrete
  encodings.** A compute-unit guardrail `Parameter` must be a **round-trip over
  swappable decode `Parameter`s**, never named in terms of concrete encoding
  `Definition`s. The `encode_faithful` guardrail therefore has two conjuncts,
  both "the word the processor emits, read back by the reader's decode, gives
  the right content": the **node** conjunct round-trips over
  `MemoryReaderSig.decode` (a `Parameter`); the **rewire** conjunct round-trips
  over a **new port-field decode `Parameter`** (`PfDecode.decode : D -> option
  (port_field P)`, added to the reader seam, mirroring `decode`) — **not** the
  concrete `pack_pf_main` / `pack_pf_aux` `Definition`s. *Why:* the bit-layout
  is an implementation detail that may change; naming it would force the
  guardrail statement to be re-stated on every re-encoding. Over the swappable
  decode the statement is stable (only the implementation re-proves it), and it
  asks for exactly what soundness needs (written words decode to the reduced
  net's contents) without pinning the bit layout. User guidance (verbatim):
  *"We must not pin concrete encoding-decoding. It may be changed. But we can
  request particular properties that are necessary to prove declared compute
  unit properties."*

- **AgentSizeSig wiring (G7 prerequisite, 2026-12-21).** `AgentSizeSig` is
  **not** fully wired: it is pinned on `ComputeUnitSig` but the controller
  hardcodes the size-1 oracle (`AgentSizeOne.size tt`) in `alloc_size` /
  `free_target`; the concrete oracles (`AgentSizeOne`, `AgentSizeImpl`) are to
  be **removed** for fully-abstract guardrails. The oracle + a tag function
  (`agent_tag : A -> agent_size.agent_type`, Option 2) are threaded through the
  stack, and the **processor** (which has the full RHS) is the component that
  queries the oracle for each RHS agent's size. User guidance (verbatim):
   *"I'm confused. Why you say about TWO RHS agents? LHS is an exactly two
   agents: active pair. RHS is an abitrary net that preserve some laws
   (interface preservation, etc). ReductionResultProcessor gets full reduction
   result (rule RHS) and handles it. So This component has all necessary
   information to manage allocations (it has RHS and can request sizi of each
   agent in RHS via AgentSizeSig). Isn't it? What else required for correct
   allocations handling? One you may need is an upper buond of total RHS size
   to predict maximal nuber of cicles to write reduction result. It must be
   derivable from reductions rules set."*

#### S6a — Alloc/free generalization (issue #76, G7 prerequisite)
The alloc/free protocol is hardcoded to **two uniform allocs** (requester aux
state `Waiting1 n | Waiting2 (a1,n) | Ready (a1,n)`, progress `0→1→2`; spine
`CtlAlloc1→CtlAlloc2` / `CtlFree1→CtlFree2`). Sound only under the size-1
oracle. The **RHS is an arbitrary net** (variable agent count, per-agent
sizes), so the protocol must allocate **one block per RHS agent** (each sized
by `AgentSizeSig`) and free one block per LHS agent.

**Design.** The alloc requester aux state carries the **list of per-agent
sizes** (from the rule's `ru_rhs` labels via `agent_tag` + `agent_size.size`)
and the **list of allocated bases**: `Allocating of list nat * list nat |
AllocDone of list nat`; `req` pops the next size, `consume` appends the base
on `AOk`, done when the size list is empty. Free is analogous. Phase enum:
`CtlAlloc1|CtlAlloc2`→`CtlAlloc`, `CtlFree1|CtlFree2`→`CtlFree` (the per-agent
index lives in the protocol aux state). `ctl_next_phase`/`cu_drive`/`cu_step`
loop the protocol per agent (reset + advance on a completed run; exit when the
size list is exhausted). `alloc_size`/`free_target` become per-index oracle
sizing (size list built at `init_*_proto` from the rule). `well_configured`
alloc/free entry conjuncts reworked for the loop.

**Atomic subtasks** (green build at the A10 gate; A1–A8 keep the *machine*
compiling, the ~600 proof references are reworked in A9/A10):
- **A1** generalize the alloc requester aux state (`reducer_rq_aux`) + `req`/`consume`/`progress`.
- **A2** generalize the free requester aux state + `req`/`consume`/`progress`.
- **A3** phase enum: `CtlAlloc1|CtlAlloc2`→`CtlAlloc`, `CtlFree1|CtlFree2`→`CtlFree`.
- **A4** rework `ctl_next_phase` (loop per agent).
- **A5** rework `cu_drive` (one protocol run per agent).
- **A6** rework `cu_step` (init + reset the protocol state per agent).
- **A7** rework `alloc_size`/`free_target` (per-index oracle sizing; size list from the rule).
- **A8** rework `well_configured` (alloc/free entry conjuncts).
- **A9** re-prove `unit_progress` (per-phase progress lemmas for the loop).
- **A10** re-prove `inv_preservation` (per-phase invariant lemmas for the loop).

**A7 design (user-confirmed, 2026-12-23).** The per-agent RHS sizes come from a
**new component** — the **RHS-shape part** (`RhsShape`) — not a function bolted
onto the processor. The rule set is a **compute-unit design parameter** (not an
oracle); the component is a **stateful machine** (like loader/reducer/processor),
abstract with strong guardrails. It takes a **LHS→RHS-sizes map** as a
**signature parameter** (the map is derived at the composition from `sys_rules`
+ `agent_size` + `agent_tag`), is driven in **CtlPrepare** (after the loader
populates the LHS), and emits the RHS sizes (per-agent list + total) directly.
The allocator's `init_alloc_proto` reads `RhsShape.out` for the per-agent size
list; `global_cycle_bound` sums the per-agent alloc bounds (bounded via
`rsi_total` × `size_bound`).

**Two pushes** (green checkpoint each):
- **A7a — the RhsShape component** [done]. New module `src/Arch/RhsShape.v`: the
  `RhsSizesInfo` record (`rsi_per_agent : list nat`, `rsi_total : nat`), the
  `RhsShapeParams` module type (carries `A : Type`), the `RhsShapeSig` abstract
  signature (stateful machine: `state`/`init`/`step`/`out`/`cycle_bound`/
  `progress`, with `rhs_map : A*A -> option RhsSizesInfo` as a Sig parameter;
  guardrails `total_is_sum` + `sizes_positive`), and a concrete `MakeRhsShape`
  instance. Gate: `dune build` green, `rocqchk` clean.
- **A7b — rewire the alloc protocol onto RhsShape.** Thread `RhsShape` through
  `MakeController`/`MakeInfra`/`MakeComputeUnit`; rework `alloc_size`/
  `init_alloc_proto` to read `RhsShape.out`; rework `global_cycle_bound` (sum
  the per-agent alloc bounds) and `well_configured` (the CtlAlloc disjunction +
  `a1ok`/`a2ok`); re-prove the 9 size-1-specialized lemmas + the size-1 helper
  cluster; remove `AgentSizeOne`/`AgentSizeImpl`. Gate: full quality gate green.

#### Proof Plan — `alloc_traj_ready_quiescent` (issue #76, A1/A9)

**Final statement** (updated with the missing alloc-port premise):
```coq
Lemma alloc_traj_ready_quiescent (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
  n > 1 ->
  Alloc.in_flight_free A0 = false ->
  Alloc.in_flight_alloc A0 = false ->
  Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 n)) = true ->
  (forall k, k < n -> Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 k)) = false) ->
  Alloc.in_flight_alloc (snd (Inf.alloc_traj ast0 A0 n)) = false.
```

**Key findings (4-analyst synthesis):**
- Statement is TRUE; the missing `in_flight_alloc A0 = false` premise is a
  precision fix (Analyst 2: no counterexample; Analyst 3: counter-scenario
  without the premise).
- The stuck subgoal (`in_flight_alloc A_n1 = false` in CheckReady/`Allocating
  (k, nil)`) is provable by **mirroring the Done-case sibling** (lines
  1630–1683): pin the predecessor at step `n-2` to phase `Done`, extract
  `Hreq`/`Hout`/`Hfree_n2`, derive `in_flight_alloc A_n2 = true` by
  contraposed `quiescent_no_response`, then `in_flight_alloc A_n1 = false`
  by conjunct 3 of `in_flight_alloc_consistent` (Analyst 1).
- `Rq.step` never yields `Allocating (k, nil)` — only `Rq.consume` in a
  `Done` step produces it (Analyst 1, key structural fact).
- The `sizes = sz :: _` subcase is a contradiction: `Rq.step` is identity on
  non-nil lists, so `pa_is_allocdone = false`, contradicting `Hauxn`.
- Stale doc comment (said `pa_is_ready`, should say `pa_is_allocdone`) —
  FIXED.
- Stale `Done`-branch destruct (3 constructors vs actual 2) — needs fix.

**Per-branch strategy:**
| Branch | Strategy |
|--------|----------|
| CheckReady / `Allocating (k, sz :: _)` | Contradiction: `Rq.step` identity ⇒ `pa_is_allocdone = false` ≠ `Hauxn`. |
| CheckReady / `Allocating (k, nil)` | Mirror Done-case sibling: pin pred to `Done`, window laws. |
| CheckReady / `AllocDone _` | Contradiction with `Haux_n1`. |
| Request / Wait | Contradiction: aux unchanged, not `AllocDone`. |
| Done | Already proved (stale destruct needs 2-ctor fix). |

**Proof aids:**
- `Alloc.quiescent_no_response` (contraposed) + `in_flight_alloc_consistent`
  conjunct 3 = the window-closing pair.
- `Inf.alloc_traj_S` + `let_pair_eq` + `injection` = trajectory connection.
- `Alloc.idle_alloc_preserves_quiescence` = quiescence propagation.
- `Hfree` (free port idle) = from `Inf.in_flight_free_idle_alloc_traj`.
- The Done-case sibling (lines 1630–1683) is the template.

### S7 — Finalize the `ComputeUnitSig` guardrails
**Scope correction (user, verbatim):** "S7 looks strange. … We did not plan
implememnation of compute unit. At the current step we must create guardrails
for components developers. So just signatures and proofs of properties."
- Finalize the `ComputeUnitSig` **signature** (the abstract guardrail
  contract for component developers): the three core laws
  (`unit_progress`, `one_step_soundness`, `inv_preservation`) plus the
  supporting definitions (`rep_inv`, `well_configured`,
  `completed_reduction`, `global_cycle_bound`, `has_reducible_pair`).
- Prove the properties tying the signature to `MakeComputeUnit` (the
  concrete machine satisfies the guardrails).
- **No concrete `init`, no instance packaging** (deferred to a future
  implementation task).
- **Gate:** `dune build` green; the signature + tying proofs check.

### S8 — Build green + docs
- Full quality gate: `dune build` (zero `Admitted`/`Abort`), `rocqchk` clean,
  `dune build @doc` (the two pre-existing `Memory.v` warnings are acceptable).
- Update the module-header docs in `MakeComputeUnit.v` (the `cu_state` /
  `cu_step` / `ComputeUnitSig` comments that describe the placeholders) and
  `docs/design.md` (record the D1 / D2 decisions).
- **Gate:** quality gate green. `Closes #65` as a standalone line in this
  subtask's commit (the only commit carrying it).

## Commit format
- Subtasks: `feat(65-S<n>): …`; fixes: `fix(65): …`.
- `Closes #65` as a standalone line in **exactly one** commit (S8's).
- Merge to `dev` is fast-forward (no merge commits).
