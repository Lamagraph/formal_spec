# Detailed plan — task #70: AgentSizeSig, free side (oracle-sized `free_target`)

**Feature branch:** `feature/70-free-oracle` (from `dev` @ `b034daa`, #76/#92/#91 merged).
**Commit convention:** `feat(70-S<n>): …`; the last subtask's commit carries
`Closes #70` as a standalone line.
**Prerequisite state:** Phase 1 (`AgentSizeSig` + `AgentSizeImpl` +
`AgentSizeOne` oracles, `AgentTag` module type) and Phase 2 PART 1
(`ComputeUnitSig` takes `(agent_size : AgentSizeSig)`;
`MakeController` takes `(agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size)`)
are on `dev`. The alloc side is **superseded by #76**: `init_alloc_proto`
takes its per-agent size list from `RhsShape.out` via `Ctrl.alloc_sizes`
(`ComputeUnitProto.v`), not from `AgentSizeSig`. This task completes the
**free side only**.

## Goal

Make the free protocol's target oracle-sized end to end: `Ctrl.free_target`
derives the freed block's **size** from `agent_size.size (agent_tag.tag
(pa_label _))` for the agent named by the reducer's result, instead of the
hardcoded `AgentSizeOne.size tt` (= 1). The PF protocol already carries
`(base, size)` generically and every free bound is size-uniform
(`AllocatorSig.cycle_bound_free_uniform`), so the change is definitional
plus a bounded re-proof sweep — no new protocol machinery.

## Locked decisions

- **One free target, two acks (unchanged).** `CtlFree1`/`CtlFree2` are the
  two acks of a single PF run (`FreePending` → `FreePending2` → `Freed`),
  not two agents. Freeing every LHS agent is #76 A2's original free
  generalization, descoped in A7b (the LHS is a fixed pair). #70's free
  side is *size* parameterization only.
- **Composition stays abstract.** `MakeController` already takes
  `agent_size`/`agent_tag` as parameters; they are used here, not
  instantiated. `AgentSizeImpl`/`AgentSizeOne` remain downstream
  satisfiability witnesses in `AgentSizeSig.v`.
- **Fallback preserved.** When the reducer has no result or `rr_nodes` is
  empty, `free_target` stays `(0, 0)` (the existing behavior).
- **No bound changes.** `free1_progress`/`free2_progress` state their bounds
  as `PF.Rp.cycle_bound (PF.Rp.step (cu_alloc s) None) (Some (0, 0)) + 3`;
  by `cycle_bound_free_uniform` the bound is independent of the freed
  target. Do not restate them.

## Grounding (verified on `dev` @ `b034daa`)

- `src/Arch/ComputeUnitProto.v:3557` — `Definition free_target (st : cu_state)
  : nat * nat := match Reducer.result (cu_red st) with Some rr =>
  match rr_nodes rr with (base, _) :: _ => (base, AgentSizeOne.size tt) |
  nil => (0, 0) end | None => (0, 0) end.`
- `src/Arch/ComputeUnitProto.v:3274-3275` — `MakeController` parameters
  `(Rhs : RhsShapeSig clk ctx) (agent_size : AgentSizeSig)
  (agent_tag : AgentTag agent_size).` — currently unused in the body.
- `src/Arch/Agent.v:187` — `PreparedAgent` has `pa_label`, `pa_payload`,
  `pa_ports` (no tag field). The tag is `agent_tag.tag (pa_label p)`:
  `AgentSizeSig.v:72-76`, `Module Type AgentTag (agent_size : AgentSizeSig)`
  with `Parameter tag : label -> agent_size.agent_type`.
- `src/Arch/AgentSizeSig.v:48-57` — `Module Type AgentSizeSig`:
  `agent_type`, `size : agent_type -> nat`, `size_bound : nat`, guardrails
  `size_positive` / `size_bounded` (as `Axiom`s of the module type, hence
  parameters of any `agent_size` instantiation).
- `src/Arch/ReductionResultProcessor.v` / `src/Arch/Reducer.v:193` —
  `rr_nodes : list (nat * PreparedAgent A P)`.
- Free-side consumers use `free_target` abstractly only
  (`CUApply.v`, `CUFree1.v`, `CUFree2.v`, `CUReduce.v`, `CUGlobal.v`,
  `CUHelpers.v`, `InfraProgress.v:1175-1197` via `free_traj_phase_inflight`
  and `PF.pprogress`); no proof unfolds `free_target` concretely.
- `CtlFree1`/`CtlFree2` conjuncts in `Core.v` `well_configured` mention
  only `in_flight` windows and proto shape — size-independent.

---

### 70-S1: Oracle-sized `free_target` + size bounds lemmas [done] (e33e642)

**Code:** `src/Arch/ComputeUnitProto.v` — rewrite `free_target` to take the
size from the oracle; add two lemmas immediately after it:
`free_target_size_positive` and `free_target_size_bounded` (statements
below). Refresh the `free_target` doc comment (drop the `AgentSizeOne`
phase-2-PART-1 wording).

**Tests:** `dune build` green (the `free_target` change must not disturb any
proof — all consumers are abstract). The two new lemmas are the tests of
the size wiring: they are proved by unfolding `free_target` and applying
`agent_size.size_positive` / `agent_size.size_bounded`.

**Docs:** `free_target` comment: size is `agent_size.size (agent_tag.tag
(pa_label (snd p)))` for the first `rr_nodes` entry; `(0, 0)` fallback
unchanged. Note that the size is oracle-derived, so it feeds
`global_cycle_bound` through `agent_size.size_bound` (see
`AgentSizeSig.v` guardrails).

**Spec:**
- New body (shape, grounded):
  ```coq
  Definition free_target (st : cu_state) : nat * nat :=
    match Reducer.result (cu_red st) with
    | Some rr => match rr_nodes rr with
                 | (base, p) :: _ =>
                     (base, agent_size.size (agent_tag.tag (pa_label p)))
                 | nil => (0, 0)
                 end
    | None => (0, 0)
    end.
  ```
  `agent_size` / `agent_tag` / `pa_label` / `rr_nodes` are all in scope in
  `MakeController` (parameters / `Agent` record / `Reducer` record).
- Lemmas (stated over the actual `rr_nodes` non-emptiness hypothesis):
  Lemma free_target_size_bounded (st : cu_state) (rr : ReductionResult ctx.A ctx.P) :
    Reducer.result (cu_red st) = Some rr -> rr_nodes rr <> nil ->
    snd (free_target st) <= agent_size.size_bound.
  Lemma free_target_size_positive (st : cu_state) (rr : ReductionResult ctx.A ctx.P) :
    Reducer.result (cu_red st) = Some rr -> rr_nodes rr <> nil ->
    0 < snd (free_target st).
  ```
  (Both by `unfold free_target; rewrite Hres; destruct (rr_nodes rr) eqn:E;
  [| contradiction]; simpl; apply agent_size.size_bounded / size_positive.)
- If any consumer proof breaks on the new body (e.g. a `cbn` that unfolded
  `free_target`), fix it by abstracting over `free_target` — do not revert
  the definition. Expect zero breakage per the grounding audit.

### 70-S2: Free-side acceptance sweep + close-out docs [done] (de1eee0)

**Code:** `src/Arch/ComputeUnit.v` (agent_size comment at lines 121-126:
replace "currently the size-1 oracle `AgentSizeOne` … PART 2" with the
delivered state) and `src/Arch/AgentSizeSig.v` header (record that the
alloc side is #76's `RhsShapeSig`/`alloc_sizes` and the free side is now
oracle-sized via `Ctrl.free_target`; `AgentSizeOne` is retained only as a
satisfiability witness). No other `.v` changes expected.

**Tests:** Full gate: `dune build` green, `rocqchk` over all modules clean,
zero `Admitted`/`Admit`/`Abort`. Grep assertions (recorded in the commit):
`AgentSizeOne` appears only in `AgentSizeSig.v`; `free_target` is never
unfolded in a proof; no free-side lemma mentions a literal size `1`
(`grep -n ", 1)"` over the `CtlFree*` / `free*_progress` statements is
empty or only pre-existing unrelated uses).

**Docs:** Post the acceptance-criteria checklist on #70 (alloc side →
superseded by #76; free side → 70-S1; `well_configured`/progress unchanged
because the free conjuncts and bounds are size-uniform). The commit carries
`Closes #70`.

**Spec:**
- Audit `grep -rn "AgentSizeOne" src/` and `grep -rn "free_target" src/`
  before and after; confirm the only remaining `AgentSizeOne` uses are the
  oracle modules in `AgentSizeSig.v` and historical doc comments now
  refreshed.
- Confirm `free1_progress`/`free2_progress` (InfraProgress) and the
  `CUFree1`/`CUFree2`/`CUGlobal` links still compile unchanged (they must —
  the bounds are target-uniform).
- If the sweep finds a size-1 assumption anywhere on the free side, fix it
  in this subtask (restate generically over `free_target`) and note it in
  the commit; do not leave it for a later subtask.

## Gate (whole task)

`dune build` green after each subtask; final gate additionally `rocqchk`
and `dune build @doc`. Code review → quality gate → merge to `dev`.
