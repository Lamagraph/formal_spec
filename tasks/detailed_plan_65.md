# Detailed plan — task #65: guardrail proofs (`one_step_soundness` + `ComputeUnitSig` packaging)

**Feature branch:** `feature/65-guardrail-complete` (from `dev` after #70
merged; #70 first per `tasks/global_plan.md`).
**Commit convention:** `feat(65-T<n>): …` / `feat(65-S<n>): …`; the last
subtask's commit carries `Closes #65` as a standalone line.
**Prerequisite state:** `cu_step` drives the parts, `unit_progress` is
proved in `MakeComputeUnit` (with `Hrhs_total`/`Hppair` premises), and
`inv_preservation` is proved in `InfraBridge.v:722` — but **vacuously**:
`Core.rep_inv s N := well_formed ctx.A (sys_arity reducer_cfg.S) N`
does not mention `s`, so the proof is `exists N; exact Href`.

## User decisions (2026-12-25)

- **D1 — phase-indexed `rep_inv`** (approved): a `match Ctrl.cu_ctl s`,
  mirroring `well_configured`.
- **D2 — premise bridge by part-contract laws** (approved): add
  `rhs_map_total` to `RhsShapeSig` and a first-output `PPair` law to
  `LoaderSig`; discharge `Hrhs_total`/`Hppair` in the packaging functor.
- **Scope — Tier-1 model fixes first, inside #65** (approved): the full
  three-clause `rep_inv` is not preservable in the current model (Phase-1
  audit, `tasks/proof_notes/65/S1/`), so the model is fixed first.
- **`completed_reduction` redefined** (approved): reachability + first
  return (`exists n, 0 < n /\ s' = iter step n s /\` no intermediate
  `CtlIdle`).
- **Memory clause — reader-side decode-back** (approved):
  `Rd.decode`/`read_correct` only; no writer-side decode (untypeable
  today, `loader_cfg.D` vs `proc_cfg.D`).
- **Green-build split — transitional `rep_inv_phase`** (approved): S1
  proves preservation against `rep_inv_phase` while `rep_inv` stays
  `well_formed`; S2 switches `rep_inv := rep_inv_phase`.

## Phase-1 audit findings (load-bearing; see `tasks/proof_notes/65/S1/`)

- **C1 (fatal):** `completed_reduction` has no reachability premise, so
  `one_step_soundness` is **false as stated** — two distinct `CtlIdle`
  states with unrelated nets satisfy all premises. Fixed by the
  redefinition above (65-T1).
- **C2:** `has_reducible_pair` (storage non-empty) does not imply a rule
  fires for the fetched pair's labels. Fix (65-S4): `one_step_soundness`
  gains a premise on `N` — every active pair of `N` has a rule
  (`exists r, sys_rules reducer_cfg.S α β = Some r` for the pair's
  labels). `ComputeUnitSig.t` is opaque, so the premise cannot mention
  `storage.stored`; it is stated on `N` via `is_active_pair`/
  `agent_label` (the CtlIdle storage clause pins stored pairs to active
  pairs of `N`).
- **C3/C6:** `cu_step` never re-initializes `Loader`/`Reducer`/
  `Processor`, so the `corr_*` init-only laws never apply along
  trajectories and the fetched pair is discarded at `CtlPrepare`.
  Fixed by 65-T3.
- **C4:** `Ctrl.save_pair` is a placeholder `(a1, 0)` and boundary pairs
  land in `Processor.st_state`, never merged into `cu_stor`. Fixed
  (partially) by 65-T5; the `CtlIdle` storage clause is sub-multiset
  (no-fabrication), not exact equality.
- **C5:** no allocation-base placement record; `PA.consume` discards
  bases. Fixed by 65-T2 (first-base retention). The allocator clause of
  `rep_inv` is count/trajectory-form, not placement-exact.
- **Missing Sig laws** (65-T4): `corr_reduce_done`/`corr_apply_done`
  (done ⇒ windows = pure-core result), `LoaderSig.rd_state_mem_stable`,
  `AllocatorSig.is_free_step_inflight`, plus the D2 laws.
- **No `cu_mem`**, no memory→net decode law, no `Net → PreparedAgent`
  lifting, no `Loader.out` → net law: memory pinning is reader-side
  decode-back only, and it describes the pre-splice net (the `Rd` view
  never sees `Processor` writes); post-splice pinning comes from a
  splice-witness existential + terminal facts, not from memory.

## Acceptance status (from the issue body)

- [x] `cu_state` carries protocol-local state (done in #57/#92).
- [x] `cu_step` drives the active part via the `Proto*` channels (done).
- [x] `unit_progress` proved (done, modulo the premise gap in 65-S5).
- [ ] `one_step_soundness` proved — **this plan** (65-S4).
- [ ] Real `ComputeUnitSig` implementation packaged — **this plan** (65-S5).
- [ ] Build green; zero `Admitted`; `rocqchk` clean — gate, every subtask.

---

### 65-T1: Redefine `completed_reduction` (reachability + first return) [done] (86998be + 83e1afa)

**Code:** `src/Arch/Core.v` — both copies (`CoreSig` and `MakeCore`):
```coq
Definition completed_reduction (s s' : t) : Prop :=
  exists n, 0 < n /\ s' = iter step n s /\ Ctrl.cu_ctl s' = CtlIdle /\
    s <> s' /\
    (forall k, 0 < k < n -> Ctrl.cu_ctl (iter step k s) <> CtlIdle).
```
`iter` is `Util.iter` (already imported by `Core.v`); `step` is the
`Core` step. The endpoint `CtlIdle` and `s <> s'` conjuncts are
**required** (Phase-1 audit, all four lenses): without the endpoint,
`n = 1` from `CtlIdle` to `CtlGet` satisfies the form; without
`s <> s'`, the `CtlIdle` no-pair self-loop (`step s = s`) satisfies
reachability + endpoint + first return. Re-proof the consumers that
unfold it (full grep list, not just `CUIdle`/`CUApply`/`CUReduce`):
`CUIdle.v:61,397,443,531,539`, `CUApply.v:60,67,268,269`,
`CUReduce.v:60,276,498,499,546,768,769`, `CUGet.v:58-59,201-212`,
`CUPrepare.v:58-59,271-282`, `CUAlloc.v:63-64,1520-1527`,
`CUFree1.v:59-60,248-287`, `CUFree2.v:59-60,129-154`,
`CUSave.v:58-59,76-87`, `CUGlobal.v:120-122,1020-1040`; delete all 12
`cr_split` notations. `InfraFree.v:90` only aliases
`Core.completed_reduction` — no change.

#### Proof Plan (synthesized from `tasks/proof_notes/65/T1/analysis-*.md`)

- **Final statement:** the corrected definition above (endpoint
  `CtlIdle` + `s <> s'` + first return).
- **Helper `first_idle_completed`** (`CUHelpers.MakeHelpers`, via the
  existing `first_of` on `P k := 0 < k /\ cu_ctl (iter step k s) =
  CtlIdle`):
  ```coq
  Lemma first_idle_completed (s : Inf.t) (N : nat) :
    Ctrl.cu_ctl s <> CtlIdle -> 0 < N ->
    Ctrl.cu_ctl (iter Inf.step N s) = CtlIdle ->
    exists n, n <= N /\ Inf.Core.completed_reduction s (iter Inf.step n s).
  ```
  `s <> iter step k s` by phase discrimination. Existential
  weakening: the witness may be a smaller `n` than `N` — sufficient
  because every consumer concludes `exists n, n <= bound /\ …`.
- **Helper `completed_reduction_cons`** (`CUHelpers.MakeHelpers`):
  ```coq
  Lemma completed_reduction_cons (s : Inf.t) (k : nat) :
    Ctrl.cu_ctl (Inf.step s) <> CtlIdle ->
    Inf.Core.completed_reduction (Inf.step s) (iter Inf.step k (Inf.step s)) ->
    s <> iter Inf.step (1 + k) s ->
    Inf.Core.completed_reduction s (iter Inf.step (1 + k) s).
  ```
  For `CtlIdle` starts only (first_of's guarded `P` still returns the
  least positive Idle index; `cons` prepends the dispatch step and
  uses the existing loader-populated `s <> endpoint` argument).
- **Projections** in `CUHelpers`: `completed_reduction_idle`
  (endpoint), `completed_reduction_witness`. No unconditional
  old-form corollary (false without a start-phase hypothesis);
  `completed_reduction_old_of_nonidle` only if a downstream file
  needs it.
- **Lemma decomposition:** (1) definition ×2 + `ComputeUnit.v`
  comment; (2) `CUHelpers` helpers + delete its `cr_split` + add
  `CUHelpers` imports to `CUGet`/`CUPrepare`/`CUSave`/`CUFree2`;
  (3) leaf producers `CUSave` (`N=1`), `CUFree2`, `CUFree1`,
  `CUApply`, `CUReduce` ×2 — keep chain proofs, replace final
  `unfold; split` + `s <> s'` blocks with `first_idle_completed`;
  (4) delegations `CUGet`, `CUPrepare_tight`, `CUAlloc.alloc_loop_completed`
  — destruct upstream `Hcomp`, extract endpoint via projection,
  `first_idle_completed` from own start; (5) `CUIdle`
  (`reduction_terminal_loader_populated` premise restated to
  `cu_ctl (iter step n s1) = CtlIdle`; `unit_progress_CtlIdle` via
  `step_idle_to_get` + helper + `cons`); (6) `CUGlobal.unit_progress_sig`
  via `sig_state_iter` + helper from `sig_state s 1` + `cons`;
  (7) pass-throughs (`CUPrepare`, `CUAlloc` ×3, `MakeComputeUnit.unit_progress`)
  need no work.
- **Dependency graph:** definition → helpers → leaves/delegations/
  Idle/CUGlobal; pass-throughs last (statement-only).
- **Independent groups (parallel workers, after foundation):**
  CUIdle+CUGlobal; CUApply+CUFree1+CUFree2+CUSave; CUReduce;
  CUGet+CUPrepare+CUAlloc. Foundation (definition + helpers +
  imports) is sequential first.
- **Rejected alternatives:** same-`s'` minimal-`n` (false: minimal
  Idle index gives a different endpoint; minimal `iter step n s = s'`
  does not exclude intermediate Idle); rank/`free2_stay` segment
  glue in `MakeCore` (heavier, needs `free2_progress` strengthening);
  rank argument (circular: `rank_step_mono` requires `<> CtlIdle`,
  which is what first-return asserts).
- **Notes for 65-S3:** the pipeline lemma needs `cu_ctl s = CtlIdle`
  (or a rank-indexed suffix form) + `has_reducible_pair s` premises;
  `rank_ivt`/`phase_rank` injectivity must be generalised beyond
  rank 2.
- **Axiom budget:** `first_of` brings in stdlib `classic` (allowed by
  the Tests section below).

### 65-T2: PA first-base retention [done] (98a06b7 + 62f6e6d)

**Code:** `src/Arch/ComputeUnitProto.v` — `reducer_rq_aux`:
`Allocating (n, sizes)` → `Allocating (n, sizes, first_base : option nat)`
and `AllocDone of nat` → `AllocDone of (nat * nat)` (total count,
first base; `(n, 0)` when `sizes` was `nil`). Update `MakeReducerRequester`
(`step`/`req`/`consume`/`progress`/`allocated_base` — the window now
returns the retained value in both arms), `init_alloc_proto`
(first base `None`), `ctl_alloc_done` (pattern still matches), and
`well_configured`'s `CtlAlloc` arm (both `Core.v` copies; suffix arm
becomes `exists first, snd (fst ast0) = Allocating (length prefix,
rem, first)`, unconstrained). Ripple: `InfraAlloc.v`, `InfraBridge.v`,
`InfraStayProg.v`, `InfraEntry.v`, `InfraProgress.v`, `Infra.v`,
`CUAlloc.v`, `CUGlobal.v` (full file list per Phase-1 audit;
`CUHelpers.v` needs no change).

#### Proof Plan (synthesized from `tasks/proof_notes/65/T2/analysis-*.md`)

- **Final shapes (frozen):**
  ```coq
  Inductive reducer_rq_aux :=
    | Allocating of nat * list nat * option nat   (* (n, sizes, first) *)
    | AllocDone of nat * nat.                     (* (count, first base) *)
  Definition keep_first (first : option nat) (b : nat) : option nat :=
    match first with Some _ => first | None => Some b end.
  ```
  `step`: `Allocating (n, nil, first) → AllocDone (n, b)` if
  `first = Some b`, else `AllocDone (n, 0)`; identity otherwise.
  `consume`: `AOk base` on `Allocating (n, size :: sizes, first)` →
  `Allocating (S n, sizes, keep_first first base)`; `AOom` → unchanged;
  `Allocating (n, nil, first)` on any response → same finalization
  as `step` (**retains `first`**, not `(n, 0)` unconditionally);
  `AllocDone (n, b)` → unchanged. `req`/`progress` pattern-only.
  `allocated_base`: `Allocating (_, _, first) ↦ first`;
  `AllocDone (_, b) ↦ Some b`. (`||` does not parse for `option` in
  Rocq 9.3 — use the `keep_first` match.)
- **New lemmas:** requester-level one-liners in `MakeReducerRequester`
  (`consume_first_base_none`/`_some`, `step_first_base_some`/`_none`,
  `consume_allocdone_stable`, `progress_*`, `req_stable` re-proof) and
  trajectory-level `pa_aux_first_base_step` + `alloc_first_base`
  (induction on `alloc_traj`, stability form only — `Some b` is never
  replaced; no response-tracing). `pcorrect`/`pprogress` are generic
  over `Rq.t` — no re-proof.
- **Restatement discipline:** entry-aux lemmas gain a universal
  `first` parameter; post-consume final auxes become `exists first'`
  (or `exists b, … Some b`); `aux_reachable`'s finite enumeration
  becomes existential form; `traj_alloc_shape` endpoint `exists b`.
- **Sentinel note:** `(n, 0)` is reachable only when entry `sizes`
  was `nil` (then `n = 0`); T3 seeds `Reducer.init` from
  `AllocDone (n, ba)` unconditionally (ba = 0 placeholder, as in
  `cu_init`). No placement/contiguity claim for later agents.
- **Dependency chain (nearly linear):** ComputeUnitProto → Core
  (`well_configured` ×2) → InfraAlloc → InfraBridge →
  InfraStayProg ∥ InfraEntry → InfraProgress → Infra → CUAlloc →
  CUGlobal. Execute as two sequential workers (foundation:
  ComputeUnitProto + Core + InfraAlloc; ripple: the rest), one
  green-at-end commit for the subtask.
- **Rejected alternatives:** retain all bases as a list (T3 seeds
  only the head; S1 does not need the rest); first base in the
  `cu_proto` snapshot (duplicates aux threading, breaks frozen
  snapshot meaning); seed `ba = 0` without retention (proof-sufficient
  but model-dishonest — `ReducerSig` documents `ba` as aligned with
  the allocator's `AOk` base); `first = None ↔ prefix = nil`
  invariant in `well_configured` (needs first-tracking preservation;
  nothing consumes it); `alloc_first_base_chain` pure-core pinning
  (S1's `alloc_terminal` extracts `ba` existentially from
  `AllocDone`).

**Tests:** `dune build` green. Key lemmas: `consume_first_base_none`
/ `_some` (after the first `AOk base`, the retained base is `base`;
unchanged by later `AOk`s) and the existing endpoint lemmas restated
over the new shape.

**Docs:** `reducer_rq_aux` comment: the first base is retained because
`CtlReduce` seeds `Reducer.init` with it (65-T3); later bases remain
untracked (allocator clause is count/trajectory-form).

**Spec:**
- `consume` on `Allocating (n, size :: sizes, first), AOk base`:
  `Allocating (S n, sizes, first || Some base)` (keep the first).
- `step` finalization `Allocating (n, nil, first) → AllocDone (n, 0)`
  when `first = None`, else `AllocDone (n, b)`.
- No other PA behavior change (progress, req, OOM retry unchanged).

### 65-T3: `cu_step` re-initialization of dependent parts [done] (bd89f42..163589f)

**Code:** `src/Arch/ComputeUnitProto.v` — three transition arms of
`cu_step` seed the dependent part from the previous phase's result,
via extracted helpers `seed_load` / `seed_red` / `seed_proc`
(`result_to_apply_desc rr := mkApplyDesc (rr_nodes rr) (rr_rewire rr)`):

- `CtlGet → CtlPrepare`: on `cu_proto st' = PLGet (phase, Loaded (a1,a2), _, rd0)`,
  seed `cu_load := Loader.init (a1,a2) rd0`; otherwise carry `cu_load st'`
  (unreachable when `ctl_get_done st'`, since `progress ≥ 1` implies
  `Loaded` — prove `PG.Rq.progress_loaded` if needed).
- `CtlAlloc → CtlReduce`: on `Loader.out (cu_load st') = Some (PPair pa1 pa2)`
  and `alloc_aux st' = Some (AllocDone (n, ba))`, seed
  `cu_red := Reducer.init pa1 pa2 ba`; otherwise carry.
- `CtlReduce → CtlApply`: on `Reducer.result (cu_red st') = Some rr`,
  seed `cu_proc := Processor.init (result_to_apply_desc rr)
  (Processor.wr_state (cu_proc st')) (cu_stor st')`; on `None` seed
  `Processor.init (mkApplyDesc nil nil) (Processor.wr_state (cu_proc st'))
  (cu_stor st')` (nil-desc, mirrors `cu_init`; resets `done`, threads
  the writer state — entry `well_configured` then needs no seed-success
  premise). `seed_proc` therefore always seeds in the done branch.
- Update the `cu_step` doc comment (dependent-part init is no longer
  deferred). Re-proof `step_*_eval` lemmas (`Core.v` `step_alloc_eval`
  etc. — the `mkCuState` equations change in the three arms) and any
  entry lemma asserting the next state's `cu_load`/`cu_red`/`cu_proc`.

**Pulled forward from 65-T4 (definition-only `Parameter`s, build-safe —
no in-tree implementations):** init-window laws `LoaderSig.init_out_none`,
`ReducerSig.init_busy` / `init_done_false` / `init_result_none`,
`ReductionResultProcessorSig.init_done_false` / `init_wr_state` /
`init_st_state`; the `LoaderSig` first-output `PPair` law; and uniform
cycle-bound caps — `init_cycle_bound : nat` + `cycle_bound_init :
forall … , cycle_bound (init …) <= init_cycle_bound` in all three
part Sigs. `global_cycle_bound` (both `Core.v` copies) is redefined
to use the caps instead of `cycle_bound (cu_load s)` / `(cu_red s)` /
`(cu_proc s)` at the (stale) entry state; all `*_tight` bounds switch
to the caps. `inv_preservation` is untouched (still vacuous).

**Tests:** `dune build` green. `well_configured` entry arms hold for
seeded states via the pulled-forward init laws; no `Admitted`.

**Docs:** `cu_step` comment: the seeding chain (fetched pair → Loader;
loaded pair + first base → Reducer; result → Processor).

**Spec:**
- Seeding is conditional on the previous phase's completion window
  (`Loaded` / `Some (PPair _ _)` + `AllocDone` / `Some rr`); the
  fallbacks preserve the old carry behavior so `cu_step` stays total
  (except `seed_proc`, which always seeds — nil-desc on `None`).
- No change to `cu_drive`, `ctl_*_done`, or the protocol phases.

#### Proof Plan (synthesized from `tasks/proof_notes/65/T3/analysis-*.md`)

- **Foundation (one worker, sequential):** Sig `Parameter`s (3 files:
  init-window laws + first-output PPair + `init_cycle_bound` caps) +
  `ComputeUnitProto.v`: `seed_load`/`seed_red`/`seed_proc` +
  `result_to_apply_desc`, three `cu_step` arms, `PG.Rq.progress_loaded`,
  `ctl_get_done_loaded`, `ctl_alloc_done_allocdone`, seed-extraction
  lemmas (`seed_load_loaded`, `seed_red_ppair_allocdone`,
  `seed_proc_result`, `seed_proc_none`, `seed_*_carry`).
- **Restatements:** `step_get_eval`/`step_alloc_eval` (both `Core`
  copies) and `step_reduce_eval` (`InfraBridge`) — same proofs, RHS
  field replaced by `Ctrl.seed_* (cu_drive st)`; delegates in
  `InfraGet`/`InfraSave`/`Infra`. `cu_step_load/red/proc` → stay/seed
  split (`cu_step_load_stay` / `cu_step_load_seed`, etc.). `wiring_*`
  → stay-premised form (`forall j, j <= k -> cu_ctl (iter step j s) =
  <own phase>`; all consumers already have stay hypotheses);
  `wiring_all_true_*` re-derived from `Hen`. `global_cycle_bound`
  (both copies) → caps.
- **Downstream:** `InfraStepPres.step_preserves_*` — drop the seeded
  conjunct, keep the rest (add `*_stay` variants with
  `ctl_*_done (cu_drive s) = false` where a consumer needs the part);
  `CUIdle.loader_out_sticky_through_step` gains `cu_ctl st <> CtlGet`.
  `CUGet`/`CUAlloc`/`CUReduce`: `*_invariant_lt` → stay forms
  (`k <= n` endpoint-in-phase or interior-only + exit-seed corollary);
  entry `well_configured` from seed-extraction + init laws (not carry);
  `alloc_loop_to_reduce` drops the `cu_red` equality, gains a
  `Loader.out = Some (PPair …)` premise (PFail fallback excluded);
  `CUGet` `Hppair` transfer replaced by the first-output PPair law on
  the seeded loader; all bounds via caps. `CUGlobal.at_*` drop the
  seeded-part equalities; `gcb_*` become caps; links prove entry
  `well_configured` from seed lemmas + init laws. `CUPrepare` /
  `InfraStayProg` / `InfraCore` verify-only.
- **Dependency graph:** foundation → Core evals/wiring/caps ∥ Infra
  delegates ∥ InfraStepPres → CUGet/CUAlloc/CUReduce → CUGlobal.
  `CUIdle` fix rides with CUGet.
- **Rejected alternatives:** entry-relative bounds (awkward: seed
  depends on runtime fetched pair/result, not on `s`); seed-aware
  `en_*`/`*_cand`/`*_sig` waveforms (heavier; stay-premised `wiring_*`
  suffices); `seed_proc` carry fallback on `None` (stale `done = true`
  makes entry `well_configured` unprovable); `cu_step_init` wrapper /
  pending-init flag (second source of truth).
- **Notes for 65-S1:** T3 delivers entry pinning (`cu_* (step s) =
  init …` at `k = 0`) and stay/transition carry lemmas; `rep_inv_phase`
  pinning of frozen parts in later phases needs additional stability
  lemmas (budget in S1). `well_configured`'s stale-part conjuncts at
  `CtlIdle`/`CtlGet` stay as-is in T3 (S1 drops them).

### 65-T4: Sig laws for one-step preservation + D2 premise bridge [done] (5e6a856)

**Code:** Definition-only (`Parameter` additions; no in-tree
implementations exist, so build-safe):

- `src/Arch/ActivePairsLoader.v` — `LoaderSig`: `rd_state_mem_stable`
  (`Rd.mem (rd_state (step s)) b = Rd.mem (rd_state s) b`). (The
  first-output `PPair` law was pulled forward into 65-T3 — see its
  Proof Plan.)
- `src/Arch/Reducer.v` — `ReducerSig`: `corr_reduce_done`
  (`done (iter step k (init pa1 pa2 ba)) = true -> result ... =
  reduce pa1 pa2 ba` as an `option` equality); `result_stable`
  (result unchanged by `step` once `done`).
- `src/Arch/ReductionResultProcessor.v` — `ReductionResultProcessorSig`:
  `corr_apply_done` (done on an `init d wr0 st0` iterate ⇒
  `wr_state`/`st_state`/`res` equal the pure `apply d wr0 st0`
  result); `step` monotonicity: `wr_state (step s)` differs from
  `wr_state s` only at addresses in `encode d` — state precisely
  after `rocq_query` on `apply`/`corr_apply` (may be phrased as a
  `no_fabrication`-style subset law over one step).
- `src/Arch/Allocator.v` — `AllocatorSig`: `is_free_step_inflight`
  (a `step` changes `is_free` only inside the presented alloc/free
  block).
- `src/Arch/RhsShape.v` — `RhsShapeSig`: `rhs_map_total`
  (`forall lhs, exists info, rhs_map lhs = Some info`) for D2.

**Tests:** `dune build` green; no proof work (Parameters only).

**Docs:** One-line law comments in each Sig, citing the consumer
(65-S1/S2 stay/advance lemmas, 65-S5 packaging).

**Spec:** State each law so the 65-S1 stay/advance lemmas can apply
it directly at a `done`/`out` window (quantify over `iter step k
(init ...)` iterates, not arbitrary states).

### 65-T5: Real `save_pair` (first boundary pair) [done] (cbc1e70)

**Code:** `src/Arch/ComputeUnitProto.v` — `save_pair st` from the
reducer's result delta: `match Reducer.result (cu_red st) with
Some rr => match new_boundary_pairs (mkApplyDesc (rr_nodes rr)
(rr_rewire rr)) with (a1,a2) :: _ => (a1,a2) | nil => (0,0) end |
None => (0,0) end`. `Processor.new_boundary_pairs` is in scope in
`MakeController` (check; if not, thread via `Ctrl`'s `Processor`).
Re-proof `CU*`/`InfraSave` lemmas that unfold `save_pair` (grep
first — expect few).

**Tests:** `dune build` green; lemma `save_pair_boundary` (when the
result has a boundary pair, `save_pair st` is in `new_boundary_pairs
d` for the result's delta).

**Docs:** `save_pair` comment: first boundary pair of the delta;
`(0,0)` only when the delta has no boundary pairs (the `CtlIdle`
storage clause tolerates this one junk pair — see 65-S1).

**Spec:** Do not change the PS protocol shape (one pair per `CtlSave`).

### 65-T6: `Wr`→`Rd` memory bridge + `seed_load` from current memory (model fix, prerequisite for the address-based invariant)

> **Done** (`d59997f` plumbing, `b708459` seed + `get_entry`).

**Design decision (2026-12-25, user guidance on #65):** abstract ids are a
proof-side abstraction only; the compute unit has **addresses** (finite
allocator region `[rc_lo, rc_hi)`, `conserve`). The invariant must be
address-based, not history-based: no `fired` list, no `label_pres` history
tracking. The Loader must read **current** memory (the Processor's
`wr_state`), not a frozen initialization image — otherwise a reused address
decodes to a stale agent and the `pa_label`↔net-label link is false in
reachable states (fresh-id reuse after a max-dropping splice). OOM is a
legitimate stuck state (`AOom` ⇒ retry in `CtlAlloc`); progress is
conditional on the resource precondition `alloc_chain_ok` (already a
`well_configured` conjunct); no-spurious-OOM at the net level is the
correctness-layer bridge from abstract "room" to a contiguous free run
(`AllocatorSig.adequate` is the allocator-level half).

**Code:**
- `src/Arch/ComputeUnitProto.v` — `rd_of_wr : Wr.t -> Rd.t` bridge
  (Parameter in the CU module type) with law
  `rd_of_wr_mem : forall (w : Wr.t) (a : nat), Rd.mem (rd_of_wr w) a = Wr.mem w a`
  (and decode agreement if needed); `seed_load` seeds the Loader from
  `rd_of_wr (Processor.wr_state (cu_proc st))` instead of the `PLGet`
  snapshot's `rd0`. The `PLGet` snapshot's `rd0` component is retained
  only as the entry snapshot (shape-preserving for existing arms).
- Re-prove the `seed_load`-adjacent lemmas (`cu_step_get_init`,
  `seed_load_loaded`, `CUGet`/`CUPrepare` entry forms) against the new
  source. `well_configured` / `rep_inv_phase` arm *shapes* are unchanged
  at this stage (memory clauses still vs history `H`); the address-based
  restatement is 65-S1b.

**Tests:** `dune build` green; zero `Admitted` in `src/Arch`.

**Rejected:** leak-only allocation (never reuse freed blocks) — breaks
`adequate` (free run ⇒ success) and makes the `Free` phases pointless
for capacity. Keeping `Rd`/`Wr` unbridged and tracking `fired` history —
proved unprovable (fresh-id reuse makes `fired_removed` non-monotone).

#### Proof Plan (synthesized from `tasks/proof_notes/65/T6/analysis-*.md`)

- **Bridge shape (decision):** new threaded `MemoryBridge` module type
  (in `ComputeUnitProto.v`, before `MakeController`), parameterized by
  `clk`, `ctx`, `loader_cfg`, `proc_cfg`, `Rd`, `Wr`, carrying
  `D_eq : proc_cfg.D = loader_cfg.D`, `rd_of_wr : Wr.t -> Rd.t`, and
  `rd_of_wr_mem : forall (w : Wr.t) (a : nat), Rd.mem (rd_of_wr w) a =
  transport_wr (Wr.mem w a)` where `transport_wr d := eq_rect _ (fun X =>
  X) d D_eq`. The plan's bare `Rd.mem _ = Wr.mem _` is ill-typed
  abstractly (`loader_cfg.D` vs `proc_cfg.D` are independent
  `Parameter`s; unified only definitionally in the never-instantiated
  seam functors). No decode-agreement law is statable (`Wr` has no
  `decode`); mem equality suffices because `mem_represents_rd0` only
  uses `Rd.decode (Rd.mem rs a)`. A bare `Parameter` inside
  `MakeController` is rejected (axiom leak; breaks the S5
  "only part-Sig parameters" gate). Threaded through `MakeController`
  → `CoreSig`/`MakeCore` → `InfraCore` → `MakeInfra`/`InfraSig` → all
  24 parameter-list files (one atomic mechanical pass, commit 1).
- **`seed_load`:** `PLGet (_, Loaded p, _, _) => Loader.init p
  (rd_of_wr (Processor.wr_state (cu_proc st)))`; snapshot `rd0` kept
  only for `init_get_proto`/`get_traj` shape (do not touch
  `ProtoGet`/`init_get_proto`). `cu_step` calls `seed_load`
  symbolically — untouched. Restate `seed_load_loaded` (drop `rd`
  binder), `seed_load_carry` (modulo dropped binding), and
  `cu_step_loader_init` (conclusion `Loader.init p (rd_of_wr
  (Processor.wr_state (cu_proc (cu_drive st))))`). Add named
  `cu_drive_cu_proc_get` (`cu_drive` in `CtlGet` carries `cu_proc`
  unchanged).
- **Ripple:** `CUGet.get_exit_loader_init` restated (final
  `seed_load_loaded` rewrite only; keep `phase`/`stor` existentials
  to avoid touching `unit_progress_CtlGet`/`CUGlobal` destructuring).
  `Core.step_get_eval`, `Infra`/`InfraGet`/`InfraBridge.step_get_eval`,
  `CUGet.get_exit_seed_load`, `CUPrepare`, `CUGlobal`, `InfraEntry`,
  `InfraBridge.prepare_entry`, `well_configured` `CtlPrepare` arm:
  **no edits** (symbolic/generic in `rs`). New `InfraBridge`-local
  `mem_represents_rd0_ext` (pointwise `Rd.mem` equality transfer).
- **`get_entry` (statement change, caller-free — no callers in `src/`):**
  add premise `(forall a, Rd.mem rd0 a = transport_wr (Wr.mem
  (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))) a))` tying the
  driven processor's writer memory to the `CtlGet` snapshot `rd0`
  (extracted from the destructured `get_traj`/`PLGet` hypotheses).
  Proof: existing proof up to the final witness; witness becomes
  `rd_of_wr (Processor.wr_state (cu_proc (cu_drive s)))`, memory
  clause via `rd_of_wr_mem` + `mem_represents_rd0_ext` + old `Hmem`.
  S1b discharges the premise from the new `Wr`-based arms.
- **Commits (green at each):** (1) plumbing — `MemoryBridge` + all
  header/instantiation threading, no behavior change; (2) `seed_load`
  + seed lemmas + `CUGet.get_exit_loader_init` +
  `mem_represents_rd0_ext`; (3) `InfraBridge.get_entry` restated +
  re-proved.
- **Deferred to 65-S1b:** forward-only `mem_represents_wr0`
  (`Wr.mem`-based, no iff clause — `free_target` frees a live RHS
  agent and no encode/decode law exists), `CtlIdle`/`CtlGet`
  `Wr`-side arms, `reduce_entry` N-switch, no-spurious-OOM net-level
  bridge.

### 65-T7: `Free` only LHS of the reduced pair (memory-consistency fix)

> **Done** (`3fecb5e`; `splice_at_iso`/`_wf` weakened to In-form
> range-disjointness).

**Design decision (2026-12-25, user):** `Free` can free only LHS of the
reduced pair. The current `free_target` frees the first `rr_nodes`
(RHS) agent's block — a live agent's address — so the allocator may
reuse it and the `Loader` decodes a stale word. `ReductionResult` has
no `freed` field (DECIDE-R2) and the CU has no fired-pair window at
Free time, so the pair is retained via a new `Loader.fetched_pair`
window. PF frees **one** LHS agent (`a1`; `a2` leaks, as before the
second LHS agent was never freed) — PF's two-ack shape is unchanged.

**Code:**
- `src/Arch/ActivePairsLoader.v` — `LoaderSig.fetched_pair` +
  `fetched_pair_init` + `fetched_pair_step` (pair baked in at `init`,
  stable under `step`).
- `src/Arch/Allocator.v` — `alloc_preserves_live` + 
  `free_preserves_outside` (liveness bridge for the S1b `alloc_live`
  invariant).
- `src/Arch/ComputeUnitProto.v` — `free_target` redefined from
  `Loader.fetched_pair` + `Loader.out`'s `PPair` label (frees
  `(a1, agent_size.size (agent_tag.tag (pa_label pa1)))`, else
  `(0, 0)`); `free_target_size_bounded` / `_positive` re-proved.
- `src/INet/RawSplice.v` / `SpliceWf.v` — weaken `splice_at_iso` /
  `splice_at_wf` from `max_agent_id A N < ba` to range-disjointness
  `forall x, x < length (nt_agents (ru_rhs r)) -> ~ has_agent A N
  (ba + x)` (dischargeable from `alloc_from_free` + `alloc_live`).

**Tests:** `dune build` green; zero `Admitted` in `src/Arch`.

### 65-T8: size-by-tag alignment (LHS/RHS sizes, one source)

> **Done** (`8df4d3e`; `RhsSizeAlignment` parameterized by
> `reducer_cfg`, threaded through `Core`/`Infra`/`CU*`/`MakeComputeUnit`;
> `free_target` `None` guard landed).

**Design decision (2026-12-25, user):** the tag→size map is a signature
parameter, propagated for the compute unit and aligned with the rule set
(the compute unit's `reducer_cfg.S`). The reusable component half already
exists: `AgentSizeSig` (tag→size) + `AgentTag` (label→tag), used by
`free_target` (LHS side). What is missing is the alignment: RHS sizes
come from `RhsShapeSig.rhs_map` (a design parameter) with **no law**
tying `rsi_per_agent` to the oracle over the rule's RHS agents, and
`result_nodes_at` places RHS agents at `ba + x` with no law that RHS
ids `x` are cumulative block offsets. Hence nothing guarantees that
agent blocks `[a, a + size(tag label))` are disjoint — which is what
`free_target`'s range `(a1, size)` needs (`tg_disjoint`).

**Code:**
- `src/Arch/RhsShape.v` — new module type `RhsSizeAlignment (clk ctx)
  (S : System ctx.A) (agent_size : AgentSizeSig) (agent_tag : AgentTag
  ctx agent_size) (Rhs : RhsShapeSig clk ctx)` with two `Parameter`s:
  `rhs_per_agent_sizes` (`sys_rules S (l1,l2) = Some r` + `Rhs.rhs_map
  (l1,l2) = Some info` ⇒ `rsi_per_agent info = map (fun p => agent_size.size
  (agent_tag.tag (snd p))) (nt_agents (ru_rhs r))`) and `rhs_ids_spaced`
  (distinct RHS agents' blocks are disjoint: `x + size(tag lx) <= y \/
  y + size(tag ly) <= x`).
- Thread `align : RhsSizeAlignment ...` through `CoreSig` (`Include`),
  `MakeCore`, `Infra.MakeInfra` + all `Core.MakeCore` instantiations
  (`Infra*`), `MakeComputeUnit`. Definition-only plumbing.
- `src/Arch/ComputeUnitProto.v` — `free_target` gains a
  `Reducer.result (cu_red st) = Some _` guard (else `(0, 0)`): in the
  `None` branch (no rule fired) the LHS pair is still live and must
  not be freed. `free_target_size_bounded`/`_positive` gain the
  premise.

**Tests:** `dune build` green; zero `Admitted` in `src/Arch`.

### 65-T9: per-write allocation (allocator-chosen `ba` per agent)

> **Done** (`3f85d30` T9a plumbing, `a0cfe6f` T9b grant-fact
> extraction + distilled arm conjuncts, `2922253` T9c input-order
> `prepare_correct` + unconditional `apply_entry`).

**Design decision (2026-12-25, user):** allocation is per-write: for
each RHS agent the CU requests a range and the allocator provides its
own `ba`; the actual write is aligned with that `ba`. Correctness must
not depend on the allocator algorithm — only on `alloc_from_free` /
`alloc_now_live` per granted range. The current model breaks this:
`Reducer.reduce pa1 pa2 ba` takes a single `ba` and `result_nodes_at`
writes every agent at `ba + x`, while the PA requester allocates
per-agent with independent bases and retains only the first
(`Allocating (n, sizes, first)` / `AllocDone (n, b)`). If the
allocator scatters bases, writes land at addresses never granted.

**Code:**
- PA requester (`ComputeUnitProto.v`): `Allocating (n, sizes,
  bases_rev)` accumulates every granted base; `AllocDone (n, bases)`
  in allocation order. `seed_red` passes the `list nat` to
  `Reducer.init`.
- `ReducerSig` (`Reducer.v`): `init` / `reduce` / `init_*` /
  `reduce_rule` / `result_nodes` / `result_ports` take
  `bases : list nat`; `result_nodes_at` restated positionally:
  the `i`-th RHS agent `(x, la)` is placed at the `i`-th base `b`
  (`nth_error (nt_agents (ru_rhs r)) i = Some (x, la)` and
  `nth_error bases i = Some b` ⇒ `(b, pa) ∈ rr_nodes` with
  `pa_label pa = la`); new `result_nodes_bases` law (length /
  membership / NoDup over `bases`).
- `splice_at` (`RawSplice.v` / `SpliceWf.v`): parameterized by
  `bases : list nat` instead of `ba : nat`; fresh id for the `i`-th
  RHS agent maps to `bases[i]` (position lookup in `nt_agents
  (ru_rhs r)`). `splice_at_iso` / `splice_at_wf` take NoDup bases +
  bases-avoid-survivors hypotheses.
- `Core.v` arms + `InfraBridge.v`: `pending_splice_wr` / witnesses
  carry `bases`; `alloc_terminal` extracts the bases list plus
  per-base `alloc_from_free` / `alloc_now_live` facts from the
  `alloc_traj`; `apply_entry` drops `Hextra'` (discharged from those
  facts + `alloc_live_block` + `align.rhs_per_agent_sizes` +
  `no_overlap`).

**Tests:** `dune build` green; zero `Admitted` in `src/Arch`.

### 65-S1b: address-based `rep_inv_phase` restatement + `reduce_entry` N-switch

**Code:**
- `src/Arch/Core.v` — both copies: replace the history-based memory
  clauses (`mem_represents_rd0 rd0 H` + `label_pres H N fired`,
  `post_history`) with a forward-only, `wr_state`-based clause
  `mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N`:
  every `(a, la)` of `nt_agents N` decodes via
  `Rd.decode (Bridge.transport_wr (Wr.mem w a))` to a
  `PreparedAgent` with label `la`, plus the aux-target forward
  implication. No reverse/iff clause (the Processor may free a live
  RHS agent's block; memory, not allocator liveness, is the source
  of truth). Drop `fired`/`label_pres` from the arms; `pending_splice`
  stays net-only (ids, labels, `is_active_pair`).
- `src/Arch/InfraBridge.v` — re-prove the entries/stays against the
  new arms; `reduce_entry`'s `Some` branch takes
  `N' := raw_splice ... N a1 a2 r` with `well_formed N'` via
  `raw_splice_wf` (the `pa_label`↔net-label link now follows from
  the forward-only clause: the fetched pair is active in `N`, hence
  both endpoints decode with the net's labels).
- `src/Arch/ReductionResultProcessor.v` — if `corr_apply`/`apply`
  cannot maintain the forward-only clause alone, add the minimal
  encode/decode law as a `Parameter` (T4-style) and use it for the
  `CtlApply` memory preservation.

**Tests:** `dune build` green; zero `Admitted` in `src/Arch`.

**Spec:** memory clause is forward-only and stated against the
current net `N` at every phase via `wr_state`; `N` switches at
`CtlReduce → CtlApply` only. Resource precondition stays
`alloc_chain_ok` (`well_configured`); no-spurious-OOM net-level
bridge remains a correctness-layer follow-up.

#### Proof Plan (synthesized from `tasks/proof_notes/65/S1b/analysis-*.md`)

- **Address scheme (decision):** `raw_splice` names new agents
  `fresh_id = max_agent_id + 1 + x`; the CU places them at allocator
  bases `ba` (`rr_nodes` in `[ba, ba + length)`). The two namespaces
  are unlinked (`grep max_agent_id src/Arch/*.v`: no hit). Resolve
  with a **`ba`-based splice**: `splice_at A Ar N a1 a2 r ba` in
  `RawSplice.v` (same shape as `raw_splice`, fresh function
  `ba + fst p` instead of `fresh_id`), plus
  `splice_at_iso : net_iso (raw_splice ...) (splice_at ...)` (renaming
  `fresh_id x ↦ ba + x`, identity on survivors) and
  `splice_at_wf` via `net_iso_pres_wf` + `raw_splice_wf`. S4 then
  closes with `Step.step_intro` (already iso-based) — no spec change.
  `rep_inv_phase` uses `splice_at` nets whose ids ARE addresses.
- **Memory clause:** forward-only, label-only:
  `mem_represents_wr0 (w : Wr.t) (N : Net ctx.A) := forall (a : nat)
  (la : ctx.A), In (a, la) (nt_agents N) -> exists pa,
  Rd.decode (Bridge.transport_wr (Wr.mem w a)) = Some pa /\
  pa_label pa = la`. No aux-target conjunct (false post-Apply:
  survivor words are never rewritten; `enc_rewire` touches only
  fired-agent ports). No reverse clause (forward-only is sufficient
  for S4; `free_target` frees a live RHS agent's block).
- **Sig laws (definition-only, T4 pattern):**
  `MemoryWriterSig.decode`; `MemoryBridge.decode_transport`
  (`Rd.decode (transport_wr d) = Wr.decode d`);
  `ReductionResultProcessorSig.apply_decode_nodes` (final `apply`
  state decodes `ad_nodes` entries to their `pa`) and
  `apply_decode_rewire` (rewire entries keep label, take new
  `aux_target`); `encode_empty`;
  `LoaderSig.corr_prepare_done` (done-iterate analogue of
  `corr_apply_done`, needed for the `pa_label` pin in `pending_splice`).
- **Arm restatement (both `Core.v` copies):** every arm's memory
  clause becomes `mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc
  s)) N` (current net, no `H`/`fired`/`label_pres`/`post_history`).
  `CtlApply` carries the pre-splice net `Npre` with the desc `d` and
  `k` (memory vs `Npre` holds through stays via `step_wr_state_local`
  + the decode laws + `ba`-range disjointness); the `N` switch to
  `splice_at` happens at the `CtlApply → CtlFree1` done advance
  (`apply_entry`), not at `k = 0` (`init_wr_state` makes the `k = 0`
  clause vs `N'` false). `pending_splice` gains the `pa_label` pin
  (`pa_label pa1 = alpha`, `pa_label pa2 = beta`). `CtlIdle`/
  `CtlGet` arms use the same `wr_state` clause (drops `get_entry`'s
  sync premise via `cu_drive_cu_proc_get`).
- **Preservation lemmas (`InfraBridge.v`):** `cu_drive_cu_proc_carry`
  (non-Apply drives carry `wr_state`); `apply_survivor_label`
  (survivors' decode-label preserved through `apply`, modulo
  `encode`-address disjointness); `loader_out_decode` (from
  `Loader.out = Some (PPair pa1 pa2)` + `mem_represents_wr0` +
  `corr_prepare_done`, derive the `pa_label` pin, up to swap);
  `reduce_entry` Some branch with `N' := splice_at ...` and
  `well_formed` via `splice_at_wf`; `apply_entry` upgrades memory
  from `Npre` to `splice_at` at `done` via `corr_apply_done` +
  decode laws.
- **Entry condition:** `mem_represents_wr0` at `cu_init` is an
  assumption, not derivable (`wr0`/`rs0` are independent parameters);
  S1b adds an entry lemma taking it (plus `stored_sub`/quiescence
  for `Stor.init`/`Alloc.init`) as a premise, like `well_configured`.
- **Commit split (green at each):** (1) foundation — Sig laws +
  `splice_at`/`splice_at_iso`/`splice_at_wf` + `mem_represents_wr0`
  (definition-only, build-safe); (2) transitional `rep_inv_phase_wr`
  alongside `rep_inv_phase` + its entry lemmas; (3) atomic switch:
  `rep_inv_phase := rep_inv_phase_wr`, re-prove entries/stays,
  delete `mem_iter_pres`/`mem_represents_rd0_ext`. Commit 3 also
  strengthens every `rep_inv_phase_wr` arm with `blocks_disjoint` +
  `alloc_live_block` (65-T8 alignment), restates `apply_entry_wr`
  without `Hextra`/`Hsome` (discharging range disjointness from
  `alloc_from_free` + `alloc_live` carried in the Alloc/Reduce arms,
  stored non-touch from `pair_disjoint` + the fired-pair exclusion
  carried in the `CtlApply` arm, `sys_valid` facts from
  `sys_rules ... = Some r`), and gives Free/Save arms a no-op
  disjunct (`N = Npre`) for the `Reducer.result = None` case.
- **Risks:** (a) `ba`-range vs survivor-address disjointness during
  `CtlApply` stays — `alloc_from_free` only guarantees cells were
  *free*, and freed `rr_nodes` blocks still denote live agents in
  `N`; if unprovable, escalate `free_target` semantics (freeing a
  live agent's address) as a Tier-1 model decision. (b) `encode`
  last-write-wins is unpinned — `apply_decode_nodes` must be a
  *final-state* law, not per-encoding. (c) `pending_splice` `pa_label`
  pin needs `corr_prepare_done` (existential-`k` `corr_prepare` is
  insufficient at the done iterate).

### 65-S1: `rep_inv_phase` + helpers + stay/advance lemmas

> **Status (2026-12-25):** helpers, terminals, and all 9 entry lemmas are
> proved, except `reduce_entry`'s `Some` branch, which is proved only in
> the weak `N' := N` no-rule form. The `fired`/`label_pres`/`post_history`
> history design is **superseded** by 65-T6 + 65-S1b (address-based
> invariant). Do not build on the history clauses.

**Code:**
- `src/INet/Net.v` — `active_pairs_list (A Ar N) : list (nat * nat)`
  (canonical orientation `a < b`, seq enumeration over
  `seq 0 (S (max_agent_id A N))`), with `active_pairs_list_sound`/
  `_complete`/`_nodup` (unconditional — no `well_formed` premise).
- `src/Arch/ActivePairsLoader.v` — `LoaderSig.init_rd_state :
  forall p rs, rd_state (init p rs) = rs` (definition-only).
- `src/Arch/Core.v` — both copies (duplicated verbatim, as
  `well_configured`): helpers `canon_pair`, `stored_sub` /
  `stored_sub_excl` (no-fabrication inclusion + fetched-pair
  exclusion), `mem_represents_rd0` / `mem_represents_rd`
  (label-only iff + forward-only aux-target implication, over an
  explicit `Rd.t` snapshot), `alloc_quiescent` / `stor_quiescent`,
  `label_pres`, `pending_splice_static`, and `rep_inv_phase` (9-arm
  `match Ctrl.cu_ctl s`, `well_formed` conjunct in every arm).
  `N` switches at `CtlReduce → CtlApply`: pre-splice before, post-
  splice (`raw_splice`, orientation witness, `well_formed N'` inside
  the arm) from `CtlApply` onward; post-`CtlApply` arms carry
  `exists N0` (pre-net) with `mem_represents_rd` vs `N0` and
  `label_pres N0 N fired`. `rep_inv_wf` proved in `MakeCore` and
  locally in `InfraBridge`. Imports `RawSplice`/`SpliceWf`/
  `SpliceProps` (layer-legal).
- `src/Arch/InfraBridge.v` — local `step_idle_eval`/`step_get_eval`/
  `step_save_eval`, `get_traj_S`/`save_traj_S`, terminal-pinning
  lemmas (`get_terminal`, `alloc_terminal`, `free_quiescent_at_freed`,
  `reduce_terminal`, `loader_terminal`), entry lemmas, and 17
  stay/advance lemmas + `rep_inv_pres_save_stay_impossible` against
  `rep_inv_phase`. `rep_inv` and `inv_preservation` stay untouched
  (build stays green). No `InfraStepPres` import (dune cycle).

**Tests:** `dune build` green; `rocq_assumptions` on the stay/advance
lemmas shows only part-Sig parameters + stdlib `classic` (+ the
`AgentSizeSig` axioms where `free_target` bounds are used).

**Docs:** `rep_inv_phase` comment in both copies: per-arm meaning,
the pre-splice memory limitation, the `CtlReduce → CtlApply` switch,
and the splice-witness role. InfraBridge lemma comments: which part
law justifies each arm.

**Spec:**
- Trajectory-form clauses for protocol phases (`*_traj` iterate from
  the `cu_proto` snapshot); `iter ... (init ...)` forms for direct
  phases. Stay steps advance the iterate index; advance steps use
  terminal pinning. `CtlApply` is the only `N' ≠ N` arm (the switch
  happens in the `CtlReduce` advance).
- `rep_inv_wf` projection (`rep_inv_phase s N -> well_formed ... N`).
- No `has_reducible_pair` premise: `rep_inv_phase` is a pure
  representation fact (no-pair/no-rule states included).

#### Proof Plan (synthesized from `tasks/proof_notes/65/S1-2/analysis-*.md`)

- **Foundation (build-safe, definition-only):**
  1. `LoaderSig.init_rd_state` (one `Parameter`).
  2. `INet/Net.v`: `is_active_pair_b` + spec, `active_pairs_list`
     (seq/`list_prod` enumeration), sound/complete/nodup
     (unconditional). Then `mem_iter_pres` (induction on `k` over
     `rd_state_mem_stable` + `init_rd_state`) — InfraBridge-side.
  3. `Core.v` (both copies, byte-identical): `canon_pair`,
     `stored_sub`, `stored_sub_excl`, `mem_represents_rd0`,
     `mem_represents_rd`, `alloc_quiescent`, `stor_quiescent`,
     `label_pres`, `pending_splice_static`, `rep_inv_phase`;
     `rep_inv_wf` in `MakeCore`.
  4. `InfraBridge.v` infra: `rep_inv_phase` alias, local `rep_inv_wf`,
     `step_idle_eval` (unfold `cu_step`/`cu_drive`), `step_get_eval`/
     `step_save_eval` (delegate to `Core.*`), `get_traj_S`/
     `save_traj_S` (`reflexivity` on the Fixpoint).
- **Terminals (InfraBridge):** `reduce_terminal` (`corr_reduce_done`,
  one line) → `get_terminal` (PG `PQ` bridging + `Stor.corr_get` +
  `stable_get` + `get_some_removes`; heaviest) → `alloc_terminal`
  (induction on `sizes`; no-OOM variant of `traj_alloc_shape` deriving
  `<> AOom` from aux advancement; long pole) → `loader_terminal`
  (minimal-`k` first-handling; `corr_prepare` + `prepare_correct` +
  `Rd.read_correct` + `init_out_ppair`) → `free_quiescent_at_freed`
  (`PF` `Freed` ⇒ quiescence). `corr_apply_done`/`step_wr_state_local`/
  `result_stable` are **not** needed in S1.
- **Entries:** `get_entry` (n=0), `prepare_entry` (`get_terminal` +
  `seed_load_loaded`), `alloc_entry` (`init_alloc_proto`, n=0),
  `reduce_entry` (`alloc_terminal` + `seed_red_ppair_allocdone`),
  `apply_entry` (the only `N`-switch: `reduce_rule` + orientation
  case split + `raw_splice_wf` + `raw_splice_pres_pair`/`_label`),
  `free_entry`, `save_entry` (entry-only shape + `idle_noop`),
  `idle_entry`.
- **Stay/advance (17 + 1):** `rep_inv_pres_<P>_stay` for Idle, Get,
  Prepare, Alloc, Reduce, Apply, Free1, Free2 (eval else-branch +
  `*_traj_S`/`iter_S` + frozen rewrites); `rep_inv_pres_<P>_advance`
  for all 9 phases (eval then-branch + terminal + entry); plus
  `rep_inv_pres_save_stay_impossible` (`step_save_eval` is
  unconditional). Stay lemmas need only Wave-0 infra — prove them
  first to validate arm shapes; advances depend on their phase's
  terminal/entry lemma. Groups: {Idle, Get, Save}, {Prepare, Reduce,
  Apply}, {Alloc, Free1, Free2} (Free1+Free2 share the `free_traj`
  snapshot).
- **Dependency graph:** Net → Core helpers → `rep_inv_phase` →
  InfraBridge infra → terminals → entries → stays ∥ advances.
  All InfraBridge lemmas append to one file — disjoint regions or
  sequential integration.
- **Rejected alternatives:** pre-net `N` in all arms (S4's iterated
  preservation cannot reach post-splice `rep_inv s' N'`); exact
  `Permutation` `stored_ok` in arms (false post-transaction:
  `Processor.st_state` never merges into `cu_stor`, `CtlSave` never
  actually saves); count-form `alloc_ok` (false: LHS agents never
  freed, `alloc_sizes` untied to oracle sizes); link-target iff in
  memory clause (unstatable: main port drops addr/port); `CtlSave`
  `save_traj` arm (unprovable: `cu_step` advances unconditionally
  after one `cu_drive`, `resp_in = None`); carrying `cu_red`/`cu_proc`
  pins past `CtlApply`/`CtlFree1` (not consumed — transitions read
  the driven state).
- **Notes:** `alloc_terminal` full `alloc_chain` strength vs
  trajectory-terminal fallback — if the no-OOM induction stalls,
  weaken the `CtlReduce`/`CtlApply` alloc clause to the
  `alloc_traj … AllocDone` form (still preservable, S3 unaffected).
  Satisfiability from `cu_init` is **not** proved by S1 (preservation
  is conditional).

### 65-S2: Switch `rep_inv := rep_inv_phase`; re-prove `inv_preservation`

> **Done (`76af497`).**

**Code:** `src/Arch/Core.v` — both copies:
`Definition rep_inv (s : t) (N : Net ctx.A) : Prop := rep_inv_phase s N.`
`src/Arch/InfraBridge.v` — `inv_preservation` by 9-way dispatch on
`Ctrl.cu_ctl s` over the 65-S1 stay/advance lemmas;
`inv_preservation_sig` by induction on `k` using the one-step law
(`Ltl.Always` unfolds to a per-`k` existential).

**Tests:** `dune build` green; `rocq_assumptions` on
`inv_preservation` shows only part-Sig parameters (no `Admitted`).

**Docs:** Replace the stale `InfraBridge.v` proof-strategy comment
(the `N' = N` vacuous argument) with the per-phase argument.

**Spec:** Keep `rep_inv_phase` as the helper definition; `rep_inv`
is the alias.

### 65-S3: Completed-reduction pipeline lemma + terminal facts

> **Done (`b0976fc`).**

**Code:** `src/Arch/CUGlobal.v` (or a new `CURepInv.v` if
soundness-specific):
- `completed_reduction_pipeline`: from 65-T1's first-return
  definition, the trajectory from `s` to `s'` passes through every
  phase in order exactly once — reuse the existing `at_*`/`link_*`
  infrastructure and `unit_progress_sig`'s chain; do not re-prove
  the links.
- Terminal facts: at the `CtlIdle` endpoint, the reducer has
  produced a result for a rule `r` of a pair from `N`, and the
  endpoint's `rep_inv` pins `N'` to `raw_splice N a1 a2 r` (via
  `result_nodes`/`result_ports`/`rewire_*`, `nodes_written`,
  `boundary_pairs_saved`, `no_fabrication`, `MemSig.ryw`).

**Tests:** `dune build` green. `rocq_query` the exact statements of
`Rewrite.step_intro`, `raw_splice_wf`, `Step.step` before writing
the terminal-facts spec.

**Docs:** Comments stating the pipeline-forcing argument (first
return + forward-only controller) and the terminal-facts chain
(which part law gives which conjunct).

### 65-S4: `one_step_soundness` assembly

> **Done (`c8dae63`; Sig Idle-premise alignment deferred to S5).**

**Code:** `src/Arch/MakeComputeUnit.v` (inside the functor, next to
`unit_progress`) — `Lemma one_step_soundness` with the
`ComputeUnitSig` statement **plus the C2 reducibility premise**:
```coq
forall (s s' : t) (N : Net ctx.A),
  rep_inv s N -> has_reducible_pair s -> completed_reduction s s' ->
  (forall a b, is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b ->
     exists (r : Rule ctx.A), exists α β,
       agent_label ctx.A N a = Some α /\ agent_label ctx.A N b = Some β /\
       sys_rules reducer_cfg.S α β = Some r) ->
  exists (N' : Net ctx.A) (w : Step.step ctx.A reducer_cfg.S N N'),
    rep_inv s' N'.
```
Update `ComputeUnit.v` `one_step_soundness` `Parameter` to match
(check `ComputeUnit.v` imports for `is_active_pair`/`agent_label`/
`sys_rules` availability; add imports if needed). Proof from
65-S1/S2/S3: pipeline lemma → terminal facts → `Step.step` witness
via `step_intro` + `raw_splice_wf` → endpoint `rep_inv` (65-S2's
preservation, iterated).

**Tests:** `dune build` green; `rocq_assumptions` on
`one_step_soundness` shows only part-Sig parameters + stdlib
`classic`.

**Docs:** Lemma comment: the soundness argument in one paragraph
(first-return trajectory forces the pipeline; the terminal state
represents the splice; `step_intro` lifts the splice to
`Step.step`; the reducibility premise is audit C2).

### 65-S5: `ComputeUnitSig` packaging functor

> **Done** (`c5df46d`; `MakeComputeUnitImpl` in `src/Arch/ComputeUnitImpl.v`;
> `ComputeUnitSig.one_step_soundness` aligned to `status s = CuIdle`).

**Code:** New file `src/Arch/ComputeUnitImpl.v` with
`Module MakeComputeUnitImpl (…same parameters as MakeComputeUnit…) :
ComputeUnitSig …` — instantiates `MakeComputeUnit`, then discharges
every `Parameter`: `t`, `init`, `step`, `status`, `has_reducible_pair`,
`completed_reduction`, `global_cycle_bound`, `rep_inv`,
`well_configured`, `unit_progress` (bridging `Hrhs_total` via
`RhsShapeSig.rhs_map_total` and `Hppair` via the LoaderSig
first-output law, per D2), `one_step_soundness` (65-S4),
`inv_preservation` (65-S2). Wire into `src/dune` if a stanza entry
is needed. Update `MakeComputeUnit.v:95-99` header (it is no longer
"not a `ComputeUnitSig` implementation" — the packaging functor is).

**Tests:** `dune build` green; `rocqchk` clean; zero `Admitted`. The
packaging functor itself is the test: `ComputeUnitSig`'s Parameters
force every law to be supplied with the exact signature.

**Docs:** Module header for `ComputeUnitImpl.v`: the packaging map
(which `MakeComputeUnit` lemma discharges which `Parameter`, how the
premise gap is bridged per D2). `ComputeUnit.v` header: record that
the implementation is `MakeComputeUnitImpl`. Last subtask: commit
carries `Closes #65`.

## Gate (whole task)

`dune build` green after each subtask; final gate additionally
`rocqchk` and `dune build @doc`. Code review → quality gate → merge to
`dev`.
