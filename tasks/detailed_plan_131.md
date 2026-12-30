# Detailed plan — #131 Ltac batch

Base: `dev` @ `d4aa77e` (#130 merged). Branch: `feature/131-ltac`.
**Proof bodies / tactic definitions only, no statement changes.**
Opportunistic: skip any item that does not verify cleanly, and record the
skip with evidence. Verify each Ltac/lemma use via rocq-mcp before
applying. Gates per subtask: `dune build` + `dune build @doc` green;
final `rocqchk` in S6. No `Admitted`/`Admit`/`Abort`. Pinned laws
untouched. CTL/CTL* frozen (internal refactor only).

## S1 — `peel_N` family in `Tactics.v` (~20–40 lines)

`peel_last` only peels to the opaque head. `Core.v:1012-1044` has 9
`do N (destruct H as [? H])` intermediate chains (skip counts 1+7, 1+3+10,
…, then `destruct H as [Hwr Hrd]`) plus single intermediate peels
(`InfraFree:382,414,416`, `InfraBridge:1015,1027,1039,1057,3327,3359,3397`,
`CUHelpers:1164`, `CUGlobal:876`, `CUAlloc:1721`). A single
parameterized `do n` is **rejected** (constr→integer coercion error;
recursive `match n` fails with `Not an inductive definition` — both hit
live). Ship explicit unrolled `peel_1 … peel_13 H` + a `peel_pair`
finisher, following the `wc_close_N` precedent. `peel_3` was verified
via rocq-mcp on a synthetic 5-conjunct hypothesis.

- Migrate `Core:1012-1044` first; then the single intermediate peels
  (each `do N` only if the target is a fixed depth). One commit for the
  `Tactics.v` family, then one commit per migrated file.

## S2 — InfraStepPres drive asserts (~110 lines)

Every `step_preserves_*` proof (11 lemmas, `InfraStepPres.v:155-578`)
repeats verbose drive asserts; the Get family already proves them in 2
lines (`:530-538`, `:557-568`):
`unfold …cu_drive. destruct (…cu_proto s); repeat (rewrite let_pair_eq);
cbn; rewrite Hctl; cbn; reflexivity.` Verified via rocq-mcp for the
hardest PLAlloc `cu_rhs` case (`:417-421` ceremony is unnecessary).

- Inline the one-liner (or a file-local `drive_proj` Ltac) at all 14
  asserts; the 6 PLAlloc `set (Hpair …)` asserts (`:282, 299, 346, 363,
  380, 418`) need a bracket form with the special branch. Collapse the
  5-way `destruct (cu_proto s)` bullet ladders to `;`-chains (verified
  whole-proof for `step_preserves_alloc_in_apply`). No lemma-level
  `step_preserves_proj` — the carry hypothesis is the tail itself
  (line-positive). One commit.

## S3 — Distribution lemmas via `Util` window lemmas (~45–60 lines)

Universal: `AG_conj`, `AX_conj` (`Ctl.v:203-240`), `BAlways_conj`,
`Always_conj` (`Ltl.v:199-225`) + `A_conj`/`G_conj`/`pBAlways_conj`
(already `distribute_conj` one-liners). Existential: `EF_disj`,
`EX_disj` (`Ctl.v:231-269`), `E_disj`, `F_disj` (`CtlStar.v`).

- Add `Util.forall_window_conj` / `Util.exists_window_disj` (~6–8 lines
  each); lemmas become 2-line `exact`s (modalities are `Definition`s —
  verify `AG_conj` by `rocq_check` first: `exact` must unfold them).
  `Ctl.v` currently imports only Stdlib — adding `Require Import Util`
  (a Stdlib-only leaf) is layering-safe. Alternative: duplicate
  `distribute_conj` locally in `Ctl.v`/`Ltl.v` with a `match goal` on
  intro shape. One commit per file (Util, Ctl, Ltl, CtlStar).

## S4 — Verified-small batch

- **`conj_assume`** (~8 sites, verified synthetic): `Ltac conj_assume :=
  repeat split; assumption.` for the 8 `repeat split; assumption` sites
  only. **Guard:** do not blanket-apply (round-1 verified rejection:
  `InfraBridge.alloc_traj_grants_inv` sequential splits are
  load-bearing). The 43 bare `repeat split.` sites need per-goal
  closers — not one Ltac.
- **`joint_drive` Ltac** (~12 lines): 6 lemmas (`Core.v:1965-1991` Get +
  5 siblings, ~18 lines each) share subproof 2 and 7 modulo phase:
  `unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto. cbn. repeat
  (rewrite let_pair_eq). cbn. reflexivity.` plus a `rewrite Hproj` +
  `split` variant. One `Ltac joint_drive` before the first lemma.
  Confirm `try rewrite Hproj` does not fail in subproof 2 (where `Hproj`
  is not in context).
- **`wc_unfold` Ltac** (~16 lines, piggy-back only): `unfold
  Inf.Core.well_configured in Hwc. rewrite Hctl in Hwc.` (followed by
  `cbn in Hwc.`) ×9 in `CUGlobal.v:188,284,448,588,681,757,826,968,1119`.
  One commit per file.

## S5 — Plausible items (skip any that does not verify)

- **`InfraCore.proto_consistent_preserved` module-local Ltac** (~40
  lines): `InfraCore.v:167-235` (65 lines): 7 of 8 phases are
  `destruct (ctl_*_done …) eqn:Hh; [ unfold proto_consistent; cbn;
  trivial | apply cu_drive_preserves_consistent; assumption ]`; only
  Free1-done is special. Module-local Ltac matching the `if ?f then _ else
  _` in the goal after destructing `cu_ctl` (à la `cu_step_carry`) with
  Free1-done as a separate bullet should give ~65 → ~25 lines. Flag names
  differ per phase — verify in-context before adopting.
- **`phase_step_*` manual `Hdc` leftovers** (4 sites): `InfraBridge.v`
  reduce `:3758-3762`, apply `:4677-4681`, free1 `:6308-6313`, free2
  `:6328-6333` still do `assert (Hdc …) by (rewrite cu_ctl_drive; exact
  Hctl). pose proof (step_*_eval …) as Hstep. rewrite …` manually.
  Extend `phase_step_*` with a `phase_step_stay_exact`/`phase_step_next_eval`
  variant taking the terminal `exact` term, or factor the first two lines
  into `assert_drive_ctl Hctl`.
- **`alloc_one_progress` / `alloc_last_progress` prefix helper** (~30
  lines): both share a ~35-line prefix modulo the aux list (`a :: a2 ::
  rest` vs `a :: nil`). Helper in `InfraProgress` parameterised by `rq`
  (with `Hreq`, `Hstep_id`) + size `a`. Verify one caller end-to-end
  first. `alloc_empty_progress` does not fit — leave.
- **`Util.iter_le`** (~11 lines, borderline): `pf_cycle_bound_alloc_iter_le`
  (`InfraAlloc:145-159`, 15 lines) and `rhs_cycle_bound_none_iter_le`
  (`InfraStayProg:209-217`, 9 lines) are plain `induction k` proofs that
  a monotone `val` never increases along `iter f`. `Util.iter_le`
  (~6 lines) makes both one `apply`. Only as part of a Util tidy-up, not
  standalone.
- **`cu_step_eval_intros`** (~6–9 lines): `unfold …cu_step. cbv zeta.`
  ×6 (`Core:1706,1726,1747,2241`; `ComputeUnitProto:2716,2734,2750`;
  `CUIdle:85,189,241`; `CUHelpers:855`) — sites where `Hph`/`Hdone` are
  already introduced, so `cu_step_eval`'s `match goal` intro pattern does
  not fire. A no-intro variant binding via `match goal` is plausible;
  verify one site first.
- One commit per adopted item; skipped items reported with evidence.

## S6 — Review, quality gate, merge (parent)

- Whole-diff review of `git diff d4aa77e...HEAD`: tactic-definition
  only (no statement changes), peel family present, S2/S3/S4/S5 items
  adopted or documented-skipped, `conj_assume` guard respected
  (`alloc_traj_grants_inv` untouched), no `Admitted`/`Admit`/`Abort`,
  pinned laws untouched. Iterate to zero findings.
- Quality gate: `dune build`, `rocqchk` (background), `dune build @doc`.
- Fast-forward merge `feature/131-ltac` into `dev`. Do not push unless
  asked. Last commit carries `Closes #131`.
