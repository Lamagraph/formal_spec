# Detailed plan — #127 unlet promotion + sweep

Base: `dev` @ `f3cf5f1` (#126 merged). Branch: `feature/127-unlet`.
Measured counts at plan time (goal-form `repeat (rewrite let_pair_eq)` /
hypothesis-form `repeat (rewrite let_pair_eq in …)`):

| File | goal | in-form | Imports Tactics? |
|---|---|---|---|
| InfraProgress.v | 59 | 16 | yes |
| InfraAlloc.v | 37 | 9 | **no** |
| CUAlloc.v | 11 | 26 | yes |
| CUIdle.v | 17 | 1 | yes |
| Core.v | 14 | 1 | yes |
| InfraStepPres.v | 14 | 0 | **no** |
| InfraGet.v | 13 | 4 | yes |
| InfraFree.v | 9 | 3 | **no** |
| CUHelpers.v | 5 | 1 | yes |
| InfraBridge.v | 4 | 3 | yes |
| InfraStayProg.v | 2 | 1 | yes |
| ChannelSig.v | 2 | 0 | **no** |
| CUGet.v | 1 | 3 | yes |
| InfraCore.v | 1 | 0 | **no** |
| CUGlobal.v | 2 | 2 | yes |
| Infra.v | 0 | 1 | no (check) |

Plus the 3 legitimate raw bodies in `Tactics.v` itself
(`hrel_carry`, `hrel_carry_stay`, `stay_drive_ctl`) — stay as-is.

Rules for every subtask: proof bodies only, **no statement changes**;
`dune build` + `dune build @doc` green per commit; no `Admitted`/`Admit`/
`Abort`; verify the first lemma of each touched file still proves after any
import/definition-position change (rocq-mcp where a proof fails, never
`dune build` as debugger). Never define an Ltac named `let_pair_eq`.

## S1 — Promotion (single commit)

- Append to `src/Arch/Tactics.v` (after `stay_step_false`, end of file),
  with a short header comment:
  ```coq
  Ltac unlet := repeat (rewrite let_pair_eq).
  Ltac unlet_in H := repeat (rewrite let_pair_eq in H).
  Ltac cbn_unlet_cbn := cbn; unlet; cbn.
  Ltac cbn_unlet_in H := cbn in H; unlet_in H; cbn in H.
  ```
- In the **same commit**: delete the 4 file-local `Ltac unlet` copies
  (`CUHelpers.v:617`, `InfraAlloc.v:464`, `InfraFree.v:162`,
  `InfraGet.v:204`) — a global clash (`There is already an Ltac named
  unlet`) makes split commits impossible. Add `Require Import
  LamaGraph.Arch.Tactics.` to `InfraAlloc.v` and `InfraFree.v` (downward
  only; `Tactics` is a leaf). `CUHelpers.v:539,551,561` use `unlet` before
  its old local def — fixed by the promotion.
- Gate: `dune build` + `dune build @doc`. Existing `unlet` uses (37) must
  keep working via the imported definition.

## S2 — InfraProgress.v sweep (59 goal + 16 in-form)

Replace goal-form `repeat (rewrite let_pair_eq)` → `unlet`; exact chains
`cbn; repeat (rewrite let_pair_eq); cbn.` → `cbn_unlet_cbn`; hypothesis-form
`repeat (rewrite let_pair_eq in H…)` → `unlet_in H…` and exact
`cbn in H; repeat … in H; cbn in H` → `cbn_unlet_in H`. Non-matching shapes
(conditional rewrites, multi-hypothesis `in`, `in H |- *`) stay raw — record
them in the commit message. Gate: build + @doc.

## S3 — InfraAlloc.v sweep (37 goal + 9 in-form)

As S2, plus: the 12 identical `unfold …; cbn in …; repeat … in …; cbn in
…; lia` lines in `pa_aux_advances_impl_done` collapse with `cbn_unlet_in`;
and `pa_progress_mono` Allocating-Done branch (`InfraAlloc.v:353`,
`cbn; repeat (rewrite let_pair_eq); cbn.`) → `cbn_unlet_cbn`. Gate: build
+ @doc.

## S4 — CUAlloc.v + CUIdle.v + Core.v sweep (32 goal + 28 in-form)

As S2. CUAlloc has 26 hypothesis-form sites — all must use `unlet_in` /
`cbn_unlet_in`, not goal-form `unlet`. Gate: build + @doc.

## S5 — InfraStepPres.v + InfraGet.v + InfraFree.v + CUHelpers.v + CUGet.v + InfraCore.v (43 goal + 12 in-form)

Add `Require Import LamaGraph.Arch.Tactics.` to `InfraStepPres.v` and
`InfraCore.v` (downward only) before sweeping. As S2 per file, one commit
per file. Gate: build + @doc per commit.

## S6 — Tail: InfraBridge.v + InfraStayProg.v + ChannelSig.v + CUGlobal.v + Infra.v (11 goal + 11 in-form)

Add `Require Import LamaGraph.Arch.Tactics.` to `ChannelSig.v` (and to
`Infra.v` if its single in-form site needs it — check first). As S2 per
file, one commit per file. The 3 raw `repeat (rewrite let_pair_eq)` bodies
in `Tactics.v` itself are NOT touched. Gate: build + @doc per commit.

## S7 — Review, quality gate, merge (parent)

- Whole-diff review of `git diff dev...HEAD` (base `f3cf5f1`): no statement
  changes, no leftover `repeat (rewrite let_pair_eq)` outside `Tactics.v`
  except documented non-matching shapes, no `Admitted`/`Admit`/`Abort`,
  pinned laws untouched. Iterate to zero findings.
- Quality gate: `dune build`, `rocqchk` (background), `dune build @doc`.
- Fast-forward merge `feature/127-unlet` into `dev`. Do not push unless
  asked. Last commit carries `Closes #127`.
