# Detailed plan — issue #126: Round 3 safe deletions + verified small wins

Source: Arch review round 3, `synthesis.md` group A (HEAD `7b05964`
after the warning cleanup). No statement changes. `dune build` +
`dune build @doc` green per item. Last commit carries `Closes #126`.

## S1: delete dead lemmas + comment fix

- Delete `InfraStayProg.reduce_progress` (102 lines; strictly weaker
  than `CUReduce.reduce_progress_stay`, zero callers, cycle prevents
  calling it from `InfraStayProg`). Update the `MakeComputeUnit.v:333`
  comment referencing it.
- Delete `InfraAlloc.pa_aux_progress_step_bound` (31 lines; zero
  callers).
Verify by grep that neither name remains referenced (except the
fixed comment). One commit per deletion.

## S2: CtlStar pBUntil_0 / pBUntil_S → Ltl.BUntil_*

`CtlStar.v`: replace both proof bodies with
`exact (Ltl.BUntil_0 (ψ f) (χ f) k).` / `exact (Ltl.BUntil_S n (ψ f)
(χ f) k).` (verified via rocq-mcp in round 3; re-verify before
applying). Statements unchanged.

## S3: alloc_step_preserves_live as corollary of _uncond

`InfraBridge.v`: move `alloc_step_preserves_live_uncond` above
`alloc_step_preserves_live` (it uses only `Alloc.*`), then make the
weak lemma a 3-line corollary (`intros _ Hlive. exact
(alloc_step_preserves_live_uncond …)`). Keep the weak statement —
two call sites (`:1658`, `:1720`) use its `rc_lo` premise.

## S4: CUReduce intermediate peel → do 7

`CUReduce.v:419-425`: `do 7 (destruct Hwc' as [_ Hwc']).` then the
exists destruct (verified via rocq-mcp in round 3; count is 7, not 6).

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: no statement changes
except deleted lemmas; deletions complete; no `Admitted`/`Admit`/
`Abort`. Quality gate: `dune build`, `dune build @doc`, `rocqchk`.
Merge fast-forward to `dev`; do not push unless asked.
