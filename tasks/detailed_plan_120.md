# Detailed plan — issue #120: dedicated proof passes

Source: Arch review 2026-12-29, `tasks/proof_notes/arch-review-20261229/`
(`simplification.md` findings 1, 7; `duplication.md` finding 10).
Three unverified candidates, each needing a dedicated, verified pass.
**No statement changes** — internal bridge lemmas only; pinned laws
untouched. `dune build` + `dune build @doc` green per subtask;
`rocqchk` at the end.

## S1: alloc1_endpoint_alloc_state as a corollary (~180 lines) [done] (cddd1db)

Files: `src/Arch/InfraBridge.v` (only).

`alloc1_endpoint_alloc_state` (was :272-479, 190 lines) appears to be
the `i := 0, bases_rev := nil, snap := cu_alloc s` instance of
`alloc_suffix_endpoint_alloc_state` (was :489-693, 187 lines): proof-body
`diff` is 24 lines over 190; the first unfolds `init_alloc_proto s` to
that triple (`Hast0`, lines 298-300); its conclusion
(`cu_alloc … = fst (Alloc.alloc …)`) is literally the second's.
Prove the first in ~10 lines by applying the second with
`i := 0, bases_rev := nil, snap := IA.Ctrl.cu_alloc s`, supplying
`Hast0` (from `Halloc_sizes`) as the `cu_proto` premise.
**The instance shape is diff-verified; the application (hypothesis
order, `Halloc_sizes` only feeding `Hast0`) was not run** — verify via
`rocq_start`/`rocq_check` before committing. If the application does
not typecheck as stated, STOP and report Blocked with the exact
mismatch; do not leave a partial rewrite.

## S2: CUFree1/CUFree2 generic (~70 lines) [done] (f469c1e)

Files: `src/Arch/CUFree1.v`, `CUFree2.v`, `CUHelpers.v`.

`CUFree1.v` (90 lines) vs `CUFree2.v` (90 lines): after normalising
`Free1↔Free2`, `free1↔free2`, `CtlFree1↔CtlFree2` the files differ only
in two blank lines, the tail comment, and the `well_configured`
destruct pattern depth. Single lemmas `unit_progress_CtlFree1` (62) /
`unit_progress_CtlFree2` (64) differ only in
`H.free1_suffix`/`free1_tight_le_global` vs `H.free2_suffix`/
`free2_tight_le_global` (`CUHelpers.v`:837, 851, 871, 1171).
Add a generic `unit_progress_free_suffix` in `CUHelpers.v` taking the
suffix/tight lemmas as arguments; collapse the two files to two
~10-line instantiations. **Only if the differing `well_configured`
destruct depth (one nesting level) can be parameterised** — verify the
parameterisation in-context via rocq-mcp before applying. If it cannot
be parameterised cleanly, STOP and report Blocked with evidence; the
twin files are correct as-is.

## S3: wc_reestablish parameterization (layering-blocked) [done] (89bd95e)

Files: `src/Arch/Tactics.v`, `CUApply.v`, `CUGet.v`, `CUGlobal.v`,
`CUIdle.v`, `CUReduce.v`, `MakeComputeUnit.v`.

The live `wc_reestablish` `Tactic Notation` (6 files; the 6 dead ones
were deleted in #119 S5) cannot be moved into `Tactics.v` as-is:
`Tactics.v` imports only Stdlib + `Util` and cannot name
`Inf.Core.well_configured` — the copies exist because each is inside a
functor with its own `Inf` parameter. Add a parameterised version in
`Tactics.v` (predicate as a `constr` argument, e.g.
`wc_reestablish s1 Hctl WC := unfold WC; …`), verify in-context in one
functor via rocq-mcp, then migrate the 6 live copies. **Do not do a
plain move.** Also note: `MakeComputeUnit.v`'s definition currently
has no invocation (flagged in #119 S5) — if the parameterised version
subsumes it, delete it; otherwise leave and report.
Stretch goal (only if S3 lands cleanly): a global `let_pair_eq` Ltac
for the ~400 tree-wide `repeat (rewrite let_pair_eq)` occurrences —
do not start it unless the first three items are done and green.

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: statements
byte-identical, each candidate actually applied as reviewed, no
`Admitted`/`Admit`/`Abort`. Fix findings iteratively to zero. Quality
gate: `dune build`, `dune build @doc`, `rocqchk`. Last commit carries
`Closes #120`. Merge fast-forward to `dev`; do not push unless asked.
