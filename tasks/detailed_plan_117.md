# Detailed plan — issue #117: Arch comment/import hygiene

Source: Arch review 2026-12-29 (4 agents, read-only), synthesis in
`tasks/proof_notes/arch-review-20261229/synthesis.md` group A + B8/B9.
This task is **comment/import-only**: no statement or proof changes.
Verify every subtask by stripping nesting-aware `(* … *)` from old vs new
versions (except the two import edits in S2) and confirming identical code
tokens.

## S0: Archive the review logs

Copy `/tmp/opencode/arch-review-20261229/{design,comments,duplication,
simplification,synthesis}.md` into `tasks/proof_notes/arch-review-20261229/`
and commit. (Parent, direct commit on the feature branch.)

## S1: CU* module headers (comment-only) [done] (fbcc7bc)

Files (exclusively): `src/Arch/CUAlloc.v`, `CUApply.v`, `CUFree1.v`,
`CUFree2.v`, `CUGet.v`, `CUHelpers.v`, `CUIdle.v`, `CUPrepare.v`,
`CUReduce.v`, `CUSave.v`.

Add a 5–10-line header per file mirroring the `Infra*.v` house style:
phase, entry/exit conditions, which `unit_progress_Ctl*` lemma it
discharges (or, for `CUHelpers`, the shared helpers it provides), what it
reuses from `Inf` / `CUHelpers`. `CUSave.v` (83 lines) currently has zero
comments anywhere; `CUFree1.v`/`CUFree2.v` have 2 inline proof comments
each — headers only, do not touch proof-internal comments unless clearly
wrong. Verify the header claims against the file (functor name
`Make<Phase>`, lemma names via `rocq_toc`).

Gate: `dune build` + `dune build @doc` green in the worktree; comment-only
strip check.

## S2: Provenance, stale counts, Layering accuracy, dead imports [done] (506fe2d)

Comment/import-only. Files (exclusively):

- Provenance with letter suffixes: `Infra.v:19,432-433` (`S29b`/`S29c`),
  `Core.v:1187` (`S29a`), `MakeComputeUnit.v:252,490` (`S5d`),
  `InfraGet.v:98` (`S5a`), `InfraEntry.v:141`, `InfraStayProg.v:195`
  (`S5d`). Undefined shorthands: `H2`–`H11` (`InfraEntry.v:191,225,287,
  363,451`), `G1`/`G3`/`G5` (`InfraBridge.v:397,471,685`;
  `InfraProgress.v:1211,1836`), `R1` (`InfraStepPres.v:147`),
  `DECIDE-L5` (`Protocol.v:204`), `DECIDE-11` (`Bram.v:70`). Drop the
  IDs, keep the factual sentence (define the H*/G* shorthands inline if
  the surrounding text genuinely needs them).
- Stale counts: `Infra.v:14,205-206` "C8 iteration helpers" (helpers live
  in `Util`; `InfraCore.v:263-267` empty banner above `End MakeInfraCore`)
  — delete the banner, correct `Infra.v`. `MakeComputeUnit.v:27,33`
  "nine lemmas" → "nine phases (12 lemmas incl. tight/suffix variants)";
  `:490` "10th per-phase lemma" → correct.
- Layering import accuracy: `Mem.v:100-103`, `Allocator.v:72-75` (omit
  `Rtl`/`Ltl`/`LtlTac`); `Core.v:18-19` (omit `INet.*`/`Rtl`/`Ltl`);
  `Protocol.v:49-51` (imports only `Util` + Stdlib). List the
  temporal-layer imports or qualify the sentence.
- Dead/missing imports (the only two code edits in this task):
  `InfraStayProg.v:88` — drop the unused `Require Import InfraGet` and
  the `/ [InfraGet]` claim at `:19-20` (verify no `IG.`/`MakeInfraGet`
  use first); `CUGlobal.v` — add `Require Import ChannelSig.` (uses
  `ChannelSig.CheckReady` at `:646,910,914,950`).

Gate: `dune build` + `dune build @doc` green; strip check passes except
the two import edits above.

## S3: Misc comment fixes, ComputeUnitImpl header, decision-code home [done] (d9e8252)

Comment-only. Files (exclusively):

- `Infra.v:35-36`: re-export form is `Lemma … Proof. exact (I*. …).
  Qed.` (e.g. `:166-171`), not `Definition … :=`.
- `ComputeUnitProto.v:43`: drop bare unused `Require LamaGraph.Arch.Ltl.`
  (verify no `Ltl.` use in the file first). *Import edit, not comment —
  treat like S2's import edits in the strip check.*
- `LtlTac.v:45,62`: D4 and D9 both titled "Cascade order" — retitle one
  (grep for any cross-reference to the title/number first); note that
  `D1/D5/D8` gaps are global numbering in all three `*Tac` headers.
- `ActivePairsLoader.v:1-76`: add a `Layering` paragraph matching
  `Allocator.v:72`, `Mem.v:100`, `ActivePairsStorage.v:61`.
- `Tactics.v:1-67`, `TacticsSelfTest.v:1-11`: normalize 2-space header
  indentation / missing title line / `***)` close to house style.
- `ChannelSig.v:1-34`, `Bram.v`, `ClockDomain.v`: add a one-line
  `Layering` sentence if the heading is to be mandatory (worker decides
  per file; keep dependency prose intact).
- "Coq" → "Rocq": `LtlTacSelfTest.v:14`, `CtlTacSelfTest.v:23`,
  `Tactics.v:175,177`.
- `ComputeUnitImpl.v:45-52`: header claims "Instantiating this functor
  is the acceptance test" but nothing imports the file — clarify that
  only the `ComputeUnitSig` declaration type-checks.
- Decision-code canonical home: add a short "Decision codes" note to
  `Rtl.v` defining `A1`–`A8` consistently (resolve the two `A1` glosses:
  combinational purity vs Mealy shape — pick the `Rtl.v` one as canonical
  and adjust the Mealy-shape glosses in `Mem.v`/`Allocator.v` /
  `ActivePairsStorage.v` to cite it), and gloss `P10` (wires unified
  with rewiring, `Reducer.v:83,88,189`) and `F` (joint-port laws,
  `Allocator.v:771`, `ActivePairsStorage.v:630`) once canonically.

Gate: `dune build` + `dune build @doc` green; strip check passes except
the `ComputeUnitProto.v` import drop.

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD` (comment-only integrity,
no lost content, import edits justified). Fix findings iteratively to
zero. Quality gate: `dune build`, `dune build @doc`, `rocqchk`. Last
commit carries `Closes #117`. Merge fast-forward to `dev`; do not push
unless asked.
