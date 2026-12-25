# Detailed plan — #96: Whole-`INet` review and refactoring

Scope: `src/INet/` (30 modules, ~41,200 lines) after the #95
`Commutation.v` split. Goal: pass the whole layer against the locked
review criteria and fix what is found, in compilable increments.
No statement weakening; strengthening/generalization allowed.
No `Admitted`/`Admit`/`Abort`; `Print Assumptions` stays stdlib-only.

Locked criteria (blocking): correctness & axiom-freedom; dead code;
duplication & reuse (including new tactic creation and
lemma/function generalization); layering & dependencies; proof
quality / golf; documentation & style.

Dependency layers (from `Require` audit):
- L0: `NetSig` (standalone), `Net`
- L1: `NetIso`, `Freshen`, `Agent`
- L2: `Boundary`, `Rewire`, `WireResolve`
- L3: `RawSplice`, `SpliceLookup`, `RewireValid`, `WireResolveProps`,
  `WireSeparation`, `RewireInj`, `HalfSwap`, `ResolveWalk`
- L4: `Splice`, `SpliceWf`, `SpliceProps`, `Shift`, `Step`
- L5: `Commutation*` (5), `Rewrite`
- L6: `MakeMath` (over `NetSig`), `ListNet` (instance + `ListMath`)

## S1: Inventory [done] and mechanical findings report

**Code:** No `.v` changes. `tasks/proof_notes/96/inventory.md` — the
findings register every later subtask consumes.
**Tests:** none — pure analysis (rocq-mcp queries + scripts only).
**Docs:** inventory note only; no rocqdoc changes.

**Spec:**
- Dependency graph re-verified from `Require` lines; confirm acyclic,
  downward-only, `INet` never imports `Arch`.
- Dead-code scan: unused imports (compile warnings + per-file
  `Print`/reference grep), unused definitions/lemmas (reference
  grep across `src/`), commented-out proof blocks.
- Duplication scan: statement-shape collisions across files
  (`rocq_query Search` on representative statements; grep for
  near-identical lemma families, e.g. `*_mono`, `*_pres_*`,
  `in_*_iff`, `*_inj`).
- Axiom audit: `Print Assumptions` on `CommutationAssemble.step_commuting`
  and on `ListMath` theorems (via an instantiated functor check);
  confirm only stdlib axioms.
- Proof-quality sampling: identify recurring tactic patterns that a
  shared `Ltac`/`Hint` (there is currently none in `INet`) or a
  generalized lemma would discharge; rank by occurrence count.
- Record each finding as: file:line, criterion, evidence, proposed
  fix (strengthen/generalize/remove/tactic), risk. Mark findings
  that are actually fine (false positives) as such, with reason.

## S2: Fix L0 [done]–L1 findings (NetSig, Net, NetIso, Freshen, Agent)

**Code:** `src/INet/NetSig.v`, `Net.v`, `NetIso.v`, `Freshen.v`,
`Agent.v` — only the findings S1 lists for these files.
**Tests:** none new — pure refactoring; every existing proof must
still check. Verify each golf candidate mechanically with
`rocq_start`/`rocq_step_multi` before applying.
**Docs:** rocqdoc comments on any changed public item; `NetSig`
derived-law notes updated if a law is derived/removed.

**Spec:**
- Apply S1 findings for L0–L1 only. Remove dead code; drop unused
  imports; unify duplicate helpers; strengthen statements where
  S1 shows the stronger form is provable from existing material.
- Do not change `NetSig`'s law set without deriving the removed law
  in `MakeMath` (as was done for `step_pres_wf`/`pair_case_exists`).
- Gate: `dune build`.

## S3: Fix L2 [done] findings (Boundary, Rewire, WireResolve)

**Code:** `src/INet/Boundary.v`, `Rewire.v`, `WireResolve.v`.
**Tests:** none new — pure refactoring; `dune build` green.
**Docs:** rocqdoc updates for changed public items.

**Spec:** As S2, for L2 only. Watch for the rewire/wire-boundary
predicate families — candidates for a shared generalization.

## S4: Fix L3 [done] findings (splice/rewire/resolve machinery)

**Code:** `RawSplice.v`, `SpliceLookup.v`, `RewireValid.v`,
`WireResolveProps.v`, `WireSeparation.v`, `RewireInj.v`,
`HalfSwap.v`, `ResolveWalk.v`.
**Tests:** none new — pure refactoring; `dune build` green.
**Docs:** rocqdoc updates for changed public items.

**Spec:** As S2, for L3 only. This is the largest layer; if S1's
findings here exceed one session, split S4 into S4a (RawSplice,
SpliceLookup, RewireValid, WireResolveProps) and S4b
(WireSeparation, RewireInj, HalfSwap, ResolveWalk) before
executing — each still a compilable increment.

## S5: Fix L4 [done]–L5 findings (Splice, SpliceWf, SpliceProps, Shift, Step, Commutation*, Rewrite)

**Code:** `Splice.v`, `SpliceWf.v`, `SpliceProps.v`, `Shift.v`,
`Step.v`, `CommutationAgent.v`, `CommutationLink.v`,
`CommutationCrux.v`, `CommutationResolve.v`, `CommutationAssemble.v`,
`Rewrite.v`.
**Tests:** none new — pure refactoring; `dune build` green.
**Docs:** rocqdoc updates for changed public items.

**Spec:** As S2, for L4–L5 only. `Splice.v` is a 57-line aggregator —
check whether it earns its place or should be folded into
`SpliceProps`. Commutation* files: golf/duplication only; the
layer borders from #95 must not be re-merged.

## S6: Fix L6 [done] findings (MakeMath, ListNet) and tactic infrastructure

**Code:** `MakeMath.v`, `ListNet.v`; plus, if S1/S2–S5 justify it,
a shared tactic module (e.g. `src/INet/INetTactics.v`) with the
`Ltac`/`Hint` set S1 ranked.
**Tests:** any new tactic must be used by at least one real proof
in this subtask (replace its ad-hoc sequence, keep `Qed.`).
**Docs:** rocqdoc comment block documenting each tactic's contract
and when to use it.

**Spec:** As S2, for L6 only. If a tactic is introduced, it must
discharge at least one pattern S1 counted ≥3 times, and the
refactored proofs must still check. No new axioms.

## S7: Close-out [done]

**Code:** none planned (fixes only if review finds issues).
**Tests:** quality gate: `dune build` + `rocqchk` + `dune build @doc`.
**Docs:** final `tasks/detailed_plan.md` status; `Closes #96` on
the last commit.

**Spec:**
- Whole-diff code review against the review criteria; iterate to
  zero findings.
- Quality gate PASS, then merge to `dev`.

## Outcome

- 197 declarations removed in total (50 dead `Local` + 30 exported-unused
  + 77 cascade orphans to fixpoint), ~5,700 net lines deleted; no
  statement weakened, no proof changed except two `eqb_cases` pilot
  conversions in `Shift.v`.
- New: `src/INet/INetTactics.v` (`eqb_cases`).
- `free_in_interface` kept: used by `LambdaCalculus/RoundTrip.v`.
- Quality gate PASS: `dune build`, `rocqchk`, `dune build @doc`.
  `Print Assumptions` of `step_commuting` still only `classic`.
- Deferred (design note, F4): generalizing the r1/r2-symmetric
  `map_*`/`filter_*` dual families needs a symmetric-rule abstraction;
  not forced in this task.
