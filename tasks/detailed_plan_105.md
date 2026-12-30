# Detailed plan — issue #105: Automate stay/bounded-progress lemmas with LTL (split Task B)

## Decision record

- [USER GUIDANCE] (verbatim, issue #105): "Preserve CTl and CTL* fro the
  future. Use LTL to automate proofs."
- CTL/CTL* (`Ctl.v`, `CtlTac.v`, `CtlStar.v`, `CtlStarTac.v` + SelfTests)
  remain **frozen**: no edits, no production imports.
- #105 starts after #104 (done, merged to `dev` at `9cf8af1`): the
  `ltl_leadsto` POC passed, all part/channel `progress_sig` proofs migrated.
- Statements are immutable (in particular the pinned laws
  `unit_progress`/`one_step_soundness`/`inv_preservation` and all
  `well_configured`/`global_cycle_bound` statements). Proving via rocq-mcp
  only; `dune build` is the final gate.

## Grounded inventory (verified against live sources, 2026-12-29)

- `InfraStayProg.v` (1337 lines): five stay lemmas — `prepare_stay_when_notdone`
  (`:290`, hand-rolled `induction k` + `Nat.eq_dec`, ~55 lines),
  `reduce_stay_when_notdone` (`:757`), `apply_stay_when_notdone` (`:942`),
  `alloc1_stay_when_waiting1` (`:1175`), `alloc2_stay_when_waiting2` (`:1241`).
  The last four are already **instances of `Util.stay_scheme`** (`Util.v:559`)
  — the induction skeleton is factored out; their proofs are one-step drive
  asserts. `ltl_balways` (`LtlTac.v:232`) only does `intros k Hk; cbn` (no
  induction) and cannot fire on the stay lemmas' `forall j, j <= k -> P j`
  shape with the bound `k` already introduced (and, for `prepare`, a
  `k`-dependent `Hout` hypothesis the IH must be re-fed).
- Bounded progress lemmas (`save_progress`, `prepare_progress`,
  `reduce_progress`, `apply_to_free1`) are built from the stay lemmas +
  `bounded_first_witness` + phase progress — content proofs, not folded
  `BEven`/`BUntil` goals; restating them as folded goals would change
  statements and cascade into consumers.
- `CUGlobal.v` (1240 lines): nine `link_*` lemmas (`link_idle_get` `:190`
  … `link_save_idle` `:1052`), each `Ltl.LeadsTo`-shaped, proved by
  `unfold Ltl.LeadsTo. intros k Hat.` + `well_configured` peeling +
  phase progress; `unit_progress_sig` (`:1143`) chains all nine by hand
  with explicit bound arithmetic and a first-`Idle` truncation.
  `CUGlobal` already imports `LtlTac` (`:62`) but fires no `ltl_*` tactic.

### S1: `CUGlobal` link lemmas via `ltl_leadsto` [done] (c8785e8)

**Code:** `src/Arch/CUGlobal.v` — replace the `unfold Ltl.LeadsTo. intros k Hat.`
header of all nine `link_*` proofs and of `unit_progress_sig` with
`ltl_leadsto.` (after the existing `intros` of the lemma's own premises).
Statements byte-identical. In `unit_progress_sig`, attempt a
`LeadsTo_trans` chain only if it strictly shortens the proof without
changing the bound arithmetic; otherwise keep the explicit chain and
record that in the report.
**Tests:** `rocq_compile_file mode=full` green for `CUGlobal.v`; each proof
invokes `ltl_leadsto`; zero `Admitted`/`Admit`/`Abort`; `dune build` green.
**Docs:** `CUGlobal` header claim ("the one the [Ltl]/[LtlTac] layer fires
on") becomes true for the link/unit_progress_sig headers.

**Spec:**
- POC first: `rocq_start` on `link_idle_get`; confirm `ltl_leadsto` leaves
  `Hphi : k = 0 /\ well_configured s /\ …` and the same residual as the
  current `destruct Hat` chain (the tactic's `cbn` may already beta-reduce
  the premise lambdas). If it fails, STOP and report the exact goal/error.
- Then sweep the remaining eight links one at a time, same pattern.
  `link_get_prepare` destructs `at_Get` in `Hat` first — adapt the
  destruct to `Hphi` (name change only).
- `unit_progress_sig`: after `ltl_leadsto`, `destruct Hphi` replaces the
  current `destruct Hat`; the link-chain body is untouched unless the
  `LeadsTo_trans` attempt pays.

### S2: Stay/progress family assessment (design note, no tactic forcing) [done] (assessment only, no .v change)

**Code:** no `.v` changes expected. Verify by `rocq_start` inspection that
`reduce`/`apply`/`alloc1`/`alloc2` stay lemmas are `stay_scheme`
instances (already confirmed by grep at planning time) and that
`prepare_stay_when_notdone`'s step residual (one-step drive, `joint_traj_S`,
`step_prepare_eval`) dominates its ~55-line proof, so a bounded-induction
tactic would save only the `induction`/`eq_dec` header. Only if that
inspection shows a materially different picture, migrate
`prepare_stay_when_notdone` to `stay_scheme` (statement unchanged) as a
separate, build-gated commit.
**Tests:** if any `.v` change is made: `rocq_compile_file mode=full` +
`dune build` green. Otherwise no build change.
**Docs:** append a `## Design Notes` section to this plan recording: the
stay family is scheme-factored via `Util.stay_scheme`; `LtlTac` fits
`LeadsTo`-shaped goals, not scheme instantiations; bounded progress
lemmas are content proofs over the stay family. Sync the plan mirror.

**Spec:**
- Ground with `grep -n stay_scheme` + one `rocq_start` on
  `prepare_stay_when_notdone` to confirm the residual shape.
- Do not extend `LtlTac` with a bounded-induction tactic unless the POC
  shows ≥25% proof-line reduction on `prepare_stay_when_notdone` with no
  statement change; record the verdict either way.

### S3: Docs + quality gate [done] (e6b2b07; review fixes 2d6dbbd + follow-up)

**Code:** no `.v` changes except rocqdoc-comment corrections if a header
claim is still inaccurate after S1.
**Tests:** quality gate: `dune build` exit 0; `rocqchk` over the dune
build tree; `dune build @doc` exit 0; zero `Admitted`/`Admit`/`Abort`.
**Docs:** `docs/design.md` — extend the #104 LTL-automation bullet with
the #105 outcome (link lemmas automated; stay family scheme-factored via
`Util.stay_scheme`, not LTL tactics). Verify `docs/cu-signatures.md`
needs no update.
**Spec:**
- Whole-repo code review of `dev...HEAD` first; last commit carries
  `Closes #105`; merge feature branch to `dev`; do not push.

## Design Notes (discovered during implementation)

### Stay family is scheme-factored, not LTL-shaped (S2 verdict)

Verified against live sources: `reduce_stay_when_notdone` (`:757`),
`apply_stay_when_notdone` (`:942`), and `alloc1_stay_when_waiting1`
(`:1175`) are instances of `Util.stay_scheme` (`Util.v:559`); `alloc2`
is an alias of `alloc1`. The induction skeleton is already factored
out — their proofs are one-step `cu_drive` asserts. Only
`prepare_stay_when_notdone` (`:290`) is hand-rolled; after
`induction k; intros j Hjle`, its step goal still requires the full
one-step content (`cu_drive_prepare_parts`, `joint_traj_S`,
`step_prepare_eval`, re-feeding the `k`-dependent `Hout` hypothesis
into the IH) — a bounded-induction `LtlTac` tactic would save only the
~3-line `induction`/`Nat.eq_dec` header of a ~60-line proof (well
under the 25% adoption threshold). Bounded progress lemmas
(`reduce_progress` etc.) are content proofs over the stay family +
`bounded_first_witness`, not folded `BEven`/`BUntil` goals. Verdict:
`Util.stay_scheme` is the stay abstraction; `LtlTac` fits
`LeadsTo`-shaped goals (the #104/#105 progress and link laws), not
scheme instantiations. No `LtlTac` extension, no statement changes.

### CTL / CTL* preservation

[USER GUIDANCE] (verbatim): "Preserve CTl and CTL* fro the future. Use
LTL to automate proofs."
