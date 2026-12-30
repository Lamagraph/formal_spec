# Detailed plan — issue #104: Automate `progress_sig` proofs with LTL (split Task A)

## Decision record

- [USER GUIDANCE] (verbatim, issue #104): "Preserve CTl and CTL* fro the
  future. Use LTL to automate proofs."
- CTL/CTL* (`Ctl.v`, `CtlTac.v`, `CtlStar.v`, `CtlStarTac.v` + SelfTests)
  are **frozen**: no edits, no production imports, SelfTests stay in the
  build as a regression guard. Revival trigger: a future design introducing
  genuine nondeterminism.
- This task is split: #104 (here, `progress_sig` automation) and #105
  (stay/bounded-progress lemmas in `InfraStayProg` + `CUGlobal` link chain),
  which starts only after #104 lands.
- Statements are immutable: no `progress_sig` / `progress_*_sig` statement
  changes, no pinned-law changes. Only proof bodies (and the `LtlTac`
  import) change. Proving via rocq-mcp only; `dune build` is the final gate.

## Grounded inventory (verified against live sources, 2026-12-29)

- `Ltl.LeadsTo n φ ψ := forall k, φ k -> exists j, k <= j <= k + n /\ ψ j`
  (`src/Arch/Ltl.v:129`).
- `LtlTac.ltl_leadsto` (`src/Arch/LtlTac.v:298`): `ltl_simpl` (unfolds
  `LeadsTo` via `unfold`, then `cbn`), then `intros k Hphi; cbn`; residual
  `exists j, k <= j <= k + n /\ ?body2`. `ltl_auto` (`:362`) cascade driver.
- **No production file imports `LtlTac`** (only `CUGlobal.v:62`, which fires
  no `ltl_*` tactic; `LtlTacSelfTest.v` only). Each target file imports
  `Rtl` + `Ltl` already (bare names in most files, qualified in
  `Reducer`/`RhsShape`/`ChannelSig`).
- Targets (all `LeadsTo` over a held-input `sig_state` waveform, derived
  from an underlying `progress*` law via `sig_state_iter`):
  - `Allocator.v:517` `progress_alloc_sig`, `:535` `progress_free_sig`
    (both in `AllocatorSig`; `sig_state` at `:504`, `sig_state_iter` `:508`).
  - `ActivePairsStorage.v:483` `progress_sig` (doc at `:483`).
  - `ActivePairsLoader.v:361` `Parameter progress_sig` — **signature
    parameter, not a proof**: out of scope for migration; the feed/joint
    laws are recorded debt. Verify during S2a whether a derived
    `progress_sig` lemma exists elsewhere; if none, skip this file.
  - `Mem.v:387` `progress_read_sig`, `:401` `progress_write_sig`.
  - `Reducer.v:509` `progress_sig`.
  - `RhsShape.v:212` `progress_sig`.
  - `ReductionResultProcessor.v:565` `progress_sig`.
  - `ChannelSig.v:167` (`ChannelResponder.progress_sig`),
    `:232` (`ResponderSigState.progress_sig` — shared by all four
    responders via `Include`), `:397` and `:488`
    (`ChannelSig`/`MakeChannelSig` progress laws).
- Reuse: existing `Ltl` law set + `ltl_db` hints in `LtlTac.v`; the
  `ResponderSigState` functor (one trio, four `Include`s) means migrating
  `:232` covers all four responders at once.

### S1: POC — `Allocator.progress_alloc_sig` / `progress_free_sig` via `ltl_leadsto` [done] (899dbc0)

**Code:** `src/Arch/Allocator.v` — add `Require Import LtlTac.` next to the
existing `Rtl`/`Ltl` imports; replace the proof bodies of
`progress_alloc_sig` (`:517`) and `progress_free_sig` (`:535`) with
`ltl_leadsto`-driven proofs. Statements byte-identical.
**Tests:** `rocq_compile_file mode=full` green for `Allocator.v`; the two
proofs must actually invoke `ltl_leadsto` (or `ltl_auto` if it closes the
skeleton and leaves a strictly smaller residual); zero `Admitted`/`Admit`/
`Abort`; `dune build` green.
**Docs:** none beyond the existing rocqdoc comments (the "so the
[Ltl]/[LtlTac] layer fires on it" claim becomes true for this file).

**Spec:**
- Ground first: `rocq_start` on `progress_alloc_sig`, confirm the goal
  shape after `ltl_leadsto` (expect `Hphi : k = 0 /\ ar <> None`, residual
  `exists j, k <= j <= k + cycle_bound s ar fr /\ alloc_out (sig_state …) … <> None`).
- Intended shape: `intros s ar fr Har. ltl_leadsto. destruct Hphi as
  [Hk0 _]. subst k. destruct (progress_alloc s ar fr Har) as [n [Hn Hout]].
  exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.` (adapt if
  the residual differs; mirror for free with `progress_free`/`free_out`).
- If `ltl_leadsto` fails on the real shape, STOP and report the exact
  Goal/error (do not fall back to the manual proof silently): the sweep
  depends on the POC. A systematic tactic failure escalates to S1b
  (extend `LtlTac` minimally + CU-free `trace_of_step` SelfTest) as a
  separate subtask decided by the parent.

### S2a: Sweep part signatures — `ActivePairsStorage`, `Mem`, `Reducer`, `RhsShape`, `ReductionResultProcessor` [done] (d53ebba; follow-up ed1dc02 Loader.progress_joint_sig)

**Code:** add `Require Import LtlTac.` (bare or qualified, matching the
file's existing `Rtl`/`Ltl` import style) and migrate each `progress_sig` /
`progress_read_sig` / `progress_write_sig` proof to `ltl_leadsto` (or
`ltl_auto` where it leaves a smaller residual). Statements byte-identical.
Check `ActivePairsLoader.v:361`: if it is only the `Parameter`, record
"no proof to migrate" and leave the file untouched.
**Tests:** `rocq_compile_file mode=full` green per edited file; each proof
invokes `ltl_*`; zero `Admitted`/`Admit`/`Abort`; `dune build` green.
**Docs:** none (header claims become true).

**Spec:**
- One file at a time, `rocq_start` at each lemma, keep the underlying
  `progress*` + `sig_state_iter` residual pattern from S1; adapt only where
  the `sig_state` inputs differ (e.g. `Mem`'s `win`/`rin`, `Reducer`'s
  `busy` premise).
- If a file's proof shape does not fit `ltl_leadsto` (e.g. premise not of
  the `k = 0 /\ …` form), use the tactic for the skeleton only if it
  still applies after `intros`; otherwise leave the proof manual and
  record the exact obstruction in the subtask report (do not force it).

### S2b: Sweep `ChannelSig` — responder + channel progress laws [done] (12fa68f)

**Code:** `src/Arch/ChannelSig.v` — add `Require Import LtlTac.`; migrate
`ChannelResponder.progress_sig` (`:167`), `ResponderSigState.progress_sig`
(`:232`), and the `ChannelSig`/`MakeChannelSig` laws (`:397`, `:488`).
Statements byte-identical. Note `:232` is the shared functor: one migration
covers all four `Make*Responder` `Include`s.
**Tests:** `rocq_compile_file mode=full` green; `dune build` green (this
touches the shared functor, so downstream `ComputeUnitProto` must still
compile); zero `Admitted`/`Admit`/`Abort`.
**Docs:** none (header claims become true).

**Spec:**
- Ground each lemma with `rocq_start` first; the `ChannelResponder` law
  takes `r <> None` and the channel laws take `rq`/`snap`/`live` — keep
  those premises introduced before the tactic fires, matching the S1
  pattern.

### S3: Docs + quality gate [done] (a568f90; review fix d3593c9)

**Code:** no `.v` changes except rocqdoc-comment corrections if a header
claim is still inaccurate after S1–S2b.
**Tests:** quality gate: `dune build` exit 0; `rocqchk` over the dune
build tree ("Modules were successfully checked"); `dune build @doc` exit
0; zero `Admitted`/`Admit`/`Abort` in `src/`.
**Docs:** `docs/design.md` — append a standing decision: LTL is the
automation layer for `progress_sig` laws (statements in `LeadsTo` form,
proofs via `LtlTac`); CTL/CTL* are preserved frozen for a future
nondeterministic design. Verify `docs/cu-signatures.md` needs no update
(no binder/header changes expected).
**Spec:**
- Whole-repo code review of `dev...HEAD` first (fix findings, then
  re-run the gate); last commit carries `Closes #104`; merge feature
  branch to `dev` (fast-forward if possible); do not push.

## Design Notes (discovered during implementation)

### CTL / CTL* preservation

[USER GUIDANCE] (verbatim): "Preserve CTl and CTL* fro the future. Use
LTL to automate proofs."
