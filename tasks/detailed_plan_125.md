# Detailed plan — issue #125: Round 2 Ltac batch

Source: Arch review round 2, `duplication.md` findings 4–6, 8, 9,
`simplification.md` N12 (HEAD `c250cc9` after #121–#124). **Proof
bodies / tactic definitions only, no statement changes.**
Opportunistic: skip any item that does not verify cleanly. `dune
build` + `dune build @doc` green per subtask; `rocqchk` at end.
Last commit carries `Closes #125`.

## S1: Core Ltacs - en_*_drives_* trio + hrel pair-form [done] (5372770)

File: `src/Arch/Core.v`, plus `src/Arch/Tactics.v` (hrel_carry_stay).

1. `en_load_drives_loader` (:2172), `en_red_drives_reducer` (:2187),
   `en_proc_drives_processor` (:2201): 9-line proofs, identical except
   `unfold en_* in Hen` and the RHS. One Ltac taking the `en_*`
   definition as a `constr` argument; body:
   `destruct (cu_ctl ...) eqn:Hph; destruct (cu_proto ...) eqn:Hpr;
   cbn in Hen; try discriminate Hen; unfold Ctrl.cu_drive; rewrite
   Hph, Hpr; cbn; reflexivity.` Verify each via rocq-mcp.
2. `hrel_load_prepare` (:1548-1570), `hrel_proc_apply` (:1588-1610):
   8-line manual tails vs the single-projection `hrel_stor`/
   `hrel_alloc`/`hrel_red` (one `hrel_carry …` line). `hrel_carry`
   matches only `?proj (drive ?st) = _`, so it cannot fire on the
   pair form. Add a `hrel_carry_stay` Ltac variant (intro phase
   hypothesis, `rewrite` it, destruct only `cu_proto`). Define it in
   Tactics.v if Core already imports it (check), else locally in
   Core.v. Verify both sites via rocq-mcp.

## S2: stay_when_* asserts + InfraBridge phase-step + InfraEntry quiescent [done] (6b2a356)

Files: `src/Arch/InfraGet.v`, `InfraStayProg.v`, `InfraProgress.v`,
`InfraBridge.v`, `InfraEntry.v`, `Tactics.v` (only as needed for new
Ltacs).

1. Six `Util.stay_scheme` instantiations (plan originally said seven;
   `InfraStayProg.v:255` is a manual induction, not an instance) (`InfraGet.v:281`,
   `InfraStayProg.v:255,722,907,1140`, `InfraProgress.v:991,1057`).
   Add an Ltac for the fully mechanical `Hdrive_ctl` and
   `Hstep_false` discharge asserts (identical modulo names); do NOT
   lemma-factor the whole instance — `Hdrive_proto`/`Hdone_false`/
   `Hwire` genuinely depend on trajectory/done window.
2. `InfraBridge` phase-step lemmas: `free1/free2_next_phase` +
   `free1/free2_stay_phase` + `save_next_phase` (11 lines each, same
   skeleton). An Ltac (`phase_step_next`/`phase_step_stay`) in
   Tactics.v or locally in InfraBridge.v.
3. `InfraEntry` `alloc2_entry_pa_quiescent` (:374) vs
   `alloc2_entry_pf_quiescent` (:415): 12-line proofs identical except
   final `exact (proj1 …)`/`proj2 …` and the `PA.Rp`/`PF.Rp` window.
   Parameterise over the `in_flight` projection + projection
   selector (as a local Ltac or a small lemma). Skip if the
   parameterisation is not clean.

Verify each Ltac use via rocq-mcp before applying; migrate one file
at a time, build green after each.

## S3: CtlStar conj trio + pcorrect assessment [done: conj landed; pcorrect skipped - shape would reorder responder proofs] (e64c373)

Files: `src/Arch/CtlStar.v`, `src/Arch/ComputeUnitProto.v`.

1. `CtlStar.v` `A_conj` (:311), `G_conj` (:385), `pBAlways_conj`
   (:508): byte-identical 10-line proofs, differing only in the
   quantified witness. A `distribute_conj` Ltac collapses each to one
   line. Verify one, then the rest.
2. `ComputeUnitProto.pcorrect` quartet (:1036,1322,1580,1825):
   identical 5-line proofs. A generic home would need a
   responder shape carrying `resp_valid`/`correct` (`ResponderShape`,
   ChannelSig.v:187, does not). Only do this if a `correct`-carrying
   shape is added deliberately; otherwise skip and report (expected
   outcome: skip).

## S4: cbn; repeat (rewrite let_pair_eq); cbn. batches [done: InfraFree/InfraGet/InfraAlloc/CUHelpers; CUAlloc left - no goal chains] (4d00be7)

Files: as touched, one file at a time (verify each). Sites from
review: `InfraAlloc.v:467-512` (`pa_aux_size_one_step`), `:560-619`
(`pa_aux_len_progress_step`), `InfraFree.v:164-201`
(`pf_is_pending2_mono`, 8 copies), `InfraGet.v:204-234`
(`pg_is_loaded_mono`, 5 copies), `CUHelpers.v:678-715`
(`pstep_req_held_freepending`, 4 copies), `CUAlloc.v:530,642` base
cases. A file-local `Ltac unlet := repeat (rewrite let_pair_eq)`
plus `destruct ph as [| | |]; [ tac | tac | tac | … ]` for identical
first branches. No single site exceeds ~15 lines of saving; only
migrate where the batch actually collapses (do not churn sites where
each branch differs). Do NOT shadow the `let_pair_eq` lemma name with
a global Ltac (#120-S3 stretch-goal note). If time runs short, do
the highest-copy files only (InfraFree, InfraGet, InfraAlloc) and
report the rest as residual.

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: proof bodies /
tactic definitions only, every Ltac use verified, no statement
changes, no `Admitted`/`Admit`/`Abort`. Quality gate: `dune build`,
`dune build @doc`, `rocqchk`. Merge fast-forward to `dev`; do not
push unless asked.
