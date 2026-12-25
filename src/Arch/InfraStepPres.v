(**
 * InfraStepPres — the STEP-PRESERVATION sub-functor of the Organization
 * phase (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C12 (step-preservation)** — the [cu_drive_preserves_ctl] lemma
 * and the [step_preserves_*] lemmas (the per-phase "step preserves the
 * undriven parts" laws, moved from [MakeComputeUnit] in R1).
 *
 * **Why a separate module.** [MakeInfraStepPres] re-establishes the
 * *identical* local aliases from its *own* [Core.MakeCore] instantiation, so
 * the C12 lemmas move here with their statements and proof bodies unchanged
 * except for a mechanical module-qualifier change on the cross-concern
 * references below. It is a self-contained functor over the part Sigs (the
 * same parameters as [MakeInfra]) and depends on [Core] and, for the
 * cross-concern references, on [InfraBridge] / [InfraGet] — nodes in the
 * Organization-phase dependency graph.
 *
 * **Cross-concern dependencies.** The C12 lemmas reference the C7
 * step-evaluation lemma ([step_prepare_eval] — in [InfraBridge]) and the C2
 * step-evaluation lemma ([step_get_eval] — in [InfraGet]). Those are
 * re-established here by instantiating [MakeInfraBridge] / [MakeInfraGet] as
 * the [IB] / [IG] modules, and the references are qualified accordingly (a
 * mechanical reference qualification — the proof content is unchanged).
 *
 * **Non-convertible module projections.** Because [IB] / [IG] are *separate*
 * [Core.MakeCore] instantiations, their [*.t] / [*.step] / [*.Ctrl.*]
 * projections are **not convertible** to this module's local [t] / [step] /
 * [Ctrl.*] (two module-functor applications of [Core.MakeCore] yield
 * non-convertible module projections). So a C12 lemma that references a
 * sub-functor's [t]-stated lemma is stated and proved entirely over that
 * sub-functor's projections — a mechanical module-qualifier change (the
 * tactics are unchanged), not a proof-content edit:
 * - [step_preserves_alloc_red_proc_stor_in_prepare] is over [IB.*] (it calls
 *   [IB.step_prepare_eval], which is stated over [IB.t]);
 * - [step_preserves_load_alloc_red_proc_mem_in_get] is over [IG.*] (it calls
 *   [IG.step_get_eval], which is stated over [IG.t]).
 * The local [cu_drive_preserves_ctl] (stated over the local [t]) is
 * **re-proven** over [IB.t] / [IG.t] ([cu_drive_preserves_ctl_IB] /
 * [cu_drive_preserves_ctl_IG]) so the qualified lemmas can call it — a
 * mechanical re-proof (the proof content is unchanged).
 *
 * **Temporary duplication.** This subtask is *additive*: the C12 content
 * still lives in [Infra] until S18 deletes it. The two copies are in
 * distinct modules (no name collision) and the build stays green throughout.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import ClockDomain.
Require Import Util.
Require Import LamaGraph.Arch.Agent.
Require Import Allocator.
Require Import ActivePairsStorage.
Require Import ActivePairsLoader.
Require Import Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.RhsShape.
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import Protocol.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import Core.
Require Import InfraBridge.
Require Import InfraGet.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfraStepPres
     (clk : ClockCfg)
     (ctx : ComputeUnitContext)
     (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
     (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
     (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
     (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
     (loader_cfg : LoaderParams ctx) (Rd : MemoryReaderSig clk ctx loader_cfg)
     (Loader : LoaderSig clk ctx loader_cfg Rd)
     (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
     (proc_cfg : ProcessorParams ctx) (Wr : MemoryWriterSig clk ctx proc_cfg)
     (Bridge : MemoryBridge clk ctx loader_cfg proc_cfg Rd Wr)
     (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (Rhs : RhsShapeSig clk ctx)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
     (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs)
     (Core : Core.CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
       Rhs agent_size agent_tag align).



   (** [Core] is the **shared** core (issue #92 S18): the controller FSM alias
       ([Ctrl]), the opaque composite state ([t]), the initial state ([init]),
       the per-cycle transition ([step]), the status window ([status]), the
       auxiliary predicates ([has_reducible_pair], [completed_reduction]), the
       global bound ([global_cycle_bound]), the representation invariant
       ([rep_inv]), and the phase-aware entry condition ([well_configured]).
       It is **threaded as a [CoreSig] parameter** (the same [Core.MakeCore]
       instance as [Infra]'s local aliases, passed in by [Infra]), so this
       sub-functor's [Ctrl] / [t] / [step] references are the *same* module
       instance as [Infra]'s — the re-export [rewrite]s in [MakeComputeUnit]
       match syntactically. The local aliases below re-establish the same
       names from the parameter. *)

   Module Ctrl := Core.Ctrl.

   Definition t := Core.t.
   Definition init : t := Core.init.
   Definition step (s : t) : t := Core.step s.
   Definition status (s : t) : cu_status := Core.status s.
   Definition has_reducible_pair (s : t) : Prop := Core.has_reducible_pair s.
   Definition completed_reduction (s s' : t) : Prop := Core.completed_reduction s s'.
   Definition global_cycle_bound (s : t) : nat := Core.global_cycle_bound s.
   Definition rep_inv (s : t) (N : Net ctx.A) : Prop := Core.rep_inv s N.
   Definition well_configured (s : t) : Prop := Core.well_configured s.


   (** [IB] is the BRIDGE sub-functor ([MakeInfraBridge]) instantiated over
       the *same* parameters, re-establishing the C7 step-evaluation lemma
       ([step_prepare_eval], stated over [IB.t]). The C12 lemma
       [step_preserves_alloc_red_proc_stor_in_prepare] is stated over [IB.*]
       (see the module header). *)
   Module IB := MakeInfraBridge clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.

   (** [IG] is the GET sub-functor ([MakeInfraGet]) instantiated over the
       *same* parameters, re-establishing the C2 step-evaluation lemma
       ([step_get_eval], stated over [IG.t]). The C12 lemma
       [step_preserves_load_alloc_red_proc_mem_in_get] is stated over [IG.*]
       (see the module header). *)
   Module IG := MakeInfraGet clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.


  (**************************************************************************)
  (** ** Moved step-preservation lemmas (R1, from MakeComputeUnit.v) *)

  Lemma cu_drive_preserves_ctl (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = Ctrl.cu_ctl st.
  Proof.
    destruct st as [p pr al sto lo rd prc mem].
    unfold Ctrl.cu_drive.
    destruct p; destruct pr; cbn; repeat (rewrite let_pair_eq); cbn; reflexivity.
  Qed.

  Lemma step_preserves_alloc_in_apply (s : t) :
    Ctrl.cu_ctl s = CtlApply ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s.
  Proof.
    intro Hctl.
    unfold step, Core.step. unfold Ctrl.cu_step.
    (* cu_step s = let st' := cu_drive s in match cu_ctl st' with ... *)
    (* cu_ctl (cu_drive s) = CtlApply (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlApply).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_alloc (cu_drive s) = cu_alloc s (cu_drive preserves cu_alloc in CtlApply). *)
    assert (Halloc_drive : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - (* PLNone: the CtlApply branch of cu_drive. *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLGet: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLFree: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLSave: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    (* Rewrite it to CtlApply using Hctl_drive. *)
    rewrite Hctl_drive.
    cbn.
    (* CtlApply branch: if ctl_apply_done then ... else st'. *)
    (* In both sub-cases, cu_alloc is cu_alloc (cu_drive s). *)
    destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hd.
    + cbn. rewrite <- Halloc_drive. reflexivity.
    + cbn. rewrite <- Halloc_drive. reflexivity.
  Qed.

  Lemma step_preserves_alloc_proc_in_reduce (s : t) :
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s.
  Proof.
    intro Hctl.
    unfold step, Core.step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlReduce (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlReduce).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_alloc (cu_drive s) = cu_alloc s (cu_drive preserves cu_alloc in CtlReduce). *)
    assert (Halloc_drive : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    (* Rewrite it to CtlReduce using Hctl_drive. *)
    rewrite Hctl_drive.
    cbn.
    (* CtlReduce branch: if ctl_reduce_done then ... else st'. *)
    (* In both sub-cases, cu_alloc is that of (cu_drive s). The done branch
       seeds cu_proc, so no cu_proc conjunct is claimed unconditionally. *)
    destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hd.
    + cbn. rewrite <- Halloc_drive. reflexivity.
    + cbn. rewrite <- Halloc_drive. reflexivity.
  Qed.

  Lemma step_preserves_alloc_proc_in_reduce_stay (s : t) :
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.ctl_reduce_done (Ctrl.cu_drive s) = false ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s.
  Proof.
    intros Hctl Hdone.
    unfold step, Core.step. unfold Ctrl.cu_step.
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlReduce).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    assert (Halloc_drive : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    simpl.
    rewrite Hctl_drive.
    cbn.
    (* Not done: the else branch carries cu_proc from (cu_drive s). *)
    destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hd.
    + discriminate Hdone.
    + cbn. split.
      - rewrite <- Halloc_drive. reflexivity.
      - rewrite <- Hproc_drive. reflexivity.
  Qed.

  Lemma step_preserves_red_proc_stor_in_alloc2 (s : t) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    intro Hctl.
    unfold step, Core.step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlAlloc (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_proc (cu_drive s) = cu_proc s. *)
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_stor (cu_drive s) = cu_stor s. *)
    assert (Hstor_drive : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    rewrite Hctl_drive.
    cbn.
    (* CtlAlloc branch: if ctl_alloc_done then ... else st'. *)
    (* In both sub-cases, cu_proc and cu_stor are those of (cu_drive s). The done branch seeds cu_red, so no cu_red conjunct is claimed unconditionally. *)
    destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hd.
    * cbn. split.
      - rewrite <- Hproc_drive. reflexivity.
      - rewrite <- Hstor_drive. reflexivity.
    * cbn. split.
      - rewrite <- Hproc_drive. reflexivity.
      - rewrite <- Hstor_drive. reflexivity.
  Qed.

  Lemma step_preserves_red_proc_stor_in_alloc2_stay (s : t) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.ctl_alloc_done (Ctrl.cu_drive s) = false ->
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    intros Hctl Hdone.
    unfold step, Core.step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlAlloc (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_red (cu_drive s) = cu_red s (cu_drive preserves cu_red in CtlAlloc).
       The CtlAlloc branch body has a let-binding, so a second [cbn] is needed
       to push the projection through the let. *)
    assert (Hred_drive : Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_proc (cu_drive s) = cu_proc s. *)
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_stor (cu_drive s) = cu_stor s. *)
    assert (Hstor_drive : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    rewrite Hctl_drive.
    cbn.
    (* CtlAlloc branch: if ctl_alloc_done then ... else st'. *)
    (* In both sub-cases, cu_red / cu_proc / cu_stor are those of (cu_drive s). *)
    destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hd.
    * discriminate Hdone.
    * cbn. split.
      + rewrite <- Hred_drive. reflexivity.
      + split.
        - rewrite <- Hproc_drive. reflexivity.
        - rewrite <- Hstor_drive. reflexivity.
  Qed.

  Lemma step_preserves_red_proc_stor_in_alloc1 (s : t) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    intro Hctl.
    unfold step, Core.step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlAlloc (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_proc (cu_drive s) = cu_proc s. *)
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_stor (cu_drive s) = cu_stor s. *)
    assert (Hstor_drive : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    rewrite Hctl_drive.
    cbn.
    (* CtlAlloc branch: if ctl_alloc_done then ... else st'. *)
    (* In both sub-cases, cu_proc and cu_stor are those of (cu_drive s). The done branch seeds cu_red, so no cu_red conjunct is claimed unconditionally. *)
    destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hd.
    * cbn. split.
      - rewrite <- Hproc_drive. reflexivity.
      - rewrite <- Hstor_drive. reflexivity.
    * cbn. split.
      - rewrite <- Hproc_drive. reflexivity.
      - rewrite <- Hstor_drive. reflexivity.
  Qed.

  Lemma step_preserves_red_proc_stor_in_alloc1_stay (s : t) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.ctl_alloc_done (Ctrl.cu_drive s) = false ->
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    intros Hctl Hdone.
    unfold step, Core.step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlAlloc (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_red (cu_drive s) = cu_red s (cu_drive preserves cu_red in CtlAlloc).
       The CtlAlloc branch body has a let-binding, so a second [cbn] is needed
       to push the projection through the let. *)
    assert (Hred_drive : Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_proc (cu_drive s) = cu_proc s. *)
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_stor (cu_drive s) = cu_stor s. *)
    assert (Hstor_drive : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    rewrite Hctl_drive.
    cbn.
    (* CtlAlloc branch: if ctl_alloc_done then ... else st'. *)
    (* In both sub-cases, cu_red / cu_proc / cu_stor are those of (cu_drive s). *)
    destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hd.
    * discriminate Hdone.
    * cbn. split.
      + rewrite <- Hred_drive. reflexivity.
      + split.
        - rewrite <- Hproc_drive. reflexivity.
        - rewrite <- Hstor_drive. reflexivity.
  Qed.

  (** [step_preserves_rhs_in_alloc]: one [CtlAlloc] step leaves [cu_rhs]
      unchanged (the drive arm carries it through; issue #76, A7b). *)
  Lemma step_preserves_rhs_in_alloc (s : t) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_rhs (step s) = Ctrl.cu_rhs s.
  Proof.
    intro Hctl.
    unfold step, Core.step. unfold Ctrl.cu_step.
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    assert (Hrhs_drive : Ctrl.cu_rhs (Ctrl.cu_drive s) = Ctrl.cu_rhs s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    simpl.
    rewrite Hctl_drive.
    cbn.
    destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hd.
    * cbn. rewrite <- Hrhs_drive. reflexivity.
    * cbn. rewrite <- Hrhs_drive. reflexivity.
  Qed.


  (** [cu_drive_preserves_ctl_IB]: **mechanical re-proof** of the local
      [cu_drive_preserves_ctl] over the [IB] sub-functor's projections (the
      C12 lemma [step_preserves_alloc_red_proc_stor_in_prepare] is stated over
      [IB.*] and calls this lemma). The proof content is unchanged. *)
  Lemma cu_drive_preserves_ctl_IB (st : IB.t) :
    IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive st) = IB.Ctrl.cu_ctl st.
  Proof.
    destruct st as [p pr al sto lo rd prc mem].
    unfold IB.Ctrl.cu_drive.
    destruct p; destruct pr; cbn; repeat (rewrite let_pair_eq); cbn; reflexivity.
  Qed.

  (** [cu_drive_preserves_ctl_IG]: **mechanical re-proof** of the local
      [cu_drive_preserves_ctl] over the [IG] sub-functor's projections (the
      C12 lemma [step_preserves_load_alloc_red_proc_mem_in_get] is stated over
      [IG.*] and calls this lemma). The proof content is unchanged. *)
  Lemma cu_drive_preserves_ctl_IG (st : IG.t) :
    IG.Ctrl.cu_ctl (IG.Ctrl.cu_drive st) = IG.Ctrl.cu_ctl st.
  Proof.
    destruct st as [p pr al sto lo rd prc mem].
    unfold IG.Ctrl.cu_drive.
    destruct p; destruct pr; cbn; repeat (rewrite let_pair_eq); cbn; reflexivity.
  Qed.

  Lemma step_preserves_alloc_red_proc_stor_in_prepare (s : IB.t) :
    IB.Ctrl.cu_ctl s = CtlPrepare ->
    IB.Ctrl.cu_alloc (IB.step s) = IB.Ctrl.cu_alloc s /\
    IB.Ctrl.cu_red (IB.step s) = IB.Ctrl.cu_red s /\
    IB.Ctrl.cu_proc (IB.step s) = IB.Ctrl.cu_proc s /\
    IB.Ctrl.cu_stor (IB.step s) = IB.Ctrl.cu_stor s.
  Proof.
    intro Hctl.
    (* cu_ctl (cu_drive s) = CtlPrepare (by cu_drive_preserves_ctl_IB + Hctl). *)
    assert (Hctl_drive : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive s) = CtlPrepare).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl_IB s). }
    (* cu_drive in CtlPrepare preserves alloc/red/proc/stor (only the loader
       is stepped). The CtlPrepare branch has no let-pair, so [cbn] reduces
       the projections directly. *)
    assert (Halloc_drive : IB.Ctrl.cu_alloc (IB.Ctrl.cu_drive s) = IB.Ctrl.cu_alloc s).
    { unfold IB.Ctrl.cu_drive.
      destruct (IB.Ctrl.cu_proto s).
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    assert (Hred_drive : IB.Ctrl.cu_red (IB.Ctrl.cu_drive s) = IB.Ctrl.cu_red s).
    { unfold IB.Ctrl.cu_drive.
      destruct (IB.Ctrl.cu_proto s).
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    assert (Hproc_drive : IB.Ctrl.cu_proc (IB.Ctrl.cu_drive s) = IB.Ctrl.cu_proc s).
    { unfold IB.Ctrl.cu_drive.
      destruct (IB.Ctrl.cu_proto s).
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    assert (Hstor_drive : IB.Ctrl.cu_stor (IB.Ctrl.cu_drive s) = IB.Ctrl.cu_stor s).
    { unfold IB.Ctrl.cu_drive.
      destruct (IB.Ctrl.cu_proto s).
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* IB.step s via IB.step_prepare_eval (requires cu_ctl (cu_drive s) = CtlPrepare). *)
    pose proof (IB.step_prepare_eval s Hctl_drive) as Hsae.
    rewrite Hsae.
    destruct (IB.Ctrl.ctl_prepare_done (IB.Ctrl.cu_drive s)) eqn:Hd.
    - (* done = true: IB.step s = mkCuState CtlAlloc ... (parts from cu_drive s). *)
      cbn. repeat split.
      + rewrite Halloc_drive. reflexivity.
      + rewrite Hred_drive. reflexivity.
      + rewrite Hproc_drive. reflexivity.
      + rewrite Hstor_drive. reflexivity.
    - (* done = false: IB.step s = cu_drive s. *)
      cbn. repeat split.
      + rewrite Halloc_drive. reflexivity.
      + rewrite Hred_drive. reflexivity.
      + rewrite Hproc_drive. reflexivity.
      + rewrite Hstor_drive. reflexivity.
  Qed.

  Lemma step_preserves_load_alloc_red_proc_mem_in_get (s : IG.t) :
    IG.Ctrl.cu_ctl s = CtlGet ->
    IG.Ctrl.cu_alloc (IG.step s) = IG.Ctrl.cu_alloc s /\
    IG.Ctrl.cu_red (IG.step s) = IG.Ctrl.cu_red s /\
    IG.Ctrl.cu_proc (IG.step s) = IG.Ctrl.cu_proc s.
  Proof.
    intro Hctl.
    assert (Hctl_drive : IG.Ctrl.cu_ctl (IG.Ctrl.cu_drive s) = CtlGet).
    { rewrite (cu_drive_preserves_ctl_IG s). exact Hctl. }
    pose proof (IG.step_get_eval s Hctl_drive) as Hsge.
    rewrite Hsge.
    destruct (IG.Ctrl.ctl_get_done (IG.Ctrl.cu_drive s)) eqn:Hdone.
    - repeat (rewrite let_pair_eq).
      cbn.
      repeat split.
      + assert (Hal : IG.Ctrl.cu_alloc (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_alloc s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hal.
      + assert (Hrd : IG.Ctrl.cu_red (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_red s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hrd.
      + assert (Hpc : IG.Ctrl.cu_proc (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_proc s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hpc.
    - cbn.
      repeat split.
      + assert (Hal : IG.Ctrl.cu_alloc (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_alloc s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hal.
      + assert (Hrd : IG.Ctrl.cu_red (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_red s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hrd.
      + assert (Hpc : IG.Ctrl.cu_proc (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_proc s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hpc.
  Qed.

  Lemma step_preserves_load_alloc_red_proc_mem_in_get_stay (s : IG.t) :
    IG.Ctrl.cu_ctl s = CtlGet ->
    IG.Ctrl.ctl_get_done (IG.Ctrl.cu_drive s) = false ->
    IG.Ctrl.cu_load (IG.step s) = IG.Ctrl.cu_load s /\
    IG.Ctrl.cu_alloc (IG.step s) = IG.Ctrl.cu_alloc s /\
    IG.Ctrl.cu_red (IG.step s) = IG.Ctrl.cu_red s /\
    IG.Ctrl.cu_proc (IG.step s) = IG.Ctrl.cu_proc s.
  Proof.
    intros Hctl Hdone.
    assert (Hctl_drive : IG.Ctrl.cu_ctl (IG.Ctrl.cu_drive s) = CtlGet).
    { rewrite (cu_drive_preserves_ctl_IG s). exact Hctl. }
    pose proof (IG.step_get_eval s Hctl_drive) as Hsge.
    rewrite Hsge.
    rewrite Hdone.
    cbn.
      repeat split.
      + assert (Hld : IG.Ctrl.cu_load (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_load s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hld.
      + assert (Hal : IG.Ctrl.cu_alloc (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_alloc s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hal.
      + assert (Hrd : IG.Ctrl.cu_red (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_red s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hrd.
      + assert (Hpc : IG.Ctrl.cu_proc (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_proc s).
        { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
          - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
        exact Hpc.
  Qed.

  (** [step_preserves_rhs_in_get]: one [CtlGet] step leaves [cu_rhs]
      unchanged (the get drive arm carries it through; issue #76, A7b). *)
  Lemma step_preserves_rhs_in_get (s : IG.t) :
    IG.Ctrl.cu_ctl s = CtlGet ->
    IG.Ctrl.cu_rhs (IG.step s) = IG.Ctrl.cu_rhs s.
  Proof.
    intro Hctl.
    assert (Hctl_drive : IG.Ctrl.cu_ctl (IG.Ctrl.cu_drive s) = CtlGet).
    { rewrite (cu_drive_preserves_ctl_IG s). exact Hctl. }
    pose proof (IG.step_get_eval s Hctl_drive) as Hsge.
    rewrite Hsge.
    destruct (IG.Ctrl.ctl_get_done (IG.Ctrl.cu_drive s)) eqn:Hdone.
    - repeat (rewrite let_pair_eq).
      cbn.
      assert (Hrs : IG.Ctrl.cu_rhs (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_rhs s).
      { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
      exact Hrs.
    - cbn.
      assert (Hrs : IG.Ctrl.cu_rhs (IG.Ctrl.cu_drive s) = IG.Ctrl.cu_rhs s).
      { unfold IG.Ctrl.cu_drive. destruct (IG.Ctrl.cu_proto s).
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. rewrite Hctl. cbn. reflexivity. }
      exact Hrs.
  Qed.

End MakeInfraStepPres.
