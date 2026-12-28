(**
 * InfraSave — the SAVE + eval-concern sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C5 (SAVE + eval)** — the save-protocol trajectory ([save_traj]),
 * the per-phase [step_*_eval] lemmas (the [CtlAlloc] / [CtlFree1] / [CtlFree2]
 * / [CtlSave] branches of [Ctrl.cu_step], isolated so the bridge proofs can
 * [rewrite] with them robustly), and the held-request in-flight-window lemma
 * ([in_flight_open_until_handling]).
 *
 * **Why a separate module.** [MakeInfraSave] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C5
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends only on
 * [Core] — a node in the Organization-phase dependency graph.
 *
 * **[traj_alloc_shape] moved to [InfraAlloc] (C4 home).** The alloc-trajectory
 * shape lemma ([traj_alloc_shape]) is a C4 (alloc) lemma, not a C5 lemma: it
 * references the C4 alloc-protocol trajectory and its laws ([alloc_traj],
 * [pa_aux], [alloc_traj_from_checkready], [pa_pq_no_done_before_impl_initial_aux],
 * [PA_PQ_S]). It was originally proved here (instantiating [MakeInfraAlloc] as
 * the [IA] module) but has been moved to [InfraAlloc.v], where it is stated
 * over [InfraAlloc]'s own local aliases (unqualified). Its sole consumer is
 * the C6 bridge [alloc1_endpoint_alloc_state] (in [InfraBridge]), which
 * references it via its own [IA] module alias.
 *
 * **No [InfraCore] dependency.** The C5 lemmas do not use the shared
 * iteration helpers ([iter_S] / [iter_comm] / [iter_add]) or the C1 basic
 * props ([step_ctl] / [cu_drive_preserves_consistent] /
 * [proto_consistent_preserved]) as top-level references: the [iter_S] /
 * [iter_comm] occurrences in [in_flight_open_until_handling] are *local*
 * [assert] blocks (self-contained, re-proven in place), not references to the
 * [InfraCore] lemmas. So no [InfraCore] instantiation ([IC] module) is needed.
 *
 * **Temporary duplication.** This subtask is *additive*: the C5 content
 * still lives in [Infra] until S18 deletes it. The two copies are in distinct
 * modules (no name collision) and the build stays green throughout.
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
Require Import ChannelSig.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import MemContents.
Require Import Core.

Open Scope nat_scope.
Open Scope bool_scope.

 Module MakeInfraSave
     (clk : ClockCfg)
     (ctx : ComputeUnitContext)
     (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
     (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
     (ap_mem_cfg : MemCfg) (ApMem : Mem.MemorySig clk ap_mem_cfg)
     (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
     (mem_cfg : MemCfg) (Mem : MemorySig clk ctx mem_cfg)
     (MemClk : LamaGraph.Arch.Mem.MemorySig clk mem_cfg) (Dec : DecodeSig ctx mem_cfg)
     (Loader : LoaderSig clk ctx mem_cfg MemClk Dec)
     (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
     (Processor : ReductionResultProcessorSig clk ctx mem_cfg MemClk Dec
                      ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (Rhs : RhsShapeSig clk ctx)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
     (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs)
     (Core : Core.CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor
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


   (** [save_traj] is the **save-protocol trajectory** (the joint state +
       live storage after [n] [PS.pstep] + [PS.Rp.step] iterations). It is
       the shared-core definition ([Core.save_traj], issue #92 S29b),
       re-aliased here so the local references are unchanged. *)
   Definition save_traj := Core.save_traj.

    (** [step_alloc_eval] is the [CtlAlloc] branch of [Ctrl.cu_step] (the
        [step] evaluation in [CtlAlloc]), restated over the local [step] so
        [rewrite]s match. The proof delegates to the shared-core definition
        ([Core.step_alloc_eval], issue #92 S29b). *)
    Lemma step_alloc_eval (st : t) :
      Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc ->
      step st =
        if Ctrl.ctl_alloc_done (Ctrl.cu_drive st)
        then Ctrl.mkCuState CtlReduce Ctrl.PLNone
             (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
             (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.seed_red (Ctrl.cu_drive st))
             (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
             (Ctrl.cu_mem (Ctrl.cu_drive st))
        else Ctrl.cu_drive st.
    Proof.
      intro Hph.
      change (step st) with (Core.step st).
      exact (Core.step_alloc_eval st Hph).
    Qed.

   (** [step_free1_eval] is the [CtlFree1] branch of [Ctrl.cu_step] (the
       [step] evaluation in [CtlFree1]), restated over the local [step] so
       [rewrite]s match. The proof delegates to the shared-core definition
       ([Core.step_free1_eval], issue #92 S29b). *)
   Lemma step_free1_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree1 ->
     step st =
       if Ctrl.ctl_free1_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlFree2 (Ctrl.cu_proto (Ctrl.cu_drive st))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
            (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (step st) with (Core.step st).
     exact (Core.step_free1_eval st Hph).
   Qed.

   (** [step_free2_eval] is the [CtlFree2] branch of [Ctrl.cu_step] (the
       [step] evaluation in [CtlFree2]), restated over the local [step] so
       [rewrite]s match. The proof delegates to the shared-core definition
       ([Core.step_free2_eval], issue #92 S29b). *)
   Lemma step_free2_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree2 ->
     step st =
       if Ctrl.ctl_free2_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlSave
            (Ctrl.PLSave (Ctrl.init_save_proto (Ctrl.cu_drive st)))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
            (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (step st) with (Core.step st).
     exact (Core.step_free2_eval st Hph).
   Qed.

   (** [step_save_eval] is the [CtlSave] branch of [Ctrl.cu_step] (the [step]
       evaluation in [CtlSave], which is unconditional), restated over the
       local [step] so [rewrite]s match. The proof delegates to the
       shared-core definition ([Core.step_save_eval], issue #92 S29b). *)
   Lemma step_save_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlSave ->
     step st =
       Ctrl.mkCuState CtlIdle Ctrl.PLNone
         (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
         (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
         (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
         (Ctrl.cu_mem (Ctrl.cu_drive st)).
   Proof.
     intro Hph.
     change (step st) with (Core.step st).
     exact (Core.step_save_eval st Hph).
   Qed.

   (** [in_flight_open_until_handling]: along the held-request [f]-trajectory
       from a quiescent [A0] (where [f s = Alloc.step s (Some 1) None]), the
       alloc in-flight window is [true] at the **handling cycle** [iter f (m-1)
       A0] — the first cycle at which the response becomes observable.
       **Why it holds.** The window opens on the first [Some 1] step
       ([in_flight_alloc_consistent], 2nd conjunct: quiescent + request =>
       in-flight) and stays open while the response is not yet observable
       ([in_flight_alloc_held], G5). Since [m-1] is the first observable
       cycle (the response is observable at [iter f (m-1) A0] but not at any
       earlier [iter f j A0]) and [m-1 >= 1] (the [2 <= m] premise: the
       response is not observable at the quiescent entry [A0]), the window is
       still open there (it clears one step *after* the response is produced,
       by the 3rd conjunct). *)
   Lemma in_flight_open_until_handling (A0 : Alloc.t) (m : nat) (a : nat) :
     Alloc.in_flight_alloc A0 = false ->
     2 <= m ->
     Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0) (Some a) None <> None ->
     (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) j A0) (Some a) None = None) ->
     Alloc.in_flight_alloc (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0) = true.
   Proof.
     set (f := fun s' : Alloc.t => Alloc.step s' (Some a) None).
     change (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0) with (iter f (m - 1) A0) in *.
     intros Hq Hmpos Hobs Hnotobs.
     (* The window is open at every cycle [1..r] whenever the response is not
        observable at any cycle [< r] (it opens at cycle 1 and is held open by
        G5 until the response appears; at [r] itself it is still open). *)
     assert (Hopen : forall r,
              (forall j, j < r -> Alloc.alloc_out (iter f j A0) (Some a) None = None) ->
              forall j, 1 <= j -> j <= r -> Alloc.in_flight_alloc (iter f j A0) = true).
     { intros r Hnot j Hj1 Hjr.
       (* Local iter laws (the global ones are defined later in the file). *)
       induction j as [| j' IHj]; intros.
       - (* j = 0: contradicts Hj1 : 1 <= 0. *)
         exfalso. lia.
       - (* j = S j'. *)
         destruct j' as [| j''].
         + (* j = 1: the window opens on the first Some-1 step (2nd conjunct). *)
           refine (proj1 (proj2 (Alloc.in_flight_alloc_consistent) A0 (Some a) None) Hq _).
           cbn. intros. discriminate.
         + (* j = S (S j''): held open by G5 (in-flight + response not yet
              observable at the predecessor). Bridge the nested iter to the
              single-step form G5 expects. *)
           rewrite (iter_step _ f (S j'') A0).
           apply (Alloc.in_flight_alloc_held (iter f (S j'') A0) a).
           apply IHj. lia. lia.
           apply Hnot. lia. }
     (* m >= 2, so m - 1 >= 1. Apply Hopen at r = m - 1, j = m - 1 (the first
        observable cycle). *)
     apply (Hopen (m - 1) Hnotobs (m - 1)).
     - lia.
     - lia.
   Qed.

End MakeInfraSave.
