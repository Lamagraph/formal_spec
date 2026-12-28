(**
 * InfraFree — the FREE-concern sub-functor of the Organization phase (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C3 (FREE)** — the free-protocol trajectory ([free_traj]) and its
 * laws ([free_traj_S], [PF_PQ_S]), the [pf_*] auxiliary predicates and their
 * monotonicity lemmas, and the free-phase inflight / phase / pstep lemmas.
 *
 * **Why a separate module.** [MakeInfraFree] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C3
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends only on
 * [Core] — a node in the Organization-phase dependency graph.
 *
 * **Temporary duplication.** This subtask is *additive*: the C3 content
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
Require Import Core.

Open Scope nat_scope.
Open Scope bool_scope.

 Module MakeInfraFree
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


   (**************************************************************************)
   (** ** Free-phase trajectory (free_traj + its laws) *)

   (** [free_traj] is the **free-protocol trajectory** (the joint state +
       live allocator after [n] [PF.pstep] + [PF.Rp.step] iterations). It is
       the shared-core definition ([Core.free_traj], issue #92 S29b),
       re-aliased here so the local references are unchanged. *)
   Definition free_traj := Core.free_traj.

   (** [FreeJoint] is the [JointTraj] bundle for the free channel
       (issue #98, S5), over the [Ctrl.PF] windows, with the one-step /
       base laws by [reflexivity]. Deliberately unsignatured (see
       [GetJoint] in [InfraGet]): it is checked against [JointTraj]
       only when [FreeJointBridge] is applied. Both bridge lemmas
       below ([free_traj_from_checkready{,2}]) are its
       [traj_from_checkready], at the [FreePending] and
       [FreePending2] entry auxes respectively. *)
   Module FreeJoint.
     Definition state := Ctrl.PF.state.
     Definition snap := Alloc.t.
     Definition pstep := Ctrl.PF.pstep.
     Definition PQ (rq : Ctrl.PF.Rq.t) (snap0 : snap) (live : Ctrl.PF.Rp.t)
         (k : nat) : (state * Ctrl.PF.Rp.t)%type :=
       Ctrl.PF.PQ rq snap0 live k.
     Definition traj := free_traj.
     Definition mk_state (ph : ChannelPhase) (rq : Ctrl.PF.Rq.t)
         (snap0 : snap) : state :=
       (ph, rq, snap0).
     Lemma Htraj_S : forall (st0 : state) (live : Ctrl.PF.Rp.t) (n : nat),
       traj st0 live (S n) =
         let (st, live') := traj st0 live n in
         let (st', resp_in) := pstep st live' in
         (st', Ctrl.PF.Rp.step live' resp_in).
     Proof. reflexivity. Qed.
     Lemma HPQ_S : forall (rq : Ctrl.PF.Rq.t) (snap0 : snap)
         (live : Ctrl.PF.Rp.t) (n : nat),
       PQ rq snap0 live (S n) =
         let (st, live') := PQ rq snap0 live n in
         let (st', resp_in) := pstep st live' in
         (st', Ctrl.PF.Rp.step live' resp_in).
     Proof. reflexivity. Qed.
     Lemma HPQ_0 : forall (rq : Ctrl.PF.Rq.t) (snap0 : snap)
         (live : Ctrl.PF.Rp.t),
       PQ rq snap0 live 0 = (mk_state Request rq snap0, live).
     Proof. reflexivity. Qed.
     Lemma Htraj_0 : forall (st0 : state) (live : Ctrl.PF.Rp.t),
       traj st0 live 0 = (st0, live).
     Proof. reflexivity. Qed.
   End FreeJoint.
   Module FreeJointBridge := JointTrajBridge p_free Ctrl.PF.Rq
       Ctrl.PF.Rp FreeJoint.

   (** [pf_aux frst] is the free protocol's requester auxiliary state (the 2nd
       component of the joint state): [FreePending _] before the first ack,
       [FreePending2 _] after the first ack, [Freed] after the second ack.
       [pf_is_pending2 frst] is its boolean form (progress >= 1), i.e. the
       [CtlFree1 -> CtlFree2] completion window. These are the windows the
       Free1-phase progress argument reasons about. *)
   Definition pf_aux (frst : Ctrl.PF.state) : Ctrl.PF.Rq.t := snd (fst frst).
   Definition pf_is_pending2 (frst : Ctrl.PF.state) : bool :=
     1 <=? Ctrl.PF.Rq.progress (pf_aux frst).

   (** [pf_is_pending2_mono]: the aux state, once past [FreePending]
       (progress >= 1), stays past [FreePending] through one protocol step.
       [Rq.step] is the identity; [Rq.consume] advances [FreePending2 -> Freed]
       or holds [Freed]. Hence the aux progress is monotone along the whole
       [free_traj] trajectory. *)
   Lemma pf_is_pending2_mono (frst : Ctrl.PF.state) (live : Alloc.t) :
     pf_is_pending2 frst = true ->
     pf_is_pending2 (fst (Ctrl.PF.pstep frst live)) = true.
   Proof.
     refine (match frst with (ph, rq, alloc0) => _ end).
     intro Hpend.
     change (pf_is_pending2 (ph, rq, alloc0) = true) in Hpend.
     cbn in Hpend.
     destruct rq as [b_sz | b_sz2 | ].
     - (* rq = FreePending _: progress 0, so Hpend : 1 <=? 0 = false. *)
       cbn in Hpend. discriminate Hpend.
     - (* rq = FreePending2 _: progress 1. The aux stays >= 1 after one pstep. *)
       destruct ph as [ | | | ].
       + (* CheckReady: rq' = step (FreePending2 _) = FreePending2 _. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Request: rq' = step (FreePending2 _) = FreePending2 _. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Wait: rq' = step (FreePending2 _) = FreePending2 _. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Done: rq' = consume (FreePending2 _) _ = Freed (progress 2) or
            FreePending2 (progress 1); both >= 1. The request reduces to
            Some (fst b_sz2, snd b_sz2) (req destructs the pair). *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         destruct (Ctrl.PF.Rp.out live (Some (fst b_sz2, snd b_sz2))) as [resp |].
         * (* Some: aux = Freed, progress 2. *)
           cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
         * (* None: aux = FreePending2, progress 1. *)
           cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
     - (* rq = Freed: progress 2. Stays Freed. *)
       destruct ph as [ | | | ].
       + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + cbn. repeat (rewrite let_pair_eq). cbn.
         destruct (Ctrl.PF.Rp.out live None) as [resp |].
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
   Qed.


   (** [pf_is_freed frst] is [true] when the free protocol's aux state is
       [Freed] (progress >= 2): the completion predicate for the **second**
       free phase ([ctl_free2_done]). Clone of [pf_is_pending2] with threshold 2. *)
   Definition pf_is_freed (frst : Ctrl.PF.state) : bool :=
     2 <=? Ctrl.PF.Rq.progress (pf_aux frst).

   (** [pf_is_freed_mono]: the aux state, once [Freed] (progress >= 2), stays
       [Freed] through one protocol step. Clone of [pf_is_pending2_mono]. *)
   Lemma pf_is_freed_mono (frst : Ctrl.PF.state) (live : Alloc.t) :
     pf_is_freed frst = true ->
     pf_is_freed (fst (Ctrl.PF.pstep frst live)) = true.
   Proof.
     refine (match frst with (ph, rq, alloc0) => _ end).
     intro Hfreed.
     change (pf_is_freed (ph, rq, alloc0) = true) in Hfreed.
     cbn in Hfreed.
     destruct rq as [b_sz | b_sz2 | ].
     - (* rq = FreePending _: progress 0, so Hfreed : 2 <=? 0 = false. *)
       cbn in Hfreed. discriminate Hfreed.
     - (* rq = FreePending2 _: progress 1, so Hfreed : 2 <=? 1 = false. *)
       cbn in Hfreed. discriminate Hfreed.
     - (* rq = Freed: progress 2. Stays Freed through one pstep. *)
       destruct ph as [ | | | ].
       + (* CheckReady: rq' = step Freed = Freed. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Request: rq' = step Freed = Freed. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Wait: rq' = step Freed = Freed. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Done: rq' = consume Freed _ = Freed (or Freed if no ack). *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         destruct (Ctrl.PF.Rp.out live None) as [resp |].
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
   Qed.

    (** One-level expansions of the [free_traj] / [PF.PQ] fixpoints (keep the
       recursive call intact so the induction hypothesis can [rewrite] it). *)
   Lemma free_traj_S (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat) :
     free_traj frst0 alloc0 (S n) =
       let (frst, alloc) := free_traj frst0 alloc0 n in
       let (frst', resp_in) := Ctrl.PF.pstep frst alloc in
       (frst', Ctrl.PF.Rp.step alloc resp_in).
   Proof. reflexivity. Qed.

   (** [pf_is_pending2_backward]: the [pf_is_pending2] predicate is
       **backward-closed** along the [free_traj] trajectory: if the aux state
       has not yet reached [FreePending2] (progress >= 1) at step [n], then it
       had not reached it at any earlier step [j <= n]. This is the
       contrapositive of [pf_is_pending2_mono] (once pending2, stays pending2)
       applied step-by-step via [free_traj_S]. Together with
       [free1_stay_when_pending] it yields the machine-level stay property for
       the [CtlFree1] phase (see [free1_stay_until_exit]). *)
   Lemma pf_is_pending2_backward (frst0 : Ctrl.PF.state) (A0 : Alloc.t) (n : nat) :
     pf_is_pending2 (fst (free_traj frst0 A0 n)) = false ->
     forall j, j <= n -> pf_is_pending2 (fst (free_traj frst0 A0 j)) = false.
   Proof.
     induction n as [| n IH].
     - (* n = 0: j <= 0 forces j = 0. *)
       intros Hn j Hj.
       assert (Hj0 : j = 0). { lia. }
       subst j.
       exact Hn.
     - (* n = S n: j <= S n splits into j <= n or j = S n. *)
       intros Hn j Hj.
       (* Backward step: [pf_is_pending2] at step [n] is [false] (contrapositive
          of [pf_is_pending2_mono] via [free_traj_S]). Note: [destruct] on the
          stuck bool reverses the goal order (true-branch first). *)
       assert (Hn_pred : pf_is_pending2 (fst (free_traj frst0 A0 n)) = false).
       {
         destruct (pf_is_pending2 (fst (free_traj frst0 A0 n))) eqn:Hb.
         - (* true branch: goal is [true = false]. [mono] advances it to step
              [S n], contradicting [Hn]. *)
           pose proof (pf_is_pending2_mono (fst (free_traj frst0 A0 n))
                      (snd (free_traj frst0 A0 n)) Hb) as Hmono.
           assert (Htraj : fst (free_traj frst0 A0 (S n)) =
                        fst (Ctrl.PF.pstep (fst (free_traj frst0 A0 n))
                                          (snd (free_traj frst0 A0 n)))).
           { rewrite (free_traj_S frst0 A0 n).
             repeat (rewrite let_pair_eq).
             cbn.
             reflexivity. }
           rewrite <- Htraj in Hmono.
           rewrite Hmono in Hn.
           exact Hn.
         - (* false branch: goal is [false = false]. *)
           reflexivity.
       }
       assert (Hj' : j <= n \/ j = S n). { lia. }
       destruct Hj' as [Hjle | HjS].
       + (* j <= n: use the IH. *)
         exact (IH Hn_pred j Hjle).
       + (* j = S n: exactly Hn. *)
         subst j.
         exact Hn.
   Qed.


   (** [free_traj_step_inflight]: the free in-flight window invariant is
        **preserved by one step** of the [free_traj] recurrence. If the current
        joint state [frst] + allocator [alloc] satisfy the invariant
        ([in_flight_alloc = false] and [in_flight_free = true] exactly in the
        [Wait] phase), and the free request [t] is held ([Rq.req = Some t]),
        then the next state ([pstep frst alloc] + [Rp.step alloc resp_in])
        also satisfies it. The alloc port is idle throughout ([Rp.step] steps
        the allocator with [None] on the alloc port), so [in_flight_alloc]
        stays [false] (by [idle_alloc_preserves_quiescence]). The
        [in_flight_free] window follows the phase: it opens on the [Request]
        step (by [in_flight_free_consistent]), stays open through [Wait]
        (by [in_flight_free_held]), clears on [Wait -> Done] (by
        [in_flight_free_consistent]), and stays closed through [Done]
        (by [idle_free_preserves_quiescence]). The [Request -> Done]
        immediate-handling case is excluded by [quiescent_no_free_response]. *)
   Lemma free_traj_step_inflight (t : nat * nat) (frst : Ctrl.PF.state)
       (alloc : Alloc.t)
       (Halloc_q : Alloc.in_flight_alloc alloc = false)
       (Hfree_inv : (match fst (fst frst) with
                     | Wait => Alloc.in_flight_free alloc = true
                     | _ => Alloc.in_flight_free alloc = false end))
       (Hreq : Ctrl.PF.Rq.req (pf_aux frst) = Some t) :
     Alloc.in_flight_alloc
       (Ctrl.PF.Rp.step alloc (snd (Ctrl.PF.pstep frst alloc))) = false /\
     (match fst (fst (fst (Ctrl.PF.pstep frst alloc))) with
      | Wait =>
          Alloc.in_flight_free
            (Ctrl.PF.Rp.step alloc (snd (Ctrl.PF.pstep frst alloc))) = true
      | _ =>
          Alloc.in_flight_free
            (Ctrl.PF.Rp.step alloc (snd (Ctrl.PF.pstep frst alloc))) = false end).
   Proof.
     destruct frst as [[ph rq] alloc0].
     unfold pf_aux in Hreq.
     cbn in Hreq.
     destruct ph as [ | | | ].
     + (* CheckReady: presents None, next phase Request. *)
       cbn in Hfree_inv.
       assert (Hstep :
         Ctrl.PF.pstep (CheckReady, rq, alloc0) alloc
         = ((Request, rq, alloc0), None)).
       { unfold Ctrl.PF.pstep.
         cbn.
         rewrite Hreq.
         cbn.
         change (Ctrl.PF.Rp.in_flight alloc) with (Alloc.in_flight_free alloc).
         rewrite Hfree_inv.
         cbn.
         reflexivity. }
       rewrite Hstep.
       cbn.
       split.
       * unfold Ctrl.PF.Rp.step.
         cbn.
         exact (Alloc.idle_alloc_preserves_quiescence alloc None Halloc_q).
       * unfold Ctrl.PF.Rp.step.
         cbn.
         exact (Alloc.idle_free_preserves_quiescence alloc None Hfree_inv).
     + (* Request: presents Some t, next phase Wait. *)
       cbn in Hfree_inv.
       assert (Hout : Alloc.free_out alloc None (Some t) = false).
       { exact (Alloc.quiescent_no_free_response alloc t Halloc_q Hfree_inv). }
       assert (Hstep :
         Ctrl.PF.pstep (Request, rq, alloc0) alloc
         = ((Wait, rq, alloc0), Some t)).
       { unfold Ctrl.PF.pstep.
         cbn.
         rewrite Hreq.
         cbn.
         change (Ctrl.PF.Rq.step rq) with rq.
         unfold Ctrl.PF.Rp.out.
         cbn.
         rewrite Hout.
         cbn.
         reflexivity. }
       rewrite Hstep.
       cbn.
       split.
       * unfold Ctrl.PF.Rp.step.
         cbn.
         exact (Alloc.idle_alloc_preserves_quiescence alloc (Some t) Halloc_q).
       * unfold Ctrl.PF.Rp.step.
         cbn.
         pose proof (Alloc.in_flight_free_consistent) as Hcons.
         destruct Hcons as [_ Hforall].
         pose proof (Hforall alloc None (Some t)) as Hbc.
         destruct Hbc as [HB _].
         assert (Hfr : (Some t : option (nat * nat)) <> None).
         { intro H. discriminate H. }
         exact (HB Hfree_inv Hfr).
     + (* Wait: presents Some t, next phase Wait or Done. *)
       cbn in Hfree_inv.
       destruct (Alloc.free_out alloc None (Some t)) eqn:Hout.
       - (* out = true: next phase Done, in_flight_free clears. *)
         assert (Hstep :
           Ctrl.PF.pstep (Wait, rq, alloc0) alloc
           = ((Done, rq, alloc0), Some t)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc (Some t) Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           pose proof (Alloc.in_flight_free_consistent) as Hcons.
           destruct Hcons as [_ Hforall].
           pose proof (Hforall alloc None (Some t)) as Hbc.
           destruct Hbc as [_ HC].
           exact (HC Hfree_inv Hout).
     - (* out = false: next phase Wait, in_flight_free stays true. *)
         assert (Hstep :
           Ctrl.PF.pstep (Wait, rq, alloc0) alloc
           = ((Wait, rq, alloc0), Some t)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc (Some t) Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.in_flight_free_held alloc t Hfree_inv Hout).
       + (* Done: presents None, next phase CheckReady. *)
       cbn in Hfree_inv.
       destruct (Alloc.free_out alloc None (Some t)) eqn:Hout.
       - (* out = true: consume, next state (CheckReady, consume rq tt, alloc0). *)
         assert (Hstep :
           Ctrl.PF.pstep (Done, rq, alloc0) alloc
           = ((CheckReady, Ctrl.PF.Rq.consume rq tt, alloc0), None)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc None Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_free_preserves_quiescence alloc None Hfree_inv).
       - (* out = false: no consume, next state (CheckReady, rq, alloc0). *)
         assert (Hstep :
           Ctrl.PF.pstep (Done, rq, alloc0) alloc
           = ((CheckReady, rq, alloc0), None)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc None Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_free_preserves_quiescence alloc None Hfree_inv).
   Qed.

    (** [free_traj_phase_inflight]: the free in-flight window along a
        [free_traj] trajectory from a **quiescent** [CheckReady] entry is
        determined by the phase: [in_flight_free = true] exactly in the [Wait]
        phase, [false] otherwise. The alloc port is idle throughout, so
        [in_flight_alloc] stays [false]. The premise [Hreq_held] ensures the
        free request [t] is held at every step up to [n]. Iterates
        [free_traj_step_inflight] from the quiescent entry. *)
   Lemma free_traj_phase_inflight (t : nat * nat) (frst0 : Ctrl.PF.state)
       (A0 : Alloc.t) (n : nat)
       (Hph0 : fst (fst frst0) = CheckReady)
       (Hq0 : Alloc.in_flight_alloc A0 = false)
       (Hq0f : Alloc.in_flight_free A0 = false)
       (Hreq_held : forall k, k <= n ->
                      Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t) :
     Alloc.in_flight_alloc (snd (free_traj frst0 A0 n)) = false /\
     (match fst (fst (fst (free_traj frst0 A0 n))) with
      | Wait => Alloc.in_flight_free (snd (free_traj frst0 A0 n)) = true
      | _ => Alloc.in_flight_free (snd (free_traj frst0 A0 n)) = false end).
   Proof.
     induction n as [| n' IH].
     - (* n = 0: the entry state. *)
       cbn.
       split.
       + exact Hq0.
       + rewrite Hph0.
         cbn.
         exact Hq0f.
     - (* n = S n': apply the step lemma to the IH state. *)
       assert (Hreq_held' : forall k, k <= n' ->
                          Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t).
       { intros k Hk. apply Hreq_held. lia. }
       pose proof (IH Hreq_held') as HIH.
       destruct HIH as [Halloc_q Hfree_inv].
       assert (Hle : n' <= S n'). { lia. }
       assert (Hreq : Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 n'))) = Some t).
       { exact (Hreq_held n' Hle). }
       pose proof (free_traj_step_inflight t (fst (free_traj frst0 A0 n'))
                (snd (free_traj frst0 A0 n')) Halloc_q Hfree_inv Hreq) as Hstep.
       simpl in Hstep.
       rewrite (free_traj_S frst0 A0 n').
       repeat cbn.
       repeat (rewrite let_pair_eq).
       simpl.
       exact Hstep.
   Qed.

   (** [pstep_into_checkready]: the only way one [pstep] lands in [CheckReady]
       with the free request held ([Rq.req = Some t]) and the free port idle
       ([in_flight_free = false]) is from [Done]. A [CheckReady] input with the
       request held and the free port idle has [ready = true] and advances to
       [Request]; [Request]/[Wait] advance to [Wait]/[Done]. Used by
       [free_traj_fp2_checkready_first_ack] to pin the predecessor phase of a
       [CheckReady] re-entry. *)
   Lemma pstep_into_checkready (st : Ctrl.PF.state) (live : Alloc.t) (t : nat * nat) :
     Ctrl.PF.Rq.req (pf_aux st) = Some t ->
     Alloc.in_flight_free live = false ->
     fst (fst (fst (Ctrl.PF.pstep st live))) = CheckReady ->
     fst (fst st) = Done.
   Proof.
     intros H H0 H1.
     destruct st as [[ph aux] alloc].
     destruct ph.
     - (* CheckReady: ready = true (request held, free port idle) -> Request. *)
       cbn in H1.
       cbn in H.
       rewrite H in H1.
       cbn in H1.
       destruct (Ctrl.PF.Rp.in_flight live) eqn:Hinf.
       + (* in_flight = true: contradicts the idle-port premise. *)
         change (Ctrl.PF.Rp.in_flight live) with (Alloc.in_flight_free live) in Hinf.
         rewrite Hinf in H0.
         cbn in H0.
         discriminate H0.
       + (* in_flight = false: ready = true, so Request = CheckReady. *)
         cbn in H1.
         discriminate H1.
     - (* Request: lands in Wait/Done, never CheckReady. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) eqn:Hout.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
     - (* Wait: lands in Wait/Done, never CheckReady. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) eqn:Hout.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
     - (* Done: lands in CheckReady. *)
       reflexivity.
   Qed.

   (** [pstep_into_done]: the only way one [pstep] lands in [Done] is from
       [Request] or [Wait], and then the free ack is present on the live port
       ([free_out = true] for the held request [Some t]). Used by
       [free_traj_fp2_checkready_first_ack] to recover the free ack at step
       [n - 2] from the fact that step [n - 1] is in [Done]. *)
   Lemma pstep_into_done (st : Ctrl.PF.state) (live : Alloc.t) (t : nat * nat) :
     Ctrl.PF.Rq.req (pf_aux st) = Some t ->
     fst (fst (fst (Ctrl.PF.pstep st live))) = Done ->
     (fst (fst st) = Request \/ fst (fst st) = Wait)
      /\ Alloc.free_out live None (Some t) = true.
   Proof.
     intros H H1.
     destruct st as [[ph aux] alloc].
     destruct ph.
     - (* CheckReady: lands in Request/CheckReady, never Done. *)
       cbn in H1.
       cbn in H.
       rewrite H in H1.
       cbn in H1.
       destruct (Ctrl.PF.Rp.in_flight live) eqn:Hinf.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
     - (* Request: lands in Done iff the free ack is present. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) as [s |] eqn:Hout.
       + (* Some s: phase = Done; extract free_out = true. *)
         cbn in H1.
         split.
         * left. reflexivity.
         * cbn in H.
           rewrite H in Hout.
           unfold Ctrl.PF.Rp.out in Hout.
           cbn in Hout.
           destruct (Alloc.free_out live None (Some t)) eqn:Hfo.
           ** cbn in Hout. reflexivity.
           ** cbn in Hout. discriminate Hout.
       + (* None: phase = Wait. *)
         cbn in H1. discriminate H1.
     - (* Wait: symmetric to Request. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) as [s |] eqn:Hout.
       + (* Some s: phase = Done; extract free_out = true. *)
         cbn in H1.
         split.
         * right. reflexivity.
         * cbn in H.
           rewrite H in Hout.
           unfold Ctrl.PF.Rp.out in Hout.
           cbn in Hout.
           destruct (Alloc.free_out live None (Some t)) eqn:Hfo.
           ** cbn in Hout. reflexivity.
           ** cbn in Hout. discriminate Hout.
       + (* None: phase = Wait. *)
         cbn in H1. discriminate H1.
     - (* Done: lands in CheckReady, never Done. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) as [s |] eqn:Hout.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
   Qed.

   (** [pstep_resp_in_req]: in the [Request]/[Wait] phases, the response input
       of [pstep] (the second component of the result) is exactly the held
       request [Rq.req]. Used by [free_traj_fp2_checkready_first_ack] to show
       the allocator step between steps [n - 2] and [n - 1] is a free step
       [Alloc.step _ None (Some t)]. *)
   Lemma pstep_resp_in_req (st : Ctrl.PF.state) (live : Alloc.t) :
     fst (fst st) = Request \/ fst (fst st) = Wait ->
     snd (Ctrl.PF.pstep st live) = Ctrl.PF.Rq.req (pf_aux st).
   Proof.
     destruct st as [[ph aux] alloc].
     destruct ph.
     - (* CheckReady: premise impossible. *)
       intros H. destruct H as [H | H]. discriminate H. discriminate H.
     - (* Request: resp_in = Rq.req. *)
       intros _. cbn. reflexivity.
     - (* Wait: resp_in = Rq.req. *)
       intros _. cbn. reflexivity.
     - (* Done: premise impossible. *)
       intros H. destruct H as [H | H]. discriminate H. discriminate H.
   Qed.

   (** [free_traj_fp2_checkready_first_ack]: the **first-ack** characterization
       for the [free_traj] trajectory. If the trajectory enters in [CheckReady]
       with the aux state [FreePending t] (the free request [t] held throughout,
       the allocator quiescent), and at step [n] (> 0) the trajectory is back in
       [CheckReady] with the aux state [FreePending2 t] (the first ack consumed),
       then at step [n - 1] the aux state was [FreePending t] (the first ack had
       **not** yet been consumed). Equivalently: the [FreePending -> FreePending2]
       transition (the first ack) happens exactly on the step [n - 1 -> n].

       **Why.** The aux state changes only via [Rq.consume], which fires only in
       the [Done] phase (and only when the free ack is present). [CheckReady] is
       reached only from [Done] (a [CheckReady] entry always advances to
       [Request], since the free port is idle there and the request is held), so
       [phase (n - 1) = Done]. Entering [Done] requires the free ack at step
       [n - 2] ([free_out = true]), and the ack is **stable** under a held free
       request ([Alloc.stable_free]), so the ack is still present at step
       [n - 1] ([free_out A_(n-1) = true]). Hence the [Done] step [n - 1 -> n]
       consumes, and [aux_n = FreePending2 t] forces [aux_(n-1) = FreePending t]
       (a [FreePending2] would consume to [Freed], and [Freed] cannot hold the
       request). *)
   Lemma free_traj_fp2_checkready_first_ack (t : nat * nat) (frst0 : Ctrl.PF.state)
       (A0 : Alloc.t) (n : nat) :
     fst (fst frst0) = CheckReady ->
     pf_aux frst0 = FreePending t ->
     Alloc.in_flight_alloc A0 = false ->
     Alloc.in_flight_free A0 = false ->
     (forall k, k <= n ->
        Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t) ->
     0 < n ->
     fst (fst (fst (free_traj frst0 A0 n))) = CheckReady ->
     pf_aux (fst (free_traj frst0 A0 n)) = FreePending2 t ->
     pf_aux (fst (free_traj frst0 A0 (n - 1))) = FreePending t.
   Proof.
     intros Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn.
     destruct n as [| n1].
     - (* n = 0: contradicts 0 < n. *)
       exfalso. lia.
     - (* n = S n1. *)
       destruct n1 as [| n2].
       + (* n = 1: ph_1 = Request (CheckReady entry with ready), contradicts Hphn. *)
         destruct frst0 as [[ph0 aux0] alloc0].
         cbn in Hph0.
         cbn in Haux0.
         subst ph0 aux0.
         cbn in Hphn.
         repeat (rewrite let_pair_eq in Hphn).
         cbn in Hphn.
         change (Ctrl.PF.Rp.in_flight A0) with (Alloc.in_flight_free A0) in Hphn.
         rewrite Hfree0 in Hphn.
         cbn in Hphn.
         discriminate Hphn.
        + (* n = S (S n2): main case. *)
          (* Phase/inflight invariant at step S n2. *)
          assert (Hreq_held : forall k, k <= S n2 ->
                     Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t).
          { intros k Hk. apply Hreq. lia. }
          pose proof (free_traj_phase_inflight t frst0 A0 (S n2) Hph0 Halloc0
                     Hfree0 Hreq_held) as Hip.
          destruct Hip as [Halloc1 Hfree1].
          (* Decompose the trajectory at step S n2. *)
          destruct (free_traj frst0 A0 (S n2)) as [[[ph1 aux1] A1pf] A1] eqn:HT1.
          (* The free request is held at step S n2. *)
          assert (Hreq1 : Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 (S n2))))
                     = Some t).
          { apply Hreq. lia. }
          rewrite HT1 in Hreq1.
          cbn in Hreq1.
          (* Bridge the endpoint facts through one free_traj_S step, then HT1. *)
          rewrite (free_traj_S frst0 A0 (S n2)) in Hphn.
          repeat (rewrite let_pair_eq in Hphn).
          rewrite HT1 in Hphn.
          cbn in Hphn.
          rewrite (free_traj_S frst0 A0 (S n2)) in Hauxn.
          repeat (rewrite let_pair_eq in Hauxn).
          rewrite HT1 in Hauxn.
          cbn in Hauxn.
          cbn in Hfree1.
          (* Now: Hphn : fst (fst (fst (pstep ((ph1, aux1), A1pf) A1))) = CheckReady;
             Hauxn : snd (fst (fst (pstep ((ph1, aux1), A1pf) A1))) = FreePending2 t;
             Hreq1 : Rq.req aux1 = Some t;
             Hfree1 : match ph1 with Wait => in_flight_free A1 = true
                      | _ => in_flight_free A1 = false end. *)
          destruct ph1.
          ** (* ph1 = CheckReady: with the request held and the free port idle,
                a CheckReady step advances to Request, never back to CheckReady. *)
            cbn in Hfree1.
            pose proof (pstep_into_checkready ((CheckReady, aux1), A1pf) A1 t
                       Hreq1 Hfree1 Hphn) as Hc.
            discriminate Hc.
          ** (* ph1 = Request: a Request step lands in Wait/Done, never CheckReady. *)
            cbn in Hfree1.
            pose proof (pstep_into_checkready ((Request, aux1), A1pf) A1 t
                       Hreq1 Hfree1 Hphn) as Hc.
            discriminate Hc.
          ** (* ph1 = Wait: a Wait step lands in Wait/Done, never CheckReady. *)
            unfold Ctrl.PF.pstep in Hphn.
            cbn in Hphn.
            change (match (Ctrl.PF.Rp.out A1 (Ctrl.PF.Rq.req aux1)) with
                    None => Wait | Some _ => Done end
                   = CheckReady) in Hphn.
            destruct (Ctrl.PF.Rp.out A1 (Ctrl.PF.Rq.req aux1)) eqn:Hout;
              cbn in Hphn; discriminate Hphn.
          ** (* ph1 = Done: the step S n2 -> n is the consuming Done step. *)
            (* fst (free_traj frst0 A0 (S n2)) = ((Done, aux1), A1pf). *)
            assert (HT1f : fst (free_traj frst0 A0 (S n2)) =
                        ((Done, aux1), A1pf)).
            { rewrite HT1.
              cbn.
              reflexivity. }
            (* The step n2 -> S n2 lands in Done (the phase of step S n2). *)
            assert (Hst1 : fst (free_traj frst0 A0 (S n2)) =
                        fst (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                          (snd (free_traj frst0 A0 n2)))).
            { rewrite (free_traj_S frst0 A0 n2).
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
            assert (Hres2 :
                   fst (fst (fst (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                                 (snd (free_traj frst0 A0 n2))))) =
                   Done).
            { rewrite Hst1 in HT1f.
              rewrite HT1f.
              cbn.
              reflexivity. }
            (* Entering Done requires the free ack at step n2, and the phase of
                 step n2 is Request or Wait. *)
            assert (Hph2free :
                   (fst (fst (fst (free_traj frst0 A0 n2))) = Request \/
                    fst (fst (fst (free_traj frst0 A0 n2))) = Wait) /\
                   Alloc.free_out (snd (free_traj frst0 A0 n2)) None (Some t) = true).
            { apply (pstep_into_done (fst (free_traj frst0 A0 n2))
                                     (snd (free_traj frst0 A0 n2)) t).
              - apply Hreq. lia.
              - exact Hres2. }
            destruct Hph2free as [Hph2 Hfree2].
            (* The allocator step n2 -> S n2 is a free step with request Some t. *)
            assert (Hst1s : snd (free_traj frst0 A0 (S n2)) =
                           Ctrl.PF.Rp.step (snd (free_traj frst0 A0 n2))
                             (snd (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                                  (snd (free_traj frst0 A0 n2))))).
            { rewrite (free_traj_S frst0 A0 n2).
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
            assert (Hresp : snd (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                               (snd (free_traj frst0 A0 n2))) =
                            Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 n2)))).
            { apply (pstep_resp_in_req (fst (free_traj frst0 A0 n2))
                                       (snd (free_traj frst0 A0 n2))).
              exact Hph2. }
            rewrite Hresp in Hst1s.
            assert (Hreq2 : Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 n2)))
                       = Some t).
            { apply Hreq. lia. }
            rewrite Hreq2 in Hst1s.
            change (Ctrl.PF.Rp.step (snd (free_traj frst0 A0 n2)) (Some t)) with
                   (Alloc.step (snd (free_traj frst0 A0 n2)) None (Some t)) in Hst1s.
            rewrite HT1 in Hst1s.
            cbn in Hst1s.
            (* Hst1s : A1 = Alloc.step (snd (free_traj frst0 A0 n2)) None (Some t). *)
            (* The ack is stable under the free step: present at n2, hence at S n2. *)
            assert (Hfo1 : Alloc.free_out A1 None (Some t) = true).
            { rewrite Hst1s.
              pose proof (Alloc.stable_free (snd (free_traj frst0 A0 n2))
                         None (Some t) 0 1 (Nat.le_0_l 1)) as Hsf.
              simpl in Hsf.
              rewrite Hfree2 in Hsf.
              cbn in Hsf.
              exact Hsf. }
            (* The Done step S n2 -> n consumes: aux_e = Rq.consume aux1 tt. *)
            unfold Ctrl.PF.pstep in Hauxn.
            cbn in Hauxn.
            rewrite Hreq1 in Hauxn.
            unfold Ctrl.PF.Rp.out in Hauxn.
            rewrite Hfo1 in Hauxn.
            cbn in Hauxn.
            (* Hauxn : Rq.consume aux1 tt = FreePending2 t. *)
            (* The goal is pf_aux (fst (free_traj frst0 A0 (S n2))) = FreePending t;
                 by HT1 (ph1 = Done) this is aux1 = FreePending t. *)
            change (pf_aux (fst (free_traj frst0 A0 (S n2))) = FreePending t).
            rewrite HT1.
            cbn.
            destruct aux1 as [t' | t' | ];
              [ (* aux1 = FreePending t': consumes to FreePending2 t'. *)
                cbn in Hauxn;
                rewrite let_pair_eq in Hauxn;
                injection Hauxn as Ht;
                destruct t' as [b sz];
                cbn in Ht;
                rewrite Ht;
                reflexivity
              | (* aux1 = FreePending2 t': consumes to Freed. *)
                cbn in Hauxn;
                rewrite let_pair_eq in Hauxn;
                cbn in Hauxn;
                discriminate Hauxn
              | (* aux1 = Freed: consumes to Freed. *)
                cbn in Hauxn; discriminate Hauxn ].
    Qed.

    (** [free_traj_cb_decreasing]: the free [cycle_bound] along a [free_traj]
        trajectory is monotonically non-increasing. Each step of [free_traj]
        applies [Alloc.step _ None (Some t)] (a free step), and
        [cycle_bound_free_mono] says freeing does not increase the free
        [cycle_bound]. By transitivity, the [cycle_bound] at step [n] is
        <= the [cycle_bound] at the entry [A0]. *)
   Lemma free_traj_cb_decreasing (frst0 : Ctrl.PF.state) (A0 : Alloc.t)
       (n : nat) (r : option (nat * nat)) :
     Ctrl.PF.Rp.cycle_bound (snd (free_traj frst0 A0 n)) r
     <= Ctrl.PF.Rp.cycle_bound A0 r.
   Proof.
     induction n as [| n' IH].
     - cbn. lia.
     - rewrite (free_traj_S frst0 A0 n').
       repeat (rewrite let_pair_eq).
       cbn.
       apply Nat.le_trans with
         (Ctrl.PF.Rp.cycle_bound (snd (free_traj frst0 A0 n')) r).
       + unfold Ctrl.PF.Rp.cycle_bound.
         cbn.
         set (resp_in := snd (Ctrl.PF.pstep (fst (free_traj frst0 A0 n'))
                                   (snd (free_traj frst0 A0 n')))).
         change (Ctrl.PF.Rp.step (snd (free_traj frst0 A0 n')) resp_in)
           with (Alloc.step (snd (free_traj frst0 A0 n')) None resp_in).
         exact (Alloc.cycle_bound_step_mono
           (snd (free_traj frst0 A0 n')) None resp_in None r).
       + exact IH.
   Qed.
   Lemma PF_PQ_S (rq : Ctrl.PF.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t)
       (c : nat) :
     Ctrl.PF.PQ rq alloc0 live (S c) =
       let (st_prev, resp_prev) := Ctrl.PF.PQ rq alloc0 live c in
       let (st, resp_in) := Ctrl.PF.pstep st_prev resp_prev in
       (st, Ctrl.PF.Rp.step resp_prev resp_in).
   Proof. reflexivity. Qed.

   (** [free_traj_from_checkready]: [free_traj] from the [CheckReady] entry
       phase (with a pending request and an idle allocator) is [PF.PQ] (which
       starts in [Request]) shifted by one step, at the post-[CheckReady] live
       allocator. This aligns the composite machine's [free_traj] trajectory
       with [PF.PQ] so that [PF.pprogress] (stated for [PQ]) applies. *)
   Lemma free_traj_from_checkready (t : nat * nat) (alloc0 : Alloc.t)
       (live : Alloc.t) (c : nat)
       (Hreq : Ctrl.PF.Rq.req (FreePending t) = Some t)
       (Hidle : Ctrl.PF.Rp.in_flight live = false) :
     free_traj (CheckReady, FreePending t, alloc0) live (S c)
       = Ctrl.PF.PQ (FreePending t) alloc0 (Ctrl.PF.Rp.step live None) c.
   Proof.
     change (free_traj (CheckReady, FreePending t, alloc0) live (S c)) with
       (FreeJoint.traj (FreeJoint.mk_state CheckReady (FreePending t) alloc0)
          live (S c)).
     change (Ctrl.PF.PQ (FreePending t) alloc0 (Ctrl.PF.Rp.step live None) c) with
       (FreeJoint.PQ (FreePending t) alloc0 (Ctrl.PF.Rp.step live None) c).
     apply (FreeJointBridge.traj_from_checkready (FreePending t) alloc0 live
              t Hreq Hidle).
     destruct t as [b sz]. cbn. rewrite Hidle. cbn. reflexivity.
   Qed.

   (** [free_traj_from_checkready2]: the [free_traj] / [PF.PQ] alignment for a
       joint state whose aux is [FreePending2 t] (the **second** free phase's
       entry aux). Instance of [FreeJointBridge.traj_from_checkready] at
       [FreePending2 t]; the [CheckReady -> Request] transition fires
       whenever [req rq <> None], which holds for [FreePending2 t]. *)
   Lemma free_traj_from_checkready2 (t : nat * nat) (alloc0 : Alloc.t)
       (live : Alloc.t) (c : nat)
       (Hreq : Ctrl.PF.Rq.req (FreePending2 t) = Some t)
       (Hidle : Ctrl.PF.Rp.in_flight live = false) :
     free_traj (CheckReady, FreePending2 t, alloc0) live (S c)
       = Ctrl.PF.PQ (FreePending2 t) alloc0 (Ctrl.PF.Rp.step live None) c.
   Proof.
     change (free_traj (CheckReady, FreePending2 t, alloc0) live (S c)) with
       (FreeJoint.traj (FreeJoint.mk_state CheckReady (FreePending2 t) alloc0)
          live (S c)).
     change (Ctrl.PF.PQ (FreePending2 t) alloc0 (Ctrl.PF.Rp.step live None) c) with
       (FreeJoint.PQ (FreePending2 t) alloc0 (Ctrl.PF.Rp.step live None) c).
     apply (FreeJointBridge.traj_from_checkready (FreePending2 t) alloc0 live
              t Hreq Hidle).
     destruct t as [b sz]. cbn. rewrite Hidle. cbn. reflexivity.
   Qed.

   (** [pf_pq_no_done_before_impl_initial_aux]: in the Free protocol trajectory
       [PQ], if **no** earlier cycle is [Done], then the aux at cycle [c] is the
       **initial** aux [rq]. **Why.** The aux changes only on a [Done ->
       CheckReady] [pstep] (via [Rq.consume]); the [Request]/[Wait]/[CheckReady]
       [pstep]s leave the aux unchanged ([Rq.step] is the identity). Hence, before
       the first [Done], the aux is constant. (Unlike the Get protocol, where
       [req (Loaded _) = None] traps the phase in [CheckReady] after the first
       [Done], the Free protocol has [req (FreePending2 _) = Some _], so the phase
       can return to [Request]/[Wait] with a non-initial aux **after** the first
       [Done] — the "no earlier Done" precondition is essential.) Used by
       [free1_progress] / [free2_progress] to pin the held aux at the
       [pprogress] witness's predecessor (which is before the first [Done]). *)
   Lemma pf_pq_no_done_before_impl_initial_aux
       (rq : Ctrl.PF.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t) (c : nat) :
     (forall c', c' < c -> ~ Ctrl.PF.is_done_at rq alloc0 live c') ->
     snd (fst (fst (Ctrl.PF.PQ rq alloc0 live c))) = rq.
   Proof.
     induction c as [| c' IH].
     - (* c = 0: PQ ... 0 = ((Request, rq, alloc0), live). aux = rq. *)
       intros Hprem.
       cbn. reflexivity.
     - (* c = S c'. *)
       intros Hprem.
       (* The aux at PQ c' is rq (no Done before c'). Asserted BEFORE destructing
          PQ c', so the IH's conclusion (which mentions PQ ... c') is intact. *)
       assert (Hprem' : forall c'', c'' < c' -> ~ Ctrl.PF.is_done_at rq alloc0 live c'').
       { intros c'' Hlt. apply Hprem. lia. }
       assert (Haux_c' : snd (fst (fst (Ctrl.PF.PQ rq alloc0 live c'))) = rq).
       { apply IH. exact Hprem'. }
       (* Destruct PQ c' to get the phase/aux. The destructs substitute into
          Haux_c', reducing it to rq_c = rq. *)
       destruct (Ctrl.PF.PQ rq alloc0 live c') as [st_c' live_c'] eqn:Hdestr.
       destruct st_c' as [ph_rq alloc_c].
       destruct ph_rq as [ph rq_c].
       cbn in Haux_c'.
       (* Now Haux_c' : rq_c = rq. The aux at PQ (S c') is the aux of one pstep
          from the state at PQ c'. Expand the S-case of PQ, substitute
          PQ c' = (st_c', live_c'). *)
       change (snd (fst (fst (Ctrl.PF.PQ rq alloc0 live (S c'))))) with
              (snd (fst (fst (let (st_prev, resp_prev) := Ctrl.PF.PQ rq alloc0 live c' in
                              let (st, resp_in) := Ctrl.PF.pstep st_prev resp_prev in
                              (st, Ctrl.PF.Rp.step resp_prev resp_in))))).
       rewrite Hdestr.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       (* Destruct the phase at PQ c'. In every non-Done phase the pstep leaves
          the aux unchanged (rq' = step rq_c = rq_c); the Done phase contradicts
          Hprem (c' < S c'). *)
       destruct ph as [ | | | ].
       + (* CheckReady: rq' = step rq_c = rq_c. *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         rewrite Haux_c'.
         reflexivity.
       + (* Request: rq' = step rq_c = rq_c. *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         rewrite Haux_c'.
         reflexivity.
       + (* Wait: rq' = step rq_c = rq_c. *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         rewrite Haux_c'.
         reflexivity.
       + (* Done: contradicts Hprem (c' < S c', ~ is_done_at c'). *)
         assert (Hdone : Ctrl.PF.is_done_at rq alloc0 live c').
         { unfold Ctrl.PF.is_done_at.
           rewrite Hdestr.
           cbn.
           exact I. }
         exfalso.
         assert (Hlt : c' < S c'). { lia. }
         apply (Hprem c' Hlt).
         exact Hdone.
   Qed.
End MakeInfraFree.
