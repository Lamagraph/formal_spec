(**
 * InfraProgress — the BIG-PROGRESS sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C10 (big progress)** — the per-phase progress lemmas
 * ([alloc_one_progress], [alloc_last_progress], [alloc_empty_progress],
 * [free1_progress], [free2_progress]) and the free-phase stay lemmas
 * ([free1_stay_when_pending], [free2_stay_when_pending]).
 *
 * **Why a separate module.** [MakeInfraProgress] re-establishes the
 * *identical* local aliases from its *own* [Core.MakeCore] instantiation, so
 * the C10 lemmas move here with their statements and proof bodies unchanged
 * except for a mechanical module-qualifier change on the cross-concern
 * references below. It is a self-contained functor over the part Sigs (the
 * same parameters as [MakeInfra]) and depends on [Core] and, for the
 * cross-concern references, on [InfraStayProg] / [InfraBridge] — nodes in
 * the Organization-phase dependency graph.
 *
 * **Cross-concern dependencies.** The C10 lemmas reference the C5/C7
 * step-evaluation lemmas ([step_alloc_eval] / [step_free1_eval] /
 * [step_free2_eval] — all in [InfraBridge]), the C4 alloc-protocol
 * trajectory and its laws ([alloc_traj], [alloc_traj_S], [alloc_traj_from_checkready],
 * [pa_aux], [pa_is_waiting2], [pa_is_allocdone], [PA_PQ_S], … — in
 * [InfraAlloc], reached through the [ISP.IB] instance), the C3 free-protocol
 * trajectory and its laws ([free_traj], [free_traj_S],
 * [free_traj_from_checkready] / [free_traj_from_checkready2], [PF_PQ_S],
 * [pf_aux], [pf_is_pending2], [pf_is_freed], … — in [InfraFree], reached
 * through the [IB.IF] instance), the C9 alloc-protocol auxiliary-step lemmas
 * ([pa_aux_w0_step_to_w1], [pa_aux_checkready_allocating2_step_to_done] — in
 * [InfraStayProg]), and the C2 [first_true] helper (in [InfraGet], reached
 * through the [ISP.IG] instance). Those are re-established here by
 * instantiating [MakeInfraStayProg] / [MakeInfraBridge] as the [ISP] / [IB]
 * modules, and the references are qualified accordingly (a mechanical
 * reference qualification — the proof content is unchanged).
 *
 * **Non-convertible module projections.** Because [ISP] / [IB] are
 * *separate* [Core.MakeCore] instantiations, their [*.t] / [*.step] /
 * [*.Ctrl.*] projections are **not convertible** to this module's local
 * [t] / [step] / [Ctrl.*] (two module-functor applications of
 * [Core.MakeCore] yield non-convertible module projections). So a C10 lemma
 * that references a sub-functor's [t]-stated lemma is stated and proved
 * entirely over that sub-functor's projections — a mechanical
 * module-qualifier change (the tactics are unchanged), not a proof-content
 * edit:
 * - the alloc cluster ([alloc_one_progress], [alloc_last_progress],
 *   [alloc_empty_progress]) is over
 *   [ISP.IB.IA.*] (it calls [Core.joint_wiring_alloc] / [ISP.IB.step_alloc_eval],
 *   which are stated over [ISP.IB.IA.t], and the C9 auxiliary-step lemmas,
 *   which are stated over [ISP.IB.IA.Ctrl.PA.state]);
 * - the free cluster ([free1_stay_when_pending], [free2_stay_when_pending],
 *   [free1_progress], [free2_progress]) is over [IB.IF.*] (it calls
 *   [Core.joint_wiring_free1] / [Core.joint_wiring_free2] / [IB.step_free1_eval] /
 *   [IB.step_free2_eval], which are stated over [IB.IF.t]).
 * The three C3 free-protocol lemmas ([pf_phase_checkready_after_done],
 * [pf_fp_step_neq_freed], [pf_aux_fp_to_fp2_impl_done]) — still living in
 * [Infra] (their C3 home [InfraFree] does not hold them) — are **re-proven
 * locally** over [IB.IF.Ctrl.PF.state] (the [Infra] copies are over
 * [Infra]'s local [Ctrl.PF.state], not convertible to
 * [IB.IF.Ctrl.PF.state]); the proof content is unchanged. **S18's thin
 * composition must wire these [InfraProgress] ← [InfraStayProg] /
 * [InfraBridge] edges.**
 *
 * **Temporary duplication.** This subtask is *additive*: the C10 content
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
Require Import ChannelSig.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import Core.
Require Import InfraStayProg.
Require Import InfraBridge.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfraProgress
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


   (** [ISP] is the STAYS + SMALL-PROGRESS sub-functor
       ([MakeInfraStayProg]) instantiated over the *same* parameters,
       re-establishing the C9 alloc-protocol auxiliary-step lemmas
       ([pa_aux_w0_step_to_w1], [pa_aux_checkready_allocating2_step_to_done])
       and the C2 [first_true] helper (through [ISP.IG]). The C10 alloc
       cluster is stated over [ISP.IB.IA.*] (see the module header). *)
   Module ISP := MakeInfraStayProg clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.

   (** [IB] is the BRIDGE sub-functor ([MakeInfraBridge]) instantiated over
       the *same* parameters, re-establishing the C5/C7 step-evaluation lemmas
       ([step_alloc_eval] / [step_free1_eval] / [step_free2_eval]) and the C3
       free-protocol trajectory and its laws (through [IB.IF]). The C10 free
       cluster is stated over [IB.IF.*] (see the module header). *)
   Module IB := MakeInfraBridge clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.


   (** [pf_phase_checkready_after_done]: the free-protocol analogue of
       [pa_phase_checkready_after_done] (GAP F for the free1/free2 progress
       lemmas). **Mechanical re-proof** of the C3 lemma over the [IB.IF]
       sub-functor's projections: the C10 free cluster is stated over
       [IB.IF.*], so it needs this lemma over [IB.IF.Ctrl.PF.state] — the
       [Infra] copy is over [Infra]'s local [Ctrl.PF.state], which is not
       convertible to [IB.IF.Ctrl.PF.state] (non-convertible module
       projections). The proof content is unchanged. *)
   Lemma pf_phase_checkready_after_done (ast : IB.IF.Ctrl.PF.state) (live : Alloc.t) :
     fst (fst ast) = Done ->
     fst (fst (fst (IB.IF.Ctrl.PF.pstep ast live))) = CheckReady.
   Proof.
     intro Hdone.
     destruct ast as [[ph aux] alloc0].
     cbn in Hdone.
     unfold IB.IF.Ctrl.PF.pstep.
     rewrite Hdone.
     cbn.
     destruct (IB.IF.Ctrl.PF.Rp.out live (IB.IF.Ctrl.PF.Rq.req aux)) as [resp | ].
     - cbn. reflexivity.
     - cbn. reflexivity.
   Qed.

   (** [pf_fp_step_neq_freed]: a [PF.pstep] from a [FreePending] aux can never
       reach [Freed] (stated as a negation, avoiding the irreducible match).
       The [Done] case [Rq.consume] on [FreePending t] yields [FreePending2 t]
       on an ack or stays [FreePending t] without one; the other phases leave
       the aux unchanged ([Rq.step] is the identity). Used to close the Freed
       branch of the free1 endpoint (GAP F). **Mechanical re-proof** of the
       C3 lemma over the [IB.IF] sub-functor's projections (see
       [pf_phase_checkready_after_done]). The proof content is unchanged. *)
   Lemma pf_fp_step_neq_freed (ast : IB.IF.Ctrl.PF.state) (live : Alloc.t) (t : nat * nat) :
     IB.IF.pf_aux ast = FreePending t ->
     IB.IF.pf_aux (fst (IB.IF.Ctrl.PF.pstep ast live)) <> Freed.
   Proof.
     intro Haux0.
     destruct t as [b sz].
     destruct ast as [[ph aux] alloc0].
     cbn in Haux0.
     destruct ph.
     - (* CheckReady: aux unchanged = FreePending (b, sz), not Freed. *)
       cbn. repeat (rewrite let_pair_eq). cbn.
       rewrite Haux0. cbn.
       intros H. discriminate H.
     - (* Request: aux unchanged. *)
       cbn. repeat (rewrite let_pair_eq). cbn.
       rewrite Haux0. cbn.
       intros H. discriminate H.
     - (* Wait: aux unchanged. *)
       cbn. repeat (rewrite let_pair_eq). cbn.
       rewrite Haux0. cbn.
       intros H. discriminate H.
     - (* Done: aux becomes FreePending2 (b, sz) [ack] or stays FreePending (b, sz) [no ack]. *)
       cbn. repeat (rewrite let_pair_eq). cbn.
       rewrite Haux0. cbn.
       destruct (IB.IF.Ctrl.PF.Rp.out live (Some (b, sz))) as [resp | ].
       + cbn. intros H. discriminate H.
       + cbn. intros H. discriminate H.
   Qed.

   (** [pf_aux_fp_to_fp2_impl_done]: if a [PF.pstep] moves the aux from
       [FreePending t] to [FreePending2 t'], the step was in the [Done] phase
       (the only phase whose [Rq.consume] can advance the aux; the other
       phases leave it unchanged). Pins the pre-step phase for the
       [pf_phase_checkready_after_done] application (GAP F). **Mechanical
       re-proof** of the C3 lemma over the [IB.IF] sub-functor's projections
       (see [pf_phase_checkready_after_done]). The proof content is
       unchanged. *)
   Lemma pf_aux_fp_to_fp2_impl_done (ast : IB.IF.Ctrl.PF.state) (live : Alloc.t)
       (t t' : nat * nat) :
     IB.IF.pf_aux ast = FreePending t ->
     IB.IF.pf_aux (fst (IB.IF.Ctrl.PF.pstep ast live)) = FreePending2 t' ->
     fst (fst ast) = Done.
   Proof.
     intros Haux0 Haux1.
     destruct ast as [[ph aux] alloc0].
     cbn in Haux0.
     destruct ph.
     - (* CheckReady: aux unchanged = FreePending t, contradicts Haux1. *)
       exfalso.
       cbn. repeat (rewrite let_pair_eq). cbn.
       cbn in Haux1.
       rewrite Haux0 in Haux1.
       cbn in Haux1.
       inversion Haux1.
     - (* Request: aux unchanged. *)
       exfalso.
       cbn. repeat (rewrite let_pair_eq). cbn.
       cbn in Haux1.
       rewrite Haux0 in Haux1.
       cbn in Haux1.
       inversion Haux1.
     - (* Wait: aux unchanged. *)
       exfalso.
       cbn. repeat (rewrite let_pair_eq). cbn.
       cbn in Haux1.
       rewrite Haux0 in Haux1.
       cbn in Haux1.
       inversion Haux1.
     - (* Done: the phase is Done. *)
       reflexivity.
   Qed.

    (** [alloc_one_progress]: from a well-configured [CtlAlloc] entry state
        whose proto is the alloc protocol in [CheckReady] with aux
        [Allocating (i, a :: a2 :: rest, bases_rev)] (one agent [a] ahead of at least
        one more agent), the composite machine advances the aux to
        [Allocating (S i, a2 :: rest, first')] for some retained [first'] within
        [PA.Rp.cycle_bound (PA.Rp.step (cu_alloc s) None) (Some a) + 3]
        steps, staying in [CtlAlloc]. The aux stays at the entry value for
        every earlier cycle. The entry snapshot [snap] is the protocol's
        frozen allocator state (the original entry state's [cu_alloc]); the
        live allocator is [cu_alloc s]. Issue #76, A7b: the variable-length
        generalization of the former [alloc1_progress]. *)
    (** [pq_live_iter_before_done]: before the first [Done] cycle of a
        [PA.PQ] trajectory whose aux stays [rq] and whose request is
        [Some a], the live allocator is the held-request iterate and the
        phase is [Request]/[Wait]. *)
    Lemma pq_live_iter_before_done (rq : ISP.IB.IA.Ctrl.PA.Rq.t) (snap : Alloc.t)
        (live0 : Alloc.t) (a : nat) (c : nat) :
      ISP.IB.IA.Ctrl.PA.Rq.req rq = Some a ->
      (forall j, j <= c ->
         snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = rq) ->
      (forall j, j < c -> ~ ISP.IB.IA.Ctrl.PA.is_done_at rq snap live0 j) ->
      forall j, j <= c ->
        snd (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j)
          = iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) j live0 /\
        (j < c -> fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = Request
                  \/ fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = Wait).
    Proof.
      intros Hreq Haux Hfirst.
      induction j as [| j IH]; intro Hjle.
      - split.
        + cbn. reflexivity.
        + intros _. left. cbn. reflexivity.
      - assert (Hjlek : j <= c) by lia.
        destruct (IH Hjlek) as [Hlive_j Hph_j].
        assert (Hjlt : j < c) by lia.
        destruct (Hph_j Hjlt) as [Hph_j' | Hph_j'].
        + (* phase Request at j *)
          split.
          * rewrite (ISP.IB.IA.PA_PQ_S rq snap live0 j).
            repeat (rewrite let_pair_eq).
            destruct (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j) as [state_j live_j] eqn:Hdestr.
            destruct state_j as [[ph_j aux_j] snap_j].
            cbn in Hph_j'. subst ph_j.
            assert (Haux_j : aux_j = rq).
            { assert (Ha : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = rq).
              { apply Haux. exact Hjlek. }
              rewrite Hdestr in Ha. cbn in Ha. exact Ha. }
            subst aux_j.
            rewrite Hlive_j.
            unfold ISP.IB.IA.Ctrl.PA.pstep. cbn.
            rewrite Hreq.
            rewrite (iter_comm _ (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) j live0).
            reflexivity.
          * intros Hlt.
            assert (Hltj : j < c) by lia.
            (* phase at S j: Wait (out None) or Done (out Some, contradicts Hfirst) *)
            destruct (ISP.IB.IA.Ctrl.PA.Rp.out (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) j live0) (Some a)) eqn:Ho.
            -- exfalso.
               assert (Hdone : ISP.IB.IA.Ctrl.PA.is_done_at rq snap live0 (S j)).
               { unfold ISP.IB.IA.Ctrl.PA.is_done_at.
                 rewrite (ISP.IB.IA.PA_PQ_S rq snap live0 j).
                 repeat (rewrite let_pair_eq).
                 destruct (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j) as [state_j live_j] eqn:Hdestr.
                 destruct state_j as [[ph_j aux_j] snap_j].
                 cbn in Hph_j'. subst ph_j.
                 assert (Haux_j : aux_j = rq).
                 { assert (Ha : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = rq).
                   { apply Haux. exact Hjlek. }
                   rewrite Hdestr in Ha. cbn in Ha. exact Ha. }
                 subst aux_j. cbn in Hlive_j.
                 unfold ISP.IB.IA.Ctrl.PA.pstep. cbn. rewrite Hreq, Hlive_j.
                 rewrite Ho. cbn. reflexivity. }
               apply (Hfirst (S j) Hlt). exact Hdone.
            -- right.
               rewrite (ISP.IB.IA.PA_PQ_S rq snap live0 j).
               repeat (rewrite let_pair_eq).
               destruct (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j) as [state_j live_j] eqn:Hdestr.
               destruct state_j as [[ph_j aux_j] snap_j].
               cbn in Hph_j'. subst ph_j.
               assert (Haux_j : aux_j = rq).
               { assert (Ha : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = rq).
                 { apply Haux. exact Hjlek. }
                 rewrite Hdestr in Ha. cbn in Ha. exact Ha. }
               subst aux_j.
               cbn in Hlive_j.
               unfold ISP.IB.IA.Ctrl.PA.pstep. cbn. rewrite Hreq, Hlive_j.
               rewrite Ho. cbn. reflexivity.
        + (* phase Wait at j *)
          split.
          * rewrite (ISP.IB.IA.PA_PQ_S rq snap live0 j).
            repeat (rewrite let_pair_eq).
            destruct (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j) as [state_j live_j] eqn:Hdestr.
            destruct state_j as [[ph_j aux_j] snap_j].
            cbn in Hph_j'. subst ph_j.
            assert (Haux_j : aux_j = rq).
            { assert (Ha : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = rq).
              { apply Haux. exact Hjlek. }
              rewrite Hdestr in Ha. cbn in Ha. exact Ha. }
            subst aux_j.
            rewrite Hlive_j.
            unfold ISP.IB.IA.Ctrl.PA.pstep. cbn.
            rewrite Hreq.
            rewrite (iter_comm _ (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) j live0).
            reflexivity.
          * intros Hlt.
            destruct (ISP.IB.IA.Ctrl.PA.Rp.out (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) j live0) (Some a)) eqn:Ho.
            -- exfalso.
               assert (Hdone : ISP.IB.IA.Ctrl.PA.is_done_at rq snap live0 (S j)).
               { unfold ISP.IB.IA.Ctrl.PA.is_done_at.
                 rewrite (ISP.IB.IA.PA_PQ_S rq snap live0 j).
                 repeat (rewrite let_pair_eq).
                 destruct (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j) as [state_j live_j] eqn:Hdestr.
                 destruct state_j as [[ph_j aux_j] snap_j].
                 cbn in Hph_j'. subst ph_j.
                 assert (Haux_j : aux_j = rq).
                 { assert (Ha : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = rq).
                   { apply Haux. exact Hjlek. }
                   rewrite Hdestr in Ha. cbn in Ha. exact Ha. }
                 subst aux_j. cbn in Hlive_j.
                 unfold ISP.IB.IA.Ctrl.PA.pstep. cbn. rewrite Hreq, Hlive_j.
                 rewrite Ho. cbn. reflexivity. }
               apply (Hfirst (S j) Hlt). exact Hdone.
            -- right.
               rewrite (ISP.IB.IA.PA_PQ_S rq snap live0 j).
               repeat (rewrite let_pair_eq).
               destruct (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j) as [state_j live_j] eqn:Hdestr.
               destruct state_j as [[ph_j aux_j] snap_j].
               cbn in Hph_j'. subst ph_j.
               assert (Haux_j : aux_j = rq).
               { assert (Ha : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ rq snap live0 j))) = rq).
                 { apply Haux. exact Hjlek. }
                 rewrite Hdestr in Ha. cbn in Ha. exact Ha. }
               subst aux_j.
               cbn in Hlive_j.
               unfold ISP.IB.IA.Ctrl.PA.pstep. cbn. rewrite Hreq, Hlive_j.
               rewrite Ho. cbn. reflexivity.
    Qed.

    Lemma alloc_one_progress (s : ISP.IB.IA.t) (snap : Alloc.t)
        (i a a2 : nat) (rest : list nat) (bases_rev : list nat) :
      ISP.IB.IA.well_configured s ->
      ISP.IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
      ISP.IB.IA.Ctrl.cu_proto s =
        ISP.IB.IA.Ctrl.PLAlloc (CheckReady, Allocating (i, a :: a2 :: rest, bases_rev), snap) ->
      snd (Alloc.alloc (ISP.IB.IA.Ctrl.cu_alloc s) a) <> Allocator.AOom ->
      exists n,
        n <= ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some a) + 3
        /\ ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step n s) = CtlAlloc
        /\ (forall k, k < n -> ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step k s) = CtlAlloc)
        /\ (forall k, k < n ->
              ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj (CheckReady, Allocating (i, a :: a2 :: rest, bases_rev), snap) (ISP.IB.IA.Ctrl.cu_alloc s) k))
              = Allocating (i, a :: a2 :: rest, bases_rev))
        /\ exists (ast0' : ISP.IB.IA.Ctrl.PA.state),
              ISP.IB.IA.Ctrl.cu_proto (iter ISP.IB.IA.step n s) = ISP.IB.IA.Ctrl.PLAlloc ast0'
              /\ (exists b, ISP.IB.IA.pa_aux ast0' = Allocating (S i, a2 :: rest, b :: bases_rev))
              /\ fst (fst ast0') = CheckReady.
    Proof.
      intros Hwc Hctl Hproto Hoomb.
      set (ast0 := (CheckReady, Allocating (i, a :: a2 :: rest, bases_rev), snap)).
      change (ISP.IB.IA.Ctrl.PLAlloc (CheckReady, Allocating (i, a :: a2 :: rest, bases_rev), snap))
        with (ISP.IB.IA.Ctrl.PLAlloc ast0) in Hproto.
      unfold ISP.IB.IA.well_configured, Core.well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hidle [Hidle2 [Hidle_free _]]].
      assert (Hreq : ISP.IB.IA.Ctrl.PA.Rq.req (Allocating (i, a :: a2 :: rest, bases_rev)) = Some a).
      { cbn. reflexivity. }
      assert (Hstep_id : ISP.IB.IA.Ctrl.PA.Rq.step (Allocating (i, a :: a2 :: rest, bases_rev)) = Allocating (i, a :: a2 :: rest, bases_rev)).
      { cbn. reflexivity. }
      assert (Hstep_idle : ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None = ISP.IB.IA.Ctrl.cu_alloc s).
      { change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None).
        apply (Alloc.idle_preserves_alloc_state (ISP.IB.IA.Ctrl.cu_alloc s)).
        - exact Hidle.
        - exact Hidle_free. }
      pose proof (ISP.IB.IA.Ctrl.PA.pprogress (Allocating (i, a :: a2 :: rest, bases_rev)) snap
                 (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) a Hreq Hidle2) as Hprog.
      destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      set (live0 := ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None).
      change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Hdone, Hconn, Hfirst, Hph_c'.
      (* Bridge: alloc_traj (S j) = PQ j over live0. *)
      assert (Hbr : forall j, ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S j)
                  = ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 j).
      { intros j.
        unfold ast0.
        pose proof (ISP.IB.IA.alloc_traj_from_checkready (Allocating (i, a :: a2 :: rest, bases_rev)) a snap
                    (ISP.IB.IA.Ctrl.cu_alloc s) j Hreq Hidle) as Htraj.
        rewrite Hstep_id in Htraj.
        unfold live0. exact Htraj. }
      (* The aux is the entry aux at every PQ index <= c (no Done before c). *)
      assert (Haux_pq : forall j, j <= c ->
                snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 j)))
                = Allocating (i, a :: a2 :: rest, bases_rev)).
      { intros j Hj.
        apply (ISP.IB.IA.pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 j Hstep_id).
        intros c' Hc'lt. apply Hfirst. lia. }
      (* Same, in alloc_traj form, for k <= c. *)
      assert (Haux_before : forall k, k <= c + 1 ->
                ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) k))
                = Allocating (i, a :: a2 :: rest, bases_rev)).
      { intros k Hk.
        destruct k as [| k'].
        - cbn. unfold ISP.IB.IA.pa_aux. unfold ast0. cbn. reflexivity.
        - rewrite Hbr.
          apply Haux_pq. lia. }
      (* Endpoint: the aux advances at cycle c + 2. *)
      assert (Haux_end : exists b, ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 2)))
                     = Allocating (S i, a2 :: rest, b :: bases_rev)).
      { assert (HcS : c + 2 = S (c + 1)). { lia. }
        rewrite HcS. rewrite Hbr.
        assert (Hc1 : c + 1 = S c). { lia. } rewrite Hc1.
        (* Expand PQ (S c) via PA_PQ_S. *)
        rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c).
        repeat (rewrite let_pair_eq).
        assert (Haux_c : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c)))
                        = Allocating (i, a :: a2 :: rest, bases_rev)).
        { apply Haux_pq. lia. }
        assert (Hph_c : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c))) = Done).
        { destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c) as [state_c live_prev] eqn:Hdestr2.
          destruct state_c as [[ph_c aux_c] snap_c].
          destruct ph_c as [| | |];
            [ exfalso | exfalso | exfalso | reflexivity ];
            unfold ISP.IB.IA.Ctrl.PA.is_done_at in Hdone;
            rewrite Hdestr2 in Hdone; simpl in Hdone; exact Hdone. }
        destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c)
          as [state_c live_prev] eqn:Hdestr.
        destruct state_c as [[ph_c aux_c] snap_c].
        cbn in Hph_c. cbn in Haux_c. subst ph_c. subst aux_c.
        (* The response at live_prev is Some _: Done at c is entered from a
           handshake state at c-1 with an observable response, and the
           response is stable along the held-request iterate. *)
        assert (Hresp : exists r, ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some a) = Some r).
        { assert (Hc1m : c = S (c - 1)) by lia.
          destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 (c - 1))
            as [state_prev live_prev0] eqn:Hdprev.
          destruct state_prev as [[ph_prev aux_prev] snap_prev].
          assert (Hph_prev : ph_prev = Request \/ ph_prev = Wait).
          { unfold ISP.IB.IA.Ctrl.PA.is_handshake_at in Hph_c'.
            rewrite Hdprev in Hph_c'.
            destruct ph_prev as [| | |]; cbn in Hph_c';
              [ exfalso; exact Hph_c' | left; reflexivity | right; reflexivity | exfalso; exact Hph_c' ]. }
          assert (Haux_prev : aux_prev = Allocating (i, a :: a2 :: rest, bases_rev)).
          { pose proof (Haux_pq (c - 1) ltac:(lia)) as Ha. rewrite Hdprev in Ha. cbn in Ha. exact Ha. }
          assert (Hlive_prev0 : live_prev0
                      = iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0).
          { pose proof (proj1 (pq_live_iter_before_done (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 a c
                              Hreq Haux_pq Hfirst (c - 1) ltac:(lia))) as Hlv.
            rewrite Hdprev in Hlv. cbn in Hlv. exact Hlv. }
          assert (Hphase_c : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c))) = Done).
          { rewrite Hdestr. cbn. reflexivity. }
          assert (Hphase_c_S : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 (S (c - 1))))) = Done).
          { rewrite <- Hc1m. exact Hphase_c. }
          clear Hphase_c. rename Hphase_c_S into Hphase_c.
          rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 (c - 1)) in Hphase_c.
          repeat (rewrite let_pair_eq in Hphase_c).
          rewrite Hdprev in Hphase_c.
          cbn in Hphase_c.
          rewrite Haux_prev in Hphase_c.
          destruct Hph_prev as [-> | ->];
            unfold ISP.IB.IA.Ctrl.PA.pstep in Hphase_c; cbn in Hphase_c.
          - (* Request: response observable at live_prev0. *)
            destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev0 (Some a)) as [r0 | ] eqn:Ho;
            [ | cbn in Hphase_c; discriminate Hphase_c ].
            assert (Hlive_eq : live_prev = ISP.IB.IA.Ctrl.PA.Rp.step live_prev0 (Some a)).
            { assert (Hdestr_S : ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 (S (c - 1)) = (Done, Allocating (i, a :: a2 :: rest, bases_rev), snap_c, live_prev)).
              { rewrite <- Hc1m. exact Hdestr. }
              rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 (c - 1)) in Hdestr_S.
              clear Hdestr. rename Hdestr_S into Hdestr.
              repeat (rewrite let_pair_eq in Hdestr).
              rewrite Hdprev in Hdestr. cbn in Hdestr.
              rewrite Haux_prev in Hdestr.
              injection Hdestr as _ _ Hlive_eq'. symmetry. exact Hlive_eq'. }
            rewrite Hlive_eq.
            rewrite Hlive_prev0.
            assert (Hiter_c : iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) c live0
                            = ISP.IB.IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0) (Some a)).
            { rewrite Hc1m at 1. exact (iter_step Alloc.t (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0). }
            rewrite <- Hiter_c.
            pose proof (Alloc.stable_alloc live0 (Some a) None (c - 1) c ltac:(lia)) as Hstable.
            unfold ISP.IB.IA.Ctrl.PA.Rp.out in Ho.
            rewrite Hlive_prev0 in Ho.
            change (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a))
              with (fun s' : Alloc.t => Alloc.step s' (Some a) None) in Ho.
            rewrite Ho in Hstable.
            exists r0. exact Hstable.
          - (* Wait: same. *)
            destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev0 (Some a)) as [r0 | ] eqn:Ho;
            [ | cbn in Hphase_c; discriminate Hphase_c ].
            assert (Hlive_eq : live_prev = ISP.IB.IA.Ctrl.PA.Rp.step live_prev0 (Some a)).
            { assert (Hdestr_S : ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 (S (c - 1)) = (Done, Allocating (i, a :: a2 :: rest, bases_rev), snap_c, live_prev)).
              { rewrite <- Hc1m. exact Hdestr. }
              rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 (c - 1)) in Hdestr_S.
              clear Hdestr. rename Hdestr_S into Hdestr.
              repeat (rewrite let_pair_eq in Hdestr).
              rewrite Hdprev in Hdestr. cbn in Hdestr.
              rewrite Haux_prev in Hdestr.
              injection Hdestr as _ _ Hlive_eq'. symmetry. exact Hlive_eq'. }
            rewrite Hlive_eq.
            rewrite Hlive_prev0.
            assert (Hiter_c : iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) c live0
                            = ISP.IB.IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0) (Some a)).
            { rewrite Hc1m at 1. exact (iter_step Alloc.t (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0). }
            rewrite <- Hiter_c.
            pose proof (Alloc.stable_alloc live0 (Some a) None (c - 1) c ltac:(lia)) as Hstable.
            unfold ISP.IB.IA.Ctrl.PA.Rp.out in Ho.
            rewrite Hlive_prev0 in Ho.
            change (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a))
              with (fun s' : Alloc.t => Alloc.step s' (Some a) None) in Ho.
            rewrite Ho in Hstable.
            exists r0. exact Hstable. }
        destruct Hresp as [r_prev Hr_prev].
        assert (Hoom : r_prev <> Allocator.AOom).
        { assert (Hlive_c : snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c)
                      = iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) c live0).
          { exact (proj1 (pq_live_iter_before_done (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 a c
                          Hreq Haux_pq Hfirst c (le_n c))). }
          rewrite Hdestr in Hlive_c. cbn in Hlive_c.
          assert (Hcorr : r_prev = snd (Alloc.alloc live0 a)).
          { rewrite Hlive_c in Hr_prev.
            exact (ISP.IB.IA.Ctrl.PA.Rp.alloc_out_correct_on_traj live0 a c r_prev Hr_prev). }
          pose proof (Alloc.idle_preserves_alloc (ISP.IB.IA.Ctrl.cu_alloc s) a Hidle Hidle_free) as Hipa.
          change (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None) with live0 in Hipa.
          rewrite Hipa in Hcorr.
          intro Hoom0. rewrite Hcorr in Hoom0. apply Hoomb. exact Hoom0. }
        (* pstep from Done consumes the AOk response. *)
        unfold ISP.IB.IA.Ctrl.PA.pstep.
        cbn.
        rewrite Hr_prev.
        destruct r_prev as [a1' | ].
        - exists a1'. cbn. reflexivity.
        - exfalso. apply Hoom. reflexivity. }
      assert (Hphase_end : fst (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 2)))) = CheckReady).
      { assert (HcS : c + 2 = S (c + 1)). { lia. }
        rewrite HcS. rewrite Hbr.
        assert (Hc1 : c + 1 = S c). { lia. } rewrite Hc1.
        rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c).
        repeat (rewrite let_pair_eq).
        destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c)
          as [state_c live_prev] eqn:Hdestr.
        destruct state_c as [[ph_c aux_c] snap_c].
        assert (Hph_c : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c))) = Done).
        { destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: a2 :: rest, bases_rev)) snap live0 c) as [state_c' live_prev'] eqn:Hdestr2.
          destruct state_c' as [[ph_c' aux_c'] snap_c'].
          destruct ph_c' as [| | |];
            [ exfalso | exfalso | exfalso | reflexivity ];
            unfold ISP.IB.IA.Ctrl.PA.is_done_at in Hdone;
            rewrite Hdestr2 in Hdone; simpl in Hdone; exact Hdone. }
        rewrite Hdestr in Hph_c. cbn in Hph_c. subst ph_c.
        apply (ISP.IB.IA.pa_phase_checkready_after_done (Done, aux_c, snap_c) live_prev).
        reflexivity. }
      (* Stay in CtlAlloc through c + 2 (aux is never AllocDone). *)
      assert (Hnotdone : forall j, j <= c + 2 ->
                ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j)) = false).
      { intros j Hj.
        destruct (Nat.eq_dec j (c + 2)) as [-> | Hjne].
        - destruct Haux_end as [b Hb]. unfold ISP.IB.IA.pa_is_allocdone. rewrite Hb. cbn. reflexivity.
        - assert (Hjle : j <= c + 1). { lia. }
          unfold ISP.IB.IA.pa_is_allocdone. rewrite (Haux_before j Hjle). cbn. reflexivity. }
      assert (Hstay : forall k, k <= c + 2 -> ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step k s) = CtlAlloc).
      { exact (ISP.alloc1_stay_when_waiting1 s ast0 (c + 2) Hctl Hproto Hnotdone). }
      pose proof (Core.joint_wiring_alloc s ast0 (c + 2) Hctl Hproto
                 (fun k Hk => Hstay k Hk)) as Hbridge.
      repeat (rewrite let_pair_eq in Hbridge).
      destruct Hbridge as [Hproto_n Halloc_n].
      change (Core.cu_sig s (c + 2)) with (iter ISP.IB.IA.step (c + 2) s) in Hproto_n.
      change (Core.cu_sig s (c + 2)) with (iter ISP.IB.IA.step (c + 2) s) in Halloc_n.
      exists (c + 2).
      split.
      { unfold live0.
        assert (Hcb' : c <= ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some a) + 1) by exact Hcb.
        clear Hcb. lia. }
      split.
      { apply Hstay. lia. }
      split.
      { intros k Hk. apply Hstay. lia. }
      split.
      { intros k Hk. apply Haux_before. lia. }
      exists (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 2))).
      split.
      { exact Hproto_n. }
      split.
      { exact Haux_end. }
      { exact Hphase_end. }
    Qed.

    (** [alloc_last_progress]: from a well-configured [CtlAlloc] state whose
        proto is [PLAlloc (CheckReady, Allocating (i, [a], bases_rev), snap)], the
        composite machine reaches [CtlReduce] within
        [PA.Rp.cycle_bound (PA.Rp.step (cu_alloc s) None) (Some a) + 4] steps:
        the protocol reaches [Done] for agent [a], consumes the [AOk]
        response (OOM guard [snd (Alloc.alloc (cu_alloc s) a) <> AOom]),
        and the [CheckReady] finalize moves the aux to [AllocDone]. *)
    Lemma alloc_last_progress (s : ISP.IB.IA.t) (snap : Alloc.t) (i a : nat) (bases_rev : list nat) :
      ISP.IB.IA.well_configured s ->
      ISP.IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
      ISP.IB.IA.Ctrl.cu_proto s =
        ISP.IB.IA.Ctrl.PLAlloc (CheckReady, Allocating (i, a :: nil, bases_rev), snap) ->
      snd (Alloc.alloc (ISP.IB.IA.Ctrl.cu_alloc s) a) <> Allocator.AOom ->
      exists n,
        n <= ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some a) + 4
        /\ ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step n s) = CtlReduce
        /\ (forall k, k < n -> ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step k s) = CtlAlloc)
        /\ (forall k, k < n ->
              ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj (CheckReady, Allocating (i, a :: nil, bases_rev), snap) (ISP.IB.IA.Ctrl.cu_alloc s) k)) = false).
    Proof.
      intros Hwc Hctl Hproto Hoomb.
      set (ast0 := (CheckReady, Allocating (i, a :: nil, bases_rev), snap)).
      change (ISP.IB.IA.Ctrl.PLAlloc (CheckReady, Allocating (i, a :: nil, bases_rev), snap))
        with (ISP.IB.IA.Ctrl.PLAlloc ast0) in Hproto.
      unfold ISP.IB.IA.well_configured, Core.well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hidle [Hidle2 [Hidle_free _]]].
      assert (Hreq : ISP.IB.IA.Ctrl.PA.Rq.req (Allocating (i, a :: nil, bases_rev)) = Some a).
      { cbn. reflexivity. }
      assert (Hstep_id : ISP.IB.IA.Ctrl.PA.Rq.step (Allocating (i, a :: nil, bases_rev)) = Allocating (i, a :: nil, bases_rev)).
      { cbn. reflexivity. }
      assert (Hstep_idle : ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None = ISP.IB.IA.Ctrl.cu_alloc s).
      { change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None).
        apply (Alloc.idle_preserves_alloc_state (ISP.IB.IA.Ctrl.cu_alloc s)).
        - exact Hidle.
        - exact Hidle_free. }
      pose proof (ISP.IB.IA.Ctrl.PA.pprogress (Allocating (i, a :: nil, bases_rev)) snap
                 (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) a Hreq Hidle2) as Hprog.
      destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      set (live0 := ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None).
      change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Hdone, Hconn, Hfirst, Hph_c'.
      (* Bridge: alloc_traj (S j) = PQ j over live0. *)
      assert (Hbr : forall j, ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S j)
                  = ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 j).
      { intros j.
        unfold ast0.
        pose proof (ISP.IB.IA.alloc_traj_from_checkready (Allocating (i, a :: nil, bases_rev)) a snap
                    (ISP.IB.IA.Ctrl.cu_alloc s) j Hreq Hidle) as Htraj.
        rewrite Hstep_id in Htraj.
        unfold live0. exact Htraj. }
      (* The aux is the entry aux at every PQ index <= c (no Done before c). *)
      assert (Haux_pq : forall j, j <= c ->
                snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 j)))
                = Allocating (i, a :: nil, bases_rev)).
      { intros j Hj.
        apply (ISP.IB.IA.pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: nil, bases_rev)) snap live0 j Hstep_id).
        intros c' Hc'lt. apply Hfirst. lia. }
      (* Same, in alloc_traj form, for k <= c. *)
      assert (Haux_before : forall k, k <= c + 1 ->
                ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) k))
                = Allocating (i, a :: nil, bases_rev)).
      { intros k Hk.
        destruct k as [| k'].
        - cbn. unfold ISP.IB.IA.pa_aux. unfold ast0. cbn. reflexivity.
        - rewrite Hbr.
          apply Haux_pq. lia. }
      (* Endpoint: the aux advances at cycle c + 2. *)
      assert (Haux_end : exists b, ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 2)))
                     = Allocating (S i, nil, b :: bases_rev)).
      { assert (HcS : c + 2 = S (c + 1)). { lia. }
        rewrite HcS. rewrite Hbr.
        assert (Hc1 : c + 1 = S c). { lia. } rewrite Hc1.
        (* Expand PQ (S c) via PA_PQ_S. *)
        rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: nil, bases_rev)) snap live0 c).
        repeat (rewrite let_pair_eq).
        assert (Haux_c : snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c)))
                        = Allocating (i, a :: nil, bases_rev)).
        { apply Haux_pq. lia. }
        assert (Hph_c : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c))) = Done).
        { destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c) as [state_c live_prev] eqn:Hdestr2.
          destruct state_c as [[ph_c aux_c] snap_c].
          destruct ph_c as [| | |];
            [ exfalso | exfalso | exfalso | reflexivity ];
            unfold ISP.IB.IA.Ctrl.PA.is_done_at in Hdone;
            rewrite Hdestr2 in Hdone; simpl in Hdone; exact Hdone. }
        destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c)
          as [state_c live_prev] eqn:Hdestr.
        destruct state_c as [[ph_c aux_c] snap_c].
        cbn in Hph_c. cbn in Haux_c. subst ph_c. subst aux_c.
        (* The response at live_prev is Some _: Done at c is entered from a
           handshake state at c-1 with an observable response, and the
           response is stable along the held-request iterate. *)
        assert (Hresp : exists r, ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some a) = Some r).
        { assert (Hc1m : c = S (c - 1)) by lia.
          destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 (c - 1))
            as [state_prev live_prev0] eqn:Hdprev.
          destruct state_prev as [[ph_prev aux_prev] snap_prev].
          assert (Hph_prev : ph_prev = Request \/ ph_prev = Wait).
          { unfold ISP.IB.IA.Ctrl.PA.is_handshake_at in Hph_c'.
            rewrite Hdprev in Hph_c'.
            destruct ph_prev as [| | |]; cbn in Hph_c';
              [ exfalso; exact Hph_c' | left; reflexivity | right; reflexivity | exfalso; exact Hph_c' ]. }
          assert (Haux_prev : aux_prev = Allocating (i, a :: nil, bases_rev)).
          { pose proof (Haux_pq (c - 1) ltac:(lia)) as Ha. rewrite Hdprev in Ha. cbn in Ha. exact Ha. }
          assert (Hlive_prev0 : live_prev0
                      = iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0).
          { pose proof (proj1 (pq_live_iter_before_done (Allocating (i, a :: nil, bases_rev)) snap live0 a c
                              Hreq Haux_pq Hfirst (c - 1) ltac:(lia))) as Hlv.
            rewrite Hdprev in Hlv. cbn in Hlv. exact Hlv. }
          assert (Hphase_c : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c))) = Done).
          { rewrite Hdestr. cbn. reflexivity. }
          assert (Hphase_c_S : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 (S (c - 1))))) = Done).
          { rewrite <- Hc1m. exact Hphase_c. }
          clear Hphase_c. rename Hphase_c_S into Hphase_c.
          rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: nil, bases_rev)) snap live0 (c - 1)) in Hphase_c.
          repeat (rewrite let_pair_eq in Hphase_c).
          rewrite Hdprev in Hphase_c.
          cbn in Hphase_c.
          rewrite Haux_prev in Hphase_c.
          destruct Hph_prev as [-> | ->];
            unfold ISP.IB.IA.Ctrl.PA.pstep in Hphase_c; cbn in Hphase_c.
          - (* Request: response observable at live_prev0. *)
            destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev0 (Some a)) as [r0 | ] eqn:Ho;
            [ | cbn in Hphase_c; discriminate Hphase_c ].
            assert (Hlive_eq : live_prev = ISP.IB.IA.Ctrl.PA.Rp.step live_prev0 (Some a)).
            { assert (Hdestr_S : ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 (S (c - 1)) = (Done, Allocating (i, a :: nil, bases_rev), snap_c, live_prev)).
              { rewrite <- Hc1m. exact Hdestr. }
              rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: nil, bases_rev)) snap live0 (c - 1)) in Hdestr_S.
              clear Hdestr. rename Hdestr_S into Hdestr.
              repeat (rewrite let_pair_eq in Hdestr).
              rewrite Hdprev in Hdestr. cbn in Hdestr.
              rewrite Haux_prev in Hdestr.
              injection Hdestr as _ _ Hlive_eq'. symmetry. exact Hlive_eq'. }
            rewrite Hlive_eq.
            rewrite Hlive_prev0.
            assert (Hiter_c : iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) c live0
                            = ISP.IB.IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0) (Some a)).
            { rewrite Hc1m at 1. exact (iter_step Alloc.t (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0). }
            rewrite <- Hiter_c.
            pose proof (Alloc.stable_alloc live0 (Some a) None (c - 1) c ltac:(lia)) as Hstable.
            unfold ISP.IB.IA.Ctrl.PA.Rp.out in Ho.
            rewrite Hlive_prev0 in Ho.
            change (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a))
              with (fun s' : Alloc.t => Alloc.step s' (Some a) None) in Ho.
            rewrite Ho in Hstable.
            exists r0. exact Hstable.
          - (* Wait: same. *)
            destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev0 (Some a)) as [r0 | ] eqn:Ho;
            [ | cbn in Hphase_c; discriminate Hphase_c ].
            assert (Hlive_eq : live_prev = ISP.IB.IA.Ctrl.PA.Rp.step live_prev0 (Some a)).
            { assert (Hdestr_S : ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 (S (c - 1)) = (Done, Allocating (i, a :: nil, bases_rev), snap_c, live_prev)).
              { rewrite <- Hc1m. exact Hdestr. }
              rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: nil, bases_rev)) snap live0 (c - 1)) in Hdestr_S.
              clear Hdestr. rename Hdestr_S into Hdestr.
              repeat (rewrite let_pair_eq in Hdestr).
              rewrite Hdprev in Hdestr. cbn in Hdestr.
              rewrite Haux_prev in Hdestr.
              injection Hdestr as _ _ Hlive_eq'. symmetry. exact Hlive_eq'. }
            rewrite Hlive_eq.
            rewrite Hlive_prev0.
            assert (Hiter_c : iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) c live0
                            = ISP.IB.IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0) (Some a)).
            { rewrite Hc1m at 1. exact (iter_step Alloc.t (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) (c - 1) live0). }
            rewrite <- Hiter_c.
            pose proof (Alloc.stable_alloc live0 (Some a) None (c - 1) c ltac:(lia)) as Hstable.
            unfold ISP.IB.IA.Ctrl.PA.Rp.out in Ho.
            rewrite Hlive_prev0 in Ho.
            change (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a))
              with (fun s' : Alloc.t => Alloc.step s' (Some a) None) in Ho.
            rewrite Ho in Hstable.
            exists r0. exact Hstable. }
        destruct Hresp as [r_prev Hr_prev].
        assert (Hoom : r_prev <> Allocator.AOom).
        { assert (Hlive_c : snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c)
                      = iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some a)) c live0).
          { exact (proj1 (pq_live_iter_before_done (Allocating (i, a :: nil, bases_rev)) snap live0 a c
                          Hreq Haux_pq Hfirst c (le_n c))). }
          rewrite Hdestr in Hlive_c. cbn in Hlive_c.
          assert (Hcorr : r_prev = snd (Alloc.alloc live0 a)).
          { rewrite Hlive_c in Hr_prev.
            exact (ISP.IB.IA.Ctrl.PA.Rp.alloc_out_correct_on_traj live0 a c r_prev Hr_prev). }
          pose proof (Alloc.idle_preserves_alloc (ISP.IB.IA.Ctrl.cu_alloc s) a Hidle Hidle_free) as Hipa.
          change (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None) with live0 in Hipa.
          rewrite Hipa in Hcorr.
          intro Hoom0. rewrite Hcorr in Hoom0. apply Hoomb. exact Hoom0. }
        (* pstep from Done consumes the AOk response. *)
        unfold ISP.IB.IA.Ctrl.PA.pstep.
        cbn.
        rewrite Hr_prev.
        destruct r_prev as [a1' | ].
        - exists a1'. cbn. reflexivity.
        - exfalso. apply Hoom. reflexivity. }
      assert (Hphase_end : fst (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 2)))) = CheckReady).
      { assert (HcS : c + 2 = S (c + 1)). { lia. }
        rewrite HcS. rewrite Hbr.
        assert (Hc1 : c + 1 = S c). { lia. } rewrite Hc1.
        rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: nil, bases_rev)) snap live0 c).
        repeat (rewrite let_pair_eq).
        destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c)
          as [state_c live_prev] eqn:Hdestr.
        destruct state_c as [[ph_c aux_c] snap_c].
        assert (Hph_c : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c))) = Done).
        { destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 c) as [state_c' live_prev'] eqn:Hdestr2.
          destruct state_c' as [[ph_c' aux_c'] snap_c'].
          destruct ph_c' as [| | |];
            [ exfalso | exfalso | exfalso | reflexivity ];
            unfold ISP.IB.IA.Ctrl.PA.is_done_at in Hdone;
            rewrite Hdestr2 in Hdone; simpl in Hdone; exact Hdone. }
        rewrite Hdestr in Hph_c. cbn in Hph_c. subst ph_c.
        apply (ISP.IB.IA.pa_phase_checkready_after_done (Done, aux_c, snap_c) live_prev).
        reflexivity. }
      (* Stay in CtlAlloc through c + 2 (aux is never AllocDone). *)
      assert (Hnotdone : forall j, j <= c + 2 ->
                ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j)) = false).
      { intros j Hj.
        destruct (Nat.eq_dec j (c + 2)) as [-> | Hjne].
        - destruct Haux_end as [b Hb]. unfold ISP.IB.IA.pa_is_allocdone. rewrite Hb. cbn. reflexivity.
        - assert (Hjle : j <= c + 1). { lia. }
          unfold ISP.IB.IA.pa_is_allocdone. rewrite (Haux_before j Hjle). cbn. reflexivity. }
      assert (Hstay : forall k, k <= c + 2 -> ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step k s) = CtlAlloc).
      { exact (ISP.alloc1_stay_when_waiting1 s ast0 (c + 2) Hctl Hproto Hnotdone). }
      (* At c + 3 the aux finalizes to AllocDone: PQ (c + 2) is one pstep
         from PQ (c + 1), whose phase is CheckReady and whose aux is
         Allocating (S i, nil, first'); the CheckReady arm applies Rq.step. *)
      assert (Hdone_final : ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 3))) = true).
      { assert (Hc3 : c + 3 = S (c + 2)). { lia. }
        rewrite Hc3. rewrite Hbr.
        assert (Hc2 : c + 2 = S (c + 1)). { lia. }
        rewrite Hc2 at 1.
        rewrite (ISP.IB.IA.PA_PQ_S (Allocating (i, a :: nil, bases_rev)) snap live0 (c + 1)).
        repeat (rewrite let_pair_eq).
        destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 (c + 1)) as [state1 live1] eqn:Hd1.
        destruct state1 as [[ph1 aux1] snap1].
        assert (Hph1 : ph1 = CheckReady).
        { assert (Ht : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 (c + 1)))) = CheckReady).
          { rewrite <- (Hbr (c + 1)). replace (S (c + 1)) with (c + 2) by lia. exact Hphase_end. }
          rewrite Hd1 in Ht. cbn in Ht. exact Ht. }
        assert (Haux1 : exists b, aux1 = Allocating (S i, nil, b :: bases_rev)).
        { destruct Haux_end as [b Hb].
          exists b.
          assert (Ht : ISP.IB.IA.pa_aux (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (i, a :: nil, bases_rev)) snap live0 (c + 1))) = Allocating (S i, nil, b :: bases_rev)).
          { rewrite <- (Hbr (c + 1)). replace (S (c + 1)) with (c + 2) by lia. exact Hb. }
          rewrite Hd1 in Ht. cbn in Ht. exact Ht. }
        destruct Haux1 as [b Hb]. subst ph1. subst aux1.
        unfold ISP.IB.IA.pa_is_allocdone, ISP.IB.IA.Ctrl.PA.pstep. cbn. reflexivity. }
      pose proof (Core.joint_wiring_alloc s ast0 (c + 2) Hctl Hproto
                 (fun k Hk => Hstay k Hk)) as Hbridge.
      repeat (rewrite let_pair_eq in Hbridge).
      destruct Hbridge as [Hproto_n Halloc_n].
      change (Core.cu_sig s (c + 2)) with (iter ISP.IB.IA.step (c + 2) s) in Hproto_n.
      change (Core.cu_sig s (c + 2)) with (iter ISP.IB.IA.step (c + 2) s) in Halloc_n.
      assert (Hctl_n : ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step (c + 2) s) = CtlAlloc).
      { apply Hstay. lia. }
      assert (Hproto_drive : ISP.IB.IA.Ctrl.cu_proto (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (c + 2) s))
                       = ISP.IB.IA.Ctrl.PLAlloc (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 3)))).
      { unfold ISP.IB.IA.Ctrl.cu_drive.
        rewrite Hctl_n, Hproto_n, Halloc_n.
        repeat (rewrite let_pair_eq).
        assert (Htraj : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 3)
                     = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (c + 2))).
        { f_equal. lia. }
        rewrite Htraj. rewrite (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 2)).
        cbn. repeat (rewrite let_pair_eq). reflexivity. }
      assert (Hdone_drive : ISP.IB.IA.Ctrl.ctl_alloc_done (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (c + 2) s)) = true).
      { unfold ISP.IB.IA.Ctrl.ctl_alloc_done, ISP.IB.IA.Ctrl.alloc_aux.
        rewrite Hproto_drive.
        destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (c + 3)))) as [n_sz | ndone] eqn:Haux_eq.
        - unfold ISP.IB.IA.pa_is_allocdone in Hdone_final. rewrite Haux_eq in Hdone_final. cbn in Hdone_final. discriminate Hdone_final.
        - unfold ISP.IB.IA.pa_aux in Haux_eq. rewrite Haux_eq. cbn. reflexivity. }
      assert (Hph_drive : ISP.IB.IA.Ctrl.cu_ctl (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (c + 2) s)) = CtlAlloc).
      { unfold ISP.IB.IA.Ctrl.cu_drive. rewrite Hctl_n, Hproto_n. repeat (rewrite let_pair_eq). cbn. reflexivity. }
      exists (c + 3).
      split.
      { unfold live0.
        assert (Hcb' : c <= ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some a) + 1) by exact Hcb.
        clear Hcb. lia. }
      split.
      { assert (Hc3 : c + 3 = S (c + 2)). { lia. }
        rewrite Hc3. cbn.
        rewrite (iter_comm _ ISP.IB.IA.step (c + 2) s).
        rewrite (ISP.IB.step_alloc_eval (iter ISP.IB.IA.step (c + 2) s) Hph_drive).
        rewrite Hdone_drive. cbn. reflexivity. }
      split.
      { intros k Hk. apply Hstay. lia. }
      intros k Hk. apply Hnotdone. lia.
    Qed.

    (** [alloc_empty_progress]: from a well-configured [CtlAlloc] state whose
        proto is [PLAlloc (CheckReady, Allocating (i, nil, bases_rev), snap)], the
        composite machine reaches [CtlReduce] in one step: the [CheckReady]
        arm of [pstep] applies [Rq.step], finalizing the aux to [AllocDone]. *)
    Lemma alloc_empty_progress (s : ISP.IB.IA.t) (snap : Alloc.t) (i : nat) (bases_rev : list nat) :
      ISP.IB.IA.well_configured s ->
      ISP.IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
      ISP.IB.IA.Ctrl.cu_proto s =
        ISP.IB.IA.Ctrl.PLAlloc (CheckReady, Allocating (i, nil, bases_rev), snap) ->
      exists n,
        n <= 1
        /\ ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step n s) = CtlReduce
        /\ (forall k, k < n -> ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step k s) = CtlAlloc)
        /\ (forall k, k < n ->
              ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj (CheckReady, Allocating (i, nil, bases_rev), snap) (ISP.IB.IA.Ctrl.cu_alloc s) k)) = false).
    Proof.
      intros Hwc Hctl Hproto.
      set (ast0 := (CheckReady, Allocating (i, nil, bases_rev), snap)).
      change (ISP.IB.IA.Ctrl.PLAlloc (CheckReady, Allocating (i, nil, bases_rev), snap))
        with (ISP.IB.IA.Ctrl.PLAlloc ast0) in Hproto.
      assert (Hph_drive : ISP.IB.IA.Ctrl.cu_ctl (ISP.IB.IA.Ctrl.cu_drive s) = CtlAlloc).
      { unfold ISP.IB.IA.Ctrl.cu_drive. rewrite Hctl, Hproto.
        repeat (rewrite let_pair_eq). cbn. reflexivity. }
      assert (Hproto_drive : ISP.IB.IA.Ctrl.cu_proto (ISP.IB.IA.Ctrl.cu_drive s)
                       = ISP.IB.IA.Ctrl.PLAlloc (fst (ISP.IB.IA.Ctrl.PA.pstep ast0 (ISP.IB.IA.Ctrl.cu_alloc s)))).
      { unfold ISP.IB.IA.Ctrl.cu_drive. rewrite Hctl, Hproto.
        repeat (rewrite let_pair_eq). reflexivity. }
      assert (Hdone_drive : ISP.IB.IA.Ctrl.ctl_alloc_done (ISP.IB.IA.Ctrl.cu_drive s) = true).
      { unfold ISP.IB.IA.Ctrl.ctl_alloc_done, ISP.IB.IA.Ctrl.alloc_aux.
        rewrite Hproto_drive. unfold ast0. cbn. reflexivity. }
      exists 1.
      split. { lia. }
      split.
      { cbn.
        rewrite (ISP.IB.step_alloc_eval s Hph_drive).
        rewrite Hdone_drive. cbn. reflexivity. }
      split.
      { intros k Hk. assert (k = 0) by lia. subst k. exact Hctl. }
      intros k Hk. assert (k = 0) by lia. subst k.
      cbn. unfold ISP.IB.IA.pa_is_allocdone. unfold ast0. cbn. reflexivity.
    Qed.


   (** [free1_stay_when_pending]: while the free protocol's aux state stays at
       [FreePending] (progress < 1, i.e. [pf_is_pending2 = false]) along the
       [free_traj] trajectory (from the entry joint state [frst], live allocator
       [cu_alloc s]), the composite controller stays in [CtlFree1]. The
       [CtlFree1 -> CtlFree2] transition is gated on [ctl_free1_done], which
       equals [pf_is_pending2] of the driven joint state; so the transition
       cannot fire while the aux is [FreePending]. Mirrors
       [get_stay_when_notloaded]. *)
   Lemma free1_stay_when_pending (s : IB.IF.t) (frst : IB.IF.Ctrl.PF.state) (k : nat) :
     IB.IF.Ctrl.cu_ctl s = CtlFree1 ->
     IB.IF.Ctrl.cu_proto s = IB.IF.Ctrl.PLFree frst ->
     (forall j, j <= k -> IB.IF.pf_is_pending2 (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) j)) = false) ->
     (forall j, j <= k -> IB.IF.Ctrl.cu_ctl (iter IB.IF.step j s) = CtlFree1).
   Proof.
     intros Hctl Hproto Haux.
     (* Instance of [Util.stay_scheme] ([PLFree] / [free_traj]). *)
     assert (Hdrive_ctl : forall st q', IB.IF.Ctrl.cu_ctl st = CtlFree1 ->
       IB.IF.Ctrl.cu_proto st = IB.IF.Ctrl.PLFree q' ->
       IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive st) = CtlFree1).
     { intros st q' Hc Hp. unfold IB.IF.Ctrl.cu_drive. rewrite Hc, Hp. cbn.
       repeat (rewrite let_pair_eq). cbn. reflexivity. }
     assert (Hdrive_proto : forall st n, IB.IF.Ctrl.cu_ctl st = CtlFree1 ->
       IB.IF.Ctrl.cu_proto st = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n)) ->
       IB.IF.Ctrl.cu_alloc st = snd (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) ->
       IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive st) =
         IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S n)))).
     { intros st n Hc Hp Hl.
       destruct (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) as [frst_n alloc_n] eqn:E.
       cbn in Hp, Hl.
       rewrite (IB.IF.free_traj_S frst (IB.IF.Ctrl.cu_alloc s) n). rewrite E.
       repeat (rewrite let_pair_eq).
       unfold IB.IF.Ctrl.cu_drive. rewrite Hc, Hp, Hl. cbn.
       repeat (rewrite let_pair_eq). reflexivity. }
     assert (Hdone_false : forall st n, IB.IF.Ctrl.cu_ctl st = CtlFree1 ->
       IB.IF.Ctrl.cu_proto st = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n)) ->
       IB.IF.Ctrl.cu_alloc st = snd (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) ->
       IB.IF.pf_is_pending2 (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S n))) = false ->
       IB.IF.Ctrl.ctl_free1_done (IB.IF.Ctrl.cu_drive st) = false).
     { intros st n Hc Hp Hl HwinS.
       assert (Hpr := Hdrive_proto st n Hc Hp Hl).
       unfold IB.IF.Ctrl.ctl_free1_done, IB.IF.Ctrl.free_aux. rewrite Hpr. cbn.
       unfold IB.IF.pf_is_pending2, IB.IF.pf_aux in HwinS. exact HwinS. }
     assert (Hstep_false : forall st, IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive st) = CtlFree1 ->
       IB.IF.Ctrl.ctl_free1_done (IB.IF.Ctrl.cu_drive st) = false ->
       IB.IF.step st = IB.IF.Ctrl.cu_drive st).
     { intros st Hph Hd. rewrite (IB.step_free1_eval st Hph). rewrite Hd.
       cbn. reflexivity. }
     assert (Hwire : forall n, (forall j, j <= n ->
         IB.IF.Ctrl.cu_ctl (iter IB.IF.step j s) = CtlFree1 /\
         IB.IF.Ctrl.cu_proto (iter IB.IF.step j s) =
           IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) j))) ->
       IB.IF.Ctrl.cu_alloc (iter IB.IF.step n s) =
         snd (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) /\
       IB.IF.Ctrl.cu_proto (iter IB.IF.step n s) =
         IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n))).
     { intros n Hstay.
       pose proof (Core.joint_wiring_free1 s frst n Hctl Hproto
         (fun kk Hkk => proj1 (Hstay kk Hkk))) as Hbridge.
       repeat (rewrite let_pair_eq in Hbridge). cbn in Hbridge.
       destruct Hbridge as [Hproto' Halloc'].
       change (Core.cu_sig s n) with (iter IB.IF.step n s) in Hproto', Halloc'.
       split; [exact Halloc' | exact Hproto']. }
     pose proof (stay_scheme IB.IF.step IB.IF.Ctrl.cu_drive IB.IF.Ctrl.cu_ctl
       IB.IF.Ctrl.cu_proto IB.IF.Ctrl.PLFree IB.IF.free_traj IB.IF.Ctrl.cu_alloc
       IB.IF.Ctrl.ctl_free1_done (fun p => IB.IF.pf_is_pending2 (fst p))
       s CtlFree1 frst k Hctl Hproto ltac:(reflexivity) Haux
       Hdrive_ctl Hdrive_proto Hdone_false Hstep_false Hwire) as Hstay.
     intros j Hj. exact (proj1 (Hstay j Hj)).
   Qed.

   (** [free2_stay_while_not_freed]: while the second free protocol's aux has not
       yet reached [Freed] (progress >= 2), the controller stays in [CtlFree2].
       Clone of [free1_stay_when_pending] with [pf_is_freed] /
       [step_free2_eval] / [ctl_free2_done]. *)
   Lemma free2_stay_when_pending (s : IB.IF.t) (frst : IB.IF.Ctrl.PF.state) (k : nat) :
     IB.IF.Ctrl.cu_ctl s = CtlFree2 ->
     IB.IF.Ctrl.cu_proto s = IB.IF.Ctrl.PLFree frst ->
     (forall j, j <= k -> IB.IF.pf_is_freed (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) j)) = false) ->
     (forall j, j <= k -> IB.IF.Ctrl.cu_ctl (iter IB.IF.step j s) = CtlFree2).
   Proof.
     intros Hctl Hproto Haux.
     (* Instance of [Util.stay_scheme] ([PLFree] / [free_traj]). *)
     assert (Hdrive_ctl : forall st q', IB.IF.Ctrl.cu_ctl st = CtlFree2 ->
       IB.IF.Ctrl.cu_proto st = IB.IF.Ctrl.PLFree q' ->
       IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive st) = CtlFree2).
     { intros st q' Hc Hp. unfold IB.IF.Ctrl.cu_drive. rewrite Hc, Hp. cbn.
       repeat (rewrite let_pair_eq). cbn. reflexivity. }
     assert (Hdrive_proto : forall st n, IB.IF.Ctrl.cu_ctl st = CtlFree2 ->
       IB.IF.Ctrl.cu_proto st = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n)) ->
       IB.IF.Ctrl.cu_alloc st = snd (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) ->
       IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive st) =
         IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S n)))).
     { intros st n Hc Hp Hl.
       destruct (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) as [frst_n alloc_n] eqn:E.
       cbn in Hp, Hl.
       rewrite (IB.IF.free_traj_S frst (IB.IF.Ctrl.cu_alloc s) n). rewrite E.
       repeat (rewrite let_pair_eq).
       unfold IB.IF.Ctrl.cu_drive. rewrite Hc, Hp, Hl. cbn.
       repeat (rewrite let_pair_eq). reflexivity. }
     assert (Hdone_false : forall st n, IB.IF.Ctrl.cu_ctl st = CtlFree2 ->
       IB.IF.Ctrl.cu_proto st = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n)) ->
       IB.IF.Ctrl.cu_alloc st = snd (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) ->
       IB.IF.pf_is_freed (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S n))) = false ->
       IB.IF.Ctrl.ctl_free2_done (IB.IF.Ctrl.cu_drive st) = false).
     { intros st n Hc Hp Hl HwinS.
       assert (Hpr := Hdrive_proto st n Hc Hp Hl).
       unfold IB.IF.Ctrl.ctl_free2_done, IB.IF.Ctrl.free_aux. rewrite Hpr. cbn.
       unfold IB.IF.pf_is_freed, IB.IF.pf_aux in HwinS. exact HwinS. }
     assert (Hstep_false : forall st, IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive st) = CtlFree2 ->
       IB.IF.Ctrl.ctl_free2_done (IB.IF.Ctrl.cu_drive st) = false ->
       IB.IF.step st = IB.IF.Ctrl.cu_drive st).
     { intros st Hph Hd. rewrite (IB.step_free2_eval st Hph). rewrite Hd.
       cbn. reflexivity. }
     assert (Hwire : forall n, (forall j, j <= n ->
         IB.IF.Ctrl.cu_ctl (iter IB.IF.step j s) = CtlFree2 /\
         IB.IF.Ctrl.cu_proto (iter IB.IF.step j s) =
           IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) j))) ->
       IB.IF.Ctrl.cu_alloc (iter IB.IF.step n s) =
         snd (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n) /\
       IB.IF.Ctrl.cu_proto (iter IB.IF.step n s) =
         IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) n))).
     { intros n Hstay.
       pose proof (Core.joint_wiring_free2 s frst n Hctl Hproto
         (fun kk Hkk => proj1 (Hstay kk Hkk))) as Hbridge.
       repeat (rewrite let_pair_eq in Hbridge). cbn in Hbridge.
       destruct Hbridge as [Hproto' Halloc'].
       change (Core.cu_sig s n) with (iter IB.IF.step n s) in Hproto', Halloc'.
       split; [exact Halloc' | exact Hproto']. }
     pose proof (stay_scheme IB.IF.step IB.IF.Ctrl.cu_drive IB.IF.Ctrl.cu_ctl
       IB.IF.Ctrl.cu_proto IB.IF.Ctrl.PLFree IB.IF.free_traj IB.IF.Ctrl.cu_alloc
       IB.IF.Ctrl.ctl_free2_done (fun p => IB.IF.pf_is_freed (fst p))
       s CtlFree2 frst k Hctl Hproto ltac:(reflexivity) Haux
       Hdrive_ctl Hdrive_proto Hdone_false Hstep_false Hwire) as Hstay.
     intros j Hj. exact (proj1 (Hstay j Hj)).
   Qed.

   (** [free1_progress]: entering [CtlFree1] with the freshly initialized free
       protocol, the controller reaches [CtlFree2] within the free1 budget.
       Clone of [get_progress] for the Free protocol: the response is an ack
       ([unit]), so the GPair / OOM / response-pinning sub-goals are dropped.
       The [rq_c] destruct collapses to the single [FreePending] case via
       [pf_pq_no_done_before_impl_initial_aux] (the [pprogress] witness [c] is
       the FIRST Done, so the aux at [c - 1] is still the initial aux). *)
   Lemma free1_progress (s : IB.IF.t) :
     IB.IF.well_configured s ->
     IB.IF.Ctrl.cu_ctl s = CtlFree1 ->
     IB.IF.Ctrl.cu_proto s = IB.IF.Ctrl.PLFree (IB.IF.Ctrl.init_free_proto s) ->
      exists n,
        n <= IB.IF.Ctrl.PF.Rp.cycle_bound (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) (Some (0, 0)) + 3
        /\ IB.IF.Ctrl.cu_ctl (iter IB.IF.step n s) = CtlFree2
        /\ 0 < n
        /\ exists (frst0' : IB.IF.Ctrl.PF.state) (t : nat * nat),
             IB.IF.Ctrl.cu_proto (iter IB.IF.step n s) = IB.IF.Ctrl.PLFree frst0'
             /\ IB.IF.pf_aux frst0' = FreePending2 t
             /\ fst (fst frst0') = CheckReady
             /\ frst0' = fst (IB.IF.free_traj (IB.IF.Ctrl.init_free_proto s) (IB.IF.Ctrl.cu_alloc s) n)
             /\ (forall k, k < n ->
                  IB.IF.pf_is_pending2 (fst (IB.IF.free_traj (IB.IF.Ctrl.init_free_proto s) (IB.IF.Ctrl.cu_alloc s) k)) = false).
   Proof.
     intros Hwc Hctl Hproto.
     set (frst0 := IB.IF.Ctrl.init_free_proto s).
     change (IB.IF.Ctrl.PLFree (IB.IF.Ctrl.init_free_proto s)) with (IB.IF.Ctrl.PLFree frst0) in Hproto.
     (* Extract the quiescence facts from well_configured (CtlFree1 case: 2 conjuncts). *)
     unfold IB.IF.well_configured, Core.well_configured in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hpa Hrest].
     destruct Hrest as [Hidle Hrest2].
     destruct Hrest2 as [Hidle2 _].
     (* The free request. *)
     assert (Hreq : IB.IF.Ctrl.PF.Rq.req (FreePending (IB.IF.Ctrl.free_target s)) = Some (IB.IF.Ctrl.free_target s)).
     { cbn.
       repeat (rewrite let_pair_eq).
       f_equal.
       destruct (IB.IF.Ctrl.free_target s).
       reflexivity. }
     (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
     pose proof (IB.IF.Ctrl.PF.pprogress (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s)
                (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) (IB.IF.Ctrl.free_target s) Hreq Hidle2) as Hprog.
     destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
     set (P := fun j : nat => IB.IF.pf_is_pending2 (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) j))).
     (* P 0 = false: the aux is FreePending at step 0. *)
     assert (H0 : P 0 = false).
     { unfold P.
       assert (Hbase : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) 0 = (frst0, IB.IF.Ctrl.cu_alloc s)).
       { reflexivity. }
       rewrite Hbase.
       assert (Hfst : fst (frst0, IB.IF.Ctrl.cu_alloc s) = frst0).
       { reflexivity. }
       rewrite Hfst.
       assert (Haux : IB.IF.pf_aux frst0 = FreePending (IB.IF.Ctrl.free_target s)).
       { unfold IB.IF.pf_aux.
         change (snd (fst frst0) = FreePending (IB.IF.Ctrl.free_target s)).
         cbn.
         reflexivity. }
       unfold IB.IF.pf_is_pending2.
       rewrite Haux.
       cbn.
       reflexivity. }
     (* Monotonicity: the aux, once pending2, stays pending2 along free_traj. *)
     assert (Hmono : forall k, P k = true -> P (S k) = true).
     { intros k Hpk.
       unfold P.
       rewrite (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) k).
       repeat (rewrite let_pair_eq).
       cbn.
       apply IB.IF.pf_is_pending2_mono.
       exact Hpk. }
     (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
     destruct c as [| c'].
     * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
       cbn in Hdone.
       exfalso.
       apply Hdone.
     * (* c = S c'. *)
       set (live0 := IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None).
       set (f := fun s' : Alloc.t => IB.IF.Ctrl.PF.Rp.step s' (Some (IB.IF.Ctrl.free_target s))).
       change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hdone.
       set (live_c := iter f (S c') live0).
       pose proof (IB.IF.PF_PQ_S (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 c') as Hexp.
       unfold IB.IF.Ctrl.PF.is_done_at in Hdone.
       rewrite Hexp in Hdone.
       repeat (rewrite let_pair_eq in Hdone).
       destruct (IB.IF.Ctrl.PF.PQ (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 c')
         as [state_c' live_prev] eqn:Hdestr.
       destruct state_c' as [ph_rq alloc_c].
       destruct ph_rq as [ph rq_c].
       (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
       assert (Hlive : live_prev = iter f c' live0).
       { assert (Hsub' : S c' - 1 = c').
         { cbn. rewrite Nat.sub_0_r. reflexivity. }
         rewrite Hsub' in Hconn.
         change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hconn.
         assert (Hsnd : snd (IB.IF.Ctrl.PF.PQ (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 c') = live_prev).
         { rewrite Hdestr. simpl. reflexivity. }
         rewrite Hsnd in Hconn.
         exact Hconn. }
       (* G5 fix: the aux at PQ c' is the initial aux (no Done before c', since c
          is the first Done and c' = c - 1 < c). *)
       assert (Hprem : forall c'', c'' < c' -> ~ IB.IF.Ctrl.PF.is_done_at (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 c'').
       { intros c'' Hlt.
         apply Hfirst.
         lia. }
       pose proof (IB.IF.pf_pq_no_done_before_impl_initial_aux (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 c' Hprem) as Haux_init.
       assert (Hrq_c : rq_c = snd (fst (fst (IB.IF.Ctrl.PF.PQ (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 c')))).
       { rewrite Hdestr. cbn. reflexivity. }
       rewrite <- Hrq_c in Haux_init.
       (* Haux_init : rq_c = FreePending (free_target s). *)
       destruct ph as [ | | | ].
       + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         exfalso.
         assert (Hcr : match (if (match IB.IF.Ctrl.PF.Rq.req rq_c with Some _ => true | None => false end && negb (IB.IF.Ctrl.PF.Rp.in_flight live_prev)) then Request else CheckReady) with Done => True | _ => False end = False).
         { destruct (IB.IF.Ctrl.PF.Rq.req rq_c).
           - destruct (IB.IF.Ctrl.PF.Rp.in_flight live_prev).
             + cbn. reflexivity.
             + cbn. reflexivity.
           - cbn. reflexivity. }
         rewrite Hcr in Hdone. apply Hdone.
       + (* Request: pstep goes to Done iff the ack is available. *)
         subst rq_c.
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := IB.IF.Ctrl.free_target s in Some (b, sz)) with (Some (IB.IF.Ctrl.free_target s)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (IB.IF.Ctrl.free_target s); reflexivity).
          unfold IB.IF.Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (IB.IF.Ctrl.free_target s)) = true).
         { destruct (Alloc.free_out live_prev None (Some (IB.IF.Ctrl.free_target s))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         (* C: ack available at step S c' (by stability from c'). *)
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (IB.IF.Ctrl.free_target s)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (IB.IF.Ctrl.free_target s)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (IB.IF.Ctrl.free_target s))) c' live0) None (Some (IB.IF.Ctrl.free_target s))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - (* false: contradicts Hout_prev (the ack is at c'). *)
             exfalso.
             unfold IB.IF.Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (IB.IF.Ctrl.free_target s))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         (* F: aux pending2 at PQ (c+1). The aux at PQ … c is FreePending (rq_c),
            so the Done->CheckReady pstep consumes the ack and sets the aux to
            FreePending2. (NO GPair / NO pinning sub-goal.) *)
         assert (Haux_loaded : IB.IF.pf_is_pending2 (fst (IB.IF.Ctrl.PF.PQ (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s)
                                                             live0 ((S c') + 1))) = true).
         { unfold IB.IF.pf_is_pending2.
           rewrite (Nat.add_1_r (S c')).
           pose proof (IB.IF.PF_PQ_S (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold IB.IF.Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := IB.IF.Ctrl.free_target s in Some (b, sz)) with (Some (IB.IF.Ctrl.free_target s)) by (repeat (rewrite let_pair_eq); f_equal; destruct (IB.IF.Ctrl.free_target s); reflexivity)).
           unfold IB.IF.Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_step _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct (IB.IF.Ctrl.free_target s) as [b sz].
           cbn.
           reflexivity. }
         (* G: P (c+2) = true. *)
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
             pose proof (IB.IF.free_traj_from_checkready (IB.IF.Ctrl.free_target s) (IB.IF.Ctrl.cu_alloc s)
                    (IB.IF.Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Htraj.
           change (frst0) with (CheckReady, FreePending (IB.IF.Ctrl.free_target s), IB.IF.Ctrl.cu_alloc s).
           rewrite Htraj.
           exact Haux_loaded. }
         (* Tail: first_true, free1_stay_when_pending, step_free1_eval, bound. *)
         pose proof (ISP.IG.first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free1_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (IB.IF.Ctrl.free_target s)) = IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold IB.IF.Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (IB.IF.Ctrl.free_target s)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (IB.IF.Ctrl.free_target s) (0, 0)). }
         change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         (* cu_ctl (iter step m s) = CtlFree2. *)
         assert (HmS : m = S (m - 1)). { lia. }
         (* Bridge: proto + allocator at step m-1 match the trajectory. *)
         pose proof (Core.joint_wiring_free1 s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Hproto_m1.
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Halloc_m1.
         (* cu_drive advances the proto by one pstep (CtlFree1 branch). *)
         assert (Hproto_drive : IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s))
                        = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m
                        = IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         (* ctl_free1_done (cu_drive (iter step (m-1) s)) = true. *)
         assert (Hdone_drive : IB.IF.Ctrl.ctl_free1_done (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = true).
         { unfold IB.IF.Ctrl.ctl_free1_done, IB.IF.Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + (* FreePending: progress 0, so pf_is_pending2 = false. Contradicts Hpm. *)
             unfold IB.IF.pf_is_pending2 in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_pending2 = true. *)
             unfold IB.IF.pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity.
           + (* Freed: progress 2, so pf_is_pending2 = true. *)
             unfold IB.IF.pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlFree1. *)
         assert (Hph : IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = CtlFree1).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         pose proof (IB.step_free1_eval (iter IB.IF.step (m - 1) s) Hph) as Hsfe.
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         split.
         { (* B: cu_ctl (iter step m s) = CtlFree2. *)
           rewrite HmS.
           cbn.
           rewrite (iter_comm _ IB.IF.step (m - 1) s).
           rewrite Hsfe.
           rewrite Hdone_drive.
           cbn.
           reflexivity. }
         split.
         { (* 0 < n *) exact Hmpos. }
         (* C: the GAP-F facts at the CtlFree2 entry. *)
         (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
         assert (Hastm : fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)
                    = fst (IB.IF.Ctrl.PF.pstep (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                       (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))))).
         { assert (Htraj_m : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m
              = IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)).
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         (* The aux at m-1 is FreePending (P (m-1) = false). *)
         destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))) as [t0 | t0p | ] eqn:Haux_m1_eq.
         - (* FreePending t0: proceed. *)
           (* The aux at m is FreePending2 t. *)
           assert (Hauxm_fp2 : exists t, IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)) = FreePending2 t).
           { destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) as [t | t2 | ] eqn:Hauxm_eq.
             + (* FreePending t: contradicts Hpm (pf_is_pending2 FreePending = false). *)
               assert (Hpm_false : P m = false).
               { unfold P. unfold IB.IF.pf_is_pending2.
                 rewrite Hauxm_eq.
                 cbn.
                 reflexivity. }
               rewrite Hpm_false in Hpm.
               discriminate Hpm.
             + (* FreePending2 t2: the eqn substitution makes the goal
                  FreePending2 t2 = FreePending2 t2. *)
               eexists t2.
               reflexivity.
             + (* Freed: contradicts pf_fp_step_neq_freed. *)
               exfalso.
               pose proof (pf_fp_step_neq_freed (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                              (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))) t0 Haux_m1_eq) as Hneq.
               apply Hneq.
               rewrite <- Hastm.
               exact Hauxm_eq. }
           destruct Hauxm_fp2 as [t Hauxm_eq].
           (* The phase at m-1 was Done (FreePending t0 -> FreePending2 t). *)
           assert (Hph_m1_done : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))) = Done).
           { apply (pf_aux_fp_to_fp2_impl_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                               (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))) t0 t).
             - rewrite Haux_m1_eq. reflexivity.
             - rewrite <- Hastm. exact Hauxm_eq. }
           (* The phase at m is CheckReady. *)
           assert (Hphase_cr : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) = CheckReady).
           { rewrite Hastm.
             apply (pf_phase_checkready_after_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))).
             exact Hph_m1_done. }
           eexists (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)).
           eexists t.
           split.
           { (* cu_proto (iter step m s) = PLFree (fst (free_traj ... m)). *)
             rewrite HmS. cbn. rewrite (iter_comm _ IB.IF.step (m - 1) s).
             rewrite Hsfe. rewrite Hdone_drive. cbn.
             rewrite Hproto_drive.
             (* Bridge the let form back to the fixpoint form (m-1 is not a
                literal, so the fixpoint does not iota-reduce under
                conversion): fold the let with [<- free_traj_S], then fold
                [S (m-1)] back to [m] with [<- HmS]. *)
             rewrite <- (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)).
             rewrite <- HmS.
             reflexivity. }
           split.
           { exact Hauxm_eq. }
           split.
           { exact Hphase_cr. }
           split.
           { (* frst0' = fst (free_traj (init_free_proto s) (cu_alloc s) n). *)
             change (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)
               with (IB.IF.free_traj (IB.IF.Ctrl.init_free_proto s) (IB.IF.Ctrl.cu_alloc s) m).
             reflexivity. }
           (* forall k, k < n -> pf_is_pending2 ... = false. *)
           intros k Hk.
           assert (Hklt : k < m). { lia. }
           change (IB.IF.free_traj (IB.IF.Ctrl.init_free_proto s) (IB.IF.Ctrl.cu_alloc s) k)
             with (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) k).
           exact (Hj k Hklt).
         - (* FreePending2 t0p: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold IB.IF.pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
         - (* Freed: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold IB.IF.pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
       + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
         subst rq_c.
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := IB.IF.Ctrl.free_target s in Some (b, sz)) with (Some (IB.IF.Ctrl.free_target s)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (IB.IF.Ctrl.free_target s); reflexivity).
          unfold IB.IF.Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (IB.IF.Ctrl.free_target s)) = true).
         { destruct (Alloc.free_out live_prev None (Some (IB.IF.Ctrl.free_target s))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (IB.IF.Ctrl.free_target s)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (IB.IF.Ctrl.free_target s)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (IB.IF.Ctrl.free_target s))) c' live0) None (Some (IB.IF.Ctrl.free_target s))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - exfalso.
             unfold IB.IF.Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (IB.IF.Ctrl.free_target s))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         assert (Haux_loaded : IB.IF.pf_is_pending2 (fst (IB.IF.Ctrl.PF.PQ (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s)
                                                             live0 ((S c') + 1))) = true).
         { unfold IB.IF.pf_is_pending2.
           rewrite (Nat.add_1_r (S c')).
           pose proof (IB.IF.PF_PQ_S (FreePending (IB.IF.Ctrl.free_target s)) (IB.IF.Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold IB.IF.Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := IB.IF.Ctrl.free_target s in Some (b, sz)) with (Some (IB.IF.Ctrl.free_target s)) by (repeat (rewrite let_pair_eq); f_equal; destruct (IB.IF.Ctrl.free_target s); reflexivity)).
           unfold IB.IF.Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_step _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct (IB.IF.Ctrl.free_target s) as [b sz].
           cbn.
           reflexivity. }
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
             pose proof (IB.IF.free_traj_from_checkready (IB.IF.Ctrl.free_target s) (IB.IF.Ctrl.cu_alloc s)
                    (IB.IF.Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Htraj.
           change (frst0) with (CheckReady, FreePending (IB.IF.Ctrl.free_target s), IB.IF.Ctrl.cu_alloc s).
           rewrite Htraj.
           exact Haux_loaded. }
         pose proof (ISP.IG.first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free1_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (IB.IF.Ctrl.free_target s)) = IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold IB.IF.Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (IB.IF.Ctrl.free_target s)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (IB.IF.Ctrl.free_target s) (0, 0)). }
         change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         (* cu_ctl (iter step m s) = CtlFree2. *)
         assert (HmS : m = S (m - 1)). { lia. }
         (* Bridge: proto + allocator at step m-1 match the trajectory. *)
         pose proof (Core.joint_wiring_free1 s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Hproto_m1.
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Halloc_m1.
         (* cu_drive advances the proto by one pstep (CtlFree1 branch). *)
         assert (Hproto_drive : IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s))
                        = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m
                        = IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         (* ctl_free1_done (cu_drive (iter step (m-1) s)) = true. *)
         assert (Hdone_drive : IB.IF.Ctrl.ctl_free1_done (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = true).
         { unfold IB.IF.Ctrl.ctl_free1_done, IB.IF.Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + (* FreePending: progress 0, so pf_is_pending2 = false. Contradicts Hpm. *)
             unfold IB.IF.pf_is_pending2 in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_pending2 = true. *)
             unfold IB.IF.pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity.
           + (* Freed: progress 2, so pf_is_pending2 = true. *)
             unfold IB.IF.pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlFree1. *)
         assert (Hph : IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = CtlFree1).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         pose proof (IB.step_free1_eval (iter IB.IF.step (m - 1) s) Hph) as Hsfe.
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         split.
         { (* B: cu_ctl (iter step m s) = CtlFree2. *)
           rewrite HmS.
           cbn.
           rewrite (iter_comm _ IB.IF.step (m - 1) s).
           rewrite Hsfe.
           rewrite Hdone_drive.
           cbn.
           reflexivity. }
         split.
         { (* 0 < n *) exact Hmpos. }
         (* C: the GAP-F facts at the CtlFree2 entry. *)
         (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
         assert (Hastm : fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)
                    = fst (IB.IF.Ctrl.PF.pstep (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                       (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))))).
         { assert (Htraj_m : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m
              = IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)).
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         (* The aux at m-1 is FreePending (P (m-1) = false). *)
         destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))) as [t0 | t0p | ] eqn:Haux_m1_eq.
         - (* FreePending t0: proceed. *)
           (* The aux at m is FreePending2 t. *)
           assert (Hauxm_fp2 : exists t, IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)) = FreePending2 t).
           { destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) as [t | t2 | ] eqn:Hauxm_eq.
             + (* FreePending t: contradicts Hpm (pf_is_pending2 FreePending = false). *)
               assert (Hpm_false : P m = false).
               { unfold P. unfold IB.IF.pf_is_pending2.
                 rewrite Hauxm_eq.
                 cbn.
                 reflexivity. }
               rewrite Hpm_false in Hpm.
               discriminate Hpm.
             + (* FreePending2 t2: the eqn substitution makes the goal
                  FreePending2 t2 = FreePending2 t2. *)
               eexists t2.
               reflexivity.
             + (* Freed: contradicts pf_fp_step_neq_freed. *)
               exfalso.
               pose proof (pf_fp_step_neq_freed (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                              (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))) t0 Haux_m1_eq) as Hneq.
               apply Hneq.
               rewrite <- Hastm.
               exact Hauxm_eq. }
           destruct Hauxm_fp2 as [t Hauxm_eq].
           (* The phase at m-1 was Done (FreePending t0 -> FreePending2 t). *)
           assert (Hph_m1_done : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))) = Done).
           { apply (pf_aux_fp_to_fp2_impl_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                               (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))) t0 t).
             - rewrite Haux_m1_eq. reflexivity.
             - rewrite <- Hastm. exact Hauxm_eq. }
           (* The phase at m is CheckReady. *)
           assert (Hphase_cr : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) = CheckReady).
           { rewrite Hastm.
             apply (pf_phase_checkready_after_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))).
             exact Hph_m1_done. }
           eexists (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)).
           eexists t.
           split.
           { (* cu_proto (iter step m s) = PLFree (fst (free_traj ... m)). *)
             rewrite HmS. cbn. rewrite (iter_comm _ IB.IF.step (m - 1) s).
             rewrite Hsfe. rewrite Hdone_drive. cbn.
             rewrite Hproto_drive.
             (* Bridge the let form back to the fixpoint form (m-1 is not a
                literal, so the fixpoint does not iota-reduce under
                conversion): fold the let with [<- free_traj_S], then fold
                [S (m-1)] back to [m] with [<- HmS]. *)
             rewrite <- (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)).
             rewrite <- HmS.
             reflexivity. }
           split.
           { exact Hauxm_eq. }
           split.
           { exact Hphase_cr. }
           split.
           { (* frst0' = fst (free_traj (init_free_proto s) (cu_alloc s) n). *)
             change (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)
               with (IB.IF.free_traj (IB.IF.Ctrl.init_free_proto s) (IB.IF.Ctrl.cu_alloc s) m).
             reflexivity. }
           (* forall k, k < n -> pf_is_pending2 ... = false. *)
           intros k Hk.
           assert (Hklt : k < m). { lia. }
           change (IB.IF.free_traj (IB.IF.Ctrl.init_free_proto s) (IB.IF.Ctrl.cu_alloc s) k)
             with (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) k).
           exact (Hj k Hklt).
         - (* FreePending2 t0p: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold IB.IF.pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
         - (* Freed: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold IB.IF.pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
       + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         destruct (IB.IF.Ctrl.PF.Rp.out live_prev (IB.IF.Ctrl.PF.Rq.req rq_c));
         cbn in Hdone; exfalso; apply Hdone.
   Qed.

   Lemma free2_progress (s : IB.IF.t) (frst0 : IB.IF.Ctrl.PF.state) (t : nat * nat) :
     IB.IF.well_configured s ->
     IB.IF.Ctrl.cu_ctl s = CtlFree2 ->
     IB.IF.Ctrl.cu_proto s = IB.IF.Ctrl.PLFree frst0 ->
     IB.IF.pf_aux frst0 = FreePending2 t ->
     fst (fst frst0) = CheckReady ->
     exists n,
       n <= IB.IF.Ctrl.PF.Rp.cycle_bound (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) (Some (0, 0)) + 3
       /\ IB.IF.Ctrl.cu_ctl (iter IB.IF.step n s) = CtlSave.
   Proof.
     intros Hwc Hctl Hproto Haux0 Hphase.
     (* Extract the quiescence facts from well_configured (CtlFree2 case: 2 conjuncts). *)
     unfold IB.IF.well_configured, Core.well_configured in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 _]].
     (* The free request. *)
     assert (Hreq : IB.IF.Ctrl.PF.Rq.req (FreePending2 t) = Some t).
     { cbn.
       repeat (rewrite let_pair_eq).
       f_equal.
       destruct t.
       reflexivity. }
     (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
     pose proof (IB.IF.Ctrl.PF.pprogress (FreePending2 t) (snd frst0)
                (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) (t) Hreq Hidle2) as Hprog.
     destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
     set (P := fun j : nat => IB.IF.pf_is_freed (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) j))).
     (* P 0 = false: the aux is FreePending at step 0. *)
     assert (H0 : P 0 = false).
     { unfold P.
       assert (Hbase : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) 0 = (frst0, IB.IF.Ctrl.cu_alloc s)).
       { reflexivity. }
       rewrite Hbase.
       assert (Hfst : fst (frst0, IB.IF.Ctrl.cu_alloc s) = frst0).
       { reflexivity. }
       rewrite Hfst.
       unfold IB.IF.pf_is_freed.
       rewrite Haux0.
       cbn.
       reflexivity. }
     (* Monotonicity: the aux, once pending2, stays pending2 along free_traj. *)
     assert (Hmono : forall k, P k = true -> P (S k) = true).
     { intros k Hpk.
       unfold P.
       rewrite (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) k).
       repeat (rewrite let_pair_eq).
       cbn.
       apply IB.IF.pf_is_freed_mono.
       exact Hpk. }
     (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
     destruct c as [| c'].
     * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
       cbn in Hdone.
       exfalso.
       apply Hdone.
     * (* c = S c'. *)
       set (live0 := IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None).
       set (f := fun s' : Alloc.t => IB.IF.Ctrl.PF.Rp.step s' (Some (t))).
       change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hdone.
       set (live_c := iter f (S c') live0).
       pose proof (IB.IF.PF_PQ_S (FreePending2 t) (snd frst0) live0 c') as Hexp.
       unfold IB.IF.Ctrl.PF.is_done_at in Hdone.
       rewrite Hexp in Hdone.
       repeat (rewrite let_pair_eq in Hdone).
       destruct (IB.IF.Ctrl.PF.PQ (FreePending2 t) (snd frst0) live0 c')
         as [state_c' live_prev] eqn:Hdestr.
       destruct state_c' as [ph_rq alloc_c].
       destruct ph_rq as [ph rq_c].
       (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
       assert (Hlive : live_prev = iter f c' live0).
       { assert (Hsub' : S c' - 1 = c').
         { cbn. rewrite Nat.sub_0_r. reflexivity. }
         rewrite Hsub' in Hconn.
         change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hconn.
         assert (Hsnd : snd (IB.IF.Ctrl.PF.PQ (FreePending2 t) (snd frst0) live0 c') = live_prev).
         { rewrite Hdestr. simpl. reflexivity. }
         rewrite Hsnd in Hconn.
         exact Hconn. }
       (* G5 fix: the aux at PQ c' is the initial aux (no Done before c', since c
          is the first Done and c' = c - 1 < c). *)
       assert (Hprem : forall c'', c'' < c' -> ~ IB.IF.Ctrl.PF.is_done_at (FreePending2 t) (snd frst0) live0 c'').
       { intros c'' Hlt.
         apply Hfirst.
         lia. }
       pose proof (IB.IF.pf_pq_no_done_before_impl_initial_aux (FreePending2 t) (snd frst0) live0 c' Hprem) as Haux_init.
       assert (Hrq_c : rq_c = snd (fst (fst (IB.IF.Ctrl.PF.PQ (FreePending2 t) (snd frst0) live0 c')))).
       { rewrite Hdestr. cbn. reflexivity. }
       rewrite <- Hrq_c in Haux_init.
       (* Haux_init : rq_c = FreePending (free_target s). *)
       destruct ph as [ | | | ].
       + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         exfalso.
         assert (Hcr : match (if (match IB.IF.Ctrl.PF.Rq.req rq_c with Some _ => true | None => false end && negb (IB.IF.Ctrl.PF.Rp.in_flight live_prev)) then Request else CheckReady) with Done => True | _ => False end = False).
         { destruct (IB.IF.Ctrl.PF.Rq.req rq_c).
           - destruct (IB.IF.Ctrl.PF.Rp.in_flight live_prev).
             + cbn. reflexivity.
             + cbn. reflexivity.
           - cbn. reflexivity. }
         rewrite Hcr in Hdone. apply Hdone.
       + (* Request: pstep goes to Done iff the ack is available. *)
         subst rq_c.
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity).
          unfold IB.IF.Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (t)) = true).
         { destruct (Alloc.free_out live_prev None (Some (t))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         (* C: ack available at step S c' (by stability from c'). *)
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (t)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (t)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) None (Some (t))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - (* false: contradicts Hout_prev (the ack is at c'). *)
             exfalso.
             unfold IB.IF.Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         (* F: aux pending2 at PQ (c+1). The aux at PQ … c is FreePending (rq_c),
            so the Done->CheckReady pstep consumes the ack and sets the aux to
            FreePending2. (NO GPair / NO pinning sub-goal.) *)
         assert (Haux_loaded : IB.IF.pf_is_freed (fst (IB.IF.Ctrl.PF.PQ (FreePending2 t) (snd frst0)
                                                             live0 ((S c') + 1))) = true).
         { unfold IB.IF.pf_is_freed.
           rewrite (Nat.add_1_r (S c')).
           pose proof (IB.IF.PF_PQ_S (FreePending2 t) (snd frst0) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold IB.IF.Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) by (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity)).
           unfold IB.IF.Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (t)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (t))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_step _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct t as [b sz].
           cbn.
           reflexivity. }
         (* G: P (c+2) = true. *)
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
           (* Decompose frst0 into components, then rewrite phase + aux. *)
           assert (Hdecomp : frst0 = (fst (fst frst0), snd (fst frst0), snd frst0)).
           { destruct frst0 as [ph_rq a0].
             destruct ph_rq as [ph rq].
             reflexivity. }
           rewrite Hdecomp.
           rewrite Hphase.
           change (snd (fst frst0)) with (IB.IF.pf_aux frst0).
           rewrite Haux0.
           pose proof (IB.IF.free_traj_from_checkready2 (t) (snd frst0)
                    (IB.IF.Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Htraj.
           rewrite <- Htraj in Haux_loaded.
           exact Haux_loaded. }
         (* Tail: first_true, free2_stay_when_pending, step_free2_eval, bound. *)
         pose proof (ISP.IG.first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free2_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (t)) = IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold IB.IF.Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (t)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (t) (0, 0)). }
         change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         (* cu_ctl (iter step m s) = CtlFree2. *)
         assert (HmS : m = S (m - 1)). { lia. }
         (* Bridge: proto + allocator at step m-1 match the trajectory. *)
         pose proof (Core.joint_wiring_free2 s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Hproto_m1.
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Halloc_m1.
         (* cu_drive advances the proto by one pstep (CtlFree2 branch). *)
         assert (Hproto_drive : IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s))
                        = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m
                        = IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         (* ctl_free2_done (cu_drive (iter step (m-1) s)) = true. *)
         assert (Hdone_drive : IB.IF.Ctrl.ctl_free2_done (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = true).
         { unfold IB.IF.Ctrl.ctl_free2_done, IB.IF.Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + (* FreePending: progress 0, so pf_is_freed = false. Contradicts Hpm. *)
             unfold IB.IF.pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_freed = false. Contradicts Hpm. *)
             unfold IB.IF.pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* Freed: progress 2, so pf_is_freed = true. *)
             unfold IB.IF.pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlFree2. *)
         assert (Hph : IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = CtlFree2).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         pose proof (IB.step_free2_eval (iter IB.IF.step (m - 1) s) Hph) as Hsfe.
         rewrite HmS.
         cbn.
         rewrite (iter_comm _ IB.IF.step (m - 1) s).
         rewrite Hsfe.
         rewrite Hdone_drive.
         cbn.
         reflexivity.
       + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
         subst rq_c.
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity).
          unfold IB.IF.Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (t)) = true).
         { destruct (Alloc.free_out live_prev None (Some (t))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (t)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (t)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) None (Some (t))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - exfalso.
             unfold IB.IF.Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         assert (Haux_loaded : IB.IF.pf_is_freed (fst (IB.IF.Ctrl.PF.PQ (FreePending2 t) (snd frst0)
                                                             live0 ((S c') + 1))) = true).
         { unfold IB.IF.pf_is_freed.
           rewrite (Nat.add_1_r (S c')).
           pose proof (IB.IF.PF_PQ_S (FreePending2 t) (snd frst0) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold IB.IF.Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) by (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity)).
           unfold IB.IF.Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (t)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (t))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_step _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct t as [b sz].
           cbn.
           reflexivity. }
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
           (* Decompose frst0 into components, then rewrite phase + aux. *)
           assert (Hdecomp : frst0 = (fst (fst frst0), snd (fst frst0), snd frst0)).
           { destruct frst0 as [ph_rq a0].
             destruct ph_rq as [ph rq].
             reflexivity. }
           rewrite Hdecomp.
           rewrite Hphase.
           change (snd (fst frst0)) with (IB.IF.pf_aux frst0).
           rewrite Haux0.
           pose proof (IB.IF.free_traj_from_checkready2 (t) (snd frst0)
                    (IB.IF.Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Htraj.
           rewrite <- Htraj in Haux_loaded.
           exact Haux_loaded. }
         pose proof (ISP.IG.first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free2_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (t)) = IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold IB.IF.Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (t)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (t) (0, 0)). }
         change (IB.IF.Ctrl.PF.Rp.step (IB.IF.Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= IB.IF.Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         assert (HmS : m = S (m - 1)). { lia. }
         pose proof (Core.joint_wiring_free2 s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Hproto_m1.
          change (Core.cu_sig s (m - 1)) with (iter IB.IF.step (m - 1) s) in Halloc_m1.
         assert (Hproto_drive : IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s))
                        = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (IB.IF.free_traj_S frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m
                        = IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         assert (Hdone_drive : IB.IF.Ctrl.ctl_free2_done (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = true).
         { unfold IB.IF.Ctrl.ctl_free2_done, IB.IF.Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (IB.IF.pf_aux (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + unfold IB.IF.pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_freed = false. Contradicts Hpm. *)
             unfold IB.IF.pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + unfold IB.IF.pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         assert (Hph : IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive (iter IB.IF.step (m - 1) s)) = CtlFree2).
         { unfold IB.IF.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         pose proof (IB.step_free2_eval (iter IB.IF.step (m - 1) s) Hph) as Hsfe.
         rewrite HmS.
         cbn.
         rewrite (iter_comm _ IB.IF.step (m - 1) s).
         rewrite Hsfe.
         rewrite Hdone_drive.
         cbn.
         reflexivity.
       + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
         unfold IB.IF.Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         destruct (IB.IF.Ctrl.PF.Rp.out live_prev (IB.IF.Ctrl.PF.Rq.req rq_c));
         cbn in Hdone; exfalso; apply Hdone.
   Qed.


End MakeInfraProgress.
