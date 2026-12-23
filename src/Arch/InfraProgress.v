(**
 * InfraProgress — the BIG-PROGRESS sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C10 (big progress)** — the per-phase progress lemmas
 * ([alloc1_progress], [alloc2_progress], [free1_progress],
 * [free2_progress]) and the free-phase stay lemmas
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
 * **Cross-concern dependencies.** The C10 lemmas reference the C6/C7 bridge
 * and step-evaluation lemmas ([alloc_bridge], [free1_bridge] /
 * [free2_bridge], [step_alloc_eval] / [step_free1_eval] /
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
 * - the alloc cluster ([alloc1_progress], [alloc2_progress]) is over
 *   [ISP.IB.IA.*] (it calls [ISP.IB.alloc_bridge] / [ISP.IB.step_alloc_eval],
 *   which are stated over [ISP.IB.IA.t], and the C9 auxiliary-step lemmas,
 *   which are stated over [ISP.IB.IA.Ctrl.PA.state]);
 * - the free cluster ([free1_stay_when_pending], [free2_stay_when_pending],
 *   [free1_progress], [free2_progress]) is over [IB.IF.*] (it calls
 *   [IB.free1_bridge] / [IB.free2_bridge] / [IB.step_free1_eval] /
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
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import Protocol.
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
     (loader_cfg : LoaderParams ctx) (Rd : MemoryReaderSig ctx loader_cfg)
     (Loader : LoaderSig clk ctx loader_cfg Rd)
     (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
     (proc_cfg : ProcessorParams ctx) (Wr : MemoryWriterSig ctx proc_cfg)
     (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size)
     (Core : Core.CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
       agent_size agent_tag).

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
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag Core.

   (** [IB] is the BRIDGE sub-functor ([MakeInfraBridge]) instantiated over
       the *same* parameters, re-establishing the C6/C7 bridge and
       step-evaluation lemmas ([alloc_bridge], [free1_bridge] /
       [free2_bridge], [step_alloc_eval] / [step_free1_eval] /
       [step_free2_eval]) and the C3 free-protocol trajectory and its laws
       (through [IB.IF]). The C10 free cluster is stated over [IB.IF.*]
       (see the module header). *)
   Module IB := MakeInfraBridge clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag Core.


   (** [pf_phase_checkready_after_done]: the free-protocol analogue of
       [pa_phase_checkready_after_done] (GAP F for the free1/free2 progress
       lemmas). **Mechanical re-proof** of the C3 lemma over the [IB.IF]
       sub-functor's projections: the C10 free cluster is stated over
       [IB.IF.*], so it needs this lemma over [IB.IF.Ctrl.PF.state] — the
       [Infra] copy is over [Infra]'s local [Ctrl.PF.state], which is not
       convertible to [IB.IF.Ctrl.PF.state] (non-convertible module
       projections). The proof content is unchanged. *)
   Lemma pf_phase_checkready_after_done (ast : IB.IF.Ctrl.PF.state) (live : Alloc.t) :
     fst (fst ast) = IB.IF.Ctrl.PF.Done ->
     fst (fst (fst (IB.IF.Ctrl.PF.pstep ast live))) = IB.IF.Ctrl.PF.CheckReady.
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
     fst (fst ast) = IB.IF.Ctrl.PF.Done.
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

                (** [alloc1_progress]: from a well-configured [CtlAlloc] entry state whose
        proto is the freshly initialized alloc protocol, the composite machine
        reaches [CtlAlloc] within [PA.Rp.cycle_bound (PA.Rp.step (cu_alloc s)
        None) (Some 1) + 3] steps. Clone of [free1_progress] for the Alloc
        protocol, with the OOM guard: the alloc response must be [AOk] (not
        [AOom]) for the aux to advance, established via
        [alloc_out_correct_on_traj] + [idle_preserves_alloc] + [a1ok]. *)
    Lemma alloc1_progress (s : ISP.IB.IA.t) :
      ISP.IB.IA.well_configured s ->
      ISP.IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
      ISP.IB.IA.Ctrl.cu_proto s = ISP.IB.IA.Ctrl.PLAlloc (ISP.IB.IA.Ctrl.init_alloc_proto s) ->
      ISP.IB.IA.Ctrl.alloc_size s = 1 ->
      exists n,
        n <= ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1) + 3
        /\ ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step n s) = CtlAlloc
        /\ (forall k, k < n -> ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step k s) = CtlAlloc)
        /\ (forall k, k < n ->
             ISP.IB.IA.pa_is_waiting2 (fst (ISP.IB.IA.alloc_traj (ISP.IB.IA.Ctrl.init_alloc_proto s) (ISP.IB.IA.Ctrl.cu_alloc s) k)) = false)
        /\ exists (ast0' : ISP.IB.IA.Ctrl.PA.state),
             ISP.IB.IA.Ctrl.cu_proto (iter ISP.IB.IA.step n s) = ISP.IB.IA.Ctrl.PLAlloc ast0'
             /\ ISP.IB.IA.pa_aux ast0' = Allocating (1, 1 :: nil)
             /\ fst (fst ast0') = ISP.IB.IA.Ctrl.PA.CheckReady.
    Proof.
      intros Hwc Hctl Hproto Hsz1.
      set (ast0 := ISP.IB.IA.Ctrl.init_alloc_proto s).
      change (ISP.IB.IA.Ctrl.PLAlloc (ISP.IB.IA.Ctrl.init_alloc_proto s)) with (ISP.IB.IA.Ctrl.PLAlloc ast0) in Hproto.
      (* Extract the quiescence facts from well_configured (CtlAlloc case: 11 conjuncts). *)
      unfold ISP.IB.IA.well_configured, Core.well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hidle [Hidle2 [Hidle_free [Hred_busy [Hbusy [Hpd [Ha2ok [Ha1ok [Hred_done [Hpf1 _]]]]]]]]]].
      (* Hsz1 : alloc_size s = 1. The entry aux is Allocating (0, 1 :: 1 :: nil). *)
      assert (Hast0 : ast0 = (ISP.IB.IA.Ctrl.PA.CheckReady, Allocating (0, 1 :: 1 :: nil), ISP.IB.IA.Ctrl.cu_alloc s)).
      { unfold ast0, ISP.IB.IA.Ctrl.init_alloc_proto.
        cbn.
        rewrite Hsz1.
        reflexivity. }
      (* The alloc request. *)
      assert (Hreq : ISP.IB.IA.Ctrl.PA.Rq.req (Allocating (0, 1 :: 1 :: nil)) = Some 1).
      { cbn. reflexivity. }
      (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
      pose proof (ISP.IB.IA.Ctrl.PA.pprogress (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s)
                 (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) 1 Hreq Hidle2) as Hprog.
      destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      set (P := fun j : nat => ISP.IB.IA.pa_is_waiting2 (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j))).
      (* P 0 = false: the aux is Waiting1 at step 0. *)
      assert (H0 : P 0 = false).
      { unfold P.
        assert (Hbase : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) 0 = (ast0, ISP.IB.IA.Ctrl.cu_alloc s)).
        { reflexivity. }
        rewrite Hbase.
        assert (Hfst : fst (ast0, ISP.IB.IA.Ctrl.cu_alloc s) = ast0).
        { reflexivity. }
        rewrite Hfst.
        assert (Haux : ISP.IB.IA.pa_aux ast0 = Allocating (0, 1 :: 1 :: nil)).
        { unfold ISP.IB.IA.pa_aux.
          rewrite Hast0.
          cbn.
          reflexivity. }
        unfold ISP.IB.IA.pa_is_waiting2.
        rewrite Haux.
        cbn.
        reflexivity. }
      (* Monotonicity: the aux, once waiting2, stays waiting2 along alloc_traj. *)
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        unfold P.
        rewrite (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) k).
        repeat (rewrite let_pair_eq).
        cbn.
        apply ISP.IB.IA.pa_is_waiting2_mono.
        exact Hpk. }
      (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
      destruct c as [| c'].
      * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
        cbn in Hdone.
        exfalso.
        apply Hdone.
      * (* c = S c'. *)
        set (live0 := ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None).
        set (f := fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some 1)).
        change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Hdone.
        set (live_c := iter f (S c') live0).
        pose proof (ISP.IB.IA.PA_PQ_S (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 c') as Hexp.
        unfold ISP.IB.IA.Ctrl.PA.is_done_at in Hdone.
        rewrite Hexp in Hdone.
        repeat (rewrite let_pair_eq in Hdone).
        destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 c')
          as [state_c' live_prev] eqn:Hdestr.
        destruct state_c' as [ph_rq alloc_c].
        destruct ph_rq as [ph rq_c].
        (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
        assert (Hlive : live_prev = iter f c' live0).
        { assert (Hsub' : S c' - 1 = c').
          { cbn. rewrite Nat.sub_0_r. reflexivity. }
          rewrite Hsub' in Hconn.
          change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Hconn.
          assert (Hsnd : snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 c') = live_prev).
          { rewrite Hdestr. simpl. reflexivity. }
          rewrite Hsnd in Hconn.
          exact Hconn. }
        (* G5 fix: the aux at PQ c' is the initial aux (no Done before c'). *)
        assert (Hprem : forall c'', c'' < c' -> ~ ISP.IB.IA.Ctrl.PA.is_done_at (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 c'').
        { intros c'' Hlt.
          apply Hfirst.
          lia. }
        assert (Hstep_id : ISP.IB.IA.Ctrl.PA.Rq.step (Allocating (0, 1 :: 1 :: nil)) = Allocating (0, 1 :: 1 :: nil)).
        { cbn. reflexivity. }
        pose proof (ISP.IB.IA.pa_pq_no_done_before_impl_initial_aux (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 c' Hstep_id Hprem) as Haux_init.
        assert (Hrq_c : rq_c = snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 c')))).
        { rewrite Hdestr. cbn. reflexivity. }
        rewrite <- Hrq_c in Haux_init.
        (* Haux_init : rq_c = Allocating (0, 1 :: 1 :: nil). *)
        (* The entry aux (used by the reachability arguments in the Request/Wait tails). *)
        assert (Haux : ISP.IB.IA.pa_aux ast0 = Allocating (0, 1 :: 1 :: nil)).
        { unfold ISP.IB.IA.pa_aux. rewrite Hast0. cbn. reflexivity. }
        destruct ph as [ | | | ].
        + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          exfalso.
          assert (Hcr : match (if (match ISP.IB.IA.Ctrl.PA.Rq.req rq_c with Some _ => true | None => false end && negb (ISP.IB.IA.Ctrl.PA.Rp.in_flight live_prev)) then ISP.IB.IA.Ctrl.PA.Request else ISP.IB.IA.Ctrl.PA.CheckReady) with ISP.IB.IA.Ctrl.PA.Done => True | _ => False end = False).
          { destruct (ISP.IB.IA.Ctrl.PA.Rq.req rq_c).
            - destruct (ISP.IB.IA.Ctrl.PA.Rp.in_flight live_prev).
              + cbn. reflexivity.
              + cbn. reflexivity.
            - cbn. reflexivity. }
          rewrite Hcr in Hdone. apply Hdone.
        + (* Request: pstep goes to Done iff the response is available. *)
          subst rq_c.
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          (* Hdone = match (if alloc_out live_prev (Some 1) None = Some _ then Done else Wait)
             with Done => True | _ => False end. *)
          (* Hout_prev: the response is available at step c'. *)
          assert (Hout_prev : exists r, ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          (* C: response available at step S c' (by stability from c'). *)
          assert (Hout_c : ISP.IB.IA.Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold ISP.IB.IA.Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + (* Some r: the response is available at c'; by stability it is at S c'. *)
              cbn in Hstable.
              unfold ISP.IB.IA.Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (ISP.iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + (* None: contradicts Hr_prev (the response is Some r_prev at c'). *)
              exfalso.
              discriminate Hr_prev. }
          (* OOM GUARD: the response is AOk (not AOom). This is the KEY difference
             from free1_progress. Use alloc_out_correct_on_traj + idle_preserves_alloc
             + a1ok. *)
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (ISP.IB.IA.Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (ISP.IB.IA.Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Hpd.
            exact Hoom0. }
          (* F: aux waiting2 at PQ (c+1). The aux at PQ … c is Allocating (0, 1 :: 1 :: nil),
             so the Done->CheckReady pstep consumes AOk and sets the aux to
             Waiting2. (The OOM guard Hoom ensures the response is AOk, not AOom.) *)
          assert (Haux_loaded : ISP.IB.IA.pa_is_waiting2 (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s)
                                                              live0 ((S c') + 1))) = true).
          { unfold ISP.IB.IA.pa_is_waiting2.
            rewrite (Nat.add_1_r (S c')).
            pose proof (ISP.IB.IA.PA_PQ_S (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold ISP.IB.IA.Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (ISP.iter_S _ f c' live0).
              rewrite (ISP.iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a1 | ].
            - (* r_prev = AOk a1: consume = Allocating (1, 1 :: nil), progress 1. *)
              cbn. reflexivity.
            - (* r_prev = AOom: contradicts Hoom. *)
              exfalso.
              apply Hoom.
              reflexivity. }
          (* G: P (c+2) = true. *)
          assert (Hloaded : P ((S c') + 2) = true).
          { unfold P.
            assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
            rewrite Hcnt.
            pose proof (ISP.IB.IA.alloc_traj_from_checkready (Allocating (0, 1 :: 1 :: nil)) 1 (ISP.IB.IA.Ctrl.cu_alloc s)
                     (ISP.IB.IA.Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
            change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Htraj.
            assert (Htraj_goal : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S ((S c') + 1))
                               = ISP.IB.IA.Ctrl.PA.PQ (ISP.IB.IA.Ctrl.PA.Rq.step (Allocating (0, 1 :: 1 :: nil))) (ISP.IB.IA.Ctrl.cu_alloc s) live0 ((S c') + 1)).
            { rewrite Hast0. exact Htraj. }
            rewrite Htraj_goal.
            exact Haux_loaded. }
          (* Tail: first_true, alloc1_stay_when_waiting1, step_alloc_eval, bound. *)
          pose proof (ISP.IG.first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 ->
                        ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j)) = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            assert (HPj : P j = false). { exact (Hj j Hjlt). }
            unfold P, ISP.IB.IA.pa_is_waiting2 in HPj.
            unfold ISP.IB.IA.pa_is_allocdone.
            destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j))) as [n_sz | ndone] eqn:Haux_eq.
            - (* Allocating: pa_is_allocdone = false. *)
              cbn. reflexivity.
            - (* AllocDone n: progress = n. From HPj, progress < 1, so n = 0.
                 But the aux cannot be AllocDone 0 (size list starts at [1]). *)
              cbn in HPj.
              destruct (Nat.leb_spec 1 ndone) as [Hle | Hlt].
              + (* 1 <= ndone: 1 <=? ndone = true, contradicts HPj (= false). *)
                assert (Hleb : 1 <=? ndone = true). { apply Nat.leb_le. exact Hle. }
                cbn in Hleb.
                rewrite Hleb in HPj.
                discriminate HPj.
              + (* ndone < 1: so ndone = 0. *)
                assert (Hn0 : ndone = 0). { lia. }
                subst ndone.
                exfalso.
                apply (ISP.IB.IA.pa_aux_no_allocdone0 ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j).
                * exact Haux.
                * exact Haux_eq. }
          pose proof (ISP.alloc1_stay_when_waiting1 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := ISP.IB.IA.Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1) + 3) with (CB + 3).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 2 <= CB + 3).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          (* cu_ctl (iter step m s) = CtlAlloc. *)
          assert (HmS : m = S (m - 1)). { lia. }
          (* Bridge: proto + allocator at step m-1 match the trajectory. *)
          pose proof (ISP.IB.alloc_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          (* cu_drive advances the proto by one pstep (CtlAlloc branch). *)
          assert (Hproto_drive : ISP.IB.IA.Ctrl.cu_proto (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s))
                         = ISP.IB.IA.Ctrl.PLAlloc (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                         = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          (* ctl_alloc_done (cu_drive (iter step (m-1) s)) = true. *)
          assert (Hdone_drive : ISP.IB.IA.Ctrl.ctl_alloc_done (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = false).
          { unfold ISP.IB.IA.Ctrl.ctl_alloc_done, ISP.IB.IA.Ctrl.alloc_aux.
            rewrite Hproto_drive.
            cbn.
            (* Normalize the match scrutinee to [pa_aux] so the destruct below
               matches both the goal and the progress fact. *)
            change (snd (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)))) with (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))).
            destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) as [n_sz | ndone] eqn:Haux_eq.
            - (* Allocating: ctl_alloc_done = false. *)
              reflexivity.
            - (* AllocDone ndone: progress at m = 1, so ndone = 1, but AllocDone 1
                 is unreachable (only AllocDone 2 is reachable). Contradiction. *)
              exfalso.
              (* progress at m = 1 (the 0 -> 1 transition at the first Done). *)
              assert (Hprog1 : ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) = 1).
              {
                (* Lower bound: progress at m >= 1 (Hpm). *)
                assert (Hlo : 1 <= ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)))).
                { unfold P in Hpm. unfold ISP.IB.IA.pa_is_waiting2 in Hpm. cbn in Hpm.
                  destruct (Nat.leb_spec 1 (ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))))) as [Hle | Hlt];
                    [ exact Hle
                    | exfalso; destruct (ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)))) as [ | n']; [ cbn in Hpm; discriminate Hpm | lia ] ]. }
                (* Upper bound: progress at m <= progress at m-1 + 1 = 1. *)
                assert (Hhi : ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) <= 1).
                {
                  assert (Hm1lt : m - 1 < m). { lia. }
                  assert (Hpm1f : P (m - 1) = false). { exact (Hj (m - 1) Hm1lt). }
                  unfold P in Hpm1f. unfold ISP.IB.IA.pa_is_waiting2 in Hpm1f. cbn in Hpm1f.
                  assert (Hpm1_0 : ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) = 0).
                  { destruct (ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1))))) as [ | n'] eqn:Hprog.
                    - subst. reflexivity.
                    - exfalso.
                      change (1 <=? (S n') = false) in Hpm1f.
                      cbn in Hpm1f.
                      discriminate Hpm1f. }
                  pose proof (ISP.IB.IA.pa_aux_progress_step_bound (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                          (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) as Hbound.
                  assert (Hrec : fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)
                             = fst (ISP.IB.IA.Ctrl.PA.pstep (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1))))).
                  { assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                               = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
                    { f_equal. exact HmS. }
                    rewrite Htraj_m.
                    rewrite (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)).
                    repeat (rewrite let_pair_eq).
                    cbn.
                    reflexivity. }
                  rewrite <- Hrec in Hbound.
                  rewrite Hpm1_0 in Hbound.
                  lia. }
                lia. }
              (* So ndone = 1 (progress at m = ndone). *)
              assert (Hnd1 : ndone = 1).
              { rewrite Haux_eq in Hprog1. cbn in Hprog1. exact Hprog1. }
              (* But the reachable AllocDone is AllocDone 2, not AllocDone 1. *)
              pose proof (ISP.IB.IA.pa_aux_reachable ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m Haux) as Hreach.
              unfold ISP.IB.IA.aux_reachable in Hreach.
              subst ndone.
              rewrite Haux_eq in Hreach.
              cbn in Hreach.
              destruct Hreach as [Hr | Hrest];
                [ discriminate Hr
                | destruct Hrest as [Hr | Hrest2];
                  [ discriminate Hr
                  | destruct Hrest2 as [Hr | Hr];
                    [ discriminate Hr
                    | injection Hr as Hx; lia ] ] ]. }
          (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlAlloc. *)
          assert (Hph : ISP.IB.IA.Ctrl.cu_ctl (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = CtlAlloc).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (ISP.IB.step_alloc_eval (iter ISP.IB.IA.step (m - 1) s) Hph) as Hsae.
          split.
          { (* B: cu_ctl (iter step m s) = CtlAlloc. The CtlAlloc [else] branch of
               [cu_step] returns the driven state [st'], so the goal reduces to
               [cu_ctl (cu_drive (iter step (m-1) s)) = CtlAlloc] (= [Hph]). *)
            rewrite HmS.
            cbn.
            rewrite (ISP.iter_comm _ ISP.IB.IA.step (m - 1) s).
            rewrite Hsae.
            rewrite Hdone_drive.
            cbn.
            exact Hph. }
          split.
          { (* B': ENTRY fact (n is the first step reaching CtlAlloc). *)
            intros k Hk. apply Hstay. lia. }
          split.
          { (* Minimality: the done count is 0 for all k < m (P k = false). *)
            exact Hj. }
          (* C: the GAP-F facts at the CtlAlloc entry. *)
          (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
          assert (Hastm : fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)
                     = fst (ISP.IB.IA.Ctrl.PA.pstep (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                        (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1))))).
          { assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                       = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)).
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          (* The initial aux is Allocating (0, 1 :: 1 :: nil). *)
          assert (Haux0 : ISP.IB.IA.pa_aux ast0 = Allocating (0, 1 :: 1 :: nil)).
          { unfold ISP.IB.IA.pa_aux. rewrite Hast0. cbn. reflexivity. }
          (* The aux at m-1: P (m-1) = false forces the done-count to 0. *)
          destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) as [n_sz | ndone] eqn:Haux_m1_eq.
          - (* Allocating (n, sz): progress at m-1 = n. P (m-1) = false forces n = 0. *)
            destruct n_sz as [n sz].
            (* n = 0 (progress at m-1 = n < 1). *)
            assert (Hn0 : n = 0).
            { assert (Hpm1f : P (m - 1) = false).
              { assert (Hm1lt : m - 1 < m). { lia. }
                exact (Hj (m - 1) Hm1lt). }
              unfold P, ISP.IB.IA.pa_is_waiting2 in Hpm1f.
              rewrite Haux_m1_eq in Hpm1f.
              cbn in Hpm1f.
              destruct n as [ | n'].
              - (* n = 0: Hpm1f : 1 <=? 0 = false (consistent). *)
                reflexivity.
              - (* n = S n': 1 <=? (S n') = true, contradicts Hpm1f. *)
                exfalso.
                cbn in Hpm1f.
                discriminate Hpm1f. }
            subst n.
            (* Reachability pins sz = [1,1] (the only reachable aux with done-count 0). *)
            assert (Hsz : sz = 1 :: 1 :: nil).
            { pose proof (ISP.IB.IA.pa_aux_reachable ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1) Haux) as Hreach.
              rewrite Haux_m1_eq in Hreach.
              unfold ISP.IB.IA.aux_reachable in Hreach.
              destruct Hreach as [Hr | Hrest].
              - (* Allocating (0, sz) = Allocating (0, [1,1]). *)
                injection Hr as Hsz'.
                exact Hsz'.
              - destruct Hrest as [Hr | Hrest2].
                + (* = Allocating (1, [1]): done-count 0 <> 1. *)
                  exfalso.
                  injection Hr as Hx.
                  discriminate Hx.
                + destruct Hrest2 as [Hr | Hr].
                  * (* = Allocating (2, []): done-count 0 <> 2. *)
                    exfalso.
                    injection Hr as Hx.
                    discriminate Hx.
                  * (* = AllocDone 2: Allocating <> AllocDone. *)
                    exfalso.
                    discriminate Hr. }
            subst sz.
            (* One-step: aux at m = Allocating (1, [1]), phase at m-1 = Done. *)
            assert (Hstep : ISP.IB.IA.pa_aux (fst (ISP.IB.IA.Ctrl.PA.pstep (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                      (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))))
                           = Allocating (1, 1 :: nil)
                       /\ fst (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) = ISP.IB.IA.Ctrl.PA.Done).
            { apply (ISP.pa_aux_w0_step_to_w1 (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                           (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))).
              - (* pa_aux (at m-1) = Allocating (0, [1,1]). *)
                exact Haux_m1_eq.
              - (* pa_is_waiting2 (fst (pstep (at m-1) (alloc at m-1))) = true. *)
                unfold P in Hpm.
                rewrite Hastm in Hpm.
                exact Hpm. }
            destruct Hstep as [Hauxm_pstep Hph_m1_done].
            (* Hauxm_w2_1 : the aux at m is Allocating (1, [1]). *)
            assert (Hauxm_w2_1 : ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)) = Allocating (1, 1 :: nil)).
            { rewrite <- Hastm in Hauxm_pstep.
              exact Hauxm_pstep. }
            (* The phase at m is CheckReady. *)
            assert (Hphase_cr : fst (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) = ISP.IB.IA.Ctrl.PA.CheckReady).
            { rewrite Hastm.
              apply (ISP.IB.IA.pa_phase_checkready_after_done (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                     (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))).
              exact Hph_m1_done. }
            eexists (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)).
            split.
            { (* cu_proto (iter step m s) = PLAlloc (fst (alloc_traj ... m)). *)
              rewrite HmS. cbn. rewrite (ISP.iter_comm _ ISP.IB.IA.step (m - 1) s).
              rewrite Hsae. rewrite Hdone_drive. cbn.
              rewrite Hproto_drive.
              (* Bridge the let form back to the fixpoint form (m-1 is not a
                 literal, so the fixpoint does not iota-reduce under
                 conversion): fold the let with [<- alloc_traj_S], then fold
                 [S (m-1)] back to [m] with [<- HmS]. *)
              rewrite <- (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)).
              rewrite <- HmS.
              reflexivity. }
            split.
            { exact Hauxm_w2_1. }
            { exact Hphase_cr. }
          - (* AllocDone ndone: progress at m-1 = ndone. P (m-1) = false forces
               ndone = 0; but AllocDone 0 is unreachable. *)
            exfalso.
            assert (Hpm1f : P (m - 1) = false).
            { assert (Hm1lt : m - 1 < m). { lia. }
              exact (Hj (m - 1) Hm1lt). }
            unfold P, ISP.IB.IA.pa_is_waiting2 in Hpm1f.
            rewrite Haux_m1_eq in Hpm1f.
            cbn in Hpm1f.
            (* Hpm1f : 1 <=? ndone = false, so ndone < 1, so ndone = 0. *)
            assert (Hn0 : ndone = 0).
            { destruct (Nat.leb_spec 1 ndone) as [Hle | Hlt].
              + (* 1 <= ndone: 1 <=? ndone = true, contradicts Hpm1f (= false). *)
                assert (Hleb : 1 <=? ndone = true). { apply Nat.leb_le. exact Hle. }
                cbn in Hleb.
                rewrite Hleb in Hpm1f.
                discriminate Hpm1f.
              + (* ndone < 1: so ndone = 0. *)
                lia. }
            subst ndone.
            apply (ISP.IB.IA.pa_aux_no_allocdone0 ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1));
              [ exact Haux | exact Haux_m1_eq ].
        + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
          subst rq_c.
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          assert (Hout_prev : exists r, ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          assert (Hout_c : ISP.IB.IA.Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold ISP.IB.IA.Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + cbn in Hstable.
              unfold ISP.IB.IA.Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (ISP.iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + exfalso.
              discriminate Hr_prev. }
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (ISP.IB.IA.Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (ISP.IB.IA.Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Hpd.
            exact Hoom0. }
          assert (Haux_loaded : ISP.IB.IA.pa_is_waiting2 (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s)
                                                              live0 ((S c') + 1))) = true).
          { unfold ISP.IB.IA.pa_is_waiting2.
            rewrite (Nat.add_1_r (S c')).
            pose proof (ISP.IB.IA.PA_PQ_S (Allocating (0, 1 :: 1 :: nil)) (ISP.IB.IA.Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold ISP.IB.IA.Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (ISP.iter_S _ f c' live0).
              rewrite (ISP.iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a1 | ].
            - cbn. reflexivity.
            - exfalso.
              apply Hoom.
              reflexivity. }
          assert (Hloaded : P ((S c') + 2) = true).
          { unfold P.
            assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
            rewrite Hcnt.
            pose proof (ISP.IB.IA.alloc_traj_from_checkready (Allocating (0, 1 :: 1 :: nil)) 1 (ISP.IB.IA.Ctrl.cu_alloc s)
                     (ISP.IB.IA.Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
            change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Htraj.
            assert (Htraj_goal : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S ((S c') + 1))
                               = ISP.IB.IA.Ctrl.PA.PQ (ISP.IB.IA.Ctrl.PA.Rq.step (Allocating (0, 1 :: 1 :: nil))) (ISP.IB.IA.Ctrl.cu_alloc s) live0 ((S c') + 1)).
            { rewrite Hast0. exact Htraj. }
            rewrite Htraj_goal.
            exact Haux_loaded. }
          pose proof (ISP.IG.first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 ->
                        ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j)) = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            assert (HPj : P j = false). { exact (Hj j Hjlt). }
            unfold P, ISP.IB.IA.pa_is_waiting2 in HPj.
            unfold ISP.IB.IA.pa_is_allocdone.
            destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j))) as [n_sz | ndone] eqn:Haux_eq.
            - (* Allocating: pa_is_allocdone = false. *)
              cbn. reflexivity.
            - (* AllocDone n: progress = n. From HPj, progress < 1, so n = 0.
                 But the aux cannot be AllocDone 0 (size list starts at [1]). *)
              cbn in HPj.
              destruct (Nat.leb_spec 1 ndone) as [Hle | Hlt].
              + (* 1 <= ndone: 1 <=? ndone = true, contradicts HPj (= false). *)
                assert (Hleb : 1 <=? ndone = true). { apply Nat.leb_le. exact Hle. }
                cbn in Hleb.
                rewrite Hleb in HPj.
                discriminate HPj.
              + (* ndone < 1: so ndone = 0. *)
                assert (Hn0 : ndone = 0). { lia. }
                subst ndone.
                exfalso.
                apply (ISP.IB.IA.pa_aux_no_allocdone0 ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j).
                * exact Haux.
                * exact Haux_eq. }
          pose proof (ISP.alloc1_stay_when_waiting1 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := ISP.IB.IA.Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1) + 3) with (CB + 3).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 2 <= CB + 3).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          assert (HmS : m = S (m - 1)). { lia. }
          pose proof (ISP.IB.alloc_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          assert (Hproto_drive : ISP.IB.IA.Ctrl.cu_proto (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s))
                         = ISP.IB.IA.Ctrl.PLAlloc (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                         = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          assert (Hdone_drive : ISP.IB.IA.Ctrl.ctl_alloc_done (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = false).
          { unfold ISP.IB.IA.Ctrl.ctl_alloc_done, ISP.IB.IA.Ctrl.alloc_aux.
            rewrite Hproto_drive.
            cbn.
            (* Normalize the match scrutinee to [pa_aux] so the destruct below
               matches both the goal and the progress fact. *)
            change (snd (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)))) with (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))).
            destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) as [n_sz | ndone] eqn:Haux_eq.
            - (* Allocating: ctl_alloc_done = false. *)
              reflexivity.
            - (* AllocDone ndone: progress at m = 1, so ndone = 1, but AllocDone 1
                 is unreachable (only AllocDone 2 is reachable). Contradiction. *)
              exfalso.
              (* progress at m = 1 (the 0 -> 1 transition at the first Done). *)
              assert (Hprog1 : ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) = 1).
              {
                (* Lower bound: progress at m >= 1 (Hpm). *)
                assert (Hlo : 1 <= ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)))).
                { unfold P in Hpm. unfold ISP.IB.IA.pa_is_waiting2 in Hpm. cbn in Hpm.
                  destruct (Nat.leb_spec 1 (ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))))) as [Hle | Hlt];
                    [ exact Hle
                    | exfalso; destruct (ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)))) as [ | n']; [ cbn in Hpm; discriminate Hpm | lia ] ]. }
                (* Upper bound: progress at m <= progress at m-1 + 1 = 1. *)
                assert (Hhi : ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) <= 1).
                {
                  assert (Hm1lt : m - 1 < m). { lia. }
                  assert (Hpm1f : P (m - 1) = false). { exact (Hj (m - 1) Hm1lt). }
                  unfold P in Hpm1f. unfold ISP.IB.IA.pa_is_waiting2 in Hpm1f. cbn in Hpm1f.
                  assert (Hpm1_0 : ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) = 0).
                  { destruct (ISP.IB.IA.Ctrl.PA.Rq.progress (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1))))) as [ | n'] eqn:Hprog.
                    - subst. reflexivity.
                    - exfalso.
                      change (1 <=? (S n') = false) in Hpm1f.
                      cbn in Hpm1f.
                      discriminate Hpm1f. }
                  pose proof (ISP.IB.IA.pa_aux_progress_step_bound (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                          (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) as Hbound.
                  assert (Hrec : fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)
                             = fst (ISP.IB.IA.Ctrl.PA.pstep (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1))))).
                  { assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                               = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
                    { f_equal. exact HmS. }
                    rewrite Htraj_m.
                    rewrite (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)).
                    repeat (rewrite let_pair_eq).
                    cbn.
                    reflexivity. }
                  rewrite <- Hrec in Hbound.
                  rewrite Hpm1_0 in Hbound.
                  lia. }
                lia. }
              (* So ndone = 1 (progress at m = ndone). *)
              assert (Hnd1 : ndone = 1).
              { rewrite Haux_eq in Hprog1. cbn in Hprog1. exact Hprog1. }
              (* But the reachable AllocDone is AllocDone 2, not AllocDone 1. *)
              pose proof (ISP.IB.IA.pa_aux_reachable ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m Haux) as Hreach.
              unfold ISP.IB.IA.aux_reachable in Hreach.
              subst ndone.
              rewrite Haux_eq in Hreach.
              cbn in Hreach.
              destruct Hreach as [Hr | Hrest];
                [ discriminate Hr
                | destruct Hrest as [Hr | Hrest2];
                  [ discriminate Hr
                  | destruct Hrest2 as [Hr | Hr];
                    [ discriminate Hr
                    | injection Hr as Hx; lia ] ] ]. }
          assert (Hph : ISP.IB.IA.Ctrl.cu_ctl (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = CtlAlloc).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (ISP.IB.step_alloc_eval (iter ISP.IB.IA.step (m - 1) s) Hph) as Hsae.
          split.
          { (* B: cu_ctl (iter step m s) = CtlAlloc. The CtlAlloc [else] branch of
               [cu_step] returns the driven state [st'], so the goal reduces to
               [cu_ctl (cu_drive (iter step (m-1) s)) = CtlAlloc] (= [Hph]). *)
            rewrite HmS.
            cbn.
            rewrite (ISP.iter_comm _ ISP.IB.IA.step (m - 1) s).
            rewrite Hsae.
            rewrite Hdone_drive.
            cbn.
            exact Hph. }
          split.
          { (* B': ENTRY fact (n is the first step reaching CtlAlloc). *)
            intros k Hk. apply Hstay. lia. }
          split.
          { (* Minimality: the done count is 0 for all k < m (P k = false). *)
            exact Hj. }
          (* C: the GAP-F facts at the CtlAlloc entry. *)
          (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
          assert (Hastm : fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)
                     = fst (ISP.IB.IA.Ctrl.PA.pstep (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                        (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1))))).
          { assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                       = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)).
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          (* The initial aux is Allocating (0, 1 :: 1 :: nil). *)
          assert (Haux0 : ISP.IB.IA.pa_aux ast0 = Allocating (0, 1 :: 1 :: nil)).
          { unfold ISP.IB.IA.pa_aux. rewrite Hast0. cbn. reflexivity. }
          (* The aux at m-1: P (m-1) = false forces the done-count to 0. *)
          destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) as [n_sz | ndone] eqn:Haux_m1_eq.
          - (* Allocating (n, sz): progress at m-1 = n. P (m-1) = false forces n = 0. *)
            destruct n_sz as [n sz].
            (* n = 0 (progress at m-1 = n < 1). *)
            assert (Hn0 : n = 0).
            { assert (Hpm1f : P (m - 1) = false).
              { assert (Hm1lt : m - 1 < m). { lia. }
                exact (Hj (m - 1) Hm1lt). }
              unfold P, ISP.IB.IA.pa_is_waiting2 in Hpm1f.
              rewrite Haux_m1_eq in Hpm1f.
              cbn in Hpm1f.
              destruct n as [ | n'].
              - (* n = 0: Hpm1f : 1 <=? 0 = false (consistent). *)
                reflexivity.
              - (* n = S n': 1 <=? (S n') = true, contradicts Hpm1f. *)
                exfalso.
                cbn in Hpm1f.
                discriminate Hpm1f. }
            subst n.
            (* Reachability pins sz = [1,1] (the only reachable aux with done-count 0). *)
            assert (Hsz : sz = 1 :: 1 :: nil).
            { pose proof (ISP.IB.IA.pa_aux_reachable ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1) Haux) as Hreach.
              rewrite Haux_m1_eq in Hreach.
              unfold ISP.IB.IA.aux_reachable in Hreach.
              destruct Hreach as [Hr | Hrest].
              - (* Allocating (0, sz) = Allocating (0, [1,1]). *)
                injection Hr as Hsz'.
                exact Hsz'.
              - destruct Hrest as [Hr | Hrest2].
                + (* = Allocating (1, [1]): done-count 0 <> 1. *)
                  exfalso.
                  injection Hr as Hx.
                  discriminate Hx.
                + destruct Hrest2 as [Hr | Hr].
                  * (* = Allocating (2, []): done-count 0 <> 2. *)
                    exfalso.
                    injection Hr as Hx.
                    discriminate Hx.
                  * (* = AllocDone 2: Allocating <> AllocDone. *)
                    exfalso.
                    discriminate Hr. }
            subst sz.
            (* One-step: aux at m = Allocating (1, [1]), phase at m-1 = Done. *)
            assert (Hstep : ISP.IB.IA.pa_aux (fst (ISP.IB.IA.Ctrl.PA.pstep (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                      (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))))
                           = Allocating (1, 1 :: nil)
                       /\ fst (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))) = ISP.IB.IA.Ctrl.PA.Done).
            { apply (ISP.pa_aux_w0_step_to_w1 (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                           (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))).
              - (* pa_aux (at m-1) = Allocating (0, [1,1]). *)
                exact Haux_m1_eq.
              - (* pa_is_waiting2 (fst (pstep (at m-1) (alloc at m-1))) = true. *)
                unfold P in Hpm.
                rewrite Hastm in Hpm.
                exact Hpm. }
            destruct Hstep as [Hauxm_pstep Hph_m1_done].
            (* Hauxm_w2_1 : the aux at m is Allocating (1, [1]). *)
            assert (Hauxm_w2_1 : ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)) = Allocating (1, 1 :: nil)).
            { rewrite <- Hastm in Hauxm_pstep.
              exact Hauxm_pstep. }
            (* The phase at m is CheckReady. *)
            assert (Hphase_cr : fst (fst (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) = ISP.IB.IA.Ctrl.PA.CheckReady).
            { rewrite Hastm.
              apply (ISP.IB.IA.pa_phase_checkready_after_done (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))
                                                     (snd (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)))).
              exact Hph_m1_done. }
            eexists (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m)).
            split.
            { (* cu_proto (iter step m s) = PLAlloc (fst (alloc_traj ... m)). *)
              rewrite HmS. cbn. rewrite (ISP.iter_comm _ ISP.IB.IA.step (m - 1) s).
              rewrite Hsae. rewrite Hdone_drive. cbn.
              rewrite Hproto_drive.
              (* Bridge the let form back to the fixpoint form (m-1 is not a
                 literal, so the fixpoint does not iota-reduce under
                 conversion): fold the let with [<- alloc_traj_S], then fold
                 [S (m-1)] back to [m] with [<- HmS]. *)
              rewrite <- (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)).
              rewrite <- HmS.
              reflexivity. }
            split.
            { exact Hauxm_w2_1. }
            { exact Hphase_cr. }
          - (* AllocDone ndone: progress at m-1 = ndone. P (m-1) = false forces
               ndone = 0; but AllocDone 0 is unreachable. *)
            exfalso.
            assert (Hpm1f : P (m - 1) = false).
            { assert (Hm1lt : m - 1 < m). { lia. }
              exact (Hj (m - 1) Hm1lt). }
            unfold P, ISP.IB.IA.pa_is_waiting2 in Hpm1f.
            rewrite Haux_m1_eq in Hpm1f.
            cbn in Hpm1f.
            (* Hpm1f : 1 <=? ndone = false, so ndone < 1, so ndone = 0. *)
            assert (Hn0 : ndone = 0).
            { destruct (Nat.leb_spec 1 ndone) as [Hle | Hlt].
              + (* 1 <= ndone: 1 <=? ndone = true, contradicts Hpm1f (= false). *)
                assert (Hleb : 1 <=? ndone = true). { apply Nat.leb_le. exact Hle. }
                cbn in Hleb.
                rewrite Hleb in Hpm1f.
                discriminate Hpm1f.
              + (* ndone < 1: so ndone = 0. *)
                lia. }
            subst ndone.
            apply (ISP.IB.IA.pa_aux_no_allocdone0 ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1));
              [ exact Haux | exact Haux_m1_eq ].
        + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (ISP.IB.IA.Ctrl.PA.Rq.req rq_c));
          cbn in Hdone; exfalso; apply Hdone.
    Qed.

    (** [alloc2_progress]: from a well-configured [CtlAlloc] entry state whose
        proto is the carried alloc protocol [ast0] (aux [Allocating (1, 1 :: nil)],
        phase [CheckReady]), the composite machine reaches [CtlReduce] within
        [PA.Rp.cycle_bound (PA.Rp.step (cu_alloc s) None) (Some 1) + 3] steps.
        Clone of [free2_progress] (GAP F: the carried proto's alloc0 is frozen
        at the previous phase's entry while [cu_alloc s] has advanced) for the
        Alloc protocol, with the OOM guard: the alloc response must be [AOk]
        (not [AOom]) for the aux to advance to [Ready], established via
        [alloc_out_correct_on_traj] + [idle_preserves_alloc] + the CtlAlloc
        [a1ok] conjunct. *)
    Lemma alloc2_progress (s : ISP.IB.IA.t) (ast0 : ISP.IB.IA.Ctrl.PA.state) (a1 : nat) :
      ISP.IB.IA.well_configured s ->
      ISP.IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
      ISP.IB.IA.Ctrl.cu_proto s = ISP.IB.IA.Ctrl.PLAlloc ast0 ->
      ISP.IB.IA.pa_aux ast0 = Allocating (1, 1 :: nil) ->
      fst (fst ast0) = ISP.IB.IA.Ctrl.PA.CheckReady ->
      exists n,
        n <= ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1) + 4
        /\ ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step n s) = CtlReduce
        /\ (forall k, k < n -> ISP.IB.IA.Ctrl.cu_ctl (iter ISP.IB.IA.step k s) = CtlAlloc)
        /\ (forall k, k < n ->
             ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) k)) = false).
    Proof.
      intros Hwc Hctl Hproto Haux0 Hphase.
      (* Extract the quiescence facts from well_configured (CtlAlloc case: 6 conjuncts). *)
      unfold ISP.IB.IA.well_configured, Core.well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hidle [Hidle2 [Hidle_free [Hred_busy [Hbusy [Hpd [Ha2ok [Ha1ok [Hred_done [Hpf1 _]]]]]]]]]].
      (* The alloc request. *)
      assert (Hreq : ISP.IB.IA.Ctrl.PA.Rq.req (Allocating (1, 1 :: nil)) = Some 1).
      { cbn. reflexivity. }
      (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
      pose proof (ISP.IB.IA.Ctrl.PA.pprogress (Allocating (1, 1 :: nil)) (snd ast0)
                 (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) 1 Hreq Hidle2) as Hprog.
      destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      set (P := fun j : nat => ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) j))).
      (* P 0 = false: the aux is Allocating (1, [1]) at step 0 (not AllocDone). *)
      assert (H0 : P 0 = false).
      { unfold P.
        assert (Hbase : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) 0 = (ast0, ISP.IB.IA.Ctrl.cu_alloc s)).
        { reflexivity. }
        rewrite Hbase.
        assert (Hfst : fst (ast0, ISP.IB.IA.Ctrl.cu_alloc s) = ast0).
        { reflexivity. }
        rewrite Hfst.
        unfold ISP.IB.IA.pa_is_allocdone.
        rewrite Haux0.
        cbn.
        reflexivity. }
      (* Monotonicity: the aux, once AllocDone, stays AllocDone along alloc_traj. *)
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        unfold P.
        rewrite (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) k).
        repeat (rewrite let_pair_eq).
        cbn.
        apply ISP.IB.IA.pa_is_allocdone_mono.
        exact Hpk. }
      (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
      destruct c as [| c'].
      * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
        cbn in Hdone.
        exfalso.
        apply Hdone.
      * (* c = S c'. *)
        set (live0 := ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None).
        set (f := fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some 1)).
        change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Hdone.
        set (live_c := iter f (S c') live0).
        pose proof (ISP.IB.IA.PA_PQ_S (Allocating (1, 1 :: nil)) (snd ast0) live0 c') as Hexp.
        unfold ISP.IB.IA.Ctrl.PA.is_done_at in Hdone.
        rewrite Hexp in Hdone.
        repeat (rewrite let_pair_eq in Hdone).
        destruct (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 c')
          as [state_c' live_prev] eqn:Hdestr.
        destruct state_c' as [ph_rq alloc_c].
        destruct ph_rq as [ph rq_c].
        (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
        assert (Hlive : live_prev = iter f c' live0).
        { assert (Hsub' : S c' - 1 = c').
          { cbn. rewrite Nat.sub_0_r. reflexivity. }
          rewrite Hsub' in Hconn.
          change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Hconn.
          assert (Hsnd : snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 c') = live_prev).
          { rewrite Hdestr. simpl. reflexivity. }
          rewrite Hsnd in Hconn.
          exact Hconn. }
        (* G5 fix: the aux at PQ c' is the initial aux (no Done before c'). *)
        assert (Hprem : forall c'', c'' < c' -> ~ ISP.IB.IA.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) (snd ast0) live0 c'').
        { intros c'' Hlt.
          apply Hfirst.
          lia. }
         assert (Hstep_id : ISP.IB.IA.Ctrl.PA.Rq.step (Allocating (1, 1 :: nil)) = Allocating (1, 1 :: nil)).
         { cbn. reflexivity. }
         pose proof (ISP.IB.IA.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) (snd ast0) live0 c' Hstep_id Hprem) as Haux_init.
        assert (Hrq_c : rq_c = snd (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 c')))).
        { rewrite Hdestr. cbn. reflexivity. }
        rewrite <- Hrq_c in Haux_init.
        (* Haux_init : rq_c = Allocating (1, 1 :: nil). *)
        destruct ph as [ | | | ].
        + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          exfalso.
          assert (Hcr : match (if (match ISP.IB.IA.Ctrl.PA.Rq.req rq_c with Some _ => true | None => false end && negb (ISP.IB.IA.Ctrl.PA.Rp.in_flight live_prev)) then ISP.IB.IA.Ctrl.PA.Request else ISP.IB.IA.Ctrl.PA.CheckReady) with ISP.IB.IA.Ctrl.PA.Done => True | _ => False end = False).
          { destruct (ISP.IB.IA.Ctrl.PA.Rq.req rq_c).
            - destruct (ISP.IB.IA.Ctrl.PA.Rp.in_flight live_prev).
              + cbn. reflexivity.
              + cbn. reflexivity.
            - cbn. reflexivity. }
          rewrite Hcr in Hdone. apply Hdone.
        + (* Request: pstep goes to Done iff the response is available. *)
          subst rq_c.
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          (* Hout_prev: the response is available at step c'. *)
          assert (Hout_prev : exists r, ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          (* C: response available at step S c' (by stability from c'). *)
          assert (Hout_c : ISP.IB.IA.Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold ISP.IB.IA.Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + (* Some r: the response is available at c'; by stability it is at S c'. *)
              cbn in Hstable.
              unfold ISP.IB.IA.Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (ISP.iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + (* None: contradicts Hr_prev (the response is Some r_prev at c'). *)
              exfalso.
              discriminate Hr_prev. }
          (* OOM GUARD: the response is AOk (not AOom). Use alloc_out_correct_on_traj
             + idle_preserves_alloc + the CtlAlloc a1ok conjunct. *)
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (ISP.IB.IA.Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (ISP.IB.IA.Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Hpd.
            exact Hoom0. }
          (* F: aux ready at PQ (c+1). The aux at PQ … c is Allocating (1, 1 :: nil),
             so the Done->CheckReady pstep consumes AOk and sets the aux to
             Ready. (The OOM guard Hoom ensures the response is AOk, not AOom.) *)
          (* F: aux at PQ (c+1) is Allocating (2, []) (both agents allocated,
             sizes exhausted) after the Done->CheckReady consume of AOk. *)
          assert (Haux_c1 : ISP.IB.IA.pa_aux (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0)
                                                      live0 ((S c') + 1))) = Allocating (2, nil)).
          { rewrite (Nat.add_1_r (S c')).
            pose proof (ISP.IB.IA.PA_PQ_S (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold ISP.IB.IA.Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (ISP.iter_S _ f c' live0).
              rewrite (ISP.iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a2 | ].
            - (* r_prev = AOk a2: consume (1, [1]) (AOk a2) = Allocating (2, []). *)
              cbn. reflexivity.
            - (* r_prev = AOom: contradicts Hoom. *)
              exfalso.
              apply Hoom.
              reflexivity. }
          (* The phase at PQ (c+1) is CheckReady (the Done->CheckReady transition;
             PQ c is the first Done, so PQ (S c') has phase Done by Hdone). *)
          assert (Hph_c1 : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0)
                                                    live0 ((S c') + 1)))) = ISP.IB.IA.Ctrl.PA.CheckReady).
          { rewrite (Nat.add_1_r (S c')).
            pose proof (ISP.IB.IA.PA_PQ_S (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            apply (ISP.IB.IA.pa_phase_checkready_after_done
                    (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')))
                    (snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')))).
            { rewrite Hexp.
              repeat (rewrite let_pair_eq).
              unfold ISP.IB.IA.Ctrl.PA.pstep.
              cbn.
              cbn.
              destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1)) as [r | ] eqn:Hout.
              - cbn. reflexivity.
              - exfalso. cbn in Hdone. exact Hdone. } }
          (* G: aux at PQ (c+2) is AllocDone (the CheckReady->Request finalize of
             Allocating (2, [])). *)
          assert (Haux_loaded : ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0)
                                                                 live0 ((S c') + 2))) = true).
          { simpl.
            repeat (rewrite let_pair_eq).
            assert (Heq : c' + 2 = (S c') + 1). { lia. }
            rewrite Heq.
            apply (ISP.pa_aux_checkready_allocating2_step_to_done
                     (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 ((S c') + 1)))
                     (snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 ((S c') + 1)))).
            - exact Hph_c1.
            - exact Haux_c1. }
          (* H: P (c+3) = true. *)
          assert (Hloaded : P ((S c') + 3) = true).
          { unfold P.
            assert (Hcnt : (S c') + 3 = S ((S c') + 2)). { lia. }
            rewrite Hcnt.
            (* Decompose ast0 into components, then rewrite phase + aux. *)
            assert (Hdecomp : ast0 = (fst (fst ast0), snd (fst ast0), snd ast0)).
            { destruct ast0 as [ph_rq a0].
              destruct ph_rq as [ph rq].
              reflexivity. }
            rewrite Hdecomp.
            rewrite Hphase.
            change (snd (fst ast0)) with (ISP.IB.IA.pa_aux ast0).
            rewrite Haux0.
            pose proof (ISP.IB.IA.alloc_traj_from_checkready (Allocating (1, 1 :: nil)) 1 (snd ast0)
                     (ISP.IB.IA.Ctrl.cu_alloc s) ((S c') + 2) Hreq Hidle) as Htraj.
             rewrite Hstep_id in Htraj.
            change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Htraj.
            rewrite <- Htraj in Haux_loaded.
            exact Haux_loaded. }
          (* Tail: first_true, alloc2_stay_when_waiting2, step_alloc_eval, bound. *)
          pose proof (ISP.IG.first_true P ((S c') + 3) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 -> P j = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            exact (Hj j Hjlt). }
          pose proof (ISP.alloc2_stay_when_waiting2 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := ISP.IB.IA.Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1) + 4) with (CB + 4).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 3 <= CB + 4).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          split.
          (* cu_ctl (iter step m s) = CtlReduce. *)
          assert (HmS : m = S (m - 1)). { lia. }
          (* Bridge: proto + allocator at step m-1 match the trajectory. *)
          pose proof (ISP.IB.alloc_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          (* cu_drive advances the proto by one pstep (CtlAlloc branch). *)
          assert (Hproto_drive : ISP.IB.IA.Ctrl.cu_proto (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s))
                         = ISP.IB.IA.Ctrl.PLAlloc (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                         = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          (* ctl_alloc_done (cu_drive (iter step (m-1) s)) = true. *)
          assert (Hdone_drive : ISP.IB.IA.Ctrl.ctl_alloc_done (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = true).
          { unfold ISP.IB.IA.Ctrl.ctl_alloc_done, ISP.IB.IA.Ctrl.alloc_aux.
            rewrite Hproto_drive.
            unfold P in Hpm.
            destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) as [n_sz | ndone] eqn:Haux_eq.
            + (* Allocating: pa_is_allocdone = false. Contradicts Hpm. *)
              unfold ISP.IB.IA.pa_is_allocdone in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + (* AllocDone: pa_is_allocdone = true. *)
              unfold ISP.IB.IA.pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity. }
          (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlAlloc. *)
          assert (Hph : ISP.IB.IA.Ctrl.cu_ctl (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = CtlAlloc).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (ISP.IB.step_alloc_eval (iter ISP.IB.IA.step (m - 1) s) Hph) as Hsae.
          rewrite HmS.
          cbn.
          rewrite (ISP.iter_comm _ ISP.IB.IA.step (m - 1) s).
          rewrite Hsae.
          rewrite Hdone_drive.
          cbn.
          reflexivity.
          split.
          (* stay: forall k, k < m -> cu_ctl (iter step k s) = CtlAlloc. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Hstay k Hkle).
          (* first-ready: forall k, k < m -> pa_is_allocdone (fst (alloc_traj ast0 A0 k)) = false. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Haux_false k Hkle).
        + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
          subst rq_c.
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          assert (Hout_prev : exists r, ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          assert (Hout_c : ISP.IB.IA.Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold ISP.IB.IA.Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + cbn in Hstable.
              unfold ISP.IB.IA.Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (ISP.iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + exfalso.
              discriminate Hr_prev. }
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (ISP.IB.IA.Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => ISP.IB.IA.Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (ISP.IB.IA.Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (ISP.IB.IA.Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Hpd.
            exact Hoom0. }
          (* F: aux at PQ (c+1) is Allocating (2, []) (both agents allocated,
             sizes exhausted) after the Done->CheckReady consume of AOk. *)
          assert (Haux_c1 : ISP.IB.IA.pa_aux (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0)
                                                      live0 ((S c') + 1))) = Allocating (2, nil)).
          { rewrite (Nat.add_1_r (S c')).
            pose proof (ISP.IB.IA.PA_PQ_S (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold ISP.IB.IA.Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (ISP.IB.IA.Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (ISP.iter_S _ f c' live0).
              rewrite (ISP.iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a2 | ].
            - (* r_prev = AOk a2: consume (1, [1]) (AOk a2) = Allocating (2, []). *)
              cbn. reflexivity.
            - (* r_prev = AOom: contradicts Hoom. *)
              exfalso.
              apply Hoom.
              reflexivity. }
          (* The phase at PQ (c+1) is CheckReady (the Done->CheckReady transition;
             PQ c is the first Done, so PQ (S c') has phase Done by Hdone). *)
          assert (Hph_c1 : fst (fst (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0)
                                                    live0 ((S c') + 1)))) = ISP.IB.IA.Ctrl.PA.CheckReady).
          { rewrite (Nat.add_1_r (S c')).
            pose proof (ISP.IB.IA.PA_PQ_S (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            apply (ISP.IB.IA.pa_phase_checkready_after_done
                    (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')))
                    (snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 (S c')))).
            { rewrite Hexp.
              repeat (rewrite let_pair_eq).
              unfold ISP.IB.IA.Ctrl.PA.pstep.
              cbn.
              cbn.
              destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (Some 1)) as [r | ] eqn:Hout.
              - cbn. reflexivity.
              - exfalso. cbn in Hdone. exact Hdone. } }
          (* G: aux at PQ (c+2) is AllocDone (the CheckReady->Request finalize of
             Allocating (2, [])). *)
          assert (Haux_loaded : ISP.IB.IA.pa_is_allocdone (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0)
                                                                 live0 ((S c') + 2))) = true).
          { simpl.
            repeat (rewrite let_pair_eq).
            assert (Heq : c' + 2 = (S c') + 1). { lia. }
            rewrite Heq.
            apply (ISP.pa_aux_checkready_allocating2_step_to_done
                     (fst (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 ((S c') + 1)))
                     (snd (ISP.IB.IA.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) (snd ast0) live0 ((S c') + 1)))).
            - exact Hph_c1.
            - exact Haux_c1. }
          (* H: P (c+3) = true. *)
          assert (Hloaded : P ((S c') + 3) = true).
          { unfold P.
            assert (Hcnt : (S c') + 3 = S ((S c') + 2)). { lia. }
            rewrite Hcnt.
            (* Decompose ast0 into components, then rewrite phase + aux. *)
            assert (Hdecomp : ast0 = (fst (fst ast0), snd (fst ast0), snd ast0)).
            { destruct ast0 as [ph_rq a0].
              destruct ph_rq as [ph rq].
              reflexivity. }
            rewrite Hdecomp.
            rewrite Hphase.
            change (snd (fst ast0)) with (ISP.IB.IA.pa_aux ast0).
            rewrite Haux0.
            pose proof (ISP.IB.IA.alloc_traj_from_checkready (Allocating (1, 1 :: nil)) 1 (snd ast0)
                     (ISP.IB.IA.Ctrl.cu_alloc s) ((S c') + 2) Hreq Hidle) as Htraj.
             rewrite Hstep_id in Htraj.
            change (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) with live0 in Htraj.
            rewrite <- Htraj in Haux_loaded.
            exact Haux_loaded. }
          (* Tail: first_true, alloc2_stay_when_waiting2, step_alloc_eval, bound. *)
          pose proof (ISP.IG.first_true P ((S c') + 3) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 -> P j = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            exact (Hj j Hjlt). }
          pose proof (ISP.alloc2_stay_when_waiting2 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := ISP.IB.IA.Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1) + 4) with (CB + 4).
          change (ISP.IB.IA.Ctrl.PA.Rp.cycle_bound (ISP.IB.IA.Ctrl.PA.Rp.step (ISP.IB.IA.Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 3 <= CB + 4).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          split.
          assert (HmS : m = S (m - 1)). { lia. }
          pose proof (ISP.IB.alloc_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          assert (Hproto_drive : ISP.IB.IA.Ctrl.cu_proto (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s))
                         = ISP.IB.IA.Ctrl.PLAlloc (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (ISP.IB.IA.alloc_traj_S ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m
                         = ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          assert (Hdone_drive : ISP.IB.IA.Ctrl.ctl_alloc_done (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = true).
          { unfold ISP.IB.IA.Ctrl.ctl_alloc_done, ISP.IB.IA.Ctrl.alloc_aux.
            rewrite Hproto_drive.
            unfold P in Hpm.
            destruct (ISP.IB.IA.pa_aux (fst (ISP.IB.IA.alloc_traj ast0 (ISP.IB.IA.Ctrl.cu_alloc s) m))) as [n_sz | ndone] eqn:Haux_eq.
            + (* Allocating: pa_is_allocdone = false. Contradicts Hpm. *)
              unfold ISP.IB.IA.pa_is_allocdone in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + (* AllocDone: pa_is_allocdone = true. *)
              unfold ISP.IB.IA.pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity. }
          assert (Hph : ISP.IB.IA.Ctrl.cu_ctl (ISP.IB.IA.Ctrl.cu_drive (iter ISP.IB.IA.step (m - 1) s)) = CtlAlloc).
          { unfold ISP.IB.IA.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (ISP.IB.step_alloc_eval (iter ISP.IB.IA.step (m - 1) s) Hph) as Hsae.
          rewrite HmS.
          cbn.
          rewrite (ISP.iter_comm _ ISP.IB.IA.step (m - 1) s).
          rewrite Hsae.
          rewrite Hdone_drive.
          cbn.
          reflexivity.
          split.
          (* stay: forall k, k < m -> cu_ctl (iter step k s) = CtlAlloc. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Hstay k Hkle).
          (* first-ready: forall k, k < m -> pa_is_allocdone (fst (alloc_traj ast0 A0 k)) = false. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Haux_false k Hkle).
        + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
          unfold ISP.IB.IA.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          destruct (ISP.IB.IA.Ctrl.PA.Rp.out live_prev (ISP.IB.IA.Ctrl.PA.Rq.req rq_c));
          cbn in Hdone; exfalso; apply Hdone.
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
     induction k as [| k' IH].
     - (* k = 0: the controller is in CtlFree1 at step 0. *)
       intros j Hj.
       assert (Hj0 : j = 0). { lia. }
       subst j.
       assumption.
     - (* k = S k'. *)
       assert (Hauxk : forall j, j <= k' ->
                       IB.IF.pf_is_pending2 (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) j)) = false).
       { intros jj Hjj. apply Haux. lia. }
       intros j Hj.
       assert (Hj' : j <= k' \/ j = S k'). { lia. }
       destruct Hj' as [Hjle | HjS].
       + (* j <= k': use the IH. *)
         exact (IH Hauxk j Hjle).
       + (* j = S k': the controller is in CtlFree1 at step k' and does not
            advance (the aux is FreePending at step S k'). *)
         subst j.
         assert (Hstayk : IB.IF.Ctrl.cu_ctl (iter IB.IF.step k' s) = CtlFree1).
         { exact (IH Hauxk k' (le_n k')). }
         pose proof (IB.free1_bridge s frst k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
           as Hbridge.
         repeat (rewrite let_pair_eq in Hbridge).
         cbn in Hbridge.
         destruct Hbridge as [Hproto' Halloc'].
         assert (Hpr : IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive (iter IB.IF.step k' s))
                    = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S k')))).
         { unfold IB.IF.Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           rewrite Halloc'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (Hnotdone : IB.IF.Ctrl.ctl_free1_done (IB.IF.Ctrl.cu_drive (iter IB.IF.step k' s)) = false).
         { unfold IB.IF.Ctrl.ctl_free1_done, IB.IF.Ctrl.free_aux.
           rewrite Hpr.
           cbn.
           assert (HauxS : IB.IF.pf_is_pending2 (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S k'))) = false).
           { apply Haux. lia. }
           unfold IB.IF.pf_is_pending2, IB.IF.pf_aux in HauxS.
           exact HauxS. }
         assert (Hph : IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive (iter IB.IF.step k' s)) = CtlFree1).
         { unfold IB.IF.Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         rewrite (ISP.iter_S _ IB.IF.step k' s).
         rewrite (ISP.iter_comm _ IB.IF.step k' s).
         rewrite (IB.step_free1_eval (iter IB.IF.step k' s) Hph).
         rewrite Hnotdone.
         cbn.
         exact Hph.
   Qed.

   (** [free2_stay_while_not_freed]: while the second free protocol's aux has not
       yet reached [Freed] (progress >= 2), the controller stays in [CtlFree2].
       Clone of [free1_stay_when_pending] with [pf_is_freed] / [free2_bridge] /
       [step_free2_eval] / [ctl_free2_done]. *)
   Lemma free2_stay_when_pending (s : IB.IF.t) (frst : IB.IF.Ctrl.PF.state) (k : nat) :
     IB.IF.Ctrl.cu_ctl s = CtlFree2 ->
     IB.IF.Ctrl.cu_proto s = IB.IF.Ctrl.PLFree frst ->
     (forall j, j <= k -> IB.IF.pf_is_freed (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) j)) = false) ->
     (forall j, j <= k -> IB.IF.Ctrl.cu_ctl (iter IB.IF.step j s) = CtlFree2).
   Proof.
     intros Hctl Hproto Haux.
     induction k as [| k' IH].
     - (* k = 0: the controller is in CtlFree2 at step 0. *)
       intros j Hj.
       assert (Hj0 : j = 0). { lia. }
       subst j.
       assumption.
     - (* k = S k'. *)
       assert (Hauxk : forall j, j <= k' ->
                       IB.IF.pf_is_freed (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) j)) = false).
       { intros jj Hjj. apply Haux. lia. }
       intros j Hj.
       assert (Hj' : j <= k' \/ j = S k'). { lia. }
       destruct Hj' as [Hjle | HjS].
       + (* j <= k': use the IH. *)
         exact (IH Hauxk j Hjle).
       + (* j = S k': the controller is in CtlFree2 at step k' and does not
            advance (the aux is not Freed at step S k'). *)
         subst j.
         assert (Hstayk : IB.IF.Ctrl.cu_ctl (iter IB.IF.step k' s) = CtlFree2).
         { exact (IH Hauxk k' (le_n k')). }
         pose proof (IB.free2_bridge s frst k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
           as Hbridge.
         repeat (rewrite let_pair_eq in Hbridge).
         cbn in Hbridge.
         destruct Hbridge as [Hproto' Halloc'].
         assert (Hpr : IB.IF.Ctrl.cu_proto (IB.IF.Ctrl.cu_drive (iter IB.IF.step k' s))
                    = IB.IF.Ctrl.PLFree (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S k')))).
         { unfold IB.IF.Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           rewrite Halloc'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (Hnotdone : IB.IF.Ctrl.ctl_free2_done (IB.IF.Ctrl.cu_drive (iter IB.IF.step k' s)) = false).
         { unfold IB.IF.Ctrl.ctl_free2_done, IB.IF.Ctrl.free_aux.
           rewrite Hpr.
           cbn.
           assert (HauxS : IB.IF.pf_is_freed (fst (IB.IF.free_traj frst (IB.IF.Ctrl.cu_alloc s) (S k'))) = false).
           { apply Haux. lia. }
           unfold IB.IF.pf_is_freed, IB.IF.pf_aux in HauxS.
           exact HauxS. }
         assert (Hph : IB.IF.Ctrl.cu_ctl (IB.IF.Ctrl.cu_drive (iter IB.IF.step k' s)) = CtlFree2).
         { unfold IB.IF.Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         rewrite (ISP.iter_S _ IB.IF.step k' s).
         rewrite (ISP.iter_comm _ IB.IF.step k' s).
         rewrite (IB.step_free2_eval (iter IB.IF.step k' s) Hph).
         rewrite Hnotdone.
         cbn.
         exact Hph.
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
             /\ fst (fst frst0') = IB.IF.Ctrl.PF.CheckReady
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
         assert (Hcr : match (if (match IB.IF.Ctrl.PF.Rq.req rq_c with Some _ => true | None => false end && negb (IB.IF.Ctrl.PF.Rp.in_flight live_prev)) then IB.IF.Ctrl.PF.Request else IB.IF.Ctrl.PF.CheckReady) with IB.IF.Ctrl.PF.Done => True | _ => False end = False).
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
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s))) with (f live_prev).
             rewrite Hlive.
             rewrite (ISP.iter_S _ f c' live0).
             rewrite (ISP.iter_comm _ f c' live0).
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
           change (frst0) with (IB.IF.Ctrl.PF.CheckReady, FreePending (IB.IF.Ctrl.free_target s), IB.IF.Ctrl.cu_alloc s).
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
         pose proof (IB.free1_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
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
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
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
           rewrite (ISP.iter_comm _ IB.IF.step (m - 1) s).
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
           assert (Hph_m1_done : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))) = IB.IF.Ctrl.PF.Done).
           { apply (pf_aux_fp_to_fp2_impl_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                               (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))) t0 t).
             - rewrite Haux_m1_eq. reflexivity.
             - rewrite <- Hastm. exact Hauxm_eq. }
           (* The phase at m is CheckReady. *)
           assert (Hphase_cr : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) = IB.IF.Ctrl.PF.CheckReady).
           { rewrite Hastm.
             apply (pf_phase_checkready_after_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))).
             exact Hph_m1_done. }
           eexists (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)).
           eexists t.
           split.
           { (* cu_proto (iter step m s) = PLFree (fst (free_traj ... m)). *)
             rewrite HmS. cbn. rewrite (ISP.iter_comm _ IB.IF.step (m - 1) s).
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
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (IB.IF.Ctrl.free_target s))) with (f live_prev).
             rewrite Hlive.
             rewrite (ISP.iter_S _ f c' live0).
             rewrite (ISP.iter_comm _ f c' live0).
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
           change (frst0) with (IB.IF.Ctrl.PF.CheckReady, FreePending (IB.IF.Ctrl.free_target s), IB.IF.Ctrl.cu_alloc s).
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
         pose proof (IB.free1_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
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
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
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
           rewrite (ISP.iter_comm _ IB.IF.step (m - 1) s).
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
           assert (Hph_m1_done : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))) = IB.IF.Ctrl.PF.Done).
           { apply (pf_aux_fp_to_fp2_impl_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                               (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1))) t0 t).
             - rewrite Haux_m1_eq. reflexivity.
             - rewrite <- Hastm. exact Hauxm_eq. }
           (* The phase at m is CheckReady. *)
           assert (Hphase_cr : fst (fst (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m))) = IB.IF.Ctrl.PF.CheckReady).
           { rewrite Hastm.
             apply (pf_phase_checkready_after_done (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) (m - 1)))).
             exact Hph_m1_done. }
           eexists (fst (IB.IF.free_traj frst0 (IB.IF.Ctrl.cu_alloc s) m)).
           eexists t.
           split.
           { (* cu_proto (iter step m s) = PLFree (fst (free_traj ... m)). *)
             rewrite HmS. cbn. rewrite (ISP.iter_comm _ IB.IF.step (m - 1) s).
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
     fst (fst frst0) = IB.IF.Ctrl.PF.CheckReady ->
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
         assert (Hcr : match (if (match IB.IF.Ctrl.PF.Rq.req rq_c with Some _ => true | None => false end && negb (IB.IF.Ctrl.PF.Rp.in_flight live_prev)) then IB.IF.Ctrl.PF.Request else IB.IF.Ctrl.PF.CheckReady) with IB.IF.Ctrl.PF.Done => True | _ => False end = False).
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
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (t)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (t))) with (f live_prev).
             rewrite Hlive.
             rewrite (ISP.iter_S _ f c' live0).
             rewrite (ISP.iter_comm _ f c' live0).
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
         pose proof (IB.free2_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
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
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
         pose proof (IB.step_free2_eval (iter IB.IF.step (m - 1) s) Hph) as Hsfe.
         rewrite HmS.
         cbn.
         rewrite (ISP.iter_comm _ IB.IF.step (m - 1) s).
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
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : IB.IF.Ctrl.PF.Rp.step live_prev (Some (t)) = iter f (S c') live0).
           { change (IB.IF.Ctrl.PF.Rp.step live_prev (Some (t))) with (f live_prev).
             rewrite Hlive.
             rewrite (ISP.iter_S _ f c' live0).
             rewrite (ISP.iter_comm _ f c' live0).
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
         pose proof (IB.free2_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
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
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
         pose proof (IB.step_free2_eval (iter IB.IF.step (m - 1) s) Hph) as Hsfe.
         rewrite HmS.
         cbn.
         rewrite (ISP.iter_comm _ IB.IF.step (m - 1) s).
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
