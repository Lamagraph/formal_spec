(**
 * InfraStayProg — the STAYS + SMALL-PROGRESS sub-functor of the Organization
 * phase (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C9 (stays + small progress)** — the per-phase stay lemmas
 * ([prepare_stay_when_notdone], [reduce_stay_when_notdone],
 * [apply_stay_when_notdone], [alloc1_stay_when_waiting1],
 * [alloc2_stay_when_waiting2]), the
 * small-progress lemmas ([prepare_progress], [reduce_progress],
 * [apply_to_free1]), the [save_progress] lemma, the [iter] helpers
 * ([iter_comm], [iter_S]), and the alloc-protocol auxiliary-step lemmas
 * ([pa_aux_w0_step_to_w1], [pa_aux_checkready_allocating2_step_to_done]).
 *
 * **Why a separate module.** [MakeInfraStayProg] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C9
 * lemmas move here with their statements and proof bodies unchanged except
 * for a mechanical module-qualifier change on the cross-concern references
 * below. It is a self-contained functor over the part Sigs (the same
 * parameters as [MakeInfra]) and depends on [Core] and, for the
 * cross-concern references, on [InfraBridge] / [InfraGet] — nodes in the
 * Organization-phase dependency graph.
 *
 * **Cross-concern dependencies.** The C9 lemmas reference the C5/C7
 * step-evaluation lemmas ([step_prepare_eval] / [step_reduce_eval] /
 * [step_apply_eval], [step_alloc_eval] — all in
 * [InfraBridge]), the C4 alloc-protocol trajectory and its laws
 * ([alloc_traj], [alloc_traj_S], [pa_aux], [pa_is_waiting2],
 * [pa_is_allocdone] — in [InfraAlloc], reached through the [IB] instance),
 * the C1 controller-step lemma ([step_ctl] — in [InfraCore]), and the C2
 * [first_true] helper (in [InfraGet]). Those are re-established here by
 * instantiating [MakeInfraBridge] / [MakeInfraGet] as the [IB] / [IG]
 * modules, and the references are qualified accordingly (a mechanical
 * reference qualification — the proof content is unchanged).
 *
 * **Non-convertible module projections.** Because [IB] / [IG] are *separate*
 * [Core.MakeCore] instantiations, their [*.t] / [*.step] / [*.Ctrl.*]
 * projections are **not convertible** to this module's local [t] / [step] /
 * [Ctrl.*] (two module-functor applications of [Core.MakeCore] yield
 * non-convertible module projections). So a C9 lemma that references a
 * sub-functor's [t]-stated lemma is stated and proved entirely over that
 * sub-functor's projections — a mechanical module-qualifier change (the
 * tactics are unchanged), not a proof-content edit:
 * - the prepare / reduce / apply cluster ([save_progress],
 *   [prepare_stay_when_notdone], [prepare_progress],
 *   [reduce_stay_when_notdone], [reduce_progress],
 *   [apply_stay_when_notdone], [apply_to_free1]) is over [IB.*] (it calls
 *   [IB.step_*_eval] and the [Core] part-waveform wiring laws);
 * - the alloc cluster ([alloc1_stay_when_waiting1],
 *   [alloc2_stay_when_waiting2], [pa_aux_w0_step_to_w1],
 *   [pa_aux_checkready_allocating2_step_to_done]) is over [IB.IA.*] (it
 *   calls [Core.joint_wiring_alloc] / [IB.step_alloc_eval], which are stated over
 *   [IB.IA.t]).
 * The C1 [step_ctl] is **re-proven locally** over [IB.t] (the [InfraCore]
 * copy is over [InfraCore]'s local [t], not convertible to [IB.t]); the
 * proof content is unchanged. [iter_comm] / [iter_S] are polymorphic (no
 * [t]) and move verbatim. **S18's thin composition must wire these
 * [InfraStayProg] ← [InfraBridge] / [InfraGet] edges.**
 *
 * **Temporary duplication.** This subtask is *additive*: the C9 content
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
Require Import InfraBridge.
Require Import InfraGet.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfraStayProg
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
     (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (Rhs : RhsShapeSig clk ctx)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size)
     (Core : Core.CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
       Rhs agent_size agent_tag).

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
       the *same* parameters, re-establishing the C5/C7 step-evaluation
       lemmas ([step_prepare_eval] / [step_reduce_eval] /
       [step_apply_eval], [step_alloc_eval]) and the C4
       alloc-protocol trajectory and its laws (through [IB.IA]). The C9
       lemmas that reference those are stated over [IB]'s projections (see
       the module header). *)
   Module IB := MakeInfraBridge clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     Rhs agent_size agent_tag Core.

   (** [IG] is the GET/PG sub-functor ([MakeInfraGet]) instantiated over the
       *same* parameters, re-establishing the C2 [first_true] helper used by
       the small-progress lemmas. [first_true] is polymorphic (no [t]), so
       any instance serves; [IG] is the C2 home. *)
   Module IG := MakeInfraGet clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     Rhs agent_size agent_tag Core.


   (** [step_ctl]: one [step] advances the controller phase to
       [Ctrl.ctl_next_phase] (the per-cycle transition drives the controller
       FSM, S5). A basic sanity check that the composite machine's [step] is
       wired to the controller. **Mechanical re-proof** of the C1 lemma over
       the [IB] sub-functor's projections: the prepare / reduce / apply C9
       lemmas below are stated over [IB.*] (they call [IB.step_*_eval] and
       the [Core] part-waveform wiring laws), so they
       need the [Ctl*] branches of [cu_step] over [IB.t] / [IB.step] /
       [IB.Ctrl.*] — the [InfraCore] copy of this lemma is over
       [InfraCore]'s local [t], which is not convertible to [IB.t]
       (non-convertible module projections). The proof content is unchanged. *)
   Lemma step_ctl (s : IB.t) :
     IB.Ctrl.cu_ctl (IB.step s) = IB.Ctrl.ctl_next_phase (IB.Ctrl.cu_drive s).
   Proof.
     unfold IB.step, Core.step, IB.Ctrl.cu_step, IB.Ctrl.ctl_next_phase.
     destruct (IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive s)) eqn:Hph.
     - destruct (IB.Ctrl.ctl_has_reducible_pair (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (IB.Ctrl.ctl_get_done (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (IB.Ctrl.ctl_prepare_done (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (IB.Ctrl.ctl_alloc_done (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (IB.Ctrl.ctl_reduce_done (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (IB.Ctrl.ctl_apply_done (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (IB.Ctrl.ctl_free1_done (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (IB.Ctrl.ctl_free2_done (IB.Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - cbn. reflexivity.
   Qed.

   (* Per-phase progress lemmas (S5d): bound the number of global cycles for
      the controller to advance from one phase to the next, starting from a
      [well_configured] state. Building blocks for [unit_progress]. *)

   (** [save_progress]: from [CtlSave], one [step] reaches [CtlIdle]
       (the save transaction completes unconditionally — no completion
       predicate). *)
 (**************************************************************************)
 (** ** Per-phase progress lemmas (drive one phase to completion) *)

   Lemma save_progress (s : IB.t) :
     IB.Ctrl.cu_ctl s = CtlSave ->
     IB.Ctrl.cu_ctl (IB.step s) = CtlIdle.
   Proof.
     intro Hctl.
     rewrite (step_ctl s).
     unfold IB.Ctrl.ctl_next_phase.
     (* Show cu_ctl (cu_drive s) = CtlSave: cu_drive preserves the phase. *)
     assert (Hph : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive s) = CtlSave).
     { unfold IB.Ctrl.cu_drive.
       rewrite Hctl.
       destruct (IB.Ctrl.cu_proto s) as [ | g | a | f | s0].
       - (* PLNone: catch-all, cu_drive returns s unchanged *)
         exact Hctl.
       - (* PLGet: catch-all *)
         exact Hctl.
       - (* PLAlloc: catch-all *)
         exact Hctl.
       - (* PLFree: catch-all *)
         exact Hctl.
       - (* PLSave: specific case, cu_drive returns mkCuState CtlSave ... *)
         destruct (IB.Ctrl.PS.pstep s0 (IB.Ctrl.cu_stor s)) as [sst' resp_in] eqn:Hps.
         cbn. reflexivity. }
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.



   (** [prepare_stay_when_notdone]: while the loader's [out] window stays
       [None] along the [Loader.step] trajectory (for all steps [j <= k]),
       the controller stays in [CtlPrepare] (for all composite steps
       [j <= k]). The [CtlPrepare -> CtlAlloc] transition at composite step
       [j+1] is gated on [out (Loader.step (cu_load (iter step j s)))], which
       the [Core] part-waveform wiring laws pin to
       [out (iter Loader.step (S j) (cu_load s))];
       so the transition cannot fire while [out] is [None]. The protocol-local
       state is [PLNone] throughout (the [CtlPrepare] branch of [cu_drive]
       keeps it [PLNone]). *)
   Lemma prepare_stay_when_notdone (s : IB.t) (k : nat) :
     IB.Ctrl.cu_ctl s = CtlPrepare ->
     IB.Ctrl.cu_proto s = IB.Ctrl.PLNone ->
     (forall j, j <= k -> Loader.out (iter Loader.step j (IB.Ctrl.cu_load s)) = None) ->
     (forall j, j <= k -> IB.Ctrl.cu_ctl (iter IB.step j s) = CtlPrepare /\
                           IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
   Proof.
     intros Hctl Hproto Hout.
     induction k as [| k IH]; intros j Hjle.
     - (* k = 0: j = 0, the entry state. *)
       assert (Hj0 : j = 0). { lia. }
       subst j. split; auto.
     - (* k = S k: j <= S k. *)
       assert (Hjle' : j <= k \/ j = S k). { lia. }
       destruct Hjle' as [Hjle' | Hjle'].
       + (* j <= k: IH. *)
         assert (Hout_k : forall j0, j0 <= k -> Loader.out (iter Loader.step j0 (IB.Ctrl.cu_load s)) = None).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hout j0 Hj0S). }
         exact (IH Hout_k j Hjle').
       + (* j = S k: show the transition at step k does not fire. *) {
         subst j.
         assert (Hout_k : forall j0, j0 <= k -> Loader.out (iter Loader.step j0 (IB.Ctrl.cu_load s)) = None).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hout j0 Hj0S). }
         assert (Hk : IB.Ctrl.cu_ctl (iter IB.step k s) = CtlPrepare).
         { exact (proj1 (IH Hout_k k (le_n k))). }
         assert (Hkproto : IB.Ctrl.cu_proto (iter IB.step k s) = IB.Ctrl.PLNone).
         { exact (proj2 (IH Hout_k k (le_n k))). }
         (* The driven state stays in CtlPrepare / PLNone. *)
         assert (Hdrive : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive (iter IB.step k s)) = CtlPrepare).
         { unfold IB.Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
         (* The loader's out window after one more Loader.step is None. *)
         assert (Hdone_false : IB.Ctrl.ctl_prepare_done (IB.Ctrl.cu_drive (iter IB.step k s)) = false).
         { unfold IB.Ctrl.ctl_prepare_done.
           (* cu_drive steps the loader: cu_load (cu_drive st) = Loader.step (cu_load st). *)
            assert (Hload_drive : IB.Ctrl.cu_load (IB.Ctrl.cu_drive (iter IB.step k s))
                               = Loader.step (IB.Ctrl.cu_load (iter IB.step k s))).
            { unfold IB.Ctrl.cu_drive.
              rewrite Hk, Hkproto.
              cbn. reflexivity. }
           rewrite Hload_drive.
           (* Bridge: cu_load (iter step k s) = iter Loader.step k (cu_load s). *)
           assert (Hen : forall j, j < k -> Core.en_load s j = true).
           { intros j Hj.
             assert (Hj_le : j <= k). { lia. }
             assert (Hjctl : IB.Ctrl.cu_ctl (iter IB.step j s) = CtlPrepare).
             { exact (proj1 (IH Hout_k j Hj_le)). }
             assert (Hjproto : IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
             { exact (proj2 (IH Hout_k j Hj_le)). }
             unfold Core.en_load.
             change (Core.cu_sig s j) with (iter IB.step j s).
             rewrite Hjctl, Hjproto.
             cbn. reflexivity. }
           pose proof (Core.wiring_all_true_load s k Hen) as Hsig.
           change (iter IB.step k s) with (Core.cu_sig s k).
           rewrite (Core.wiring_load s k).
           rewrite Hsig.
           (* Loader.step (iter Loader.step k s0) = iter Loader.step (S k) s0. *)
           assert (HstepS : Loader.step (iter Loader.step k (IB.Ctrl.cu_load s))
                         = iter Loader.step (S k) (IB.Ctrl.cu_load s)).
           { cbn.
             rewrite (iter_comm _ Loader.step k (IB.Ctrl.cu_load s)).
             reflexivity. }
           rewrite HstepS.
           (* Hout with j = S k: S k <= S k. Rewrite it to reduce the match. *)
           rewrite (Hout (S k) (le_n (S k))).
           cbn. reflexivity. }
         (* Normalize [iter step (S k) s] to [step (iter step k s)] (plain
            [cbn] does not iota-reduce the nested-recursive [iter]). *)
         rewrite (iter_S _ IB.step k s).
         rewrite (iter_comm _ IB.step k s).
         (* step_ctl: the next phase is CtlPrepare (done = false). *)
         rewrite (step_ctl (iter IB.step k s)).
         unfold IB.Ctrl.ctl_next_phase.
         rewrite Hdrive.
         cbn.
         rewrite Hdone_false.
         cbn.
         split.
         - (* cu_ctl = CtlPrepare *)
           reflexivity.
         - (* cu_proto = PLNone: step keeps the driven state (done = false),
              and cu_drive keeps PLNone in the CtlPrepare branch. *)
           assert (Hstep_eq : IB.step (iter IB.step k s) = IB.Ctrl.cu_drive (iter IB.step k s)).
           { rewrite (IB.step_prepare_eval (iter IB.step k s) Hdrive).
             cbn. rewrite Hdone_false. cbn. reflexivity. }
           rewrite Hstep_eq.
           unfold IB.Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
   Qed.

   (** [prepare_progress]: from a [well_configured] state in [CtlPrepare]
       (protocol-local state [PLNone]), the controller reaches [CtlAlloc]
       within [Loader.cycle_bound (cu_load s)] global cycles. The loader's
       [progress] law bounds the [Loader.step] trajectory at which [out]
       becomes populated; [out_sticky] makes that predicate monotone, so
       [first_true] finds the first such step [m]; the stay lemma keeps the
       controller in [CtlPrepare] for all steps < m; at step m the
       [CtlPrepare -> CtlAlloc] transition fires. *)
   Lemma prepare_progress (s : IB.t) :
     IB.well_configured s ->
     IB.Ctrl.cu_ctl s = CtlPrepare ->
     IB.Ctrl.cu_proto s = IB.Ctrl.PLNone ->
     exists n,
       n <= Loader.cycle_bound (IB.Ctrl.cu_load s)
       /\ IB.Ctrl.cu_ctl (iter IB.step n s) = CtlAlloc
       /\ (forall k, k < n -> IB.Ctrl.cu_ctl (iter IB.step k s) = CtlPrepare).
   Proof.
     intros Hwc Hctl Hproto.
     (* Extract Loader.out (cu_load s) = None from well_configured. *)
     unfold IB.well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hload0 _].
     (* Loader.progress: out becomes non-None within CB_L. *)
     pose proof (Loader.progress (IB.Ctrl.cu_load s) Hload0) as Hprog.
     destruct Hprog as [n0 [Hn0le Hn0]].
      set (P := fun j : nat =>
        match Loader.out (iter Loader.step j (IB.Ctrl.cu_load s)) with
        | None => false
        | Some _ => true
        end).
      assert (H0 : P 0 = false).
      { unfold P. cbn. rewrite Hload0. cbn. reflexivity. }
      assert (Hpn0 : P n0 = true).
      { unfold P.
        destruct (Loader.out (iter Loader.step n0 (IB.Ctrl.cu_load s))) eqn:Hout_n0.
        - (* Some x: eqn-substitution already reduces the goal's match. *)
          cbn. reflexivity.
        - (* None: Hn0 is substituted to None <> None; apply leaves None = None. *)
          exfalso. apply Hn0. reflexivity. }
      (* P j = true <-> out_j <> None. *)
      assert (P_true : forall j, P j = true <-> Loader.out (iter Loader.step j (IB.Ctrl.cu_load s)) <> None).
      { intros j. split.
        - intro Hp.
          unfold P in Hp.
          intro Hnone.
          rewrite Hnone in Hp. cbn in Hp. discriminate Hp.
        - intro Hneq.
          unfold P.
          destruct (Loader.out (iter Loader.step j (IB.Ctrl.cu_load s))) eqn:Hout_j;
          [ cbn; reflexivity
          | exfalso; apply Hneq; reflexivity ]. }
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        pose proof (proj1 (P_true k) Hpk) as Hsome.
        pose proof (Loader.out_sticky (iter Loader.step k (IB.Ctrl.cu_load s)) Hsome) as Hst.
        (* Bridge Hst's form to P_true (S k)'s form (iter_S + iter_comm). *)
        assert (Hiter : Loader.out (iter Loader.step (S k) (IB.Ctrl.cu_load s))
                     = Loader.out (Loader.step (iter Loader.step k (IB.Ctrl.cu_load s)))).
        { rewrite (iter_S _ Loader.step k (IB.Ctrl.cu_load s)).
          rewrite (iter_comm _ Loader.step k (IB.Ctrl.cu_load s)).
          reflexivity. }
        rewrite <- Hiter in Hst.
        exact (proj2 (P_true (S k)) Hst). }
      pose proof (IG.first_true P n0 Hmono H0 Hpn0) as Hfirst.
      destruct Hfirst as [m [Hm [Hpm Hj]]].
      (* m > 0: P m = true and P 0 = false. *)
      assert (Hmneq0 : m <> 0).
      { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
      assert (Hmpos : 0 < m). { lia. }
      (* Stay: controller in CtlPrepare for all steps <= m - 1. *)
      assert (Hout_false : forall j, j <= m - 1 -> Loader.out (iter Loader.step j (IB.Ctrl.cu_load s)) = None).
      { intros j Hjle.
        assert (Hjlt : j < m). { lia. }
        pose proof (Hj j Hjlt) as HjP.
        unfold P in HjP.
        destruct (Loader.out (iter Loader.step j (IB.Ctrl.cu_load s))) eqn:Hout_j;
        [ cbn in HjP; discriminate HjP
        | reflexivity ]. }
     pose proof (prepare_stay_when_notdone s (m - 1) Hctl Hproto Hout_false) as Hstay.
     assert (Hm1le : m - 1 <= m - 1). { lia. }
     pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
     destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
     (* Stay: controller in CtlPrepare for all steps < m. *)
     assert (Hstay_lt : forall k, k < m -> IB.Ctrl.cu_ctl (iter IB.step k s) = CtlPrepare).
     { intros k Hk.
       assert (Hkle : k <= m - 1). { lia. }
       exact (proj1 (Hstay k Hkle)). }
     (* At step m - 1: the transition fires (P m = true). *)
     exists m.
     split.
     - (* m <= CB_L *)
       lia.
      - split.
        + (* cu_ctl (iter step m s) = CtlAlloc *)
       assert (Hdrive : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive (iter IB.step (m - 1) s)) = CtlPrepare).
       { unfold IB.Ctrl.cu_drive.
         rewrite Hctl_m1, Hproto_m1.
         cbn. reflexivity. }
       assert (Hdone_true : IB.Ctrl.ctl_prepare_done (IB.Ctrl.cu_drive (iter IB.step (m - 1) s)) = true).
       { unfold IB.Ctrl.ctl_prepare_done.
         assert (Hload_drive : IB.Ctrl.cu_load (IB.Ctrl.cu_drive (iter IB.step (m - 1) s))
                            = Loader.step (IB.Ctrl.cu_load (iter IB.step (m - 1) s))).
         { unfold IB.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           cbn. reflexivity. }
         rewrite Hload_drive.
         assert (Hen : forall j, j < m - 1 -> Core.en_load s j = true).
         { intros j Hj_lt.
           assert (Hj_le : j <= m - 1). { lia. }
           assert (Hjctl : IB.Ctrl.cu_ctl (iter IB.step j s) = CtlPrepare).
           { exact (proj1 (Hstay j Hj_le)). }
           assert (Hjproto : IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
           { exact (proj2 (Hstay j Hj_le)). }
           unfold Core.en_load.
           change (Core.cu_sig s j) with (iter IB.step j s).
           rewrite Hjctl, Hjproto.
           cbn. reflexivity. }
         pose proof (Core.wiring_all_true_load s (m - 1) Hen) as Hsig.
         change (iter IB.step (m - 1) s) with (Core.cu_sig s (m - 1)).
         rewrite (Core.wiring_load s (m - 1)).
         rewrite Hsig.
         assert (HstepS : Loader.step (iter Loader.step (m - 1) (IB.Ctrl.cu_load s))
                       = iter Loader.step m (IB.Ctrl.cu_load s)).
         { assert (HmS : m = S (m - 1)). { lia. }
           assert (Hrhs : iter Loader.step m (IB.Ctrl.cu_load s)
                        = iter Loader.step (S (m - 1)) (IB.Ctrl.cu_load s)).
           { rewrite HmS at 1. reflexivity. }
           rewrite Hrhs.
           cbn.
           rewrite (iter_comm _ Loader.step (m - 1) (IB.Ctrl.cu_load s)).
           reflexivity. }
         rewrite HstepS.
         unfold P in Hpm.
         cbn in Hpm.
         exact Hpm. }
       (* Normalize iter step m s to step (iter step (m-1) s) (m = S (m-1)). *)
       assert (HmS2 : m = S (m - 1)). { lia. }
       rewrite HmS2 at 1.
       rewrite (iter_S _ IB.step (m - 1) s).
       rewrite (iter_comm _ IB.step (m - 1) s).
       rewrite (step_ctl (iter IB.step (m - 1) s)).
       unfold IB.Ctrl.ctl_next_phase.
       rewrite Hdrive.
       cbn.
       rewrite Hdone_true.
       cbn.
       reflexivity.
     + (* stay: controller in CtlPrepare for all steps < m *)
       exact Hstay_lt.
   Qed.


   (** [reduce_stay_when_notdone]: while the reducer's [done] window stays
       [false] along the [Reducer.step] trajectory (for all steps [j <= k]),
       the controller stays in [CtlReduce] (for all composite steps
       [j <= k]). The [CtlReduce -> CtlApply] transition at composite step
       [j+1] is gated on [done (Reducer.step (cu_red (iter step j s)))], which
       the [Core] part-waveform wiring laws pin to
       [done (iter Reducer.step (S j) (cu_red s))];
       so the transition cannot fire while [done] is [false]. The
       protocol-local state is [PLNone] throughout (the [CtlReduce] branch of
       [cu_drive] keeps it [PLNone]). Mirrors [prepare_stay_when_notdone]. *)
   Lemma reduce_stay_when_notdone (s : IB.t) (k : nat) :
     IB.Ctrl.cu_ctl s = CtlReduce ->
     IB.Ctrl.cu_proto s = IB.Ctrl.PLNone ->
     (forall j, j <= k -> Reducer.done (iter Reducer.step j (IB.Ctrl.cu_red s)) = false) ->
     (forall j, j <= k -> IB.Ctrl.cu_ctl (iter IB.step j s) = CtlReduce /\
                           IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
   Proof.
     intros Hctl Hproto Hdone.
     induction k as [| k IH]; intros j Hjle.
     - (* k = 0: j = 0, the entry state. *)
       assert (Hj0 : j = 0). { lia. }
       subst j. split; auto.
     - (* k = S k: j <= S k. *)
       assert (Hjle' : j <= k \/ j = S k). { lia. }
       destruct Hjle' as [Hjle' | Hjle'].
       + (* j <= k: IH. *)
         assert (Hdone_k : forall j0, j0 <= k -> Reducer.done (iter Reducer.step j0 (IB.Ctrl.cu_red s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         exact (IH Hdone_k j Hjle').
       + (* j = S k: show the transition at step k does not fire. *) {
         subst j.
         assert (Hdone_k : forall j0, j0 <= k -> Reducer.done (iter Reducer.step j0 (IB.Ctrl.cu_red s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         assert (Hk : IB.Ctrl.cu_ctl (iter IB.step k s) = CtlReduce).
         { exact (proj1 (IH Hdone_k k (le_n k))). }
         assert (Hkproto : IB.Ctrl.cu_proto (iter IB.step k s) = IB.Ctrl.PLNone).
         { exact (proj2 (IH Hdone_k k (le_n k))). }
         (* The driven state stays in CtlReduce / PLNone. *)
         assert (Hdrive : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive (iter IB.step k s)) = CtlReduce).
         { unfold IB.Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
         (* The reducer's done window after one more Reducer.step is false. *)
         assert (Hdone_false : IB.Ctrl.ctl_reduce_done (IB.Ctrl.cu_drive (iter IB.step k s)) = false).
         { unfold IB.Ctrl.ctl_reduce_done.
           (* cu_drive steps the reducer: cu_red (cu_drive st) = Reducer.step (cu_red st). *)
           assert (Hred_drive : IB.Ctrl.cu_red (IB.Ctrl.cu_drive (iter IB.step k s))
                              = Reducer.step (IB.Ctrl.cu_red (iter IB.step k s))).
           { unfold IB.Ctrl.cu_drive.
             rewrite Hk, Hkproto.
             cbn. reflexivity. }
           rewrite Hred_drive.
           (* Bridge: cu_red (iter step k s) = iter Reducer.step k (cu_red s). *)
           assert (Hen : forall j, j < k -> Core.en_red s j = true).
           { intros j Hj.
             assert (Hj_le : j <= k). { lia. }
             assert (Hjctl : IB.Ctrl.cu_ctl (iter IB.step j s) = CtlReduce).
             { exact (proj1 (IH Hdone_k j Hj_le)). }
             assert (Hjproto : IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
             { exact (proj2 (IH Hdone_k j Hj_le)). }
             unfold Core.en_red.
             change (Core.cu_sig s j) with (iter IB.step j s).
             rewrite Hjctl, Hjproto.
             cbn. reflexivity. }
           pose proof (Core.wiring_all_true_red s k Hen) as Hsig.
           change (iter IB.step k s) with (Core.cu_sig s k).
           rewrite (Core.wiring_red s k).
           rewrite Hsig.
           (* Reducer.step (iter Reducer.step k s0) = iter Reducer.step (S k) s0. *)
           assert (HstepS : Reducer.step (iter Reducer.step k (IB.Ctrl.cu_red s))
                         = iter Reducer.step (S k) (IB.Ctrl.cu_red s)).
           { cbn.
             rewrite (iter_comm _ Reducer.step k (IB.Ctrl.cu_red s)).
             reflexivity. }
           rewrite HstepS.
           (* Hdone with j = S k: S k <= S k. *)
           rewrite (Hdone (S k) (le_n (S k))).
           cbn. reflexivity. }
         (* Normalize [iter step (S k) s] to [step (iter step k s)] (plain
            [cbn] does not iota-reduce the nested-recursive [iter]). *)
         rewrite (iter_S _ IB.step k s).
         rewrite (iter_comm _ IB.step k s).
         (* step_ctl: the next phase is CtlReduce (done = false). *)
         rewrite (step_ctl (iter IB.step k s)).
         unfold IB.Ctrl.ctl_next_phase.
         rewrite Hdrive.
         cbn.
         rewrite Hdone_false.
         cbn.
         split.
         - (* cu_ctl = CtlReduce *)
           reflexivity.
         - (* cu_proto = PLNone: step keeps the driven state (done = false),
              and cu_drive keeps PLNone in the CtlReduce branch. *)
           assert (Hstep_eq : IB.step (iter IB.step k s) = IB.Ctrl.cu_drive (iter IB.step k s)).
           { rewrite (IB.step_reduce_eval (iter IB.step k s) Hdrive).
             cbn. rewrite Hdone_false. cbn. reflexivity. }
           rewrite Hstep_eq.
           unfold IB.Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
   Qed.

   (** [reduce_progress]: from a [well_configured] state in [CtlReduce]
       (protocol-local state [PLNone]), the controller reaches [CtlApply]
       within [Reducer.cycle_bound (cu_red s)] global cycles. The reducer's
       [progress] law bounds the [Reducer.step] trajectory at which [done]
       becomes true; [done_sticky] makes that predicate monotone, so
       [first_true] finds the first such step [m]; the stay lemma keeps the
       controller in [CtlReduce] for all steps < m; at step m the
       [CtlReduce -> CtlApply] transition fires. Mirrors
       [prepare_progress]. *)
   Lemma reduce_progress (s : IB.t) :
     IB.well_configured s ->
     IB.Ctrl.cu_ctl s = CtlReduce ->
     IB.Ctrl.cu_proto s = IB.Ctrl.PLNone ->
     exists n,
       n <= Reducer.cycle_bound (IB.Ctrl.cu_red s)
       /\ IB.Ctrl.cu_ctl (iter IB.step n s) = CtlApply.
   Proof.
     intros Hwc Hctl Hproto.
     (* Extract the CtlReduce preconditions from well_configured. *)
     unfold IB.well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hbusy [Hdone0 [Hproc _]]].
     (* Reducer.progress: done becomes true within CB_R cycles. *)
     pose proof (Reducer.progress (IB.Ctrl.cu_red s) Hbusy) as Hprog.
     destruct Hprog as [n0 [Hn0le Hn0]].
     (* P j = the reducer's done window at reducer step j. *)
     set (P := fun j : nat => Reducer.done (iter Reducer.step j (IB.Ctrl.cu_red s))).
     assert (H0 : P 0 = false).
     { unfold P. cbn. exact Hdone0. }
     assert (Hpn0 : P n0 = true).
     { unfold P. exact Hn0. }
     (* P is monotone (done_sticky). *)
     assert (Hmono : forall k, P k = true -> P (S k) = true).
     { intros k Hpk.
       pose proof (Reducer.done_sticky (iter Reducer.step k (IB.Ctrl.cu_red s)) Hpk) as Hst.
       unfold P.
       (* Bridge Hst's form to P (S k)'s form (iter_S + iter_comm). *)
       assert (Hiter : Reducer.done (iter Reducer.step (S k) (IB.Ctrl.cu_red s))
                    = Reducer.done (Reducer.step (iter Reducer.step k (IB.Ctrl.cu_red s)))).
       { rewrite (iter_S _ Reducer.step k (IB.Ctrl.cu_red s)).
         rewrite (iter_comm _ Reducer.step k (IB.Ctrl.cu_red s)).
         reflexivity. }
       rewrite Hiter.
       exact Hst. }
     pose proof (IG.first_true P n0 Hmono H0 Hpn0) as Hfirst.
     destruct Hfirst as [m [Hm [Hpm Hj]]].
     (* m > 0: P m = true and P 0 = false. *)
     assert (Hmneq0 : m <> 0).
     { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
     assert (Hmpos : 0 < m). { lia. }
     (* Stay: controller in CtlReduce for all steps <= m - 1. *)
     assert (Hdone_false : forall j, j <= m - 1 -> Reducer.done (iter Reducer.step j (IB.Ctrl.cu_red s)) = false).
     { intros j Hjle.
       assert (Hjlt : j < m). { lia. }
       pose proof (Hj j Hjlt) as HjP.
       unfold P in HjP.
       exact HjP. }
     pose proof (reduce_stay_when_notdone s (m - 1) Hctl Hproto Hdone_false) as Hstay.
     assert (Hm1le : m - 1 <= m - 1). { lia. }
     pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
     destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
     (* At step m - 1: the transition fires (P m = true). *)
     exists m.
     split.
     - (* m <= CB_R *)
       lia.
     - (* cu_ctl (iter step m s) = CtlApply *)
       assert (Hdrive : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive (iter IB.step (m - 1) s)) = CtlReduce).
       { unfold IB.Ctrl.cu_drive.
         rewrite Hctl_m1, Hproto_m1.
         cbn. reflexivity. }
       assert (Hdone_true : IB.Ctrl.ctl_reduce_done (IB.Ctrl.cu_drive (iter IB.step (m - 1) s)) = true).
       { unfold IB.Ctrl.ctl_reduce_done.
         assert (Hred_drive : IB.Ctrl.cu_red (IB.Ctrl.cu_drive (iter IB.step (m - 1) s))
                            = Reducer.step (IB.Ctrl.cu_red (iter IB.step (m - 1) s))).
         { unfold IB.Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           cbn. reflexivity. }
         rewrite Hred_drive.
         assert (Hen : forall j, j < m - 1 -> Core.en_red s j = true).
         { intros j Hj_lt.
           assert (Hj_le : j <= m - 1). { lia. }
           assert (Hjctl : IB.Ctrl.cu_ctl (iter IB.step j s) = CtlReduce).
           { exact (proj1 (Hstay j Hj_le)). }
           assert (Hjproto : IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
           { exact (proj2 (Hstay j Hj_le)). }
           unfold Core.en_red.
           change (Core.cu_sig s j) with (iter IB.step j s).
           rewrite Hjctl, Hjproto.
           cbn. reflexivity. }
         pose proof (Core.wiring_all_true_red s (m - 1) Hen) as Hsig.
         change (iter IB.step (m - 1) s) with (Core.cu_sig s (m - 1)).
         rewrite (Core.wiring_red s (m - 1)).
         rewrite Hsig.
         assert (HstepS : Reducer.step (iter Reducer.step (m - 1) (IB.Ctrl.cu_red s))
                       = iter Reducer.step m (IB.Ctrl.cu_red s)).
         { assert (HmS : m = S (m - 1)). { lia. }
           assert (Hrhs : iter Reducer.step m (IB.Ctrl.cu_red s)
                        = iter Reducer.step (S (m - 1)) (IB.Ctrl.cu_red s)).
           { rewrite HmS at 1. reflexivity. }
           rewrite Hrhs.
           cbn.
           rewrite (iter_comm _ Reducer.step (m - 1) (IB.Ctrl.cu_red s)).
           reflexivity. }
         rewrite HstepS.
         unfold P in Hpm.
         exact Hpm. }
       (* Normalize iter step m s to step (iter step (m-1) s) (m = S (m-1)). *)
       assert (HmS2 : m = S (m - 1)). { lia. }
       rewrite HmS2 at 1.
       rewrite (iter_S _ IB.step (m - 1) s).
       rewrite (iter_comm _ IB.step (m - 1) s).
       rewrite (step_ctl (iter IB.step (m - 1) s)).
       unfold IB.Ctrl.ctl_next_phase.
       rewrite Hdrive.
       cbn.
       rewrite Hdone_true.
       cbn.
       reflexivity.
   Qed.


   (** [apply_stay_when_notdone]: while the processor's [done] window stays
       [false] along the [Processor.step] trajectory (for all steps [j <= k]),
       the controller stays in [CtlApply] (for all composite steps
       [j <= k]). The [CtlApply -> CtlFree1] transition at composite step
       [j+1] is gated on [done (Processor.step (cu_proc (iter step j s)))], which
       the [Core] part-waveform wiring laws pin to
       [done (iter Processor.step (S j) (cu_proc s))];
       so the transition cannot fire while [done] is [false]. The
       protocol-local state is [PLNone] throughout (the [CtlApply] branch of
       [cu_drive] keeps it [PLNone]). Mirrors [reduce_stay_when_notdone]. *)
   Lemma apply_stay_when_notdone (s : IB.t) (k : nat) :
     IB.Ctrl.cu_ctl s = CtlApply ->
     IB.Ctrl.cu_proto s = IB.Ctrl.PLNone ->
     (forall j, j <= k -> Processor.done (iter Processor.step j (IB.Ctrl.cu_proc s)) = false) ->
     (forall j, j <= k -> IB.Ctrl.cu_ctl (iter IB.step j s) = CtlApply /\
                           IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
   Proof.
     intros Hctl Hproto Hdone.
     induction k as [| k IH]; intros j Hjle.
     - (* k = 0: j = 0, the entry state. *)
       assert (Hj0 : j = 0). { lia. }
       subst j. split; auto.
     - (* k = S k: j <= S k. *)
       assert (Hjle' : j <= k \/ j = S k). { lia. }
       destruct Hjle' as [Hjle' | Hjle'].
       + (* j <= k: IH. *)
         assert (Hdone_k : forall j0, j0 <= k -> Processor.done (iter Processor.step j0 (IB.Ctrl.cu_proc s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         exact (IH Hdone_k j Hjle').
       + (* j = S k: show the transition at step k does not fire. *) {
         subst j.
         assert (Hdone_k : forall j0, j0 <= k -> Processor.done (iter Processor.step j0 (IB.Ctrl.cu_proc s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         assert (Hk : IB.Ctrl.cu_ctl (iter IB.step k s) = CtlApply).
         { exact (proj1 (IH Hdone_k k (le_n k))). }
         assert (Hkproto : IB.Ctrl.cu_proto (iter IB.step k s) = IB.Ctrl.PLNone).
         { exact (proj2 (IH Hdone_k k (le_n k))). }
         (* The driven state stays in CtlApply / PLNone. *)
         assert (Hdrive : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive (iter IB.step k s)) = CtlApply).
         { unfold IB.Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
         (* The reducer's done window after one more Processor.step is false. *)
         assert (Hdone_false : IB.Ctrl.ctl_apply_done (IB.Ctrl.cu_drive (iter IB.step k s)) = false).
         { unfold IB.Ctrl.ctl_apply_done.
           (* cu_drive steps the processor: cu_proc (cu_drive st) = Processor.step (cu_proc st). *)
           assert (Hred_drive : IB.Ctrl.cu_proc (IB.Ctrl.cu_drive (iter IB.step k s))
                              = Processor.step (IB.Ctrl.cu_proc (iter IB.step k s))).
           { unfold IB.Ctrl.cu_drive.
             rewrite Hk, Hkproto.
             cbn. reflexivity. }
           rewrite Hred_drive.
           (* Bridge: cu_proc (iter step k s) = iter Processor.step k (cu_proc s). *)
           assert (Hen : forall j, j < k -> Core.en_proc s j = true).
           { intros j Hj.
             assert (Hj_le : j <= k). { lia. }
             assert (Hjctl : IB.Ctrl.cu_ctl (iter IB.step j s) = CtlApply).
             { exact (proj1 (IH Hdone_k j Hj_le)). }
             assert (Hjproto : IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
             { exact (proj2 (IH Hdone_k j Hj_le)). }
             unfold Core.en_proc.
             change (Core.cu_sig s j) with (iter IB.step j s).
             rewrite Hjctl, Hjproto.
             cbn. reflexivity. }
           pose proof (Core.wiring_all_true_proc s k Hen) as Hsig.
           change (iter IB.step k s) with (Core.cu_sig s k).
           rewrite (Core.wiring_proc s k).
           rewrite Hsig.
           (* Processor.step (iter Processor.step k s0) = iter Processor.step (S k) s0. *)
           assert (HstepS : Processor.step (iter Processor.step k (IB.Ctrl.cu_proc s))
                         = iter Processor.step (S k) (IB.Ctrl.cu_proc s)).
           { cbn.
             rewrite (iter_comm _ Processor.step k (IB.Ctrl.cu_proc s)).
             reflexivity. }
           rewrite HstepS.
           (* Hdone with j = S k: S k <= S k. *)
           rewrite (Hdone (S k) (le_n (S k))).
           cbn. reflexivity. }
         (* Normalize [iter step (S k) s] to [step (iter step k s)] (plain
            [cbn] does not iota-reduce the nested-recursive [iter]). *)
         rewrite (iter_S _ IB.step k s).
         rewrite (iter_comm _ IB.step k s).
         (* step_ctl: the next phase is CtlApply (done = false). *)
         rewrite (step_ctl (iter IB.step k s)).
         unfold IB.Ctrl.ctl_next_phase.
         rewrite Hdrive.
         cbn.
         rewrite Hdone_false.
         cbn.
         split.
         - (* cu_ctl = CtlApply *)
           reflexivity.
         - (* cu_proto = PLNone: step keeps the driven state (done = false),
              and cu_drive keeps PLNone in the CtlApply branch. *)
           assert (Hstep_eq : IB.step (iter IB.step k s) = IB.Ctrl.cu_drive (iter IB.step k s)).
           { rewrite (IB.step_apply_eval (iter IB.step k s) Hdrive).
             cbn. rewrite Hdone_false. cbn. reflexivity. }
           rewrite Hstep_eq.
           unfold IB.Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
   Qed.

    (** [apply_to_free1]: from [CtlApply] (with the processor not done), the
        machine reaches [CtlFree1] at some step n > 0, within
        [Processor.cycle_bound (cu_proc s)] cycles. Provides the **bound**
        (n <= cycle_bound), the **stay property** (controller in [CtlApply]
        for all k < n), the **controller transition** (to [CtlFree1] at step
        n), and the **proto transition** (to [PLFree (init_free_proto ...)]
        at step n). This is the reusable core of the CtlApply -> CtlFree1
        transition: the reducer's [progress] law bounds the [Processor.step]
        trajectory at which [done] becomes true; [done_sticky] makes that
        predicate monotone, so [first_true] finds the first such step [m];
        the stay lemma keeps the controller in [CtlApply] for all steps < m;
        at step m the [CtlApply -> CtlFree1] transition fires. *)
    Lemma apply_to_free1 (s : IB.t) :
      IB.Ctrl.cu_ctl s = CtlApply ->
      IB.Ctrl.cu_proto s = IB.Ctrl.PLNone ->
      Processor.done (IB.Ctrl.cu_proc s) = false ->
      exists n, 0 < n /\
        n <= Processor.cycle_bound (IB.Ctrl.cu_proc s) /\
        (forall k, k < n -> IB.Ctrl.cu_ctl (iter IB.step k s) = CtlApply) /\
        IB.Ctrl.cu_ctl (iter IB.step n s) = CtlFree1 /\
        IB.Ctrl.cu_proto (iter IB.step n s) =
          IB.Ctrl.PLFree (IB.Ctrl.init_free_proto (iter IB.step n s)).
    Proof.
      intros Hctl Hproto Hpd.
      (* Processor.progress: done becomes true within CB_P cycles. *)
      pose proof (Processor.progress (IB.Ctrl.cu_proc s) Hpd) as Hprog.
      destruct Hprog as [n0 [Hn0le Hn0]].
      (* P j = the processor's done window at processor step j. *)
      set (P := fun j : nat => Processor.done (iter Processor.step j (IB.Ctrl.cu_proc s))).
      assert (H0 : P 0 = false).
      { unfold P. cbn. exact Hpd. }
      assert (Hpn0 : P n0 = true).
      { unfold P. exact Hn0. }
      (* P is monotone (done_sticky). *)
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        pose proof (Processor.done_sticky (iter Processor.step k (IB.Ctrl.cu_proc s)) Hpk) as Hst.
        unfold P.
        assert (Hiter : Processor.done (iter Processor.step (S k) (IB.Ctrl.cu_proc s))
                     = Processor.done (Processor.step (iter Processor.step k (IB.Ctrl.cu_proc s)))).
        {
          rewrite (iter_S _ Processor.step k (IB.Ctrl.cu_proc s)).
          rewrite (iter_comm _ Processor.step k (IB.Ctrl.cu_proc s)).
          reflexivity. }
        rewrite Hiter.
        exact Hst. }
      pose proof (IG.first_true P n0 Hmono H0 Hpn0) as Hfirst.
      destruct Hfirst as [m [Hm [Hpm Hj]]].
      (* m > 0: P m = true and P 0 = false. *)
      assert (Hmneq0 : m <> 0).
      { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
      assert (Hmpos : 0 < m). { lia. }
      (* Stay: controller in CtlApply for all steps <= m - 1. *)
      assert (Hdone_false : forall j, j <= m - 1 -> Processor.done (iter Processor.step j (IB.Ctrl.cu_proc s)) = false).
      { intros j Hjle.
        assert (Hjlt : j < m). { lia. }
        pose proof (Hj j Hjlt) as HjP.
        unfold P in HjP.
        exact HjP. }
      pose proof (apply_stay_when_notdone s (m - 1) Hctl Hproto Hdone_false) as Hstay.
      (* Stay property: forall k, k < m -> cu_ctl (iter step k s) = CtlApply. *)
      assert (Hstay_lt : forall k, k < m -> IB.Ctrl.cu_ctl (iter IB.step k s) = CtlApply).
      { intros k Hk.
        assert (Hkle : k <= m - 1). { lia. }
        pose proof (Hstay k Hkle) as Hsk.
        exact (proj1 Hsk). }
      (* At step m - 1: the controller is CtlApply and proto is PLNone. *)
      assert (Hm1le : m - 1 <= m - 1). { lia. }
      pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
      destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
      (* st = the state just before the transition. *)
      set (st := iter IB.step (m - 1) s).
      (* cu_drive st is still in CtlApply. *)
      assert (Hdrive : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive st) = CtlApply).
      { change (IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive st))
        with (IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive (iter IB.step (m - 1) s))).
        unfold IB.Ctrl.cu_drive.
        rewrite Hctl_m1, Hproto_m1.
        cbn. reflexivity. }
      (* The processor is done at the driven state. *)
      assert (Hdone_true : IB.Ctrl.ctl_apply_done (IB.Ctrl.cu_drive st) = true).
      { unfold IB.Ctrl.ctl_apply_done.
        assert (Hred_drive : IB.Ctrl.cu_proc (IB.Ctrl.cu_drive st)
                           = Processor.step (IB.Ctrl.cu_proc st)).
        { change (IB.Ctrl.cu_proc (IB.Ctrl.cu_drive st))
          with (IB.Ctrl.cu_proc (IB.Ctrl.cu_drive (iter IB.step (m - 1) s))).
          change (Processor.step (IB.Ctrl.cu_proc st))
          with (Processor.step (IB.Ctrl.cu_proc (iter IB.step (m - 1) s))).
          unfold IB.Ctrl.cu_drive.
          rewrite Hctl_m1, Hproto_m1.
          cbn. reflexivity. }
        rewrite Hred_drive.
        assert (Hen : forall j, j < m - 1 -> Core.en_proc s j = true).
        { intros j Hj_lt.
          assert (Hj_le : j <= m - 1). { lia. }
          assert (Hjctl : IB.Ctrl.cu_ctl (iter IB.step j s) = CtlApply).
          { exact (proj1 (Hstay j Hj_le)). }
          assert (Hjproto : IB.Ctrl.cu_proto (iter IB.step j s) = IB.Ctrl.PLNone).
          { exact (proj2 (Hstay j Hj_le)). }
          unfold Core.en_proc.
          change (Core.cu_sig s j) with (iter IB.step j s).
          rewrite Hjctl, Hjproto.
          cbn. reflexivity. }
        pose proof (Core.wiring_all_true_proc s (m - 1) Hen) as Hsig.
        change (Processor.done (Processor.step (IB.Ctrl.cu_proc st)))
        with (Processor.done (Processor.step (IB.Ctrl.cu_proc (Core.cu_sig s (m - 1))))).
        rewrite (Core.wiring_proc s (m - 1)).
        rewrite Hsig.
        assert (HstepS : Processor.step (iter Processor.step (m - 1) (IB.Ctrl.cu_proc s))
                      = iter Processor.step m (IB.Ctrl.cu_proc s)).
        { assert (HmS : m = S (m - 1)). { lia. }
          assert (Hrhs : iter Processor.step m (IB.Ctrl.cu_proc s)
                       = iter Processor.step (S (m - 1)) (IB.Ctrl.cu_proc s)).
          { rewrite HmS at 1. reflexivity. }
          rewrite Hrhs.
          cbn.
          rewrite (iter_comm _ Processor.step (m - 1) (IB.Ctrl.cu_proc s)).
          reflexivity. }
        rewrite HstepS.
        unfold P in Hpm.
        exact Hpm. }
      (* iter step m s = step st (m = S (m-1), by iter_S + iter_comm). *)
      assert (Hmstep : iter IB.step m s = IB.step st).
      { assert (HmS : m = S (m - 1)). { lia. }
        rewrite HmS.
        rewrite (iter_S _ IB.step (m - 1) s).
        rewrite (iter_comm _ IB.step (m - 1) s).
        reflexivity. }
      exists m.
      (* 0 < m. *)
      constructor.
      exact Hmpos.
      (* m <= Processor.cycle_bound (cu_proc s). *)
      constructor.
      apply Nat.le_trans with n0.
      exact Hm.
      exact Hn0le.
      (* Stay property. *)
      constructor.
      exact Hstay_lt.
      (* cu_ctl (iter step m s) = CtlFree1. *)
      constructor.
      rewrite Hmstep.
      rewrite (step_ctl st).
      unfold IB.Ctrl.ctl_next_phase.
      rewrite Hdrive.
      cbn.
      rewrite Hdone_true.
      cbn.
      reflexivity.
      (* cu_proto (iter step m s) = PLFree (init_free_proto (iter step m s)). *)
      rewrite Hmstep.
      rewrite (IB.step_apply_eval st Hdrive).
      rewrite Hdone_true.
      cbn.
      (* LHS = PLFree (init_free_proto (cu_drive st)).
         RHS = PLFree (init_free_proto (step st)).
         Unfold step st to mkCuState ... and reduce. *)
      unfold IB.step, Core.step.
      cbn.
      reflexivity.
    Qed.

    (** [alloc1_stay_when_waiting1]: while the alloc protocol's aux state is
        not [AllocDone] (i.e. [pa_is_allocdone = false]) along the
        [alloc_traj] trajectory (from the entry joint state [ast], live
        allocator [cu_alloc s]), the composite controller stays in
        [CtlAlloc]. The [CtlAlloc -> CtlAlloc] transition is gated on
        [ctl_alloc_done], which equals [pa_is_allocdone] of the driven joint
        state; so the transition cannot fire while the aux is not [AllocDone].
        Clone of [free1_stay_when_pending] for the Alloc protocol. *)
    Lemma alloc1_stay_when_waiting1 (s : IB.IA.t) (ast : IB.IA.Ctrl.PA.state) (k : nat) :
      IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
      IB.IA.Ctrl.cu_proto s = IB.IA.Ctrl.PLAlloc ast ->
      (forall j, j <= k -> IB.IA.pa_is_allocdone (fst (IB.IA.alloc_traj ast (IB.IA.Ctrl.cu_alloc s) j)) = false) ->
      (forall j, j <= k -> IB.IA.Ctrl.cu_ctl (iter IB.IA.step j s) = CtlAlloc).
    Proof.
      intros Hctl Hproto Haux.
      induction k as [| k' IH].
      - (* k = 0: the controller is in CtlAlloc at step 0. *)
        intros j Hj.
        assert (Hj0 : j = 0). { lia. }
        subst j.
        assumption.
      - (* k = S k'. *)
        assert (Hauxk : forall j, j <= k' ->
                        IB.IA.pa_is_allocdone (fst (IB.IA.alloc_traj ast (IB.IA.Ctrl.cu_alloc s) j)) = false).
        { intros jj Hjj. apply Haux. lia. }
        intros j Hj.
        assert (Hj' : j <= k' \/ j = S k'). { lia. }
        destruct Hj' as [Hjle | HjS].
        + (* j <= k': use the IH. *)
          exact (IH Hauxk j Hjle).
        + (* j = S k': the controller is in CtlAlloc at step k' and does not
             advance (the aux is Waiting1 at step S k'). *)
          subst j.
          assert (Hstayk : IB.IA.Ctrl.cu_ctl (iter IB.IA.step k' s) = CtlAlloc).
          { exact (IH Hauxk k' (le_n k')). }
          pose proof (Core.joint_wiring_alloc s ast k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
            as Hbridge.
          repeat (rewrite let_pair_eq in Hbridge).
          cbn in Hbridge.
          destruct Hbridge as [Hproto' Halloc'].
          change (Core.cu_sig s k') with (iter IB.IA.step k' s) in Hproto'.
          change (Core.cu_sig s k') with (iter IB.IA.step k' s) in Halloc'.
          assert (Hpr : IB.IA.Ctrl.cu_proto (IB.IA.Ctrl.cu_drive (iter IB.IA.step k' s))
                     = IB.IA.Ctrl.PLAlloc (fst (IB.IA.alloc_traj ast (IB.IA.Ctrl.cu_alloc s) (S k')))).
          { unfold IB.IA.Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            rewrite Halloc'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (Hnotdone : IB.IA.Ctrl.ctl_alloc_done (IB.IA.Ctrl.cu_drive (iter IB.IA.step k' s)) = false).
          { unfold IB.IA.Ctrl.ctl_alloc_done, IB.IA.Ctrl.alloc_aux, IB.IA.pa_is_allocdone.
            rewrite Hpr.
            cbn.
            rewrite <- (IB.IA.alloc_traj_S ast (IB.IA.Ctrl.cu_alloc s) k').
            apply Haux. lia. }
          assert (Hph : IB.IA.Ctrl.cu_ctl (IB.IA.Ctrl.cu_drive (iter IB.IA.step k' s)) = CtlAlloc).
          { unfold IB.IA.Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          rewrite (iter_S _ IB.IA.step k' s).
          rewrite (iter_comm _ IB.IA.step k' s).
          rewrite (IB.step_alloc_eval (iter IB.IA.step k' s) Hph).
          rewrite Hnotdone.
          cbn.
          exact Hph.
    Qed.

    (** [alloc2_stay_when_waiting2]: while the second alloc protocol's aux is
        not [AllocDone], the controller stays in
        [CtlAlloc]. Clone of [free2_stay_when_pending] for the Alloc
        protocol. *)
    Lemma alloc2_stay_when_waiting2 (s : IB.IA.t) (ast : IB.IA.Ctrl.PA.state) (k : nat) :
      IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
      IB.IA.Ctrl.cu_proto s = IB.IA.Ctrl.PLAlloc ast ->
      (forall j, j <= k -> IB.IA.pa_is_allocdone (fst (IB.IA.alloc_traj ast (IB.IA.Ctrl.cu_alloc s) j)) = false) ->
      (forall j, j <= k -> IB.IA.Ctrl.cu_ctl (iter IB.IA.step j s) = CtlAlloc).
    Proof.
      intros Hctl Hproto Haux.
      induction k as [| k' IH].
      - (* k = 0: the controller is in CtlAlloc at step 0. *)
        intros j Hj.
        assert (Hj0 : j = 0). { lia. }
        subst j.
        assumption.
      - (* k = S k'. *)
        assert (Hauxk : forall j, j <= k' ->
                        IB.IA.pa_is_allocdone (fst (IB.IA.alloc_traj ast (IB.IA.Ctrl.cu_alloc s) j)) = false).
        { intros jj Hjj. apply Haux. lia. }
        intros j Hj.
        assert (Hj' : j <= k' \/ j = S k'). { lia. }
        destruct Hj' as [Hjle | HjS].
        + (* j <= k': use the IH. *)
          exact (IH Hauxk j Hjle).
        + (* j = S k': the controller is in CtlAlloc at step k' and does not
             advance (the aux is not Ready at step S k'). *)
          subst j.
          assert (Hstayk : IB.IA.Ctrl.cu_ctl (iter IB.IA.step k' s) = CtlAlloc).
          { exact (IH Hauxk k' (le_n k')). }
          pose proof (Core.joint_wiring_alloc s ast k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
            as Hbridge.
          repeat (rewrite let_pair_eq in Hbridge).
          cbn in Hbridge.
          destruct Hbridge as [Hproto' Halloc'].
          change (Core.cu_sig s k') with (iter IB.IA.step k' s) in Hproto'.
          change (Core.cu_sig s k') with (iter IB.IA.step k' s) in Halloc'.
          assert (Hpr : IB.IA.Ctrl.cu_proto (IB.IA.Ctrl.cu_drive (iter IB.IA.step k' s))
                     = IB.IA.Ctrl.PLAlloc (fst (IB.IA.alloc_traj ast (IB.IA.Ctrl.cu_alloc s) (S k')))).
          { unfold IB.IA.Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            rewrite Halloc'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (Hnotdone : IB.IA.Ctrl.ctl_alloc_done (IB.IA.Ctrl.cu_drive (iter IB.IA.step k' s)) = false).
          { unfold IB.IA.Ctrl.ctl_alloc_done, IB.IA.Ctrl.alloc_aux, IB.IA.pa_is_allocdone.
            rewrite Hpr.
            cbn.
            rewrite <- (IB.IA.alloc_traj_S ast (IB.IA.Ctrl.cu_alloc s) k').
            apply Haux. lia. }
          assert (Hph : IB.IA.Ctrl.cu_ctl (IB.IA.Ctrl.cu_drive (iter IB.IA.step k' s)) = CtlAlloc).
          { unfold IB.IA.Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          rewrite (iter_S _ IB.IA.step k' s).
          rewrite (iter_comm _ IB.IA.step k' s).
          rewrite (IB.step_alloc_eval (iter IB.IA.step k' s) Hph).
          rewrite Hnotdone.
          cbn.
          exact Hph.
    Qed.

    (** [pa_aux_w0_step_to_w1]: one [PA.pstep] from the two-size entry aux
        [Allocating (0, 1 :: 1 :: nil)] reaches progress >= 1 **iff** the phase
        is [Done] and the response is [AOk], in which case the aux becomes
        [Allocating (1, 1 :: nil)] (the first size consumed). This is the only
        one-step transition that raises the done-count from 0 to 1: the
        [CheckReady]/[Request]/[Wait] phases apply [Rq.step] (the identity on a
        non-empty size list, holding the count at 0), and the [Done] phase
        applies [Rq.consume], which raises the count only on [AOk] (holding it
        on [AOom]/[None]). *)
    Lemma pa_aux_w0_step_to_w1 (ast : IB.IA.Ctrl.PA.state) (live : Alloc.t) :
      IB.IA.pa_aux ast = Allocating (0, 1 :: 1 :: nil) ->
      IB.IA.pa_is_waiting2 (fst (IB.IA.Ctrl.PA.pstep ast live)) = true ->
      IB.IA.pa_aux (fst (IB.IA.Ctrl.PA.pstep ast live)) = Allocating (1, 1 :: nil)
      /\ fst (fst ast) = Done.
    Proof.
      intros Haux0 Hwait.
      destruct ast as [[ph rq] alloc0].
      cbn in Haux0.
      subst rq.
      destruct ph as [ | | | ].
      + (* CheckReady: aux' = step (0, [1,1]) = (0, [1,1]); progress 0 < 1. *)
        exfalso.
        unfold IB.IA.pa_is_waiting2, IB.IA.Ctrl.PA.pstep in Hwait.
        cbn in Hwait.
        discriminate Hwait.
      + (* Request: aux' = step (0, [1,1]) = (0, [1,1]); progress 0 < 1. *)
        exfalso.
        unfold IB.IA.pa_is_waiting2, IB.IA.Ctrl.PA.pstep in Hwait.
        cbn in Hwait.
        discriminate Hwait.
      + (* Wait: aux' = step (0, [1,1]) = (0, [1,1]); progress 0 < 1. *)
        exfalso.
        unfold IB.IA.pa_is_waiting2, IB.IA.Ctrl.PA.pstep in Hwait.
        cbn in Hwait.
        discriminate Hwait.
      + (* Done: aux' = consume (0, [1,1]) resp if out = Some resp, else (0, [1,1]).
           Only the AOk consumption reaches progress 1; the rest stay at 0. *)
        destruct (IB.IA.Ctrl.PA.Rp.out live (Some 1)) as [resp |] eqn:Hout.
        - (* Some resp. *)
          destruct resp as [b |].
          * (* AOk: aux' = consume (0, [1,1]) (AOk b) = (1, [1]); phase = Done. *)
            split.
            { unfold IB.IA.Ctrl.PA.pstep. cbn. rewrite Hout. cbn. reflexivity. }
            { reflexivity. }
          * (* AOom: aux' = (0, [1,1]); progress 0 < 1. *)
            exfalso.
            unfold IB.IA.pa_is_waiting2, IB.IA.Ctrl.PA.pstep in Hwait.
            cbn in Hwait.
            rewrite Hout in Hwait.
            cbn in Hwait.
            discriminate Hwait.
        - (* None: aux' = (0, [1,1]); progress 0 < 1. *)
          exfalso.
          unfold IB.IA.pa_is_waiting2, IB.IA.Ctrl.PA.pstep in Hwait.
          cbn in Hwait.
          rewrite Hout in Hwait.
          cbn in Hwait.
          discriminate Hwait.
    Qed.

    (** [pa_aux_checkready_allocating2_step_to_done]: from a [CheckReady] phase
        whose aux is [Allocating (2, [])] (both agents allocated, the size list
        exhausted), one [pstep] finalizes the aux to [AllocDone 2]: the
        [CheckReady -> Request] transition applies [Rq.step], and
        [step (Allocating (n, nil)) = AllocDone n]. This is the
        [CtlAlloc -> CtlReduce] exit step for the second alloc protocol
        (issue #76). *)
    Lemma pa_aux_checkready_allocating2_step_to_done (ast : IB.IA.Ctrl.PA.state) (live : Alloc.t) :
      fst (fst ast) = CheckReady ->
      IB.IA.pa_aux ast = Allocating (2, nil) ->
      IB.IA.pa_is_allocdone (fst (IB.IA.Ctrl.PA.pstep ast live)) = true.
    Proof.
      intros Hph Haux2.
      destruct ast as [[ph rq] alloc0].
      cbn in Hph.
      subst ph.
      cbn in Haux2.
      subst rq.
      unfold IB.IA.pa_is_allocdone, IB.IA.Ctrl.PA.pstep.
      cbn.
      reflexivity.
    Qed.


End MakeInfraStayProg.
