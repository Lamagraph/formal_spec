Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import ClockDomain.
Require Import Util.
Require Import LamaGraph.Arch.Tactics.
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
Require Import Infra.
Require Import CUHelpers.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeReduce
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
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
         proc_cfg Wr Bridge Processor Rhs agent_size agent_tag align).
   Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor Rhs agent_size agent_tag align Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Lemma reduce_progress_stay (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    exists n,
      n <= Reducer.cycle_bound (Inf.Ctrl.cu_red s)
      /\ (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce)
      /\ Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlApply.
  Proof.
    intros Hwc Hctl Hproto.
    (* Extract the CtlReduce preconditions from Inf.Core.well_configured. *)
    unfold Inf.Core.well_configured in Hwc.
    cbn in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc _]]].
    (* Reducer.progress: done becomes true within CB_R cycles. *)
    pose proof (Reducer.progress (Inf.Ctrl.cu_red s) Hbusy) as Hprog.
    destruct Hprog as [n0 [Hn0le Hn0]].
    (* P j = the reducer's done window at reducer step j. *)
    set (P := fun j : nat => Reducer.done (iter Reducer.step j (Inf.Ctrl.cu_red s))).
    assert (H0 : P 0 = false).
    { unfold P. cbn. exact Hdone0. }
    assert (Hpn0 : P n0 = true).
    { unfold P. exact Hn0. }
    (* P is monotone (done_sticky). *)
    assert (Hmono : forall k, P k = true -> P (S k) = true).
    { intros k Hpk.
      pose proof (Reducer.done_sticky (iter Reducer.step k (Inf.Ctrl.cu_red s)) Hpk) as Hst.
      unfold P.
      assert (Hiter : Reducer.done (iter Reducer.step (S k) (Inf.Ctrl.cu_red s))
                   = Reducer.done (Reducer.step (iter Reducer.step k (Inf.Ctrl.cu_red s)))).
      { rewrite (iter_S _ Reducer.step k (Inf.Ctrl.cu_red s)).
        rewrite (iter_comm _ Reducer.step k (Inf.Ctrl.cu_red s)).
        reflexivity. }
      rewrite Hiter.
      exact Hst. }
    pose proof (Inf.first_true P n0 Hmono H0 Hpn0) as Hfirst.
    destruct Hfirst as [m [Hm [Hpm Hj]]].
    (* m > 0: P m = true and P 0 = false. *)
    assert (Hmneq0 : m <> 0).
    { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
    assert (Hmpos : 0 < m). { lia. }
    (* Stay: controller in CtlReduce for all steps <= m - 1. *)
    assert (Hdone_false : forall j, j <= m - 1 -> Reducer.done (iter Reducer.step j (Inf.Ctrl.cu_red s)) = false).
    { intros j Hjle.
      assert (Hjlt : j < m). { lia. }
      pose proof (Hj j Hjlt) as HjP.
      unfold P in HjP.
      exact HjP. }
    pose proof (Inf.reduce_stay_when_notdone s (m - 1) Hctl Hproto Hdone_false) as Hstay.
    assert (Hm1le : m - 1 <= m - 1). { lia. }
    pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
    destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
    (* At step m - 1: the transition fires (P m = true). *)
    exists m.
    split.
    - (* m <= CB_R *)
      lia.
    - split.
      + (* forall k, k < m -> Ctrl.cu_ctl (iter step k s) = CtlReduce *)
        intros k Hk.
        assert (Hkle : k <= m - 1). { lia. }
        exact (proj1 (Hstay k Hkle)).
      + (* cu_ctl (iter step m s) = CtlApply *)
        assert (Hdrive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (m - 1) s)) = CtlReduce).
        { unfold Inf.Ctrl.cu_drive.
          rewrite Hctl_m1, Hproto_m1.
          cbn. reflexivity. }
        assert (Hdone_true : Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive (iter Inf.step (m - 1) s)) = true).
        { unfold Inf.Ctrl.ctl_reduce_done.
          assert (Hred_drive : Inf.Ctrl.cu_red (Inf.Ctrl.cu_drive (iter Inf.step (m - 1) s))
                             = Reducer.step (Inf.Ctrl.cu_red (iter Inf.step (m - 1) s))).
          { unfold Inf.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            cbn. reflexivity. }
          rewrite Hred_drive.
          assert (Hen : forall j, j < m - 1 -> Inf.Core.en_red s j = true).
          { intros j Hj_lt.
            assert (Hj_le : j <= m - 1). { lia. }
            assert (Hjctl : Inf.Ctrl.cu_ctl (iter Inf.step j s) = CtlReduce).
            { exact (proj1 (Hstay j Hj_le)). }
            assert (Hjproto : Inf.Ctrl.cu_proto (iter Inf.step j s) = Inf.Ctrl.PLNone).
            { exact (proj2 (Hstay j Hj_le)). }
            unfold Inf.Core.en_red.
            change (Inf.Core.cu_sig s j) with (iter Inf.step j s).
            rewrite Hjctl, Hjproto.
            cbn. reflexivity. }
          pose proof (Inf.Core.wiring_all_true_red s (m - 1) Hen) as Hsig.
          change (iter Inf.step (m - 1) s) with (Inf.Core.cu_sig s (m - 1)).
          rewrite (Inf.Core.wiring_red s (m - 1)).
          2: { intros j' Hj'. exact (proj1 (Hstay j' Hj')). }
          rewrite Hsig.
          assert (HstepS : Reducer.step (iter Reducer.step (m - 1) (Inf.Ctrl.cu_red s))
                        = iter Reducer.step m (Inf.Ctrl.cu_red s)).
          { assert (HmS : m = S (m - 1)). { lia. }
            assert (Hrhs : iter Reducer.step m (Inf.Ctrl.cu_red s)
                         = iter Reducer.step (S (m - 1)) (Inf.Ctrl.cu_red s)).
            { rewrite HmS at 1. reflexivity. }
            rewrite Hrhs.
            cbn.
            rewrite (iter_comm _ Reducer.step (m - 1) (Inf.Ctrl.cu_red s)).
            reflexivity. }
          rewrite HstepS.
          unfold P in Hpm.
          exact Hpm. }
        (* Normalize iter step m s to step (iter step (m-1) s) (m = S (m-1)). *)
        assert (HmS2 : m = S (m - 1)). { lia. }
        rewrite HmS2 at 1.
        rewrite (iter_S _ Inf.step (m - 1) s).
        rewrite (iter_comm _ Inf.step (m - 1) s).
        rewrite (Inf.step_ctl (iter Inf.step (m - 1) s)).
        unfold Inf.Ctrl.ctl_next_phase.
        rewrite Hdrive.
        cbn.
        rewrite Hdone_true.
        cbn.
        reflexivity.
  Qed.

  Lemma reduce_alloc_proc_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Halloc'.
      (* Halloc' : cu_alloc (iter step n' s) = cu_alloc s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlReduce).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_alloc_proc_in_reduce (iter Inf.step n' s) Hctln') as Halloc_one.
      (* Halloc_one : cu_alloc (step (iter step n' s)) = cu_alloc (iter step n' s).
         The exit step seeds cu_proc, so no cu_proc conjunct is claimed. *)
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      rewrite Hiter_S. rewrite Halloc_one. exact Halloc'.
  Qed.

  Lemma reduce_exit_proto_none (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlApply ->
    Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLNone.
  Proof.
    intros Hctl Hproto Hstay Hctln.
    induction n as [| n' IH].
    - (* n = 0: Ctrl.cu_ctl (iter step 0 s) = CtlApply and Ctrl.cu_ctl s = CtlReduce. Contradiction. *)
      cbn in Hctln.
      rewrite Hctl in Hctln.
      discriminate Hctln.
    - (* n = S n'. *)
      (* iter step (S n') s = step (iter step n' s). *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      rewrite Hiter_S.
      rewrite Hiter_S in Hctln.
      (* Goal: Ctrl.cu_proto (step (iter step n' s)) = Ctrl.PLNone. *)
      (* Hctln : Ctrl.cu_ctl (step (iter step n' s)) = CtlApply. *)
      (* The previous state is in CtlReduce (stay fact). *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlReduce).
      { apply Hstay. lia. }
      (* cu_drive keeps the phase. *)
      assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlReduce).
      { rewrite <- Hctln'. exact (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). }
      (* step_reduce_eval: the step is the CtlReduce branch of cu_step. *)
      assert (Hstep_eq : Inf.step (iter Inf.step n' s) =
        if Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))
        then Inf.Ctrl.mkCuState CtlApply Inf.Ctrl.PLNone
             (Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.cu_red (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.seed_proc (Inf.Ctrl.cu_drive (iter Inf.step n' s))) (Inf.Ctrl.cu_rhs (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
        else Inf.Ctrl.cu_drive (iter Inf.step n' s)).
      { exact (Inf.step_reduce_eval (iter Inf.step n' s) Hctl_drive). }
      rewrite Hstep_eq.
      rewrite Hstep_eq in Hctln.
      (* Goal: Ctrl.cu_proto (if ctl_reduce_done ... then mkCuState CtlApply PLNone ... else cu_drive ...) = PLNone. *)
      (* Hctln : Ctrl.cu_ctl (if ctl_reduce_done ... then mkCuState CtlApply PLNone ... else cu_drive ...) = CtlApply. *)
      destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd.
      + (* Transition fired: the new state is mkCuState CtlApply PLNone ... *)
        cbn. reflexivity.
      + (* No transition: the new state is cu_drive (iter step n' s) (in CtlReduce). Contradiction. *)
        cbn in Hctln.
        rewrite Hctl_drive in Hctln.
        discriminate Hctln.
  Qed.

  Lemma reduce_exit_proc_init (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlApply ->
    exists d wr0 st0,
      Inf.Ctrl.cu_proc (iter Inf.step n s) = Processor.init d wr0 st0.
  Proof.
    intros Hctl Hstay Hctln.
    destruct n as [| n'].
    - cbn in Hctln. rewrite Hctl in Hctln. discriminate Hctln.
    - assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      rewrite Hiter_S in Hctln.
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlReduce).
      { apply Hstay. lia. }
      assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlReduce).
      { rewrite <- Hctln'. exact (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). }
      pose proof (Inf.step_reduce_eval (iter Inf.step n' s) Hctl_drive) as Hstep_eq.
      rewrite Hstep_eq in Hctln.
      destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd.
      + (* Transition fired: the entry processor is seed_proc of the driven state. *)
        assert (Hproc_seed : Inf.Ctrl.cu_proc (Inf.step (iter Inf.step n' s))
                            = Inf.Ctrl.seed_proc (Inf.Ctrl.cu_drive (iter Inf.step n' s))).
        { rewrite Hstep_eq. cbn. reflexivity. }
        destruct (Reducer.result (Inf.Ctrl.cu_red (Inf.Ctrl.cu_drive (iter Inf.step n' s)))) as [rr|] eqn:Hres.
        * rewrite Hiter_S. rewrite Hproc_seed.
          rewrite (Inf.Ctrl.seed_proc_result (Inf.Ctrl.cu_drive (iter Inf.step n' s)) rr Hres).
          exists (Inf.Ctrl.result_to_apply_desc rr).
          exists (Processor.wr_state (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step n' s)))).
          exists (Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive (iter Inf.step n' s))).
          reflexivity.
        * rewrite Hiter_S. rewrite Hproc_seed.
          rewrite (Inf.Ctrl.seed_proc_none (Inf.Ctrl.cu_drive (iter Inf.step n' s)) Hres).
          exists {| ad_nodes := nil; ad_rewire := nil |}.
          exists (Processor.wr_state (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step n' s)))).
          exists (Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive (iter Inf.step n' s))).
          reflexivity.
      + (* No transition: the driven state is in CtlReduce, not CtlApply. *)
        cbn in Hctln. rewrite Hctl_drive in Hctln. discriminate Hctln.
  Qed.

  Lemma reduce_suffix_tight (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= (Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                   + Processor.init_cycle_bound
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))
                   + 7) /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for reduce_progress_stay. *)
    assert (Hwc_orig : Inf.Core.well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from Inf.Core.well_configured (CtlReduce case: 8 conjuncts;
       the last is the Reducer.init pinning, discarded here -- only the
       PA quiescence conjunct Hpa is needed below). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc [Hpf [Hpf2 [Hproto [Hpa _]]]]]]].
    (* reduce_progress_stay: CtlReduce -> CtlApply (with bound + stay). *)
    pose proof (reduce_progress_stay s Hwc_orig Hctl Hproto) as Hr.
    destruct Hr as [n1 Hrest_r].
    destruct Hrest_r as [Hn1 Hrest_r2].
    destruct Hrest_r2 as [Hstay Hctl1].
    (* s1 = iter step n1 s is the CtlApply entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlApply).
    { exact Hctl1. }
    (* Carry-through facts at the CtlApply entry. *)
    (* Proto: PLNone at the CtlApply entry. *)
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    { exact (reduce_exit_proto_none s n1 Hctl Hproto Hstay Hctl1). }
    (* Alloc is preserved during CtlReduce; the exit step seeds cu_proc. *)
    pose proof (reduce_alloc_proc_invariant_lt s n1 Hctl Hstay) as Halloc_s1.
    pose proof (reduce_exit_proc_init s n1 Hctl Hstay Hctl1) as Hinit_s1.
    destruct Hinit_s1 as [d0 [wr0 [st0 Hinit_s1]]].
    (* Processor.done at the CtlApply entry: the seeded processor. *)
    assert (Hproc_done_s1 : Processor.done (Inf.Ctrl.cu_proc s1) = false).
    { change (Processor.done (Inf.Ctrl.cu_proc (iter Inf.step n1 s)) = false).
      rewrite Hinit_s1. exact (Processor.init_done_false d0 wr0 st0). }
    assert (Hcb_s1 : Processor.cycle_bound (Inf.Ctrl.cu_proc s1)
                     <= Processor.init_cycle_bound).
    { change (Processor.cycle_bound (Inf.Ctrl.cu_proc (iter Inf.step n1 s))
              <= Processor.init_cycle_bound).
      rewrite Hinit_s1. exact (Processor.cycle_bound_init d0 wr0 st0). }
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (Inf.apply_to_free1 s1 Hctl_s1 Hproto_s1 Hproc_done_s1) as Hatf.
    destruct Hatf as [n2 Hrest_atf].
    destruct Hrest_atf as [Hn2pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn2 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay2 Hrest_atf4].
    destruct Hrest_atf4 as [Hctl2 Hproto_atf].
    (* s2 = iter step n2 s1 is the CtlFree1 entry. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree1).
    { exact Hctl2. }
    (* The allocator is not driven during CtlApply (cu_drive only steps the processor). *)
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s2 = Inf.Ctrl.cu_alloc s1).
    { exact (H.apply_alloc_invariant_lt s1 n2 Hctl_s1 Hstay2). }
    (* cu_alloc s1 = cu_alloc s (the allocator is not driven during CtlReduce). *)
    assert (Halloc_s1_eq : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { exact Halloc_s1. }
    (* Carry-through: Inf.Core.well_configured s2 (at the CtlFree1 entry). *)
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    { wc_reestablish s2 Hctl_s2. all: wc_close s2 Halloc_unchanged Halloc_s1_eq. }
    (* Keep a copy of Hwc_s2 for free1_progress. *)
    assert (Hwc_s2_orig : Inf.Core.well_configured s2).
    { exact Hwc_s2. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s2)). *)
    unfold Inf.Core.well_configured in Hwc_s2.
    rewrite Hctl_s2 in Hwc_s2.
    cbn in Hwc_s2.
    destruct Hwc_s2 as [Hpa2 [Hpf2_2 [Hpf2_2_2 Hproto2]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s2 Hwc_s2_orig Hctl_s2 Hproto2) as Hf1.
    destruct Hf1 as [n3 Hrest1].
    destruct Hrest1 as [Hn3 Hrest2].
    destruct Hrest2 as [Hctl3 Hrest3].
    destruct Hrest3 as [Hn3pos Hs3_proto].
    destruct Hs3_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto3 Hrest6].
    destruct Hrest6 as [Haux3 Hrest7].
    destruct Hrest7 as [Hphase3 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s3 = iter step n3 s2 is the CtlFree2 entry. *)
    set (s3 := iter Inf.step n3 s2).
    assert (Hctl_s3 : Inf.Ctrl.cu_ctl s3 = CtlFree2).
    { exact Hctl3. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n3. *)
    assert (Hstay_s2 : forall k, k < n3 -> Inf.Ctrl.cu_ctl (iter Inf.step k s2) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n3 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n3). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s2 (Inf.Ctrl.init_free_proto s2) (n3 - 1)
                 Hctl_s2 Hproto2 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n3 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3). *)
    assert (Halloc_s3_traj :
      Inf.Ctrl.cu_alloc s3 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)).
    {
      pose proof (H.free1_exit_alloc_eq_traj s2 (Inf.Ctrl.init_free_proto s2) n3
                 Hctl_s2 Hproto2 Hstay_s2 Hn3pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s2) is held along the trajectory. *)
    pose proof (H.req_held_along_free_traj s2 n3 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s3) = false: the free port is quiescent at the CtlFree2 entry. *)
    assert (Hinflight_s3 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3) = false).
    {
      rewrite Halloc_s3_traj.
      set (frst0_s2 := Inf.Ctrl.init_free_proto s2).
      set (A0_s2 := Inf.Ctrl.cu_alloc s2).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s2 A0_s2 n3))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s2) = CheckReady).
      { change (frst0_s2) with (Inf.Ctrl.init_free_proto s2).
        cbn.
        reflexivity. }
      (* phase@n3 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase3). *)
      assert (Hph_n3 : fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))) = CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))).
        rewrite <- Hfrst0_eq.
        exact Hphase3. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s2) frst0_s2 A0_s2 n3
                 Hph0 Hpa2 Hpf2_2 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n3 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: Inf.Core.well_configured s3 (at the CtlFree2 entry). *)
    assert (Hwc_s3 : Inf.Core.well_configured s3).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s3.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s3) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s3)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3)).
        exact Hinflight_s3.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s3) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s3) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s3) None Hinflight_s3).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s3) with (Inf.Ctrl.cu_proto (iter Inf.step n3 s2)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n3 s2) = Inf.Ctrl.PLFree frst0').
        { exact Hproto3. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux3. }
        assert (Hc3 : fst (fst frst0') = CheckReady).
        { exact Hphase3. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s3 frst0' t Hwc_s3 Hctl_s3 Hproto3 Haux3 Hphase3) as Hf2.
    destruct Hf2 as [n4 [Hn4 Hctl4]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s4 := iter Inf.step n4 s3).
    assert (Hctl_s4 : Inf.Ctrl.cu_ctl s4 = CtlSave).
    { exact Hctl4. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s4) = CtlIdle).
    { exact (Inf.save_progress s4 Hctl_s4). }
    (* First idle at or before n1 + n2 + n3 + n4 + 1 is a completed reduction. *)
    assert (Hidle_total : Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + n3 + n4 + 1) s) = CtlIdle).
    { assert (Hiter : iter Inf.step (n1 + n2 + n3 + n4 + 1) s = Inf.step (iter Inf.step (n1 + n2 + n3 + n4) s)).
      { assert (Hadd : n1 + n2 + n3 + n4 + 1 = S (n1 + n2 + n3 + n4)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2 + n3 + n4) s).
        rewrite (iter_comm _ Inf.step (n1 + n2 + n3 + n4) s).
        reflexivity. }
      assert (Hiter2 : iter Inf.step (n1 + n2 + n3 + n4) s = s4).
      {
        rewrite (iter_add _ Inf.step (n1 + n2 + n3) n4 s).
        rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
        rewrite (iter_add _ Inf.step n1 n2 s).
        change (iter Inf.step n4 (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s)))) with (iter Inf.step n4 s3).
        change (iter Inf.step n4 s3) with s4.
        reflexivity. }
      rewrite Hiter, Hiter2.
      exact Hsave. }
    destruct (H.first_idle_completed s (n1 + n2 + n3 + n4 + 1)
                ltac:(rewrite Hctl; discriminate)
                ltac:(lia)
                Hidle_total) as [n [Hnle Hcomp]].
    exists n.
    split.
    - (* n <= bound: via Hnle and the total bound. *)
      apply Nat.le_trans with (n1 + n2 + n3 + n4 + 1).
      { exact Hnle. }
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.init_cycle_bound).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = A0 (the allocator is not driven during CtlReduce/CtlApply). *)
      assert (Halloc_s2_A0 : Inf.Ctrl.cu_alloc s2 = A0).
      { rewrite Halloc_unchanged. rewrite Halloc_s1_eq. reflexivity. }
      rewrite Halloc_s2_A0 in Hstep_mono0.
      (* cycle_bound (PF.Rp.step A0 None) <= cycle_bound A0 = X (the allocator is
         preserved through CtlReduce/CtlApply, so the free phase is at A0). *)
      assert (HT0 : T0 <= X).
      { unfold T0, X.
        rewrite Halloc_s2_A0.
        exact Hstep_mono0. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s3) None None None (Some (0, 0))). }
      (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3) (Halloc_s3_traj);
         the trajectory's cycle_bound decreases to cu_alloc s2, which equals A0. *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1, X.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s3_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s2_A0.
            reflexivity. }
      (* Bridge Hn2 to CBa: the seeded processor is capped by init_cycle_bound. *)
      assert (Hn2_cap : n2 <= CBa).
      { unfold CBa. eapply Nat.le_trans; [exact Hn2 | exact Hcb_s1]. }
      (* n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7).
      { lia. }
      (* CBr + CBa + T0 + T1 + 7 <= CBr + CBa + 2*X + 7 (since T0 <= X, T1 <= X). *)
      apply Nat.le_trans with (CBr + CBa + T0 + T1 + 7).
      exact Hbound.
      lia.
    - exact Hcomp.
  Qed.


  Lemma unit_progress_CtlReduce (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for reduce_progress_stay. *)
    assert (Hwc_orig : Inf.Core.well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from Inf.Core.well_configured (CtlReduce case: 8 conjuncts;
       the last pins cu_red s to Reducer.init form, used for the
       Reducer.init_cycle_bound cap at the final bound). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc [Hpf [Hpf2 [Hproto [Hpa [pa1 [pa2 [ba Hred_eq]]]]]]]]]].
    (* reduce_progress_stay: CtlReduce -> CtlApply (with bound + stay). *)
    pose proof (reduce_progress_stay s Hwc_orig Hctl Hproto) as Hr.
    destruct Hr as [n1 Hrest_r].
    destruct Hrest_r as [Hn1 Hrest_r2].
    destruct Hrest_r2 as [Hstay Hctl1].
    (* s1 = iter step n1 s is the CtlApply entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlApply).
    { exact Hctl1. }
    (* Carry-through facts at the CtlApply entry. *)
    (* Proto: PLNone at the CtlApply entry. *)
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    { exact (reduce_exit_proto_none s n1 Hctl Hproto Hstay Hctl1). }
    (* Alloc is preserved during CtlReduce; the exit step seeds cu_proc. *)
    pose proof (reduce_alloc_proc_invariant_lt s n1 Hctl Hstay) as Halloc_s1.
    pose proof (reduce_exit_proc_init s n1 Hctl Hstay Hctl1) as Hinit_s1.
    destruct Hinit_s1 as [d0 [wr0 [st0 Hinit_s1]]].
    (* Processor.done at the CtlApply entry: the seeded processor. *)
    assert (Hproc_done_s1 : Processor.done (Inf.Ctrl.cu_proc s1) = false).
    { change (Processor.done (Inf.Ctrl.cu_proc (iter Inf.step n1 s)) = false).
      rewrite Hinit_s1. exact (Processor.init_done_false d0 wr0 st0). }
    assert (Hcb_s1 : Processor.cycle_bound (Inf.Ctrl.cu_proc s1)
                     <= Processor.init_cycle_bound).
    { change (Processor.cycle_bound (Inf.Ctrl.cu_proc (iter Inf.step n1 s))
              <= Processor.init_cycle_bound).
      rewrite Hinit_s1. exact (Processor.cycle_bound_init d0 wr0 st0). }
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (Inf.apply_to_free1 s1 Hctl_s1 Hproto_s1 Hproc_done_s1) as Hatf.
    destruct Hatf as [n2 Hrest_atf].
    destruct Hrest_atf as [Hn2pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn2 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay2 Hrest_atf4].
    destruct Hrest_atf4 as [Hctl2 Hproto_atf].
    (* s2 = iter step n2 s1 is the CtlFree1 entry. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree1).
    { exact Hctl2. }
    (* The allocator is not driven during CtlApply (cu_drive only steps the processor). *)
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s2 = Inf.Ctrl.cu_alloc s1).
    { exact (H.apply_alloc_invariant_lt s1 n2 Hctl_s1 Hstay2). }
    (* cu_alloc s1 = cu_alloc s (the allocator is not driven during CtlReduce). *)
    assert (Halloc_s1_eq : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { exact Halloc_s1. }
    (* Carry-through: Inf.Core.well_configured s2 (at the CtlFree1 entry). *)
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    { wc_reestablish s2 Hctl_s2. all: wc_close s2 Halloc_unchanged Halloc_s1_eq. }
    (* Keep a copy of Hwc_s2 for free1_progress. *)
    assert (Hwc_s2_orig : Inf.Core.well_configured s2).
    { exact Hwc_s2. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s2)). *)
    unfold Inf.Core.well_configured in Hwc_s2.
    rewrite Hctl_s2 in Hwc_s2.
    cbn in Hwc_s2.
    destruct Hwc_s2 as [Hpa2 [Hpf2_2 [Hpf2_2_2 Hproto2]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s2 Hwc_s2_orig Hctl_s2 Hproto2) as Hf1.
    destruct Hf1 as [n3 Hrest1].
    destruct Hrest1 as [Hn3 Hrest2].
    destruct Hrest2 as [Hctl3 Hrest3].
    destruct Hrest3 as [Hn3pos Hs3_proto].
    destruct Hs3_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto3 Hrest6].
    destruct Hrest6 as [Haux3 Hrest7].
    destruct Hrest7 as [Hphase3 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s3 = iter step n3 s2 is the CtlFree2 entry. *)
    set (s3 := iter Inf.step n3 s2).
    assert (Hctl_s3 : Inf.Ctrl.cu_ctl s3 = CtlFree2).
    { exact Hctl3. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n3. *)
    assert (Hstay_s2 : forall k, k < n3 -> Inf.Ctrl.cu_ctl (iter Inf.step k s2) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n3 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n3). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s2 (Inf.Ctrl.init_free_proto s2) (n3 - 1)
                 Hctl_s2 Hproto2 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n3 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3). *)
    assert (Halloc_s3_traj :
      Inf.Ctrl.cu_alloc s3 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)).
    {
      pose proof (H.free1_exit_alloc_eq_traj s2 (Inf.Ctrl.init_free_proto s2) n3
                 Hctl_s2 Hproto2 Hstay_s2 Hn3pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s2) is held along the trajectory. *)
    pose proof (H.req_held_along_free_traj s2 n3 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s3) = false: the free port is quiescent at the CtlFree2 entry. *)
    assert (Hinflight_s3 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3) = false).
    {
      rewrite Halloc_s3_traj.
      set (frst0_s2 := Inf.Ctrl.init_free_proto s2).
      set (A0_s2 := Inf.Ctrl.cu_alloc s2).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s2 A0_s2 n3))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s2) = CheckReady).
      { change (frst0_s2) with (Inf.Ctrl.init_free_proto s2).
        cbn.
        reflexivity. }
      (* phase@n3 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase3). *)
      assert (Hph_n3 : fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))) = CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))).
        rewrite <- Hfrst0_eq.
        exact Hphase3. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s2) frst0_s2 A0_s2 n3
                 Hph0 Hpa2 Hpf2_2 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n3 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: Inf.Core.well_configured s3 (at the CtlFree2 entry). *)
    assert (Hwc_s3 : Inf.Core.well_configured s3).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s3.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s3) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s3)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3)).
        exact Hinflight_s3.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s3) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s3) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s3) None Hinflight_s3).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s3) with (Inf.Ctrl.cu_proto (iter Inf.step n3 s2)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n3 s2) = Inf.Ctrl.PLFree frst0').
        { exact Hproto3. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux3. }
        assert (Hc3 : fst (fst frst0') = CheckReady).
        { exact Hphase3. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s3 frst0' t Hwc_s3 Hctl_s3 Hproto3 Haux3 Hphase3) as Hf2.
    destruct Hf2 as [n4 [Hn4 Hctl4]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s4 := iter Inf.step n4 s3).
    assert (Hctl_s4 : Inf.Ctrl.cu_ctl s4 = CtlSave).
    { exact Hctl4. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s4) = CtlIdle).
    { exact (Inf.save_progress s4 Hctl_s4). }
    (* First idle at or before n1 + n2 + n3 + n4 + 1 is a completed reduction. *)
    assert (Hidle_total : Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + n3 + n4 + 1) s) = CtlIdle).
    { assert (Hiter : iter Inf.step (n1 + n2 + n3 + n4 + 1) s = Inf.step (iter Inf.step (n1 + n2 + n3 + n4) s)).
      { assert (Hadd : n1 + n2 + n3 + n4 + 1 = S (n1 + n2 + n3 + n4)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2 + n3 + n4) s).
        rewrite (iter_comm _ Inf.step (n1 + n2 + n3 + n4) s).
        reflexivity. }
      assert (Hiter2 : iter Inf.step (n1 + n2 + n3 + n4) s = s4).
      {
        rewrite (iter_add _ Inf.step (n1 + n2 + n3) n4 s).
        rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
        rewrite (iter_add _ Inf.step n1 n2 s).
        change (iter Inf.step n4 (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s)))) with (iter Inf.step n4 s3).
        change (iter Inf.step n4 s3) with s4.
        reflexivity. }
      rewrite Hiter, Hiter2.
      exact Hsave. }
    destruct (H.first_idle_completed s (n1 + n2 + n3 + n4 + 1)
                ltac:(rewrite Hctl; discriminate)
                ltac:(lia)
                Hidle_total) as [n [Hnle Hcomp]].
    exists n.
    split.
    - (* n <= bound: via Hnle and the total bound. *)
      apply Nat.le_trans with (n1 + n2 + n3 + n4 + 1).
      { exact Hnle. }
      unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.init_cycle_bound).
      set (AC := Inf.Core.alloc_chain A0 (Inf.Core.Ctrl.alloc_sizes s)).
      set (X := Inf.Core.Ctrl.PF.Rp.cycle_bound AC (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = A0 (the allocator is not driven during CtlReduce/CtlApply). *)
      assert (Halloc_s2_A0 : Inf.Ctrl.cu_alloc s2 = A0).
      { rewrite Halloc_unchanged. rewrite Halloc_s1_eq. reflexivity. }
      rewrite Halloc_s2_A0 in Hstep_mono0.
      assert (HT0 : T0 <= X).
      { unfold T0.
        rewrite Halloc_s2_A0.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        - exact Hstep_mono0.
        - exact (Inf.pf_cycle_bound_alloc_chain_mono A0 (Inf.Core.Ctrl.alloc_sizes s)). }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s3) None None None (Some (0, 0))). }
      (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3) (Halloc_s3_traj);
         the trajectory's cycle_bound decreases to cu_alloc s2, which equals A0. *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s3_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s2_A0.
            exact (Inf.pf_cycle_bound_alloc_chain_mono A0 (Inf.Core.Ctrl.alloc_sizes s)). }
      (* Bridge Hn2 to CBa: the seeded processor is capped by init_cycle_bound. *)
      assert (Hn2_cap : n2 <= CBa).
      { unfold CBa. eapply Nat.le_trans; [exact Hn2 | exact Hcb_s1]. }
      (* n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7).
      { lia. }
      (* CBr + CBa + T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      apply Nat.le_trans with (CBr + CBa + T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (CBr + CBa + X + X + 7).
      { lia. }
      (* CBr <= Reducer.init_cycle_bound: cu_red s is in Reducer.init form. *)
      assert (HCBr : CBr <= Reducer.init_cycle_bound).
      { unfold CBr. rewrite Hred_eq. exact (Reducer.cycle_bound_init pa1 pa2 ba). }
      lia.
    - exact Hcomp.
  Qed.

End MakeReduce.
