(**
 * CUReduce — the [CtlReduce] phase functor ([MakeReduce]).
 *
 * Entry: [Inf.Core.well_configured] and [Inf.Ctrl.cu_ctl s = CtlReduce].
 * Exit: a [completed_reduction] within [Inf.Core.global_cycle_bound].
 * Discharges [unit_progress_CtlReduce], via the local tight form
 * [reduce_suffix_tight]. Reuses [Inf]'s [Ctrl] / [step] / [Core] and
 * [CUHelpers] ([H]) for the Apply/Free tail.
 *)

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
Require Import MemContents.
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
    (ap_mem_cfg : MemCfg) (ApMem : Mem.MemorySig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
    (mem_cfg : MemCfg)
    (MemClk : LamaGraph.Arch.Mem.MemorySig clk mem_cfg) (Dec : DecodeSig ctx mem_cfg)
    (Loader : LoaderSig clk ctx mem_cfg MemClk Dec)
    (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
    (Processor : ReductionResultProcessorSig clk ctx mem_cfg MemClk Dec
                     ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (Rhs : RhsShapeSig clk ctx)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
    (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs)
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer
         Processor Rhs agent_size agent_tag align).
   Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.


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
    pose proof (bounded_first_witness P n0 Hpn0) as Hfirst.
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
        rewrite (iter_step _ Inf.step (m - 1) s).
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
      { exact (iter_step _ Inf.step n' s). }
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
      { exact (iter_step _ Inf.step n' s). }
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
             (Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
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
    exists d st0,
      Inf.Ctrl.cu_proc (iter Inf.step n s) = Processor.init d st0.
  Proof.
    intros Hctl Hstay Hctln.
    destruct n as [| n'].
    - cbn in Hctln. rewrite Hctl in Hctln. discriminate Hctln.
    - assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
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
          exists (Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive (iter Inf.step n' s))).
          reflexivity.
        * rewrite Hiter_S. rewrite Hproc_seed.
          rewrite (Inf.Ctrl.seed_proc_none (Inf.Ctrl.cu_drive (iter Inf.step n' s)) Hres).
          exists {| ad_nodes := nil; ad_rewire := nil |}.
          exists (Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive (iter Inf.step n' s))).
          reflexivity.
      + (* No transition: the driven state is in CtlReduce, not CtlApply. *)
        cbn in Hctln. rewrite Hctl_drive in Hctln. discriminate Hctln.
  Qed.

  Lemma reduce_suffix_tight (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= (Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                   + S (Processor.init_cycle_bound) * S (MemClk.write_cap)
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))
                   + 7) /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc [Hpf [Hpf2 [Hproto [Hpa [Hinit [Hwr [Hrd Hparts]]]]]]]]]].
    (* First leg: [CtlReduce -> CtlApply]. *)
    pose proof (reduce_progress_stay s Hwc_orig Hctl Hproto) as Hr.
    destruct Hr as [n1 Hrest_r].
    destruct Hrest_r as [Hn1 Hrest_r2].
    destruct Hrest_r2 as [Hstay Hctl1].
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlApply). { exact Hctl1. }
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    { exact (reduce_exit_proto_none s n1 Hctl Hproto Hstay Hctl1). }
    pose proof (reduce_alloc_proc_invariant_lt s n1 Hctl Hstay) as Halloc_s1.
    assert (Hmem_s1 : Inf.Ctrl.cu_mem s1 = Inf.Ctrl.cu_mem s).
    { unfold s1. apply (H.iter_mem_carry s n1).
      intros k Hk. rewrite (Hstay k Hk). split; discriminate. }
    assert (Hwr_s1 : MemClk.in_flight_write (Inf.Ctrl.cu_mem s1) = false).
    { rewrite Hmem_s1. exact Hwr. }
    assert (Hrd_s1 : MemClk.in_flight_read (Inf.Ctrl.cu_mem s1) = false).
    { rewrite Hmem_s1. exact Hrd. }
    pose proof (reduce_exit_proc_init s n1 Hctl Hstay Hctl1) as Hinit_s1.
    destruct Hinit_s1 as [d0 [st0 Hinit_s1]].
    assert (Hproc_done_s1 : Processor.done (Inf.Ctrl.cu_proc s1) = false).
    { change (Processor.done (Inf.Ctrl.cu_proc (iter Inf.step n1 s)) = false).
      rewrite Hinit_s1. exact (Processor.init_done_false d0 st0). }
    assert (Hcb_s1 : Processor.cycle_bound (Inf.Ctrl.cu_proc s1) true
                     <= Processor.init_cycle_bound).
    { change (Processor.cycle_bound (Inf.Ctrl.cu_proc (iter Inf.step n1 s)) true
              <= Processor.init_cycle_bound).
      rewrite Hinit_s1. exact (Processor.cycle_bound_init d0 st0). }
    (* Second leg: [CtlApply -> CtlFree1]. *)
    pose proof (Inf.apply_to_free1 s1 d0 st0 Hctl_s1 Hproto_s1 Hinit_s1) as Hatf.
    destruct Hatf as [n2 Hrest_atf].
    destruct Hrest_atf as [Hn2pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn2 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay2 Hrest_atf4].
    destruct Hrest_atf4 as [Hctl2 Hproto_atf].
    assert (Hinit_s1' : Inf.Ctrl.cu_proc s1 = Processor.init d0 st0). { exact Hinit_s1. }
    rewrite <- Hinit_s1' in Hn2.
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree1). { exact Hctl2. }
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s2 = Inf.Ctrl.cu_alloc s1).
    { exact (H.apply_alloc_invariant_lt s1 n2 Hctl_s1 Hstay2). }
    assert (Halloc_s1_eq : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s). { exact Halloc_s1. }
    assert (Hparts_s2 : Inf.Core.parts_reachable s2).
    { exact (H.parts_reachable_iter s1 n2 (H.parts_reachable_iter s n1 Hparts)). }
    destruct Hparts_s2 as [Hreach_alloc [Hreach_stor Hreach_rhs]].
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    { wc_reestablish s2 Hctl_s2.
      all: try (wc_close s2 Halloc_unchanged Halloc_s1_eq).
      - assert (Hq : MemClk.in_flight_write (Inf.Ctrl.cu_mem s2) = false /\
                     MemClk.in_flight_read (Inf.Ctrl.cu_mem s2) = false).
        { unfold s2. apply (H.apply_exit_mem_quiescent s1 d0 st0 n2 Hctl_s1 Hproto_s1 Hinit_s1' Hwr_s1 Hrd_s1 Hstay2 Hctl2). }
        exact (proj1 Hq).
      - assert (Hq : MemClk.in_flight_write (Inf.Ctrl.cu_mem s2) = false /\
                     MemClk.in_flight_read (Inf.Ctrl.cu_mem s2) = false).
        { unfold s2. apply (H.apply_exit_mem_quiescent s1 d0 st0 n2 Hctl_s1 Hproto_s1 Hinit_s1' Hwr_s1 Hrd_s1 Hstay2 Hctl2). }
        exact (proj2 Hq). }
    (* The [CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle] tail is
       [H.free1_suffix]; the allocator is unchanged from [s], so its two
       [PF] bounds are dominated by [PF] at [cu_alloc s]. *)
    pose proof (H.free1_suffix s2 Hwc_s2 Hctl_s2) as [n3 [Hn3_pos [Hn3 Hend_s2]]].
    assert (Halloc_s2_A0 : Inf.Ctrl.cu_alloc s2 = Inf.Ctrl.cu_alloc s).
    { rewrite Halloc_unchanged. rewrite Halloc_s1_eq. reflexivity. }
    assert (Hstep_le : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))
                       <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
    { rewrite Halloc_s2_A0.
      exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s) None None None (Some (0, 0))). }
    assert (Hpf_le : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))
                     <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
    { rewrite Halloc_s2_A0. lia. }
    assert (Hwl : Processor.write_bound (Inf.Ctrl.cu_mem s1) d0 <= MemClk.write_cap).
    { unfold Processor.write_bound.
      induction (Processor.encode d0) as [| aw rest IH]; simpl.
      - lia.
      - pose proof (MemClk.cycle_bound_write_le (Inf.Ctrl.cu_mem s1) aw) as Haw. lia. }
    assert (Hprod : S (Processor.cycle_bound (Inf.Ctrl.cu_proc s1) true)
                    * S (Processor.write_bound (Inf.Ctrl.cu_mem s1) d0)
                    <= S (Processor.init_cycle_bound) * S (MemClk.write_cap)).
    { apply Nat.mul_le_mono; lia. }
    assert (Hbound : n1 + n2 + n3 <= Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                     + S (Processor.init_cycle_bound) * S (MemClk.write_cap)
                     + 2 * Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) + 7).
    { lia. }
    assert (Hendpoint : Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + n3) s) = CtlIdle).
    { assert (Hiter : iter Inf.step (n1 + n2 + n3) s = iter Inf.step n3 s2).
      { rewrite (iter_add2 _ Inf.step n1 n2 n3 s).
        change (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s))) with (iter Inf.step n3 s2).
        reflexivity. }
      rewrite Hiter. exact Hend_s2. }
    destruct (H.first_idle_completed s (n1 + n2 + n3)
                ltac:(rewrite Hctl; discriminate) ltac:(lia) Hendpoint) as [n [Hnle Hcomp]].
    exists n. split.
    - eapply Nat.le_trans; [exact Hnle | exact Hbound].
    - exact Hcomp.
  Qed.

  Lemma unit_progress_CtlReduce (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* [unit_progress_CtlReduce] is [reduce_suffix_tight] plus the
       [tight <= global_cycle_bound] discharge (the reducer bound is capped
       by [Reducer.init_cycle_bound] via the [Reducer.init] pinning in
       [well_configured], and the [PF] bound at [cu_alloc s] is capped by
       [Alloc.init_cycle_bound] via [Alloc.cycle_bound_reachable_le] on
       [parts_reachable]). *)
    destruct (reduce_suffix_tight s Hwc Hctl) as [n [Hn Hcomp]].
    exists n. split.
    - assert (Hparts : Inf.Core.parts_reachable s).
      { pose proof Hwc as Hwc'. unfold Inf.Core.well_configured in Hwc'.
        rewrite Hctl in Hwc'. cbn in Hwc'.
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        exact Hwc'. }
      assert (Hcb_red : Reducer.cycle_bound (Inf.Ctrl.cu_red s) <= Reducer.init_cycle_bound).
      { pose proof Hwc as Hwc'. unfold Inf.Core.well_configured in Hwc'.
        rewrite Hctl in Hwc'. cbn in Hwc'.
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [_ Hwc']. destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [_ Hwc'].
        destruct Hwc' as [[pa1 [pa2 [ba Hred_eq]]] Hrest].
        rewrite Hred_eq. exact (Reducer.cycle_bound_init pa1 pa2 ba). }
      unfold Inf.Core.global_cycle_bound.
      assert (Hpf_cap : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))
                         <= Alloc.init_cycle_bound).
      { unfold Inf.Ctrl.PF.Rp.cycle_bound.
        exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) (proj1 Hparts)
                 None (Some (0, 0))). }
      lia.
    - exact Hcomp.
  Qed.


End MakeReduce.
