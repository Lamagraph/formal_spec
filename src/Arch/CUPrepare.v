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
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import Core.
Require Import Infra.
Require Import CUAlloc.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakePrepare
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
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
         proc_cfg Wr Processor Rhs agent_size agent_tag).
   Module A := CUAlloc.MakeAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor Rhs agent_size agent_tag Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

   Tactic Notation "cr_split" :=
     unfold Inf.Core.completed_reduction;
     split.

  Lemma prepare_red_proc_stor_alloc_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Halloc' [Hred' [Hproc' Hstor']]].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlPrepare).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_alloc_red_proc_stor_in_prepare (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Halloc_one [Hred_one [Hproc_one Hstor_one]]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      rewrite Hiter_S.
      rewrite Halloc_one.
      rewrite Hred_one.
      rewrite Hproc_one.
      rewrite Hstor_one.
      repeat (split || assumption).
  Qed.

  Lemma prepare_exit_proto (s : Inf.t) (n : nat) :
    n > 0 ->
    Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlAlloc ->
    Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)).
  Proof.
    intros Hnpos Hprep Halloc1.
    set (sm1 := iter Inf.step (n - 1) s).
    set (s1 := iter Inf.step n s).
    (* s1 = step sm1 (iter regrouping: n = S (n-1)). *)
    assert (Hs1 : s1 = Inf.step sm1).
    { change (s1) with (iter Inf.step n s).
      change (sm1) with (iter Inf.step (n - 1) s).
      assert (Hadd : S (n - 1) = n). { lia. }
      assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
      reflexivity. }
    (* cu_ctl (cu_drive sm1) = CtlPrepare. *)
    assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive sm1) = CtlPrepare).
    { rewrite (Inf.cu_drive_preserves_ctl sm1). exact Hprep. }
    (* The transition fired: ctl_prepare_done (cu_drive sm1) = true. If it were
       false, step sm1 = cu_drive sm1 (still CtlPrepare), contradicting
       cu_ctl s1 = CtlAlloc. *)
    assert (Hdone_true : Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive sm1) = true).
    { destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive sm1)) eqn:Hd.
      - reflexivity.
      - exfalso.
        assert (Hstep_sm1 : Inf.step sm1 = Inf.Ctrl.cu_drive sm1).
        { pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
          rewrite Hsae. rewrite Hd. cbn. reflexivity. }
        assert (Hs1_drive : s1 = Inf.Ctrl.cu_drive sm1).
        { rewrite Hs1. exact Hstep_sm1. }
        assert (Hctl_s1_prep : Inf.Ctrl.cu_ctl s1 = CtlPrepare).
        { rewrite Hs1_drive. exact Hctl_drive. }
        change (Inf.Ctrl.cu_ctl (iter Inf.step n s)) with (Inf.Ctrl.cu_ctl s1) in Halloc1.
        rewrite Hctl_s1_prep in Halloc1.
        discriminate Halloc1. }
    (* cu_proto s1 = PLAlloc (init_alloc_proto (cu_drive sm1)) (the transition). *)
    assert (Hproto_raw : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto (Inf.Ctrl.cu_drive sm1))).
    { rewrite Hs1.
      pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
      rewrite Hsae. rewrite Hdone_true. cbn.
      reflexivity. }
    (* init_alloc_proto (cu_drive sm1) = init_alloc_proto s1 (the transition
       preserves cu_alloc and cu_load from the driven state). *)
    assert (Hinit_eq : Inf.Ctrl.init_alloc_proto (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.init_alloc_proto s1).
    { unfold Inf.Ctrl.init_alloc_proto.
      assert (Halloc_eq : Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.cu_alloc s1).
      { rewrite Hs1.
        pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
        rewrite Hsae. rewrite Hdone_true. cbn.
        reflexivity. }
      assert (Haload_eq : Inf.Ctrl.alloc_size (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.alloc_size s1).
      { unfold Inf.Ctrl.alloc_size.
        assert (Hload_eq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.cu_load s1).
        { rewrite Hs1.
          pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
          rewrite Hsae. rewrite Hdone_true. cbn.
          reflexivity. }
        rewrite Hload_eq.
        reflexivity. }
      rewrite Haload_eq.
      rewrite Halloc_eq.
      reflexivity. }
    rewrite Hproto_raw.
    rewrite Hinit_eq.
    reflexivity.
  Qed.

  Lemma unit_progress_CtlPrepare_tight (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    exists n, n <= (Loader.cycle_bound (Inf.Ctrl.cu_load s)
                   + Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some 1)
                   + Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)
                   + Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                   + Processor.cycle_bound (Inf.Ctrl.cu_proc s)
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound
                       (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1))
                       (Some (0, 0))
                   + 14) /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]].
    pose proof (Inf.prepare_progress s Hwc_orig Hctl Hproto) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hctl1].
    destruct Hctl1 as [Hctl1a Hstay1].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc). { exact Hctl1a. }
    assert (Hnnz : n <> 0).
    { intro Hn0. subst n. cbn in Hctl1a. rewrite Hctl in Hctl1a. discriminate Hctl1a. }
    assert (Hnpos : n > 0). { lia. }
    assert (Hprep : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare).
    { pose proof (Hstay1 (n - 1)) as Hs. apply Hs. lia. }
    pose proof (Inf.alloc1_entry_alloc_size s n Hnpos Hprep Hctl1a) as Halloc_size_s1.
    pose proof (prepare_exit_proto s n Hnpos Hprep Hctl1a) as Hproto_s1.
    pose proof (prepare_red_proc_stor_alloc_invariant_lt s n Hctl Hstay1) as Hrp.
    destruct Hrp as [Halloc_s1 [Hred_s1 [Hproc_s1 Hstor_s1]]].
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { unfold Inf.Core.well_configured.
      rewrite Hctl_s1.
      cbn.
      repeat split.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz1.
      - intro Hproto_eq.
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz2.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2_2.
      - left. split.
        + change (Inf.Core.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)).
          change (Inf.Core.Ctrl.init_alloc_proto s1) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)).
          exact Hproto_s1.
        + change (Inf.Core.Ctrl.alloc_size s1) with (Inf.Ctrl.alloc_size (iter Inf.step n s)).
          exact Halloc_size_s1. }
    pose proof (A.unit_progress_CtlAlloc_tight s1 Hwc_s1 Hctl_s1 Hproto_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    assert (Hs1_eq : s1 = iter Inf.step n s). { reflexivity. }
    rewrite Hs1_eq in Hn2.
    rewrite Halloc_s1 in Hn2.
    rewrite Hred_s1 in Hn2.
    rewrite Hproc_s1 in Hn2.
    exists (n + n2).
    split.
    - (* n + n2 <= CBp + CBA1 + CBA2 + CBr + CBa + 2*X + 14 (tight) *)
      lia.
    - (* Inf.Core.completed_reduction s (iter step (n + n2) s) *)
      assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
      {
        rewrite (iter_add _ Inf.step n n2 s).
        change (iter Inf.step n s) with s1.
        reflexivity. }
      cr_split.
      + rewrite Hiter.
        unfold Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + intro Heq.
        rewrite Hiter in Heq.
        unfold Inf.Core.completed_reduction in Hcomp.
        assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n2 s1) = CtlIdle).
        { exact (proj1 Hcomp). }
        rewrite <- Heq in Hctl_end.
        rewrite Hctl in Hctl_end.
        discriminate Hctl_end.
  Qed.

  Lemma unit_progress_CtlPrepare (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]].
    pose proof (Inf.prepare_progress s Hwc_orig Hctl Hproto) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hctl1].
    destruct Hctl1 as [Hctl1a Hstay1].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc). { exact Hctl1a. }
    assert (Hnnz : n <> 0).
    { intro Hn0. subst n. cbn in Hctl1a. rewrite Hctl in Hctl1a. discriminate Hctl1a. }
    assert (Hnpos : n > 0). { lia. }
    assert (Hprep : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare).
    { pose proof (Hstay1 (n - 1)) as Hs. apply Hs. lia. }
    pose proof (Inf.alloc1_entry_alloc_size s n Hnpos Hprep Hctl1a) as Halloc_size_s1.
    pose proof (prepare_exit_proto s n Hnpos Hprep Hctl1a) as Hproto_s1.
    pose proof (prepare_red_proc_stor_alloc_invariant_lt s n Hctl Hstay1) as Hrp.
    destruct Hrp as [Halloc_s1 [Hred_s1 [Hproc_s1 Hstor_s1]]].
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { unfold Inf.Core.well_configured.
      rewrite Hctl_s1.
      cbn.
      repeat split.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz1.
      - intro Hproto_eq.
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz2.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2_2.
      - left. split.
        + change (Inf.Core.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)).
          change (Inf.Core.Ctrl.init_alloc_proto s1) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)).
          exact Hproto_s1.
        + change (Inf.Core.Ctrl.alloc_size s1) with (Inf.Ctrl.alloc_size (iter Inf.step n s)).
          exact Halloc_size_s1. }
    pose proof (A.unit_progress_CtlAlloc_tight s1 Hwc_s1 Hctl_s1 Hproto_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    assert (Hs1_eq : s1 = iter Inf.step n s). { reflexivity. }
    rewrite Hs1_eq in Hn2.
    rewrite Halloc_s1 in Hn2.
    rewrite Hred_s1 in Hn2.
    rewrite Hproc_s1 in Hn2.
    exists (n + n2).
    split.
    - (* n + n2 <= Inf.Core.global_cycle_bound s *)
      unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      lia.
    - (* Inf.Core.completed_reduction s (iter step (n + n2) s) *)
      assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
      {
        rewrite (iter_add _ Inf.step n n2 s).
        change (iter Inf.step n s) with s1.
        reflexivity. }
      cr_split.
      + rewrite Hiter.
        unfold Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + intro Heq.
        rewrite Hiter in Heq.
        unfold Inf.Core.completed_reduction in Hcomp.
        assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n2 s1) = CtlIdle).
        { exact (proj1 Hcomp). }
        rewrite <- Heq in Hctl_end.
        rewrite Hctl in Hctl_end.
        discriminate Hctl_end.
  Qed.

End MakePrepare.
