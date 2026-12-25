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
Require Import ChannelSig.
Require Import Core.
Require Import Infra.
Require Import CUHelpers.
Require Import CUPrepare.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeGet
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
   Module P := CUPrepare.MakePrepare clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor Rhs agent_size agent_tag align Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Lemma get_preserves_parts (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_load (iter Inf.step n s) = Inf.Ctrl.cu_load s /\
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_rhs (iter Inf.step n s) = Inf.Ctrl.cu_rhs s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - assert (Hstay' : forall k, k <= n' -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      repeat (rewrite let_pair_eq in Hrp').
      cbn in Hrp'.
      destruct Hrp' as [Hload' [Halloc' [Hred' [Hproc' Hrhs']]]].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hctl_next : Inf.Ctrl.cu_ctl (iter Inf.step (S n') s) = CtlGet).
      { apply Hstay. lia. }
      set (s' := iter Inf.step n' s).
      assert (Hiter : iter Inf.step (S n') s = Inf.step s').
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        change (iter Inf.step n' s) with s'.
        reflexivity. }
      rewrite Hiter.
      assert (Hdone_false : Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive s') = false).
      { destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive s')) eqn:Hd; [| reflexivity].
        exfalso.
        rewrite Hiter in Hctl_next.
        assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive s') = CtlGet).
        { rewrite (Inf.cu_drive_preserves_ctl s'). exact Hctln'. }
        pose proof (Inf.step_get_eval s' Hctl_drive) as Hsge.
        rewrite Hsge, Hd in Hctl_next.
        cbn in Hctl_next. discriminate Hctl_next. }
      pose proof (Inf.step_preserves_load_alloc_red_proc_mem_in_get_stay s' Hctln' Hdone_false) as Hone.
      repeat (rewrite let_pair_eq in Hone).
      cbn in Hone.
      destruct Hone as [Hload1 [Halloc1 [Hred1 Hproc1]]].
      pose proof (Inf.step_preserves_rhs_in_get s' Hctln') as Hrhs1.
      repeat split.
      + rewrite Hload1. exact Hload'.
      + rewrite Halloc1. exact Halloc'.
      + rewrite Hred1. exact Hred'.
      + rewrite Hproc1. exact Hproc'.
      + rewrite Hrhs1. exact Hrhs'.
  Qed.

  Lemma get_exit_seed_load (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlPrepare ->
    Inf.Ctrl.cu_load (iter Inf.step n s) =
      Inf.Ctrl.seed_load (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)).
  Proof.
    intros Hctl Hstay Hfinal.
    destruct n as [| n'].
    - cbn in Hfinal. rewrite Hctl in Hfinal. discriminate Hfinal.
    - assert (Hctl_pred : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      assert (Hdone_true : Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = true).
      { destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd; [reflexivity|].
        exfalso.
        rewrite Hiter in Hfinal.
        assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlGet).
        { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). exact Hctl_pred. }
        pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
        rewrite Hsge, Hd in Hfinal.
        rewrite Hctl_drive in Hfinal. discriminate Hfinal. }
      replace (S n' - 1) with n' by lia.
      rewrite Hiter.
      assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). exact Hctl_pred. }
      pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
      rewrite Hsge, Hdone_true.
      cbn.
      reflexivity.
  Qed.

  Lemma get_exit_loader_init (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlPrepare ->
    exists (phase : ChannelPhase) (stor : Stor.t) (p : nat * nat),
      Inf.Ctrl.cu_load (iter Inf.step n s) =
        Loader.init p
          (Bridge.rd_of_wr
             (Processor.wr_state (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s)))).
  Proof.
    intros Hctl Hstay Hfinal.
    destruct n as [| n'].
    - cbn in Hfinal. rewrite Hctl in Hfinal. discriminate Hfinal.
    - assert (Hctl_pred : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). exact Hctl_pred. }
      assert (Hdone_true : Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = true).
      { destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd; [reflexivity|].
        exfalso.
        rewrite Hiter in Hfinal.
        pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
        rewrite Hsge, Hd in Hfinal.
        rewrite Hctl_drive in Hfinal. discriminate Hfinal. }
      destruct (Inf.Ctrl.ctl_get_done_loaded (Inf.Ctrl.cu_drive (iter Inf.step n' s)) Hdone_true)
        as [phase [stor [rd [p Hproto]]]].
      replace (S n' - 1) with n' by lia.
      rewrite Hiter.
      pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
      rewrite Hsge, Hdone_true.
      cbn.
      rewrite (Inf.Ctrl.seed_load_loaded (Inf.Ctrl.cu_drive (iter Inf.step n' s)) phase stor p rd Hproto).
      exists phase, stor, p.
      rewrite (Inf.Ctrl.cu_drive_cu_proc_get (iter Inf.step n' s) Hctl_pred).
      reflexivity.
  Qed.

  Lemma unit_progress_CtlGet (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Core.has_reducible_pair s ->
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall lhs, exists info, Rhs.rhs_map lhs = Some info) ->
    (forall j, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s)) <> None ->
               exists pa1 pa2, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s))
                                 = Some (PPair ctx.A ctx.P pa1 pa2)) ->
    exists n, n + 1 <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hred Hctl Hrhs_total Hppair.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpg1 [Hpg2 [Hps [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]]]]].
    pose proof (Inf.get_progress s Hwc_orig Hctl Hproto Hred) as Hp.
    destruct Hp as [n Hrest].
    destruct Hrest as [Hn Hrest2].
    destruct Hrest2 as [Hstay Hctl1].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlPrepare). { exact Hctl1. }
    assert (Hnpos : 0 < n).
    { destruct n as [| n'].
      - cbn in Hctl_s1. rewrite Hctl in Hctl_s1. discriminate Hctl_s1.
      - lia. }
    assert (Hstay_le : forall k, k <= n - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
    { intros k Hk. apply Hstay. lia. }
    pose proof (get_preserves_parts s (n - 1) Hctl Hstay_le) as Hrp_pred.
    repeat (rewrite let_pair_eq in Hrp_pred).
    cbn in Hrp_pred.
    destruct Hrp_pred as [_ [Halloc_pred [Hred_pred [Hproc_pred Hrhs_pred]]]].
    assert (Hctl_pred : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlGet).
    { apply Hstay. lia. }
    assert (Hiter_pred : s1 = Inf.step (iter Inf.step (n - 1) s)).
    { change (s1) with (iter Inf.step n s).
      assert (Hm1 : n = S (n - 1)). { lia. }
      rewrite Hm1 at 1.
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
      reflexivity. }
    pose proof (Inf.step_preserves_load_alloc_red_proc_mem_in_get (iter Inf.step (n - 1) s) Hctl_pred) as Hone_pred.
    destruct Hone_pred as [Halloc_one [Hred_one Hproc_one]].
    pose proof (Inf.step_preserves_rhs_in_get (iter Inf.step (n - 1) s) Hctl_pred) as Hrhs_one.
    assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { rewrite Hiter_pred, Halloc_one. exact Halloc_pred. }
    assert (Hred_s1 : Inf.Ctrl.cu_red s1 = Inf.Ctrl.cu_red s).
    { rewrite Hiter_pred, Hred_one. exact Hred_pred. }
    assert (Hproc_s1 : Inf.Ctrl.cu_proc s1 = Inf.Ctrl.cu_proc s).
    { rewrite Hiter_pred, Hproc_one. exact Hproc_pred. }
    assert (Hrhs_s1 : Inf.Ctrl.cu_rhs s1 = Inf.Ctrl.cu_rhs s).
    { rewrite Hiter_pred, Hrhs_one. exact Hrhs_pred. }
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    {
      rewrite Hiter_pred in Hctl_s1.
      assert (Hctl_drive_pred : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hctl_pred. }
      pose proof (Inf.step_get_eval (iter Inf.step (n - 1) s) Hctl_drive_pred) as Hsge.
      rewrite Hiter_pred.
      rewrite Hsge.
      destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hgetdone.
      - repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
      - rewrite Hsge in Hctl_s1.
        cbn in Hctl_s1.
        rewrite Hctl_drive_pred in Hctl_s1.
        discriminate Hctl_s1.
    }
    destruct (get_exit_loader_init s n Hctl Hstay Hctl1) as [phase [stor [p Hload_init0]]].
    assert (Hload_init : Inf.Ctrl.cu_load s1 =
      Loader.init p
        (Bridge.rd_of_wr
           (Processor.wr_state (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s))))).
    { exact Hload_init0. }
    assert (Hloadout_s1 : Loader.out (Inf.Ctrl.cu_load s1) = None).
    { rewrite Hload_init. apply Loader.init_out_none. }
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { wc_reestablish s1 Hctl_s1.
      all: try (wc_close s1 Hloadout_s1 Hproto_s1 Hred_s1 Hproc_s1 Halloc_s1 Hrhs_s1).
      exists p,
        (Bridge.rd_of_wr
           (Processor.wr_state (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s)))). exact Hload_init. }
    assert (Hppair_s1 : forall j, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s1)) <> None ->
               exists pa1 pa2, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s1))
                                 = Some (PPair ctx.A ctx.P pa1 pa2)).
    { intros j Hj.
      rewrite Hload_init in Hj |- *.
      destruct (Loader.out (iter Loader.step j
        (Loader.init p
           (Bridge.rd_of_wr
              (Processor.wr_state (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s))))))) as [r |] eqn:E.
      - destruct (Loader.init_out_ppair p
           (Bridge.rd_of_wr
              (Processor.wr_state (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s)))) j r E) as [pa1 [pa2 Hpair]].
        exists pa1, pa2.
        rewrite Hpair.
        reflexivity.
      - exfalso.
        apply Hj.
        reflexivity. }
    pose proof (P.unit_progress_CtlPrepare_tight s1 Hwc_s1 Hctl_s1 Hrhs_total Hppair_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    rewrite Halloc_s1, Hrhs_s1, Hload_init in Hn2.
    pose proof (Loader.cycle_bound_init p
      (Bridge.rd_of_wr
         (Processor.wr_state (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s))))) as Hcb_init.
    assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
    {
      rewrite (iter_add _ Inf.step n n2 s).
      change (iter Inf.step n s) with s1.
      reflexivity. }
    assert (Hnonidle : Inf.Ctrl.cu_ctl s <> CtlIdle).
    { intro Heq. rewrite Hctl in Heq. discriminate Heq. }
    assert (HIdle : Inf.Ctrl.cu_ctl (iter Inf.step (n + n2) s) = CtlIdle).
    { rewrite Hiter.
      exact (H.completed_reduction_idle s1 (iter Inf.step n2 s1) Hcomp). }
    destruct (H.first_idle_completed s (n + n2) Hnonidle ltac:(lia) HIdle) as [m [Hmle Hmcomp]].
    exists m. split.
    - unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      change (Inf.Core.alloc_worst_bound (Inf.Core.Ctrl.cu_alloc s))
        with (Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)).
      change (Inf.Core.Ctrl.PF.Rp.cycle_bound
                (Inf.Core.alloc_chain (Inf.Core.Ctrl.cu_alloc s) (Inf.Core.Ctrl.alloc_sizes s)) (Some (0, 0)))
        with (Inf.Ctrl.PF.Rp.cycle_bound
                (Inf.alloc_chain (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) (Some (0, 0))).
      pose proof (Inf.pf_cycle_bound_alloc_chain_mono (Inf.Ctrl.cu_alloc s)
                    (Inf.Ctrl.alloc_sizes s)) as Hmono.
      lia.
    - exact Hmcomp.
  Qed.

End MakeGet.
