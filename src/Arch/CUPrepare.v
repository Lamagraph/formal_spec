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
Require Import MemContents.
Require Import Core.
Require Import Infra.
Require Import CUHelpers.
Require Import CUAlloc.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakePrepare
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
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer
         Processor Rhs agent_size agent_tag align).
   Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module A := CUAlloc.MakeAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Lemma prepare_drive_mem (s : Inf.t) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl. unfold Inf.Ctrl.cu_drive. destruct (Inf.Ctrl.cu_proto s) as [| | | |]; rewrite Hctl; cbn; reflexivity.
  Qed.

  Lemma prepare_step_mem (s : Inf.t) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    Inf.Ctrl.cu_mem (Inf.step s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl.
    assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive s) = CtlPrepare).
    { rewrite (Inf.cu_drive_preserves_ctl s). exact Hctl. }
    pose proof (Inf.step_prepare_eval s Hctl_drive) as Hsae.
    rewrite Hsae.
    destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive s)); cbn;
      rewrite (prepare_drive_mem s Hctl); reflexivity.
  Qed.

  Lemma prepare_red_proc_stor_alloc_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s /\
    Inf.Ctrl.cu_mem (iter Inf.step n s) = Inf.Ctrl.cu_mem s.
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
      destruct Hrp' as [Halloc' [Hred' [Hproc' [Hstor' Hmem']]]].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlPrepare).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_alloc_red_proc_stor_in_prepare (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Halloc_one [Hred_one [Hproc_one Hstor_one]]].
      pose proof (prepare_step_mem (iter Inf.step n' s) Hctln') as Hmem_one.
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      rewrite Hiter_S.
      rewrite Halloc_one.
      rewrite Hred_one.
      rewrite Hproc_one.
      rewrite Hstor_one.
      rewrite Hmem_one.
      repeat (split || assumption).
  Qed.

  Lemma prepare_exit_proto (s : Inf.t) (n : nat) :
    n > 0 ->
    Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlAlloc ->
    Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)).
  Proof.
    intros Hnpos Hprep_ctl Halloc1.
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
      rewrite (iter_step _ Inf.step (n - 1) s).
      reflexivity. }
    (* cu_ctl (cu_drive sm1) = CtlPrepare. *)
    assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive sm1) = CtlPrepare).
    { rewrite (Inf.cu_drive_preserves_ctl sm1). exact Hprep_ctl. }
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
      assert (Hrhs_eq : Inf.Ctrl.cu_rhs (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.cu_rhs s1).
      { rewrite Hs1.
        pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
        rewrite Hsae. rewrite Hdone_true. cbn.
        reflexivity. }
      unfold Inf.Ctrl.alloc_sizes.
      rewrite Hrhs_eq.
      rewrite Halloc_eq.
      reflexivity. }
    rewrite Hproto_raw.
    rewrite Hinit_eq.
    reflexivity.
  Qed.

  Lemma unit_progress_CtlPrepare_tight (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    (forall lhs, exists info, Rhs.rhs_map lhs = Some info) ->
    (exists (p : nat * nat) (pa1 pa2 : PreparedAgent ctx.A ctx.P),
       Inf.Ctrl.cu_load s = Loader.init p /\
       Loader.prepare (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a) p
         = Some (pa1, pa2)) ->
    exists n, n <= (2 * Loader.cycle_bound (Inf.Ctrl.cu_load s) None
                   + Rhs.cycle_bound (Inf.Ctrl.cu_rhs s) None
                   + Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)
                   + Reducer.init_cycle_bound
                   + S (Processor.init_cycle_bound) * S (mem_cfg.write_lat)
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))
                   + 8) /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hrhs_total Hprep_exist.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hloadout Hrest].
    destruct Hrest as [Hbusy Hrest].
    destruct Hrest as [Hproc Hrest].
    destruct Hrest as [Hchain Hrest].
    destruct Hrest as [Hrhs_none Hrest].
    destruct Hrest as [Hpa Hrest].
    destruct Hrest as [Hpa2 Hrest].
    destruct Hrest as [Hpf Hrest].
    destruct Hrest as [Hdone Hrest].
    destruct Hrest as [Hpf2 Hrest].
    destruct Hrest as [Hpf2_2 [Hproto Hseed_load]].
    destruct Hseed_load as [p Hload_init].
    pose proof (Inf.prepare_progress s Hwc_orig Hctl Hproto Hrhs_total Hprep_exist) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn [Hctl1a Hstay1]].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc). { exact Hctl1a. }
    assert (Hnnz : n <> 0).
    { intro Hn0. subst n. cbn in Hctl1a. rewrite Hctl in Hctl1a. discriminate Hctl1a. }
    assert (Hnpos : n > 0). { lia. }
    assert (Hctl_pred : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare).
    { pose proof (Hstay1 (n - 1)) as Hs. apply Hs. lia. }
    pose proof (Inf.alloc_entry_outs s n Hnpos Hctl_pred Hctl1a) as Hentry.
    destruct Hentry as [l [Hl [info Hinfo]]].
    pose proof (prepare_exit_proto s n Hnpos Hctl_pred Hctl1a) as Hproto_s1.
    pose proof (prepare_red_proc_stor_alloc_invariant_lt s n Hctl Hstay1) as Hrp.
    destruct Hrp as [Halloc_s1 [Hred_s1 [Hproc_s1 [Hstor_s1 Hmem_s1]]]].
    (* The loader follows its [feed_traj] trajectory while staying in
       [CtlPrepare] (the feed snapshot is [cu_proc s]'s writer state,
       preserved through the phase), and the protocol stays [PLNone]. *)
    assert (Htraj : forall k, k < n ->
        Inf.Ctrl.cu_load (iter Inf.step k s) =
          Loader.feed_traj
            (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a)
            k (Inf.Ctrl.cu_load s) /\
        Inf.Ctrl.cu_proto (iter Inf.step k s) = Inf.Ctrl.PLNone).
    { induction k as [| k IH]; intros Hk.
      - cbn. split; [reflexivity | exact Hproto].
      - assert (Hk_lt : k < n) by lia.
        destruct (IH Hk_lt) as [Hload_k Hproto_k].
        assert (Hctl_k : Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare) by (apply Hstay1; lia).
        assert (Hmem_k : Inf.Ctrl.cu_mem (iter Inf.step k s) = Inf.Ctrl.cu_mem s).
        { destruct (prepare_red_proc_stor_alloc_invariant_lt s k Hctl) as [_ [_ [_ [_ Hmk]]]].
          - intros j Hj. apply Hstay1. lia.
          - exact Hmk. }
        assert (Hdrive_ctl : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step k s)) = CtlPrepare).
        { unfold Inf.Ctrl.cu_drive. rewrite Hctl_k, Hproto_k. cbn. reflexivity. }
        assert (Hdone_false : Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive (iter Inf.step k s)) = false).
        { destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive (iter Inf.step k s))) eqn:Hd; [| reflexivity].
          exfalso.
          pose proof (Inf.step_prepare_eval (iter Inf.step k s) Hdrive_ctl) as Hsae.
          assert (Hctl_Sk : Inf.Ctrl.cu_ctl (iter Inf.step (S k) s) = CtlPrepare) by (apply Hstay1; lia).
          rewrite (iter_step _ Inf.step k s) in Hctl_Sk.
          rewrite Hsae in Hctl_Sk.
          rewrite Hd in Hctl_Sk.
          cbn in Hctl_Sk.
          discriminate Hctl_Sk. }
        assert (Hstep_eq : Inf.step (iter Inf.step k s) = Inf.Ctrl.cu_drive (iter Inf.step k s)).
        { rewrite (Inf.step_prepare_eval _ Hdrive_ctl). rewrite Hdone_false. cbn. reflexivity. }
        rewrite (iter_step _ Inf.step k s).
        rewrite Hstep_eq.
        split.
        + unfold Inf.Ctrl.cu_drive. rewrite Hctl_k, Hproto_k. cbn. rewrite Hmem_k, Hload_k.
          unfold Loader.feed_traj.
          symmetry. apply (iter_comm _ (Loader.feed_step
            (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a))
            k (Inf.Ctrl.cu_load s)).
        + unfold Inf.Ctrl.cu_drive. rewrite Hctl_k, Hproto_k. cbn. reflexivity. }
    (* The trajectory also holds at the [CtlAlloc] entry: both branches of
       [step_prepare_eval] carry the driven loader state. *)
    assert (Hload_n : Inf.Ctrl.cu_load (iter Inf.step n s) =
          Loader.feed_traj
            (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a)
            n (Inf.Ctrl.cu_load s)).
    { destruct (Htraj (n - 1) ltac:(lia)) as [Hload_m1 Hproto_m1].
      assert (Hmem_m1 : Inf.Ctrl.cu_mem (iter Inf.step (n - 1) s) = Inf.Ctrl.cu_mem s).
      { destruct (prepare_red_proc_stor_alloc_invariant_lt s (n - 1) Hctl) as [_ [_ [_ [_ Hmm]]]].
        - intros j Hj. apply Hstay1. lia.
        - exact Hmm. }
      assert (Hdrive_ctl : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlPrepare).
      { unfold Inf.Ctrl.cu_drive. rewrite Hctl_pred, Hproto_m1. cbn. reflexivity. }
      assert (Hiter : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
      { assert (HnS : n = S (n - 1)) by lia.
        rewrite HnS at 1.
        rewrite (iter_step _ Inf.step (n - 1) s).
        reflexivity. }
      assert (HiterL : Loader.feed_traj
            (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a)
            n (Inf.Ctrl.cu_load s) =
          Loader.feed_step
            (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a)
            (Loader.feed_traj
               (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a)
               (n - 1) (Inf.Ctrl.cu_load s))).
      { assert (HnS : n = S (n - 1)) by lia.
        rewrite HnS at 1.
        unfold Loader.feed_traj. rewrite (iter_step _ (Loader.feed_step
          (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a)) (n - 1) (Inf.Ctrl.cu_load s)).
        reflexivity. }
      rewrite Hiter, HiterL.
      pose proof (Inf.step_prepare_eval (iter Inf.step (n - 1) s) Hdrive_ctl) as Hsae.
      destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hd.
      - rewrite Hsae. cbn.
        unfold Inf.Ctrl.cu_drive. rewrite Hctl_pred, Hproto_m1, Hmem_m1. cbn. rewrite Hload_m1. reflexivity.
      - rewrite Hsae. cbn.
        unfold Inf.Ctrl.cu_drive. rewrite Hctl_pred, Hproto_m1, Hmem_m1. cbn. rewrite Hload_m1. reflexivity. }
    (* The [CtlAlloc] entry loader output is a [PPair]: transport the
       [alloc_entry_outs] fact along the feed trajectory. A [PFail]
       output would contradict [Hppair] at [j = n]. *)
    assert (Hppair_s1 : exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s1) = Some (PPair ctx.A ctx.P pa1 pa2)).
    { destruct Hprep_exist as [p' [qa1 [qa2 [Hinit' Hps]]]].
      change (Inf.Ctrl.cu_load s1) with (Inf.Ctrl.cu_load (iter Inf.step n s)).
      rewrite Hload_n, Hinit' in Hl |- *.
      destruct (Inf.IB.feed_traj_out_shape
                  (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a)
                  p' n qa1 qa2 Hps) as [Hnone | [pa1 [pa2 Hpp]]].
      - rewrite Hl in Hnone. discriminate Hnone.
      - exists pa1, pa2. exact Hpp. }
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
        + change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          rewrite Halloc_s1.
          change (Inf.Core.Ctrl.alloc_sizes (iter Inf.step n s))
            with (Inf.Ctrl.alloc_sizes (iter Inf.step n s)).
          unfold Inf.Ctrl.alloc_sizes.
          change (Inf.Core.Ctrl.cu_rhs s1) with (Inf.Ctrl.cu_rhs (iter Inf.step n s)).
          rewrite Hinfo.
          pose proof (Rhs.out_in_map (Inf.Ctrl.cu_rhs (iter Inf.step n s))) as Hin.
          rewrite Hinfo in Hin.
          destruct Hin as [lhs Hlhs].
          specialize (Hchain lhs).
          rewrite Hlhs in Hchain.
          exact Hchain.
      - exact Hppair_s1. }
    pose proof (A.unit_progress_CtlAlloc_tight s1 Hwc_s1 Hctl_s1 Hproto_s1 Hppair_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    assert (Hs1_eq : s1 = iter Inf.step n s). { reflexivity. }
    rewrite Hs1_eq in Hn2.
    rewrite Halloc_s1 in Hn2.
    pose proof (Inf.alloc_loop_bound_alloc_sizes_le_worst (iter Inf.step n s)) as Hworst.
    rewrite Halloc_s1 in Hworst.
    pose proof (Inf.pf_cycle_bound_alloc_chain_eq (Inf.Ctrl.cu_alloc s)
                  (Inf.Ctrl.alloc_sizes (iter Inf.step n s))) as Hpfeq.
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
    - lia.
    - exact Hmcomp.
  Qed.

  Lemma unit_progress_CtlPrepare (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    (forall lhs, exists info, Rhs.rhs_map lhs = Some info) ->
    (exists (p : nat * nat) (pa1 pa2 : PreparedAgent ctx.A ctx.P),
       Inf.Ctrl.cu_load s = Loader.init p /\
       Loader.prepare (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a) p
         = Some (pa1, pa2)) ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hrhs_total Hprep_exist.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    assert (Hcb_load : Loader.cycle_bound (Inf.Ctrl.cu_load s) None <= Loader.init_cycle_bound).
    { unfold Inf.Core.well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hloadout Hrest].
      destruct Hrest as [Hbusy Hrest].
      destruct Hrest as [Hproc Hrest].
      destruct Hrest as [Hchain Hrest].
      destruct Hrest as [Hrhs_none Hrest].
      destruct Hrest as [Hpa Hrest].
      destruct Hrest as [Hpa2 Hrest].
      destruct Hrest as [Hpf Hrest].
      destruct Hrest as [Hdone Hrest].
      destruct Hrest as [Hpf2 Hrest].
      destruct Hrest as [Hpf2_2 [Hproto Hseed_load]].
      destruct Hseed_load as [p Hload_init].
      rewrite Hload_init.
      exact (Loader.cycle_bound_init p None). }
    destruct (unit_progress_CtlPrepare_tight s Hwc_orig Hctl Hrhs_total Hprep_exist) as [n [Hn Hcomp]].
    exists n. split.
    - unfold Inf.Core.global_cycle_bound.
      change (Inf.Core.alloc_worst_bound (Inf.Core.Ctrl.cu_alloc s))
        with (Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)).
      change (Inf.Core.Ctrl.PF.Rp.cycle_bound
                (Inf.Core.alloc_chain (Inf.Core.Ctrl.cu_alloc s) (Inf.Core.Ctrl.alloc_sizes s)) (Some (0, 0)))
        with (Inf.Ctrl.PF.Rp.cycle_bound
                (Inf.alloc_chain (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) (Some (0, 0))).
      pose proof (Inf.pf_cycle_bound_alloc_chain_mono (Inf.Ctrl.cu_alloc s)
                    (Inf.Ctrl.alloc_sizes s)) as Hmono.
      lia.
    - exact Hcomp.
  Qed.

End MakePrepare.
