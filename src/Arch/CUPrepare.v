(**
 * CUPrepare — the [CtlPrepare] phase functor ([MakePrepare]).
 *
 * Entry: [Inf.Core.well_configured], [Inf.Ctrl.cu_ctl s = CtlPrepare],
 * total [Rhs.rhs_map], and a loaded, preparable pair. Exit: a
 * [completed_reduction] within [Inf.Core.global_cycle_bound].
 * Discharges [unit_progress_CtlPrepare], via its [_tight] form.
 * Reuses [Inf.prepare_progress], [CUAlloc]'s
 * [unit_progress_CtlAlloc_tight] ([A]), and [CUHelpers] ([H]).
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
   Module A := CUAlloc.MakeAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Lemma prepare_proto_stay (s : Inf.t) (k : nat) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    (forall j, j <= k -> Inf.Ctrl.cu_ctl (iter Inf.step j s) = CtlPrepare) ->
    Inf.Ctrl.cu_proto (iter Inf.step k s) = Inf.Ctrl.PLNone.
  Proof.
    intros Hctl Hproto Hstay.
    induction k as [| k IH].
    - cbn. exact Hproto.
    - assert (Hproto_k : Inf.Ctrl.cu_proto (iter Inf.step k s) = Inf.Ctrl.PLNone).
      { apply IH. intros j Hj. apply Hstay. lia. }
      assert (Hctl_k : Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare).
      { apply Hstay. lia. }
      assert (Hctl_S : Inf.Ctrl.cu_ctl (iter Inf.step (S k) s) = CtlPrepare).
      { apply Hstay. lia. }
      rewrite (iter_step _ Inf.step k s) in Hctl_S |- *.
      assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step k s)) = CtlPrepare).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step k s)). exact Hctl_k. }
      rewrite (Inf.step_prepare_eval (iter Inf.step k s) Hph) in Hctl_S |- *.
      destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive (iter Inf.step k s))) eqn:Ed.
      + exfalso. cbn in Hctl_S. discriminate Hctl_S.
      + unfold Inf.Ctrl.cu_drive. rewrite Hctl_k, Hproto_k. cbn. reflexivity.
  Qed.

  Lemma prepare_iter_pair (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare) ->
    (Inf.Ctrl.cu_load (iter Inf.step n s), Inf.Ctrl.cu_mem (iter Inf.step n s))
      = Loader.joint_traj n (Inf.Ctrl.cu_load s) (Inf.Ctrl.cu_mem s).
  Proof.
    intros Hctl Hproto Hstay.
    induction n as [| n IH].
    - cbn. reflexivity.
    - assert (Hpair_n : (Inf.Ctrl.cu_load (iter Inf.step n s), Inf.Ctrl.cu_mem (iter Inf.step n s))
          = Loader.joint_traj n (Inf.Ctrl.cu_load s) (Inf.Ctrl.cu_mem s)).
      { apply IH. intros k Hk. apply Hstay. lia. }
      assert (Hctl_n : Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlPrepare).
      { apply Hstay. lia. }
      assert (Hproto_n : Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLNone).
      { apply (prepare_proto_stay s n Hctl Hproto).
        intros j Hj. apply Hstay. lia. }
      rewrite (iter_step _ Inf.step n s).
      assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n s)) = CtlPrepare).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n s)). exact Hctl_n. }
      rewrite (Inf.step_prepare_eval (iter Inf.step n s) Hph).
      rewrite Loader.joint_traj_S.
      assert (Hdrive : (Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive (iter Inf.step n s)),
                          Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive (iter Inf.step n s)))
          = Loader.joint_step (Inf.Ctrl.cu_load (iter Inf.step n s),
                                 Inf.Ctrl.cu_mem (iter Inf.step n s))).
      { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hproto_n. cbn. reflexivity. }
      destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive (iter Inf.step n s))) eqn:Ed;
        cbn [Inf.Ctrl.cu_load Inf.Ctrl.cu_mem].
      all: rewrite Hdrive.
      all: rewrite Hpair_n.
      all: reflexivity.
  Qed.

  Lemma prepare_exit_mem_quiescent (s : Inf.t) (p : nat * nat) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    Inf.Ctrl.cu_load s = Loader.init p ->
    MemClk.in_flight_write (Inf.Ctrl.cu_mem s) = false ->
    MemClk.in_flight_read (Inf.Ctrl.cu_mem s) = false ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlAlloc ->
    MemClk.in_flight_write (Inf.Ctrl.cu_mem (iter Inf.step n s)) = false /\
    MemClk.in_flight_read (Inf.Ctrl.cu_mem (iter Inf.step n s)) = false.
  Proof.
    intros Hctl Hproto Hload_init Hwr Hrd Hstay Hend.
    assert (Hpair : (Inf.Ctrl.cu_load (iter Inf.step n s), Inf.Ctrl.cu_mem (iter Inf.step n s))
        = Loader.joint_traj n (Inf.Ctrl.cu_load s) (Inf.Ctrl.cu_mem s)).
    { apply (prepare_iter_pair s n Hctl Hproto Hstay). }
    rewrite Hload_init in Hpair.
    assert (Hmem_traj : Inf.Ctrl.cu_mem (iter Inf.step n s)
        = snd (Loader.joint_traj n (Loader.init p) (Inf.Ctrl.cu_mem s))).
    { exact (f_equal snd Hpair). }
    assert (Hn0 : n <> 0).
    { intro Hn0. subst n. cbn in Hend. rewrite Hctl in Hend. discriminate Hend. }
    assert (Hlast : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare).
    { apply Hstay. lia. }
    assert (Hproto_last : Inf.Ctrl.cu_proto (iter Inf.step (n - 1) s) = Inf.Ctrl.PLNone).
    { apply (prepare_proto_stay s (n - 1) Hctl Hproto).
      intros j Hj. apply Hstay. lia. }
    assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlPrepare).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hlast. }
    assert (Hstep_n : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
    { assert (Hadd : n = S (n - 1)). { lia. }
      rewrite Hadd at 1. rewrite (iter_step _ Inf.step (n - 1) s). reflexivity. }
    rewrite Hstep_n in Hend.
    rewrite (Inf.step_prepare_eval (iter Inf.step (n - 1) s) Hph) in Hend.
    destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Ed.
    - assert (Hout_some : Loader.out (Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) <> None).
      { intro Hnone. unfold Inf.Ctrl.ctl_prepare_done in Ed. rewrite Hnone in Ed. discriminate Ed. }
      assert (Hpair_last : (Inf.Ctrl.cu_load (iter Inf.step (n - 1) s),
                            Inf.Ctrl.cu_mem (iter Inf.step (n - 1) s))
          = Loader.joint_traj (n - 1) (Inf.Ctrl.cu_load s) (Inf.Ctrl.cu_mem s)).
      { apply (prepare_iter_pair s (n - 1) Hctl Hproto).
        intros k Hk. apply Hstay. lia. }
      rewrite Hload_init in Hpair_last.
      assert (Hdrive_pair : (Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)),
                             Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)))
          = Loader.joint_step (Inf.Ctrl.cu_load (iter Inf.step (n - 1) s),
                                 Inf.Ctrl.cu_mem (iter Inf.step (n - 1) s))).
      { unfold Inf.Ctrl.cu_drive. rewrite Hlast, Hproto_last. cbn. reflexivity. }
      assert (Hreq : Loader.req (fst (Loader.joint_traj n (Loader.init p)
                                    (Inf.Ctrl.cu_mem s))) = None).
      { apply (Loader.req_none_when_done (fst (Loader.joint_traj n
          (Loader.init p) (Inf.Ctrl.cu_mem s)))).
        assert (Hfst : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))
                = fst (Loader.joint_traj n (Loader.init p) (Inf.Ctrl.cu_mem s))).
        { assert (Hn_eq : n = S (n - 1)). { lia. }
          rewrite Hn_eq at 2. rewrite Loader.joint_traj_S.
          rewrite <- Hpair_last.
          exact (f_equal fst Hdrive_pair). }
        rewrite <- Hfst. exact Hout_some. }
      split.
      + rewrite Hmem_traj.
        apply (Loader.joint_write_quiescent n (Loader.init p) (Inf.Ctrl.cu_mem s) Hwr).
      + rewrite Hmem_traj.
        apply (Loader.joint_req_none_read_quiescent n (Loader.init p) (Inf.Ctrl.cu_mem s) Hrd Hreq).
    - exfalso. cbn in Hend. rewrite Hph in Hend. discriminate Hend.
  Qed.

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
      { exact (iter_step _ Inf.step n' s). }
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

  Lemma unit_progress_CtlPrepare_tight (s : Inf.t) (p : nat * nat) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    (forall lhs, exists info, Rhs.rhs_map lhs = Some info) ->
    (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
       Inf.Ctrl.cu_load s = Loader.init p /\
       Loader.prepare (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a) p
         = Some (pa1, pa2)) ->
    exists n, n <= (S (2 * Loader.cycle_bound (Inf.Ctrl.cu_load s) None)
                    * S (Loader.read_bound (Inf.Ctrl.cu_mem s) p)
                    + Rhs.cycle_bound (Inf.Ctrl.cu_rhs s) None
                    + Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)
                    + Reducer.init_cycle_bound
                    + S (Processor.init_cycle_bound) * S (MemClk.write_cap)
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
    destruct Hseed_load as [[p0 Hload_init] [Hwr [Hrd Hparts]]].
    assert (Hload_p : Inf.Ctrl.cu_load s = Loader.init p).
    { destruct Hprep_exist as [qa1 [qa2 [Hlp _]]]. exact Hlp. }
    pose proof (Inf.prepare_progress s p Hwc_orig Hctl Hproto Hrhs_total Hprep_exist) as Hp.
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
    destruct Hrp as [Halloc_s1 [Hred_s1 [Hproc_s1 Hstor_s1]]].
    assert (Hpair_n : (Inf.Ctrl.cu_load (iter Inf.step n s), Inf.Ctrl.cu_mem (iter Inf.step n s))
        = Loader.joint_traj n (Inf.Ctrl.cu_load s) (Inf.Ctrl.cu_mem s)).
    { apply (prepare_iter_pair s n Hctl Hproto Hstay1). }
    rewrite Hload_p in Hpair_n.
    assert (Hload_n : Inf.Ctrl.cu_load (iter Inf.step n s)
        = fst (Loader.joint_traj n (Loader.init p) (Inf.Ctrl.cu_mem s))).
    { exact (f_equal fst Hpair_n). }
    assert (Hppair_s1 : exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s1) = Some (PPair ctx.A ctx.P pa1 pa2)).
    { destruct Hprep_exist as [qa1 [qa2 [Hinit' Hps]]].
      change (Inf.Ctrl.cu_load s1) with (Inf.Ctrl.cu_load (iter Inf.step n s)).
      rewrite Hload_n in Hl |- *.
      destruct (Inf.IB.joint_traj_out_shape p (Inf.Ctrl.cu_mem s) n qa1 qa2 Hps) as [Hnone | [pa1 [pa2 Hpp]]].
      - rewrite Hl in Hnone. discriminate Hnone.
      - exists pa1, pa2. exact Hpp. }
    assert (Hq_s1 : MemClk.in_flight_write (Inf.Ctrl.cu_mem (iter Inf.step n s)) = false /\
                    MemClk.in_flight_read (Inf.Ctrl.cu_mem (iter Inf.step n s)) = false).
    { apply (prepare_exit_mem_quiescent s p n Hctl Hproto Hload_p Hwr Hrd Hstay1 Hctl1a). }
    assert (Hparts_s1 : Inf.Core.parts_reachable s1).
    { exact (H.parts_reachable_iter s n Hparts). }
    destruct Hparts_s1 as [Hreach_alloc [Hreach_stor Hreach_rhs]].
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
      - exact Hppair_s1.
      - change (Inf.Ctrl.cu_mem s1) with (Inf.Ctrl.cu_mem (iter Inf.step n s)).
        exact (proj1 Hq_s1).
      - change (Inf.Ctrl.cu_mem s1) with (Inf.Ctrl.cu_mem (iter Inf.step n s)).
        exact (proj2 Hq_s1).
      - exact Hreach_alloc.
      - exact Hreach_stor.
      - exact Hreach_rhs. }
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
    assert (Hparts : Inf.Core.parts_reachable s).
    { unfold Inf.Core.well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc].
      destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc].
      destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc].
      destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc].
      destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc]. destruct Hwc as [_ Hwc].
      exact Hwc. }
    assert (Hcb_load : Loader.cycle_bound (Inf.Ctrl.cu_load s) None <= Loader.init_cycle_bound).
    { unfold Inf.Core.well_configured in Hwc_orig.
      rewrite Hctl in Hwc_orig.
      cbn in Hwc_orig.
      destruct Hwc_orig as [Hloadout Hrest].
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
      destruct Hseed_load as [[p0 Hload_init] [_ [_ _]]].
      rewrite Hload_init.
      exact (Loader.cycle_bound_init p0 None). }
    destruct Hprep_exist as [p [pa1 [pa2 [Hload_init Hprep_some]]]].
    destruct (unit_progress_CtlPrepare_tight s p Hwc_orig Hctl Hrhs_total
                (ex_intro _ pa1 (ex_intro _ pa2 (conj Hload_init Hprep_some)))) as [n [Hn Hcomp]].
    exists n. split.
    - assert (Hrl : Loader.read_bound (Inf.Ctrl.cu_mem s) p <= MemClk.read_cap).
      { unfold Loader.read_bound.
        pose proof (MemClk.cycle_bound_read_le (Inf.Ctrl.cu_mem s) (fst p)) as H1.
        pose proof (MemClk.cycle_bound_read_le (Inf.Ctrl.cu_mem s) (snd p)) as H2.
        lia. }
      assert (Hprod : S (2 * Loader.cycle_bound (Inf.Ctrl.cu_load s) None)
                      * S (Loader.read_bound (Inf.Ctrl.cu_mem s) p)
                      <= S (2 * Loader.init_cycle_bound) * S (MemClk.read_cap)).
      { apply Nat.mul_le_mono; lia. }
      assert (Hrhs_cap : Rhs.cycle_bound (Inf.Ctrl.cu_rhs s) None <= Rhs.init_cycle_bound).
      { exact (Rhs.cycle_bound_reachable_le _ (proj2 (proj2 Hparts))). }
      assert (Hpf_cap : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))
                        <= Alloc.init_cycle_bound).
      { unfold Inf.Ctrl.PF.Rp.cycle_bound.
        exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) (proj1 Hparts) None (Some (0, 0))). }
      assert (Hworst_cap : Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)
                        <= Rhs.max_agents * (Alloc.init_cycle_bound + 4)).
      { unfold Inf.alloc_worst_bound, Inf.IC.Core.alloc_worst_bound, Inf.IC.Core.Ctrl.PA.Rp.cycle_bound.
        pose proof (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) (proj1 Hparts) (Some 0) None) as Hcap.
        apply Nat.mul_le_mono; lia. }
      unfold Inf.Core.global_cycle_bound.
      lia.
    - exact Hcomp.
  Qed.

End MakePrepare.
