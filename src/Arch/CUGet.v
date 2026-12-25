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
    (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (Rhs : RhsShapeSig clk ctx)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
         proc_cfg Wr Processor Rhs agent_size agent_tag).
   Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor Rhs agent_size agent_tag Inf.
   Module P := CUPrepare.MakePrepare clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor Rhs agent_size agent_tag Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

   Tactic Notation "cr_split" :=
     unfold Inf.Core.completed_reduction;
     split.

  Lemma get_preserves_parts (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_load (iter Inf.step n s) = Inf.Ctrl.cu_load s /\
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_rhs (iter Inf.step n s) = Inf.Ctrl.cu_rhs s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - assert (Hstay' : forall k, k < n' -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      repeat (rewrite let_pair_eq in Hrp').
      cbn in Hrp'.
      destruct Hrp' as [Hload' [Halloc' [Hred' [Hproc' Hrhs']]]].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      set (s' := iter Inf.step n' s).
      assert (Hiter : iter Inf.step (S n') s = Inf.step s').
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        change (iter Inf.step n' s) with s'.
        reflexivity. }
      rewrite Hiter.
      pose proof (Inf.step_preserves_load_alloc_red_proc_mem_in_get s' Hctln') as Hone.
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
    pose proof (get_preserves_parts s n Hctl Hstay) as Hrp.
    repeat (rewrite let_pair_eq in Hrp).
    cbn in Hrp.
    destruct Hrp as [Hload_s1 [Halloc_s1 [Hred_s1 [Hproc_s1 Hrhs_s1]]]].
    (* cu_proto s1 = PLNone: the nth step transitions CtlGet -> CtlPrepare,
       which sets cu_proto = PLNone (step_get_eval done branch). *)
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    {
      assert (Hnnz : n <> 0).
      { intro Hn0. subst n. cbn in Hctl_s1. rewrite Hctl in Hctl_s1. discriminate Hctl_s1. }
      assert (Hnpos : n > 0). { lia. }
      assert (Hctl_n1 : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : s1 = Inf.step (iter Inf.step (n - 1) s)).
      { change (s1) with (iter Inf.step n s).
        assert (Hm1 : n = S (n - 1)). { lia. }
        rewrite Hm1 at 1.
        rewrite (iter_S _ Inf.step (n - 1) s).
        rewrite (iter_comm _ Inf.step (n - 1) s).
        reflexivity. }
      rewrite Hiter in Hctl_s1.
      assert (Hctl_drive_n1 : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hctl_n1. }
      pose proof (Inf.step_get_eval (iter Inf.step (n - 1) s) Hctl_drive_n1) as Hsge.
      rewrite Hiter.
      rewrite Hsge.
      destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hgetdone.
      - repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
      - rewrite Hsge in Hctl_s1.
        cbn in Hctl_s1.
        rewrite Hctl_drive_n1 in Hctl_s1.
        discriminate Hctl_s1.
    }
    (* Inf.Core.well_configured s1 (CtlPrepare case, 12 conjuncts). *)
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { wc_reestablish s1 Hctl_s1. all: wc_close s1 Hload_s1 Hred_s1 Hproc_s1 Halloc_s1 Hrhs_s1. }
    (* The [Hppair] premise transfers to [s1] (the loader is preserved). *)
    assert (Hppair_s1 : forall j, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s1)) <> None ->
               exists pa1 pa2, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s1))
                                 = Some (PPair ctx.A ctx.P pa1 pa2)).
    { intros j Hj.
      change (Inf.Ctrl.cu_load s1) with (Inf.Ctrl.cu_load (iter Inf.step n s)) in Hj |- *.
      rewrite Hload_s1 in Hj |- *. exact (Hppair j Hj). }
    pose proof (P.unit_progress_CtlPrepare_tight s1 Hwc_s1 Hctl_s1 Hrhs_total Hppair_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    (* Rewrite the tight bound to be in terms of s's parts (preserved). *)
    assert (Hs1_eq : s1 = iter Inf.step n s). { reflexivity. }
    rewrite Hs1_eq in Hn2.
    rewrite Hload_s1 in Hn2.
    rewrite Halloc_s1 in Hn2.
    rewrite Hred_s1 in Hn2.
    rewrite Hproc_s1 in Hn2.
    rewrite Hrhs_s1 in Hn2.
    exists (n + n2).
    split.
    - (* (n + n2) + 1 <= Inf.Core.global_cycle_bound s *)
      unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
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
    - (* Inf.Core.completed_reduction s (iter step (n+n2) s). *)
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

End MakeGet.
