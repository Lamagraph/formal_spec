(**
 * CUIdle — the [CtlIdle] phase functor ([MakeIdle]).
 *
 * Entry: [Inf.Core.well_configured], [Inf.Ctrl.cu_ctl s = CtlIdle],
 * [Inf.Core.has_reducible_pair], total [Rhs.rhs_map], and preparable
 * stored pairs. Exit: a [completed_reduction] within
 * [Inf.Core.global_cycle_bound]. Discharges [unit_progress_CtlIdle],
 * reusing [CUGet]'s [unit_progress_CtlGet] ([G]), the phase-rank
 * helpers from [CUHelpers] ([H]), local [step_idle_to_get] / loader-stickiness lemmas.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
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
Require Import CUGet.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeIdle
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
   Module G := CUGet.MakeGet clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Lemma step_idle_to_get (s : Inf.t) :
    Inf.Ctrl.cu_ctl s = CtlIdle ->
    Inf.Core.has_reducible_pair s ->
    Inf.Ctrl.cu_ctl (Inf.step s) = CtlGet /\
    Inf.Ctrl.cu_proto (Inf.step s) = Inf.Ctrl.PLGet (Inf.Ctrl.init_get_proto s) /\
    Inf.Ctrl.cu_stor (Inf.step s) = Inf.Ctrl.cu_stor s /\
    Inf.Ctrl.cu_load (Inf.step s) = Inf.Ctrl.cu_load s /\
    Inf.Ctrl.cu_alloc (Inf.step s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (Inf.step s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (Inf.step s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_rhs (Inf.step s) = Inf.Ctrl.cu_rhs s /\
    Inf.Ctrl.cu_mem (Inf.step s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl Hred.
    unfold Inf.Core.has_reducible_pair, Inf.Core.has_reducible_pair in Hred.
    assert (Hdrive : Inf.Ctrl.cu_drive s = s).
    { exact (Inf.cu_drive_idle_noop s Hctl). }
    unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step.
    rewrite Hdrive.
    cbn.
    rewrite Hctl.
    cbn.
    destruct (Inf.Ctrl.ctl_has_reducible_pair s) eqn:Hhrp.
    - cbn.
      repeat split; reflexivity.
    - discriminate Hred.
  Qed.

  Lemma reaches_alloc1 (s1 : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s1 = CtlGet ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s1) = CtlIdle ->
    exists q, 0 < q /\ q <= n /\ Inf.Ctrl.cu_ctl (iter Inf.step q s1) = CtlAlloc /\
      (forall j, j < q -> Inf.Ctrl.cu_ctl (iter Inf.step j s1) <> CtlAlloc).
  Proof.
    intros Hctl Hidle.
    (* Isolate the first CtlIdle k <= n. *)
    set (P := fun j : nat => Inf.Ctrl.cu_ctl (iter Inf.step j s1) = CtlIdle).
    assert (Hexists_idle : exists k, k <= n /\ P k).
    { exists n. split; auto. }
    pose proof (H.first_of P n Hexists_idle) as Hfirst.
    destruct Hfirst as [k Hk].
    destruct Hk as [Hkle Hkrest].
    destruct Hkrest as [Hkidle Hkmin].
    set (r := fun j : nat => H.phase_rank (Inf.Ctrl.cu_ctl (iter Inf.step j s1))).
    assert (Hr0 : r 0 = 0).
    {
      unfold r.
      change (H.phase_rank (Inf.Ctrl.cu_ctl (iter Inf.step 0 s1)) = 0).
      change (iter Inf.step 0 s1) with s1.
      rewrite Hctl.
      cbn.
      reflexivity.
    }
    assert (Hrk : r k >= 2).
    {
      unfold r.
      change (H.phase_rank (Inf.Ctrl.cu_ctl (iter Inf.step k s1)) >= 2).
      assert (Hkidle' : Inf.Ctrl.cu_ctl (iter Inf.step k s1) = CtlIdle).
      { exact Hkidle. }
      rewrite Hkidle'.
      cbn.
      lia.
    }
    assert (Hstep : forall j, j < k -> r (j + 1) <= r j + 1).
    {
      intros j Hj.
      unfold r.
      assert (Hiter : iter Inf.step (j + 1) s1 = Inf.step (iter Inf.step j s1)).
      {
        assert (HjS : j + 1 = S j). { lia. }
        rewrite HjS.
        rewrite (iter_step _ Inf.step j s1).
        reflexivity.
      }
      rewrite Hiter.
      exact (H.rank_step_bound (iter Inf.step j s1)).
    }
    assert (Hmono : forall j, j < k -> r (j + 1) >= r j).
    {
      intros j Hj.
      unfold r.
      assert (Hiter : iter Inf.step (j + 1) s1 = Inf.step (iter Inf.step j s1)).
      {
        assert (HjS : j + 1 = S j). { lia. }
        rewrite HjS.
        rewrite (iter_step _ Inf.step j s1).
        reflexivity.
      }
      rewrite Hiter.
      assert (Hne_idle : Inf.Ctrl.cu_ctl (iter Inf.step j s1) <> CtlIdle).
      { exact (Hkmin j Hj). }
      exact (H.rank_step_mono (iter Inf.step j s1) Hne_idle).
    }
    pose proof (H.rank_ivt r k Hr0 Hrk Hstep Hmono) as Hir.
    destruct Hir as [q Hq].
    assert (Hq2 : r q = 2). { exact (proj1 (proj2 (proj2 Hq))). }
    unfold r in Hq2.
    cbn in Hq2.
    assert (Hqmin : forall j, j < q -> Inf.Ctrl.cu_ctl (iter Inf.step j s1) <> CtlAlloc).
    {
      intros j Hj Hcontra.
      assert (Hrj : r j <> 2). { exact (proj2 (proj2 (proj2 Hq)) j Hj). }
      apply Hrj.
      unfold r.
      rewrite Hcontra.
      cbn.
      reflexivity.
    }
    exists q.
    now (repeat split;
      [exact (proj1 Hq) | lia |
       exact (H.phase_rank_2_is_alloc1 (Inf.Ctrl.cu_ctl (iter Inf.step q s1)) Hq2) |
       exact Hqmin]).
  Qed.

  Lemma step_to_alloc1_from_prepare (st : Inf.t) :
    Inf.Ctrl.cu_ctl (Inf.step st) = CtlAlloc ->
    Inf.Ctrl.cu_ctl st <> CtlAlloc ->
    Inf.Ctrl.cu_ctl st = CtlPrepare.
  Proof.
    intros Halloc1 Hne.
    unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step in *.
    cbv zeta in *.
    destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)) eqn:Hctl_drive.
    - destruct (Inf.Ctrl.ctl_has_reducible_pair (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive st)) eqn:Hdone.
      + simpl in Halloc1.
        rewrite <- (Inf.cu_drive_preserves_ctl st).
        exact Hctl_drive.
      + simpl in Halloc1.
        assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hctl_st : Inf.Ctrl.cu_ctl st = CtlAlloc).
        { rewrite <- (Inf.cu_drive_preserves_ctl st). exact Hctl_drive. }
        exfalso. apply Hne. exact Hctl_st.
    - destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_free2_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - simpl in Halloc1. discriminate Halloc1.
  Qed.

  Lemma loader_out_sticky_through_step (st : Inf.t) :
    Inf.Ctrl.cu_ctl st <> CtlGet ->
    Loader.out (Inf.Ctrl.cu_load st) <> None ->
    Loader.out (Inf.Ctrl.cu_load (Inf.step st)) <> None.
  Proof.
    intros Hne Hout.
    assert (Hnot_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) <> CtlGet).
    { intro Heq. apply Hne. rewrite <- (Inf.cu_drive_preserves_ctl st). exact Heq. }
    assert (H1 : Inf.Ctrl.cu_load (Inf.step st) = Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st)).
    {
      unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step.
      cbv zeta.
      destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)) eqn:Hph; cbn.
      - destruct (Inf.Ctrl.ctl_has_reducible_pair (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - exfalso. apply Hnot_drive. reflexivity.
      - destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_free2_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - repeat (rewrite let_pair_eq). cbn. reflexivity.
    }
    rewrite H1.
    destruct (Inf.Ctrl.cu_ctl st) eqn:Hctl.
    - (* CtlIdle: cu_drive is a no-op, cu_load preserved. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - exfalso. apply Hne. reflexivity.
    - (* CtlPrepare: the loader is stepped (PLNone) or carried (others). *)
      destruct (Inf.Ctrl.cu_proto st) eqn:Hproto.
      + (* PLNone: cu_load (cu_drive st) is the joint_step loader component. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) =
          Loader.step (Inf.Ctrl.cu_load st)
            (MemClk.read_out (Inf.Ctrl.cu_mem st) (Loader.req (Inf.Ctrl.cu_load st)) None)).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn.
          repeat (rewrite let_pair_eq). cbn. reflexivity. }
        rewrite Heq.
        exact (Loader.out_sticky _ _ Hout).
      + (* PLGet: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
      + (* PLAlloc: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
      + (* PLFree: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
      + (* PLSave: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
    - (* CtlAlloc: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlReduce: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlApply: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlFree1: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlFree2: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlSave: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
  Qed.

  Lemma loader_out_sticky_iter (s1 : Inf.t) (q n : nat) :
    q <= n ->
    (forall k, q <= k -> k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s1) <> CtlGet) ->
    Loader.out (Inf.Ctrl.cu_load (iter Inf.step q s1)) <> None ->
    Loader.out (Inf.Ctrl.cu_load (iter Inf.step n s1)) <> None.
  Proof.
    intros Hle Hnoget Hout.
    assert (Hind : forall m,
      (forall k, q <= k -> k < q + m -> Inf.Ctrl.cu_ctl (iter Inf.step k s1) <> CtlGet) ->
      Loader.out (Inf.Ctrl.cu_load (iter Inf.step (q + m) s1)) <> None).
    { induction m as [| m IH]; intros Hnoget_m.
      - replace (q + 0) with q by lia. exact Hout.
      - assert (Hstep : iter Inf.step (q + S m) s1 = Inf.step (iter Inf.step (q + m) s1)).
        { assert (HqS : q + S m = S (q + m)). { lia. }
          rewrite HqS.
          rewrite (iter_step _ Inf.step (q + m) s1).
          reflexivity. }
        rewrite Hstep.
        apply (loader_out_sticky_through_step (iter Inf.step (q + m) s1)).
        + apply Hnoget_m; lia.
        + apply (IH).
          intros k Hk1 Hk2. apply Hnoget_m; lia. }
    assert (Hn_eq : q + (n - q) = n). { lia. }
    rewrite <- Hn_eq.
    apply Hind.
    intros k Hk1 Hk2. apply Hnoget; lia.
  Qed.

  Lemma last_alloc_entry (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s <> CtlAlloc ->
    (exists k, 0 < k /\ k <= n /\ Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    exists q, 0 < q /\ q <= n /\ Inf.Ctrl.cu_ctl (iter Inf.step q s) = CtlAlloc /\
              Inf.Ctrl.cu_ctl (iter Inf.step (q - 1) s) = CtlPrepare /\
              (forall j, q < j -> j <= n -> Inf.Ctrl.cu_ctl (iter Inf.step j s) = CtlAlloc ->
                         Inf.Ctrl.cu_ctl (iter Inf.step (j - 1) s) = CtlAlloc).
  Proof.
    induction n as [| n IH]; intros Hne Hex.
    - destruct Hex as [k [Hk0 [Hkle _]]]. lia.
    - destruct (classic (Inf.Ctrl.cu_ctl (iter Inf.step (S n) s) = CtlAlloc)) as [Halloc_sn | Hnot_sn].
      + destruct (classic (Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlPrepare)) as [Hprep_n | Hnot_prep].
        * exists (S n). repeat split.
          -- lia.
          -- lia.
          -- exact Halloc_sn.
          -- replace (S n - 1) with n by lia. exact Hprep_n.
          -- intros j Hj1 Hj2 _. lia.
        * assert (Hiter_sn : iter Inf.step (S n) s = Inf.step (iter Inf.step n s)).
          { rewrite (iter_step _ Inf.step n s). reflexivity. }
          assert (Hpred_alloc : Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlAlloc).
          { rewrite Hiter_sn in Halloc_sn.
            destruct (H.ctl_forward (iter Inf.step n s)) as [Hstay | Hnext].
            - rewrite Hstay in Halloc_sn. exact Halloc_sn.
            - exfalso. apply Hnot_prep. rewrite Hnext in Halloc_sn.
              destruct (Inf.Ctrl.cu_ctl (iter Inf.step n s)) eqn:Hpn; cbn in Halloc_sn; try discriminate Halloc_sn; reflexivity. }
          assert (Hnpos : 0 < n).
          { destruct n as [| n'].
            - cbn in Hpred_alloc. contradiction.
            - lia. }
          destruct (IH Hne (ex_intro _ n (conj Hnpos (conj (le_n n) Hpred_alloc))))
            as [q [Hq0 [Hqle [Hqalloc [Hqpred Hqmax]]]]].
          exists q. split; [exact Hq0 | split; [lia | split; [exact Hqalloc | split; [exact Hqpred |]]]].
          intros j Hj1 Hj2 Hjalloc.
          destruct (Nat.eq_dec j (S n)) as [Heq | Hne_j].
          ++ subst j. replace (S n - 1) with n by lia. exact Hpred_alloc.
          ++ apply (Hqmax j Hj1); [lia | exact Hjalloc].
      + assert (Hex_n : exists k, 0 < k /\ k <= n /\ Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
        { destruct Hex as [k [Hk0 [Hkle Hkalloc]]]. exists k. split; [exact Hk0 | split].
          - destruct (Nat.eq_dec k (S n)) as [Heq | Hne_k].
            + subst k. exfalso. apply Hnot_sn. exact Hkalloc.
            + lia.
          - exact Hkalloc. }
        destruct (IH Hne Hex_n) as [q [Hq0 [Hqle [Hqalloc [Hqpred Hqmax]]]]].
        exists q. split; [exact Hq0 | split; [lia | split; [exact Hqalloc | split; [exact Hqpred |]]]].
        intros j Hj1 Hj2 Hjalloc.
        destruct (Nat.eq_dec j (S n)) as [Heq | Hne_j].
        ++ subst j. exfalso. apply Hnot_sn. exact Hjalloc.
        ++ apply (Hqmax j Hj1); [lia | exact Hjalloc].
  Qed.

  Lemma reduction_terminal_loader_populated (s1 : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s1 = CtlGet ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s1) = CtlIdle ->
    Loader.out (Inf.Ctrl.cu_load (iter Inf.step n s1)) <> None.
  Proof.
    intros Hctl Hidle.
    pose proof (reaches_alloc1 s1 n Hctl Hidle) as Hra.
    destruct Hra as [q1 [Hq1pos [Hq1le [Hq1alloc _]]]].
    assert (Hne_alloc : Inf.Ctrl.cu_ctl s1 <> CtlAlloc).
    { intro Heq. rewrite Hctl in Heq. discriminate Heq. }
    destruct (last_alloc_entry s1 n Hne_alloc (ex_intro _ q1 (conj Hq1pos (conj Hq1le Hq1alloc))))
      as [q [Hqpos [Hqle [Hqalloc [Hqpred Hqmax]]]]].
    pose proof (Inf.alloc_entry_outs s1 q Hqpos Hqpred Hqalloc) as [l [Houtq _]].
    apply (loader_out_sticky_iter s1 q n Hqle).
    - intros k Hk1 Hk2 Hget.
      destruct (Nat.eq_dec k q) as [Heq | Hne_k].
      + subst k. rewrite Hqalloc in Hget. discriminate Hget.
      + assert (Hkq : q < k) by lia.
        assert (Hidle_k : Inf.Ctrl.cu_ctl (iter Inf.step (n - k) (iter Inf.step k s1)) = CtlIdle).
        { rewrite <- (iter_add _ Inf.step k (n - k) s1). replace (k + (n - k)) with n by lia. exact Hidle. }
        pose proof (reaches_alloc1 (iter Inf.step k s1) (n - k) Hget Hidle_k) as Hra2.
        destruct Hra2 as [q' [Hq'pos [Hq'le [Hq'alloc _]]]].
        set (P := fun j => k < j /\ j <= n /\ Inf.Ctrl.cu_ctl (iter Inf.step j s1) = CtlAlloc).
        assert (HexP : exists j, j <= n /\ P j).
        { exists (k + q'). split; [lia |].
          repeat split.
          - lia.
          - assert (Hform : iter Inf.step (k + q') s1 = iter Inf.step q' (iter Inf.step k s1)).
            { exact (iter_add _ Inf.step k q' s1). }
            lia.
          - assert (Hform : iter Inf.step (k + q') s1 = iter Inf.step q' (iter Inf.step k s1)).
            { exact (iter_add _ Inf.step k q' s1). }
            rewrite Hform. exact Hq'alloc. }
        pose proof (H.first_of P n HexP) as Hfirst.
        destruct Hfirst as [j [Hjle [HjP Hjmin]]].
        destruct HjP as [Hkj [Hjn Hjalloc]].
        assert (Hpred_alloc : Inf.Ctrl.cu_ctl (iter Inf.step (j - 1) s1) = CtlAlloc).
        { apply (Hqmax j); [lia | lia | exact Hjalloc]. }
        destruct (Nat.eq_dec (j - 1) k) as [Heq1 | Hne1].
        * subst. rewrite Hpred_alloc in Hget. discriminate Hget.
        * exfalso.
          assert (HnotP : ~ P (j - 1)).
          { apply (Hjmin (j - 1)). lia. }
          apply HnotP. repeat split.
          -- lia.
          -- lia.
          -- exact Hpred_alloc.
    - intro Heq. rewrite Houtq in Heq. discriminate Heq.
  Qed.

  Lemma unit_progress_CtlIdle (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlIdle ->
    Inf.Core.has_reducible_pair s ->
    (forall lhs, exists info, Rhs.rhs_map lhs = Some info) ->
    (forall p, In p (Stor.stored (Inf.Ctrl.cu_stor s)) ->
       exists pa1 pa2, Loader.prepare
         (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a) p
         = Some (pa1, pa2)) ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hred Hrhs_total Hprep_stored.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpg1 Hwc_rest].
    destruct Hwc_rest as [Hloadout Hwc_rest].
    destruct Hwc_rest as [Hbusy Hwc_rest].
    destruct Hwc_rest as [Hproc Hwc_rest].
    destruct Hwc_rest as [Hsz1 Hwc_rest].
    destruct Hwc_rest as [Hsz2 Hwc_rest].
    destruct Hwc_rest as [Hps Hwc_rest].
    destruct Hwc_rest as [Hpa Hwc_rest].
    destruct Hwc_rest as [Hpa2 Hwc_rest].
    destruct Hwc_rest as [Hfree Hwc_rest].
    destruct Hwc_rest as [Hdone Hwc_rest].
    destruct Hwc_rest as [Hpf Hwc_rest].
    destruct Hwc_rest as [Hpf2 Hproto_none].
    destruct Hproto_none as [_ Hwc_rest].
    destruct Hwc_rest as [Hwr0 [Hrd0 Hparts]].
    set (s1 := Inf.step s).
    pose proof (step_idle_to_get s Hctl Hred) as Htrans.
    repeat (rewrite let_pair_eq in Htrans).
    cbn in Htrans.
    destruct Htrans as [Hctl_s1 Htrans].
    destruct Htrans as [Hproto_s1 Htrans].
    destruct Htrans as [Hstor_s1 Htrans].
    destruct Htrans as [Hload_s1 Htrans].
    destruct Htrans as [Halloc_s1 Htrans].
    destruct Htrans as [Hred_s1 Htrans].
    destruct Htrans as [Hproc_s1 [Hrhs_s1 Hmem_s1]].
    (* init_get_proto is preserved by the CtlIdle->CtlGet step. *)
    assert (Hinit_eq : Inf.Ctrl.init_get_proto (Inf.step s) = Inf.Ctrl.init_get_proto s).
    { unfold Inf.Ctrl.init_get_proto.
      repeat (rewrite let_pair_eq).
      rewrite Hstor_s1.
      reflexivity. }
    (* The extra CtlGet conjunct: in_flight (step stor) = false. *)
    pose proof (Inf.get_entry_pg_quiescent s Hwc_orig Hctl Hctl_s1) as Hpgq.
    (* Inf.Core.well_configured s1 (CtlGet case, 15 conjuncts). *)
    assert (Hwr : MemClk.in_flight_write (Inf.Ctrl.cu_mem s) = false).
    { exact Hwr0. }
    assert (Hrd : MemClk.in_flight_read (Inf.Ctrl.cu_mem s) = false).
    { exact Hrd0. }
    assert (Hparts_s1 : Inf.Core.parts_reachable s1).
    { exact (H.parts_reachable_iter s 1 Hparts). }
    destruct Hparts_s1 as [Hreach_alloc [Hreach_stor Hreach_rhs]].
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { wc_reestablish s1 Hctl_s1.
      all: try (wc_close s1 Hstor_s1 Hload_s1 Hred_s1 Hproc_s1 Halloc_s1 Hrhs_s1 Hinit_eq).
      - rewrite Hmem_s1. exact Hwr.
      - rewrite Hmem_s1. exact Hrd. }
    (* Inf.Core.has_reducible_pair s1: the storage is preserved, and
       ctl_has_reducible_pair is a function of the storage alone. *)
    assert (Hred_s1' : Inf.Core.has_reducible_pair s1).
    {
      unfold Inf.Core.has_reducible_pair, Inf.Core.has_reducible_pair.
      unfold Inf.Core.has_reducible_pair, Inf.Core.has_reducible_pair in Hred.
      assert (Hhrp_eq : Inf.Ctrl.ctl_has_reducible_pair s1 = Inf.Ctrl.ctl_has_reducible_pair s).
      {
        unfold Inf.Ctrl.ctl_has_reducible_pair, s1.
        cbn.
        rewrite Hstor_s1.
        reflexivity.
      }
      rewrite Hhrp_eq.
      exact Hred.
    }
    (* Downstream: the CtlGet -> ... -> CtlIdle pipeline (one cycle of slack).
       [unit_progress_CtlGet] reseeds the loader at the [CtlGet -> CtlPrepare]
       transition, so no first-output premise on [cu_load s] is needed here. *)
    (* Transport [Hprep_stored] to [s1] along storage/proc preservation. *)
    assert (Hprep_stored_s1 : forall p, In p (Stor.stored (Inf.Ctrl.cu_stor s1)) ->
       exists pa1 pa2, Loader.prepare
         (fun a => MemClk.mem (Inf.Ctrl.cu_mem s1) a) p
         = Some (pa1, pa2)).
    { intros p Hin. change s1 with (Inf.step s) in Hin |- *.
      rewrite Hstor_s1 in Hin. rewrite Hmem_s1.
      exact (Hprep_stored p Hin). }
    pose proof (G.unit_progress_CtlGet s1 Hwc_s1 Hred_s1' Hctl_s1 Hrhs_total Hprep_stored_s1) as Hpipe.
    destruct Hpipe as [n Hrest].
    destruct Hrest as [Hn Hcomp].
    (* [global_cycle_bound] is constant, so it is the same at [s1] and [s]. *)
    assert (Hgcb : Inf.Core.global_cycle_bound s1 = Inf.Core.global_cycle_bound s).
    { unfold Inf.Core.global_cycle_bound. reflexivity. }
    (* Truncate the downstream completed reduction to its first [CtlIdle]
       return, then prepend the [CtlIdle -> CtlGet] step. *)
    assert (Hidle_endpoint : Inf.Ctrl.cu_ctl (iter Inf.step n s1) = CtlIdle).
    { exact (H.completed_reduction_idle _ _ Hcomp). }
    assert (Hn_pos : 0 < n).
    { destruct n as [| n'].
      - cbn in Hidle_endpoint. change s1 with (Inf.step s) in Hidle_endpoint.
        rewrite Hctl_s1 in Hidle_endpoint. discriminate Hidle_endpoint.
      - lia. }
    assert (Hnonidle_s1 : Inf.Ctrl.cu_ctl s1 <> CtlIdle).
    { intro Hbad. change s1 with (Inf.step s) in Hbad.
      rewrite Hctl_s1 in Hbad. discriminate Hbad. }
    pose proof (H.first_idle_completed s1 n Hnonidle_s1 Hn_pos Hidle_endpoint) as [m [Hm_le Hcomp_m]].
    assert (Hidle_m : Inf.Ctrl.cu_ctl (iter Inf.step m s1) = CtlIdle).
    { exact (H.completed_reduction_idle _ _ Hcomp_m). }
    assert (Hctl_s1' : Inf.Ctrl.cu_ctl s1 = CtlGet). { exact Hctl_s1. }
    pose proof (reduction_terminal_loader_populated s1 m Hctl_s1' Hidle_m) as Hpop.
    assert (Hiter_m : iter Inf.step (1 + m) s = iter Inf.step m s1).
    { cbn. change (Inf.step s) with s1. reflexivity. }
    assert (Hstep_nonidle : Inf.Ctrl.cu_ctl (Inf.step s) <> CtlIdle).
    { intro Hbad. rewrite Hctl_s1 in Hbad. discriminate Hbad. }
    assert (Hcomp_m' : Inf.Core.completed_reduction (Inf.step s) (iter Inf.step m (Inf.step s))).
    { exact Hcomp_m. }
    (* s <> iter step (1+m) s: the loader distinguishes the two [CtlIdle]
       endpoints (out = None at the entry, populated at the terminal). *)
    assert (Hneq : s <> iter Inf.step (1 + m) s).
    { intro Heq.
      assert (Hout_term : Loader.out (Inf.Ctrl.cu_load (iter Inf.step (1 + m) s)) <> None).
      { rewrite Hiter_m. exact Hpop. }
      assert (Hload_eq : Inf.Ctrl.cu_load s = Inf.Ctrl.cu_load (iter Inf.step (1 + m) s)).
      { rewrite <- Heq. reflexivity. }
      assert (Hout_same : Loader.out (Inf.Ctrl.cu_load s) = Loader.out (Inf.Ctrl.cu_load (iter Inf.step (1 + m) s))).
      { rewrite Hload_eq. reflexivity. }
      rewrite Hloadout in Hout_same.
      exact (Hout_term (eq_sym Hout_same)). }
    exists (1 + m).
    split.
    - rewrite Hgcb in Hn. lia.
    - exact (H.completed_reduction_cons s m Hstep_nonidle Hcomp_m' Hneq).
  Qed.

End MakeIdle.
