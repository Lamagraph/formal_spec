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

Module MakeFree1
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
   Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor Rhs agent_size agent_tag Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

   Tactic Notation "cr_split" :=
     unfold Inf.Core.completed_reduction;
     split.

  Lemma unit_progress_CtlFree1 (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for free1_progress (which expects Inf.Core.well_configured s). *)
    assert (Hwc_orig : Inf.Core.well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from Inf.Core.well_configured (CtlFree1 case: 4 conjuncts). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
    { exact (proj1 Hwc). }
    assert (Hpf_q : Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
    { exact (proj1 (proj2 Hwc)). }
    assert (Hpf_q2 : Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s) None) = false).
    { exact (proj1 (proj2 (proj2 Hwc))). }
    assert (Hproto : Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree (Inf.Ctrl.init_free_proto s)).
    { exact (proj2 (proj2 (proj2 Hwc))). }
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s Hwc_orig Hctl Hproto) as Hf1.
    destruct Hf1 as [n1 Hrest1].
    destruct Hrest1 as [Hn1 Hrest2].
    destruct Hrest2 as [Hctl1 Hrest3].
    destruct Hrest3 as [Hn1pos Hs1_proto].
    destruct Hs1_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto1 Hrest6].
    destruct Hrest6 as [Haux1 Hrest7].
    destruct Hrest7 as [Hphase1 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s1 = iter step n1 s is the CtlFree2 entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlFree2).
    { exact Hctl1. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n1.
       From the "first pending2" fact (Hfirst_pend2) + free1_stay_when_pending. *)
    assert (Hstay_s : forall k, k < n1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n1 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n1). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s (Inf.Ctrl.init_free_proto s) (n1 - 1)
                 Hctl Hproto Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n1 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s1 = snd (free_traj (init_free_proto s) (cu_alloc s) n1).
       Bridges the machine allocator at the CtlFree2 entry to the trajectory. *)
    assert (Halloc_s1_traj :
      Inf.Ctrl.cu_alloc s1 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)).
    {
      pose proof (H.free1_exit_alloc_eq_traj s (Inf.Ctrl.init_free_proto s) n1
                 Hctl Hproto Hstay_s Hn1pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s) is held along the
       trajectory for every step k <= n1 (H.req_held_along_free_traj). *)
    pose proof (H.req_held_along_free_traj s n1 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s1) = false: the free port is quiescent at the
       CtlFree2 entry. Bridges cu_alloc s1 to the trajectory (Halloc_s1_traj),
       then free_traj_phase_inflight (phase@n1 = CheckReady, so the free port
       is closed, not in the Wait window). *)
    assert (Hinflight_s1 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1) = false).
    {
      rewrite Halloc_s1_traj.
      set (frst0_s := Inf.Ctrl.init_free_proto s).
      set (A0_s := Inf.Ctrl.cu_alloc s).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s A0_s n1))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s) = CheckReady).
      { change (frst0_s) with (Inf.Ctrl.init_free_proto s).
        cbn.
        reflexivity. }
      (* phase@n1 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase1). *)
      assert (Hph_n1 : fst (fst (fst (Inf.free_traj frst0_s A0_s n1))) = CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s A0_s n1))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)))).
        rewrite <- Hfrst0_eq.
        exact Hphase1. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s) frst0_s A0_s n1
                 Hph0 Hpa_q Hpf_q Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n1 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* ADMIT 1: Inf.Core.well_configured carry-through to the CtlFree2 entry. *)
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s1.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
        exact Hinflight_s1.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s1) None Hinflight_s1).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n1 s)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n1 s) = Inf.Ctrl.PLFree frst0').
        { exact Hproto1. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux1. }
        assert (Hc3 : fst (fst frst0') = CheckReady).
        { exact Hphase1. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s1 frst0' t Hwc_s1 Hctl_s1 Hproto1 Haux1 Hphase1) as Hf2.
    destruct Hf2 as [n2 [Hn2 Hctl2]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlSave).
    { exact Hctl2. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s2) = CtlIdle).
    { exact (Inf.save_progress s2 Hctl_s2). }
    (* n = n1 + n2 + 1. *)
    exists (n1 + n2 + 1).
    split.
    - (* n1 + n2 + 1 <= Inf.Core.global_cycle_bound s. *)
      unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Inf.Ctrl.cu_proc s)).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound chains to X via step_mono + alloc_free_mono x2. *)
      set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono A0 None None None (Some (0, 0))). }
      assert (Halloc_mono0a :
        Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound chains to X via step_mono + free_mono + alloc chain. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
      (* cu_alloc s1 = snd (free_traj (init_free_proto s) (cu_alloc s) n1)
         (Halloc_s1_traj); the trajectory's cycle_bound decreases to cu_alloc s
         (= A0), then the alloc chain A0 <= A1 <= A2 = X. *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s1_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
          + exact Hcb_dec.
          + change (Inf.Ctrl.cu_alloc s) with A0.
            apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* n1 + n2 + 1 <= T0 + T1 + 7, from Hn1 (n1 <= T0 + 3) and Hn2 (n2 <= T1 + 3). *)
      change (Inf.Ctrl.cu_alloc s) with A0 in Hn1.
      assert (Hbound : n1 + n2 + 1 <= T0 + T1 + 7).
      { lia. }
      (* T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X:
          T0 <= X, T1 <= X, 7 <= 19, all CB terms >= 0. *)
      apply Nat.le_trans with (T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (X + X + 7).
      { lia. }
      lia.
    - (* Inf.Core.completed_reduction s (iter step (n1 + n2 + 1) s). *)
      unfold Inf.Core.completed_reduction.
      (* iter step (n1 + n2 + 1) s = step (iter step (n1 + n2) s). *)
      assert (Hiter : iter Inf.step (n1 + n2 + 1) s = Inf.step (iter Inf.step (n1 + n2) s)).
      { assert (Hadd : n1 + n2 + 1 = S (n1 + n2)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2) s).
        rewrite (iter_comm _ Inf.step (n1 + n2) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        assert (Hiter2 : iter Inf.step (n1 + n2) s = iter Inf.step n2 (iter Inf.step n1 s)).
        {
          rewrite (iter_add _ Inf.step n1 n2 s).
          reflexivity. }
        rewrite Hiter2.
        change (iter Inf.step n2 (iter Inf.step n1 s)) with (iter Inf.step n2 s1).
        assert (Hstep_s2 : Inf.step (iter Inf.step n2 s1) = Inf.step s2).
        { change (iter Inf.step n2 s1) with s2. reflexivity. }
        rewrite Hstep_s2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter Inf.step (n1 + n2) s = iter Inf.step n2 (iter Inf.step n1 s)).
        {
          rewrite (iter_add _ Inf.step n1 n2 s).
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        change (iter Inf.step n2 (iter Inf.step n1 s)) with (iter Inf.step n2 s1) in Hctl_eq.
        assert (Hstep_s2 : Inf.step (iter Inf.step n2 s1) = Inf.step s2).
        { change (iter Inf.step n2 s1) with s2. reflexivity. }
        rewrite Hstep_s2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

End MakeFree1.
