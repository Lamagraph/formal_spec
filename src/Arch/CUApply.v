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

Module MakeApply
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

  Lemma unit_progress_CtlApply (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlApply ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Extract the conjuncts from Inf.Core.well_configured (CtlApply case: 5 conjuncts). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hproc [Hpf [Hpf2 Hproto]]]].
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (Inf.apply_to_free1 s Hctl Hproto Hproc) as Hatf.
    destruct Hatf as [n1 Hrest_atf].
    destruct Hrest_atf as [Hn1pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn1 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay Hrest_atf4].
    destruct Hrest_atf4 as [Hctl1 Hproto_atf].
    (* s1 = iter step n1 s is the CtlFree1 entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlFree1).
    { exact Hctl1. }
    (* Carry-through: Inf.Core.well_configured s1 (at the CtlFree1 entry). The
    allocator is not driven during CtlApply (cu_drive only steps the
    processor), so cu_alloc s1 = cu_alloc s. *)
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { exact (H.apply_alloc_invariant_lt s n1 Hctl Hstay). }
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { wc_reestablish s1 Hctl_s1. all: wc_close s1 Halloc_unchanged. }
    (* Keep a copy of Hwc_s1 for free1_progress. *)
    assert (Hwc_s1_orig : Inf.Core.well_configured s1).
    { exact Hwc_s1. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s1)). *)
    unfold Inf.Core.well_configured in Hwc_s1.
    rewrite Hctl_s1 in Hwc_s1.
    cbn in Hwc_s1.
    destruct Hwc_s1 as [Hpa1 [Hpf1 [Hpf2_1 Hproto1]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s1 Hwc_s1_orig Hctl_s1 Hproto1) as Hf1.
    destruct Hf1 as [n2 Hrest1].
    destruct Hrest1 as [Hn2 Hrest2].
    destruct Hrest2 as [Hctl2 Hrest3].
    destruct Hrest3 as [Hn2pos Hs2_proto].
    destruct Hs2_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto2 Hrest6].
    destruct Hrest6 as [Haux2 Hrest7].
    destruct Hrest7 as [Hphase2 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s2 = iter step n2 s1 is the CtlFree2 entry. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree2).
    { exact Hctl2. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n2.
       From the "first pending2" fact (Hfirst_pend2) + free1_stay_when_pending. *)
    assert (Hstay_s1 : forall k, k < n2 -> Inf.Ctrl.cu_ctl (iter Inf.step k s1) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n2 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n2). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s1 (Inf.Ctrl.init_free_proto s1) (n2 - 1)
                 Hctl_s1 Hproto1 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n2 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s2 = snd (free_traj (init_free_proto s1) (cu_alloc s1) n2).
       Bridges the machine allocator at the CtlFree2 entry to the trajectory. *)
    assert (Halloc_s2_traj :
      Inf.Ctrl.cu_alloc s2 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)).
    {
      pose proof (H.free1_exit_alloc_eq_traj s1 (Inf.Ctrl.init_free_proto s1) n2
                 Hctl_s1 Hproto1 Hstay_s1 Hn2pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s1) is held along the
       trajectory for every step k <= n2 (H.req_held_along_free_traj). *)
    pose proof (H.req_held_along_free_traj s1 n2 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s2) = false: the free port is quiescent at the
       CtlFree2 entry. Bridges cu_alloc s2 to the trajectory (Halloc_s2_traj),
       then free_traj_phase_inflight (phase@n2 = CheckReady, so the free port
       is closed, not in the Wait window). *)
    assert (Hinflight_s2 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2) = false).
    {
      rewrite Halloc_s2_traj.
      set (frst0_s1 := Inf.Ctrl.init_free_proto s1).
      set (A0_s1 := Inf.Ctrl.cu_alloc s1).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s1 A0_s1 n2))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s1) = CheckReady).
      { change (frst0_s1) with (Inf.Ctrl.init_free_proto s1).
        cbn.
        reflexivity. }
      (* phase@n2 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase2). *)
      assert (Hph_n2 : fst (fst (fst (Inf.free_traj frst0_s1 A0_s1 n2))) = CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s1 A0_s1 n2))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)))).
        rewrite <- Hfrst0_eq.
        exact Hphase2. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s1) frst0_s1 A0_s1 n2
                 Hph0 Hpa1 Hpf1 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n2 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: Inf.Core.well_configured s2 (at the CtlFree2 entry). *)
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s2) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
        exact Hinflight_s2.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s2) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s2) None Hinflight_s2).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s2) with (Inf.Ctrl.cu_proto (iter Inf.step n2 s1)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n2 s1) = Inf.Ctrl.PLFree frst0').
        { exact Hproto2. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux2. }
        assert (Hc3 : fst (fst frst0') = CheckReady).
        { exact Hphase2. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s2 frst0' t Hwc_s2 Hctl_s2 Hproto2 Haux2 Hphase2) as Hf2.
    destruct Hf2 as [n3 [Hn3 Hctl3]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s3 := iter Inf.step n3 s2).
    assert (Hctl_s3 : Inf.Ctrl.cu_ctl s3 = CtlSave).
    { exact Hctl3. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s3) = CtlIdle).
    { exact (Inf.save_progress s3 Hctl_s3). }
    (* n = n1 + n2 + n3 + 1. *)
    exists (n1 + n2 + n3 + 1).
    split.
    - (* n1 + n2 + n3 + 1 <= Inf.Core.global_cycle_bound s. *)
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
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
      (* cu_alloc s1 = A0 (the allocator is not driven during CtlApply). *)
      assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = A0).
      { exact (H.apply_alloc_invariant_lt s n1 Hctl Hstay). }
      rewrite Halloc_s1 in Hstep_mono0.
      (* cycle_bound A0 <= cycle_bound A1 <= cycle_bound A2 = X. *)
      assert (Halloc_mono0a :
        Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { unfold T0.
        rewrite Halloc_s1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = snd (free_traj (init_free_proto s1) (cu_alloc s1) n2)
         (Halloc_s2_traj); the trajectory's cycle_bound decreases to cu_alloc s1,
         which equals A0 (Halloc_s1: the allocator is not driven during CtlApply). *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s2_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s1.
            apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* n1 + n2 + n3 + 1 <= CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + 1 <= CBa + T0 + T1 + 7).
      { lia. }
      (* CBa + T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      apply Nat.le_trans with (CBa + T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (CBa + X + X + 7).
      { lia. }
      lia.
    - (* Inf.Core.completed_reduction s (iter step (n1 + n2 + n3 + 1) s). *)
      unfold Inf.Core.completed_reduction.
      (* iter step (n1 + n2 + n3 + 1) s = step (iter step (n1 + n2 + n3) s). *)
      assert (Hiter : iter Inf.step (n1 + n2 + n3 + 1) s = Inf.step (iter Inf.step (n1 + n2 + n3) s)).
      { assert (Hadd : n1 + n2 + n3 + 1 = S (n1 + n2 + n3)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2 + n3) s).
        rewrite (iter_comm _ Inf.step (n1 + n2 + n3) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + n3 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        (* iter step (n1 + n2 + n3) s = iter step n3 (iter step (n1 + n2) s) = iter step n3 s2 = s3. *)
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3) s = s3).
        {
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s))) with (iter Inf.step n3 s2).
          change (iter Inf.step n3 s2) with s3.
          reflexivity. }
        rewrite Hiter2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + n3 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + n3 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3) s = s3).
        {
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s))) with (iter Inf.step n3 s2).
          change (iter Inf.step n3 s2) with s3.
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

End MakeApply.
