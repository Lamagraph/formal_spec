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


Open Scope nat_scope.
Open Scope bool_scope.

Module MakeFree2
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



   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

   Tactic Notation "cr_split" :=
     unfold Inf.Core.completed_reduction;
     split.

  Lemma unit_progress_CtlFree2 (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlFree2 ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for free2_progress (which expects Inf.Core.well_configured s). *)
    assert (Hwc_orig : Inf.Core.well_configured s).
    { exact Hwc. }
    (* Extract the existential from Inf.Core.well_configured (CtlFree2 case: 3 conjuncts). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    assert (Hexist : exists (frst0 : Inf.Ctrl.PF.state) (p : nat * nat),
      Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree frst0 /\
      snd (fst frst0) = FreePending2 p /\
      fst (fst frst0) = CheckReady).
    { destruct Hwc as [_ [_ H3]]. exact H3. }
    destruct Hexist as [frst0 [p [Hproto [Haux Hphase]]]].
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s frst0 p Hwc_orig Hctl Hproto Haux Hphase) as Hf2.
    destruct Hf2 as [n1 [Hn1 Hctl1]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlSave).
    { exact Hctl1. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s1) = CtlIdle).
    { exact (Inf.save_progress s1 Hctl_s1). }
    (* n = n1 + 1. *)
    exists (n1 + 1).
    split.
    - (* n1 + 1 <= Inf.Core.global_cycle_bound s. *)
      unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      (* Shrink the goal: bind each CB term to a short name so the
          arithmetic solver constructs a small witness. *)
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Inf.Ctrl.cu_proc s)).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* Goal is now: n1 + 1 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      (* cycle_bound_step_mono: stepping does not increase the free cycle_bound. *)
      assert (Hstep_mono :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono A0 None None None (Some (0, 0))). }
      (* cycle_bound_alloc_free_mono (twice): allocating does not decrease
          the free cycle_bound. *)
      assert (Halloc_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono2 :
        Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* Chain: step_mono + alloc_mono1 + alloc_mono2. *)
      assert (Hchain :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono1.
        exact Halloc_mono2. }
      (* Rewrite Hn1 to use A0 (so lia can connect it to Hchain). *)
      change (Inf.Ctrl.cu_alloc s) with A0 in Hn1.
      (* n1 + 1 <= X + 4, from Hn1 (n1 <= T + 3) and Hchain (T <= X). *)
      assert (Hn1b : n1 + 1 <= X + 4).
      { lia. }
      (* X + 4 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X:
          all CB terms and X are nat (>= 0) and 4 <= 19. *)
      apply Nat.le_trans with (X + 4).
      exact Hn1b.
      lia.
    - (* Inf.Core.completed_reduction s (iter step (n1 + 1) s). *)
      unfold Inf.Core.completed_reduction.
      (* iter step (n1 + 1) s = step (iter step n1 s) = step s1.
          (Cannot [revert s]: s is used in Hwc. Use iter_S + iter_comm.) *)
      assert (Hiter : iter Inf.step (n1 + 1) s = Inf.step (iter Inf.step n1 s)).
      { assert (Hadd : n1 + 1 = S n1).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step n1 s).
        rewrite (iter_comm _ Inf.step n1 s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        exact Hsave.
      + (* s <> iter step (n1 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        (* Bridge the [set] variable: step (iter step n1 s) = step s1. *)
        change (Inf.step (iter Inf.step n1 s)) with (Inf.step s1) in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

End MakeFree2.
