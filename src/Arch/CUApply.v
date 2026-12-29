(**
 * CUApply — the [CtlApply] phase functor ([MakeApply]).
 *
 * Entry: [Inf.Core.well_configured] and [Inf.Ctrl.cu_ctl s = CtlApply].
 * Exit: a [completed_reduction] within [Inf.Core.global_cycle_bound].
 * Discharges [unit_progress_CtlApply]. Reuses [Inf.apply_to_free1] for
 * the [CtlApply -> CtlFree1] leg and [CUHelpers] ([H]) for the free
 * suffix ([free1_suffix]) and first-idle completion.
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

Module MakeApply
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


  Lemma unit_progress_CtlApply (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlApply ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* First leg: [CtlApply -> CtlFree1] ([apply_to_free1]). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hproc [Hpf [Hpf2 [Hproto [Hinit [Hwr [Hrd Hparts]]]]]]]].
    destruct Hinit as [d [st0 Hproc_init]].
    pose proof (Inf.apply_to_free1 s d st0 Hctl Hproto Hproc_init) as Hatf.
    destruct Hatf as [n1 Hrest_atf].
    destruct Hrest_atf as [Hn1pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn1 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay Hrest_atf4].
    destruct Hrest_atf4 as [Hctl1 Hproto_atf].
    rewrite <- Hproc_init in Hn1.
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlFree1). { exact Hctl1. }
    (* Carry-through: [well_configured] at the [CtlFree1] entry. The
       allocator is not driven during [CtlApply]. *)
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { exact (H.apply_alloc_invariant_lt s n1 Hctl Hstay). }
    assert (Hparts_s1 : Inf.Core.parts_reachable s1).
    { exact (H.parts_reachable_iter s n1 Hparts). }
    destruct Hparts_s1 as [Hreach_alloc [Hreach_stor Hreach_rhs]].
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { wc_reestablish s1 Hctl_s1.
      all: try (wc_close s1 Halloc_unchanged).
      - assert (Hq : MemClk.in_flight_write (Inf.Ctrl.cu_mem s1) = false /\
                     MemClk.in_flight_read (Inf.Ctrl.cu_mem s1) = false).
        { unfold s1. apply (H.apply_exit_mem_quiescent s d st0 n1 Hctl Hproto Hproc_init Hwr Hrd Hstay Hctl1). }
        exact (proj1 Hq).
      - assert (Hq : MemClk.in_flight_write (Inf.Ctrl.cu_mem s1) = false /\
                     MemClk.in_flight_read (Inf.Ctrl.cu_mem s1) = false).
        { unfold s1. apply (H.apply_exit_mem_quiescent s d st0 n1 Hctl Hproto Hproc_init Hwr Hrd Hstay Hctl1). }
        exact (proj2 Hq). }
    (* The [CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle] tail is
       [H.free1_suffix]; the first-leg bound plus the tight tail bound
       discharge against [global_cycle_bound] inline below (via the
       product-form bound [Hprod] and the [Alloc] caps). *)
    pose proof (H.free1_suffix s1 Hwc_s1 Hctl_s1) as [n2 [Hn2_pos [Hn2 Hend_s1]]].
    assert (Hcb_init : Processor.cycle_bound (Inf.Ctrl.cu_proc s) true <= Processor.init_cycle_bound).
    { rewrite Hproc_init. exact (Processor.cycle_bound_init d st0). }
    assert (Hwl : Processor.write_bound (Inf.Ctrl.cu_mem s) d <= MemClk.write_cap).
    { unfold Processor.write_bound.
      induction (Processor.encode d) as [| aw rest IH]; simpl.
      - lia.
      - pose proof (MemClk.cycle_bound_write_le (Inf.Ctrl.cu_mem s) aw) as Haw. lia. }
    assert (Hprod : S (Processor.cycle_bound (Inf.Ctrl.cu_proc s) true)
                    * S (Processor.write_bound (Inf.Ctrl.cu_mem s) d)
                    <= S (Processor.init_cycle_bound) * S (MemClk.write_cap)).
    { apply Nat.mul_le_mono; lia. }
    assert (Hbound : n1 + n2 <= Inf.Core.global_cycle_bound s).
    { apply Nat.le_trans with
        (S (Processor.cycle_bound (Inf.Ctrl.cu_proc s) true)
         * S (Processor.write_bound (Inf.Ctrl.cu_mem s) d)
         + (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
            + Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0)) + 7)).
      - lia.
      - unfold Inf.Core.global_cycle_bound.
        pose proof (H.pf_cycle_bound_step_le_chain (Inf.Ctrl.cu_alloc s1)
                      Hreach_alloc) as Hstep.
        assert (Hunstep : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))
                          <= Alloc.init_cycle_bound).
        { unfold Inf.Ctrl.PF.Rp.cycle_bound.
          exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s1) Hreach_alloc
                   None (Some (0, 0))). }
        lia. }
    assert (Hendpoint : Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2) s) = CtlIdle).
    { assert (Hiter : iter Inf.step (n1 + n2) s = iter Inf.step n2 s1).
      { rewrite (iter_add _ Inf.step n1 n2 s). reflexivity. }
      rewrite Hiter. exact Hend_s1. }
    assert (Hnonidle : Inf.Ctrl.cu_ctl s <> CtlIdle).
    { rewrite Hctl. discriminate. }
    destruct (H.first_idle_completed s (n1 + n2) Hnonidle ltac:(lia) Hendpoint) as [n [Hnle Hcomp]].
    exists n. split.
    - eapply Nat.le_trans; [exact Hnle | exact Hbound].
    - exact Hcomp.
  Qed.

End MakeApply.
