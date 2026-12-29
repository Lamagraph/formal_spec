(**
 * CUFree1 — the [CtlFree1] phase functor ([MakeFree1]).
 *
 * Entry: [Inf.Core.well_configured] and [Inf.Ctrl.cu_ctl s = CtlFree1].
 * Exit: a [completed_reduction] within [Inf.Core.global_cycle_bound].
 * Discharges [unit_progress_CtlFree1]. Reuses [CUHelpers] ([H]) only:
 * the [free1_suffix] tail, its [free1_tight_le_global] cap, and
 * [first_idle_completed], over the [Inf] state and step.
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

Module MakeFree1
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


  Lemma unit_progress_CtlFree1 (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* The [CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle] tail is
       [H.free1_suffix]; its tight bound is discharged against
       [global_cycle_bound] by [H.free1_tight_le_global]. *)
    pose proof (H.free1_suffix s Hwc Hctl) as [n [Hn_pos [Hn Hend]]].
    (* Extract Alloc.reachable from Hwc's trailing parts_reachable. *)
    pose proof Hwc as Hwc'.
    unfold Inf.Core.well_configured in Hwc'.
    rewrite Hctl in Hwc'.
    cbn in Hwc'.
    destruct Hwc' as [_ [_ [_ [_ [_ [_ Hwc']]]]]].
    destruct Hwc' as [Ha [_ _]].
    assert (Hn_global : n <= Inf.Core.global_cycle_bound s).
    { eapply Nat.le_trans; [exact Hn | exact (H.free1_tight_le_global s s eq_refl Ha)]. }
    assert (Hnonidle : Inf.Ctrl.cu_ctl s <> CtlIdle).
    { rewrite Hctl. discriminate. }
    destruct (H.first_idle_completed s n Hnonidle Hn_pos Hend) as [m [Hmle Hcomp]].
    exists m. split.
    - eapply Nat.le_trans; [exact Hmle | exact Hn_global].
    - exact Hcomp.
  Qed.

End MakeFree1.
