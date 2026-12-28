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
    (* 98-S4: the [CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle] tail is
       [H.free1_suffix]; its tight bound is discharged against
       [global_cycle_bound] by [H.free1_tight_le_global]. *)
    pose proof (H.free1_suffix s Hwc Hctl) as [n [Hn_pos [Hn Hend]]].
    assert (Hn_global : n <= Inf.Core.global_cycle_bound s).
    { eapply Nat.le_trans; [exact Hn | exact (H.free1_tight_le_global s s eq_refl)]. }
    assert (Hnonidle : Inf.Ctrl.cu_ctl s <> CtlIdle).
    { rewrite Hctl. discriminate. }
    destruct (H.first_idle_completed s n Hnonidle Hn_pos Hend) as [m [Hmle Hcomp]].
    exists m. split.
    - eapply Nat.le_trans; [exact Hmle | exact Hn_global].
    - exact Hcomp.
  Qed.

End MakeFree1.
