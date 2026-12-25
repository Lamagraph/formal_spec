(**
 * ComputeUnitImpl — the [ComputeUnitSig] packaging functor (65-S5).
 *
 * This module packages [MakeComputeUnit] ([MakeComputeUnit.v]) as an
 * implementation of the abstract [ComputeUnitSig] ([ComputeUnit.v]).
 * It instantiates [MakeComputeUnit] once and discharges every
 * [ComputeUnitSig] [Parameter] from the corresponding internal form
 * proved there (or, for [inv_preservation], in [Inf.IB] / [InfraBridge.v]):
 *
 * | [ComputeUnitSig] | discharged by |
 * |---|---|
 * | [t], [init], [step], [status], [has_reducible_pair], [completed_reduction], [global_cycle_bound], [rep_inv], [well_configured] | the same-named [MakeComputeUnit] aliases (via [Inf] / [Inf.Core]) |
 * | [inv_preservation] | [Impl.Inf.IB.inv_preservation] |
 * | [unit_progress] | per-phase dispatch (see below) |
 * | [one_step_soundness] | [Impl.one_step_soundness], via [status s = CuIdle] iff [cu_ctl s = CtlIdle] |
 *
 * **Premise bridges.** [MakeComputeUnit.unit_progress] carries two
 * extra premises the signature does not have: [Hrhs_total] and
 * [Hppair]. Instead of calling it, [unit_progress] here dispatches
 * directly on the controller phase to the per-phase lemmas, so each
 * premise is supplied only where it is actually used:
 * * [Hrhs_total] is [Rhs.rhs_map_total] (a [RhsShapeSig] law).
 * * [CtlPrepare] needs [Hppair]; it is derived from the [rep_inv]
 *   [CtlPrepare] arm, which pins [cu_load s] to a [Loader.init]
 *   iterate, plus the [LoaderSig] first-output law
 *   [Loader.init_out_ppair] (via [iter_add]).
 * * [CtlAlloc] needs only a single [Loader.out = Some (PPair _ _)] at
 *   [cu_load s], extracted from the [well_configured] [CtlAlloc] arm.
 * * [CtlIdle] / [CtlGet] need no first-output premise at all: the
 *   loader is reseeded at the [CtlGet -> CtlPrepare] transition, so
 *   their per-phase lemmas were restated without [Hppair] (65-S5).
 *   The old, over-strong [Hppair] on the pre-seed loader state is not
 *   derivable from the part contracts (a non-[init] loader state with
 *   [out = None] may step to [PFail]) — and is not needed.
 * * [CtlReduce] / [CtlApply] / [CtlFree1] / [CtlFree2] / [CtlSave]
 *   need no extra premise.
 *
 * [one_step_soundness] is aligned the other way: the signature states
 * the idleness premise as [status s = CuIdle], and [status] maps
 * [CtlIdle] to [CuIdle] and every other phase to [CuReducing], so it
 * is exactly [cu_ctl s = CtlIdle], the premise of
 * [Impl.one_step_soundness].
 *
 * **Acceptance test.** Instantiating this functor is the #65
 * acceptance test: the [ComputeUnitSig] module type forces every law
 * to be supplied with its exact signature, so a green build of this
 * file is the packaging proof. The extra binders [mem_cfg] / [mem]
 * are required by [ComputeUnitSig] but unused by the composition
 * (the unit reads/writes memory only through the [Rd] / [Wr] seams);
 * [Bridge], [agent_tag] and [align] are required by
 * [MakeComputeUnit] but not by the signature.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import ClockDomain.
Require Import Util.
Require Import Allocator.
Require Import ActivePairsStorage.
Require Import ActivePairsLoader.
Require Import Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.RhsShape.
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Step.
Require Import ComputeUnitProto.
Require Import MakeComputeUnit.

Open Scope nat_scope.

Module MakeComputeUnitImpl
    (clk : ClockCfg) (ctx : ComputeUnitContext)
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
    (mem_cfg : MemCfg) (mem : MemSig clk mem_cfg)
  : ComputeUnitSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem
      Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
      mem_cfg mem Rhs agent_size.

  Module Impl := MakeComputeUnit clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr
    Bridge Processor Rhs agent_size agent_tag align.

  Definition t := Impl.t.
  Definition init : t := Impl.init.
  Definition step (s : t) : t := Impl.Inf.step s.
  Definition status (s : t) : cu_status := Impl.status s.
  Definition has_reducible_pair (s : t) : Prop := Impl.has_reducible_pair s.
  Definition completed_reduction (s s' : t) : Prop := Impl.completed_reduction s s'.
  Definition global_cycle_bound (s : t) : nat := Impl.global_cycle_bound s.
  Definition rep_inv (s : t) (N : Net ctx.A) : Prop := Impl.rep_inv s N.
  Definition well_configured (s : t) : Prop := Impl.well_configured s.

  Lemma unit_progress (s : t) (N : Net ctx.A) :
    rep_inv s N -> well_configured s -> has_reducible_pair s ->
    exists (n : nat), n <= global_cycle_bound s /\
      completed_reduction s (iter step n s).
  Proof.
    intros Hinv Hwc Hred.
    destruct (Impl.Inf.Ctrl.cu_ctl s) eqn:Hctl.
    - (* CtlIdle *)
      exact (Impl.unit_progress_CtlIdle s Hwc Hctl Hred Rhs.rhs_map_total).
    - (* CtlGet: n + 1 <= gcb implies n <= gcb. *)
      pose proof (Impl.unit_progress_CtlGet s Hwc Hred Hctl Rhs.rhs_map_total) as Hres.
      destruct Hres as [n [Hn Hcomp]].
      exists n. split; [unfold global_cycle_bound, Impl.global_cycle_bound; lia | exact Hcomp].
    - (* CtlPrepare: Hppair from the rep_inv init-iterate pin. *)
      assert (Hppair : forall j, Loader.out (iter Loader.step j (Impl.Inf.Ctrl.cu_load s)) <> None ->
                         exists pa1 pa2, Loader.out (iter Loader.step j (Impl.Inf.Ctrl.cu_load s))
                                           = Some (PPair ctx.A ctx.P pa1 pa2)).
      { pose proof Hinv as Hinv'.
        unfold rep_inv, Impl.rep_inv, Impl.Inf.Core.rep_inv,
               Impl.Inf.Core.rep_inv_phase in Hinv'.
        rewrite Hctl in Hinv'. cbn in Hinv'.
        destruct Hinv' as [_ [p [rd0 [k [Hload _]]]]].
        intros j Hj.
        rewrite Hload in Hj |- *.
        rewrite <- (iter_add _ Loader.step k j (Loader.init p rd0)) in Hj |- *.
        destruct (Loader.out (iter Loader.step (k + j) (Loader.init p rd0))) as [r |] eqn:E.
        - destruct (Loader.init_out_ppair p rd0 (k + j) r E) as [pa1 [pa2 Hpair]].
          exists pa1, pa2. rewrite Hpair. reflexivity.
        - exfalso. apply Hj. reflexivity. }
      exact (Impl.unit_progress_CtlPrepare s Hwc Hctl Rhs.rhs_map_total Hppair).
    - (* CtlAlloc: single PPair output from well_configured. *)
      assert (Hppair0 : exists pa1 pa2, Loader.out (Impl.Inf.Ctrl.cu_load s)
                                         = Some (PPair ctx.A ctx.P pa1 pa2)).
      { pose proof Hwc as Hwc'.
        unfold well_configured, Impl.well_configured,
               Impl.Inf.Core.well_configured in Hwc'.
        rewrite Hctl in Hwc'. cbn in Hwc'.
        repeat (destruct Hwc' as [_ Hwc']).
        exact Hwc'. }
      exact (Impl.unit_progress_CtlAlloc s Hwc Hctl Hppair0).
    - (* CtlReduce *)
      exact (Impl.unit_progress_CtlReduce s Hwc Hctl).
    - (* CtlApply *)
      exact (Impl.unit_progress_CtlApply s Hwc Hctl).
    - (* CtlFree1 *)
      exact (Impl.unit_progress_CtlFree1 s Hwc Hctl).
    - (* CtlFree2 *)
      exact (Impl.unit_progress_CtlFree2 s Hwc Hctl).
    - (* CtlSave *)
      exact (Impl.unit_progress_CtlSave s Hwc Hctl).
  Qed.

  Lemma one_step_soundness (s s' : t) (N : Net ctx.A) :
    rep_inv s N -> status s = CuIdle -> completed_reduction s s' ->
    (forall a b, is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b ->
       exists (r : Rule ctx.A) (alpha beta : ctx.A),
         agent_label ctx.A N a = Some alpha /\
         agent_label ctx.A N b = Some beta /\
         sys_rules reducer_cfg.S alpha beta = Some r) ->
    exists (N' : Net ctx.A)
      (w : Step.step ctx.A reducer_cfg.S N N'), rep_inv s' N'.
  Proof.
    intros Hinv Hstatus Hcomp HC2.
    assert (Hidle : Impl.Inf.Ctrl.cu_ctl s = CtlIdle).
    { unfold status, Impl.status, Impl.Inf.Core.status in Hstatus.
      destruct (Impl.Inf.Ctrl.cu_ctl s) eqn:Hctl; try discriminate Hstatus.
      reflexivity. }
    exact (Impl.one_step_soundness s s' N Hinv Hidle Hcomp HC2).
  Qed.

  Lemma inv_preservation (s : t) (N : Net ctx.A) :
    rep_inv s N -> exists (N' : Net ctx.A), rep_inv (step s) N'.
  Proof.
    intros Hinv.
    exact (Impl.Inf.IB.inv_preservation s N Hinv).
  Qed.

End MakeComputeUnitImpl.
