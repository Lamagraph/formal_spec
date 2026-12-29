(**
 * ComputeUnitImpl — the [ComputeUnitSig] packaging functor.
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
 * extra premises the signature does not have: [Hrhs_total] and the
 * prepare-success premises [Hprep_stored] / [Hprep_load]. Instead of
 * calling it, [unit_progress] here dispatches directly on the
 * controller phase to the per-phase lemmas, so each premise is
 * supplied only where it is actually used:
 * * [Hrhs_total] is [Rhs.rhs_map_total] (a [RhsShapeSig] law).
 * * [CtlIdle] / [CtlGet] need [Hprep_stored] (prepare success for
 *   every pair stored at [s]); it is discharged from the [rep_inv]
 *   [stored_sub] / [stored_sub_stor] + [mem_represents_wr0] conjuncts
 *   via [active_pair_canon] / [prepare_some_of_active] (for [CtlGet]
 *   along the [get_traj] live storage via [get_traj_stored_sub]).
 * * [CtlPrepare] needs [Hprep_load] (prepare success for the seeded
 *   pair); it is derived from the [rep_inv] [CtlPrepare] arm's
 *   [is_active_pair] conjunct via [prepare_some_of_active], with the
 *   [well_configured] seed pair identified with the [rep_inv] pair
 *   through [fetched_pair] stability.
 * * [CtlAlloc] needs only a single [Loader.out = Some (PPair _ _)] at
 *   [cu_load s], extracted from the [well_configured] [CtlAlloc] arm.
 * * [CtlReduce] / [CtlApply] / [CtlFree1] / [CtlFree2] / [CtlSave]
 *   need no extra premise.
 *
 * [one_step_soundness] is aligned the other way: the signature states
 * the idleness premise as [status s = CuIdle], and [status] maps
 * [CtlIdle] to [CuIdle] and every other phase to [CuReducing], so it
 * is exactly [cu_ctl s = CtlIdle], the premise of
 * [Impl.one_step_soundness].
 *
 * **Acceptance test (limited).** The [ComputeUnitSig] module type forces
 * every law to be supplied with its exact signature, so a green build of
 * this file shows that the [ComputeUnitSig] declaration below type-checks.
 * Nothing imports this file, so instantiating the functor is not exercised
 * by the build — only the declaration is checked, not a use of it. The
 * extra binders [mem_cfg] / [mem] are required by [ComputeUnitSig] but
 * unused by the composition (the unit reads/writes memory only through the
 * [Rd] / [Wr] seams); [Bridge], [agent_tag] and [align] are required by
 * [MakeComputeUnit] but not by the signature.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import ClockDomain.
Require Import Util.
Require Import Allocator.
Require Import ActivePairsStorage.
Require Import ActivePairsLoader.
Require Import Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.RhsShape.
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Step.
Require Import ComputeUnitProto.
Require Import ChannelSig.
Require Import MemContents.
Require Import MakeComputeUnit.

Open Scope nat_scope.

Module MakeComputeUnitImpl
    (clk : ClockCfg) (ctx : ComputeUnitContext)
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
  : ComputeUnitSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem
      Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor
      Rhs agent_size.

  Module Impl := MakeComputeUnit clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align.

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
    - (* CtlIdle: [Hprep_stored] from [rep_inv]'s [stored_sub] and
         [mem_represents_wr0], via [active_pair_canon] /
         [prepare_some_of_active]. *)
      assert (Hprep_stored : forall p, In p (Stor.stored (Impl.Inf.Ctrl.cu_stor s)) ->
         exists pa1 pa2, Loader.prepare
           (fun a => MemClk.mem (Impl.Inf.Ctrl.cu_mem s) a) p
           = Some (pa1, pa2)).
      { intros p Hin.
        pose proof Hinv as Hinv'.
        unfold rep_inv, Impl.rep_inv, Impl.Inf.Core.rep_inv,
               Impl.Inf.Core.rep_inv_phase in Hinv'.
        rewrite Hctl in Hinv'. cbn in Hinv'.
        destruct Hinv' as [_ [Hsub [_ [_ [Hmem _]]]]].
        pose proof (Impl.Inf.IB.active_pair_canon N p (Hsub p Hin)) as Hact.
        exact (Impl.Inf.IB.prepare_some_of_active s N p Hmem Hact). }
      exact (Impl.unit_progress_CtlIdle s Hwc Hctl Hred Rhs.rhs_map_total Hprep_stored).
    - (* CtlGet: [Hprep_stored] via [get_traj_stored_sub] along the
         [get_traj] live storage, then as in [CtlIdle]. *)
      assert (Hprep_stored : forall p, In p (Stor.stored (Impl.Inf.Ctrl.cu_stor s)) ->
         exists pa1 pa2, Loader.prepare
           (fun a => MemClk.mem (Impl.Inf.Ctrl.cu_mem s) a) p
           = Some (pa1, pa2)).
      { intros p Hin.
        pose proof Hinv as Hinv'.
        unfold rep_inv, Impl.rep_inv, Impl.Inf.Core.rep_inv,
               Impl.Inf.Core.rep_inv_phase in Hinv'.
        rewrite Hctl in Hinv'. cbn in Hinv'.
        destruct Hinv' as [_ [gst0 [stor0 [n [Hproto [Hstor [Hgst0 [Hsub [_ [_ [Hmem _]]]]]]]]]]].
        destruct (Impl.Inf.Core.get_traj (ChannelSig.CheckReady, NotLoaded, stor0) stor0 n)
          as [gst live] eqn:E.
        assert (Hsub_live : Impl.Inf.Core.stored_sub_stor live N).
        { apply (Impl.Inf.IB.get_traj_stored_sub stor0 n N Hsub gst live E). }
        rewrite Hgst0 in Hstor. rewrite E in Hstor. cbn in Hstor.
        rewrite Hstor in Hin.
        pose proof (Impl.Inf.IB.active_pair_canon N p (Hsub_live p Hin)) as Hact.
        exact (Impl.Inf.IB.prepare_some_of_active s N p Hmem Hact). }
      pose proof (Impl.unit_progress_CtlGet s Hwc Hred Hctl Rhs.rhs_map_total Hprep_stored) as Hres.
      destruct Hres as [n [Hn Hcomp]].
      exists n. split; [unfold global_cycle_bound, Impl.global_cycle_bound; lia | exact Hcomp].
    - (* CtlPrepare: [Hprep_load] from [rep_inv]'s active pair; the
         [well_configured] seed pair is identified with the [rep_inv]
         pair via [fetched_pair] stability. *)
      assert (Hprep_load : exists (p : nat * nat) (pa1 pa2 : PreparedAgent ctx.A ctx.P),
         Impl.Inf.Ctrl.cu_load s = Loader.init p /\
         Loader.prepare (fun a => MemClk.mem (Impl.Inf.Ctrl.cu_mem s) a) p
           = Some (pa1, pa2)).
      { pose proof Hinv as Hinv'.
        unfold rep_inv, Impl.rep_inv, Impl.Inf.Core.rep_inv,
               Impl.Inf.Core.rep_inv_phase in Hinv'.
        rewrite Hctl in Hinv'. cbn in Hinv'.
        destruct Hinv' as [_ [p [ms0 [k [Hpin [Hwr0 [Hrd0 [Hmem [_ [Hact _]]]]]]]]]].
        pose proof Hwc as Hwc'.
        unfold well_configured, Impl.well_configured,
               Impl.Inf.Core.well_configured in Hwc'.
        rewrite Hctl in Hwc'. cbn in Hwc'.
        do 12 (destruct Hwc' as [_ Hwc']).
        destruct Hwc' as [[p0 Hload_init0] [_ _]].
        assert (Hp_eq : p0 = p).
        { assert (Hf1 : Loader.fetched_pair (Impl.Inf.Ctrl.cu_load s) = p0).
          { rewrite Hload_init0. apply Loader.fetched_pair_init. }
          assert (Hf2 : Loader.fetched_pair (Impl.Inf.Ctrl.cu_load s) = p).
          { assert (Hfst : Impl.Inf.Ctrl.cu_load s
                     = fst (Loader.joint_traj k (Loader.init p) ms0)).
            { exact (f_equal fst Hpin). }
            rewrite Hfst. apply Impl.Inf.IB.joint_fetched_pair_iter. }
          rewrite Hf1 in Hf2. exact Hf2. }
        subst p0.
        assert (Hmem_cu : Impl.Inf.Core.mem_represents
                  (fun a => MemClk.mem (Impl.Inf.Ctrl.cu_mem s) a) N).
        { assert (Hmem_eq : forall a,
              MemClk.mem (Impl.Inf.Ctrl.cu_mem s) a = MemClk.mem ms0 a).
          { intro a. assert (Hsnd : Impl.Inf.Ctrl.cu_mem s
                        = snd (Loader.joint_traj k (Loader.init p) ms0)).
            { exact (f_equal snd Hpin). }
            rewrite Hsnd. apply Loader.joint_mem_invariant. }
          intros a la Hin. destruct (Hmem a la Hin) as [pa [Hdec Hlab]].
          exists pa. split; [rewrite Hmem_eq; exact Hdec | exact Hlab]. }
        destruct (Impl.Inf.IB.prepare_some_of_active s N p Hmem_cu Hact)
          as [pa1 [pa2 Hprep_p]].
        exists p, pa1, pa2. split; [exact Hload_init0 | exact Hprep_p]. }
      exact (Impl.unit_progress_CtlPrepare s Hwc Hctl Rhs.rhs_map_total Hprep_load).
    - (* CtlAlloc: single PPair output from well_configured. *)
      assert (Hppair0 : exists pa1 pa2, Loader.out (Impl.Inf.Ctrl.cu_load s)
                                         = Some (PPair ctx.A ctx.P pa1 pa2)).
      { pose proof Hwc as Hwc'.
        unfold well_configured, Impl.well_configured,
               Impl.Inf.Core.well_configured in Hwc'.
        rewrite Hctl in Hwc'. cbn in Hwc'.
        do 9 (destruct Hwc' as [_ Hwc']).
        destruct Hwc' as [Hppair0 [_ _]].
        exact Hppair0. }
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
