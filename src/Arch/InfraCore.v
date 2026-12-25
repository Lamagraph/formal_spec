(**
 * InfraCore — the leaf sub-functor of the Organization phase (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * the shared core instantiation ([Core] / [Ctrl] / the nine local aliases)
 * plus the two concerns that sit at the leaves of the per-phase dependency
 * graph and that every other sub-functor builds on:
 *
 * - **C1 — the core aliases + basic properties.** The local aliases over the
 *   shared core ([t], [init], [step], [status], [has_reducible_pair],
 *   [completed_reduction], [global_cycle_bound], [rep_inv],
 *   [well_configured]) and the basic properties of the composite machine
 *   ([step_ctl], [cu_drive_preserves_consistent], [proto_consistent_preserved]).
 *
 * **Why a separate module.** [MakeInfraCore] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C1
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends only on
 * [Core] — a leaf in the Organization-phase dependency graph.
 *
 * The generic iteration helpers ([iter_S], [iter_comm], [iter_add]) live in
 * [Util], next to [iter] itself.
 *
 * **Temporary duplication.** This subtask is *additive*: the C1 / C8 content
 * still lives in [Infra] until S18 deletes it. The two copies are in distinct
 * modules (no name collision) and the build stays green throughout.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import ClockDomain.
Require Import Util.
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

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfraCore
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
    (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs).

  (** [Core] is the shared core (issue #71): the controller FSM alias
      ([Ctrl]), the opaque composite state ([t]), the initial state ([init]),
      the per-cycle transition ([step]), the status window ([status]), the
      auxiliary predicates ([has_reducible_pair], [completed_reduction]), the
      global bound ([global_cycle_bound]), the representation invariant
      ([rep_inv]), and the phase-aware entry condition ([well_configured]).
      It is factored into [Core] so the per-phase [unit_progress]
      modules can share it without duplication; the local aliases below keep
      the phase lemmas' references unchanged. *)
  Module Core := Core.MakeCore clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
    Rhs agent_size agent_tag align.

  Module Ctrl := Core.Ctrl.

  Definition t := Core.t.
  Definition init : t := Core.init.
  Definition step (s : t) : t := Core.step s.
  Definition status (s : t) : cu_status := Core.status s.
  Definition has_reducible_pair (s : t) : Prop := Core.has_reducible_pair s.
  Definition completed_reduction (s s' : t) : Prop := Core.completed_reduction s s'.
  Definition global_cycle_bound (s : t) : nat := Core.global_cycle_bound s.
  Definition rep_inv (s : t) (N : Net ctx.A) : Prop := Core.rep_inv s N.
  Definition well_configured (s : t) : Prop := Core.well_configured s.


  (**************************************************************************)
  (** ** Basic properties of the composite machine *)

  (** [step_ctl]: one [step] advances the controller phase to
      [Ctrl.ctl_next_phase] (the per-cycle transition drives the controller
      FSM, S5). A basic sanity check that the composite machine's [step] is
      wired to the controller. *)
  Lemma step_ctl (s : t) :
    Ctrl.cu_ctl (step s) = Ctrl.ctl_next_phase (Ctrl.cu_drive s).
  Proof.
    unfold step, Core.step, Ctrl.cu_step, Ctrl.ctl_next_phase.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive s)) eqn:Hph.
    - destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - destruct (Ctrl.ctl_get_done (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive s)) eqn:Hh.
      + cbn. reflexivity.
      + exact Hph.
    - cbn. reflexivity.
  Qed.

  (** [cu_drive_preserves_consistent]: driving one cycle ([Ctrl.cu_drive])
      preserves the consistency invariant [Ctrl.proto_consistent]. From a
      consistent state [st], the driven state [Ctrl.cu_drive st] is also
      consistent: [cu_drive] keeps the controller phase unchanged and updates
      the protocol-local state to the next joint state (for a protocol phase)
      or keeps it [PLNone] (for a direct-drive phase), so the [cu_ctl] /
      [cu_proto] pairing remains valid.
      **Proof strategy.** Destruct the state record [st] (so [cu_ctl st] /
      [cu_proto st] become plain variables — destructing a record *projection*
      while the goal also depends on a sibling projection degenerates to one
      subgoal; all fields must be named, since an [as] pattern with [_]
      placeholders fails with "variable used in conclusion"), then case-split
      on the phase and protocol fields. The hypothesis [H] (the invariant on
      the original state) discriminates the inconsistent combinations. For
      each consistent combination, unfold [proto_consistent] and [cu_drive],
      reduce, and — for the protocol phases — eliminate the pair-[let] that
      binds the [pstep] result via [let_pair_eq] (its opaque right-hand side
      otherwise blocks [cbn]); the driven state then has the same phase and a
      valid protocol-local state, so [proto_consistent] holds by computation. *)
  Lemma cu_drive_preserves_consistent (st : t) :
    Ctrl.proto_consistent st -> Ctrl.proto_consistent (Ctrl.cu_drive st).
  Proof.
    intro H.
    unfold Ctrl.proto_consistent in H.
    destruct st as [ph pr al sto ld rd pc mm].
    destruct ph, pr.
    all: (simpl in H; discriminate H)
       || (unfold Ctrl.proto_consistent, Ctrl.cu_drive; cbn;
           repeat (rewrite let_pair_eq); cbn; trivial).
  Qed.

  (** [proto_consistent_preserved]: the consistency invariant
      [Ctrl.proto_consistent] is preserved by [step] (the real drive, S4).
      From a consistent state [s], the next state [step s] is also consistent:
      the active protocol's joint state is present exactly when the controller
      is in that protocol's phase. This is the load-bearing property S5 / S6
      rely on.
      **Proof strategy.** Follow the [step_ctl] pattern: case analysis on
      [cu_ctl (cu_drive s)] (the driven phase) and the per-phase completion
      predicate. The "done" branches advance to the next phase with a freshly
      initialized (or reset) protocol-local state, which is consistent by
      construction (computation). The two protocol-continuation branches
      ([CtlAlloc → CtlAlloc], [CtlFree1 → CtlFree2]) carry the driven
      state's joint state unchanged; its shape ([PLAlloc _] / [PLFree _]) is
      forced by the invariant on the driven state ([cu_drive_preserves_consistent]
      + the driven phase), so a case split on the carried
      [cu_proto (cu_drive s)] closes them. The "not done" branches return the
      driven state [cu_drive s] unchanged, which is consistent by
      [cu_drive_preserves_consistent]. The [CtlSave] branch always advances to
      [CtlIdle] / [PLNone], consistent by construction. *)
  Lemma proto_consistent_preserved (s : t) :
    Ctrl.proto_consistent s -> Ctrl.proto_consistent (step s).
  Proof.
    intro H.
    unfold step, Core.step, Ctrl.cu_step.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive s)) eqn:Hph.
    - (* CtlIdle *)
      destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive s)) eqn:Hh.
      + (* has reducible pair: advance to CtlGet / PLGet *)
        unfold Ctrl.proto_consistent. cbn. trivial.
      + (* no reducible pair: stay in CtlIdle / PLNone *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlGet *)
      destruct (Ctrl.ctl_get_done (Ctrl.cu_drive s)) eqn:Hh.
      + (* done: advance to CtlPrepare / PLNone *)
        unfold Ctrl.proto_consistent. cbn. trivial.
      + (* not done: stay in CtlGet / PLGet *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlPrepare *)
      destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive s)) eqn:Hh.
      + (* done: advance to CtlAlloc / PLAlloc *)
        unfold Ctrl.proto_consistent. cbn. trivial.
      + (* not done: stay in CtlPrepare / PLNone *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlAlloc *)
      destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hh.
      + (* done: advance to CtlReduce / PLNone *)
        unfold Ctrl.proto_consistent. cbn. trivial.
      + (* not done: stay in CtlAlloc / PLAlloc *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlReduce *)
      destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hh.
      + (* done: advance to CtlApply / PLNone *)
        unfold Ctrl.proto_consistent. cbn. trivial.
      + (* not done: stay in CtlReduce / PLNone *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlApply *)
      destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hh.
      + (* done: advance to CtlFree1 / PLFree *)
        unfold Ctrl.proto_consistent. cbn. trivial.
      + (* not done: stay in CtlApply / PLNone *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlFree1 *)
      destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive s)) eqn:Hh.
      + (* done: advance to CtlFree2 / PLFree (carried). The carried
           joint state is [PLFree _]: the invariant on the driven state
           (phase [CtlFree1]) forces it, so the [CtlFree2, PLFree _]
           pairing is consistent. *)
        apply cu_drive_preserves_consistent in H.
        unfold Ctrl.proto_consistent in H.
        rewrite Hph in H.
        simpl in H.
        destruct (Ctrl.cu_proto (Ctrl.cu_drive s)) eqn:Hpr.
        * simpl in H. exfalso. apply H.
        * simpl in H. exfalso. apply H.
        * simpl in H. exfalso. apply H.
        * unfold Ctrl.proto_consistent. cbn. trivial.
        * simpl in H. exfalso. apply H.
      + (* not done: stay in CtlFree1 / PLFree *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlFree2 *)
      destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive s)) eqn:Hh.
      + (* done: advance to CtlSave / PLSave *)
        unfold Ctrl.proto_consistent. cbn. trivial.
      + (* not done: stay in CtlFree2 / PLFree *)
        apply cu_drive_preserves_consistent; assumption.
    - (* CtlSave: always advance to CtlIdle / PLNone *)
      unfold Ctrl.proto_consistent. cbn. trivial.
  Qed.

  (**************************************************************************)
  (** ** Generic iteration helpers *)



End MakeInfraCore.
