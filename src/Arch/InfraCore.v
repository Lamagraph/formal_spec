(**
 * InfraCore — the leaf sub-functor of the decomposition into
 * per-concern sub-functors.
 *
 * Extracted from [Infra], which is now a thin composition over the
 * sub-functors: the shared core instantiation ([Core] / [Ctrl] / the nine local aliases)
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
 * [Core] — a leaf in the sub-functor dependency graph.
 *
 * The generic iteration helpers ([iter_S], [iter_comm], [iter_add]) live in
 * [Util], next to [iter] itself.
 *
 * **No duplication.** [Infra] does not re-prove these lemmas: it
 * re-exports them by delegating to this functor's instantiation, so
 * there is a single proof of each.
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
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import MemContents.
Require Import Core.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfraCore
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
    (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs).

  (** [Core] is the shared core: the controller FSM alias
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
    mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor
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
      FSM). A basic sanity check that the composite machine's [step] is
      wired to the controller. *)
  Lemma step_ctl (s : t) :
    Ctrl.cu_ctl (step s) = Ctrl.ctl_next_phase (Ctrl.cu_drive s).
  Proof.
    exact (Core.step_ctl s).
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
       || (unfold Ctrl.proto_consistent, Ctrl.cu_drive; cbn_unlet_cbn; trivial).
  Qed.

  (** [proto_consistent_preserved]: the consistency invariant
      [Ctrl.proto_consistent] is preserved by [step] (the real drive).
      From a consistent state [s], the next state [step s] is also consistent:
      the active protocol's joint state is present exactly when the controller
      is in that protocol's phase. This is the load-bearing property the
      controller and composite-machine proofs rely on.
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
  (* [proto_consistent_phase H]: one non-[CtlFree1] [proto_consistent]
     case after destructing [cu_ctl (cu_drive s)]. The phase-specific
     done predicate is bound from the [if] in the goal (its name differs
     per phase), so the done / not-done branches need no per-phase
     names: done is consistent by computation, not-done returns
     [cu_drive s] unchanged. [CtlFree1] done is the exception: its
     carried [cu_proto (cu_drive s)] is forced to [PLFree _] by [H],
     so that case is handled separately in the proof below. *)
  Ltac proto_consistent_phase H :=
    match goal with
    | |- context [if ?c then _ else _] =>
        destruct c eqn:Hh;
        [ unfold Ctrl.proto_consistent; cbn; trivial
        | apply cu_drive_preserves_consistent; assumption ]
    | _ => unfold Ctrl.proto_consistent; cbn; trivial
    end.

  Lemma proto_consistent_preserved (s : t) :
    Ctrl.proto_consistent s -> Ctrl.proto_consistent (step s).
  Proof.
    intro H.
    unfold step, Core.step, Ctrl.cu_step.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive s)) eqn:Hph.
    - proto_consistent_phase H.
    - proto_consistent_phase H.
    - proto_consistent_phase H.
    - proto_consistent_phase H.
    - proto_consistent_phase H.
    - proto_consistent_phase H.
    - (* CtlFree1: done advances to CtlFree2 / PLFree (carried). The
         carried joint state is [PLFree _]: the invariant on the
         driven state (phase [CtlFree1]) forces it. *)
      destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive s)) eqn:Hh.
      + apply cu_drive_preserves_consistent in H.
        unfold Ctrl.proto_consistent in H.
        rewrite Hph in H.
        simpl in H.
        destruct (Ctrl.cu_proto (Ctrl.cu_drive s)) eqn:Hpr.
        * simpl in H. exfalso. apply H.
        * simpl in H. exfalso. apply H.
        * simpl in H. exfalso. apply H.
        * unfold Ctrl.proto_consistent. cbn. trivial.
        * simpl in H. exfalso. apply H.
      + apply cu_drive_preserves_consistent; assumption.
    - proto_consistent_phase H.
    - proto_consistent_phase H.
  Qed.

End MakeInfraCore.
