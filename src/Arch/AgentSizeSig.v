(**
 * AgentSizeSig — the abstract agent-size oracle.
 *
 * This module is the **abstract agent-size oracle** (issue #70): a pure
 * tag→size mapping that tells the rest of the architecture how many memory
 * cells an agent of a given type occupies. It is a **pure oracle** — it
 * carries **no shared storage** and no mutable state; the size is a function
 * of the agent's type tag alone.
 *
 * The module delivers three things:
 * * the **abstract signature** ([AgentSizeSig]) — the contract that any
 *   concrete agent-size oracle must satisfy: a type tag [agent_type], a size
 *   function [size : agent_type -> nat], a uniform bound [size_bound], and
 *   the two guardrails [size_positive] (every agent has positive size) and
 *   [size_bounded] (every size is bounded by [size_bound]). The bound feeds
 *   the global cycle bound.
 * * a **concrete implementation** ([AgentSizeImpl]) — a minimal two-tag
 *   oracle with tag-indexed sizes, checked against the signature so the
 *   build verifies the contract.
 * * the **size-1 oracle** ([AgentSizeOne]) — the degenerate oracle in which
 *   every agent occupies [1] cell; the oracle the compute unit instantiates
 *   in issue #70 phase 2 (PART 1).
 *
 * **Layering.** [AgentSizeSig] is a **leaf** in [Arch]: it requires only
 * Stdlib. It sits at the **same layer** as [LamaGraph.Arch.Allocator]
 * ([AllocatorSig]) and [LamaGraph.Arch.Mem] ([MemSig]) — an abstract
 * signature with concrete instances, no dependency on the compute unit.
 * It is **wired into** [LamaGraph.Arch.ComputeUnit] ([ComputeUnitSig] takes
 * an [AgentSizeSig] instance as a parameter) and instantiated by the
 * controller ([LamaGraph.Arch.ComputeUnitProto]) with the size-1 oracle
 * [AgentSizeOne] (issue #70, phase 2, PART 1); switching the instantiation
 * to the tag-indexed [AgentSizeImpl] (and re-proving for an arbitrary [n])
 * is PART 2.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.

Open Scope nat_scope.

(**************************************************************************)
(** ** The abstract signature *)

(** [AgentSizeSig] is the **abstract agent-size oracle**: a pure tag→size
    mapping with a uniform bound. The declarations (the tag, the size
    function, the bound) are [Parameter]s and the guardrails are [Axiom]s —
    an implementing module supplies the definitions and the proofs. *)
Module Type AgentSizeSig.
  (** The type tag of an agent. The tag alone determines the agent's size. *)
  Parameter agent_type : Type.
  (** The size of the agent of type [t], in memory cells. *)
  Parameter size : agent_type -> nat.
  (** A uniform bound on all agent sizes (feeds the global cycle bound). *)
  Parameter size_bound : nat.
  (** Guardrails: *)
  Axiom size_positive : forall (t : agent_type), 0 < size t.
  Axiom size_bounded  : forall (t : agent_type), size t <= size_bound.
End AgentSizeSig.

(**************************************************************************)
(** ** The agent-tag packaging module *)

(** [AgentTag agent_size] packages the **tag function** that maps an agent's
    label to its size-oracle tag (issue #70, Option 2: the oracle's tag type
    [agent_size.agent_type] is kept abstract, distinct from the net's label
    type). A Rocq module binder cannot name a bare type or a module-parameter
    field in a parameter type, so the label type and the tag function are
    carried together in this packaging module. The composition instantiates it
    with [label = ctx.A] (the shared compute-unit context's label type,
    [ComputeUnitContext]) and a [tag] that sends each label to its
    oracle tag. *)
Module Type AgentTag (agent_size : AgentSizeSig).
  (** The net's label type (the composition sets this to [ctx.A]). *)
  Parameter label : Type.
  (** The tag function: label -> oracle tag. *)
  Parameter tag : label -> agent_size.agent_type.
End AgentTag.

(**************************************************************************)
(** ** A concrete implementation *)

(** A minimal agent-type tag: two tags with **distinct** sizes, so the
    guardrails are exercised non-trivially (the bound is tight). *)
Inductive agent_tag : Type := AgentA | AgentB.

(** [AgentSizeImpl] is the concrete instance, checked against the abstract
    signature [AgentSizeSig]. The size is **tag-indexed**: [AgentA] occupies
    [1] cell, [AgentB] occupies [2] cells, and the uniform bound is [2]
    (tight). The two distinct sizes exercise the guardrails non-trivially. *)
Module AgentSizeImpl : AgentSizeSig.
  Definition agent_type := agent_tag.
  (** The size of the agent of type [t], in memory cells. *)
  Definition size (t : agent_type) : nat :=
    match t with
    | AgentA => 1
    | AgentB => 2
    end.
  (** A uniform bound on all agent sizes. *)
  Definition size_bound : nat := 2.
  Lemma size_positive : forall (t : agent_type), 0 < size t.
  Proof.
    intros t. destruct t; cbn; lia.
  Qed.
  Lemma size_bounded : forall (t : agent_type), size t <= size_bound.
  Proof.
    intros t. destruct t; cbn; unfold size_bound; lia.
  Qed.
End AgentSizeImpl.

(**************************************************************************)
(** ** The size-1 oracle *)

(** [AgentSizeOne] is the **size-1 oracle**: every agent occupies [1] cell.
    The tag type is [unit] — all agents share the unique tag [tt], since the
    size does not depend on the tag. It is the oracle the compute unit
    instantiates in issue #70 phase 2 (PART 1): wiring the oracle into the
    controller with the size-1 behavior keeps the existing size-1 per-phase
    proofs valid (the per-transaction size derivations reduce to the former
    placeholder [1] on reachable states). Switching the instantiation to the
    tag-indexed [AgentSizeImpl] (and re-proving for an arbitrary [n]) is
    PART 2.
    **Two modules.** The implementation ([AgentSizeOne]) is an **unconstrained**
    module so its definitions stay **transparent** (a module constrained by a
    module type exposes its definitions as opaque constants, which would stop
    [size tt] from reducing to [1] and break the size-1 per-phase proofs). The
    instance ([AgentSizeOneInst]) is a thin constrained alias that the build
    checks against the abstract signature [AgentSizeSig]. *)
Module AgentSizeOne.
  Definition agent_type := unit.
  (** The size of the agent of type [t], in memory cells: [1] for all [t]. *)
  Definition size (t : agent_type) : nat := 1.
  (** A uniform bound on all agent sizes. *)
  Definition size_bound : nat := 1.
  Lemma size_positive : forall (t : agent_type), 0 < size t.
  Proof.
    intros t. unfold size. lia.
  Qed.
  Lemma size_bounded : forall (t : agent_type), size t <= size_bound.
  Proof.
    intros t. unfold size, size_bound. lia.
  Qed.
End AgentSizeOne.

(** [AgentSizeOneInst] is [AgentSizeOne] **checked against the abstract
    signature** [AgentSizeSig] (the build verifies the contract). It is the
    [AgentSizeSig] instance the compute unit's signature parameter is
    instantiated with (issue #70 phase 2, PART 1). *)
Module AgentSizeOneInst : AgentSizeSig.
  Definition agent_type := AgentSizeOne.agent_type.
  Definition size := AgentSizeOne.size.
  Definition size_bound := AgentSizeOne.size_bound.
  Definition size_positive := AgentSizeOne.size_positive.
  Definition size_bounded := AgentSizeOne.size_bounded.
End AgentSizeOneInst.
