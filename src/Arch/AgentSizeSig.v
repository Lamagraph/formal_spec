(**
 * AgentSizeSig — the abstract agent-size oracle.
 *
 * This module is the **abstract agent-size oracle** (issue #70): a pure
 * tag→size mapping that tells the rest of the architecture how many memory
 * cells an agent of a given type occupies. It is a **pure oracle** — it
 * carries **no shared storage** and no mutable state; the size is a function
 * of the agent's type tag alone.
 *
 * The module delivers two things:
 * * the **abstract signature** ([AgentSizeSig]) — the contract that any
 *   concrete agent-size oracle must satisfy: a type tag [agent_type], a size
 *   function [size : agent_type -> nat], a uniform bound [size_bound], and
 *   the two guardrails [size_positive] (every agent has positive size) and
 *   [size_bounded] (every size is bounded by [size_bound]). The bound feeds
 *   the global cycle bound.
 * * a **concrete implementation** ([AgentSizeImpl]) — a minimal two-tag
 *   oracle with tag-indexed sizes, checked against the signature so the
 *   build verifies the contract.
 *
 * **Layering.** [AgentSizeSig] is a **leaf** in [Arch]: it requires only
 * Stdlib. It sits at the **same layer** as [LamaGraph.Arch.Allocator]
 * ([AllocatorSig]) and [LamaGraph.Arch.Mem] ([MemSig]) — an abstract
 * signature with a concrete instance, no dependency on the compute unit.
 * It is **not yet wired into** [LamaGraph.Arch.ComputeUnit]
 * ([ComputeUnitSig]); that integration is a later step (issue #70, phase 2),
 * kept separate to avoid conflicts with concurrent work.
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
