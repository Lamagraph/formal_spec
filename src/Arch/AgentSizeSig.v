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
 *   the global cycle bound. No concrete instance exists yet: satisfiability
 *   is unestablished (recorded debt).
 * * the **tag packaging** ([AgentTag]) — the label→tag function that lets
 *   several labels share one tag, hence one size.
 *
 * **Layering.** [AgentSizeSig] is a near-leaf in [Arch]: it requires only
 * Stdlib and the shared [ComputeUnitContext] (for the [AgentTag] label type).
 * It sits at the **same layer** as [LamaGraph.Arch.Allocator]
 * ([AllocatorSig]) and [LamaGraph.Arch.Mem] ([MemorySig]) — an abstract
 * signature, no dependency on the compute unit.
 * It is **wired into** [LamaGraph.Arch.ComputeUnit] ([ComputeUnitSig] takes
 * an [AgentSizeSig] instance as a parameter) and threaded by
 * [LamaGraph.Arch.MakeComputeUnit] into the controller
 * ([LamaGraph.Arch.ComputeUnitProto]), where [Ctrl.free_target] derives the
 * freed block's size from it (issue #70, 70-S1). The alloc side does not use
 * the oracle: [init_alloc_proto] takes its per-agent sizes from
 * [RhsShapeSig] / [Ctrl.alloc_sizes] (issue #76).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.Arch.ComputeUnitContext.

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

(** [AgentTag ctx agent_size] packages the **tag function** that maps an
    agent's label to its size-oracle tag (issue #70, Option 2: the oracle's
    tag type [agent_size.agent_type] is kept abstract, distinct from the
    net's label type). The shared context [ctx] is a **functor parameter**
    (the same pattern as [MemCfg] / [ReducerParams ctx]), so
    [tag] has type [ctx.A -> agent_size.agent_type] and a [tag] applied to
    a [pa_label] typechecks by construction (the earlier [label]-as-
    [Parameter] form left [agent_tag.label] and [ctx.A] unrelated, and
    [free_target] could not use the tag). *)
Module Type AgentTag (ctx : ComputeUnitContext) (agent_size : AgentSizeSig).
  (** The tag function: label -> oracle tag. *)
  Parameter tag : ctx.A -> agent_size.agent_type.
End AgentTag.
