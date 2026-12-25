(**
 * ComputeUnitContext — the shared compute-unit context (issue #92, Option C).
 *
 * This module is the **shared context** for the compute unit's components:
 * its single responsibility is to carry the **label type** [A] and the
 * **encoding** [P] ([EncParams]) that all the components (loader, reducer,
 * processor, rhs-shape) operate over. It is a **module type** (not a record)
 * because the component params modules are module types parameterized by it
 * (Rocq module-type parameters must be module types).
 *
 * **Design (Option C, user-confirmed, task #92).** The compute unit's
 * components all operate over the same label type [A] and the same encoding
 * [P]. Rather than each component carrying its own [A]/[P] projection and the
 * composition relying on the caller to keep them consistent ("share by
 * proof"), this single context carries [A] and [P] once, and each component's
 * params module is parameterized by it. The composition instantiates the
 * context once and passes it to every component, so [A]/[P] are shared
 * **by construction** (the same term), not by proof. *Why:* CLaSH-idiomatic
 * composition (the CLaSH analysis, [tasks/clash_analysis/SUMMARY.md]): "one
 * type [A]; both components are polymorphic in it; the composition
 * instantiates both with the same [A]." This is the foundation for the
 * highly-modular, transparent architecture (task #92) and makes the RhsShape
 * [A] wiring (task #76, A7b) share [A] by construction.
 *
 * **Layering.** [ComputeUnitContext] is a **leaf** in [Arch]: it requires
 * only [LamaGraph.Arch.Agent] (for [EncParams]). It sits at the same layer as
 * the other parts ([LoaderSig], [ReducerSig], [ReductionResultProcessorSig],
 * [RhsShapeSig]).
 *)

Require Import LamaGraph.Arch.Agent.

(**************************************************************************)
(** ** The shared compute-unit context *)

(** [ComputeUnitContext] is the **shared context** for the compute unit's
    components: it carries the label type [A] and the encoding [P]
    ([EncParams]) that all the components (loader, reducer, processor,
    rhs-shape) operate over. It is the **single source** of the shared label
    type and encoding. The composition instantiates it once and passes it to
    every component, so [A]/[P] are shared **by construction** (the same
    term), not by proof (Option C, task #92). *)
Module Type ComputeUnitContext.
  Parameter A : Type.
  Parameter P : EncParams.
End ComputeUnitContext.
