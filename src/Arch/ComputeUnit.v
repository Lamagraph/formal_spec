(**
 * ComputeUnit — the computation-unit signature (the guardrails).
 *
 * This module defines the **computation-unit signature** — the interface of the
 * **whole unit composed from the part signatures**, with the unit-level
 * ("basic") properties as **guardrails** for module developers. It is a single
 * module type — [ComputeUnitSig] — parameterized by the six part signatures
 * (allocator, storage, loader, reducer, processor, memory) + the two
 * memory-access seams (the reader and the writer) + the two active-pairs
 * components (the active-pairs allocator + memory), all clock-pinned via
 * [ClockCfg]. It declares the composite machine (the opaque state [t], the
 * scheduler-driven [step], the status window [status]), the auxiliary
 * predicates, the representation invariant [rep_inv], and the **core-three
 * unit laws**.
 *
 * **The guardrail rationale.** Each developer provides an implementation of a
 * particular module; the unit signature **guarantees that the global important
 * properties are not violated** — because the unit laws are proved (in #57)
 * **black-box from the part contracts**. The parts' opaque [t] is invisible to
 * the composition functor, so the proof necessarily goes through the contracts
 * and transfers to any implementation. Developers implement the *parts*; the
 * architect builds the *composition* (#57) that discharges the laws from the
 * part contracts. Because the signature is a module type over the abstract part
 * Sigs, it is implementation-detail-free: it names only the parts' windows and
 * assumes only their contracts, so the unit laws transfer to any conforming
 * part.
 *
 * **Layering.** [ComputeUnit] sits in the **[Arch] layer**, above the part Sigs
 * it is parameterized by. It [Require Import]s the six part Sigs + the two
 * seams + [LamaGraph.INet.Net] / [LamaGraph.INet.Step] (for [Net A] /
 * [Step.step A S] in the one-step soundness law) + [Util] (for [iter]) +
 * Rocq Stdlib. **Arch→INet is a valid downward dependency** (the dependency
 * direction is acyclic and points downward: [Basics] ← [INet] ← [Arch]); the
 * one-step soundness law is a **correctness law** relating the concrete unit to
 * the abstract model, so referencing [INet] from [Arch] is appropriate (and
 * required).
 *
 * **Deferred scope (out of this module).** The **composition** — the
 * [MakeComputeUnit] functor that instantiates the protocols (adapting the
 * 2-port modules to [ResponderSig]), defines the controller/scheduler, and
 * **discharges the core-three laws from the part contracts** (the guardrail) —
 * is #57, packaged as a [ComputeUnitSig] implementation by
 * [MakeComputeUnitImpl] in [ComputeUnitImpl.v] (65-S5). The
 * **termination / empty-stack-on-success / no-spurious-OOM**
 * properties are B5-level, deferred. The **concrete status refinement**
 * (carrying the result / error code in [cu_status]) is deferred to #57. The
 * **cfg.D unification** (the word type appears in three config module types) is
 * instantiated consistently by the composition; the signature does not enforce
 * it (it is a parameterization, not a unification).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import ClockDomain.
Require Import Util.
Require Import AgentSizeSig.
Require Import Allocator.
Require Import ActivePairsStorage.
Require Import ActivePairsLoader.
Require Import Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.RhsShape.
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Step.

Open Scope nat_scope.

 (**************************************************************************)
 (** ** The status type *)

 (** [cu_status] is the **status window** of the computation unit: the
     co-processor's result state, reported by the [status] window of
     [ComputeUnitSig]. It is a 5-constructor inductive with **no data** (the
     composition can refine it in #57, e.g. to carry the result / error code).
     It is [Set]-sorted — like every other window in the project, which returns
     a computational value ([bool] / [list] / [option] / a word type) — so the
     composition (#57) can pattern-match on the [status] window computationally
     to drive the scheduler. The **terminal** states for a single reduction are
     [CuSucceeded] /
     [CuOom] / [CuNoRule]; [CuIdle] / [CuReducing] are non-terminal. (No
     [is_terminal] definition in the signature — no core-three law references
     it; the composition (#57) derives terminality from the [status] window as
     needed.)
     * [CuIdle] — no reduction in progress (initial state, or between
       reductions).
     * [CuReducing] — a reduction is in progress.
     * [CuSucceeded] — a reduction completed successfully.
     * [CuOom] — a reduction failed due to OOM (allocation failed).
     * [CuNoRule] — a reduction failed due to no applicable rule. *)
Inductive cu_status : Set := CuIdle | CuReducing | CuSucceeded | CuOom | CuNoRule.

 (**************************************************************************)
 (** ** The computation-unit signature *)

 (** [ComputeUnitSig] is the **computation-unit signature** — the interface of
     the whole unit composed from the part signatures. It is parameterized by
     the **six part signatures** + the **two seams** + the **two active-pairs
     components** (the active-pairs allocator + memory), all clock-pinned via
     [ClockCfg] (20 module-type parameters; the config module types are declared
     as separate parameters because Rocq module-type parameters must be module
     types):
     * [clk] — the shared clock domain, threaded through every part.
     * [ctx] — the **shared compute-unit context** ([ComputeUnitContext],
       Option C, task #92): the label type [ctx.A] and the encoding [ctx.P]
       shared by construction with every component; the core laws below are
       stated over [ctx.A].
     * [alloc] / [alloc_cfg] — the allocator (the *where*: placement).
     * [ap_alloc] / [ap_alloc_cfg] — the **active-pairs allocator**: a second
       allocator instance (e.g. a stack allocator) distinct from the agents
       allocator [alloc].
     * [ap_mem] / [ap_mem_cfg] — the **active-pairs memory**: a second memory
       instance (e.g. register-based) distinct from the agents memory [mem].
     * [storage] — the active-pairs storage, **backed by** the two active-pairs
       components ([ap_alloc] + [ap_mem]); shared with the processor.
     * [loader] / [loader_cfg] / [rd] — the active-pairs loader + its memory
       reader seam.
     * [reducer] / [reducer_cfg] — the reducer (the *what*: the abstract
       splice).
     * [processor] / [proc_cfg] / [wr] — the reduction-result processor + its
       memory writer seam.
     * [mem] / [mem_cfg] — the memory.
     * [agent_size] — the **agent-size oracle** (issue #70): the pure tag→size
       mapping the composition threads through to the controller, where
       [Ctrl.free_target] derives the freed block's size as
       [agent_size.size (agent_tag.tag (pa_label _))]. Like [clk], it is
       **pinned** on the interface: the signature body itself does not
       unfold it, and no concrete oracle is instantiated here (the
       composition stays abstract over any [AgentSizeSig] instance).
       It is not used on the alloc side, whose per-agent sizes come from
       [RhsShapeSig] / [Ctrl.alloc_sizes] (issue #76).
     The two active-pairs components ([ap_alloc] + [ap_mem]) are the **backing**
     of the active-pairs storage: the storage has **no state of its own** — its
     state is the combined state of the backing components ([ap_alloc.t *
     ap_mem.t]), and its [stored] window is derived from them. The storage's
     capacity is the allocator's region size (the former [cap] parameter is
     removed, D3).
     Note the **shared** parameters: [storage] (and its backing [ap_alloc] /
     [ap_mem]) is used by both the composition and the processor
     ([ReductionResultProcessorSig] takes the same [storage] + backing
     components); [clk] is threaded through every part. The [cfg.D] word
     type appears in [LoaderParams.D] / [ProcessorParams.D] / [MemCfg.D] — the
     composition (#57) instantiates them consistently; the signature does not
     enforce it (it is a parameterization, not a unification).
     * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
       declarations (types, operations, and the law statements) are all
       [Parameter]s — an implementing module supplies the definitions and the
       proofs. *)
Module Type ComputeUnitSig
    (clk : ClockCfg)
    (ctx : ComputeUnitContext)
    (alloc_cfg : RegionCfg) (alloc : AllocatorSig clk alloc_cfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (storage : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (loader_cfg : LoaderParams ctx) (rd : MemoryReaderSig clk ctx loader_cfg)
    (loader : LoaderSig clk ctx loader_cfg rd)
    (reducer_cfg : ReducerParams ctx) (reducer : ReducerSig clk ctx reducer_cfg)
    (proc_cfg : ProcessorParams ctx) (wr : MemoryWriterSig clk ctx proc_cfg)
    (processor : ReductionResultProcessorSig clk ctx proc_cfg wr
                 ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem storage)
    (mem_cfg : MemCfg) (mem : MemSig clk mem_cfg)
    (Rhs : RhsShapeSig clk ctx)
    (agent_size : AgentSizeSig).

  (**************************************************************************)
  (** ** The composite machine *)

  (** [t] is the **opaque composite state** of the whole unit. Its layout is an
      implementation detail (the composition (#57) defines it as a product of
      the part states + controller state); the parts' states are opaque, so the
      signature carries a single opaque [t]. The only windows into it are
      [status] / [has_reducible_pair] / [completed_reduction] /
      [global_cycle_bound] / [rep_inv]. *)
  Parameter t : Type.

  (** [init] is the **initial state** of the unit. *)
  Parameter init : t.

  (** [step s] advances the unit by **one cycle**: the next state after [s]. It
      is the **scheduler-driven** per-cycle transition (the fixed combinator,
      DECIDE-16). It is the per-cycle transition (A2: state changes only by an
      explicit step; there is no implicit "the step takes N cycles"). *)
  Parameter step : t -> t.

  (** [status s] is the **status window**: the co-processor's result state in
      the state [s] (a [cu_status]). It is the window that reports whether a
      reduction is in progress and, when one completes, how it ended. *)
  Parameter status : t -> cu_status.

  (**************************************************************************)
  (** ** The auxiliary predicates *)

  (** [has_reducible_pair s] holds iff the **storage** in the state [s] contains
      a **reducible pair** (an active pair for which a rule applies). It is the
      predicate the [unit_progress] and [one_step_soundness] laws quantify
      over. *)
  Parameter has_reducible_pair : t -> Prop.

  (** [completed_reduction s s'] holds iff the state [s'] is reached from [s] by
      **one completed reduction** (one reduction started and finished — the
      status may still be reducing, since more reducible pairs may remain):
      a positive number of [step]s, ending in [CtlIdle] for the first time,
      with [s <> s']. It is the relation the [unit_progress] and
      [one_step_soundness] laws state. *)
  Parameter completed_reduction : t -> t -> Prop.

  (** [global_cycle_bound s] is the **global bound** on the number of global
      cycles for one reduction from the state [s] (the sum of the
      per-transaction part bounds). It is the bound the [unit_progress] law
      discharges. *)
  Parameter global_cycle_bound : t -> nat.

  (**************************************************************************)
  (** ** The representation invariant (P4) *)

  (** [rep_inv s N] is the **representation invariant**: the state [s]
      **represents** the net [N]. Stated (in #57) in terms of the parts'
      windows: the memory contents represent a well-formed net under the
      encoding ∧ the allocator state is consistent with the live agents ∧ the
      storage holds exactly the net's active pairs. It is the P4 locality
      invariant — the state is explicit, never ambient — lifted to the whole
      unit. *)
  Parameter rep_inv : t -> Net ctx.A -> Prop.

  (** [well_configured s] is the **phase-aware entry condition** for a
      transaction: for each controller phase, it asserts the part precondition
      that phase's [progress] law needs (e.g. the responder's [in_flight] is
      [false] for a protocol phase, the reducer's [busy] is [true] for
      [CtlReduce], the loader's [out] is [None] for [CtlPrepare], etc.). It is
      the **entry** condition — it need not be preserved by a single [step]
      (stepping changes the phase and the parts' states); the [unit_progress]
      proof tracks progress with per-phase helpers instead. It is a
      **guardrail**: the composition (#57) discharges [unit_progress] from
      [well_configured] + the part contracts, so it transfers to any conforming
      part. A [Parameter] every implementation must provide. *)
  Parameter well_configured : t -> Prop.

  (**************************************************************************)
  (** ** The core-three unit laws (the guardrails) *)

  (** **unit_progress (liveness).** From a state [s] that **represents** [N],
      is **well-configured** (the phase-aware entry condition), and has a
      **reducible pair**, **one reduction completes** within
      [global_cycle_bound s] global cycles: there is an [n <=
      global_cycle_bound s] such that the state reached from [s] in [n] cycles
      ([iter step n s]) is related to [s] by [completed_reduction]. This is
      *not* "the status becomes terminal": one reduction completing leaves the
      unit possibly still reducing (more reducible pairs may remain). The
      [rep_inv s N] and [well_configured s] preconditions exclude
      unreachable/stuck states (e.g. a protocol in [CheckReady] while the
      responder thinks a request is in flight — the fields are independent, so
      such a state is constructible but not well-configured). It is a
      **guardrail** for module developers: the composition (#57) discharges it
      black-box from the part contracts, so it transfers to any conforming
      part. A [Parameter] every implementation must prove. *)
  Parameter unit_progress : forall (s : t) (N : Net ctx.A),
    rep_inv s N -> well_configured s -> has_reducible_pair s ->
    exists (n : nat), n <= global_cycle_bound s /\
      completed_reduction s (iter step n s).

  (** **one_step_soundness (partial correctness).** From an idle state
      ([status s = CuIdle]) **representing** [N], after **one completed
      reduction** (to [s']) the new state represents [N'] with [N → N'] one
      **abstract** step ([N'] isomorphic to [raw_splice N a1 a2 r] —
      encapsulated by the [Step.step] relation). The idleness premise is
      essential: from a mid-transaction phase [rep_inv] already describes
      the post-splice net, so the abstract step has already fired and the
      conclusion (which needs a fresh [Step.step] from [N]) is not
      available. The abstract one-step relation is qualified as [Step.step]
      to avoid shadowing by the module type's concrete [Parameter step : t -> t].
      It is a **guardrail**: the composition (#57) discharges it black-box
      from the part contracts, so it transfers to any conforming part. A
      [Parameter] every implementation must prove. *)
  Parameter one_step_soundness : forall (s s' : t) (N : Net ctx.A),
    rep_inv s N -> status s = CuIdle -> completed_reduction s s' ->
    (forall a b, is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b ->
       exists (r : Rule ctx.A) (alpha beta : ctx.A),
         agent_label ctx.A N a = Some alpha /\
         agent_label ctx.A N b = Some beta /\
         sys_rules reducer_cfg.S alpha beta = Some r) ->
    exists (N' : Net ctx.A)
      (w : Step.step ctx.A reducer_cfg.S N N'), rep_inv s' N'.

  (** **inv_preservation.** The **representation invariant** is preserved by
      **every** concrete [step] (including error paths): if [s] represents [N],
      then the state after one step ([step s]) still represents some net [N'].
      It is a **guardrail**: the composition (#57) discharges it black-box from
      the part contracts, so it transfers to any conforming part. A [Parameter]
      every implementation must prove. *)
  Parameter inv_preservation : forall (s : t) (N : Net ctx.A),
    rep_inv s N -> exists (N' : Net ctx.A), rep_inv (step s) N'.

End ComputeUnitSig.
