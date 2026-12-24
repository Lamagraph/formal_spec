(**
 * Core — the shared core of the composite compute unit.
 *
 * This module is the **shared core** extracted from the [MakeComputeUnit]
 * monolith (issue #71): the controller FSM alias ([Ctrl]), the opaque
 * composite state ([t]), the initial state ([init]), the per-cycle transition
 * ([step]), the status window ([status]), the auxiliary predicates
 * ([has_reducible_pair], [completed_reduction]), the global bound
 * ([global_cycle_bound]), the representation invariant ([rep_inv]), and the
 * phase-aware entry condition ([well_configured]).
 *
 * **Why a separate module.** The per-phase [unit_progress] lemmas all
 * reference these core definitions. Factoring them into a single shared
 * functor lets each phase module instantiate [Core] and reference the core
 * without duplication, so each phase file is small enough to be owned
 * end-to-end by a proof worker.
 *
 * **Layering.** [Core] is a leaf in the compute-unit dependency graph: it
 * depends only on the part Sigs and [ComputeUnitProto] (the [MakeController]
 * functor), never on a per-phase module. It lives in the [LamaGraph.Arch]
 * theory (flat, not a sub-theory) to avoid a dune dependency cycle with
 * [MakeComputeUnit].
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
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import Protocol.
Require Import ChannelSig.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Open Scope nat_scope.
Open Scope bool_scope.

(** [CoreSig] is the **interface** of the shared core ([MakeCore]): the
    controller FSM ([Ctrl]) plus the opaque composite state ([t]) and its
    local aliases ([init] / [step] / [status] / [has_reducible_pair] /
    [completed_reduction] / [global_cycle_bound] / [rep_inv] /
    [well_configured]).

    [Ctrl]'s interface is obtained by [Include]-ing the [MakeController]
    instantiation (so the four protocol sub-modules [PG] / [PA] / [PS] /
    [PF] and the [cu_state] record / [cu_drive] / [cu_step] exports come
    along verbatim, without re-enumerating them). The local aliases are
    declared as [Parameter]s (the [MakeCore] implementation supplies them as
    [Definition]s / [Parameter]s).

    **Why a module type (issue #92 S18).** The Organization-phase
    sub-functors ([MakeInfraGet] / [MakeInfraFree] / …) must share a
    **single** [Core.MakeCore] instance, or their [Ctrl] / [t] / [step]
    projections are distinct, non-convertible module instances and the
    re-export [rewrite]s in [MakeComputeUnit] cannot match. Coq forbids
    using a functor application as a module type, so [CoreSig] is the
    explicit interface the sub-functors take as a [Core] parameter; [Infra]
    instantiates [MakeCore] once and passes that instance to every
    sub-functor. *)
Module Type CoreSig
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
    (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size).

  (** [Ctrl] is the controller FSM ([MakeController]) over the six parts. *)
  Module Ctrl.
    Include (MakeController clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor
      loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
      agent_size agent_tag).
  End Ctrl.

  (** [t] is the opaque composite state: the [Ctrl] state. It is a
      [Definition] (not a [Parameter]) so it stays definitionally
      [Ctrl.cu_state] — the sub-functors pass [t] values to [Ctrl.*]
      functions directly. *)
  Definition t : Type := Ctrl.cu_state.
  Parameter init : t.
  Definition step (s : t) : t := Ctrl.cu_step s.
  Definition status (s : t) : cu_status :=
    match Ctrl.cu_ctl s with
    | CtlIdle => CuIdle
    | _ => CuReducing
    end.
  Definition has_reducible_pair (s : t) : Prop :=
    Ctrl.ctl_has_reducible_pair s = true.
  Definition completed_reduction (s s' : t) : Prop :=
    Ctrl.cu_ctl s' = CtlIdle /\ s <> s'.
  Definition global_cycle_bound (s : t) : nat :=
    let A0 := Ctrl.cu_alloc s in
    let A1 := fst (Alloc.alloc A0 1) in
    let A2 := fst (Alloc.alloc A1 1) in
    20
    + Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)
    + Loader.cycle_bound (Ctrl.cu_load s)
    + Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)
    + Ctrl.PA.Rp.cycle_bound A1 (Some 1)
    + Reducer.cycle_bound (Ctrl.cu_red s)
    + Processor.cycle_bound (Ctrl.cu_proc s)
    + Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))
    + Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0)).
  Definition rep_inv (s : t) (N : Net ctx.A) : Prop :=
    well_formed ctx.A (sys_arity (reducer_cfg.S)) N.
  (** [well_configured] is the phase-aware entry condition. It is a
      [Definition] (not a [Parameter]) so the sub-functors can [unfold] it
      (the [MakeCore] implementation restates this exact body). *)
  Definition well_configured (s : t) : Prop :=
    let a1ok :=
          snd (Alloc.alloc (Ctrl.cu_alloc s) 1) <> Allocator.AOom in
    let a2ok :=
          snd (Alloc.alloc (fst (Alloc.alloc (Ctrl.cu_alloc s) 1)) 1)
          <> Allocator.AOom in
    match Ctrl.cu_ctl s with
    | CtlIdle =>
        Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
        Loader.out (Ctrl.cu_load s) = None /\
        Reducer.busy (Ctrl.cu_red s) = true /\
        Processor.done (Ctrl.cu_proc s) = false /\
        a1ok /\ a2ok /\
        Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
        Reducer.done (Ctrl.cu_red s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLNone
    | CtlGet =>
        Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
        Ctrl.PG.Rp.in_flight (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = false /\
        Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
        Loader.out (Ctrl.cu_load s) = None /\
        Reducer.busy (Ctrl.cu_red s) = true /\
        Processor.done (Ctrl.cu_proc s) = false /\
        a1ok /\ a2ok /\
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
        Reducer.done (Ctrl.cu_red s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s)
    | CtlPrepare =>
        Loader.out (Ctrl.cu_load s) = None /\
        Reducer.busy (Ctrl.cu_red s) = true /\
        Processor.done (Ctrl.cu_proc s) = false /\
        a1ok /\ a2ok /\
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
        Reducer.done (Ctrl.cu_red s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLNone
     | CtlAlloc =>
         Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
         Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
         Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
         Reducer.busy (Ctrl.cu_red s) = true /\
         Processor.done (Ctrl.cu_proc s) = false /\
         a1ok /\
         (Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) -> a2ok) /\
         Reducer.done (Ctrl.cu_red s) = false /\
         Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
         Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
         (* The active protocol is the alloc protocol, in one of the two
            entry shapes of the per-agent loop (issue #76): the **first**
            entry (freshly initialized protocol, [alloc_size = 1]) or the
            **second** entry (one agent allocated, aux [Allocating (1,
            [1])], phase [CheckReady]). This excludes the stuck
            [cu_ctl = CtlAlloc] / [cu_proto <> PLAlloc _] combinations
            (which [cu_drive] leaves unchanged, so no reduction completes). *)
         (Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) /\ Ctrl.alloc_size s = 1
          \/ exists (ast0 : Ctrl.PA.state),
               Ctrl.cu_proto s = Ctrl.PLAlloc ast0 /\
               snd (fst ast0) = Allocating (1, 1 :: nil) /\
               fst (fst ast0) = CheckReady)
    | CtlReduce =>
        Reducer.busy (Ctrl.cu_red s) = true /\
        Reducer.done (Ctrl.cu_red s) = false /\
        Processor.done (Ctrl.cu_proc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLNone /\
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false
    | CtlApply =>
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Processor.done (Ctrl.cu_proc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLNone
    | CtlFree1 =>
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLFree (Ctrl.init_free_proto s)
    | CtlFree2 =>
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        (exists (frst0 : Ctrl.PF.state) (p : nat * nat),
          Ctrl.cu_proto s = Ctrl.PLFree frst0 /\
          snd (fst frst0) = FreePending2 p /\
          fst (fst frst0) = CheckReady)
    | CtlSave =>
        Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
        Ctrl.PS.Rp.in_flight (Ctrl.PS.Rp.step (Ctrl.cu_stor s) None) = false
    end.
End CoreSig.

 Module MakeCore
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
     (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size)
     : CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
       agent_size agent_tag.

   (** [Ctrl] is the controller FSM (S5) over the six parts: it provides the
       composite state [cu_state], the initial-state factory [cu_init], the
       per-cycle step [cu_step], the controller phase projection [cu_ctl], and
       the reducible-pair predicate [ctl_has_reducible_pair]. The controller
       instantiates the **size-1 agent-size oracle** ([AgentSizeOne], issue
       #70 phase 2 PART 1) for the per-transaction alloc/free size derivations
       ([Ctrl.alloc_size] / [Ctrl.free_target]); switching the instantiation
       to the tag-indexed [AgentSizeImpl] (and re-proving for an arbitrary
       [n]) is PART 2. *)
   Module Ctrl := MakeController clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag.

   (** [t] is the **opaque composite state** of the whole unit: the controller
       phase + the six part states (the [MakeController] composite state). *)
 (**************************************************************************)
 (** ** Core definitions (composite state, step, status, bounds) *)

   Definition t : Type := Ctrl.cu_state.

   (** [init] is the **initial state** of the unit. **Placeholder:** the
       per-transaction values the concrete initialization needs (the reader
       state [Rd.t], the writer state [Wr.t], the prepared agents) are
       **opaque** (from the seam / part Sigs) and cannot be constructed in the
       functor, so [init] is an abstract declaration. The concrete
       initialization is [Ctrl.cu_init rs0 wr0 pa1 pa2]; it is made concrete in
       the follow-up task (the [ComputeUnitSig] implementation, which threads
       the per-transaction values as packaging modules). *)
   Parameter init : t.

   (** [step s] advances the unit by **one cycle**: the next state after [s].
       It is the scheduler-driven per-cycle transition (the [MakeController]
       step, S5). *)
   Definition step (s : t) : t := Ctrl.cu_step s.

   (** [status s] is the **status window**: derived from the controller phase.
       [CtlIdle] → [CuIdle]; any active phase → [CuReducing]. (The terminal
       statuses [CuSucceeded] / [CuOom] / [CuNoRule] are deferred — the
       concrete status refinement is worked out in the follow-up task.) *)
   Definition status (s : t) : cu_status :=
     match Ctrl.cu_ctl s with
     | CtlIdle => CuIdle
     | _ => CuReducing
     end.

   (** [has_reducible_pair s] holds iff the **storage** in [s] contains a
       reducible pair (the [MakeController] predicate, S5). *)
   Definition has_reducible_pair (s : t) : Prop :=
     Ctrl.ctl_has_reducible_pair s = true.

   (** [completed_reduction s s'] holds iff [s'] is reached from [s] by one
       **completed reduction**: the controller has run the current transaction
       to completion, i.e. [s'] is in [CtlIdle] (the transaction
       [… → CtlSave → CtlIdle] has finished) and the state actually changed
       ([s <> s']). The start state [s] is **not** required to be in
       [CtlIdle]: a transaction may be entered mid-sequence (the
       [well_configured] entry condition is phase-aware), so only the
       **terminal** phase is pinned. This is the relation the [unit_progress]
       and [one_step_soundness] laws state. *)
   Definition completed_reduction (s s' : t) : Prop :=
     Ctrl.cu_ctl s' = CtlIdle /\ s <> s'.

   (** [global_cycle_bound s] is the **global bound** on the number of global
       cycles for one completed reduction from [s]: the **sum** of the
       per-transaction part bounds (get + prepare + alloc1 + alloc2 + reduce +
       apply + free1 + free2) plus a fixed phase-transition overhead. Each
       protocol phase contributes its responder's [cycle_bound] (the +1 for
       the [CheckReady → Request] handshaking is folded into the fixed
       overhead); each direct-drive phase contributes its part's
       [cycle_bound]; the overhead covers the [CtlIdle] dispatch and the
       [CtlSave → CtlIdle] close-out.

       The get / prepare / reduce / apply / save bounds are evaluated at
       [s]'s part states (the entry states for those phases, by the
       carry-through the [unit_progress] proof uses). The alloc and free
       bounds are evaluated at **pure-core proxy states**, because the
       allocator is driven between the two phases of each protocol (so the
       responder's [cycle_bound] at the second phase's entry state is not the
       same as at the first). The proxies are:
       * [A0 = cu_alloc s] — the alloc1 entry state.
       * [A1 = fst (Alloc.alloc A0 1)] — the pure-core result after alloc1.
       * [A2 = fst (Alloc.alloc A1 1)] — the pure-core result after alloc2.
       The alloc2 bound uses [A1] and the free1 / free2 bounds use [A2]; the
       [cycle_bound_step_mono] / [cycle_bound_free_mono] /
       [cycle_bound_free_uniform] laws of [AllocatorSig] ensure each proxy
       upper-bounds the actual phase-entry [cycle_bound]. It replaces the
       placeholder constant; the [unit_progress] law discharges it. *)
   Definition global_cycle_bound (s : t) : nat :=
     let A0 := Ctrl.cu_alloc s in
     let A1 := fst (Alloc.alloc A0 1) in
     let A2 := fst (Alloc.alloc A1 1) in
     20
     + Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)
     + Loader.cycle_bound (Ctrl.cu_load s)
     + Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)
     + Ctrl.PA.Rp.cycle_bound A1 (Some 1)
     + Reducer.cycle_bound (Ctrl.cu_red s)
     + Processor.cycle_bound (Ctrl.cu_proc s)
     + Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))
     + Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0)).

   (** [rep_inv s N] is the **representation invariant** (D3): the composite
       state [s] represents the abstract net [N]. Formally, the net [N] is
       well-formed under the system's arity ([sys_arity (reducer_cfg.S)]).
       The full D3 formalization (the memory contents represent a well-formed
       net under the encoding, the allocator state is consistent with the live
       agents of [N], and the storage holds exactly the active pairs of [N]) is
       refined as the composition matures; for now, the well-formedness
       condition is the load-bearing part (the guardrail proofs in the
       follow-up task rely on it). *)
   Definition rep_inv (s : t) (N : Net ctx.A) : Prop :=
     well_formed ctx.A (sys_arity (reducer_cfg.S)) N.

   (**************************************************************************)
   (** ** The well-configured predicate (S5) *)

   (** [well_configured s] is the **phase-aware entry condition** for a
       transaction. For a state [s] in controller phase [P], it asserts the
       part preconditions that the [progress] law of [P] **and of every later
       phase of the transaction** needs, each stated in terms of [s]'s part
       states. The later-phase preconditions are stated in terms of [s]'s part
       states because those parts are not driven between [P] and the later
       phase, so [s]'s part state is the later phase's entry state (the
       carry-through the [unit_progress] proof relies on). Concretely:
       * **quiescence** — the responder of the **current** protocol phase has
         [in_flight = false] at the phase entry and after the [CheckReady]
         [None]-step (so the phase's [pprogress] applies); for [CtlIdle], the
         storage's get port is quiescent (so the get protocol can start).
       * **loader** — [Loader.out = None] (so [Loader.progress] applies at
         [CtlPrepare]); asserted while the loader has not yet been driven.
       * **reducer** — [Reducer.busy = true] and [Reducer.done = false] (so
         [Reducer.progress] applies at [CtlReduce] and the [done] predicate
         starts false, letting the first-true argument bound the
         [CtlReduce -> CtlApply] transition); asserted while the reducer has
         not yet been driven.
       * **processor** — [Processor.done = false] (so [Processor.progress]
         applies at [CtlApply]); asserted while the processor has not yet been
         driven.
       * **allocator (OOM guard)** — the requested allocations succeed in the
         pure core ([snd (Alloc.alloc …) <> AOom]), so the alloc protocols do
         not retry on [AOom]; asserted while the corresponding allocation has
         not yet been performed.
       It is the **entry** condition — it need not be preserved by a single
       [step] (stepping changes the phase and the parts' states); the
       [unit_progress] proof tracks progress with per-phase helpers instead.
       It is a **guardrail**: the composition (#57) discharges [unit_progress]
       from [well_configured] + the part contracts, so it transfers to any
       conforming part. *)
    Definition well_configured (s : t) : Prop :=
      let a1ok :=
            snd (Alloc.alloc (Ctrl.cu_alloc s) 1) <> Allocator.AOom in
      let a2ok :=
            snd (Alloc.alloc (fst (Alloc.alloc (Ctrl.cu_alloc s) 1)) 1)
            <> Allocator.AOom in
      match Ctrl.cu_ctl s with
      | CtlIdle =>
          Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          a1ok /\ a2ok /\
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone
      | CtlGet =>
          Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PG.Rp.in_flight (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = false /\
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          a1ok /\ a2ok /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s)
      | CtlPrepare =>
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          a1ok /\ a2ok /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone
       | CtlAlloc =>
           Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
           Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
           Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
           Reducer.busy (Ctrl.cu_red s) = true /\
           Processor.done (Ctrl.cu_proc s) = false /\
           a1ok /\
           (Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) -> a2ok) /\
           Reducer.done (Ctrl.cu_red s) = false /\
           Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
           Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
           (* The active protocol is the alloc protocol, in one of the two
              entry shapes of the per-agent loop (issue #76): the **first**
              entry (freshly initialized protocol, [alloc_size = 1]) or the
              **second** entry (one agent allocated, aux [Allocating (1,
              [1])], phase [CheckReady]). This excludes the stuck
              [cu_ctl = CtlAlloc] / [cu_proto <> PLAlloc _] combinations
              (which [cu_drive] leaves unchanged, so no reduction completes). *)
           (Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) /\ Ctrl.alloc_size s = 1
            \/ exists (ast0 : Ctrl.PA.state),
                 Ctrl.cu_proto s = Ctrl.PLAlloc ast0 /\
                 snd (fst ast0) = Allocating (1, 1 :: nil) /\
                 fst (fst ast0) = CheckReady)
      | CtlReduce =>
          Reducer.busy (Ctrl.cu_red s) = true /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false
      | CtlApply =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone
      | CtlFree1 =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLFree (Ctrl.init_free_proto s)
      | CtlFree2 =>
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          (exists (frst0 : Ctrl.PF.state) (p : nat * nat),
            Ctrl.cu_proto s = Ctrl.PLFree frst0 /\
            snd (fst frst0) = FreePending2 p /\
            fst (fst frst0) = CheckReady)
      | CtlSave =>
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PS.Rp.in_flight (Ctrl.PS.Rp.step (Ctrl.cu_stor s) None) = false
      end.
  End MakeCore.
