(**
 * Core — the shared core of the composite compute unit.
 *
 * This module is the **shared core** extracted from the [MakeComputeUnit]
 * monolith: the controller FSM alias ([Ctrl]), the opaque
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
 * depends on the part Sigs and [ComputeUnitProto] (the [MakeController]
 * functor), on the [LamaGraph.INet] modules, and on the temporal layer
 * ([Rtl], [Ltl]), and directly on [LamaGraph.Basics], [ClockDomain],
 * [Util], [Agent], [MemContents], [Protocol], [ChannelSig], and
 * [ComputeUnit] — never on a per-phase module. It lives in the [LamaGraph.Arch]
 * theory (flat, not a sub-theory) to avoid a dune dependency cycle with
 * [MakeComputeUnit].
 *
 * **The wiring map.** [Core] is the **datapath layer** of
 * the connector (the single composition point with [ComputeUnitProto], the
 * protocol layer). The "The wiring map" section (between [CoreSig] and
 * [MakeCore]) presents the datapath wiring top-to-bottom: the [reg_en]
 * enables (which part is ticked in each phase), the data-flow edges (the
 * [Rtl.reg_en]-gated part waveforms), and the [wiring_*] laws (the gated
 * waveforms equal the part-step trajectories).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import LamaGraph.Arch.ClockDomain.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.Allocator.
Require Import LamaGraph.Arch.ActivePairsStorage.
Require Import LamaGraph.Arch.ActivePairsLoader.
Require Import LamaGraph.Arch.Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.RhsShape.
Require Import LamaGraph.Arch.ReductionResultProcessor.
Require Import LamaGraph.Arch.Mem.
Require Import MemContents.
Require Import LamaGraph.Arch.AgentSizeSig.
Require Import LamaGraph.Arch.Protocol.
Require Import LamaGraph.Arch.ChannelSig.
Require Import LamaGraph.Arch.ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.Freshen.
Require Import LamaGraph.INet.SpliceWf.
Require Import LamaGraph.INet.SpliceProps.
Require Import ComputeUnitProto.
Require Import Rtl.
Require Import Ltl.
Open Scope nat_scope.
Open Scope bool_scope.


(** [CoreDefs] is the **single source** of the shared core's
    definition bodies: the controller alias ([Ctrl]), the
    composite state ([t]), [init], [step], [status], [has_reducible_pair],
    [completed_reduction], the allocation helpers, [global_cycle_bound],
    the representation invariant ([rep_inv_phase] / [rep_inv]),
    [well_configured], the [reg_en]-gated waveforms ([cu_sig], [en_*],
    [*_cand], [*_sig]), and the joint protocol trajectories
    ([*_traj]).

    [CoreSig] (the module type the sub-functors take as a [Core]
    parameter) and [MakeCore] (the implementation functor) both
    [Include] this one functor, so a definition body is written **once**.
    This is possible because a [Module Type] may [Include] a module
    (functor application) — the [Definition]s it brings in become part
    of the signature, and a [Module] [Include]ing the same functor
    satisfies them by convertibility. The two copies that existed
    before were byte-identical (modulo comments) except for
    [Ctrl]'s form: [CoreSig] wrapped [MakeController] in
    [Module Ctrl. Include ... End Ctrl.] while [MakeCore] used the
    alias [Module Ctrl := MakeController ...]; the alias form is used
    here for both. What remains genuinely two-sided is only what
    must be: the 21 law statements are [Parameter]s in [CoreSig] and
    [Lemma]s (with proofs) in [MakeCore], plus 16 helper lemmas that
    live only in [MakeCore]. *)
Module CoreDefs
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

  Include align.


   (** [Ctrl] is the controller FSM over the six parts: it provides the
       composite state [cu_state], the initial-state factory [cu_init], the
       per-cycle step [cu_step], the controller phase projection [cu_ctl], and
       the reducible-pair predicate [ctl_has_reducible_pair]. The alloc sizes
       are derived from the RHS shape ([Ctrl.alloc_sizes], from [Rhs.out]) and
       the free size from [Ctrl.free_target]. *)
   Module Ctrl := MakeController clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor
     Rhs agent_size agent_tag.


   (** [t] is the **opaque composite state** of the whole unit: the controller
       phase + the six part states (the [MakeController] composite state). *)
 (**************************************************************************)
 (** ** Core definitions (composite state, step, status, bounds) *)

   Definition t : Type := Ctrl.cu_state.


   (** [init] is the **initial state** of the unit. **Placeholder:** the
       per-transaction values the concrete initialization needs (the memory
       state [MemClk.t], the writer state [MemClk.t], the prepared agents) are
       **opaque** (from the seam / part Sigs) and cannot be constructed in the
       functor, so [init] is an abstract declaration. The concrete
       initialization is [Ctrl.cu_init rs0 wr0 pa1 pa2]; it is made concrete by the [ComputeUnitSig] implementation, which threads
       the per-transaction values as packaging modules. *)
   Parameter init : t.


   (** [step s] advances the unit by **one cycle**: the next state after [s].
       It is the scheduler-driven per-cycle transition (the [MakeController]
       step). *)
   Definition step (s : t) : t := Ctrl.cu_step s.


   (** [status s] is the **status window**: derived from the controller phase.
       [CtlIdle] → [CuIdle]; any active phase → [CuReducing]. (The terminal
       statuses [CuSucceeded] / [CuOom] / [CuNoRule] are not yet produced —
       the concrete status refinement (terminal statuses, result / error codes). *)
   Definition status (s : t) : cu_status :=
     match Ctrl.cu_ctl s with
     | CtlIdle => CuIdle
     | _ => CuReducing
     end.


   (** [has_reducible_pair s] holds iff the **storage** in [s] contains a
       reducible pair (the [MakeController] predicate). *)
   Definition has_reducible_pair (s : t) : Prop :=
     Ctrl.ctl_has_reducible_pair s = true.


   (** [completed_reduction s s'] holds iff [s'] is reached from [s] by one
       **completed reduction**: [s'] is reached by a positive number [n] of
       [step]s, [s'] is in [CtlIdle] (the transaction
       [… → CtlSave → CtlIdle] has finished), the state actually changed
       ([s <> s']), and [CtlIdle] is returned to for the first time: no
       intermediate [iter step k s] with [0 < k < n] is in [CtlIdle].
       The start state [s] is **not** required to be in [CtlIdle]: a
       transaction may be entered mid-sequence (the [well_configured]
       entry condition is phase-aware), so only the **first-return**
       terminal phase is pinned. This is the relation the [unit_progress]
       and [one_step_soundness] laws state. *)
   Definition completed_reduction (s s' : t) : Prop :=
     exists n, 0 < n /\ s' = iter step n s /\ Ctrl.cu_ctl s' = CtlIdle /\
       s <> s' /\
       (forall k, 0 < k < n -> Ctrl.cu_ctl (iter step k s) <> CtlIdle).


   (** [global_cycle_bound s] is the **global bound** on the number of global
       cycles for one completed reduction from [s]: the **sum** of the
       per-transaction part bounds (get + prepare + alloc1 + alloc2 + reduce +
       apply + free1 + free2) plus a fixed phase-transition overhead ([20]).
       Each part contributes its uniform [init_cycle_bound] cap instead of a
       state-dependent [cycle_bound]: the get / save bounds use
       [Stor.init_cycle_bound], the prepare bound uses
       [Loader.init_cycle_bound] scaled by the memory read cap, the RHS bound
       uses [Rhs.init_cycle_bound], the alloc loop uses
       [Rhs.max_agents * (Alloc.init_cycle_bound + 4)] (one term per
       RHS agent, plus the +4 protocol overhead), the two free bounds
       use [Alloc.init_cycle_bound], the reduce bound uses
       [Reducer.init_cycle_bound], and the apply bound uses
       [Processor.init_cycle_bound] scaled by the memory write cap. These
       caps apply because [well_configured] requires the allocator, storage
       and RHS parts to be [reachable] (see [parts_reachable]) and the
       other parts are entered in init form, so the
       [cycle_bound_reachable_le] / init caps discharge each part bound.
       The [s] binder is retained for uniformity with the other entry
       conditions; the value is a constant. *)
   (** [alloc_chain a sizes] is the allocator state after allocating every
      size in [sizes] in order (pure-core [Alloc.alloc] steps). *)
  Fixpoint alloc_chain (a : Alloc.t) (sizes : list nat) : Alloc.t :=
    match sizes with
    | nil => a
    | n :: ns => alloc_chain (fst (Alloc.alloc a n)) ns
    end.

  (** [alloc_chain_ok a sizes] holds iff every allocation in [sizes] in
      order succeeds from [a] (no [AOom] at any step). *)
  Fixpoint alloc_chain_ok (a : Alloc.t) (sizes : list nat) : Prop :=
    match sizes with
    | nil => True
    | n :: ns => snd (Alloc.alloc a n) <> Allocator.AOom /\
                 alloc_chain_ok (fst (Alloc.alloc a n)) ns
    end.

  (** [alloc_loop_bound a sizes] is the per-agent alloc bound: the sum over
      [sizes] of the [PA] responder bound at the initial state [a] plus the
      +4 protocol overhead. Later agents' entry states are reached by
      [Alloc.step]s, so [cycle_bound_step_mono] iteration bounds each
      agent's bound by the bound at [a]. *)
  Definition alloc_loop_bound (a : Alloc.t) (sizes : list nat) : nat :=
    list_sum (map (fun n => Ctrl.PA.Rp.cycle_bound a (Some n) + 4) sizes).

  (** [alloc_worst_bound a] is the **size-independent worst case** of
      [alloc_loop_bound]: at most [Rhs.max_agents] agents, each bounded by
      the placeholder alloc bound at [a] (via
      [Alloc.cycle_bound_alloc_uniform]) plus the +4 protocol overhead.
      It is retained for the tight [alloc_loop_bound] lemmas: the
      [CtlAlloc]-entry lemmas use the exact [alloc_loop_bound] and bound
      it by this worst case. [global_cycle_bound] does not use it
      directly; its alloc-loop term is the capped form
      [Rhs.max_agents * (Alloc.init_cycle_bound + 4)], and
      [alloc_worst_bound] is capped by that [Alloc.init_cycle_bound]
      term via [cycle_bound_reachable_le] for reachable allocator
      states. *)
  Definition alloc_worst_bound (a : Alloc.t) : nat :=
    Rhs.max_agents * (Ctrl.PA.Rp.cycle_bound a (Some 0) + 4).


  Definition global_cycle_bound (s : t) : nat :=
     20
     + Stor.init_cycle_bound
     + S (2 * Loader.init_cycle_bound) * S (MemClk.read_cap)
     + Rhs.init_cycle_bound
     + Rhs.max_agents * (Alloc.init_cycle_bound + 4)
     + Reducer.init_cycle_bound
     + S (Processor.init_cycle_bound) * S (MemClk.write_cap)
     + Alloc.init_cycle_bound
     + Alloc.init_cycle_bound.


   (** [rep_inv s N] is the **representation invariant**: the composite
       state [s] represents the abstract net [N]. Formally, the net [N] is
       well-formed under the system's arity ([sys_arity (reducer_cfg.S)]).
       The full formalization (the memory contents represent a well-formed
       net under the encoding, the allocator state is consistent with the live
       agents of [N], and the storage holds exactly the active pairs of [N]) is
       refined as the composition matures; for now, the well-formedness
        condition is the load-bearing part (the guardrail proofs rely on it). *)
  (** Helpers for [rep_inv_phase]. [canon_pair] orders a pair
      canonically (min, max), matching [active_pairs_list]'s [a < b]
      orientation. [stored_sub] is the no-fabrication inclusion: every
      stored pair, canonicalized, is an active pair of [N].
      [stored_sub_excl] adds the fetched-pair exclusion: the pair [p]
      currently being handled has been removed from storage, so its
      canonical form must not occur among the canonicalized stored
      pairs. [mem_represents] is the label-only writer-memory
      representation: every agent of [N] decodes, via the
      bridge transport of the writer word, to a prepared agent with
      the net's label. [alloc_quiescent] / [stor_quiescent] are the
      per-part idle windows. [pending_splice_static_wr] pins the
      pre-splice facts of a pair being handled (ids, labels, activity,
      reducer init form). *)
  Definition canon_pair (p : nat * nat) : nat * nat :=
    (Nat.min (fst p) (snd p), Nat.max (fst p) (snd p)).


  Definition stored_sub_stor (st : Stor.t) (N : Net ctx.A) : Prop :=
    forall p, In p (Stor.stored st) ->
      In (canon_pair p) (active_pairs_list ctx.A (sys_arity reducer_cfg.S) N).


  Definition stored_sub (s : t) (N : Net ctx.A) : Prop :=
    stored_sub_stor (Ctrl.cu_stor s) N.


  Definition stored_sub_excl (s : t) (N : Net ctx.A) (p : nat * nat) : Prop :=
    stored_sub s N /\
    ~ In (canon_pair p) (map canon_pair (Stor.stored (Ctrl.cu_stor s))).



  (** Forward-only memory representation: every agent of
      [N] decodes, via the [Dec] decode parameter, to a prepared agent
      with the net's label. *)
  Definition mem_represents (c : nat -> mem_cfg.D) (N : Net ctx.A) : Prop :=
    forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
      exists pa, Dec.decode (c a) = Some pa /\
        pa_label pa = la.


  (** [alloc_live a N]: every agent address of [N] is live in allocator
      state [a] (not free). The address-based companion of
      [mem_represents] in [rep_inv_phase]: the current
      net's agents occupy allocator cells, so a future allocation
      cannot hand one of their addresses to a new agent. *)
  Definition alloc_live (a : Alloc.t) (N : Net ctx.A) : Prop :=
    forall (x : nat) (la : ctx.A), In (x, la) (nt_agents N) ->
      Alloc.is_free a x = false.


  (** [agent_block_size la] is the allocator block size of an agent with
      label [la]: the oracle size of the agent's tag. *)
  Definition agent_block_size (la : ctx.A) : nat := agent_size.size (agent_tag.tag la).


  (** [blocks_disjoint N]: distinct agents of [N] occupy disjoint
      allocator blocks [[x, x + agent_block_size lx)]: the size-by-tag alignment, carried in every
      [rep_inv_phase] arm). *)
  Definition blocks_disjoint (N : Net ctx.A) : Prop :=
    forall (x y : nat) (lx ly : ctx.A), In (x, lx) (nt_agents N) -> In (y, ly) (nt_agents N) ->
    x <> y -> x + agent_block_size lx <= y \/ y + agent_block_size ly <= x.


  (** [alloc_live_block a N]: every cell of every agent block of [N] is
      live in allocator state [a]. *)
  Definition alloc_live_block (a : Alloc.t) (N : Net ctx.A) : Prop :=
    forall (x : nat) (lx : ctx.A), In (x, lx) (nt_agents N) ->
    forall i, i < agent_block_size lx -> Alloc.is_free a (x + i) = false.


  (** [grant_facts_final a N r bases]: the distilled per-base facts
      about the *final* allocator state [a] for the granted bases of
      rule [r]: every granted base is not a net address, its
      whole block is live, its block is disjoint from every survivor
      block, and distinct granted blocks are pairwise disjoint. This
      is what [apply_entry] discharges its address facts from, in
      place of the old big premise. *)
  Definition grant_facts_final (a : Alloc.t) (N : Net ctx.A) (r : Rule ctx.A)
      (bases : list nat) : Prop :=
    (forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
       nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
       nth_error bases i = Some b -> ~ has_agent ctx.A N b) /\
    (forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
       nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
       nth_error bases i = Some b ->
       forall j, j < agent_block_size la -> Alloc.is_free a (b + j) = false) /\
    (forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
       nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
       nth_error bases i = Some b ->
       forall (a0 : nat) (lb : ctx.A), In (a0, lb) (nt_agents N) ->
         b + agent_block_size la <= a0 \/ a0 + agent_block_size lb <= b) /\
    (forall (i1 i2 : nat) (x1 x2 : nat) (la1 la2 : ctx.A) (b1 b2 : nat),
       nth_error (nt_agents (ru_rhs r)) i1 = Some (x1, la1) ->
       nth_error bases i1 = Some b1 ->
       nth_error (nt_agents (ru_rhs r)) i2 = Some (x2, la2) ->
       nth_error bases i2 = Some b2 ->
       b1 <> b2 ->
       b1 + agent_block_size la1 <= b2 \/ b2 + agent_block_size la2 <= b1).


  (** [pending_splice_wr]: the prepared agents' labels are
      the net labels of the active pair. No history is carried — the
      current net [N] is the source of truth. *)
  Definition pending_splice_wr (pa1 pa2 : PreparedAgent ctx.A ctx.P)
      (N : Net ctx.A) (p : nat * nat) : Prop :=
    exists (a1 a2 : nat) (alpha beta : ctx.A),
      p = (a1, a2) /\
      agent_label ctx.A N a1 = Some alpha /\
      agent_label ctx.A N a2 = Some beta /\
      pa_label pa1 = alpha /\
      pa_label pa2 = beta /\
      is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2.


  Definition pending_splice_static_wr (s : t) (pa1 pa2 : PreparedAgent ctx.A ctx.P)
      (bases : list nat) (k : nat) (N : Net ctx.A) (p : nat * nat) : Prop :=
    Ctrl.cu_red s = iter Reducer.step k (Reducer.init pa1 pa2 bases) /\
    pending_splice_wr pa1 pa2 N p.



  Definition alloc_quiescent (a : Alloc.t) : Prop :=
    Alloc.in_flight_alloc a = false /\ Alloc.in_flight_free a = false.


  Definition stor_quiescent (st : Stor.t) : Prop :=
    Stor.in_flight_get st = false /\ Stor.in_flight_save st = false.






   (**************************************************************************)
   (** ** The well-configured predicate *)

   (** [parts_reachable s] holds when the allocator, storage and RHS parts
       of [s] are each [reachable] from their initial states. Every arm of
       [well_configured] requires it, so the uniform [init_cycle_bound]
       caps of those parts (via [cycle_bound_reachable_le]) apply at the
       phase entry, independently of the part state. It is preserved by a
       single [step] (see [parts_reachable_step]). *)
   Definition parts_reachable (s : t) : Prop :=
     Alloc.reachable (Ctrl.cu_alloc s) /\ Stor.reachable (Ctrl.cu_stor s) /\
     Rhs.reachable (Ctrl.cu_rhs s).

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
       * **reachability** — [parts_reachable s]: the allocator, storage and
         RHS parts are [reachable] from their initial states, so their uniform
         [init_cycle_bound] caps (via [cycle_bound_reachable_le]) discharge
         the corresponding terms of [global_cycle_bound] at entry.
       It is the **entry** condition — it need not be preserved by a single
       [step] (stepping changes the phase and the parts' states); the
       [unit_progress] proof tracks progress with per-phase helpers instead.
       It is a **guardrail**: the composition discharges [unit_progress]
       from [well_configured] + the part contracts, so it transfers to any
       conforming part. The [CtlPrepare] / [CtlReduce] / [CtlApply] arms pin
       the seeded part to init form ([Loader.init] / [Reducer.init] /
       [Processor.init]): this reflects the [cu_step] seeding, so
       entry progress bounds via the [init_cycle_bound] caps apply at entry. *)
    Definition well_configured (s : t) : Prop :=
      let chainok :=
        (forall lhs, match Rhs.rhs_map lhs with
         | Some info => alloc_chain_ok (Ctrl.cu_alloc s) (rsi_per_agent info)
         | None => True end) in
      match Ctrl.cu_ctl s with
      | CtlIdle =>
          Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          chainok /\ Rhs.out (Ctrl.cu_rhs s) = None /\
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      | CtlGet =>
          Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PG.Rp.in_flight (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = false /\
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          chainok /\ Rhs.out (Ctrl.cu_rhs s) = None /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s) /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      | CtlPrepare =>
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          chainok /\ Rhs.out (Ctrl.cu_rhs s) = None /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          (exists (p : nat * nat), Ctrl.cu_load s = Loader.init p) /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
       | CtlAlloc =>
           Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
           Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
           Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
           Reducer.busy (Ctrl.cu_red s) = true /\
           Processor.done (Ctrl.cu_proc s) = false /\
           Reducer.done (Ctrl.cu_red s) = false /\
Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
(* The active protocol is the alloc protocol, in one of the
   entry shapes of the per-agent loop: the
   **first** entry (freshly initialized protocol, sizes from
   [alloc_sizes]) or a **later** entry ([Allocating (i, rem, bases_rev)]
   in [CheckReady], where [rem] is the unconsumed suffix of
   [alloc_sizes] and [i] agents have been allocated). This
   excludes the stuck [cu_ctl = CtlAlloc] /
   [cu_proto <> PLAlloc _] combinations (which [cu_drive]
   leaves unchanged, so no reduction completes). *)
((Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) /\
   alloc_chain_ok (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s))
  \/ exists (ast0 : Ctrl.PA.state) (prefix rem : list nat) (bases_rev : list nat),
       Ctrl.cu_proto s = Ctrl.PLAlloc ast0 /\
       snd (fst ast0) = Allocating (length prefix, rem, bases_rev) /\
       fst (fst ast0) = CheckReady /\
       Ctrl.alloc_sizes s = prefix ++ rem /\
       alloc_chain_ok (Ctrl.cu_alloc s) rem)
  (* The [CtlPrepare -> CtlAlloc] transition requires a [PPair] loader
     output, so the [CtlAlloc] entry pins [Loader.out] to a [PPair]. *)
  /\ (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
        Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2)) /\
        MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
        MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      | CtlReduce =>
          Reducer.busy (Ctrl.cu_red s) = true /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat),
             Ctrl.cu_red s = Reducer.init pa1 pa2 bases) /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      | CtlApply =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          (exists (d : ApplyDesc ctx.A ctx.P) (st0 : Stor.t),
             Ctrl.cu_proc s = Processor.init d st0) /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      | CtlFree1 =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLFree (Ctrl.init_free_proto s) /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      | CtlFree2 =>
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          (exists (frst0 : Ctrl.PF.state) (p : nat * nat),
            Ctrl.cu_proto s = Ctrl.PLFree frst0 /\
            snd (fst frst0) = FreePending2 p /\
            fst (fst frst0) = CheckReady) /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      | CtlSave =>
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PS.Rp.in_flight (Ctrl.PS.Rp.step (Ctrl.cu_stor s) None) = false /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false /\ parts_reachable s
      end.

  (**************************************************************************)
  (** ** The [reg_en]-gated part waveforms *)

  (** [cu_sig s] is the **trace** of the unit's [step] starting from [s]: at
      cycle [k] it is the state reached from [s] after [k] cycles. *)
  Definition cu_sig (s : t) : Rtl.sig t := Ltl.trace_of_step t step s.


  (**************************************************************************)
  (** ** The enable waveforms *)

  Definition en_stor (s : t) : Rtl.sig bool :=
    fun k =>
      match Ctrl.cu_ctl (cu_sig s k), Ctrl.cu_proto (cu_sig s k) with
      | CtlGet, (Ctrl.PLGet _) => true
      | CtlSave, (Ctrl.PLSave _) => true
      | _, _ => false
      end.

  Definition en_alloc (s : t) : Rtl.sig bool :=
    fun k =>
      match Ctrl.cu_ctl (cu_sig s k), Ctrl.cu_proto (cu_sig s k) with
      | CtlAlloc, (Ctrl.PLAlloc _) => true
      | CtlFree1, (Ctrl.PLFree _) => true
      | CtlFree2, (Ctrl.PLFree _) => true
      | _, _ => false
      end.

  Definition en_load (s : t) : Rtl.sig bool :=
    fun k =>
      match Ctrl.cu_ctl (cu_sig s k), Ctrl.cu_proto (cu_sig s k) with
      | CtlPrepare, Ctrl.PLNone => true
      | _, _ => false
      end.

  Definition en_red (s : t) : Rtl.sig bool :=
    fun k =>
      match Ctrl.cu_ctl (cu_sig s k), Ctrl.cu_proto (cu_sig s k) with
      | CtlReduce, Ctrl.PLNone => true
      | _, _ => false
      end.

  Definition en_proc (s : t) : Rtl.sig bool :=
    fun k =>
      match Ctrl.cu_ctl (cu_sig s k), Ctrl.cu_proto (cu_sig s k) with
      | CtlApply, Ctrl.PLNone => true
      | _, _ => false
      end.


  (**************************************************************************)
  (** ** The candidate waveforms *)

  Definition stor_cand (s : t) : Rtl.sig Stor.t :=
    fun k => Ctrl.cu_stor (Ctrl.cu_drive (cu_sig s k)).

  Definition alloc_cand (s : t) : Rtl.sig Alloc.t :=
    fun k => Ctrl.cu_alloc (Ctrl.cu_drive (cu_sig s k)).

  Definition load_cand (s : t) : Rtl.sig (Loader.state * MemClk.t) :=
    fun k => (Ctrl.cu_load (Ctrl.cu_drive (cu_sig s k)),
              Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s k))).

  Definition red_cand (s : t) : Rtl.sig Reducer.state :=
    fun k => Ctrl.cu_red (Ctrl.cu_drive (cu_sig s k)).

  Definition proc_cand (s : t) : Rtl.sig (Processor.state * MemClk.t) :=
    fun k => (Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s k)),
              Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s k))).


  (**************************************************************************)
  (** ** The gated waveforms *)

  Definition stor_sig (s : t) : Rtl.sig Stor.t :=
    Rtl.reg_en (Ctrl.cu_stor s) (en_stor s) (stor_cand s).

  Definition alloc_sig (s : t) : Rtl.sig Alloc.t :=
    Rtl.reg_en (Ctrl.cu_alloc s) (en_alloc s) (alloc_cand s).

  Definition load_sig (s : t) : Rtl.sig (Loader.state * MemClk.t) :=
    Rtl.reg_en (Ctrl.cu_load s, Ctrl.cu_mem s) (en_load s) (load_cand s).

  Definition red_sig (s : t) : Rtl.sig Reducer.state :=
    Rtl.reg_en (Ctrl.cu_red s) (en_red s) (red_cand s).

  Definition proc_sig (s : t) : Rtl.sig (Processor.state * MemClk.t) :=
    Rtl.reg_en (Ctrl.cu_proc s, Ctrl.cu_mem s) (en_proc s) (proc_cand s).


  (**************************************************************************)
  (** ** Joint protocol trajectories *)

  (** [get_traj gst0 stor0 n] is the **get-protocol trajectory**: the joint
      state + live storage after [n] iterations of one [PG.pstep] + one
      [PG.Rp.step], starting from the entry joint state [gst0] and entry
      storage [stor0]. This is the **generalized** [PG.PQ] trajectory: unlike
      [PG.PQ] (which starts in [Request] at [c = 0]), [get_traj] starts in
      **any** phase (the entry phase of the composite machine's get protocol),
      so it models the composite trajectory from an arbitrary entry state.
      The storage is threaded by [PG.Rp.step] (= [Stor.step _ _ None]), the
      same step the composite drive applies to the storage in [CtlGet]. *)
  Fixpoint get_traj (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat)
    : Ctrl.PG.state * Stor.t :=
    match n with
    | 0 => (gst0, stor0)
    | S n' =>
        let (gst, stor) := get_traj gst0 stor0 n' in
        let (gst', resp_in) := Ctrl.PG.pstep gst stor in
        (gst', Ctrl.PG.Rp.step stor resp_in)
    end.


  (** [alloc_traj ast0 alloc0 n] is the **alloc-protocol trajectory**: the
      joint state + live allocator after [n] iterations of one [PA.pstep] +
      one [PA.Rp.step], starting from the entry joint state [ast0] and entry
      allocator [alloc0]. This is the **generalized** [PA.PQ] trajectory:
      unlike [PA.PQ] (which starts in [Request] at [c = 0]), [alloc_traj]
      starts in **any** phase (the entry phase of the composite machine's
      alloc protocol), so it models the composite trajectory from an
      arbitrary entry state. The allocator is threaded by [PA.Rp.step]
      (= [Alloc.step _ _ None], the alloc port driven, the free port held
      idle), the same step the composite drive applies to the allocator in
      [CtlAlloc] / [CtlAlloc]. *)
  Fixpoint alloc_traj (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat)
    : Ctrl.PA.state * Alloc.t :=
    match n with
    | 0 => (ast0, alloc0)
    | S n' =>
        let (ast, alloc) := alloc_traj ast0 alloc0 n' in
        let (ast', resp_in) := Ctrl.PA.pstep ast alloc in
        (ast', Ctrl.PA.Rp.step alloc resp_in)
    end.


  (** [free_traj frst0 alloc0 n] is the **free-protocol trajectory**: the
      joint state + live allocator after [n] iterations of one [PF.pstep] +
      one [PF.Rp.step], starting from the entry joint state [frst0] and entry
      allocator [alloc0]. This is the **generalized** [PF.PQ] trajectory:
      unlike [PF.PQ] (which starts in [Request] at [c = 0]), [free_traj]
      starts in **any** phase (the entry phase of the composite machine's
      free protocol), so it models the composite trajectory from an
      arbitrary entry state. The allocator is threaded by [PF.Rp.step]
      (= [Alloc.step _ None _], the free port driven, the alloc port held
      idle), the same step the composite drive applies to the allocator in
      [CtlFree1] / [CtlFree2]. *)
  Fixpoint free_traj (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat)
    : Ctrl.PF.state * Alloc.t :=
    match n with
    | 0 => (frst0, alloc0)
    | S n' =>
        let (frst, alloc) := free_traj frst0 alloc0 n' in
        let (frst', resp_in) := Ctrl.PF.pstep frst alloc in
        (frst', Ctrl.PF.Rp.step alloc resp_in)
    end.


  (** [save_traj sst0 stor0 n] is the **save-protocol trajectory**: the
      joint state + live storage after [n] iterations of one [PS.pstep] +
      one [PS.Rp.step], starting from the entry joint state [sst0] and entry
      storage [stor0]. This is the **generalized** [PS.PQ] trajectory:
      unlike [PS.PQ] (which starts in [Request] at [c = 0]), [save_traj]
      starts in **any** phase (the entry phase of the composite machine's
      save protocol), so it models the composite trajectory from an
      arbitrary entry state. The storage is threaded by [PS.Rp.step]
      (= [Stor.step _ None _], the save port driven, the get port held
      idle), the same step the composite drive applies to the storage in
      [CtlSave]. *)
  Fixpoint save_traj (sst0 : Ctrl.PS.state) (stor0 : Stor.t) (n : nat)
    : Ctrl.PS.state * Stor.t :=
    match n with
    | 0 => (sst0, stor0)
    | S n' =>
        let (sst, stor) := save_traj sst0 stor0 n' in
        let (sst', resp_in) := Ctrl.PS.pstep sst stor in
        (sst', Ctrl.PS.Rp.step stor resp_in)
    end.


  (**************************************************************************)
  (** [rep_inv_phase s N] is the phase-aware representation invariant
      (address-based form): [s] represents [N]
      in the controller phase [Ctrl.cu_ctl s]. The leading [well_formed]
      conjunct holds in every arm. The memory clause is forward-only and
      stated against the current net [N] via the processor's writer state
      ([mem_represents]), with no history. Every arm carries
      [alloc_live] and the block facts [blocks_disjoint N] and
      [alloc_live_block (Ctrl.cu_alloc s) N]. [N] is the pre-splice net
      up to [CtlReduce] and the post-splice net from [CtlFree1] onward:
      the [CtlApply] arm is stated against the pre-splice net [N] (its
      [Some] witness pins the reducer result, the fired pair/rule, the
      fired-pair exclusion, and the loader pins), and the switch to
      [splice_at ... N a1 a2 r bases] happens at the [CtlApply] advance.
      The [CtlApply] [None] disjunct keeps [N] at the done advance, and
      the [CtlFree1]/[CtlFree2]/[CtlSave] arms record the post-splice
      witness (with the freed block pinned to the first fired agent's
      block in the [Some] case) or the [None] no-op (net unchanged,
      [free_target = (0, 0)] by the T8 guard). *)

  Definition rep_inv_phase (s : t) (N : Net ctx.A) : Prop :=
    well_formed ctx.A (sys_arity reducer_cfg.S) N /\
    match Ctrl.cu_ctl s with
    | CtlIdle =>
        stored_sub s N /\
        alloc_quiescent (Ctrl.cu_alloc s) /\
        stor_quiescent (Ctrl.cu_stor s) /\
        mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
        alloc_live (Ctrl.cu_alloc s) N /\
        blocks_disjoint N /\
        alloc_live_block (Ctrl.cu_alloc s) N /\
        MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
        MemClk.in_flight_read (Ctrl.cu_mem s) = false
    | CtlGet =>
        exists (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLGet (fst (get_traj gst0 stor0 n)) /\
          Ctrl.cu_stor s = snd (get_traj gst0 stor0 n) /\
          gst0 = (CheckReady, NotLoaded, stor0) /\
          stored_sub_stor stor0 N /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          blocks_disjoint N /\
          alloc_live_block (Ctrl.cu_alloc s) N /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false
    | CtlPrepare =>
        exists (p : nat * nat) (ms0 : MemClk.t) (k : nat),
          (Ctrl.cu_load s, Ctrl.cu_mem s) = Loader.joint_traj k (Loader.init p) ms0 /\
          MemClk.in_flight_write ms0 = false /\
          MemClk.in_flight_read ms0 = false /\
          mem_represents (fun a => MemClk.mem ms0 a) N /\
          stored_sub_excl s N p /\
          is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p) /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_live (Ctrl.cu_alloc s) N /\
          blocks_disjoint N /\
          alloc_live_block (Ctrl.cu_alloc s) N /\
          (Loader.out (Ctrl.cu_load s) = None \/
           exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
             Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
             forall info, Rhs.out (Ctrl.cu_rhs s) = Some info ->
                          Rhs.rhs_map (pa_label pa1, pa_label pa2) = Some info)
    | CtlAlloc =>
        exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLAlloc (fst (alloc_traj ast0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (alloc_traj ast0 alloc0 n) /\
          ast0 = (CheckReady, Allocating (0, sizes, nil), alloc0) /\
          alloc_quiescent alloc0 /\
          alloc_live_block alloc0 N /\
          exists info, Rhs.out (Ctrl.cu_rhs s) = Some info /\
                       sizes = rsi_per_agent info /\
          exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
            Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
            Rhs.rhs_map (pa_label pa1, pa_label pa2) = Some info /\
            exists (bases : list nat) (p : nat * nat),
              pending_splice_wr pa1 pa2 N p /\
              stored_sub_excl s N p /\
              stor_quiescent (Ctrl.cu_stor s) /\
              mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
              alloc_live (Ctrl.cu_alloc s) N /\
              blocks_disjoint N /\
              alloc_live_block (Ctrl.cu_alloc s) N /\
              Loader.fetched_pair (Ctrl.cu_load s) = p /\
              (forall (r : Rule ctx.A),
                sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
                grant_facts_final (Ctrl.cu_alloc s) N r bases) /\
              MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
              MemClk.in_flight_read (Ctrl.cu_mem s) = false
    | CtlReduce =>
        exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat) (k : nat)
               (p : nat * nat),
          pending_splice_static_wr s pa1 pa2 bases k N p /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stored_sub_excl s N p /\
          stor_quiescent (Ctrl.cu_stor s) /\
          mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
          Loader.fetched_pair (Ctrl.cu_load s) = p /\
          blocks_disjoint N /\
          alloc_live_block (Ctrl.cu_alloc s) N /\
          (forall (r : Rule ctx.A),
            sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
            grant_facts_final (Ctrl.cu_alloc s) N r bases) /\
          MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
          MemClk.in_flight_read (Ctrl.cu_mem s) = false
    | CtlApply =>
        exists (d : ApplyDesc ctx.A ctx.P) (ms0 : MemClk.t) (st0 : Stor.t) (k : nat),
          (Ctrl.cu_proc s, Ctrl.cu_mem s) = Processor.joint_traj k (Processor.init d st0) ms0 /\
          MemClk.in_flight_read ms0 = false /\
          MemClk.in_flight_write ms0 = false /\
          mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          blocks_disjoint N /\
          alloc_live_block (Ctrl.cu_alloc s) N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          ((exists (rr : ReductionResult ctx.A ctx.P) (a1 a2 : nat)
                   (r : Rule ctx.A) (bases : list nat)
                   (pa1 pa2 : PreparedAgent ctx.A ctx.P)
                   (alpha beta : ctx.A),
              Reducer.result (Ctrl.cu_red s) = Some rr /\
              d = Ctrl.result_to_apply_desc rr /\
              Reducer.reduce pa1 pa2 bases = Some rr /\
              sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r /\
              agent_label ctx.A N a1 = Some alpha /\
              agent_label ctx.A N a2 = Some beta /\
              pa_label pa1 = alpha /\
              pa_label pa2 = beta /\
              is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2 /\
              ~ In (canon_pair (a1, a2)) (map canon_pair (Stor.stored (Ctrl.cu_stor s))) /\
              Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
              grant_facts_final (Ctrl.cu_alloc s) N r bases /\
              Loader.fetched_pair (Ctrl.cu_load s) = (a1, a2))
           \/ (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
                      (k : nat) (p : nat * nat),
                 Ctrl.cu_red s = iter Reducer.step k (Reducer.init pa1 pa2 bases) /\
                 Reducer.done (Ctrl.cu_red s) = true /\
                 Reducer.result (Ctrl.cu_red s) = None /\
                 d = mkApplyDesc nil nil /\
                 Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
                 Loader.fetched_pair (Ctrl.cu_load s) = p /\
                 pending_splice_wr pa1 pa2 N p))
    | CtlFree1 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          blocks_disjoint N /\
          alloc_live_block (Ctrl.cu_alloc s) N /\
          (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             a < fst tg \/ fst tg + snd tg <= a) /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          ((exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) (alpha : ctx.A),
             N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r bases /\
             agent_label ctx.A Npre a1 = Some alpha /\
             blocks_disjoint Npre /\
             (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
                forall i, i < agent_block_size la ->
                ~ (fst tg <= a + i /\ a + i < fst tg + snd tg)))
           \/ (exists (Npre : Net ctx.A), N = Npre /\ tg = (0, 0) /\
             Reducer.result (Ctrl.cu_red s) = None)) /\
           MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
           MemClk.in_flight_read (Ctrl.cu_mem s) = false
    | CtlFree2 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          blocks_disjoint N /\
          alloc_live_block (Ctrl.cu_alloc s) N /\
          (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             a < fst tg \/ fst tg + snd tg <= a) /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          ((exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) (alpha : ctx.A),
             N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r bases /\
             agent_label ctx.A Npre a1 = Some alpha /\
             blocks_disjoint Npre /\
             (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
                forall i, i < agent_block_size la ->
                ~ (fst tg <= a + i /\ a + i < fst tg + snd tg)))
           \/ (exists (Npre : Net ctx.A), N = Npre /\ tg = (0, 0) /\
             Reducer.result (Ctrl.cu_red s) = None)) /\
           MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
           MemClk.in_flight_read (Ctrl.cu_mem s) = false
    | CtlSave =>
        exists (stor0 : Stor.t),
          Ctrl.cu_proto s = Ctrl.PLSave (Ctrl.init_save_proto s) /\
          Ctrl.cu_stor s = stor0 /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          mem_represents (fun a => MemClk.mem (Ctrl.cu_mem s) a) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          blocks_disjoint N /\
          alloc_live_block (Ctrl.cu_alloc s) N /\
          stored_sub s N /\
          ((exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) (alpha : ctx.A),
             N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r bases /\
             agent_label ctx.A Npre a1 = Some alpha /\
             blocks_disjoint Npre)
           \/ (exists (Npre : Net ctx.A), N = Npre /\
             Reducer.result (Ctrl.cu_red s) = None)) /\
           MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
           MemClk.in_flight_read (Ctrl.cu_mem s) = false
    end.


  (** [rep_inv] is the representation invariant: the phase-aware
      invariant [rep_inv_phase] of the current controller phase. Defined
      after [rep_inv_phase] since it aliases it. *)
  Definition rep_inv (s : t) (N : Net ctx.A) : Prop := rep_inv_phase s N.

  (** [mem_phase_exclusive s] is **memory phase exclusivity**, stated on
      the current memory state (the throughout form): at most one memory
      port can be in flight in a phase. In [CtlPrepare] the joint drive
      holds the write port idle, so only a read may be in flight; in
      [CtlApply] the joint drive holds the read port idle, so only a
      write may be in flight; in every other phase the memory is not
      driven, so both ports are quiescent. It is derived from
      [rep_inv_phase] (not a top-level conjunct of it): the driving
      phases' entry quiescence propagates along their joint trajectories,
      and the other arms carry the current-state quiescence directly. *)
  Definition mem_phase_exclusive (s : t) : Prop :=
    match Ctrl.cu_ctl s with
    | CtlPrepare => MemClk.in_flight_write (Ctrl.cu_mem s) = false
    | CtlApply => MemClk.in_flight_read (Ctrl.cu_mem s) = false
    | _ => MemClk.in_flight_write (Ctrl.cu_mem s) = false /\
           MemClk.in_flight_read (Ctrl.cu_mem s) = false
    end.

  Lemma mem_phase_exclusive_of_rep_inv_phase (s : t) (N : Net ctx.A) :
    rep_inv_phase s N -> mem_phase_exclusive s.
  Proof.
    intros H. unfold rep_inv_phase in H. unfold mem_phase_exclusive.
    destruct (Ctrl.cu_ctl s) eqn:Hctl.
    - destruct H as [_ H]. do 7 (destruct H as [? H]). destruct H as [Hwr Hrd]. split; assumption.
    - destruct H as [_ H]. do 3 (destruct H as [? H]). do 10 (destruct H as [? H]). destruct H as [Hwr Hrd]. split; assumption.
    - destruct H as [_ H].
      destruct H as [p H]. destruct H as [ms0 H]. destruct H as [k H].
      destruct H as [Hpin [Hwr [Hrd _]]].
      assert (Hmem : Ctrl.cu_mem s = snd (Loader.joint_traj k (Loader.init p) ms0)).
      { rewrite <- Hpin. reflexivity. }
      rewrite Hmem.
      apply (Loader.joint_write_quiescent k (Loader.init p) ms0 Hwr).
    - destruct H as [_ H]. do 4 (destruct H as [? H]). do 5 (destruct H as [? H]).
      destruct H as [info H]. do 2 (destruct H as [? H]).
      destruct H as [pa1 H]. destruct H as [pa2 H]. do 2 (destruct H as [? H]).
      destruct H as [bases H]. destruct H as [p H]. do 9 (destruct H as [? H]).
      destruct H as [Hwr Hrd]. split; assumption.
    - destruct H as [_ H]. do 5 (destruct H as [? H]). do 11 (destruct H as [? H]). destruct H as [Hwr Hrd]. split; assumption.
    - destruct H as [_ H].
      destruct H as [d H]. destruct H as [ms0 H]. destruct H as [st0 H]. destruct H as [k H].
      destruct H as [Hpin [Hrd _]].
      assert (Hq : forall k', MemClk.in_flight_read ms0 = false ->
                  MemClk.in_flight_read (snd (Processor.joint_traj k' (Processor.init d st0) ms0)) = false).
      { induction k' as [| k' IH]; intros Hq0.
        - cbn. exact Hq0.
        - rewrite Processor.joint_traj_S.
          destruct (Processor.joint_traj k' (Processor.init d st0) ms0) as [s0 ms'] eqn:Etraj.
          unfold Processor.joint_step. simpl.
          apply (MemClk.idle_read_preserves_quiescence ms' (Processor.wr_req s0)).
          pose proof (IH Hq0) as HI. simpl in HI. exact HI. }
      assert (Hmem : Ctrl.cu_mem s = snd (Processor.joint_traj k (Processor.init d st0) ms0)).
      { rewrite <- Hpin. reflexivity. }
      rewrite Hmem. apply (Hq k Hrd).
    - destruct H as [_ H]. do 4 (destruct H as [? H]). do 12 (destruct H as [? H]). destruct H as [Hwr Hrd]. split; assumption.
    - destruct H as [_ H]. do 4 (destruct H as [? H]). do 12 (destruct H as [? H]). destruct H as [Hwr Hrd]. split; assumption.
    - destruct H as [_ H]. do 1 (destruct H as [? H]). do 10 (destruct H as [? H]). destruct H as [Hwr Hrd]. split; assumption.
  Qed.
End CoreDefs.

(** [CoreSig] is the **interface** of the shared core ([MakeCore]): the
    controller FSM ([Ctrl]) plus the opaque composite state ([t]) and its
    local aliases ([init] / [step] / [status] / [has_reducible_pair] /
    [completed_reduction] / [global_cycle_bound] / [rep_inv] /
    [well_configured]).

    The definition bodies are **not restated here**: they come from
    [Include]ing the single-source [CoreDefs] functor,
    so [Core.t] / [Core.step] / [Core.well_configured] / ... stay
    reducible for the sub-functors while the bodies are written once.
    Only the 21 law statements are declared, as [Parameter]s; the
    [MakeCore] implementation supplies them as [Lemma]s.

    **Why a module type.** The per-concern
    sub-functors ([MakeInfraGet] / [MakeInfraFree] / ...) must share a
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
  Include (CoreDefs clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align).

  (** [parts_reachable_step]: [parts_reachable] is preserved by one
      [step]. Exported through [CoreSig] (supplied by [MakeCore]) so
      consumers such as [CUHelpers.parts_reachable_iter] iterate it
      instead of re-proving the single-step fact. *)
  Parameter parts_reachable_step : forall (st : t),
    parts_reachable st -> parts_reachable (step st).

  (** [rep_inv_wf]: the leading [well_formed] conjunct of
      [rep_inv_phase], in every arm. Single-sourced here
      so sub-functors delegate to [Core.rep_inv_wf] instead of
      re-proving it; [MakeCore] supplies it as a [Lemma]. *)
  Parameter rep_inv_wf : forall (s : t) (N : Net ctx.A),
    rep_inv_phase s N -> well_formed ctx.A (sys_arity reducer_cfg.S) N.

  (** [cu_drive_preserves_ctl]: driving one cycle ([Ctrl.cu_drive]) does
      not change the controller phase. Single-sourced here so
      sub-functors delegate to [Core.cu_drive_preserves_ctl] instead of
      re-proving it; [MakeCore] supplies it as a [Lemma]. *)
  Parameter cu_drive_preserves_ctl : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = Ctrl.cu_ctl st.

  (** [step_ctl]: one [step] advances the controller phase to
      [Ctrl.ctl_next_phase] (the per-cycle transition drives the
      controller FSM). Single-sourced here so sub-functors delegate to
      [Core.step_ctl] instead of re-proving it; [MakeCore] supplies it
      as a [Lemma]. *)
  Parameter step_ctl : forall (s : t),
    Ctrl.cu_ctl (step s) = Ctrl.ctl_next_phase (Ctrl.cu_drive s).

  (** [wiring_stor] is the **wiring law** for the storage part: the storage
      projection of the trace equals the gated storage waveform, at every
      cycle. The other parts' wiring laws are analogous. *)
  Parameter wiring_stor : forall (s : t) (k : nat),
    Ctrl.cu_stor (cu_sig s k) = stor_sig s k.

  Parameter wiring_alloc : forall (s : t) (k : nat),
    Ctrl.cu_alloc (cu_sig s k) = alloc_sig s k.

  Parameter wiring_load : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlPrepare) ->
    (Ctrl.cu_load (cu_sig s k), Ctrl.cu_mem (cu_sig s k)) = load_sig s k.

  Parameter wiring_red : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlReduce) ->
    Ctrl.cu_red (cu_sig s k) = red_sig s k.

  Parameter wiring_proc : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlApply) ->
    (Ctrl.cu_proc (cu_sig s k), Ctrl.cu_mem (cu_sig s k)) = proc_sig s k.


  (** ** Per-phase [step] evaluation laws *)

  (** [step_get_eval] / [step_alloc_eval] / [step_free1_eval] /
      [step_free2_eval] / [step_save_eval]: the per-phase [step] evaluation
      laws — in each protocol phase, [step st] (= [Ctrl.cu_step st]) is the
      next-phase state if the phase's completion predicate holds, else the
      driven state ([step_save_eval] is unconditional: [CtlSave] always
      advances to [CtlIdle]). These isolate the per-phase [Ctrl.cu_step]
      branches so the joint wiring law proofs can [rewrite] with them
      robustly. *)
  Parameter step_get_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlGet ->
    step st =
      if Ctrl.ctl_get_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlPrepare Ctrl.PLNone
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.seed_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.

  Parameter step_alloc_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc ->
    step st =
      if Ctrl.ctl_alloc_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlReduce Ctrl.PLNone
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.seed_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.

  Parameter step_free1_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree1 ->
    step st =
      if Ctrl.ctl_free1_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlFree2 (Ctrl.cu_proto (Ctrl.cu_drive st))
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.

  Parameter step_free2_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree2 ->
    step st =
      if Ctrl.ctl_free2_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlSave
           (Ctrl.PLSave (Ctrl.init_save_proto (Ctrl.cu_drive st)))
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.

  Parameter step_save_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlSave ->
    step st =
      Ctrl.mkCuState CtlIdle Ctrl.PLNone
        (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
        (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
        (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st)).


  (**************************************************************************)
  (** ** Joint wiring laws *)

  (** [joint_wiring_get] / [joint_wiring_alloc] / [joint_wiring_free1] /
      [joint_wiring_free2] / [joint_wiring_save]: the **joint wiring
      laws** — the protocol × part trajectory over the composite trace
      [cu_sig]. While the controller stays in the phase (the [k <= n]
      premise), the protocol joint state + live part after [n] [step]s equal
      the corresponding [*_traj] trajectory. These complement the
      part-only wiring laws ([wiring_*]): the protocol component is
      irreducible content the part-only laws do not cover. *)
  Parameter joint_wiring_get : forall (s : t) (gst0 : Ctrl.PG.state) (n : nat),
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.cu_proto s = Ctrl.PLGet gst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlGet) ->
    let (gst, stor) := get_traj gst0 (Ctrl.cu_stor s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLGet gst /\
    Ctrl.cu_stor (cu_sig s n) = stor.

  Parameter joint_wiring_alloc : forall (s : t) (ast0 : Ctrl.PA.state) (n : nat),
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlAlloc) ->
    let (ast, alloc) := alloc_traj ast0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLAlloc ast /\
    Ctrl.cu_alloc (cu_sig s n) = alloc.

  Parameter joint_wiring_free1 : forall (s : t) (frst0 : Ctrl.PF.state) (n : nat),
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlFree1) ->
    let (frst, alloc) := free_traj frst0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLFree frst /\
    Ctrl.cu_alloc (cu_sig s n) = alloc.

  Parameter joint_wiring_free2 : forall (s : t) (frst0 : Ctrl.PF.state) (n : nat),
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlFree2) ->
    let (frst, alloc) := free_traj frst0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLFree frst /\
    Ctrl.cu_alloc (cu_sig s n) = alloc.

  Parameter joint_wiring_save : forall (s : t) (sst0 : Ctrl.PS.state) (n : nat),
    Ctrl.cu_ctl s = CtlSave ->
    Ctrl.cu_proto s = Ctrl.PLSave sst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlSave) ->
    let (sst, stor) := save_traj sst0 (Ctrl.cu_stor s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLSave sst /\
    Ctrl.cu_stor (cu_sig s n) = stor.


  (**************************************************************************)
  (** ** The all-true corollaries *)

  (** [en_load_drives_loader]: when the loader is enabled at cycle [k]
      ([en_load s k = true], i.e. the composite is in [CtlPrepare]/[PLNone] at
      [cu_sig s k]), the driven state's loader and memory are one
      [Loader.joint_step] ahead of the current loader/memory pair. The
      other parts' enables are analogous. *)
  Parameter en_load_drives_loader : forall (s : t) (k : nat),
    en_load s k = true ->
    (Ctrl.cu_load (Ctrl.cu_drive (cu_sig s k)),
     Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s k))) =
      Loader.joint_step (Ctrl.cu_load (cu_sig s k), Ctrl.cu_mem (cu_sig s k)).

  Parameter en_red_drives_reducer : forall (s : t) (k : nat),
    en_red s k = true ->
    Ctrl.cu_red (Ctrl.cu_drive (cu_sig s k)) =
      Reducer.step (Ctrl.cu_red (cu_sig s k)).

  Parameter en_proc_drives_processor : forall (s : t) (k : nat),
    en_proc s k = true ->
    (Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s k)),
     Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s k))) =
      Processor.joint_step (Ctrl.cu_proc (cu_sig s k), Ctrl.cu_mem (cu_sig s k)).


  (** [wiring_all_true_load]: if the loader is enabled at every cycle
      [j < n], the gated loader/memory waveform equals the [Loader.joint_traj]
      trajectory from the entry loader/memory pair — the ungated
      (all-true-enable) case of [wiring_load]. This, with [wiring_load],
      subsumes the former [prepare_bridge] (the [CtlPrepare]-stay
      part-trajectory law). The other parts' corollaries are analogous. *)
  Parameter wiring_all_true_load : forall (s : t) (n : nat),
    (forall j, j < n -> en_load s j = true) ->
    load_sig s n = Loader.joint_traj n (Ctrl.cu_load s) (Ctrl.cu_mem s).

  Parameter wiring_all_true_red : forall (s : t) (n : nat),
    (forall j, j < n -> en_red s j = true) ->
    red_sig s n = iter Reducer.step n (Ctrl.cu_red s).

  Parameter wiring_all_true_proc : forall (s : t) (n : nat),
    (forall j, j < n -> en_proc s j = true) ->
    proc_sig s n = Processor.joint_traj n (Ctrl.cu_proc s) (Ctrl.cu_mem s).
End CoreSig.

(**************************************************************************)
(** ** The wiring map *)

(** [Core] is the **datapath layer** of the connector — the single composition
    point together with [ComputeUnitProto] (the protocol layer). This section
    presents the datapath-layer wiring **top-to-bottom** so the composition
    reads as one unit; the protocol-layer wiring (the controller + the four
    protocol FSMs + the four [ChannelSig] instances) is presented symmetrically
    in [ComputeUnitProto].

    **Top — the [reg_en] enables.** The controller drives **exactly one**
    datapath part per cycle. The enable waveforms [en_stor] / [en_alloc] /
    [en_load] / [en_red] / [en_proc] select which part is ticked in each phase
    (a match on [cu_ctl (cu_sig s k)] / [cu_proto (cu_sig s k)], the phase of
    the composite trace at cycle [k]):
    - [en_stor] — [CtlGet] / [CtlSave] (the storage is driven);
    - [en_alloc] — [CtlAlloc] / [CtlFree1] / [CtlFree2] (the allocator is
      driven);
    - [en_load] — [CtlPrepare] (the loader is driven);
    - [en_red] — [CtlReduce] (the reducer is driven);
    - [en_proc] — [CtlApply] (the processor is driven).

    **Middle — the data-flow edges.** Each gated part waveform
    ([stor_sig] / [alloc_sig] / [load_sig] / [red_sig] / [proc_sig]) is a
    [Rtl.reg_en] register: initialized to the part at [s], enabled by the
    part's [en_*] waveform, and loaded with the part's **candidate**
    ([*_cand] = the part projection of [Ctrl.cu_drive (cu_sig s k)]) when
    enabled, else holding. The data-flow edge is: the controller's [cu_drive]
    computes the driven part's next state, and the corresponding [*_sig]
    waveform captures it (the other parts hold).

    **Bottom — the [wiring_*] laws.** The [wiring_stor] / [wiring_alloc] /
    [wiring_load] / [wiring_red] / [wiring_proc] laws state that the gated part
    waveform equals the part-step trajectory from the entry part state:
    [*_sig s n = iter <Part>.step n (cu_<part> s)] (when the part is enabled
    throughout [0, n]). The [wiring_all_true_*] corollaries give the ungated
    case (the part is enabled at every cycle [j < n]). These laws are the
    datapath-layer counterpart of the protocol-layer [progress_sig] laws
    (consumed by the global law).
*)


 Module MakeCore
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
     (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs)
     : CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor
       Rhs agent_size agent_tag align.
  Include (CoreDefs clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align).


  (**************************************************************************)
  (** ** Helper lemmas for the wiring laws *)

  (** [cu_drive_ctl]: the controller phase is unchanged by [Ctrl.cu_drive]
      (every [cu_drive] arm rebuilds the state with the same [cu_ctl]). *)
  Lemma cu_drive_ctl (st : t) : Ctrl.cu_ctl (Ctrl.cu_drive st) = Ctrl.cu_ctl st.
  Proof.
    unfold Ctrl.cu_drive.
    destruct (Ctrl.cu_ctl st) eqn:Hph; destruct (Ctrl.cu_proto st) eqn:Hpr;
      repeat (rewrite let_pair_eq); simpl; rewrite <- Hph; reflexivity.
  Qed.

  Lemma cu_drive_preserves_ctl (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = Ctrl.cu_ctl st.
  Proof.
    exact (cu_drive_ctl st).
  Qed.

  Lemma step_ctl (s : t) :
    Ctrl.cu_ctl (step s) = Ctrl.ctl_next_phase (Ctrl.cu_drive s).
  Proof.
    unfold step, Ctrl.cu_step, Ctrl.ctl_next_phase.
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


  (** [cu_step_stor]: the storage projection of [step st] equals the storage
      projection of [Ctrl.cu_drive st] (every [cu_step] branch carries the
      storage from the driven state). The other parts are analogous. *)
  Lemma cu_step_stor (st : t) :
    Ctrl.cu_stor (step st) = Ctrl.cu_stor (Ctrl.cu_drive st).
  Proof.
    unfold step, Ctrl.cu_step.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive st)) eqn:Hph;
      repeat (match goal with
             | |- context [if ?c then _ else _] => destruct c
             end);
      simpl; reflexivity.
  Qed.


  Lemma cu_step_alloc (st : t) :
    Ctrl.cu_alloc (step st) = Ctrl.cu_alloc (Ctrl.cu_drive st).
  Proof.
    unfold step, Ctrl.cu_step.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive st)) eqn:Hph;
      repeat (match goal with
             | |- context [if ?c then _ else _] => destruct c
             end);
      simpl; reflexivity.
  Qed.


  Lemma cu_step_rhs (st : t) :
    Ctrl.cu_rhs (step st) = Ctrl.cu_rhs (Ctrl.cu_drive st).
  Proof.
    unfold step, Ctrl.cu_step.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive st)) eqn:Hph;
      repeat (match goal with
             | |- context [if ?c then _ else _] => destruct c
             end);
      simpl; reflexivity.
  Qed.


  Lemma parts_reachable_step (st : t) :
    parts_reachable st -> parts_reachable (step st).
  Proof.
    intros H.
    unfold parts_reachable in H. destruct H as [Ha [Hs Hr]].
    unfold parts_reachable.
    rewrite cu_step_alloc, cu_step_stor, cu_step_rhs.
    destruct (Ctrl.cu_ctl st) eqn:Hph; destruct (Ctrl.cu_proto st) eqn:Hpr;
      unfold Ctrl.cu_drive; rewrite Hph, Hpr; simpl;
      repeat (rewrite let_pair_eq); simpl;
      repeat split; try assumption;
      try (apply Alloc.reachable_step; assumption);
      try (apply Stor.reachable_step; assumption);
      try (apply Rhs.reachable_step; assumption).
  Qed.


  Lemma cu_step_load_stay (st : t) :
    Ctrl.ctl_get_done (Ctrl.cu_drive st) = false ->
    Ctrl.cu_load (step st) = Ctrl.cu_load (Ctrl.cu_drive st).
  Proof.
    intro Hdone.
    unfold step, Ctrl.cu_step. cbv zeta.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive st)) eqn:Hph;
      destruct (Ctrl.ctl_get_done (Ctrl.cu_drive st)) eqn:Hd;
      try discriminate Hdone;
      repeat (match goal with
             | |- context [if ?c then _ else _] => destruct c
             end);
      simpl; reflexivity.
  Qed.


  Lemma cu_step_load_seed (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlGet ->
    Ctrl.ctl_get_done (Ctrl.cu_drive st) = true ->
    Ctrl.cu_load (step st) = Ctrl.seed_load (Ctrl.cu_drive st).
  Proof.
    intros Hph Hdone.
    unfold step. unfold Ctrl.cu_step. cbv zeta.
    rewrite Hph. rewrite Hdone. cbn. reflexivity.
  Qed.


  Lemma cu_step_red_stay (st : t) :
    Ctrl.ctl_alloc_done (Ctrl.cu_drive st) = false ->
    Ctrl.cu_red (step st) = Ctrl.cu_red (Ctrl.cu_drive st).
  Proof.
    intro Hdone.
    unfold step, Ctrl.cu_step. cbv zeta.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive st)) eqn:Hph;
      destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive st)) eqn:Hd;
      try discriminate Hdone;
      repeat (match goal with
             | |- context [if ?c then _ else _] => destruct c
             end);
      simpl; reflexivity.
  Qed.


  Lemma cu_step_red_seed (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc ->
    Ctrl.ctl_alloc_done (Ctrl.cu_drive st) = true ->
    Ctrl.cu_red (step st) = Ctrl.seed_red (Ctrl.cu_drive st).
  Proof.
    intros Hph Hdone.
    unfold step. unfold Ctrl.cu_step. cbv zeta.
    rewrite Hph. rewrite Hdone. cbn. reflexivity.
  Qed.


  Lemma cu_step_proc_stay (st : t) :
    Ctrl.ctl_reduce_done (Ctrl.cu_drive st) = false ->
    Ctrl.cu_proc (step st) = Ctrl.cu_proc (Ctrl.cu_drive st).
  Proof.
    intro Hdone.
    unfold step, Ctrl.cu_step. cbv zeta.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive st)) eqn:Hph;
      destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive st)) eqn:Hd;
      try discriminate Hdone;
      repeat (match goal with
             | |- context [if ?c then _ else _] => destruct c
             end);
      simpl; reflexivity.
  Qed.


  Lemma cu_step_proc_seed (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlReduce ->
    Ctrl.ctl_reduce_done (Ctrl.cu_drive st) = true ->
    Ctrl.cu_proc (step st) = Ctrl.seed_proc (Ctrl.cu_drive st).
  Proof.
    intros Hph Hdone.
    unfold step. unfold Ctrl.cu_step. cbv zeta.
    rewrite Hph. rewrite Hdone. cbn. reflexivity.
  Qed.


  (**************************************************************************)
  (** ** The relational lemmas (hrel) *)

  (** [hrel_stor]: the storage projection of the driven state at cycle [k]
      equals the candidate when the storage is enabled, else the storage at
      cycle [k] (the non-driving arms carry the storage unchanged). The other
      parts are analogous. *)
  Lemma hrel_stor (s : t) (k : nat) :
    Ctrl.cu_stor (Ctrl.cu_drive (iter step k s)) =
      if en_stor s k then stor_cand s k else Ctrl.cu_stor (iter step k s).
  Proof.
    set (st := iter step k s).
    unfold en_stor, stor_cand.
    change (Ctrl.cu_stor (Ctrl.cu_drive st) =
            if (match Ctrl.cu_ctl st, Ctrl.cu_proto st with
               | CtlGet, (Ctrl.PLGet _) => true
               | CtlSave, (Ctrl.PLSave _) => true
               | _, _ => false end)
            then Ctrl.cu_stor (Ctrl.cu_drive st) else Ctrl.cu_stor st).
    destruct (Ctrl.cu_ctl st) eqn:Hph; destruct (Ctrl.cu_proto st) eqn:Hpr;
      simpl; unfold Ctrl.cu_drive; rewrite Hph, Hpr; simpl;
      repeat (rewrite let_pair_eq); simpl; reflexivity.
  Qed.


  Lemma hrel_alloc (s : t) (k : nat) :
    Ctrl.cu_alloc (Ctrl.cu_drive (iter step k s)) =
      if en_alloc s k then alloc_cand s k else Ctrl.cu_alloc (iter step k s).
  Proof.
    set (st := iter step k s).
    unfold en_alloc, alloc_cand.
    change (Ctrl.cu_alloc (Ctrl.cu_drive st) =
            if (match Ctrl.cu_ctl st, Ctrl.cu_proto st with
               | CtlAlloc, (Ctrl.PLAlloc _) => true
               | CtlFree1, (Ctrl.PLFree _) => true
               | CtlFree2, (Ctrl.PLFree _) => true
               | _, _ => false end)
            then Ctrl.cu_alloc (Ctrl.cu_drive st) else Ctrl.cu_alloc st).
    destruct (Ctrl.cu_ctl st) eqn:Hph; destruct (Ctrl.cu_proto st) eqn:Hpr;
      simpl; unfold Ctrl.cu_drive; rewrite Hph, Hpr; simpl;
      repeat (rewrite let_pair_eq); simpl; reflexivity.
  Qed.


  (** [hrel_load_prepare]: the loader/memory-pair relational law, under
      [CtlPrepare] stay. The pair form is only valid under stay: in
      [CtlApply] the memory steps with the processor, so the pair is not
      carried there. Under [CtlPrepare], [PLNone] enables the joint drive
      and any other protocol leaves the state unchanged. *)
  Lemma hrel_load_prepare (s : t) (k : nat) :
    Ctrl.cu_ctl (iter step k s) = CtlPrepare ->
    (Ctrl.cu_load (Ctrl.cu_drive (iter step k s)),
     Ctrl.cu_mem (Ctrl.cu_drive (iter step k s))) =
      if en_load s k then load_cand s k else (Ctrl.cu_load (iter step k s), Ctrl.cu_mem (iter step k s)).
  Proof.
    intro Hprep. set (st := iter step k s) in *.
    unfold en_load, load_cand.
    change ((Ctrl.cu_load (Ctrl.cu_drive st), Ctrl.cu_mem (Ctrl.cu_drive st)) =
            if (match Ctrl.cu_ctl st, Ctrl.cu_proto st with
               | CtlPrepare, Ctrl.PLNone => true
               | _, _ => false end)
            then (Ctrl.cu_load (Ctrl.cu_drive st), Ctrl.cu_mem (Ctrl.cu_drive st)) else (Ctrl.cu_load st, Ctrl.cu_mem st)).
    rewrite Hprep.
    destruct (Ctrl.cu_proto st) eqn:Hpr;
      simpl; unfold Ctrl.cu_drive; rewrite Hprep, Hpr; simpl;
      repeat (rewrite let_pair_eq); simpl; reflexivity.
  Qed.


  Lemma hrel_red (s : t) (k : nat) :
    Ctrl.cu_red (Ctrl.cu_drive (iter step k s)) =
      if en_red s k then red_cand s k else Ctrl.cu_red (iter step k s).
  Proof.
    set (st := iter step k s).
    unfold en_red, red_cand.
    change (Ctrl.cu_red (Ctrl.cu_drive st) =
            if (match Ctrl.cu_ctl st, Ctrl.cu_proto st with
               | CtlReduce, Ctrl.PLNone => true
               | _, _ => false end)
            then Ctrl.cu_red (Ctrl.cu_drive st) else Ctrl.cu_red st).
    destruct (Ctrl.cu_ctl st) eqn:Hph; destruct (Ctrl.cu_proto st) eqn:Hpr;
      simpl; unfold Ctrl.cu_drive; rewrite Hph, Hpr; simpl;
      repeat (rewrite let_pair_eq); simpl; reflexivity.
  Qed.


  (** [hrel_proc_apply]: the processor/memory-pair relational law, under
      [CtlApply] stay. The pair form is only valid under stay: in
      [CtlPrepare] the memory now steps with the loader, so the pair is
      not carried there. Under [CtlApply], [PLNone] enables the joint
      drive and any other protocol leaves the state unchanged. *)
  Lemma hrel_proc_apply (s : t) (k : nat) :
    Ctrl.cu_ctl (iter step k s) = CtlApply ->
    (Ctrl.cu_proc (Ctrl.cu_drive (iter step k s)),
     Ctrl.cu_mem (Ctrl.cu_drive (iter step k s))) =
      if en_proc s k then proc_cand s k else (Ctrl.cu_proc (iter step k s), Ctrl.cu_mem (iter step k s)).
  Proof.
    intro Happ. set (st := iter step k s) in *.
    unfold en_proc, proc_cand.
    change ((Ctrl.cu_proc (Ctrl.cu_drive st), Ctrl.cu_mem (Ctrl.cu_drive st)) =
            if (match Ctrl.cu_ctl st, Ctrl.cu_proto st with
               | CtlApply, Ctrl.PLNone => true
               | _, _ => false end)
            then (Ctrl.cu_proc (Ctrl.cu_drive st), Ctrl.cu_mem (Ctrl.cu_drive st)) else (Ctrl.cu_proc st, Ctrl.cu_mem st)).
    rewrite Happ.
    destruct (Ctrl.cu_proto st) eqn:Hpr;
      simpl; unfold Ctrl.cu_drive; rewrite Happ, Hpr; simpl;
      repeat (rewrite let_pair_eq); simpl; reflexivity.
  Qed.


  (**************************************************************************)
  (** ** The generic wiring lemma *)

  (** [wiring_generic]: the generic [reg_en] wiring law — the projection of
      the [iter] trace equals the [reg_en] register, given the per-step
      projection law ([Hpf], only needed for indices below [k]) and the
      relational law ([Hrel]). The bounded [Hpf] form lets seeded parts
      ([load] / [red] / [proc]) use the phase-stay premise: their per-step
      carry holds on the trace prefix that stays in the part's own phase,
      even though the seeding transition into that phase does not carry. *)
  Lemma wiring_generic (A : Type) (p : t -> A) (s : t)
      (en : nat -> bool) (cand : nat -> A)
      (Hrel : forall k, p (Ctrl.cu_drive (iter step k s)) =
                     if en k then cand k else p (iter step k s)) :
    forall k, (forall j, j < k ->
               p (step (iter step j s)) = p (Ctrl.cu_drive (iter step j s))) ->
              p (iter step k s) = Rtl.reg_en (p s) en cand k.
  Proof.
    intros k. induction k as [|k IH].
    - intros _. symmetry. apply Rtl.reg_en_0.
    - intros Hpf.
      assert (Hk : p (iter step k s) = Rtl.reg_en (p s) en cand k).
      { apply IH. intros j Hj. apply Hpf. lia. }
      rewrite Rtl.reg_en_spec.
      rewrite <- Hk.
      rewrite (iter_step _ step k s).
      rewrite (Hpf k (Nat.lt_succ_diag_r k)).
      exact (Hrel k).
  Qed.

  (** [wiring_generic_bounded]: the [reg_en] wiring law with both the
      relational law and the per-step carry law bounded by a stay
      predicate [P]: they are only needed at indices [<= k], where the
      trace stays in the part's phase. This is what the shared-memory
      pair projections need: the (loader, memory) pair is carried only
      under [CtlPrepare] stay and the (processor, memory) pair only
      under [CtlApply] stay, since [cu_mem] steps in both phases. *)
  Lemma wiring_generic_bounded (A : Type) (p : t -> A) (s : t)
      (en : nat -> bool) (cand : nat -> A) (P : nat -> Prop)
      (Hrel : forall k, P k -> p (Ctrl.cu_drive (iter step k s)) =
                      if en k then cand k else p (iter step k s))
      (Hpf : forall j, P j -> p (step (iter step j s)) =
                      p (Ctrl.cu_drive (iter step j s))) :
    forall k, (forall j, j <= k -> P j) ->
              p (iter step k s) = Rtl.reg_en (p s) en cand k.
  Proof.
    intros k. induction k as [|k IH].
    - intros _. symmetry. apply Rtl.reg_en_0.
    - intros Hstay.
      assert (Hpk : P k) by (apply Hstay; lia).
      assert (Hk : p (iter step k s) = Rtl.reg_en (p s) en cand k).
      { apply IH. intros j Hj. apply Hstay. lia. }
      rewrite Rtl.reg_en_spec.
      rewrite <- Hk.
      rewrite (iter_step _ step k s).
      rewrite (Hpf k Hpk).
      exact (Hrel k Hpk).
  Qed.


  (**************************************************************************)
  (** ** The wiring laws *)

  Lemma wiring_stor : forall (s : t) (k : nat),
    Ctrl.cu_stor (cu_sig s k) = stor_sig s k.
  Proof.
    intros s k.
    unfold cu_sig, stor_sig.
    change (Ctrl.cu_stor (iter step k s) =
            Rtl.reg_en (Ctrl.cu_stor s) (en_stor s) (stor_cand s) k).
    apply (wiring_generic _ (fun st => Ctrl.cu_stor st) s (en_stor s) (stor_cand s)
               (fun k0 => hrel_stor s k0) k).
    intros j _. apply cu_step_stor.
  Qed.


  Lemma wiring_alloc : forall (s : t) (k : nat),
    Ctrl.cu_alloc (cu_sig s k) = alloc_sig s k.
  Proof.
    intros s k.
    unfold cu_sig, alloc_sig.
    change (Ctrl.cu_alloc (iter step k s) =
            Rtl.reg_en (Ctrl.cu_alloc s) (en_alloc s) (alloc_cand s) k).
    apply (wiring_generic _ (fun st => Ctrl.cu_alloc st) s (en_alloc s) (alloc_cand s)
               (fun k0 => hrel_alloc s k0) k).
    intros j _. apply cu_step_alloc.
  Qed.


  Lemma wiring_load : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlPrepare) ->
    (Ctrl.cu_load (cu_sig s k), Ctrl.cu_mem (cu_sig s k)) = load_sig s k.
  Proof.
    intros s k Hstay.
    unfold cu_sig, load_sig.
    change ((Ctrl.cu_load (iter step k s), Ctrl.cu_mem (iter step k s)) =
            Rtl.reg_en (Ctrl.cu_load s, Ctrl.cu_mem s) (en_load s) (load_cand s) k).
    refine (wiring_generic_bounded _ (fun st => (Ctrl.cu_load st, Ctrl.cu_mem st)) s (en_load s) (load_cand s)
               (fun j => Ctrl.cu_ctl (iter step j s) = CtlPrepare)
               (fun k0 => hrel_load_prepare s k0) _ k Hstay).
    intros j Hj.
    set (st := iter step j s) in *.
    assert (Hctl : Ctrl.cu_ctl st = CtlPrepare) by exact Hj.
    unfold step, Ctrl.cu_step. cbv zeta.
    rewrite (cu_drive_ctl st). rewrite Hctl.
    destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive st));
      simpl; reflexivity.
  Qed.


  Lemma wiring_red : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlReduce) ->
    Ctrl.cu_red (cu_sig s k) = red_sig s k.
  Proof.
    intros s k Hstay.
    unfold cu_sig, red_sig.
    change (Ctrl.cu_red (iter step k s) =
            Rtl.reg_en (Ctrl.cu_red s) (en_red s) (red_cand s) k).
    apply (wiring_generic _ (fun st => Ctrl.cu_red st) s (en_red s) (red_cand s)
               (fun k0 => hrel_red s k0) k).
    intros j Hj.
    set (st := iter step j s).
    assert (Hctl : Ctrl.cu_ctl st = CtlReduce) by (apply Hstay; lia).
    unfold step, Ctrl.cu_step. cbv zeta.
    rewrite (cu_drive_ctl st). rewrite Hctl.
    destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive st));
      simpl; reflexivity.
  Qed.


  Lemma wiring_proc : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlApply) ->
    (Ctrl.cu_proc (cu_sig s k), Ctrl.cu_mem (cu_sig s k)) = proc_sig s k.
  Proof.
    intros s k Hstay.
    unfold cu_sig, proc_sig.
    change ((Ctrl.cu_proc (iter step k s), Ctrl.cu_mem (iter step k s)) =
            Rtl.reg_en (Ctrl.cu_proc s, Ctrl.cu_mem s) (en_proc s) (proc_cand s) k).
    refine (wiring_generic_bounded _ (fun st => (Ctrl.cu_proc st, Ctrl.cu_mem st)) s (en_proc s) (proc_cand s)
               (fun j => Ctrl.cu_ctl (iter step j s) = CtlApply)
               (fun k0 => hrel_proc_apply s k0) _ k Hstay).
    intros j Hj.
    set (st := iter step j s) in *.
    assert (Hctl : Ctrl.cu_ctl st = CtlApply) by exact Hj.
    unfold step, Ctrl.cu_step. cbv zeta.
    rewrite (cu_drive_ctl st). rewrite Hctl.
    destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive st));
      simpl; reflexivity.
  Qed.


  Lemma rep_inv_wf (s : t) (N : Net ctx.A) :
    rep_inv_phase s N -> well_formed ctx.A (sys_arity reducer_cfg.S) N.
  Proof.
    unfold rep_inv_phase. intros [H _]. exact H.
  Qed.


  (** ** Per-phase [step] evaluation laws *)

  (** [step_get_eval]: in [CtlGet], [step st] (= [Ctrl.cu_step st]) is the
      [CtlPrepare] state if the get is done, else the driven state. This is
      the [CtlGet] branch of [Ctrl.cu_step], isolated as a lemma so the
      joint wiring law proof can [rewrite] with it robustly (the
      [step]/[cu_step] unfolding + let-zeta in the goal is fragile). *)
  Lemma step_get_eval (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlGet ->
    step st =
      if Ctrl.ctl_get_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlPrepare Ctrl.PLNone
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.seed_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Proof.
    intro Hph.
    unfold step.
    unfold Ctrl.cu_step.
    cbv zeta.
    rewrite Hph.
    cbn.
    reflexivity.
  Qed.


  (** [step_alloc_eval]: in [CtlAlloc], [step st] (= [Ctrl.cu_step st]) is
      the [CtlReduce] state (the protocol-local state reset to [PLNone]) if
      the alloc protocol is done ([ctl_alloc_done], i.e. the alloc requester
      aux is [AllocDone]), else the driven state. This is the [CtlAlloc]
      branch of [Ctrl.cu_step], isolated as a lemma so the joint wiring law
      proof can [rewrite] with it robustly. *)
  Lemma step_alloc_eval (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc ->
    step st =
      if Ctrl.ctl_alloc_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlReduce Ctrl.PLNone
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.seed_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Proof.
    intro Hph.
    unfold step.
    unfold Ctrl.cu_step.
    cbv zeta.
    rewrite Hph.
    cbn.
    reflexivity.
  Qed.


  (** [step_free1_eval]: in [CtlFree1], [step st] (= [Ctrl.cu_step st]) is
      the [CtlFree2] state (the joint state carried) if the first free
      protocol is done, else the driven state. This is the [CtlFree1]
      branch of [Ctrl.cu_step], isolated as a lemma so the joint wiring law
      proof can [rewrite] with it robustly. *)
  Lemma step_free1_eval (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree1 ->
    step st =
      if Ctrl.ctl_free1_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlFree2 (Ctrl.cu_proto (Ctrl.cu_drive st))
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Proof.
    intro Hph.
    unfold step.
    unfold Ctrl.cu_step.
    cbv zeta.
    rewrite Hph.
    cbn.
    reflexivity.
  Qed.


  (** [step_free2_eval]: in [CtlFree2], [step st] (= [Ctrl.cu_step st]) is
      the [CtlSave] state (the save protocol freshly initialized) if the
      second free protocol is done, else the driven state. This is the
      [CtlFree2] branch of [Ctrl.cu_step], isolated as a lemma so the joint
      wiring law proof can [rewrite] with it robustly. *)
  Lemma step_free2_eval (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree2 ->
    step st =
      if Ctrl.ctl_free2_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlSave
           (Ctrl.PLSave (Ctrl.init_save_proto (Ctrl.cu_drive st)))
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Proof.
    intro Hph.
    unfold step.
    unfold Ctrl.cu_step.
    cbv zeta.
    rewrite Hph.
    cbn.
    reflexivity.
  Qed.


  (** [step_save_eval]: in [CtlSave], [step st] (= [Ctrl.cu_step st]) is
      **always** the [CtlIdle] state (the save transaction completes
      unconditionally — the [CtlSave → CtlIdle] transition has no completion
      predicate), so the controller never stays in [CtlSave] for a full
      step. This is the [CtlSave] branch of [Ctrl.cu_step], isolated as a
      lemma so the joint wiring law proof can [rewrite] with it robustly. *)
  Lemma step_save_eval (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlSave ->
    step st =
      Ctrl.mkCuState CtlIdle Ctrl.PLNone
        (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
        (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
        (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st)).
  Proof.
    intro Hph.
    unfold step.
    unfold Ctrl.cu_step.
    cbv zeta.
    rewrite Hph.
    cbn.
    reflexivity.
  Qed.


  (**************************************************************************)
  (** ** Joint wiring laws *)

  (** [joint_wiring_generic]: the scheme behind the five [joint_wiring_*]
      laws. Abstracting over the phase, the protocol constructor, the live
      part projection, the trajectory, its one-step [pstep]/[rstep]
      recurrence, the completion predicate, and the [cu_drive]/[step]
      behaviour in the phase, one induction proves that while the
      controller stays in the phase, the composite trace follows the
      trajectory. The five instances supply only the phase-specific
      facts ([Hdrive_ctl], [Hnext], [Hstep_false], [Htraj0],
      [Htraj], [Hdrive_step]); their statements are unchanged. *)
  Lemma joint_wiring_generic {J P R : Type}
      (phase next_phase : ctl_phase)
      (mkproto : J -> Ctrl.proto_local)
      (proj : t -> P)
      (traj : J -> P -> nat -> J * P)
      (pstep : J -> P -> J * R)
      (rstep : P -> R -> P)
      (done : t -> bool)
      (Hne : next_phase <> phase)
      (Hdrive_ctl : forall (st : t) (j : J),
          Ctrl.cu_ctl st = phase -> Ctrl.cu_proto st = mkproto j ->
          Ctrl.cu_ctl (Ctrl.cu_drive st) = phase)
      (Hnext : forall (st : t),
          Ctrl.cu_ctl (Ctrl.cu_drive st) = phase ->
          done (Ctrl.cu_drive st) = true ->
          Ctrl.cu_ctl (step st) = next_phase)
      (Hstep_false : forall (st : t),
          Ctrl.cu_ctl (Ctrl.cu_drive st) = phase ->
          done (Ctrl.cu_drive st) = false ->
          step st = Ctrl.cu_drive st)
      (Htraj0 : forall (j0 : J) (p0 : P), traj j0 p0 0 = (j0, p0))
      (Htraj : forall (j0 : J) (p0 : P) (n : nat),
          traj j0 p0 (S n) =
            let (j, p) := traj j0 p0 n in
            let (j', resp) := pstep j p in
            (j', rstep p resp))
      (Hdrive_step : forall (st : t) (j : J) (p : P),
          Ctrl.cu_ctl st = phase ->
          Ctrl.cu_proto st = mkproto j ->
          proj st = p ->
          Ctrl.cu_proto (Ctrl.cu_drive st) = mkproto (fst (pstep j p)) /\
          proj (Ctrl.cu_drive st) = rstep p (snd (pstep j p))) :
    forall (s : t) (j0 : J) (n : nat),
      Ctrl.cu_ctl s = phase ->
      Ctrl.cu_proto s = mkproto j0 ->
      (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = phase) ->
      let (j, p) := traj j0 (proj s) n in
      Ctrl.cu_proto (cu_sig s n) = mkproto j /\
      proj (cu_sig s n) = p.
  Proof.
    intros s j0 n Hctl Hproto Hstay.
    change (cu_sig s n) with (iter step n s).
    induction n as [| n' IH].
    - rewrite (Htraj0 j0 (proj s)).
      repeat (rewrite let_pair_eq).
      split.
      + exact Hproto.
      + reflexivity.
    - assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = phase).
      { intros k Hk.
        pose proof (Hstay k) as Hk'.
        refine (Hk' _).
        lia. }
      pose proof (IH Hstay') as HIH.
      assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = phase).
      { exact (Hstay n' (Nat.le_succ_diag_r n')). }
      destruct (traj j0 (proj s) n') as [j p] eqn:Etraj.
      repeat (rewrite let_pair_eq in HIH).
      cbn in HIH.
      destruct HIH as [Hproto' Hproj'].
      assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = phase).
      { apply (Hdrive_ctl _ j); assumption. }
      rewrite (iter_step _ step n' s).
      destruct (done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
      + exfalso.
        assert (HstayS : Ctrl.cu_ctl (step (iter step n' s)) = phase).
        { pose proof (Hstay (S n') (Nat.le_refl (S n'))) as H.
          change (cu_sig s (S n')) with (iter step (S n') s) in H.
          rewrite (iter_step _ step n' s) in H.
          exact H. }
        rewrite (Hnext _ Hph Hdone) in HstayS.
        apply Hne. exact HstayS.
      + rewrite (Hstep_false _ Hph Hdone).
        pose proof (Hdrive_step _ j p Hctl' Hproto' Hproj') as [Hproto'' Hproj''].
        rewrite (Htraj j0 (proj s) n').
        rewrite Etraj.
        repeat (rewrite let_pair_eq).
        destruct (pstep j p) as [j' resp] eqn:Eps.
        cbn in Hproto'', Hproj''.
        cbn.
        split; assumption.
  Qed.

  (** [joint_wiring_get]: the **Get-phase joint wiring law**. While the
      controller stays in [CtlGet] (the [k <= n] premise), the composite
      machine's protocol joint state + storage after [n] [step]s (the
      [cu_sig s n] trace) equal the [get_traj] trajectory from the entry
      joint state [gst0] and entry storage [cu_stor s].
      **Why it holds.** In [CtlGet], [cu_drive] applies exactly one
      [PG.pstep] (to the joint state) + one [Stor.step _ _ None] (=
      [PG.Rp.step]) to the storage — the same recurrence [get_traj] iterates.
      The [k <= n] premise ensures [cu_step] never advances out of [CtlGet]
      (so [cu_step s' = cu_drive s'], the driven state, at every step).
      This is the model for the other joint wiring laws. *)
  Lemma joint_wiring_get (s : t) (gst0 : Ctrl.PG.state) (n : nat) :
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.cu_proto s = Ctrl.PLGet gst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlGet) ->
    let (gst, stor) := get_traj gst0 (Ctrl.cu_stor s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLGet gst /\
    Ctrl.cu_stor (cu_sig s n) = stor.
  Proof.
    apply (joint_wiring_generic CtlGet CtlPrepare Ctrl.PLGet
            (fun st => Ctrl.cu_stor st) get_traj Ctrl.PG.pstep
            (fun (p : Stor.t) (resp : option unit) => Ctrl.PG.Rp.step p resp)
            Ctrl.ctl_get_done).
  - discriminate.
  - intros st j Hctl Hproto.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto. cbn.
      repeat (rewrite let_pair_eq). cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_get_eval st Hph). rewrite Hdone. cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_get_eval st Hph). rewrite Hdone. reflexivity.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros st j p Hctl Hproto Hproj.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto, Hproj. cbn.
      repeat (rewrite let_pair_eq). cbn. split. reflexivity.
      unfold Ctrl.PG.Rp.step. cbn. reflexivity.
  Qed.


  (** [joint_wiring_alloc]: the **Alloc-phase joint wiring law**. While the
      controller stays in [CtlAlloc] (the [k <= n] premise), the composite
      machine's protocol joint state + allocator after [n] [step]s (the
      [cu_sig s n] trace) equal the [alloc_traj] trajectory from the entry
      joint state [ast0] and entry allocator [cu_alloc s].
      **Why it holds.** In [CtlAlloc], [cu_drive] applies exactly one
      [PA.pstep] (to the joint state) + one [Alloc.step _ _ None] (=
      [PA.Rp.step]) to the allocator — the same recurrence [alloc_traj]
      iterates. The [k <= n] premise ensures [cu_step] never advances out of
      [CtlAlloc] (so [cu_step s' = cu_drive s'], the driven state, at every
      step). Mirrors [joint_wiring_get] for the [CtlAlloc] phase. *)
  Lemma joint_wiring_alloc (s : t) (ast0 : Ctrl.PA.state) (n : nat) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlAlloc) ->
    let (ast, alloc) := alloc_traj ast0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLAlloc ast /\
    Ctrl.cu_alloc (cu_sig s n) = alloc.
  Proof.
    apply (joint_wiring_generic CtlAlloc CtlReduce Ctrl.PLAlloc
            (fun st => Ctrl.cu_alloc st) alloc_traj Ctrl.PA.pstep
            (fun (p : Alloc.t) (resp : option nat) => Ctrl.PA.Rp.step p resp)
            Ctrl.ctl_alloc_done).
  - discriminate.
  - intros st j Hctl Hproto.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto. cbn.
      repeat (rewrite let_pair_eq). cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_alloc_eval st Hph). rewrite Hdone. cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_alloc_eval st Hph). rewrite Hdone. reflexivity.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros st j p Hctl Hproto Hproj.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto, Hproj. cbn.
      repeat (rewrite let_pair_eq). cbn. split. reflexivity.
      unfold Ctrl.PA.Rp.step. cbn. reflexivity.
  Qed.


  (** [joint_wiring_free1]: the **Free1-phase joint wiring law**. While the
      controller stays in [CtlFree1] (the [k <= n] premise), the composite
      machine's protocol joint state + allocator after [n] [step]s (the
      [cu_sig s n] trace) equal the [free_traj] trajectory from the entry
      joint state [frst0] and entry allocator [cu_alloc s].
      **Why it holds.** In [CtlFree1], [cu_drive] applies exactly one
      [PF.pstep] (to the joint state) + one [Alloc.step _ None _] (=
      [PF.Rp.step]) to the allocator — the same recurrence [free_traj]
      iterates. The [k <= n] premise ensures [cu_step] never advances out of
      [CtlFree1] (so [cu_step s' = cu_drive s'], the driven state, at every
      step). Mirrors [joint_wiring_get] for the [CtlFree1] phase. *)
  Lemma joint_wiring_free1 (s : t) (frst0 : Ctrl.PF.state) (n : nat) :
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlFree1) ->
    let (frst, alloc) := free_traj frst0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLFree frst /\
    Ctrl.cu_alloc (cu_sig s n) = alloc.
  Proof.
    apply (joint_wiring_generic CtlFree1 CtlFree2 Ctrl.PLFree
            (fun st => Ctrl.cu_alloc st) free_traj Ctrl.PF.pstep
            (fun (p : Alloc.t) (resp : option (nat * nat)) => Ctrl.PF.Rp.step p resp)
            Ctrl.ctl_free1_done).
  - discriminate.
  - intros st j Hctl Hproto.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto. cbn.
      repeat (rewrite let_pair_eq). cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_free1_eval st Hph). rewrite Hdone. cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_free1_eval st Hph). rewrite Hdone. reflexivity.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros st j p Hctl Hproto Hproj.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto, Hproj. cbn.
      repeat (rewrite let_pair_eq). cbn. split. reflexivity.
      unfold Ctrl.PF.Rp.step. cbn. reflexivity.
  Qed.


  (** [joint_wiring_free2]: the **Free2-phase joint wiring law**. While the
      controller stays in [CtlFree2] (the [k <= n] premise), the composite
      machine's protocol joint state + allocator after [n] [step]s (the
      [cu_sig s n] trace) equal the [free_traj] trajectory from the entry
      joint state [frst0] and entry allocator [cu_alloc s].
      **Why it holds.** In [CtlFree2], [cu_drive] applies exactly one
      [PF.pstep] (to the joint state) + one [Alloc.step _ None _] (=
      [PF.Rp.step]) to the allocator — the same recurrence [free_traj]
      iterates. The [k <= n] premise ensures [cu_step] never advances out of
      [CtlFree2] (so [cu_step s' = cu_drive s'], the driven state, at every
      step). Mirrors [joint_wiring_get] for the [CtlFree2] phase. *)
  Lemma joint_wiring_free2 (s : t) (frst0 : Ctrl.PF.state) (n : nat) :
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlFree2) ->
    let (frst, alloc) := free_traj frst0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLFree frst /\
    Ctrl.cu_alloc (cu_sig s n) = alloc.
  Proof.
    apply (joint_wiring_generic CtlFree2 CtlSave Ctrl.PLFree
            (fun st => Ctrl.cu_alloc st) free_traj Ctrl.PF.pstep
            (fun (p : Alloc.t) (resp : option (nat * nat)) => Ctrl.PF.Rp.step p resp)
            Ctrl.ctl_free2_done).
  - discriminate.
  - intros st j Hctl Hproto.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto. cbn.
      repeat (rewrite let_pair_eq). cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_free2_eval st Hph). rewrite Hdone. cbn. reflexivity.
  - intros st Hph Hdone.
      rewrite (step_free2_eval st Hph). rewrite Hdone. reflexivity.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros st j p Hctl Hproto Hproj.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto, Hproj. cbn.
      repeat (rewrite let_pair_eq). cbn. split. reflexivity.
      unfold Ctrl.PF.Rp.step. cbn. reflexivity.
  Qed.


  (** [joint_wiring_save]: the **Save-phase joint wiring law**. While the
      controller stays in [CtlSave] (the [k <= n] premise), the composite
      machine's protocol joint state + storage after [n] [step]s (the
      [cu_sig s n] trace) equal the [save_traj] trajectory from the entry
      joint state [sst0] and entry storage [cu_stor s].
      **Why it holds.** In [CtlSave], [cu_drive] applies exactly one
      [PS.pstep] (to the joint state) + one [Stor.step _ None _] (=
      [PS.Rp.step]) to the storage — the same recurrence [save_traj]
      iterates. The [k <= n] premise ensures [cu_step] never advances out of
      [CtlSave] (so [cu_step s' = cu_drive s'], the driven state, at every
      step). Mirrors [joint_wiring_get] for the [CtlSave] phase.
      **Note.** Unlike the other protocol phases, [cu_step] in [CtlSave]
      advances to [CtlIdle] **unconditionally** (the save transaction
      completes with no completion predicate), so the [k <= n] premise is
      satisfiable only for [n = 0]: the [S n'] case of the proof is a direct
      contradiction with [Hstay (S n')]. *)
  Lemma joint_wiring_save (s : t) (sst0 : Ctrl.PS.state) (n : nat) :
    Ctrl.cu_ctl s = CtlSave ->
    Ctrl.cu_proto s = Ctrl.PLSave sst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (cu_sig s k) = CtlSave) ->
    let (sst, stor) := save_traj sst0 (Ctrl.cu_stor s) n in
    Ctrl.cu_proto (cu_sig s n) = Ctrl.PLSave sst /\
    Ctrl.cu_stor (cu_sig s n) = stor.
  Proof.
    apply (joint_wiring_generic CtlSave CtlIdle Ctrl.PLSave
            (fun st => Ctrl.cu_stor st) save_traj Ctrl.PS.pstep
            (fun (p : Stor.t) (resp : option (nat * nat)) => Ctrl.PS.Rp.step p resp)
            (fun _ => true)).
  - discriminate.
  - intros st j Hctl Hproto.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto. cbn.
      repeat (rewrite let_pair_eq). cbn. reflexivity.
  - intros st Hph _.
      rewrite (step_save_eval st Hph). cbn. reflexivity.
  - intros st _ Hdone. discriminate Hdone.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros st j p Hctl Hproto Hproj.
      unfold Ctrl.cu_drive. cbn. rewrite Hctl, Hproto, Hproj. cbn.
      repeat (rewrite let_pair_eq). cbn. split. reflexivity.
      unfold Ctrl.PS.Rp.step. cbn. reflexivity.
  Qed.


  (**************************************************************************)
  (** ** The all-true corollaries *)

  (** [en_load_drives_loader]: the [CtlPrepare]/[PLNone] arm of [Ctrl.cu_drive]
      steps the loader and memory jointly, so when the loader is enabled at
      cycle [k] the driven loader/memory pair is one [Loader.joint_step]
      ahead. Proved by unfolding the enable (which pins the phase + proto to
      the driving arm) and the [cu_drive] match. The other parts' enables are
      analogous. *)
  Lemma en_load_drives_loader (s : t) (k : nat) :
    en_load s k = true ->
    (Ctrl.cu_load (Ctrl.cu_drive (cu_sig s k)),
     Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s k))) =
      Loader.joint_step (Ctrl.cu_load (cu_sig s k), Ctrl.cu_mem (cu_sig s k)).
  Proof.
    intro Hen.
    unfold en_load in Hen.
    destruct (Ctrl.cu_ctl (cu_sig s k)) eqn:Hph;
      destruct (Ctrl.cu_proto (cu_sig s k)) eqn:Hpr;
      cbn in Hen; try discriminate Hen;
      unfold Ctrl.cu_drive; rewrite Hph, Hpr; cbn; reflexivity.
  Qed.


  Lemma en_red_drives_reducer (s : t) (k : nat) :
    en_red s k = true ->
    Ctrl.cu_red (Ctrl.cu_drive (cu_sig s k)) =
      Reducer.step (Ctrl.cu_red (cu_sig s k)).
  Proof.
    intro Hen.
    unfold en_red in Hen.
    destruct (Ctrl.cu_ctl (cu_sig s k)) eqn:Hph;
      destruct (Ctrl.cu_proto (cu_sig s k)) eqn:Hpr;
      cbn in Hen; try discriminate Hen;
      unfold Ctrl.cu_drive; rewrite Hph, Hpr; cbn; reflexivity.
  Qed.


  Lemma en_proc_drives_processor (s : t) (k : nat) :
    en_proc s k = true ->
    (Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s k)),
     Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s k))) =
      Processor.joint_step (Ctrl.cu_proc (cu_sig s k), Ctrl.cu_mem (cu_sig s k)).
  Proof.
    intro Hen.
    unfold en_proc in Hen.
    destruct (Ctrl.cu_ctl (cu_sig s k)) eqn:Hph;
      destruct (Ctrl.cu_proto (cu_sig s k)) eqn:Hpr;
      cbn in Hen; try discriminate Hen;
      unfold Ctrl.cu_drive; rewrite Hph, Hpr; cbn; reflexivity.
  Qed.


  (** [wiring_all_true_load]: induction on [n]. The step case uses
      [Rtl.reg_en_spec] (the enable at [n'] is [true] by [Hen]), the
      [en_load_drives_loader] fact, [wiring_load] (to replace the composite
      loader/memory pair by the gated waveform), [Util.iter_comm], and
      the IH. The other parts' corollaries are analogous. *)
  Lemma cu_drive_cu_proc_prepare (st : t) :
    Ctrl.cu_ctl st = CtlPrepare ->
    Ctrl.cu_proc (Ctrl.cu_drive st) = Ctrl.cu_proc st.
  Proof.
    intros Hctl. unfold Ctrl.cu_drive. rewrite Hctl.
    destruct (Ctrl.cu_proto st) eqn:Hpr; cbn [Ctrl.cu_proc]; try reflexivity.
  Qed.

  Lemma cu_proc_prepare_stay (s : t) (k : nat) :
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlPrepare) ->
    Ctrl.cu_proc (iter step k s) = Ctrl.cu_proc s.
  Proof.
    induction k as [| k IH].
    - intros _. reflexivity.
    - intros Hstay.
      rewrite (iter_step _ step k s).
      assert (Hctl_k : Ctrl.cu_ctl (iter step k s) = CtlPrepare)
        by (apply Hstay; lia).
      assert (Hproc_step : Ctrl.cu_proc (step (iter step k s))
                           = Ctrl.cu_proc (iter step k s)).
      { set (st := iter step k s) in *.
        unfold step, Ctrl.cu_step. cbv zeta.
        rewrite (cu_drive_ctl st). rewrite Hctl_k.
        destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive st));
          simpl; apply cu_drive_cu_proc_prepare; exact Hctl_k. }
      rewrite Hproc_step.
      apply IH. intros j Hj. apply Hstay. lia.
  Qed.

  Lemma wiring_all_true_load (s : t) (n : nat)
      (Hen : forall j, j < n -> en_load s j = true) :
    load_sig s n = Loader.joint_traj n (Ctrl.cu_load s) (Ctrl.cu_mem s).
  Proof.
    induction n as [| n' IH].
    - unfold load_sig. rewrite Rtl.reg_en_0. reflexivity.
    - unfold load_sig.
      rewrite Rtl.reg_en_spec.
      assert (Hen' : en_load s n' = true). { apply Hen. lia. }
      rewrite Hen'. cbn.
      unfold load_cand.
      assert (Hdrive : (Ctrl.cu_load (Ctrl.cu_drive (cu_sig s n')),
                        Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s n'))) =
                      Loader.joint_step (Ctrl.cu_load (cu_sig s n'), Ctrl.cu_mem (cu_sig s n'))).
      { apply (en_load_drives_loader s n'). exact Hen'. }
      rewrite Hdrive.
      assert (Hstay : forall j, j <= n' ->
                      Ctrl.cu_ctl (iter step j s) = CtlPrepare).
      { intros j Hj.
        assert (Henj : en_load s j = true) by (apply Hen; lia).
        unfold en_load, cu_sig, Ltl.trace_of_step in Henj.
        destruct (Ctrl.cu_ctl (iter step j s)) eqn:E;
          destruct (Ctrl.cu_proto (iter step j s)) eqn:P;
          simpl in Henj; try discriminate Henj; reflexivity. }
      rewrite (wiring_load s n' Hstay).
      change (iter Loader.joint_step n' (Loader.step (Ctrl.cu_load s)
             (MemClk.read_out (Ctrl.cu_mem s) (Loader.req (Ctrl.cu_load s)) None),
           MemClk.step (Ctrl.cu_mem s) (Loader.req (Ctrl.cu_load s)) None))
        with (iter Loader.joint_step n' (Loader.joint_step (Ctrl.cu_load s, Ctrl.cu_mem s))).
      rewrite (Util.iter_comm _ Loader.joint_step n' (Ctrl.cu_load s, Ctrl.cu_mem s)).
      f_equal.
      change (iter Loader.joint_step n' (Ctrl.cu_load s, Ctrl.cu_mem s))
        with (Loader.joint_traj n' (Ctrl.cu_load s) (Ctrl.cu_mem s)).
      apply IH. intros j Hj. apply Hen. lia.
  Qed.


  Lemma wiring_all_true_red (s : t) (n : nat)
      (Hen : forall j, j < n -> en_red s j = true) :
    red_sig s n = iter Reducer.step n (Ctrl.cu_red s).
  Proof.
    induction n as [| n' IH].
    - unfold red_sig. rewrite Rtl.reg_en_0. reflexivity.
    - unfold red_sig.
      rewrite Rtl.reg_en_spec.
      assert (Hen' : en_red s n' = true). { apply Hen. lia. }
      rewrite Hen'. cbn.
      unfold red_cand.
      assert (Hdrive : Ctrl.cu_red (Ctrl.cu_drive (cu_sig s n'))
                     = Reducer.step (Ctrl.cu_red (cu_sig s n'))).
      { apply (en_red_drives_reducer s n'). exact Hen'. }
      rewrite Hdrive.
      rewrite (Util.iter_comm _ Reducer.step n' (Ctrl.cu_red s)).
      f_equal.
      assert (Hstay : forall j, j <= n' ->
                      Ctrl.cu_ctl (iter step j s) = CtlReduce).
      { intros j Hj.
        assert (Henj : en_red s j = true) by (apply Hen; lia).
        unfold en_red, cu_sig, Ltl.trace_of_step in Henj.
        destruct (Ctrl.cu_ctl (iter step j s)) eqn:E;
          destruct (Ctrl.cu_proto (iter step j s)) eqn:P;
          simpl in Henj; try discriminate Henj; reflexivity. }
      rewrite (wiring_red s n' Hstay).
      apply IH. intros j Hj. apply Hen. lia.
  Qed.


  Lemma wiring_all_true_proc (s : t) (n : nat)
      (Hen : forall j, j < n -> en_proc s j = true) :
    proc_sig s n = Processor.joint_traj n (Ctrl.cu_proc s) (Ctrl.cu_mem s).
  Proof.
    induction n as [| n' IH].
    - unfold proc_sig. rewrite Rtl.reg_en_0. reflexivity.
    - unfold proc_sig.
      rewrite Rtl.reg_en_spec.
      assert (Hen' : en_proc s n' = true). { apply Hen. lia. }
      rewrite Hen'. cbn.
      unfold proc_cand.
      assert (Hdrive : (Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s n')),
                        Ctrl.cu_mem (Ctrl.cu_drive (cu_sig s n'))) =
                     Processor.joint_step (Ctrl.cu_proc (cu_sig s n'), Ctrl.cu_mem (cu_sig s n'))).
      { apply (en_proc_drives_processor s n'). exact Hen'. }
      rewrite Hdrive.
      change (iter Processor.joint_step n' (Processor.step (Ctrl.cu_proc s)
              (MemClk.write_out (Ctrl.cu_mem s) None (Processor.wr_req (Ctrl.cu_proc s))),
            MemClk.step (Ctrl.cu_mem s) None (Processor.wr_req (Ctrl.cu_proc s))))
        with (iter Processor.joint_step n' (Processor.joint_step (Ctrl.cu_proc s, Ctrl.cu_mem s))).
      rewrite (Util.iter_comm _ Processor.joint_step n' (Ctrl.cu_proc s, Ctrl.cu_mem s)).
      f_equal.
      change (iter Processor.joint_step n' (Ctrl.cu_proc s, Ctrl.cu_mem s))
        with (Processor.joint_traj n' (Ctrl.cu_proc s) (Ctrl.cu_mem s)).
      assert (Hstay : forall j, j <= n' ->
                      Ctrl.cu_ctl (iter step j s) = CtlApply).
      { intros j Hj.
        assert (Henj : en_proc s j = true) by (apply Hen; lia).
        unfold en_proc, cu_sig, Ltl.trace_of_step in Henj.
        destruct (Ctrl.cu_ctl (iter step j s)) eqn:E;
          destruct (Ctrl.cu_proto (iter step j s)) eqn:P;
          simpl in Henj; try discriminate Henj; reflexivity. }
      rewrite (wiring_proc s n' Hstay).
      apply IH. intros j Hj. apply Hen. lia.
  Qed.
  End MakeCore.
