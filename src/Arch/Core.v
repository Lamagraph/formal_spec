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
 *
 * **The wiring map (issue #92, S29d).** [Core] is the **datapath layer** of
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
Require Import ChannelSig.
Require Import ComputeUnit.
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
    (Bridge : MemoryBridge clk ctx loader_cfg proc_cfg Rd Wr)
    (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (Rhs : RhsShapeSig clk ctx)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
    (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs).
  Include (RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs).

  (** [Ctrl] is the controller FSM ([MakeController]) over the six parts. *)
  Module Ctrl.
    Include (MakeController clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor
      loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
      Rhs agent_size agent_tag).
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
    exists n, 0 < n /\ s' = iter step n s /\ Ctrl.cu_ctl s' = CtlIdle /\
      s <> s' /\
      (forall k, 0 < k < n -> Ctrl.cu_ctl (iter step k s) <> CtlIdle).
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
      agent's bound by the bound at [a] (issue #76, A7b). *)
  Definition alloc_loop_bound (a : Alloc.t) (sizes : list nat) : nat :=
    list_sum (map (fun n => Ctrl.PA.Rp.cycle_bound a (Some n) + 4) sizes).
  (** [alloc_worst_bound a] is the **size-independent worst case** of
      [alloc_loop_bound]: at most [Rhs.max_agents] agents, each bounded by
      the placeholder alloc bound at [a] (via
      [Alloc.cycle_bound_alloc_uniform]) plus the +4 protocol overhead.
      [global_cycle_bound] uses this form (not [alloc_loop_bound] at
      [alloc_sizes s]) because before [CtlPrepare] emits the sizes
      [alloc_sizes s] is [nil], while the loop that runs in [CtlAlloc]
      allocates an [rhs_map] image, whose length is bounded by
      [Rhs.max_agents] (issue #76, A7b). The [CtlAlloc]-entry lemmas use the
      exact [alloc_loop_bound] and bound it by this worst case. *)
  Definition alloc_worst_bound (a : Alloc.t) : nat :=
    Rhs.max_agents * (Ctrl.PA.Rp.cycle_bound a (Some 0) + 4).

  Definition global_cycle_bound (s : t) : nat :=
    20
    + Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)
    + Loader.init_cycle_bound
    + Rhs.cycle_bound (Ctrl.cu_rhs s) None
    + alloc_worst_bound (Ctrl.cu_alloc s)
    + Reducer.init_cycle_bound
    + Processor.init_cycle_bound
    + Ctrl.PF.Rp.cycle_bound (alloc_chain (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s)) (Some (0, 0))
    + Ctrl.PF.Rp.cycle_bound (alloc_chain (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s)) (Some (0, 0)).
  (** Helpers for [rep_inv_phase] (65-S1). [canon_pair] orders a pair
      canonically (min, max), matching [active_pairs_list]'s [a < b]
      orientation. [stored_sub] is the no-fabrication inclusion: every
      stored pair, canonicalized, is an active pair of [N].
      [stored_sub_excl] adds the fetched-pair exclusion: the pair [p]
      currently being handled has been removed from storage, so its
      canonical form must not occur among the canonicalized stored
      pairs. [mem_represents_rd0] is the label-only memory representation
      over an explicit reader snapshot: the decoded agents are exactly
      the agents of [N] (labels only), and every connected aux port
      field of a decoded agent points at a link of [N] (forward-only).
      [alloc_quiescent] / [stor_quiescent] are the per-part idle windows.
      [label_pres] says labels of [H] persist into [N] except for fired
      agents. [pending_splice_static] pins the pre-splice facts of a
      pair being handled (ids, labels, activity, reducer init form). *)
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

  Definition mem_represents_rd0 (rs : Rd.t) (N : Net ctx.A) : Prop :=
    (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
       exists pa, Rd.decode (Rd.mem rs a) = Some pa /\ pa_label pa = la) /\
    (forall (a : nat) (pa : PreparedAgent ctx.A ctx.P), Rd.decode (Rd.mem rs a) = Some pa ->
       exists la, In (a, la) (nt_agents N) /\ pa_label pa = la) /\
    (forall (a : nat) (pa : PreparedAgent ctx.A ctx.P) (pf : port_field ctx.P) (i : nat) (b : nat) (q : nat),
       Rd.decode (Rd.mem rs a) = Some pa ->
       nth_error (pa_ports pa) i = Some pf ->
       1 <= i ->
       aux_target pf = Some (b, q) ->
       has_link ctx.A N (a, i) (b, q)).

  (** Forward-only writer-memory representation (65-S1b): every agent of
      [N] decodes, via the bridge transport of the writer word, to a
      prepared agent with the net's label. *)
  Definition mem_represents_wr0 (w : Wr.t) (N : Net ctx.A) : Prop :=
    forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
      exists pa, Rd.decode (Bridge.transport_wr (Wr.mem w a)) = Some pa /\
        pa_label pa = la.

  (** [alloc_live a N]: every agent address of [N] is live in allocator
      state [a] (not free). The address-based companion of
      [mem_represents_wr0] in [rep_inv_phase_wr] (65-S1b): the current
      net's agents occupy allocator cells, so a future allocation
      cannot hand one of their addresses to a new agent. *)
  Definition alloc_live (a : Alloc.t) (N : Net ctx.A) : Prop :=
    forall (x : nat) (la : ctx.A), In (x, la) (nt_agents N) ->
      Alloc.is_free a x = false.

  (** [pending_splice_wr] is [pending_splice] with the [pa_label] pins
      (65-S1b): the prepared agents' labels are the net labels of the
      active pair. No history ([fired]) is carried — the current net
      [N] is the source of truth. *)
  Definition pending_splice_wr (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat)
      (N : Net ctx.A) (p : nat * nat) : Prop :=
    exists (a1 a2 : nat) (alpha beta : ctx.A),
      p = (a1, a2) /\
      agent_label ctx.A N a1 = Some alpha /\
      agent_label ctx.A N a2 = Some beta /\
      ((pa_label pa1 = alpha /\ pa_label pa2 = beta) \/
       (pa_label pa1 = beta /\ pa_label pa2 = alpha)) /\
      is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2.

  Definition pending_splice_static_wr (s : t) (pa1 pa2 : PreparedAgent ctx.A ctx.P)
      (ba : nat) (k : nat) (N : Net ctx.A) (p : nat * nat) : Prop :=
    Ctrl.cu_red s = iter Reducer.step k (Reducer.init pa1 pa2 ba) /\
    pending_splice_wr pa1 pa2 ba N p.

  Definition mem_represents_rd (s : t) (N : Net ctx.A) : Prop :=
    mem_represents_rd0 (Loader.rd_state (Ctrl.cu_load s)) N.

  Definition alloc_quiescent (a : Alloc.t) : Prop :=
    Alloc.in_flight_alloc a = false /\ Alloc.in_flight_free a = false.

  Definition stor_quiescent (st : Stor.t) : Prop :=
    Stor.in_flight_get st = false /\ Stor.in_flight_save st = false.

  Definition label_pres (H N : Net ctx.A) (fired : list nat) : Prop :=
    forall (a : nat) (la : ctx.A), In (a, la) (nt_agents H) -> ~ In a fired ->
      agent_label ctx.A N a = Some la.

  Definition fired_removed (N : Net ctx.A) (fired : list nat) : Prop :=
    forall a, In a fired -> agent_label ctx.A N a = None.

  Definition pending_splice (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat)
      (N : Net ctx.A) (fired : list nat) (p : nat * nat) : Prop :=
    exists (a1 a2 : nat) (alpha beta : ctx.A),
      p = (a1, a2) /\
      agent_label ctx.A N a1 = Some alpha /\
      agent_label ctx.A N a2 = Some beta /\
      is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2.

  Definition pending_splice_static (s : t) (pa1 pa2 : PreparedAgent ctx.A ctx.P)
      (ba : nat) (k : nat) (N : Net ctx.A) (fired : list nat) (p : nat * nat) : Prop :=
    Ctrl.cu_red s = iter Reducer.step k (Reducer.init pa1 pa2 ba) /\
    pending_splice pa1 pa2 ba N fired p.

  Definition rep_inv (s : t) (N : Net ctx.A) : Prop :=
    well_formed ctx.A (sys_arity (reducer_cfg.S)) N.
  (** [well_configured] is the phase-aware entry condition. It is a
      [Definition] (not a [Parameter]) so the sub-functors can [unfold] it
      (the [MakeCore] implementation restates this exact body). The
      [CtlPrepare] / [CtlReduce] / [CtlApply] arms pin the seeded part to
      init form ([Loader.init] / [Reducer.init] / [Processor.init]):
      this reflects the [cu_step] seeding (65-T3), so entry progress
      bounds via the [init_cycle_bound] caps apply at entry. *)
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
        Ctrl.cu_proto s = Ctrl.PLNone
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
        Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s)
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
        (exists (p : nat * nat) (rs : Rd.t), Ctrl.cu_load s = Loader.init p rs)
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
   entry shapes of the per-agent loop (issue #76, A7b): the
   **first** entry (freshly initialized protocol, sizes from
   [alloc_sizes]) or a **later** entry ([Allocating (i, rem, first)]
   in [CheckReady], where [rem] is the unconsumed suffix of
   [alloc_sizes] and [i] agents have been allocated). This
   excludes the stuck [cu_ctl = CtlAlloc] /
   [cu_proto <> PLAlloc _] combinations (which [cu_drive]
   leaves unchanged, so no reduction completes). *)
((Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) /\
   alloc_chain_ok (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s))
  \/ exists (ast0 : Ctrl.PA.state) (prefix rem : list nat) (first : option nat),
       Ctrl.cu_proto s = Ctrl.PLAlloc ast0 /\
       snd (fst ast0) = Allocating (length prefix, rem, first) /\
       fst (fst ast0) = CheckReady /\
       Ctrl.alloc_sizes s = prefix ++ rem /\
       alloc_chain_ok (Ctrl.cu_alloc s) rem)
  (* The [CtlPrepare -> CtlAlloc] transition requires a [PPair] loader
     output, so the [CtlAlloc] entry pins [Loader.out] to a [PPair]. *)
  /\ (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
        Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2))
    | CtlReduce =>
        Reducer.busy (Ctrl.cu_red s) = true /\
        Reducer.done (Ctrl.cu_red s) = false /\
        Processor.done (Ctrl.cu_proc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLNone /\
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat),
           Ctrl.cu_red s = Reducer.init pa1 pa2 ba)
    | CtlApply =>
        Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Processor.done (Ctrl.cu_proc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
        Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
        Ctrl.cu_proto s = Ctrl.PLNone /\
        (exists (d : ApplyDesc ctx.A ctx.P) (wr0 : Wr.t) (st0 : Stor.t),
           Ctrl.cu_proc s = Processor.init d wr0 st0)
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

  (**************************************************************************)
  (** ** The [reg_en]-gated part waveforms (issue #92 S29a) *)

  (** [cu_sig s] is the **trace** of the unit's [step] starting from [s]: at
      cycle [k] it is the state reached from [s] after [k] cycles
      ([Ltl.trace_of_step t step s]). This is the waveform the per-part
      [Rtl.reg_en]-gated part signals are wired against. *)
  Definition cu_sig (s : t) : Rtl.sig t := Ltl.trace_of_step t step s.

  (** [en_stor s] is the **enable waveform** for the storage part: [true] at
      cycle [k] exactly when the [Ctrl.cu_drive] at [cu_sig s k] drives the
      storage (the [CtlGet] / [CtlSave] arms of [Ctrl.cu_drive]). The other
      parts' enables are analogous ([en_alloc] / [en_load] / [en_red] /
      [en_proc]). *)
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

  (** [stor_cand s k] is the **candidate** storage value at cycle [k]: the
      storage projection of the driven state ([Ctrl.cu_drive (cu_sig s k)]).
      The other parts' candidates are analogous. *)
  Definition stor_cand (s : t) : Rtl.sig Stor.t :=
    fun k => Ctrl.cu_stor (Ctrl.cu_drive (cu_sig s k)).
  Definition alloc_cand (s : t) : Rtl.sig Alloc.t :=
    fun k => Ctrl.cu_alloc (Ctrl.cu_drive (cu_sig s k)).
  Definition load_cand (s : t) : Rtl.sig Loader.state :=
    fun k => Ctrl.cu_load (Ctrl.cu_drive (cu_sig s k)).
  Definition red_cand (s : t) : Rtl.sig Reducer.state :=
    fun k => Ctrl.cu_red (Ctrl.cu_drive (cu_sig s k)).
  Definition proc_cand (s : t) : Rtl.sig Processor.state :=
    fun k => Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s k)).

  (** [stor_sig s] is the **gated storage waveform**: a [Rtl.reg_en] register
      initialized to the storage at [s], enabled by [en_stor s], and loaded
      with [stor_cand s] when enabled. The other parts' gated waveforms are
      analogous. *)
  Definition stor_sig (s : t) : Rtl.sig Stor.t :=
    Rtl.reg_en (Ctrl.cu_stor s) (en_stor s) (stor_cand s).
  Definition alloc_sig (s : t) : Rtl.sig Alloc.t :=
    Rtl.reg_en (Ctrl.cu_alloc s) (en_alloc s) (alloc_cand s).
  Definition load_sig (s : t) : Rtl.sig Loader.state :=
    Rtl.reg_en (Ctrl.cu_load s) (en_load s) (load_cand s).
  Definition red_sig (s : t) : Rtl.sig Reducer.state :=
    Rtl.reg_en (Ctrl.cu_red s) (en_red s) (red_cand s).
  Definition proc_sig (s : t) : Rtl.sig Processor.state :=
    Rtl.reg_en (Ctrl.cu_proc s) (en_proc s) (proc_cand s).

  (** [wiring_stor] is the **wiring law** for the storage part: the storage
      projection of the trace equals the gated storage waveform, at every
      cycle. The other parts' wiring laws are analogous. *)
  Parameter wiring_stor : forall (s : t) (k : nat),
    Ctrl.cu_stor (cu_sig s k) = stor_sig s k.
  Parameter wiring_alloc : forall (s : t) (k : nat),
    Ctrl.cu_alloc (cu_sig s k) = alloc_sig s k.
  Parameter wiring_load : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlPrepare) ->
    Ctrl.cu_load (cu_sig s k) = load_sig s k.
  Parameter wiring_red : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlReduce) ->
    Ctrl.cu_red (cu_sig s k) = red_sig s k.
  Parameter wiring_proc : forall (s : t) (k : nat),
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlApply) ->
    Ctrl.cu_proc (cu_sig s k) = proc_sig s k.

  (**************************************************************************)
  (** ** Joint protocol trajectories (issue #92 S29b) *)

  (** [get_traj] / [alloc_traj] / [free_traj] / [save_traj] are the
      **joint protocol trajectories** (protocol joint state × live part)
      iterated over the per-phase [pstep] + [Rp.step]. They are the
      trajectories the joint wiring laws ([joint_wiring_*]) relate to the
      composite trace [cu_sig]. Declared with bodies (not [Parameter]s) so the
      sub-functors' re-aliases ([Core.get_traj], …) stay **reducible** — the
      per-phase [*_traj_S] one-level-expansion lemmas [rewrite] with the
      fixpoint's recursive equation. *)
  Fixpoint get_traj (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat)
    : Ctrl.PG.state * Stor.t :=
    match n with
    | 0 => (gst0, stor0)
    | S n' =>
        let (gst, stor) := get_traj gst0 stor0 n' in
        let (gst', resp_in) := Ctrl.PG.pstep gst stor in
        (gst', Ctrl.PG.Rp.step stor resp_in)
    end.
  Fixpoint alloc_traj (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat)
    : Ctrl.PA.state * Alloc.t :=
    match n with
    | 0 => (ast0, alloc0)
    | S n' =>
        let (ast, alloc) := alloc_traj ast0 alloc0 n' in
        let (ast', resp_in) := Ctrl.PA.pstep ast alloc in
        (ast', Ctrl.PA.Rp.step alloc resp_in)
    end.
  Fixpoint free_traj (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat)
    : Ctrl.PF.state * Alloc.t :=
    match n with
    | 0 => (frst0, alloc0)
    | S n' =>
        let (frst, alloc) := free_traj frst0 alloc0 n' in
        let (frst', resp_in) := Ctrl.PF.pstep frst alloc in
        (frst', Ctrl.PF.Rp.step alloc resp_in)
    end.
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
      (65-S1): [s] represents [N] in the controller phase [Ctrl.cu_ctl s].
      The leading [well_formed] conjunct holds in every arm. [N] is the
      pre-splice net up to [CtlReduce] and the post-splice net from
      [CtlApply] onward: the switch happens in the [CtlReduce] advance
      (the [raw_splice] witness in the [CtlApply] arm), so post-splice
      arms carry an existential pre-net [N0] with memory and labels
      stated against [N0] and preserved into [N] except for fired
      agents. Protocol phases pin the live part to a trajectory from a
      frozen entry snapshot ([get_traj] / [alloc_traj] / [free_traj]);
      direct phases pin it to an [iter ... (init ...)] form. The
      [CtlSave] arm is entry-only: [CtlSave] advances unconditionally,
      so the pin is at the entry snapshot. *)
  Definition post_history (s : t) (N : Net ctx.A) : Prop :=
    (exists (Npre H : Net ctx.A) (fired_pre fired_hist : list nat)
            (a1 a2 : nat) (r : Rule ctx.A)
            (pa1 pa2 : PreparedAgent ctx.A ctx.P) (alpha beta : ctx.A),
       (N = raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r \/
        N = raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a2 a1 r) /\
       agent_label ctx.A Npre a1 = Some alpha /\
       agent_label ctx.A Npre a2 = Some beta /\
       is_active_pair ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 /\
       mem_represents_rd s H /\ label_pres H Npre fired_hist /\
       label_pres Npre N fired_pre)
    \/
    (exists (H : Net ctx.A) (fired : list nat),
       mem_represents_rd s H /\ label_pres H N fired).

  Definition rep_inv_phase (s : t) (N : Net ctx.A) : Prop :=
    well_formed ctx.A (sys_arity reducer_cfg.S) N /\
    match Ctrl.cu_ctl s with
    | CtlIdle =>
        stored_sub s N /\
        alloc_quiescent (Ctrl.cu_alloc s) /\
        stor_quiescent (Ctrl.cu_stor s) /\
        exists (H : Net ctx.A) (fired : list nat),
          mem_represents_rd s H /\ label_pres H N fired
    | CtlGet =>
        exists (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (rd0 : Rd.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLGet (fst (get_traj gst0 stor0 n)) /\
          Ctrl.cu_stor s = snd (get_traj gst0 stor0 n) /\
          gst0 = (CheckReady, NotLoaded, stor0, rd0) /\
          stored_sub_stor stor0 N /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          exists (H : Net ctx.A) (fired : list nat),
            mem_represents_rd0 rd0 H /\
            Loader.rd_state (Ctrl.cu_load s) = rd0 /\
            label_pres H N fired
    | CtlPrepare =>
        exists (p : nat * nat) (rd0 : Rd.t) (k : nat),
          Ctrl.cu_load s = iter Loader.step k (Loader.init p rd0) /\
          exists (H : Net ctx.A) (fired : list nat),
            mem_represents_rd0 rd0 H /\
            label_pres H N fired /\
            stored_sub_excl s N p /\
            is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p) /\
            alloc_quiescent (Ctrl.cu_alloc s) /\
            stor_quiescent (Ctrl.cu_stor s)
    | CtlAlloc =>
        exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLAlloc (fst (alloc_traj ast0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (alloc_traj ast0 alloc0 n) /\
          ast0 = (CheckReady, Allocating (0, sizes, None), alloc0) /\
          alloc_quiescent alloc0 /\
          exists info, Rhs.out (Ctrl.cu_rhs s) = Some info /\
                       sizes = rsi_per_agent info /\
          exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
            Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
            exists (ba : nat) (p : nat * nat) (H : Net ctx.A) (fired : list nat),
              pending_splice pa1 pa2 ba N fired p /\
              stored_sub_excl s N p /\
              stor_quiescent (Ctrl.cu_stor s) /\
              mem_represents_rd0 (Loader.rd_state (Ctrl.cu_load s)) H /\
              label_pres H N fired
    | CtlReduce =>
        exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat) (k : nat)
               (p : nat * nat) (H : Net ctx.A) (fired : list nat),
          pending_splice_static s pa1 pa2 ba k N fired p /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stored_sub_excl s N p /\
          stor_quiescent (Ctrl.cu_stor s) /\
          mem_represents_rd0 (Loader.rd_state (Ctrl.cu_load s)) H /\
          label_pres H N fired
    | CtlApply =>
        exists (d : ApplyDesc ctx.A ctx.P) (wr0 : Wr.t) (st0 : Stor.t) (k : nat),
          Ctrl.cu_proc s = iter Processor.step k (Processor.init d wr0 st0) /\
          post_history s N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_quiescent (Ctrl.cu_alloc s)
    | CtlFree1 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          post_history s N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s)
    | CtlFree2 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          post_history s N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s)
    | CtlSave =>
        exists (stor0 : Stor.t),
          Ctrl.cu_proto s = Ctrl.PLSave (Ctrl.init_save_proto s) /\
          Ctrl.cu_stor s = stor0 /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          post_history s N /\
          stored_sub s N
    end.


  (** [rep_inv_phase_wr s N] is the address-based, transitional form of
      [rep_inv_phase] (65-S1b, commit 2): the memory clause is
      forward-only and stated against the current net [N] via the
      processor's writer state ([mem_represents_wr0]), with no history
      ([H] / [fired] / [label_pres] / [post_history]), and every arm
      carries [alloc_live] for [N]. [N] is the pre-splice net up to
      [CtlReduce] and the post-splice net from [CtlApply] onward: the
      [CtlApply] arm is stated against the pre-splice net [N] (its
      witness pins the reducer result and the fired pair/rule), and
      the switch to [splice_at ... N a1 a2 r ba] happens at the
      [CtlApply] advance. The [CtlApply] [None] disjunct keeps [N] at
      the done advance. Commit 3 replaces [rep_inv_phase] by this
      definition. *)
  Definition rep_inv_phase_wr (s : t) (N : Net ctx.A) : Prop :=
    well_formed ctx.A (sys_arity reducer_cfg.S) N /\
    match Ctrl.cu_ctl s with
    | CtlIdle =>
        stored_sub s N /\
        alloc_quiescent (Ctrl.cu_alloc s) /\
        stor_quiescent (Ctrl.cu_stor s) /\
        mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
        alloc_live (Ctrl.cu_alloc s) N
    | CtlGet =>
        exists (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (rd0 : Rd.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLGet (fst (get_traj gst0 stor0 n)) /\
          Ctrl.cu_stor s = snd (get_traj gst0 stor0 n) /\
          gst0 = (CheckReady, NotLoaded, stor0, rd0) /\
          stored_sub_stor stor0 N /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N
    | CtlPrepare =>
        exists (p : nat * nat) (rd0 : Rd.t) (k : nat),
          Ctrl.cu_load s = iter Loader.step k (Loader.init p rd0) /\
          rd0 = Bridge.rd_of_wr (Processor.wr_state (Ctrl.cu_proc s)) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          stored_sub_excl s N p /\
          is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p) /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_live (Ctrl.cu_alloc s) N
    | CtlAlloc =>
        exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLAlloc (fst (alloc_traj ast0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (alloc_traj ast0 alloc0 n) /\
          ast0 = (CheckReady, Allocating (0, sizes, None), alloc0) /\
          alloc_quiescent alloc0 /\
          exists info, Rhs.out (Ctrl.cu_rhs s) = Some info /\
                       sizes = rsi_per_agent info /\
          exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
            Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
            exists (ba : nat) (p : nat * nat),
              pending_splice_wr pa1 pa2 ba N p /\
              stored_sub_excl s N p /\
              stor_quiescent (Ctrl.cu_stor s) /\
              mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
              alloc_live (Ctrl.cu_alloc s) N
    | CtlReduce =>
        exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat) (k : nat)
               (p : nat * nat),
          pending_splice_static_wr s pa1 pa2 ba k N p /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stored_sub_excl s N p /\
          stor_quiescent (Ctrl.cu_stor s) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N
    | CtlApply =>
        exists (d : ApplyDesc ctx.A ctx.P) (wr0 : Wr.t) (st0 : Stor.t) (k : nat),
          Ctrl.cu_proc s = iter Processor.step k (Processor.init d wr0 st0) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          ((exists (rr : ReductionResult ctx.A ctx.P) (a1 a2 : nat)
                   (r : Rule ctx.A) (ba : nat)
                   (pa1 pa2 : PreparedAgent ctx.A ctx.P)
                   (alpha beta : ctx.A),
              Reducer.result (Ctrl.cu_red s) = Some rr /\
              d = Ctrl.result_to_apply_desc rr /\
              Reducer.reduce pa1 pa2 ba = Some rr /\
              sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r /\
              agent_label ctx.A N a1 = Some alpha /\
              agent_label ctx.A N a2 = Some beta /\
              pa_label pa1 = alpha /\
              pa_label pa2 = beta /\
              is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2)
           \/ (Reducer.result (Ctrl.cu_red s) = None /\
                d = mkApplyDesc nil nil))
    | CtlFree1 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             a < fst tg \/ fst tg + snd tg <= a) /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (ba : nat),
            N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r ba
    | CtlFree2 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             a < fst tg \/ fst tg + snd tg <= a) /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (ba : nat),
            N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r ba
    | CtlSave =>
        exists (stor0 : Stor.t),
          Ctrl.cu_proto s = Ctrl.PLSave (Ctrl.init_save_proto s) /\
          Ctrl.cu_stor s = stor0 /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          stored_sub s N /\
          exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (ba : nat),
            N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r ba
    end.

  (** ** Per-phase [step] evaluation laws (issue #92 S29b) *)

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
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Parameter step_alloc_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc ->
    step st =
      if Ctrl.ctl_alloc_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlReduce Ctrl.PLNone
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.seed_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Parameter step_free1_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree1 ->
    step st =
      if Ctrl.ctl_free1_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlFree2 (Ctrl.cu_proto (Ctrl.cu_drive st))
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Parameter step_free2_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree2 ->
    step st =
      if Ctrl.ctl_free2_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlSave
           (Ctrl.PLSave (Ctrl.init_save_proto (Ctrl.cu_drive st)))
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Parameter step_save_eval : forall (st : t),
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlSave ->
    step st =
      Ctrl.mkCuState CtlIdle Ctrl.PLNone
        (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
        (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
        (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)).

  (**************************************************************************)
  (** ** Joint wiring laws (issue #92 S29b) *)

  (** [joint_wiring_get] / [joint_wiring_alloc] / [joint_wiring_free1] /
      [joint_wiring_free2] / [joint_wiring_save]: the **joint wiring
      laws** — the protocol × part trajectory over the composite trace
      [cu_sig]. While the controller stays in the phase (the [k <= n]
      premise), the protocol joint state + live part after [n] [step]s equal
      the corresponding [*_traj] trajectory. These complement the S29a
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
  (** ** The all-true corollaries (issue #92 S29c) *)

  (** [en_load_drives_loader]: when the loader is enabled at cycle [k]
      ([en_load s k = true], i.e. the composite is in [CtlPrepare]/[PLNone] at
      [cu_sig s k]), the driven state's loader is one [Loader.step] ahead of
      the current loader. The other parts' enables are analogous. *)
  Parameter en_load_drives_loader : forall (s : t) (k : nat),
    en_load s k = true ->
    Ctrl.cu_load (Ctrl.cu_drive (cu_sig s k)) =
      Loader.step (Ctrl.cu_load (cu_sig s k)).
  Parameter en_red_drives_reducer : forall (s : t) (k : nat),
    en_red s k = true ->
    Ctrl.cu_red (Ctrl.cu_drive (cu_sig s k)) =
      Reducer.step (Ctrl.cu_red (cu_sig s k)).
  Parameter en_proc_drives_processor : forall (s : t) (k : nat),
    en_proc s k = true ->
    Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s k)) =
      Processor.step (Ctrl.cu_proc (cu_sig s k)).

  (** [wiring_all_true_load]: if the loader is enabled at every cycle
      [j < n], the gated loader waveform equals the [Loader.step] trajectory
      from the entry loader — the ungated (all-true-enable) case of
      [wiring_load]. This, with [wiring_load], subsumes the former
      [prepare_bridge] (the [CtlPrepare]-stay part-trajectory law). The other
      parts' corollaries are analogous. *)
  Parameter wiring_all_true_load : forall (s : t) (n : nat),
    (forall j, j < n -> en_load s j = true) ->
    load_sig s n = iter Loader.step n (Ctrl.cu_load s).
  Parameter wiring_all_true_red : forall (s : t) (n : nat),
    (forall j, j < n -> en_red s j = true) ->
    red_sig s n = iter Reducer.step n (Ctrl.cu_red s).
  Parameter wiring_all_true_proc : forall (s : t) (n : nat),
    (forall j, j < n -> en_proc s j = true) ->
    proc_sig s n = iter Processor.step n (Ctrl.cu_proc s).
End CoreSig.

(**************************************************************************)
(** ** The wiring map (issue #92, S29d) *)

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
    (consumed by the global law, S30).
*)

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
     (Bridge : MemoryBridge clk ctx loader_cfg proc_cfg Rd Wr)
     (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (Rhs : RhsShapeSig clk ctx)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
     (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs)
     : CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
       Rhs agent_size agent_tag align.

  Include align.

   (** [Ctrl] is the controller FSM (S5) over the six parts: it provides the
       composite state [cu_state], the initial-state factory [cu_init], the
       per-cycle step [cu_step], the controller phase projection [cu_ctl], and
       the reducible-pair predicate [ctl_has_reducible_pair]. The alloc sizes
       are derived from the RHS shape ([Ctrl.alloc_sizes], from [Rhs.out]) and
       the free size from [Ctrl.free_target]. *)
   Module Ctrl := MakeController clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag.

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
      agent's bound by the bound at [a] (issue #76, A7b). *)
  Definition alloc_loop_bound (a : Alloc.t) (sizes : list nat) : nat :=
    list_sum (map (fun n => Ctrl.PA.Rp.cycle_bound a (Some n) + 4) sizes).
  (** [alloc_worst_bound a] is the **size-independent worst case** of
      [alloc_loop_bound]: at most [Rhs.max_agents] agents, each bounded by
      the placeholder alloc bound at [a] (via
      [Alloc.cycle_bound_alloc_uniform]) plus the +4 protocol overhead.
      [global_cycle_bound] uses this form (not [alloc_loop_bound] at
      [alloc_sizes s]) because before [CtlPrepare] emits the sizes
      [alloc_sizes s] is [nil], while the loop that runs in [CtlAlloc]
      allocates an [rhs_map] image, whose length is bounded by
      [Rhs.max_agents] (issue #76, A7b). The [CtlAlloc]-entry lemmas use the
      exact [alloc_loop_bound] and bound it by this worst case. *)
  Definition alloc_worst_bound (a : Alloc.t) : nat :=
    Rhs.max_agents * (Ctrl.PA.Rp.cycle_bound a (Some 0) + 4).

  Definition global_cycle_bound (s : t) : nat :=
     20
     + Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)
     + Loader.init_cycle_bound
     + Rhs.cycle_bound (Ctrl.cu_rhs s) None
     + alloc_worst_bound (Ctrl.cu_alloc s)
     + Reducer.init_cycle_bound
     + Processor.init_cycle_bound
     + Ctrl.PF.Rp.cycle_bound (alloc_chain (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s)) (Some (0, 0))
     + Ctrl.PF.Rp.cycle_bound (alloc_chain (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s)) (Some (0, 0)).

   (** [rep_inv s N] is the **representation invariant** (D3): the composite
       state [s] represents the abstract net [N]. Formally, the net [N] is
       well-formed under the system's arity ([sys_arity (reducer_cfg.S)]).
       The full D3 formalization (the memory contents represent a well-formed
       net under the encoding, the allocator state is consistent with the live
       agents of [N], and the storage holds exactly the active pairs of [N]) is
       refined as the composition matures; for now, the well-formedness
       condition is the load-bearing part (the guardrail proofs in the
       follow-up task rely on it). *)
  (** Helpers for [rep_inv_phase] (65-S1). [canon_pair] orders a pair
      canonically (min, max), matching [active_pairs_list]'s [a < b]
      orientation. [stored_sub] is the no-fabrication inclusion: every
      stored pair, canonicalized, is an active pair of [N].
      [stored_sub_excl] adds the fetched-pair exclusion: the pair [p]
      currently being handled has been removed from storage, so its
      canonical form must not occur among the canonicalized stored
      pairs. [mem_represents_rd0] is the label-only memory representation
      over an explicit reader snapshot: the decoded agents are exactly
      the agents of [N] (labels only), and every connected aux port
      field of a decoded agent points at a link of [N] (forward-only).
      [alloc_quiescent] / [stor_quiescent] are the per-part idle windows.
      [label_pres] says labels of [H] persist into [N] except for fired
      agents. [pending_splice_static] pins the pre-splice facts of a
      pair being handled (ids, labels, activity, reducer init form). *)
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

  Definition mem_represents_rd0 (rs : Rd.t) (N : Net ctx.A) : Prop :=
    (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
       exists pa, Rd.decode (Rd.mem rs a) = Some pa /\ pa_label pa = la) /\
    (forall (a : nat) (pa : PreparedAgent ctx.A ctx.P), Rd.decode (Rd.mem rs a) = Some pa ->
       exists la, In (a, la) (nt_agents N) /\ pa_label pa = la) /\
    (forall (a : nat) (pa : PreparedAgent ctx.A ctx.P) (pf : port_field ctx.P) (i : nat) (b : nat) (q : nat),
       Rd.decode (Rd.mem rs a) = Some pa ->
       nth_error (pa_ports pa) i = Some pf ->
       1 <= i ->
       aux_target pf = Some (b, q) ->
       has_link ctx.A N (a, i) (b, q)).

  (** Forward-only writer-memory representation (65-S1b): every agent of
      [N] decodes, via the bridge transport of the writer word, to a
      prepared agent with the net's label. *)
  Definition mem_represents_wr0 (w : Wr.t) (N : Net ctx.A) : Prop :=
    forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
      exists pa, Rd.decode (Bridge.transport_wr (Wr.mem w a)) = Some pa /\
        pa_label pa = la.

  (** [alloc_live a N]: every agent address of [N] is live in allocator
      state [a] (not free). The address-based companion of
      [mem_represents_wr0] in [rep_inv_phase_wr] (65-S1b): the current
      net's agents occupy allocator cells, so a future allocation
      cannot hand one of their addresses to a new agent. *)
  Definition alloc_live (a : Alloc.t) (N : Net ctx.A) : Prop :=
    forall (x : nat) (la : ctx.A), In (x, la) (nt_agents N) ->
      Alloc.is_free a x = false.

  (** [pending_splice_wr] is [pending_splice] with the [pa_label] pins
      (65-S1b): the prepared agents' labels are the net labels of the
      active pair. No history ([fired]) is carried — the current net
      [N] is the source of truth. *)
  Definition pending_splice_wr (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat)
      (N : Net ctx.A) (p : nat * nat) : Prop :=
    exists (a1 a2 : nat) (alpha beta : ctx.A),
      p = (a1, a2) /\
      agent_label ctx.A N a1 = Some alpha /\
      agent_label ctx.A N a2 = Some beta /\
      ((pa_label pa1 = alpha /\ pa_label pa2 = beta) \/
       (pa_label pa1 = beta /\ pa_label pa2 = alpha)) /\
      is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2.

  Definition pending_splice_static_wr (s : t) (pa1 pa2 : PreparedAgent ctx.A ctx.P)
      (ba : nat) (k : nat) (N : Net ctx.A) (p : nat * nat) : Prop :=
    Ctrl.cu_red s = iter Reducer.step k (Reducer.init pa1 pa2 ba) /\
    pending_splice_wr pa1 pa2 ba N p.

  Definition mem_represents_rd (s : t) (N : Net ctx.A) : Prop :=
    mem_represents_rd0 (Loader.rd_state (Ctrl.cu_load s)) N.

  Definition alloc_quiescent (a : Alloc.t) : Prop :=
    Alloc.in_flight_alloc a = false /\ Alloc.in_flight_free a = false.

  Definition stor_quiescent (st : Stor.t) : Prop :=
    Stor.in_flight_get st = false /\ Stor.in_flight_save st = false.

  Definition label_pres (H N : Net ctx.A) (fired : list nat) : Prop :=
    forall (a : nat) (la : ctx.A), In (a, la) (nt_agents H) -> ~ In a fired ->
      agent_label ctx.A N a = Some la.

  Definition fired_removed (N : Net ctx.A) (fired : list nat) : Prop :=
    forall a, In a fired -> agent_label ctx.A N a = None.

  Definition pending_splice (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat)
      (N : Net ctx.A) (fired : list nat) (p : nat * nat) : Prop :=
    exists (a1 a2 : nat) (alpha beta : ctx.A),
      p = (a1, a2) /\
      agent_label ctx.A N a1 = Some alpha /\
      agent_label ctx.A N a2 = Some beta /\
      is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2.

  Definition pending_splice_static (s : t) (pa1 pa2 : PreparedAgent ctx.A ctx.P)
      (ba : nat) (k : nat) (N : Net ctx.A) (fired : list nat) (p : nat * nat) : Prop :=
    Ctrl.cu_red s = iter Reducer.step k (Reducer.init pa1 pa2 ba) /\
    pending_splice pa1 pa2 ba N fired p.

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
       conforming part. The [CtlPrepare] / [CtlReduce] / [CtlApply] arms pin
       the seeded part to init form ([Loader.init] / [Reducer.init] /
       [Processor.init]): this reflects the [cu_step] seeding (65-T3), so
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
          Ctrl.cu_proto s = Ctrl.PLNone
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
          Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s)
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
          (exists (p : nat * nat) (rs : Rd.t), Ctrl.cu_load s = Loader.init p rs)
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
   entry shapes of the per-agent loop (issue #76, A7b): the
   **first** entry (freshly initialized protocol, sizes from
   [alloc_sizes]) or a **later** entry ([Allocating (i, rem, first)]
   in [CheckReady], where [rem] is the unconsumed suffix of
   [alloc_sizes] and [i] agents have been allocated). This
   excludes the stuck [cu_ctl = CtlAlloc] /
   [cu_proto <> PLAlloc _] combinations (which [cu_drive]
   leaves unchanged, so no reduction completes). *)
((Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) /\
   alloc_chain_ok (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s))
  \/ exists (ast0 : Ctrl.PA.state) (prefix rem : list nat) (first : option nat),
       Ctrl.cu_proto s = Ctrl.PLAlloc ast0 /\
       snd (fst ast0) = Allocating (length prefix, rem, first) /\
       fst (fst ast0) = CheckReady /\
       Ctrl.alloc_sizes s = prefix ++ rem /\
       alloc_chain_ok (Ctrl.cu_alloc s) rem)
  (* The [CtlPrepare -> CtlAlloc] transition requires a [PPair] loader
     output, so the [CtlAlloc] entry pins [Loader.out] to a [PPair]. *)
  /\ (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
        Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2))
      | CtlReduce =>
          Reducer.busy (Ctrl.cu_red s) = true /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat),
             Ctrl.cu_red s = Reducer.init pa1 pa2 ba)
      | CtlApply =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          (exists (d : ApplyDesc ctx.A ctx.P) (wr0 : Wr.t) (st0 : Stor.t),
             Ctrl.cu_proc s = Processor.init d wr0 st0)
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
  (**************************************************************************)
  (** ** The [reg_en]-gated part waveforms (issue #92 S29a) *)

  (** [cu_sig s] is the **trace** of the unit's [step] starting from [s]: at
      cycle [k] it is the state reached from [s] after [k] cycles. *)
  Definition cu_sig (s : t) : Rtl.sig t := Ltl.trace_of_step t step s.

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
  Definition load_cand (s : t) : Rtl.sig Loader.state :=
    fun k => Ctrl.cu_load (Ctrl.cu_drive (cu_sig s k)).
  Definition red_cand (s : t) : Rtl.sig Reducer.state :=
    fun k => Ctrl.cu_red (Ctrl.cu_drive (cu_sig s k)).
  Definition proc_cand (s : t) : Rtl.sig Processor.state :=
    fun k => Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s k)).

  (**************************************************************************)
  (** ** The gated waveforms *)

  Definition stor_sig (s : t) : Rtl.sig Stor.t :=
    Rtl.reg_en (Ctrl.cu_stor s) (en_stor s) (stor_cand s).
  Definition alloc_sig (s : t) : Rtl.sig Alloc.t :=
    Rtl.reg_en (Ctrl.cu_alloc s) (en_alloc s) (alloc_cand s).
  Definition load_sig (s : t) : Rtl.sig Loader.state :=
    Rtl.reg_en (Ctrl.cu_load s) (en_load s) (load_cand s).
  Definition red_sig (s : t) : Rtl.sig Reducer.state :=
    Rtl.reg_en (Ctrl.cu_red s) (en_red s) (red_cand s).
  Definition proc_sig (s : t) : Rtl.sig Processor.state :=
    Rtl.reg_en (Ctrl.cu_proc s) (en_proc s) (proc_cand s).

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

  Lemma hrel_load (s : t) (k : nat) :
    Ctrl.cu_load (Ctrl.cu_drive (iter step k s)) =
      if en_load s k then load_cand s k else Ctrl.cu_load (iter step k s).
  Proof.
    set (st := iter step k s).
    unfold en_load, load_cand.
    change (Ctrl.cu_load (Ctrl.cu_drive st) =
            if (match Ctrl.cu_ctl st, Ctrl.cu_proto st with
               | CtlPrepare, Ctrl.PLNone => true
               | _, _ => false end)
            then Ctrl.cu_load (Ctrl.cu_drive st) else Ctrl.cu_load st).
    destruct (Ctrl.cu_ctl st) eqn:Hph; destruct (Ctrl.cu_proto st) eqn:Hpr;
      simpl; unfold Ctrl.cu_drive; rewrite Hph, Hpr; simpl;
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

  Lemma hrel_proc (s : t) (k : nat) :
    Ctrl.cu_proc (Ctrl.cu_drive (iter step k s)) =
      if en_proc s k then proc_cand s k else Ctrl.cu_proc (iter step k s).
  Proof.
    set (st := iter step k s).
    unfold en_proc, proc_cand.
    change (Ctrl.cu_proc (Ctrl.cu_drive st) =
            if (match Ctrl.cu_ctl st, Ctrl.cu_proto st with
               | CtlApply, Ctrl.PLNone => true
               | _, _ => false end)
            then Ctrl.cu_proc (Ctrl.cu_drive st) else Ctrl.cu_proc st).
    destruct (Ctrl.cu_ctl st) eqn:Hph; destruct (Ctrl.cu_proto st) eqn:Hpr;
      simpl; unfold Ctrl.cu_drive; rewrite Hph, Hpr; simpl;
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
      rewrite (Util.iter_S _ step k s).
      rewrite (Util.iter_comm _ step k s).
      rewrite (Hpf k (Nat.lt_succ_diag_r k)).
      exact (Hrel k).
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
    Ctrl.cu_load (cu_sig s k) = load_sig s k.
  Proof.
    intros s k Hstay.
    unfold cu_sig, load_sig.
    change (Ctrl.cu_load (iter step k s) =
            Rtl.reg_en (Ctrl.cu_load s) (en_load s) (load_cand s) k).
    apply (wiring_generic _ (fun st => Ctrl.cu_load st) s (en_load s) (load_cand s)
               (fun k0 => hrel_load s k0) k).
    intros j Hj.
    set (st := iter step j s).
    assert (Hctl : Ctrl.cu_ctl st = CtlPrepare) by (apply Hstay; lia).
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
    Ctrl.cu_proc (cu_sig s k) = proc_sig s k.
  Proof.
    intros s k Hstay.
    unfold cu_sig, proc_sig.
    change (Ctrl.cu_proc (iter step k s) =
            Rtl.reg_en (Ctrl.cu_proc s) (en_proc s) (proc_cand s) k).
    apply (wiring_generic _ (fun st => Ctrl.cu_proc st) s (en_proc s) (proc_cand s)
               (fun k0 => hrel_proc s k0) k).
    intros j Hj.
    set (st := iter step j s).
    assert (Hctl : Ctrl.cu_ctl st = CtlApply) by (apply Hstay; lia).
    unfold step, Ctrl.cu_step. cbv zeta.
    rewrite (cu_drive_ctl st). rewrite Hctl.
    destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive st));
      simpl; reflexivity.
  Qed.

  (**************************************************************************)
  (** ** Joint protocol trajectories (issue #92 S29b) *)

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
      (65-S1): [s] represents [N] in the controller phase [Ctrl.cu_ctl s].
      The leading [well_formed] conjunct holds in every arm. [N] is the
      pre-splice net up to [CtlReduce] and the post-splice net from
      [CtlApply] onward: the switch happens in the [CtlReduce] advance
      (the [raw_splice] witness in the [CtlApply] arm), so post-splice
      arms carry an existential pre-net [N0] with memory and labels
      stated against [N0] and preserved into [N] except for fired
      agents. Protocol phases pin the live part to a trajectory from a
      frozen entry snapshot ([get_traj] / [alloc_traj] / [free_traj]);
      direct phases pin it to an [iter ... (init ...)] form. The
      [CtlSave] arm is entry-only: [CtlSave] advances unconditionally,
      so the pin is at the entry snapshot. *)
  Definition post_history (s : t) (N : Net ctx.A) : Prop :=
    (exists (Npre H : Net ctx.A) (fired_pre fired_hist : list nat)
            (a1 a2 : nat) (r : Rule ctx.A)
            (pa1 pa2 : PreparedAgent ctx.A ctx.P) (alpha beta : ctx.A),
       (N = raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r \/
        N = raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a2 a1 r) /\
       agent_label ctx.A Npre a1 = Some alpha /\
       agent_label ctx.A Npre a2 = Some beta /\
       is_active_pair ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 /\
       mem_represents_rd s H /\ label_pres H Npre fired_hist /\
       label_pres Npre N fired_pre)
    \/
    (exists (H : Net ctx.A) (fired : list nat),
       mem_represents_rd s H /\ label_pres H N fired).

  Definition rep_inv_phase (s : t) (N : Net ctx.A) : Prop :=
    well_formed ctx.A (sys_arity reducer_cfg.S) N /\
    match Ctrl.cu_ctl s with
    | CtlIdle =>
        stored_sub s N /\
        alloc_quiescent (Ctrl.cu_alloc s) /\
        stor_quiescent (Ctrl.cu_stor s) /\
        exists (H : Net ctx.A) (fired : list nat),
          mem_represents_rd s H /\ label_pres H N fired
    | CtlGet =>
        exists (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (rd0 : Rd.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLGet (fst (get_traj gst0 stor0 n)) /\
          Ctrl.cu_stor s = snd (get_traj gst0 stor0 n) /\
          gst0 = (CheckReady, NotLoaded, stor0, rd0) /\
          stored_sub_stor stor0 N /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          exists (H : Net ctx.A) (fired : list nat),
            mem_represents_rd0 rd0 H /\
            Loader.rd_state (Ctrl.cu_load s) = rd0 /\
            label_pres H N fired
    | CtlPrepare =>
        exists (p : nat * nat) (rd0 : Rd.t) (k : nat),
          Ctrl.cu_load s = iter Loader.step k (Loader.init p rd0) /\
          exists (H : Net ctx.A) (fired : list nat),
            mem_represents_rd0 rd0 H /\
            label_pres H N fired /\
            stored_sub_excl s N p /\
            is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p) /\
            alloc_quiescent (Ctrl.cu_alloc s) /\
            stor_quiescent (Ctrl.cu_stor s)
    | CtlAlloc =>
        exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLAlloc (fst (alloc_traj ast0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (alloc_traj ast0 alloc0 n) /\
          ast0 = (CheckReady, Allocating (0, sizes, None), alloc0) /\
          alloc_quiescent alloc0 /\
          exists info, Rhs.out (Ctrl.cu_rhs s) = Some info /\
                       sizes = rsi_per_agent info /\
          exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
            Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
            exists (ba : nat) (p : nat * nat) (H : Net ctx.A) (fired : list nat),
              pending_splice pa1 pa2 ba N fired p /\
              stored_sub_excl s N p /\
              stor_quiescent (Ctrl.cu_stor s) /\
              mem_represents_rd0 (Loader.rd_state (Ctrl.cu_load s)) H /\
              label_pres H N fired
    | CtlReduce =>
        exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat) (k : nat)
               (p : nat * nat) (H : Net ctx.A) (fired : list nat),
          pending_splice_static s pa1 pa2 ba k N fired p /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stored_sub_excl s N p /\
          stor_quiescent (Ctrl.cu_stor s) /\
          mem_represents_rd0 (Loader.rd_state (Ctrl.cu_load s)) H /\
          label_pres H N fired
    | CtlApply =>
        exists (d : ApplyDesc ctx.A ctx.P) (wr0 : Wr.t) (st0 : Stor.t) (k : nat),
          Ctrl.cu_proc s = iter Processor.step k (Processor.init d wr0 st0) /\
          post_history s N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_quiescent (Ctrl.cu_alloc s)
    | CtlFree1 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          post_history s N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s)
    | CtlFree2 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          post_history s N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s)
    | CtlSave =>
        exists (stor0 : Stor.t),
          Ctrl.cu_proto s = Ctrl.PLSave (Ctrl.init_save_proto s) /\
          Ctrl.cu_stor s = stor0 /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          post_history s N /\
          stored_sub s N
    end.


  (** [rep_inv_phase_wr s N] is the address-based, transitional form of
      [rep_inv_phase] (65-S1b, commit 2): the memory clause is
      forward-only and stated against the current net [N] via the
      processor's writer state ([mem_represents_wr0]), with no history
      ([H] / [fired] / [label_pres] / [post_history]), and every arm
      carries [alloc_live] for [N]. [N] is the pre-splice net up to
      [CtlReduce] and the post-splice net from [CtlApply] onward: the
      [CtlApply] arm is stated against the pre-splice net [N] (its
      witness pins the reducer result and the fired pair/rule), and
      the switch to [splice_at ... N a1 a2 r ba] happens at the
      [CtlApply] advance. The [CtlApply] [None] disjunct keeps [N] at
      the done advance. Commit 3 replaces [rep_inv_phase] by this
      definition. *)
  Definition rep_inv_phase_wr (s : t) (N : Net ctx.A) : Prop :=
    well_formed ctx.A (sys_arity reducer_cfg.S) N /\
    match Ctrl.cu_ctl s with
    | CtlIdle =>
        stored_sub s N /\
        alloc_quiescent (Ctrl.cu_alloc s) /\
        stor_quiescent (Ctrl.cu_stor s) /\
        mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
        alloc_live (Ctrl.cu_alloc s) N
    | CtlGet =>
        exists (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (rd0 : Rd.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLGet (fst (get_traj gst0 stor0 n)) /\
          Ctrl.cu_stor s = snd (get_traj gst0 stor0 n) /\
          gst0 = (CheckReady, NotLoaded, stor0, rd0) /\
          stored_sub_stor stor0 N /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N
    | CtlPrepare =>
        exists (p : nat * nat) (rd0 : Rd.t) (k : nat),
          Ctrl.cu_load s = iter Loader.step k (Loader.init p rd0) /\
          rd0 = Bridge.rd_of_wr (Processor.wr_state (Ctrl.cu_proc s)) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          stored_sub_excl s N p /\
          is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p) /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_live (Ctrl.cu_alloc s) N
    | CtlAlloc =>
        exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLAlloc (fst (alloc_traj ast0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (alloc_traj ast0 alloc0 n) /\
          ast0 = (CheckReady, Allocating (0, sizes, None), alloc0) /\
          alloc_quiescent alloc0 /\
          exists info, Rhs.out (Ctrl.cu_rhs s) = Some info /\
                       sizes = rsi_per_agent info /\
          exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
            Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2) /\
            exists (ba : nat) (p : nat * nat),
              pending_splice_wr pa1 pa2 ba N p /\
              stored_sub_excl s N p /\
              stor_quiescent (Ctrl.cu_stor s) /\
              mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
              alloc_live (Ctrl.cu_alloc s) N
    | CtlReduce =>
        exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat) (k : nat)
               (p : nat * nat),
          pending_splice_static_wr s pa1 pa2 ba k N p /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          stored_sub_excl s N p /\
          stor_quiescent (Ctrl.cu_stor s) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N
    | CtlApply =>
        exists (d : ApplyDesc ctx.A ctx.P) (wr0 : Wr.t) (st0 : Stor.t) (k : nat),
          Ctrl.cu_proc s = iter Processor.step k (Processor.init d wr0 st0) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          ((exists (rr : ReductionResult ctx.A ctx.P) (a1 a2 : nat)
                   (r : Rule ctx.A) (ba : nat)
                   (pa1 pa2 : PreparedAgent ctx.A ctx.P)
                   (alpha beta : ctx.A),
              Reducer.result (Ctrl.cu_red s) = Some rr /\
              d = Ctrl.result_to_apply_desc rr /\
              Reducer.reduce pa1 pa2 ba = Some rr /\
              sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r /\
              agent_label ctx.A N a1 = Some alpha /\
              agent_label ctx.A N a2 = Some beta /\
              pa_label pa1 = alpha /\
              pa_label pa2 = beta /\
              is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2)
           \/ (Reducer.result (Ctrl.cu_red s) = None /\
                d = mkApplyDesc nil nil))
    | CtlFree1 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             a < fst tg \/ fst tg + snd tg <= a) /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (ba : nat),
            N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r ba
    | CtlFree2 =>
        exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat),
          Ctrl.cu_proto s = Ctrl.PLFree (fst (free_traj frst0 alloc0 n)) /\
          Ctrl.cu_alloc s = snd (free_traj frst0 alloc0 n) /\
          frst0 = (CheckReady, FreePending tg, alloc0) /\
          alloc_quiescent alloc0 /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             a < fst tg \/ fst tg + snd tg <= a) /\
          stored_sub s N /\
          stor_quiescent (Ctrl.cu_stor s) /\
          exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (ba : nat),
            N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r ba
    | CtlSave =>
        exists (stor0 : Stor.t),
          Ctrl.cu_proto s = Ctrl.PLSave (Ctrl.init_save_proto s) /\
          Ctrl.cu_stor s = stor0 /\
          stor_quiescent stor0 /\
          alloc_quiescent (Ctrl.cu_alloc s) /\
          mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N /\
          alloc_live (Ctrl.cu_alloc s) N /\
          stored_sub s N /\
          exists (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (ba : nat),
            N = splice_at ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r ba
    end.

  Lemma rep_inv_wf (s : t) (N : Net ctx.A) :
    rep_inv_phase s N -> well_formed ctx.A (sys_arity reducer_cfg.S) N.
  Proof.
    unfold rep_inv_phase. intros [H _]. exact H.
  Qed.

  Lemma rep_inv_phase_wr_wf (s : t) (N : Net ctx.A) :
    rep_inv_phase_wr s N -> well_formed ctx.A (sys_arity reducer_cfg.S) N.
  Proof.
    unfold rep_inv_phase_wr. intros [H _]. exact H.
  Qed.

  (** ** Per-phase [step] evaluation laws (issue #92 S29b) *)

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
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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
           (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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
        (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)).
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
  (** ** Joint wiring laws (issue #92 S29b) *)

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
    intros Hctl Hproto Hstay.
    change (cu_sig s n) with (iter step n s).
    induction n as [| n' IH].
    - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
       cbn. split.
      + exact Hproto.
      + reflexivity.
    - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlGet).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       repeat (rewrite let_pair_eq in HIH).
       cbn in HIH.
       destruct HIH as [Hproto' Hstor'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlGet).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlGet).
       { unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         reflexivity. }
       (* [iter step (S n') s] = [iter step n' (step s)] (the [iter] recursion
          applies [step] to [s] FIRST) = [step (iter step n' s)] (commute) —
          the OUTER [step] redex. Rewritten with lemmas, not [cbn]: plain
          [cbn] does not syntactically iota-reduce this nested-recursive
          [iter] in Rocq 9.3, so [rewrite] would not find the subterm. *)
       rewrite (iter_S _ step n' s).
       rewrite (iter_comm _ step n' s).
       (* Zeta-reduce the outer let-PAIR: [cbv zeta] does NOT zeta-reduce
          let-pairs (only singleton lets) — [let_pair_eq] does. *)
       repeat (rewrite let_pair_eq).
       (* Evaluate [step (iter step n' s)] via [step_get_eval] (robust: avoids
          the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
       rewrite (step_get_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_get_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlPrepare], contradicting
            [Hstay (S n')] (the controller stays in [CtlGet] for all k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         change (cu_sig s (S n')) with (iter step (S n') s) in HstayS.
         (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
            n' s)] (the same state, via the [iter] recursion laws) so it
            matches [Hprep]. *)
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         (* [step_get_eval] + [Hdone = true]: [step (iter step n' s)] is the
            [CtlPrepare] state, so its controller phase is [CtlPrepare]. *)
         assert (Hprep : Ctrl.cu_ctl (step (iter step n' s)) = CtlPrepare).
         { rewrite (step_get_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hprep in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         rewrite Hstor'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         split.
         * reflexivity.
         * unfold Ctrl.PG.Rp.step.
           cbn.
           reflexivity.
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
    intros Hctl Hproto Hstay.
    change (cu_sig s n) with (iter step n s).
    induction n as [| n' IH].
    - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
      cbn. split.
      + exact Hproto.
      + reflexivity.
    - (* n = S n': step the IH state. *)
      assert (Hle : n' <= S n'). { lia. }
      assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlAlloc).
      { intros k Hk.
        pose proof (Hstay k) as Hk'.
        refine (Hk' _).
        lia. }
      pose proof (IH Hstay') as HIH.
      repeat (rewrite let_pair_eq in HIH).
      cbn in HIH.
      destruct HIH as [Hproto' Halloc'].
      assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlAlloc).
      { cbn in Hstay. exact (Hstay n' Hle). }
      (* cu_drive keeps the phase. *)
      assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlAlloc).
      { unfold Ctrl.cu_drive.
        cbn.
        rewrite Hctl'.
        rewrite Hproto'.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity. }
      (* [iter step (S n') s] = [iter step n' (step s)] (the [iter] recursion
         applies [step] to [s] FIRST) = [step (iter step n' s)] (commute) —
         the OUTER [step] redex. Rewritten with lemmas, not [cbn]: plain
         [cbn] does not syntactically iota-reduce this nested-recursive
         [iter] in Rocq 9.3, so [rewrite] would not find the subterm. *)
      rewrite (iter_S _ step n' s).
      rewrite (iter_comm _ step n' s).
      (* Zeta-reduce the outer let-PAIR: [cbv zeta] does NOT zeta-reduce
         let-pairs (only singleton lets) — [let_pair_eq] does. *)
      repeat (rewrite let_pair_eq).
      (* Evaluate [step (iter step n' s)] via [step_alloc_eval] (robust:
         avoids the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
      rewrite (step_alloc_eval (iter step n' s) Hph).
      destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
      + (* done = true: [step] advances to [CtlReduce], contradicting
           [Hstay (S n')] (the controller stays in [CtlAlloc] for all
           k <= n). *)
        exfalso.
        assert (HleS : S n' <= S n'). { lia. }
        pose proof (Hstay (S n') HleS) as HstayS.
        change (cu_sig s (S n')) with (iter step (S n') s) in HstayS.
        (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
           n' s)] (the same state, via the [iter] recursion laws) so it
           matches [Hnext]. *)
        rewrite (iter_S _ step n' s) in HstayS.
        rewrite (iter_comm _ step n' s) in HstayS.
        (* [step_alloc_eval] + [Hdone = true]: [step (iter step n' s)] is
           the [CtlReduce] state, so its controller phase is [CtlReduce]. *)
        assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlReduce).
        { rewrite (step_alloc_eval (iter step n' s) Hph).
          rewrite Hdone.
          cbn.
          reflexivity. }
        rewrite Hnext in HstayS.
        discriminate HstayS.
      + (* done = false: cu_step _ = cu_drive _. *)
        cbn.
        unfold Ctrl.cu_drive.
        cbn.
        rewrite Hctl'.
        rewrite Hproto'.
        cbn.
        rewrite Halloc'.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        split.
        * reflexivity.
        * unfold Ctrl.PA.Rp.step.
          cbn.
          reflexivity.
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
    intros Hctl Hproto Hstay.
    change (cu_sig s n) with (iter step n s).
    induction n as [| n' IH].
    - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
      cbn. split.
      + exact Hproto.
      + reflexivity.
    - (* n = S n': step the IH state. *)
      assert (Hle : n' <= S n'). { lia. }
      assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlFree1).
      { intros k Hk.
        pose proof (Hstay k) as Hk'.
        refine (Hk' _).
        lia. }
      pose proof (IH Hstay') as HIH.
      repeat (rewrite let_pair_eq in HIH).
      cbn in HIH.
      destruct HIH as [Hproto' Halloc'].
      assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlFree1).
      { cbn in Hstay. exact (Hstay n' Hle). }
      (* cu_drive keeps the phase. *)
      assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlFree1).
      { unfold Ctrl.cu_drive.
        cbn.
        rewrite Hctl'.
        rewrite Hproto'.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity. }
      (* [iter step (S n') s] = [iter step n' (step s)] (the [iter] recursion
         applies [step] to [s] FIRST) = [step (iter step n' s)] (commute) —
         the OUTER [step] redex. Rewritten with lemmas, not [cbn]: plain
         [cbn] does not syntactically iota-reduce this nested-recursive
         [iter] in Rocq 9.3, so [rewrite] would not find the subterm. *)
      rewrite (iter_S _ step n' s).
      rewrite (iter_comm _ step n' s).
      (* Zeta-reduce the outer let-PAIR: [cbv zeta] does NOT zeta-reduce
         let-pairs (only singleton lets) — [let_pair_eq] does. *)
      repeat (rewrite let_pair_eq).
      (* Evaluate [step (iter step n' s)] via [step_free1_eval] (robust:
         avoids the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
      rewrite (step_free1_eval (iter step n' s) Hph).
      destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
      + (* done = true: [step] advances to [CtlFree2], contradicting
           [Hstay (S n')] (the controller stays in [CtlFree1] for all
           k <= n). *)
        exfalso.
        assert (HleS : S n' <= S n'). { lia. }
        pose proof (Hstay (S n') HleS) as HstayS.
        change (cu_sig s (S n')) with (iter step (S n') s) in HstayS.
        (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
           n' s)] (the same state, via the [iter] recursion laws) so it
           matches [Hnext]. *)
        rewrite (iter_S _ step n' s) in HstayS.
        rewrite (iter_comm _ step n' s) in HstayS.
        (* [step_free1_eval] + [Hdone = true]: [step (iter step n' s)] is
           the [CtlFree2] state, so its controller phase is [CtlFree2]. *)
        assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlFree2).
        { rewrite (step_free1_eval (iter step n' s) Hph).
          rewrite Hdone.
          cbn.
          reflexivity. }
        rewrite Hnext in HstayS.
        discriminate HstayS.
      + (* done = false: cu_step _ = cu_drive _. *)
        cbn.
        unfold Ctrl.cu_drive.
        cbn.
        rewrite Hctl'.
        rewrite Hproto'.
        cbn.
        rewrite Halloc'.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        split.
        * reflexivity.
        * unfold Ctrl.PF.Rp.step.
          cbn.
          reflexivity.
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
    intros Hctl Hproto Hstay.
    change (cu_sig s n) with (iter step n s).
    induction n as [| n' IH].
    - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
      cbn. split.
      + exact Hproto.
      + reflexivity.
    - (* n = S n': step the IH state. *)
      assert (Hle : n' <= S n'). { lia. }
      assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlFree2).
      { intros k Hk.
        pose proof (Hstay k) as Hk'.
        refine (Hk' _).
        lia. }
      pose proof (IH Hstay') as HIH.
      repeat (rewrite let_pair_eq in HIH).
      cbn in HIH.
      destruct HIH as [Hproto' Halloc'].
      assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlFree2).
      { cbn in Hstay. exact (Hstay n' Hle). }
      (* cu_drive keeps the phase. *)
      assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlFree2).
      { unfold Ctrl.cu_drive.
        cbn.
        rewrite Hctl'.
        rewrite Hproto'.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity. }
      (* [iter step (S n') s] = [iter step n' (step s)] (the [iter] recursion
         applies [step] to [s] FIRST) = [step (iter step n' s)] (commute) —
         the OUTER [step] redex. Rewritten with lemmas, not [cbn]: plain
         [cbn] does not syntactically iota-reduce this nested-recursive
         [iter] in Rocq 9.3, so [rewrite] would not find the subterm. *)
      rewrite (iter_S _ step n' s).
      rewrite (iter_comm _ step n' s).
      (* Zeta-reduce the outer let-PAIR: [cbv zeta] does NOT zeta-reduce
         let-pairs (only singleton lets) — [let_pair_eq] does. *)
      repeat (rewrite let_pair_eq).
      (* Evaluate [step (iter step n' s)] via [step_free2_eval] (robust:
         avoids the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
      rewrite (step_free2_eval (iter step n' s) Hph).
      destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
      + (* done = true: [step] advances to [CtlSave], contradicting
           [Hstay (S n')] (the controller stays in [CtlFree2] for all
           k <= n). *)
        exfalso.
        assert (HleS : S n' <= S n'). { lia. }
        pose proof (Hstay (S n') HleS) as HstayS.
        change (cu_sig s (S n')) with (iter step (S n') s) in HstayS.
        (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
           n' s)] (the same state, via the [iter] recursion laws) so it
           matches [Hnext]. *)
        rewrite (iter_S _ step n' s) in HstayS.
        rewrite (iter_comm _ step n' s) in HstayS.
        (* [step_free2_eval] + [Hdone = true]: [step (iter step n' s)] is
           the [CtlSave] state, so its controller phase is [CtlSave]. *)
        assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlSave).
        { rewrite (step_free2_eval (iter step n' s) Hph).
          rewrite Hdone.
          cbn.
          reflexivity. }
        rewrite Hnext in HstayS.
        discriminate HstayS.
      + (* done = false: cu_step _ = cu_drive _. *)
        cbn.
        unfold Ctrl.cu_drive.
        cbn.
        rewrite Hctl'.
        rewrite Hproto'.
        cbn.
        rewrite Halloc'.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        split.
        * reflexivity.
        * unfold Ctrl.PF.Rp.step.
          cbn.
          reflexivity.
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
    intros Hctl Hproto Hstay.
    change (cu_sig s n) with (iter step n s).
    induction n as [| n' IH].
    - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
      cbn. split.
      + exact Hproto.
      + reflexivity.
    - (* n = S n': contradiction — [cu_step] in [CtlSave] always advances to
         [CtlIdle], so the controller cannot stay in [CtlSave] for a full
         step (contradicting [Hstay (S n')]). *)
      assert (Hle : n' <= S n'). { lia. }
      assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlSave).
      { intros k Hk.
        pose proof (Hstay k) as Hk'.
        refine (Hk' _).
        lia. }
      pose proof (IH Hstay') as HIH.
      repeat (rewrite let_pair_eq in HIH).
      cbn in HIH.
      destruct HIH as [Hproto' Hstor'].
      assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlSave).
      { cbn in Hstay. exact (Hstay n' Hle). }
      (* cu_drive keeps the phase. *)
      assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlSave).
      { unfold Ctrl.cu_drive.
        cbn.
        rewrite Hctl'.
        rewrite Hproto'.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity. }
      exfalso.
      assert (HleS : S n' <= S n'). { lia. }
      pose proof (Hstay (S n') HleS) as HstayS.
      change (cu_sig s (S n')) with (iter step (S n') s) in HstayS.
      (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
         n' s)] (the same state, via the [iter] recursion laws) so it
         matches [Hidle]. *)
      rewrite (iter_S _ step n' s) in HstayS.
      rewrite (iter_comm _ step n' s) in HstayS.
      (* [step_save_eval]: [step (iter step n' s)] is the [CtlIdle] state,
         so its controller phase is [CtlIdle]. *)
      assert (Hidle : Ctrl.cu_ctl (step (iter step n' s)) = CtlIdle).
      { rewrite (step_save_eval (iter step n' s) Hph).
        cbn.
        reflexivity. }
      rewrite Hidle in HstayS.
      discriminate HstayS.
  Qed.

  (**************************************************************************)
  (** ** The all-true corollaries (issue #92 S29c) *)

  (** [en_load_drives_loader]: the [CtlPrepare]/[PLNone] arm of [Ctrl.cu_drive]
      steps the loader, so when the loader is enabled at cycle [k] the driven
      loader is one [Loader.step] ahead. Proved by unfolding the enable (which
      pins the phase + proto to the driving arm) and the [cu_drive] match. The
      other parts' enables are analogous. *)
  Lemma en_load_drives_loader (s : t) (k : nat) :
    en_load s k = true ->
    Ctrl.cu_load (Ctrl.cu_drive (cu_sig s k)) =
      Loader.step (Ctrl.cu_load (cu_sig s k)).
  Proof.
    intro Hen.
    (* [unfold en_load in Hen] exposes the joint match over [cu_sig s k].
       [destruct ... eqn:Hph] re-normalizes [Hen], reducing the match to
       [false = true] in every non-driving arm ([try discriminate Hen] closes
       those); the driving arm is proved directly. *)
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
    Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s k)) =
      Processor.step (Ctrl.cu_proc (cu_sig s k)).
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
      loader by the gated waveform), the IH, and [Util.iter_comm]. The other
      parts' corollaries are analogous. *)
  Lemma wiring_all_true_load (s : t) (n : nat)
      (Hen : forall j, j < n -> en_load s j = true) :
    load_sig s n = iter Loader.step n (Ctrl.cu_load s).
  Proof.
    induction n as [| n' IH].
    - unfold load_sig. rewrite Rtl.reg_en_0. reflexivity.
    - unfold load_sig.
      rewrite Rtl.reg_en_spec.
      assert (Hen' : en_load s n' = true). { apply Hen. lia. }
      rewrite Hen'. cbn.
      unfold load_cand.
      assert (Hdrive : Ctrl.cu_load (Ctrl.cu_drive (cu_sig s n'))
                     = Loader.step (Ctrl.cu_load (cu_sig s n'))).
      { apply (en_load_drives_loader s n'). exact Hen'. }
      rewrite Hdrive.
      rewrite (Util.iter_comm _ Loader.step n' (Ctrl.cu_load s)).
      f_equal.
      assert (Hstay : forall j, j <= n' ->
                      Ctrl.cu_ctl (iter step j s) = CtlPrepare).
      { intros j Hj.
        assert (Henj : en_load s j = true) by (apply Hen; lia).
        unfold en_load, cu_sig, Ltl.trace_of_step in Henj.
        destruct (Ctrl.cu_ctl (iter step j s)) eqn:E;
          destruct (Ctrl.cu_proto (iter step j s)) eqn:P;
          simpl in Henj; try discriminate Henj; reflexivity. }
      rewrite (wiring_load s n' Hstay).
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
    proc_sig s n = iter Processor.step n (Ctrl.cu_proc s).
  Proof.
    induction n as [| n' IH].
    - unfold proc_sig. rewrite Rtl.reg_en_0. reflexivity.
    - unfold proc_sig.
      rewrite Rtl.reg_en_spec.
      assert (Hen' : en_proc s n' = true). { apply Hen. lia. }
      rewrite Hen'. cbn.
      unfold proc_cand.
      assert (Hdrive : Ctrl.cu_proc (Ctrl.cu_drive (cu_sig s n'))
                     = Processor.step (Ctrl.cu_proc (cu_sig s n'))).
      { apply (en_proc_drives_processor s n'). exact Hen'. }
      rewrite Hdrive.
      rewrite (Util.iter_comm _ Processor.step n' (Ctrl.cu_proc s)).
      f_equal.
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
