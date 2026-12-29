(**
 * Reducer — the abstract reducer interface (signature only).
 *
 * This module defines the **abstract reducer** — the interface that computes
 * the *abstract* splice of an interaction: **one interface, swappable
 * internals**. The machine is a functor over [ReducerSig], and different
 * implementations (a [raw_splice]-based reducer, ...) plug in without changing
 * the machine. **The concrete splice algorithm is an implementation detail** —
 * it is how an implementation discharges the contract, not part of it.
 *
 * **The reducer's role — the *what*, not the *where*.** The reducer computes
 * the *abstract* splice (the what); the allocator (#45, [AllocatorSig]) is
 * the *where* (the placement). The membrane between them is the [SpliceDesc]
 * delta (DECIDE-12): the reducer emits the delta ([ReductionResult]); the
 * allocator consumes it.
 *
 * **The pure core — the *what* — is a single pure operation.** [reduce :
 * PreparedAgent -> PreparedAgent -> nat -> option (ReductionResult A P)] is a
 * single pure, stateless operation (no state, unlike the allocator's
 * free-list). The reducer **as a whole** is a **clocked machine** (DECIDE-R8):
 * it carries **opaque local** state (the phase + in-flight data — the active
 * pair, the agent range base, intermediate results), **not** global state — it
 * never sees the net/memory/stack. The pure core is kept; the machine is
 * added.
 *
 * **The machine, the *how*.** Mirroring the [AllocatorSig] pattern (opaque
 * state + windows + laws), the machine block is: [state] (the **opaque** local
 * machine state); [init] (creates the initial state from the active pair +
 * range base, **baked in** so [step] needs no per-cycle input); [step]
 * (advances the machine by one cycle); the windows [busy] (a reduction is
 * in flight), [done] (the in-flight pair is handled), [result] (the reduction
 * result, when reduced), and [cycle_bound] (the uniform bound on the cycles
 * to [done]); and the [progress] law (a [Parameter] every implementation
 * proves: from any busy state, the in-flight pair is handled within
 * [cycle_bound] cycles).
 *
 * **DECIDE-R7 — local refinement.** The reducer's refinement is *local*: the
 * delta ([ReductionResult]) is aligned with the rule's RHS + interface,
 * captured by the **six laws**. The reducer is **local**
 * — in = active pair + range base, out = the delta; it **never sees** the
 * net/memory/stack (no global state). The global [raw_splice]-based
 * [soundness] law is **out of the reducer's contract** — it is a property of
 * the *composition* (reducer + global state update). This **resolves** the
 * [view]/[apply] glue ⚑ point from #46 (no glue is needed because the
 * refinement is local).
 *
 * **DECIDE-R8 — clock + progress pinned on [ReducerSig].** The clock domain is
 * pinned on the interface via the [ClockCfg] module-type parameter
 * ([clk.dom : ClockDomain]) — every inhabitant is clock-parametrized (A4:
 * clock domains are first-class parameters, never globals); it is the same
 * [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
 * reg_init, fsm_at). (A bare [ClockDomain] record cannot be a module-type
 * parameter directly, so it is packaged in [ClockCfg], defined in
 * [ClockDomain] and shared with the allocator.) [progress] is a **Parameter**
 * — every inhabitant
 * must *prove* it; it is **per-pair** (the reducer's responsibility is one
 * active pair) and **uniformly bounded** (within [cycle_bound] cycles, a bound
 * computable from the state).
 *
 * **DECIDE-R9 — [ReducerCfg] → [ReducerParams] rename.** The abstract
 * [ReducerParams] (module type) is renamed from [ReducerCfg] to kill the name
 * collision with [Datapath]'s concrete [ReducerCfg A] record. The two are
 * different things (abstract interface config vs. concrete machine config) and
 * must not share a name.
 *
 * **The prepared agent = the full decoded agent.** [PreparedAgent] (defined
 * in [LamaGraph.Arch.Agent], shared with the active-pairs loader, #51)
 * preserves **all** information of the current agent encoding: the recovered
 * label (for rule lookup), the payload ([k] bits), and the port fields (main
 * port index 0 + aux ports indices [1..r]). The boundary (for the rewiring)
 * is derived from the aux port fields' connection targets [(pf_addr,
 * pf_port)] = a [port_ref] (DECIDE-R5/R6); the boundary vocabulary
 * ([aux_target] / [boundary_targets] / [connected_boundary]) also lives in
 * [LamaGraph.Arch.Agent].
 *
 * **The result = the 2-field delta.** [ReductionResult] is the [SpliceDesc]
 * membrane (DECIDE-12): the new nodes — concrete ids from the agent range,
 * as **full symmetric agents** — and the interface rewiring (pairs of
 * old→new [port_ref], **plus** the RHS wire connections — the wires are
 * **unified with the rewiring**, P10: a RHS wire is a direct port-to-port
 * connection in the interface, not an independent addressed entity). **No
 * [freed] field** (DECIDE-R2): the reducer reports success/error only; the
 * out-of-reducer machinery decides free/keep. **No separate wires field**
 * (P10): the wires are unified with the rewiring.
 *
 * **Range base aligned with the allocator.** The agent range is a base
 * ([bases] : [list nat]), one granted base per RHS agent, in allocation order, aligned with the allocator's [AOk base] (DECIDE-R3). Count:
 * [n_agents] (agent range), computed from the rule's RHS. (The wire range base
 * [bw] is gone — P10: the wires are unified with the rewiring, so there is no
 * separate wire range.)
 *
 * **Layering.** [Reducer] sits in [Arch] (the concrete layer). It depends on
 * [LamaGraph.INet.Net], [LamaGraph.INet.Agent], [LamaGraph.Arch.Agent],
 * [LamaGraph.Arch.ClockDomain], [LamaGraph.Arch.ComputeUnitContext], and
 * [LamaGraph.Arch.Util]. This is the
 * correct dependency direction (Arch → INet; Arch → Arch). Unlike the
 * allocator, it is **not** Stdlib-only.
 *
 * **The contract (six laws + the [progress] law + the [corr_reduce]
 * correspondence law).** Every implementation of [ReducerSig] must prove the
 * six laws (the **local refinement**, DECIDE-R7), the [progress] law, and the
 * [corr_reduce] correspondence law:
 * * [reduce_rule] — [reduce ... = Some res] implies a rule exists for the two
 *   labels.
 * * [result_nodes] — the nodes are the RHS agents (labels in order, distinct
 *   ids, ids drawn from [bases]).
 * * [rewire_old] — the old→new pairs' old endpoints are exactly the connected
 *   boundary ports of the two prepared agents, in boundary order.
 * * [rewire_new] — the old→new pairs' new endpoints' port numbers match the
 *   rule's interface ([agent_flat (ru_conn r)], the RHS ports of the unified
 *   interface) in order, and their agent ids are in the
 *   agent range.
 * * [result_ports] — the port fields of the new agents are pinned by the
 *   rewiring: a port field is connected iff its endpoint is paired in
 *   [rr_rewire] (in either order), disconnected otherwise.
 * * [rewire_wires] — the new→new pairs (both endpoints in the fresh range) are
 *   the RHS wire connections: symmetric and distinct.
 * * [progress] — from any busy state, the in-flight pair is handled within
 *   [cycle_bound] cycles (per-pair, uniform bound).
 * * [corr_reduce] — from the initial state, the in-flight pair is handled
 *   within [cycle_bound] cycles, and at that cycle the [result] window equals
 *   the pure core [reduce] (the machine↔core refinement, P1).
 *
 * The global [raw_splice]-based [soundness] law is **out of the reducer's
 * contract** (DECIDE-R7): it is a property of the *composition* (reducer +
 * global state update), not of the reducer. The [view]/[apply] glue ⚑ point it
 * gated is **resolved** — no glue is needed because the refinement is local.
 *
 * **What is NOT the reducer's job.** No pre-allocation, no orientation, no
 * freeing, no I/O, and **no global state** (no net/memory/stack) — it does
 * carry **opaque local** machine state (the phase + in-flight data). The
 * **global state update** (applying the delta to the net) is also out of the
 * reducer's job; it belongs to the *composition*.
 *
 * **⚑ Points for future discussion / investigation** (explicitly open, NOT
 * locked): the placement bijection; the range type (plain [nat] base vs the
 * allocator's [AllocRes]); the orientation criterion. The [soundness] glue
 * ([view]/[apply]) is **resolved** by DECIDE-R7 (no longer a ⚑ point).
 *
 * **Deferred scope (out of this module).** The concrete machine
 * implementation (the [raw_splice]-based reducer: the pure core + the machine
 * block); the out-of-reducer machinery (pre-allocation, orientation, free/keep,
 * and the global state update); the global [raw_splice]-based [soundness] (out
 * of the reducer's contract per DECIDE-R7); the machine composition. The
 * signature's satisfiability is established when an implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.Arch.ClockDomain.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.Rtl.
Require Import LamaGraph.Arch.Ltl.
Require Import LamaGraph.Arch.LtlTac.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Net.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** Boolean membership for [port_ref] *)

(** [inb_port_ref e l] is the **boolean membership** test: [true] iff [e] is an
    element of [l]. It is the [bool]-valued counterpart of [In] (a [Prop]),
    needed to drive [filter] in the rewiring laws — the old→new / new→new
    distinction is by membership in [connected_boundary] (a [list port_ref]). *)
Definition inb_port_ref (e : port_ref) (l : list port_ref) : bool :=
  existsb (fun x : port_ref => andb (Nat.eqb (fst x) (fst e)) (Nat.eqb (snd x) (snd e))) l.

(**************************************************************************)
(** ** The reduction result *)

(** [ReductionResult A P] is the **reduction result** — the 2-field delta (the
    [SpliceDesc] membrane, DECIDE-12) that the reducer emits and the processor
    consumes:
    * [rr_nodes] — the new nodes: the rule's RHS agents, each a **full
      symmetric agent**, paired with a concrete id from the pre-allocated
      agent range;
    * [rr_rewire] — the interface rewiring: pairs of (old [port_ref], new
      [port_ref]) redirecting the surviving agents' connections, **plus** the
      RHS wire connections (pairs of new [port_ref], new [port_ref]) — the
      wires are **unified with the rewiring** (P10: a RHS wire is a direct
      port-to-port connection in the interface, not an independent addressed
      entity).
    **No [freed] field** (DECIDE-R2): the reducer reports success/error only;
    the out-of-reducer machinery decides free/keep. **No separate wires field**
    (P10): the wires are unified with the rewiring. *)
Record ReductionResult (A : Type) (P : EncParams) := mkReductionResult {
  rr_nodes  : list (nat * PreparedAgent A P);
  rr_rewire : list (port_ref * port_ref)
}.

(* [A] and [P] are recoverable from a [ReductionResult] (through
   [rr_nodes : list (nat * PreparedAgent A P)]), so make them implicit in the
   projections and the constructor. *)
Arguments rr_nodes {A P} _.
Arguments rr_rewire {A P} _.
Arguments mkReductionResult {A P} _ _.

(**************************************************************************)
(** ** The reducer configuration and interface *)

(** [ReducerParams ctx] packages the reducer-specific parameter of the
    reducer interface: the interaction system [S] (over the label type
    [ctx.A]). The label type [A] and the encoding [P] come from the shared
    compute-unit context [ctx] ([ComputeUnitContext]) — they are **not**
    projections of this module (Option C, task #92: the composition
    instantiates the context once and passes it to every component, so
    [A]/[P] are shared by construction). It is a **module type** (rather than
    a record) because [ReducerSig] is parameterized by it, and Rocq
    module-type parameters must be module types (a module type cannot be
    parameterized directly by terms such as [A : Type]). Renamed from
    [ReducerCfg] (DECIDE-R9) to kill the name collision with [Datapath]'s
    concrete [ReducerCfg A] record. A concrete configuration is a module
    providing the parameter, e.g. [Module MyCtx : ComputeUnitContext.
    Definition A := nat. Definition P := .... End MyCtx.] followed by
    [Module MyCfg : ReducerParams MyCtx. Definition S := .... End MyCfg.]. *)
Module Type ReducerParams (ctx : ComputeUnitContext).
  (** The interaction system (over the context's label type [ctx.A]). *)
  Parameter S : System ctx.A.
End ReducerParams.

(** [ReducerSig clk ctx cfg] is the **abstract reducer** for the clock domain
    [clk.dom], the shared compute-unit context [ctx] (the label type [ctx.A]
    and the encoding [ctx.P]), and the configuration [cfg] (the interaction
    system [cfg.S] over [ctx.A]): one interface,
    swappable internals. An implementation provides the **pure core** — the
    single pure operation [reduce] and proofs of the six contract laws (the
    **local refinement**, DECIDE-R7) — and the **machine** (DECIDE-R8): the
    opaque state [state], the operations [init] / [step], the windows [busy] /
    [done] / [result] / [cycle_bound], and the proof of the [progress] law.
    The concrete splice algorithm is an implementation detail — it is how an
    implementation discharges the contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
      reg_init, fsm_at).
    * [ctx : ComputeUnitContext] is the **shared compute-unit context**
      (Option C, task #92): the label type [ctx.A] and the encoding [ctx.P]
      are shared by construction with the other components of the compute
      unit — the composition instantiates the context once and passes it to
      every component.
    * The **pure core is kept** (A1: [reduce] stays pure and time-free); the
      **machine is added** (the per-cycle trajectory, A1/A2/A3). The machine
      state is **local** (phase + in-flight data), **not** global — the
      reducer never sees the net/memory/stack.
    * The **out-of-reducer machinery** — pre-allocation of the fresh-id ranges,
      orientation of the active pair, the free/keep decision on failure, and
      the global state update — is **not** part of this interface.
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (types, operations, and the law statements) are all
      [Parameter]s — an implementing module supplies the definitions and the
      proofs. *)
Module Type ReducerSig (clk : ClockCfg) (ctx : ComputeUnitContext) (cfg : ReducerParams ctx).

  (** [reduce pa1 pa2 bases] is the **reduction**: it accepts the two prepared
      agents (the oriented active pair) and the list of pre-allocated agent
      bases ([bases], one per RHS agent, in allocation order) — and returns
      the result. [None] on no-rule (or an
      insufficient range). (The wire range base [bw] is gone — P10: the wires
      are unified with the rewiring, so there is no separate wire range.) *)
  Parameter reduce : PreparedAgent ctx.A ctx.P -> PreparedAgent ctx.A ctx.P
               -> list nat
               -> option (ReductionResult ctx.A ctx.P).

  (**************************************************************************)
  (** ** The contract — the six laws *)

  (** **Law 1 — reduce_rule.** If [reduce pa1 pa2 bases] succeeds, then a rule
      exists for the two labels: there is an [r] with
      [sys_rules cfg.S (pa_label pa1) (pa_label pa2)] = [Some r]. *)
  Parameter reduce_rule : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
        (res : ReductionResult ctx.A ctx.P),
    reduce pa1 pa2 bases = Some res ->
      exists r : Rule ctx.A, sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r.

  (** **Law 1b — reduce_complete (65-S4).** A rule for the pair guarantees
      the reducer produces a result: without it the CU could cycle
      Idle→…→Idle with no splice. *)
  Parameter reduce_complete : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat) (r : Rule ctx.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    exists res, reduce pa1 pa2 bases = Some res.

  (** **Law 2 — result_nodes.** If the rule for the pair is [r] and
      [reduce pa1 pa2 bases] succeeds with [res], then the nodes are the RHS
      agents: the same count as [bases], the same **labels** in order (read
      off the full agents via [pa_label]), distinct ids, and ids drawn from
      [bases]. *)
  Parameter result_nodes : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
        (res : ReductionResult ctx.A ctx.P) (r : Rule ctx.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 bases = Some res ->
      length (rr_nodes res) = length bases /\
      map (fun p : nat * PreparedAgent ctx.A ctx.P => pa_label (snd p)) (rr_nodes res)
        = map snd (nt_agents (ru_rhs r)) /\
      NoDup (map fst (rr_nodes res)) /\
      forall p, In p (rr_nodes res) -> In (fst p) bases.

  (** **Law 2b — result_nodes_at (65-T9).** The positional form of
      [result_nodes]: the [i]-th RHS agent [(x, la)] is placed at the
      [i]-th granted base [b] in [rr_nodes], with a prepared agent of the
      same label. This is the address scheme [splice_at] uses for its new
      agents, so [apply] writes decode exactly at the [splice_at] agent
      addresses (consumer: 65-S1b [apply_entry]). *)
  Parameter result_nodes_at : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
        (res : ReductionResult ctx.A ctx.P) (r : Rule ctx.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 bases = Some res ->
      forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
        nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
        nth_error bases i = Some b ->
        exists pa, In (b, pa) (rr_nodes res) /\ pa_label pa = la.

  (** **Law 2c — result_nodes_bases (65-T9).** The granted bases list has
      exactly one base per RHS agent: its length is the number of RHS
      agents. *)
  Parameter result_nodes_bases : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P)
        (bases : list nat) (res : ReductionResult ctx.A ctx.P) (r : Rule ctx.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 bases = Some res ->
    length bases = length (nt_agents (ru_rhs r)).

  (** **Law 3 — rewire_old.** If [reduce pa1 pa2 bases] succeeds with [res], then
      the **old→new** pairs' old endpoints are exactly the connected boundary
      ports of the two prepared agents, in boundary order. (The old→new pairs
      are those whose old endpoint is in [connected_boundary]; the new→new
      pairs' first endpoints — new agents — are filtered out.) *)
  Parameter rewire_old : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
        (res : ReductionResult ctx.A ctx.P),
    reduce pa1 pa2 bases = Some res ->
      filter (fun e : port_ref => inb_port_ref e (connected_boundary ctx.A ctx.P pa1 pa2))
             (map fst (rr_rewire res))
        = connected_boundary ctx.A ctx.P pa1 pa2.

  (** **Law 4 — rewire_new.** If the rule for the pair is [r] and
      [reduce pa1 pa2 bases] succeeds with [res], then the **old→new** pairs' new
      endpoints match the rule's interface: their port numbers are
      [agent_flat (ru_conn r)] (the RHS ports of the unified interface)
      in order, and their agent ids are drawn from [bases]. (The old→new pairs are those whose old
      endpoint is in [connected_boundary].) *)
  Parameter rewire_new : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
        (res : ReductionResult ctx.A ctx.P) (r : Rule ctx.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 bases = Some res ->
      let onb := connected_boundary ctx.A ctx.P pa1 pa2 in
      let o2n := filter (fun p : port_ref * port_ref => inb_port_ref (fst p) onb) (rr_rewire res) in
        map port_of (map snd o2n) = map port_of (agent_flat ctx.A (ru_conn r)) /\
        forall e, In e (map snd o2n) ->
          In (agent_of e) bases.

  (** **Law 5 — result_ports.** If [reduce pa1 pa2 bases] succeeds with [res],
      then the **port fields** of the new agents are pinned by the rewiring:
      for each new agent [(id, pa)] in [rr_nodes] and each port index [i]
      ([i < length (pa_ports pa)]), the port field at index [i] is connected to
      exactly the endpoint paired with [(id, i)] in [rr_rewire] (in either
      order), and disconnected otherwise. This is what lets the composition's
      soundness proof reconstruct the connections. *)
  Parameter result_ports : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
        (res : ReductionResult ctx.A ctx.P),
    reduce pa1 pa2 bases = Some res ->
      forall (id : nat) (pa : PreparedAgent ctx.A ctx.P) (i : nat),
        In (id, pa) (rr_nodes res) -> i < length (pa_ports pa) ->
          match aux_target (nth i (pa_ports pa) (mkPortField false 0 0 0)) with
          | Some z => In ((id, i), z) (rr_rewire res) \/ In (z, (id, i)) (rr_rewire res)
          | None   => ~ exists z : port_ref,
                        In ((id, i), z) (rr_rewire res) \/ In (z, (id, i)) (rr_rewire res)
          end.

  (** **Law 6 — rewire_wires.** If the rule for the pair is [r] and
      [reduce pa1 pa2 bases] succeeds with [res], then the **new→new** pairs (both
      endpoints' agents drawn from [bases]) are the RHS wire connections: both
      endpoints' agent ids are drawn from [bases], the pairs are **symmetric**
      (if [(y1, y2)] is present so is [(y2, y1)]), and **distinct** (no
      duplicate pair). (The new→new pairs are those whose first endpoint is not
      in [connected_boundary]. This law states the structural properties
      **without** referencing the math model's wires — the math-model cleanup is
      a separate task.) *)
  Parameter rewire_wires : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat)
        (res : ReductionResult ctx.A ctx.P) (r : Rule ctx.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 bases = Some res ->
      let onb := connected_boundary ctx.A ctx.P pa1 pa2 in
      let n2n := filter (fun p : port_ref * port_ref => negb (inb_port_ref (fst p) onb)) (rr_rewire res) in
        (forall p, In p n2n ->
           In (agent_of (fst p)) bases /\ In (agent_of (snd p)) bases) /\
        (forall p, In p n2n -> In (snd p, fst p) n2n) /\
        NoDup n2n.

  (**************************************************************************)
  (** ** The machine — the *how* — added (DECIDE-R8) *)

  (** [state] is the reducer's **opaque machine state**. It is **local**: it
      carries the phase + in-flight data (the active pair, the agent bases,
      intermediate results), **not** the net/memory/stack. Its layout is
      an implementation detail; the only windows into it are [busy] / [done] /
      [result] / [cycle_bound]. (Mirrors the [AllocatorSig] opaque-state
      pattern.) *)
  Parameter state : Type.

  (** [init pa1 pa2 bases] creates the **initial state** from the active pair
      ([pa1], [pa2]) and the list of pre-allocated agent bases ([bases]). The pair
      and the bases are **baked into** the state, so [step] needs no
      per-cycle input. (The wire range base [bw] is gone — P10: the wires are
      unified with the rewiring, so there is no separate wire range.) *)
  Parameter init : PreparedAgent ctx.A ctx.P -> PreparedAgent ctx.A ctx.P
               -> list nat -> state.

  (** [step s] advances the machine by **one cycle**: the next state after
      [s]. It is the per-cycle transition (A2: state changes only by an
      explicit step; there is no implicit "the step takes N cycles"). *)
  Parameter step : state -> state.

  (** [busy s] is [true] iff a reduction is **in flight** in the state [s]
      (a window into the state, cf. [AllocatorSig.is_free]). *)
  Parameter busy : state -> bool.

  (** [done s] is [true] iff the in-flight pair is **handled** in the state
      [s] (reduced/freed or kept/pushed-back). *)
  Parameter done : state -> bool.

  (** [result s] is the **reduction result** in the state [s]: [Some res] when
      the in-flight pair has been **reduced** (the delta is available), [None]
      otherwise (still in flight, or the pair was kept/pushed-back on
      no-rule). It is the window that ties the machine's output to the pure
      core [reduce] (the correspondence law is added in S5). *)
  Parameter result : state -> option (ReductionResult ctx.A ctx.P).

  (** [cycle_bound s] is the **uniform bound** on the number of cycles to
      [done], computable from the state [s]. *)
  Parameter cycle_bound : state -> nat.

  (** **init_busy.** A freshly seeded reducer is busy (consumer: 65-T3 entry
      [well_configured], 65-S1/S2). *)
  Parameter init_busy : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat),
    busy (init pa1 pa2 bases) = true.

  (** **init_done_false.** A freshly seeded reducer is not done yet
      (consumer: 65-T3 entry [well_configured], 65-S1/S2). *)
  Parameter init_done_false : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat),
    done (init pa1 pa2 bases) = false.

  (** **init_result_none.** A freshly seeded reducer has no result yet
      (consumer: 65-T3 entry [well_configured], 65-S1/S2). *)
  Parameter init_result_none : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat),
    result (init pa1 pa2 bases) = None.

  (** **init_cycle_bound.** Uniform cap on [cycle_bound] at seeded
      initial states (consumer: 65-T3 [global_cycle_bound] caps, 65-S1/S2). *)
  Parameter init_cycle_bound : nat.

  Parameter cycle_bound_init : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat),
    cycle_bound (init pa1 pa2 bases) <= init_cycle_bound.

  (**************************************************************************)
  (** ** The progress law *)

  (** **progress.** From any **busy** state [s] ([busy s = true]), the
      in-flight pair is **handled** within [cycle_bound s] cycles: there is an
      [n <= cycle_bound s] with [done (iter step n s) = true]. It is
      **per-pair** (the reducer's responsibility is one active pair) and
      **uniformly bounded** (the bound is computable from the state). A
      [Parameter] every implementation must prove (A10: progress is a
      predicate on the state). *)
  Parameter progress : forall (s : state),
    busy s = true -> exists n, n <= cycle_bound s /\ done (iter step n s) = true.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress law (issue #92, S22) *)

  (** [sig_state s] is the **state waveform** of the reducer from the start
      state [s]: the [Rtl.sig] trajectory of the input-independent step
      [fun st _ => step st] driven by the constant [tt] input — a named
      instance of the one sequential primitive [unfold] (A2/A3). It is a
      [Definition] over the [step] [Parameter], so every implementation
      inherits the waveform; the guardrail is the unfold law below. *)
  Definition sig_state (s : state) : Rtl.sig state :=
    unfold s (fun st _ => step st) (sig_const tt).

  (** The waveform is the [iter] trajectory: [sig_state s k = iter step k s]
      (via [sig_iter], S21). This is what lets the folded law below be
      discharged from the unfolded [progress] [Parameter]. *)
  Lemma sig_state_iter : forall (s : state) (k : nat),
    sig_state s k = iter step k s.
  Proof. intros s k. unfold sig_state. apply sig_iter. Qed.

  (** The base unfold law: the waveform starts at [s]. *)
  Lemma sig_state_0 : forall (s : state), sig_state s 0 = s.
  Proof. intro s. rewrite sig_state_iter. reflexivity. Qed.

  (** The step unfold law: the waveform advances by one [step] per cycle. *)
  Lemma sig_state_step : forall (s : state) (k : nat),
    sig_state s (S k) = step (sig_state s k).
  Proof.
    intros s k. rewrite !sig_state_iter.
    rewrite (iter_step _ step k s). reflexivity.
  Qed.

  (** **progress_sig.** The **folded** form of [progress]: from a busy start
      state [s], the [done] window holds at some cycle within [cycle_bound s]
      on the [sig_state] waveform — stated as a [LeadsTo] over [Rtl.sig Prop]
      (triggered at cycle [0] by [busy s = true]), so the [Ltl]/[LtlTac] layer
      fires on it (S30's global law is a [LeadsTo_trans] chain over these local
      laws). Derived from the unfolded [progress] [Parameter] via
      [sig_state_iter] — no new guardrail is imposed on implementations. *)
  Lemma progress_sig : forall (s : state), busy s = true ->
    LeadsTo (cycle_bound s)
      (fun k => k = 0 /\ busy s = true)
      (fun k => done (sig_state s k) = true).
  Proof.
    intros s Hbusy. ltl_leadsto. destruct Hphi as [Hk0 _]. subst k.
    destruct (progress s Hbusy) as [n [Hn Hdone]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hdone.
  Qed.

  (** [done_sticky]: once [done] is [true], it stays [true] under [step]
      (handling is latched: a handled pair stays handled). This makes the
      [done] predicate on the [step] trajectory monotone, which the
      composition's per-phase progress argument (the [CtlReduce -> CtlApply]
      transition bound) needs. (Mirrors [LoaderSig.out_sticky].) *)
  Parameter done_sticky : forall (s : state),
    done s = true -> done (step s) = true.

  (**************************************************************************)
  (** ** The correspondence law (P1) *)

  (** **corr_reduce.** From the initial state [init pa1 pa2 bases], there is a
      cycle [k] within [cycle_bound (init pa1 pa2 bases)] at which the machine has
      **handled** the in-flight pair ([done = true]), and at [k] the [result]
      window equals the pure core [reduce pa1 pa2 bases] (**propositional
      equality**). This is the machine↔core refinement: the machine is a
      clocked version of the pure core. *)
  Parameter corr_reduce : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat),
    exists k, k <= cycle_bound (init pa1 pa2 bases) /\
      done (iter step k (init pa1 pa2 bases)) = true /\
      result (iter step k (init pa1 pa2 bases)) = reduce pa1 pa2 bases.

  (** **corr_reduce_done.** At any [done] iterate from [init], the [result]
      window equals the pure core [reduce] (consumer: 65-S1/S2 stay/advance
      lemmas, 65-S5 packaging). *)
  Parameter corr_reduce_done : forall (pa1 pa2 : PreparedAgent ctx.A ctx.P) (bases : list nat) (k : nat),
    done (iter step k (init pa1 pa2 bases)) = true ->
    result (iter step k (init pa1 pa2 bases)) = reduce pa1 pa2 bases.

  (** **result_stable.** The [result] window is unchanged by [step] once
      [done] (consumer: 65-S1/S2 stay/advance lemmas, 65-S5 packaging). *)
  Parameter result_stable : forall (s : state),
    done s = true -> result (step s) = result s.

  (* **The global [soundness] law — out of the reducer's contract
     (DECIDE-R7).** The load-bearing law — viewing the two prepared agents as
     an active pair [(a1, a2)] in a well-formed net [N], applying the result
     to [N] yields a net isomorphic to
     [LamaGraph.INet.Rewrite.raw_splice ctx.A (sys_arity cfg.S) N a1 a2 r] —
     is a property of the *composition* (reducer + global state update), **not**
     of the reducer. The refinement is **local** (the six laws above), so the
     [view]/[apply] glue ⚑ point it gated is **resolved**: no glue is needed.
     The law is stated where the composition is built. *)

End ReducerSig.
