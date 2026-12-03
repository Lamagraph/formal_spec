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
 * PreparedAgent -> PreparedAgent -> nat -> nat -> option ReductionResult] is a
 * single pure, stateless operation (no state, unlike the allocator's
 * free-list). The reducer **as a whole** is a **clocked machine** (DECIDE-R8):
 * it carries **opaque local** state (the phase + in-flight data — the active
 * pair, the range bases, intermediate results), **not** global state — it
 * never sees the net/memory/stack. The pure core is kept; the machine is
 * added.
 *
 * **The machine, the *how*.** Mirroring the [AllocatorSig] pattern (opaque
 * state + windows + laws), the machine block is: [state] (the **opaque** local
 * machine state); [init] (creates the initial state from the active pair +
 * range bases, **baked in** so [step] needs no per-cycle input); [step]
 * (advances the machine by one cycle); the windows [busy] (a reduction is
 * in flight), [done] (the in-flight pair is handled), and [cycle_bound] (the
 * uniform bound on the cycles to [done]); and the [progress] law (a
 * [Parameter] every implementation proves: from any busy state, the in-flight
 * pair is handled within [cycle_bound] cycles).
 *
 * **DECIDE-R7 — local refinement.** The reducer's refinement is *local*: the
 * delta ([ReductionResult]) is aligned with the rule's RHS + interface,
 * captured by the **five laws** (unchanged from #46). The reducer is **local**
 * — in = active pair + range bases, out = the delta; it **never sees** the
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
 * parameter directly, so it is packaged in [ClockCfg], mirroring the
 * [ReducerParams] pattern.) [progress] is a **Parameter** — every inhabitant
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
 * **The prepared agent = the full decoded agent.** [PreparedAgent] preserves
 * **all** information of the current agent encoding: the recovered label (for
 * rule lookup), the payload ([k] bits), and the port fields (main port index
 * 0 + aux ports indices [1..r]). The boundary (for the rewiring) is derived
 * from the aux port fields' connection targets [(pf_addr, pf_port)] = a
 * [port_ref] (DECIDE-R5/R6).
 *
 * **The result = the 3-field delta.** [ReductionResult] is the [SpliceDesc]
 * membrane (DECIDE-12): the new nodes (concrete ids from the agent range), the
 * new wires (concrete wire-end ids from the wire range), and the interface
 * rewiring (pairs of old→new [port_ref]). **No [freed] field** (DECIDE-R2):
 * the reducer reports success/error only; the out-of-reducer machinery decides
 * free/keep.
 *
 * **Range bases aligned with the allocator.** Each range is a base ([nat]),
 * aligned with the allocator's [AOk base] (DECIDE-R3). Counts: [n_agents]
 * (agent range), [2·n_wires] (wire range), computed from the rule's RHS.
 *
 * **Layering.** [Reducer] sits in [Arch] (the concrete layer). It depends on
 * [LamaGraph.INet.Net], [LamaGraph.INet.Agent], [LamaGraph.Arch.Memory], and
 * [LamaGraph.Arch.ClockDomain]. This is the correct dependency direction
 * (Arch → INet; Arch → Arch). Unlike the allocator, it is **not**
 * Stdlib-only.
 *
 * **The contract (five laws + the [progress] law).** Every implementation of
 * [ReducerSig] must prove the five laws (the **local refinement**, DECIDE-R7)
 * and the [progress] law:
 * * [reduce_rule] — [reduce ... = Some res] implies a rule exists for the two
 *   labels.
 * * [result_nodes] — the nodes are the RHS agents (labels in order, distinct
 *   ids, ids in the agent range [ba <= i < ba + n_agents]).
 * * [result_wires] — the wires are the RHS wires (count, distinct wire-ends,
 *   wire-ends in the wire range [bw <= i < bw + 2·n_wires]).
 * * [rewire_new] — the new endpoints' port numbers match the rule's interface
 *   ([ru_iface r]) in order, and the new endpoints' agent ids are in the agent
 *   range.
 * * [rewire_old] — the old endpoints are exactly the connected boundary ports
 *   of the two prepared agents, in boundary order.
 * * [progress] — from any busy state, the in-flight pair is handled within
 *   [cycle_bound] cycles (per-pair, uniform bound).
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
Require Import Stdlib.Lists.List.
Require Import ClockDomain.
Require Import Memory.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Net.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** The prepared agent and the reduction result *)

(** [PreparedAgent A P] is the **decoded agent** — the full decoding of one
    agent of the co-processor's IN region under the encoding [P]. It preserves
    **all** information of the current agent encoding:
    * [pa_label] — the recovered label (of type [A]), used for rule lookup;
    * [pa_payload] — the payload ([k] bits);
    * [pa_ports] — the port fields: the main port (index 0) followed by the
      aux ports (indices [1..r]).
    The **boundary** (for the rewiring) is derived from the aux port fields'
    connection targets [(pf_addr, pf_port)] = a [port_ref] (DECIDE-R5/R6); see
    [aux_target] / [boundary_targets] / [connected_boundary]. *)
Record PreparedAgent (A : Type) (P : EncParams) := mkPreparedAgent {
  pa_label   : A;
  pa_payload : nat;
  pa_ports   : list (port_field P)
}.

(* [P] is recoverable from a [PreparedAgent] (through [pa_ports : list
   (port_field P)]), so make it implicit in the projections and the
   constructor. [A] is **not** recoverable from the constructor's explicit
   fields (a value of type [A] does not determine [A]), so it stays explicit
   in the constructor; in the projections it is recoverable from the record
   value, so it is implicit there. *)
Arguments pa_label {A P} _.
Arguments pa_payload {A P} _.
Arguments pa_ports {A P} _.
Arguments mkPreparedAgent A {P} _ _ _.

(** [ReductionResult A] is the **reduction result** — the 3-field delta (the
    [SpliceDesc] membrane, DECIDE-12) that the reducer emits and the allocator
    consumes:
    * [rr_nodes] — the new nodes: the rule's RHS agents, as (concrete id,
      label) pairs with concrete ids from the pre-allocated agent range;
    * [rr_wires] — the new wires: the rule's RHS wires, as pairs of concrete
      wire-end ids from the pre-allocated wire range;
    * [rr_rewire] — the interface rewiring: pairs of (old [port_ref], new
      [port_ref]) redirecting the surviving agents' connections.
    **No [freed] field** (DECIDE-R2): the reducer reports success/error only;
    the out-of-reducer machinery decides free/keep. *)
Record ReductionResult (A : Type) := mkReductionResult {
  rr_nodes  : list (nat * A);
  rr_wires  : list (nat * nat);
  rr_rewire : list (port_ref * port_ref)
}.

(* [A] is recoverable from a [ReductionResult] (through [rr_nodes : list
   (nat * A)]), so make it implicit in the projections and the constructor. *)
Arguments rr_nodes {A} _.
Arguments rr_wires {A} _.
Arguments rr_rewire {A} _.
Arguments mkReductionResult {A} _ _ _.

(**************************************************************************)
(** ** The boundary vocabulary *)

(** [aux_target P pf] is the **connection target** of one port field [pf]:
    [Some (addr, port)] when the port is connected ([pf_flag = true]), where
    [(addr, port)] = [(pf_addr pf, pf_port pf)] is a [port_ref]; [None] when
    the port is not connected. This is the primitive that derives the splice
    boundary from the aux port fields (DECIDE-R5/R6). *)
Definition aux_target (P : EncParams) (pf : port_field P) : option port_ref :=
  if pf_flag pf then Some (pf_addr pf, pf_port pf) else None.

(* [P] is recoverable from [pf : port_field P], so make it implicit:
   [aux_target pf] reads naturally. *)
Arguments aux_target {P} _.

(** [boundary_targets A P pa1 pa2] is the list of the **aux port connection
    targets** of the two prepared agents, in **boundary order**: [pa1]'s aux
    ports (indices [1..r]) followed by [pa2]'s aux ports (indices [1..r]). The
    main port (index 0) is dropped — it is never a splice boundary port. Each
    element is [Some (addr, port)] for a connected aux port, [None] otherwise. *)
Definition boundary_targets (A : Type) (P : EncParams) (pa1 pa2 : PreparedAgent A P)
  : list (option port_ref) :=
  map aux_target (tl (pa_ports pa1)) ++ map aux_target (tl (pa_ports pa2)).

(** [connected_boundary A P pa1 pa2] is the list of the **connected boundary
    ports** of the two prepared agents: the [Some] elements of
    [boundary_targets A P pa1 pa2], in order. These are the **OLD** endpoints
    of the rewiring (the [fst] side of each pair in [rr_rewire]). *)
Definition connected_boundary (A : Type) (P : EncParams) (pa1 pa2 : PreparedAgent A P)
  : list port_ref :=
  flat_map (fun o : option port_ref =>
    match o with Some x => x :: nil | None => nil end)
    (boundary_targets A P pa1 pa2).

(**************************************************************************)
(** ** The reducer configuration and interface *)

(** [ClockCfg] packages the **clock domain** the reducer runs in:
    [clk.dom : ClockDomain]. It is a **module type** (rather than a bare
    [ClockDomain] term) because [ReducerSig] is parameterized by it, and Rocq
    module-type parameters must be module types — a record such as
    [ClockDomain] cannot serve as a module-type parameter directly. This is
    what pins the clock domain on the interface (A4: clock domains are
    first-class parameters, never globals): every inhabitant of [ReducerSig]
    is clock-parametrized. It is the same [ClockDomain] threaded through the
    [Rtl] sequential primitives (unfold, reg_init, fsm_at). A concrete
    configuration is a module providing the domain, e.g.
    [Module MyClk : ClockCfg. Definition dom := .... End MyClk.]. *)
Module Type ClockCfg.
  (** The clock domain the reducer runs in. *)
  Parameter dom : ClockDomain.
End ClockCfg.

(** [ReducerParams] packages the three parameters of the reducer interface:
    the label type [A], the interaction system [S], and the encoding [P]. It is
    a **module type** (rather than a record) because [ReducerSig] is
    parameterized by it, and Rocq module-type parameters must be module types
    (a module type cannot be parameterized directly by terms such as
    [A : Type]). Renamed from [ReducerCfg] (DECIDE-R9) to kill the name
    collision with [Datapath]'s concrete [ReducerCfg A] record. A concrete
    configuration is a module providing the three parameters, e.g.
    [Module MyCfg : ReducerParams. Definition A := nat. Definition S := ....
    Definition P := .... End MyCfg.]. *)
Module Type ReducerParams.
  (** The label type. *)
  Parameter A : Type.

  (** The interaction system. *)
  Parameter S : System A.

  (** The encoding. *)
  Parameter P : EncParams.
End ReducerParams.

(** [iter f n a] is the **n-fold iteration** of the state function [f] on the
    initial value [a]: [iter f 0 a = a] and [iter f (S n) a = iter f n (f a)].
    It is the per-cycle unfolding used by the [progress] law ([iter step n s]
    is the state reached from [s] after [n] cycles). *)
Fixpoint iter {A : Type} (f : A -> A) (n : nat) (a : A) : A :=
  match n with
  | O => a
  | S n' => iter f n' (f a)
  end.

(** [ReducerSig clk cfg] is the **abstract reducer** for the clock domain
    [clk.dom] and the configuration [cfg] (the label type [cfg.A], the
    interaction system [cfg.S], and the encoding [cfg.P]): one interface,
    swappable internals. An implementation provides the **pure core** — the
    single pure operation [reduce] and proofs of the five contract laws (the
    **local refinement**, DECIDE-R7) — and the **machine** (DECIDE-R8): the
    opaque state [state], the operations [init] / [step], the windows [busy] /
    [done] / [cycle_bound], and the proof of the [progress] law. The concrete
    splice algorithm is an implementation detail — it is how an implementation
    discharges the contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
      reg_init, fsm_at).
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
Module Type ReducerSig (clk : ClockCfg) (cfg : ReducerParams).

  (** [reduce pa1 pa2 ba bw] is the **reduction**: it accepts the two prepared
      agents (the oriented active pair) and the pre-allocated range bases
      ([ba] = agent range base, [bw] = wire range base; the counts are the
      requested sizes, computed from the rule's RHS: [n_agents] for the agent
      range, [2·n_wires] for the wire range) — and returns the result. [None]
      on no-rule (or insufficient ranges). *)
  Parameter reduce : PreparedAgent cfg.A cfg.P -> PreparedAgent cfg.A cfg.P
               -> nat -> nat
               -> option (ReductionResult cfg.A).

  (**************************************************************************)
  (** ** The contract — the five laws *)

  (** **Law 1 — reduce_rule.** If [reduce pa1 pa2 ba bw] succeeds, then a rule
      exists for the two labels: there is an [r] with
      [sys_rules cfg.S (pa_label pa1) (pa_label pa2)] = [Some r]. *)
  Parameter reduce_rule : forall (pa1 pa2 : PreparedAgent cfg.A cfg.P) (ba bw : nat) (res : ReductionResult cfg.A),
    reduce pa1 pa2 ba bw = Some res ->
      exists r : Rule cfg.A, sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r.

  (** **Law 2 — result_nodes.** If the rule for the pair is [r] and
      [reduce pa1 pa2 ba bw] succeeds with [res], then the nodes are the RHS
      agents: the same count, the same labels in order, distinct ids, and ids
      in the agent range [ba <= i < ba + n_agents] (where [n_agents] is the number
      of RHS agents). *)
  Parameter result_nodes : forall (pa1 pa2 : PreparedAgent cfg.A cfg.P) (ba bw : nat) (res : ReductionResult cfg.A) (r : Rule cfg.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 ba bw = Some res ->
      length (rr_nodes res) = length (nt_agents (ru_rhs r)) /\
      map snd (rr_nodes res) = map snd (nt_agents (ru_rhs r)) /\
      NoDup (map fst (rr_nodes res)) /\
      forall p, In p (rr_nodes res) -> ba <= fst p /\ fst p < ba + length (rr_nodes res).

  (** **Law 3 — result_wires.** If the rule for the pair is [r] and
      [reduce pa1 pa2 ba bw] succeeds with [res], then the wires are the RHS
      wires: the same count, distinct wire-ends, and wire-ends in the wire
      range [bw <= i < bw + 2·n_wires] (where [n_wires] is the number of RHS wires). *)
  Parameter result_wires : forall (pa1 pa2 : PreparedAgent cfg.A cfg.P) (ba bw : nat) (res : ReductionResult cfg.A) (r : Rule cfg.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 ba bw = Some res ->
      length (rr_wires res) = length (nt_wires (ru_rhs r)) /\
      NoDup (flat_map (fun w : nat * nat => fst w :: snd w :: nil) (rr_wires res)) /\
      forall w, In w (rr_wires res) ->
        bw <= fst w /\ fst w < bw + 2 * length (rr_wires res) /\
        bw <= snd w /\ snd w < bw + 2 * length (rr_wires res).

  (** **Law 4 — rewire_new.** If the rule for the pair is [r] and
      [reduce pa1 pa2 ba bw] succeeds with [res], then the **new** endpoints
      of the rewiring match the rule's interface: their port numbers are
      [ru_iface r] in order, and their agent ids lie in the agent range
      [ba <= i < ba + n_agents]. *)
  Parameter rewire_new : forall (pa1 pa2 : PreparedAgent cfg.A cfg.P) (ba bw : nat) (res : ReductionResult cfg.A) (r : Rule cfg.A),
    sys_rules cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    reduce pa1 pa2 ba bw = Some res ->
      map port_of (map snd (rr_rewire res)) = map port_of (ru_iface r) /\
      forall e, In e (map snd (rr_rewire res)) ->
        ba <= agent_of e /\ agent_of e < ba + length (nt_agents (ru_rhs r)).

  (** **Law 5 — rewire_old.** If [reduce pa1 pa2 ba bw] succeeds with [res],
      then the **old** endpoints of the rewiring are exactly the connected
      boundary ports of the two prepared agents, in boundary order. *)
  Parameter rewire_old : forall (pa1 pa2 : PreparedAgent cfg.A cfg.P) (ba bw : nat) (res : ReductionResult cfg.A),
    reduce pa1 pa2 ba bw = Some res ->
      map fst (rr_rewire res) = connected_boundary cfg.A cfg.P pa1 pa2.

  (**************************************************************************)
  (** ** The machine — the *how* — added (DECIDE-R8) *)

  (** [state] is the reducer's **opaque machine state**. It is **local**: it
      carries the phase + in-flight data (the active pair, the range bases,
      intermediate results), **not** the net/memory/stack. Its layout is an
      implementation detail; the only windows into it are [busy] / [done] /
      [cycle_bound]. (Mirrors the [AllocatorSig] opaque-state pattern.) *)
  Parameter state : Type.

  (** [init pa1 pa2 ba bw] creates the **initial state** from the active pair
      ([pa1], [pa2]) and the pre-allocated range bases ([ba] = agent range
      base, [bw] = wire range base). The pair and the range bases are **baked
      into** the state, so [step] needs no per-cycle input. *)
  Parameter init : PreparedAgent cfg.A cfg.P -> PreparedAgent cfg.A cfg.P
               -> nat -> nat -> state.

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

  (** [cycle_bound s] is the **uniform bound** on the number of cycles to
      [done], computable from the state [s]. *)
  Parameter cycle_bound : state -> nat.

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

  (* **The global [soundness] law — out of the reducer's contract
     (DECIDE-R7).** The load-bearing law — viewing the two prepared agents as
     an active pair [(a1, a2)] in a well-formed net [N], applying the result
     to [N] yields a net isomorphic to
     [LamaGraph.INet.Rewrite.raw_splice cfg.A (sys_arity cfg.S) N a1 a2 r] —
     is a property of the *composition* (reducer + global state update), **not**
     of the reducer. The refinement is **local** (the five laws above), so the
     [view]/[apply] glue ⚑ point it gated is **resolved**: no glue is needed.
     The law is stated where the composition is built. *)

End ReducerSig.
