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
 * **A single pure operation.** [reduce : PreparedAgent -> PreparedAgent ->
 * nat -> nat -> option ReductionResult]. No state (unlike the allocator's
 * free-list). Pre-allocation of the fresh-id ranges, orientation of the active
 * pair, and the free/keep decision on failure are all **out-of-reducer
 * machinery** — not part of this interface.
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
 * [LamaGraph.INet.Net], [LamaGraph.INet.Agent], and [LamaGraph.Arch.Memory].
 * This is the correct dependency direction (Arch → INet; Arch → Arch). Unlike
 * the allocator, it is **not** Stdlib-only.
 *
 * **The contract (five stated laws + one deferred).** Every implementation of
 * [ReducerSig] must prove the five laws declared in the module type:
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
 *
 * **The deferred [soundness] law (⚑, not declared).** The load-bearing law —
 * viewing the two prepared agents as an active pair [(a1, a2)] in a
 * well-formed net [N], applying the result to [N] yields a net isomorphic to
 * [LamaGraph.INet.Rewrite.raw_splice A (sys_arity S) N a1 a2 r] — is **not**
 * declared as a [Parameter]. Its exact statement depends on the [view]/[apply]
 * glue (a ⚑ point for future discussion) and is added when the glue is pinned.
 *
 * **What is NOT the reducer's job.** No pre-allocation, no orientation, no
 * freeing, no I/O, no state.
 *
 * **⚑ Points for future discussion / investigation** (explicitly open, NOT
 * locked): the [soundness] glue ([view]/[apply]); the placement bijection; the
 * range type (plain [nat] base vs the allocator's [AllocRes]); the orientation
 * criterion.
 *
 * **Deferred scope (out of this module).** Concrete implementations (the
 * [raw_splice]-based reducer); the out-of-reducer machinery (pre-allocation,
 * orientation, free/keep); the [view]/[apply] glue; the machine composition.
 * The signature's satisfiability is established when an implementation is
 * built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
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

(** [ReducerCfg] packages the three parameters of the reducer interface: the
    label type [A], the interaction system [S], and the encoding [P]. It is a
    **module type** (rather than a record) because [ReducerSig] is parameterized
    by it, and Rocq module-type parameters must be module types (a module type
    cannot be parameterized directly by terms such as [A : Type]). A concrete
    configuration is a module providing the three parameters, e.g.
    [Module MyCfg : ReducerCfg. Definition A := nat. Definition S := ....
    Definition P := .... End MyCfg.]. *)
Module Type ReducerCfg.
  (** The label type. *)
  Parameter A : Type.

  (** The interaction system. *)
  Parameter S : System A.

  (** The encoding. *)
  Parameter P : EncParams.
End ReducerCfg.

(** [ReducerSig cfg] is the **abstract reducer** for the configuration [cfg]
    (the label type [cfg.A], the interaction system [cfg.S], and the
    encoding [cfg.P]): one interface, swappable internals. An implementation
    provides the single pure operation [reduce] and proofs of the five contract
    laws below. The concrete splice algorithm is an implementation detail — it
    is how an implementation discharges the contract, not part of it.
    * **No state** (unlike the allocator's free-list): [reduce] is a pure
      function of its arguments.
    * The **out-of-reducer machinery** — pre-allocation of the fresh-id ranges,
      orientation of the active pair, and the free/keep decision on failure —
      is **not** part of this interface.
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (the operation and the law statements) are all [Parameter]s
      — an implementing module supplies the definitions and the proofs. *)
Module Type ReducerSig (cfg : ReducerCfg).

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

  (* **The deferred [soundness] law (⚑, not declared).** The load-bearing law
     — viewing the two prepared agents as an active pair [(a1, a2)] in a
     well-formed net [N], applying the result to [N] yields a net isomorphic
     to [LamaGraph.INet.Rewrite.raw_splice cfg.A (sys_arity cfg.S) N a1 a2
     r] — is deliberately **not** declared here. Its exact statement depends on
     the [view]/[apply] glue (how a [PreparedAgent] is viewed as an agent of a
     net, and how a [ReductionResult] is applied to a net), which is a ⚑ point
     for future discussion; the law is added once that glue is pinned. *)

End ReducerSig.
