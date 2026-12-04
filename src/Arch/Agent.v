(**
 * Agent — the prepared agent and the boundary vocabulary.
 *
 * This module defines the **prepared agent** ([PreparedAgent]) — the full
 * decoding of one agent of the co-processor's IN region under an encoding
 * [P] — and the **boundary vocabulary** derived from it ([aux_target] /
 * [boundary_targets] / [connected_boundary]). It is the **shared home** of
 * the decoded-agent type: both the **reducer** ([LamaGraph.Arch.Reducer],
 * which consumes the oriented pair) and the **active-pairs loader**
 * ([LamaGraph.Arch.ActivePairsLoader], which produces it) depend on this
 * module, so the type has a **single source of truth** with no loader→reducer
 * edge (DECIDE-L6, task #51).
 *
 * **The prepared agent = the full decoded agent.** [PreparedAgent] preserves
 * **all** information of the current agent encoding: the recovered label
 * (for rule lookup), the payload ([k] bits), and the port fields (main port
 * index 0 + aux ports indices [1..r]). The boundary (for the rewiring) is
 * derived from the aux port fields' connection targets [(pf_addr, pf_port)]
 * = a [port_ref] (DECIDE-R5/R6).
 *
 * **Layering.** [Agent] sits in [Arch], above [Memory] (for [EncParams] /
 * [port_field]) and [LamaGraph.INet.Net] (for [port_ref]). This is the
 * correct dependency direction (Arch → INet; Arch → Arch).
 *)

Require Import Stdlib.Lists.List.
Require Import Memory.
Require Import LamaGraph.INet.Net.

Open Scope list_scope.

(**************************************************************************)
(** ** The prepared agent *)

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
    of the rewiring (the [fst] side of each pair in the reducer's [rr_rewire]
    delta, [LamaGraph.Arch.Reducer]). *)
Definition connected_boundary (A : Type) (P : EncParams) (pa1 pa2 : PreparedAgent A P)
  : list port_ref :=
  flat_map (fun o : option port_ref =>
    match o with Some x => x :: nil | None => nil end)
    (boundary_targets A P pa1 pa2).
