(**
 * Agent — the agent-encoding types and the prepared agent.
 *
 * This module is the **shared home** of two things:
 * * the **agent-encoding types** — the bit-width parameters ([EncParams]),
 *   the port field ([port_field]), and the pack/unpack functions
 *   ([pack_pf_main] / [unpack_pf_main], [pack_pf_aux] / [unpack_pf_aux]) —
 *   which used to live in [LamaGraph.Arch.Memory] and now live here so that
 *   every consumer (the memory layout, the prepared agent, the reducer, the
 *   active-pairs loader, the reduction-result processor) has a **single
 *   source of truth** with no memory↔agent edge; and
 * * the **prepared agent** ([PreparedAgent]) — the full decoding of one agent
 *   of the co-processor's IN region under an encoding [P] — and the
 *   **boundary vocabulary** derived from it ([aux_target] /
 *   [boundary_targets] / [connected_boundary]).
 *
 * Both the **reducer** ([LamaGraph.Arch.Reducer], which consumes the oriented
 * pair) and the **active-pairs loader** ([LamaGraph.Arch.ActivePairsLoader],
 * which produces it) depend on this module, so the prepared-agent type has a
 * **single source of truth** with no loader→reducer edge (DECIDE-L6, task
 * #51).
 *
 * **The prepared agent = the full decoded agent.** [PreparedAgent] preserves
 * **all** information of the current agent encoding: the recovered label
 * (for rule lookup), the payload ([k] bits), and the port fields (main port
 * index 0 + aux ports indices [1..r]). The boundary (for the rewiring) is
 * derived from the aux port fields' connection targets [(pf_addr, pf_port)]
 * = a [port_ref] (DECIDE-R5/R6).
 *
 * **Layering.** [Agent] sits in [Arch], above [LamaGraph.INet.Net] (for
 * [port_ref]) and Stdlib. It is the **shared home** of both the
 * agent-encoding types and the prepared-agent type: [LamaGraph.Arch.Memory]
 * (the memory layout) depends on [Agent] for the encoding types, and the
 * reducer / active-pairs loader / reduction-result processor depend on
 * [Agent] for the prepared-agent type (and the encoding types). The
 * dependency direction is acyclic (Arch → INet; Arch → Arch), with [Agent]
 * below [Memory].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import LamaGraph.INet.Net.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** The agent-encoding types *)

(** This section defines the **agent-encoding types** — the bit-width
    parameters ([EncParams]), the port field ([port_field]), and the
    pack/unpack functions. These used to live in [LamaGraph.Arch.Memory];
    they now live here so that every consumer (the memory layout, the
    prepared agent, the reducer, the active-pairs loader, the
    reduction-result processor) has a **single source of truth**. The
    agent-*size* definitions that build on them ([agent_bits],
    [agent_words], [agent_payload], [agent_pf]) and the pack/unpack
    round-trip lemmas remain in [LamaGraph.Arch.Memory]. *)

(** [EncParams] carries the three bit-width parameters of the agent encoding
    that are uniform over all agent types: [ep_n] (type width [n]), [ep_p]
    (port-number width [p]), [ep_l] (virtual-address width [l]). The
    port-field widths are derived from these: [ep_b_main P = 1 + n] (main
    port) and [ep_b_aux P = 1 + n + l + p] (aux ports). The **payload**
    width [k] is deliberately **not** a field: it depends on the agent type,
    so it is supplied by the caller as an argument to the size and reader
    functions ([agent_bits], [agent_words], [agent_payload], [agent_pf]). *)
Record EncParams := mkEncParams {
  ep_n : nat;
  ep_p : nat;
  ep_l : nat
}.

(** The agent encoding is **asymmetric** between the main port (index 0) and
    the aux ports (indices [1 .. r]). The main port stores only the
    connected-flag and the referenced type — the address and port-number
    fields are dropped, because the rewrite dataflow never reads them from a
    main port (addresses live in the [ap_cell], and a main port is never a
    splice boundary port). The aux ports store the full quadruple.

    [ep_b_main P] is the width of the **main** port field in bits:
    [1 + n] (one flag bit + [n] type bits). *)
Definition ep_b_main (P : EncParams) : nat := 1 + ep_n P.

(** [ep_b_aux P] is the width of an **aux** port field in bits:
    [1 + n + l + p] (one flag bit + [n] type bits + [l] address bits + [p]
    port-number bits). This is the full quadruple width. *)
Definition ep_b_aux (P : EncParams) : nat := 1 + ep_n P + ep_l P + ep_p P.

(** [port_field P] is one port field of the agent encoding:
    * [pf_flag] — the connected-flag (1 bit);
    * [pf_type] — the referenced agent's type ([n] bits);
    * [pf_addr] — the referenced agent's virtual address ([l] bits);
    * [pf_port] — the port number ([p] bits).
    The fields after the flag are meaningful only when [pf_flag = true]. *)
Record port_field (P : EncParams) := mkPortField {
  pf_flag : bool;
  pf_type : nat;
  pf_addr : nat;
  pf_port : nat
}.

(* [P] is recoverable from a [port_field] (through [pf_type], [pf_addr],
    [pf_port]), so make it implicit in the projections and the constructor:
    [pf_flag pf], [pf_type pf], …, and [mkPortField flag type addr port] read
    naturally. *)
Arguments pf_flag {P} _.
Arguments pf_type {P} _.
Arguments pf_addr {P} _.
Arguments pf_port {P} _.
Arguments mkPortField {P} _ _ _ _.

(** [valid_pf_main P pf] holds when the main port field's numeric field fits
    its allotted bit width: [pf_type < 2^n]. (The main port stores only
    [pf_flag] and [pf_type]; [pf_addr] / [pf_port] are not stored and are
    ignored by the main-port pack/unpack.) This is the range predicate that
    makes [pack_pf_main] / [unpack_pf_main] inverses. *)
Definition valid_pf_main (P : EncParams) (pf : port_field P) : Prop :=
  pf_type pf < 2 ^ ep_n P.

(** [valid_pf_aux P pf] holds when every numeric field of the aux port field
    [pf] fits its allotted bit width: [pf_type < 2^n], [pf_addr < 2^l],
    [pf_port < 2^p]. This is the range predicate that makes [pack_pf_aux] /
    [unpack_pf_aux] inverses (no field overflows into the next field's bit
    range). *)
Definition valid_pf_aux (P : EncParams) (pf : port_field P) : Prop :=
  pf_type pf < 2 ^ ep_n P /\ pf_addr pf < 2 ^ ep_l P /\ pf_port pf < 2 ^ ep_p P.

(** [unpack_pf_main P v] decodes the [b_main]-bit value [v] into a
    [port_field P] by extracting each stored field's bit range (LSB-first):
    * flag = bit 0 of [v] ([Nat.testbit v 0]);
    * type = bits [1 .. 1+n-1] = [(v / 2^1) mod 2^n].
    The [pf_addr] / [pf_port] fields are not stored in the main port and are
    set to [0]. *)
Definition unpack_pf_main (P : EncParams) (v : nat) : port_field P :=
  mkPortField
    (Nat.testbit v 0)
    ((v / 2 ^ 1) mod 2 ^ ep_n P)
    0
    0.

(** [unpack_pf_aux P v] decodes the [b_aux]-bit value [v] into a
    [port_field P] by extracting each field's bit range (LSB-first):
    * flag = bit 0 of [v] ([Nat.testbit v 0]);
    * type = bits [1 .. 1+n-1] = [(v / 2^1) mod 2^n];
    * addr = bits [1+n .. 1+n+l-1] = [(v / 2^(1+n)) mod 2^l];
    * port = bits [1+n+l .. 1+n+l+p-1] = [(v / 2^(1+n+l)) mod 2^p]. *)
Definition unpack_pf_aux (P : EncParams) (v : nat) : port_field P :=
  mkPortField
    (Nat.testbit v 0)
    ((v / 2 ^ 1) mod 2 ^ ep_n P)
    ((v / 2 ^ (1 + ep_n P)) mod 2 ^ ep_l P)
    ((v / 2 ^ (1 + ep_n P + ep_l P)) mod 2 ^ ep_p P).

(** [pack_pf_main P pf] encodes the main port field [pf] into a [b_main]-bit
    value by placing each stored field in its bit range (LSB-first): the flag
    at bit 0 and the type at bits [1 .. 1+n-1]. The [pf_addr] / [pf_port]
    fields are not stored. Under [valid_pf_main P pf] (the type fits its
    range) this is the inverse of [unpack_pf_main] (see
    [unpack_pack_pf_main]). *)
Definition pack_pf_main (P : EncParams) (pf : port_field P) : nat :=
  (if pf_flag pf then 1 else 0) + 2 ^ 1 * pf_type pf.

(** [pack_pf_aux P pf] encodes the aux port field [pf] into a [b_aux]-bit
    value by placing each field in its bit range (LSB-first): the flag at bit
    0, the type at bits [1 .. 1+n-1], the address at bits [1+n .. 1+n+l-1],
    and the port number at bits [1+n+l .. 1+n+l+p-1]. Under [valid_pf_aux P
    pf] (each field fits its range) this is the inverse of [unpack_pf_aux]
    (see [unpack_pack_pf_aux]). *)
Definition pack_pf_aux (P : EncParams) (pf : port_field P) : nat :=
  (if pf_flag pf then 1 else 0) + 2 ^ 1 * pf_type pf
  + 2 ^ (1 + ep_n P) * pf_addr pf + 2 ^ (1 + ep_n P + ep_l P) * pf_port pf.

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
