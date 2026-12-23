(**
 * Boundary — connection/boundary lookup.
 *
 * The first stage of the splice pipeline: the positional convention of the
 * boundary of an interacting pair, and the lookups on it. [bound_pos_of] /
 * [bound_port_of_pos] convert between boundary positions (0-based) and port
 * references; [conn_contains_bound] / [conn_of_bound] find the connection of
 * a boundary position in the rule's unified interface; [is_handoff_conn] /
 * [is_wire_conn] / [handoff_port] / [wire_positions] classify a connection
 * and read off its ports; [far_endpoint_in] / [far_endpoint] find the far
 * end of the link incident to a port; and [is_bound_port] /
 * [is_wire_bound_pos] / [link_incident_wire_bound] / [wire_partner_of]
 * characterize the wire boundary positions.
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [Net], [Agent] and [Freshen] and is depended on by
 * [WireResolve], [Rewire] and [RawSplice] (and, through them, by the rest of
 * the splice machinery).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the boundary arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Connection lookup *)

(** [bound_pos_of Ar_alpha Ar_beta a1 a2 e] is the **boundary position** (0-based)
    of the port reference [e], when [e] is an aux port of [a1] or [a2] in range:
    * [e = (a1, p)] with [1 <= p <= Ar_alpha] maps to [p - 1];
    * [e = (a2, p)] with [1 <= p <= Ar_beta] maps to [Ar_alpha + (p - 1)];
    * otherwise [None].

    This is the positional convention of the boundary: the aux ports of [a1] in
    port order [1 .. Ar_alpha] (positions [0 .. Ar_alpha - 1]) followed by the
    aux ports of [a2] in port order [1 .. Ar_beta] (positions
    [Ar_alpha .. Ar_alpha + Ar_beta - 1]). *)
Definition bound_pos_of (Ar_alpha Ar_beta : nat) (a1 a2 : nat) (e : port_ref) : option nat :=
  match e with
  | (x, p) =>
    if Nat.eqb x a1 then
      if Nat.leb 1 p && Nat.leb p Ar_alpha then Some (p - 1) else None
    else if Nat.eqb x a2 then
      if Nat.leb 1 p && Nat.leb p Ar_beta then Some (Ar_alpha + (p - 1)) else None
    else None
  end.

(** [conn_contains_bound A c i] is [true] exactly when the [EpBound i] endpoint
    occurs in the connection [c] (in either slot). *)
Definition conn_contains_bound (A : Type) (c : connection A) (i : nat) : bool :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpBound i1, EpBound i2 => Nat.eqb i1 i || Nat.eqb i2 i
      | EpBound i1, EpAgent _ => Nat.eqb i1 i
      | EpAgent _, EpBound i2 => Nat.eqb i2 i
      | _, _ => false
      end
  end.

(** [conn_of_bound A conn i] looks up the connection in [conn] that contains
    the [EpBound i] endpoint. Under [conn_valid] (and [i] in range) there is
    exactly one such connection, so the lookup is well-defined; the [find]
    default keeps this Definition total. *)
Definition conn_of_bound (A : Type) (conn : list (connection A)) (i : nat) : option (connection A) :=
  find (fun c => conn_contains_bound A c i) conn.

(** [is_handoff_conn A c] is [true] exactly when [c] is a hand-off: one
    [EpBound] endpoint and one [EpAgent] endpoint. *)
Definition is_handoff_conn (A : Type) (c : connection A) : bool :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpBound _, EpAgent _ => true
      | EpAgent _, EpBound _ => true
      | _, _ => false
      end
  end.

(** [is_wire_conn A c] is [true] exactly when [c] is a wire: both endpoints are
    [EpBound]. *)
Definition is_wire_conn (A : Type) (c : connection A) : bool :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpBound _, EpBound _ => true
      | _, _ => false
      end
  end.

(** [handoff_port A c] is the [EpAgent] port of the hand-off connection [c], or
    [None] when [c] is not a hand-off (a wire, or malformed). *)
Definition handoff_port (A : Type) (c : connection A) : option port_ref :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpBound _, EpAgent p => Some p
      | EpAgent p, EpBound _ => Some p
      | _, _ => None
      end
  end.

(** [wire_positions A c] is the pair of boundary positions of the wire
    connection [c], or [None] when [c] is not a wire. *)
Definition wire_positions (A : Type) (c : connection A) : option (nat * nat) :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpBound i, EpBound j => Some (i, j)
      | _, _ => None
      end
  end.

(** [far_endpoint A N e] is the **far endpoint** of the link of [N] incident to
    the port [e]: the other end of the unique link that has [e] as an end. It is
    [None] when [e] is not an end of any link of [N] (a dangling port). Under
    the port-injectivity of a well-formed net the incident link is unique, so
    the result is well-defined. *)
Fixpoint far_endpoint_in (A : Type) (links : list (port_ref * port_ref)) (e : port_ref) : option port_ref :=
  match links with
  | l :: rest =>
      if link_end_b l e then
        match l with
        | (f1, f2) => if port_ref_eqb f1 e then Some f2 else Some f1
        end
      else far_endpoint_in A rest e
  | nil => None
  end.

Definition far_endpoint (A : Type) (N : Net A) (e : port_ref) : option port_ref :=
  far_endpoint_in A (nt_links N) e.

(** [bound_port_of_pos Ar_alpha Ar_beta a1 a2 i] is the port reference of the
    boundary position [i] (the inverse of [bound_pos_of]): position [i] is
    [a1]'s port [i + 1] when [i < Ar_alpha], else [a2]'s port
    [i - Ar_alpha + 1]. Total by the [if]; out-of-range [i] is impossible under
    [conn_valid]. *)
Definition bound_port_of_pos (Ar_alpha Ar_beta : nat) (a1 a2 : nat) (i : nat) : port_ref :=
  if Nat.ltb i Ar_alpha then (a1, i + 1) else (a2, i - Ar_alpha + 1).

(** [is_bound_port Ar_alpha Ar_beta a1 a2 e] is [true] exactly when [e] is a
    boundary port (an in-range aux port of [a1] or [a2]). *)
Definition is_bound_port (Ar_alpha Ar_beta : nat) (a1 a2 : nat) (e : port_ref) : bool :=
  match bound_pos_of Ar_alpha Ar_beta a1 a2 e with
  | None => false
  | Some _ => true
  end.

(** [is_wire_bound_pos A Ar a1 a2 r e] is [true] exactly when [e] is a boundary
    port whose connection in [ru_conn r] is a **wire**. *)
Definition is_wire_bound_pos (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A) (e : port_ref) : bool :=
  match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e with
  | None => false
  | Some i =>
      match conn_of_bound A (ru_conn r) i with
      | None => false
      | Some c => is_wire_conn A c
      end
  end.

(** [link_incident_wire_bound A Ar a1 a2 r l] is [true] exactly when the link
    [l] has an end at a wire boundary position. Such links are dropped by
    [splice_links] (their far endpoints are rejoined by the wire
    materialization). *)
Definition link_incident_wire_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A) (l : port_ref * port_ref) : bool :=
  is_wire_bound_pos A Ar a1 a2 r (fst l) || is_wire_bound_pos A Ar a1 a2 r (snd l).

(** [wire_partner_of A Ar a1 a2 r e] is the **other** boundary port in the wire
    connection that contains boundary port [e], or [None] when [e] is not a
    boundary port of a wire connection. *)
Definition wire_partner_of (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A) (e : port_ref) : option port_ref :=
  match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e with
  | None => None
  | Some i =>
      match conn_of_bound A (ru_conn r) i with
      | None => None
      | Some c =>
          match wire_positions A c with
          | None => None
          | Some (j, k) =>
              let aa := Ar (fst (ru_lhs r)) in
              let ab := Ar (snd (ru_lhs r)) in
              let ej := bound_port_of_pos aa ab a1 a2 j in
              let ek := bound_port_of_pos aa ab a1 a2 k in
              if port_ref_eqb e ej then Some ek else Some ej
          end
      end
  end.
