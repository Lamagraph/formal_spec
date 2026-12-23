(**
 * Rewire — endpoint rewiring.
 *
 * The third stage of the splice pipeline: redirecting the endpoints of the
 * links of the net being spliced according to the boundary convention.
 * [is_main_main_link] recognizes the main–main link that [raw_splice]
 * removes; [rewire_at_bound] redirects a boundary position to its hand-off
 * partner (the wire case is a no-op on purpose: wire-boundary links are
 * dropped and rejoined by the wire materialization); [rewire_endpoint]
 * applies it to one endpoint; [rewire_link] to both ends of a link.
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [Boundary], [Net], [Agent] and [Freshen] and is depended on by
 * [RawSplice] (and, through it, by the rest of the splice machinery).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the rewire arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Endpoint rewiring *)

(** [is_main_main_link a1 a2 l] is [true] exactly when [l] is the main–main
    link between [a1] and [a2], in either orientation. This is the link that
    [raw_splice] removes. *)
Definition is_main_main_link (a1 a2 : nat) (l : port_ref * port_ref) : bool :=
  match l with
  | ((x, u), (y, v)) =>
      (Nat.eqb x a1 && Nat.eqb u 0 && Nat.eqb y a2 && Nat.eqb v 0)
      || (Nat.eqb x a2 && Nat.eqb u 0 && Nat.eqb y a1 && Nat.eqb v 0)
  end.

(** [rewire_at_bound A Ar N r i e] redirects the boundary position [i] (0-based)
    to its **hand-off** partner: it looks up the connection in [ru_conn r] that
    contains [EpBound i]; if that connection is a hand-off [(_, EpAgent pr)]
    (or [(EpAgent pr, _)]), the result is the freshened [pr]; otherwise (the
    connection is a wire, or the lookup fails) the endpoint [e] is kept
    unchanged.

    The wire case is a no-op here on purpose: links incident to a wire boundary
    position are dropped by [splice_links] before [rewire_endpoint] is applied,
    and rejoined by the wire materialization. Keeping [e] unchanged makes
    [rewire_endpoint] total and idempotent on the wire case. *)
Definition rewire_at_bound (A : Type) (Ar : A -> nat) (N : Net A) (r : Rule A) (i : nat) (e : port_ref) : port_ref :=
  match conn_of_bound A (ru_conn r) i with
  | None => e
  | Some c =>
      match handoff_port A c with
      | None => e
      | Some pr => freshen_pr A N pr
      end
  end.

(** [rewire_endpoint A Ar N a1 a2 r e] redirects one endpoint [e] of a link of
    [N] according to the boundary convention of [raw_splice]:
    * if [e = (a1, p)] with [1 <= p <= Ar (fst (ru_lhs r))], it is redirected
      from boundary position [p - 1] (see [rewire_at_bound]);
    * if [e = (a2, p)] with [1 <= p <= Ar (snd (ru_lhs r))], it is redirected
      from boundary position [Ar (fst (ru_lhs r)) + (p - 1)];
    * otherwise [e] is kept unchanged.

    A boundary position whose connection is a **hand-off** is redirected to the
    freshened RHS port; a boundary position whose connection is a **wire** is
    kept unchanged (its link is dropped and rejoined by the wire
    materialization). Out-of-range indices are impossible under the
    well-formedness and [conn_valid] premises of [raw_splice_wf]. *)
Definition rewire_endpoint (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (e : port_ref) : port_ref :=
  match e with
  | (x, p) =>
    if Nat.eqb x a1 then
      if Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r))) then
        rewire_at_bound A Ar N r (p - 1) e
      else e
    else if Nat.eqb x a2 then
      if Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r))) then
        rewire_at_bound A Ar N r (Ar (fst (ru_lhs r)) + (p - 1)) e
      else e
    else e
  end.

(** [rewire_link A Ar N a1 a2 r l] rewires both endpoints of the link [l]. *)
Definition rewire_link (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (l : port_ref * port_ref) : port_ref * port_ref :=
  (rewire_endpoint A Ar N a1 a2 r (fst l), rewire_endpoint A Ar N a1 a2 r (snd l)).
