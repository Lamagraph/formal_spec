(**
 * Splice — endpoint rewiring and the raw splice construction.
 *
 * One concern (the merged Splice+Rewire): the endpoint-rewiring mechanism —
 * the connection/boundary helpers, [resolve_wire_endpoint],
 * [rewire_endpoint]/[rewire_at_bound]/[rewire_link] and the rewire lemmas,
 * plus the [t_chain]/[t_nodup]/[t_step]/[t_last] walk machinery — and the
 * [raw_splice] construction built on it ([splice_agents], [splice_links],
 * [raw_splice] and the main-port/agent-label facts), together with their
 * joint lemmas.
 *
 * The #59 hand-off-terminal wire defect is carried here: its root cause is
 * in [resolve_wire_endpoint] (a hand-off-bound far endpoint stops the wire
 * resolution instead of continuing to the freshened port). See the Design
 * Notes in {@ tasks/detailed_plan.md}.
 *
 * This module sits between [Freshen] and [Rewrite] in the
 * {@ docs/design.md} layout: it depends on [Net], [NetIso], [Freshen] and
 * [Agent] and is depended on by [Rewrite].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import NetIso.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   freshening arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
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

(** [resolve_wire_endpoint A Ar N a1 a2 r n b] resolves boundary port [b] to its
    **ultimate external endpoint** by following the identification chain: if the
    far endpoint of [b] is itself a boundary port, follow its wire partner and
    repeat. [n] bounds the number of steps (termination); under [conn_valid] the
    chain length is at most the number of boundary ports. Returns [None] when
    the chain is dangling (a far endpoint is absent) or exceeds [n] steps. *)
Fixpoint resolve_wire_endpoint (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) (b : port_ref) : option port_ref :=
  match n with
  | 0 => None
  | S n' =>
      let aa := Ar (fst (ru_lhs r)) in
      let ab := Ar (snd (ru_lhs r)) in
      match far_endpoint A N b with
      | None => None
      | Some e =>
          if is_bound_port aa ab a1 a2 e then
            match wire_partner_of A Ar a1 a2 r e with
            | None => None
            | Some e' => resolve_wire_endpoint A Ar N a1 a2 r n' e'
            end
          else Some e
      end
  end.

 (** Hand-off-aware variant of [resolve_wire_endpoint]: at a hand-off terminal
     (a bound port whose wire partner is absent), instead of returning [None]
     it follows the bound position to the hand-off connection and returns the
     **freshened** hand-off port. This is the resolver used by [wire_link] to
     materialize wires that terminate at hand-off ports. *)
 Fixpoint resolve_wire_endpoint_ho (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) (b : port_ref) : option port_ref :=
   match n with
   | 0 => None
   | S n' =>
       let aa := Ar (fst (ru_lhs r)) in
       let ab := Ar (snd (ru_lhs r)) in
       match far_endpoint A N b with
       | None => None
       | Some e =>
           if is_bound_port aa ab a1 a2 e then
             match wire_partner_of A Ar a1 a2 r e with
             | None =>
                 match bound_pos_of aa ab a1 a2 e with
                 | None => None
                 | Some i =>
                     match conn_of_bound A (ru_conn r) i with
                     | None => None
                     | Some c =>
                         match handoff_port A c with
                         | None => None
                         | Some pr => Some (freshen_pr A N pr)
                         end
                     end
                 end
             | Some e' => resolve_wire_endpoint_ho A Ar N a1 a2 r n' e'
             end
           else Some e
       end
   end.

(** [wire_link A Ar N a1 a2 r c] is the link **materialized** by the wire
    connection [c] = [(EpBound i, EpBound j)]: it joins the **resolved external
    endpoints** of the two boundary positions [i] and [j] (each resolved through
    the identification graph). It is [None] when either side is dangling (the
    resolution chain hits a missing far endpoint or exceeds the step bound). *)
Definition wire_link (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (c : connection A) : option (port_ref * port_ref) :=
  match wire_positions A c with
  | None => None
  | Some (i, j) =>
      let aa := Ar (fst (ru_lhs r)) in
      let ab := Ar (snd (ru_lhs r)) in
      let bi := bound_port_of_pos aa ab a1 a2 i in
      let bj := bound_port_of_pos aa ab a1 a2 j in
      let max_steps := aa + ab in
      match resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bi,
            resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bj with
      | Some qi, Some qj => Some (mk_link qi qj)
      | _, _ => None
      end
  end.

(** Boolean equality on pairs of port references (componentwise). *)
Definition port_ref_pair_eqb (l1 l2 : port_ref * port_ref) : bool :=
  andb (port_ref_eqb (fst l1) (fst l2)) (port_ref_eqb (snd l1) (snd l2)).

(** [remove_dup_links ls] removes duplicate links from [ls] (keeping the first
    occurrence), using [port_ref_pair_eqb] for equality. *)
Fixpoint remove_dup_links (ls : list (port_ref * port_ref)) : list (port_ref * port_ref) :=
  match ls with
  | nil => nil
  | x :: xs =>
      let rest := remove_dup_links xs in
      if existsb (fun y => port_ref_pair_eqb x y) rest then rest else x :: rest
  end.

(** Deduplication only removes elements, never adds them: anything present in
    the result was already present in the input. *)
Lemma In_remove_dup_links (x : port_ref * port_ref) (ls : list (port_ref * port_ref)) :
  In x (remove_dup_links ls) -> In x ls.
Proof.
  induction ls as [|h t IH]; intro H.
  - inversion H.
  - set (E := existsb (fun y : port_ref * port_ref => port_ref_pair_eqb h y) (remove_dup_links t)).
    change (In x (if E then remove_dup_links t else h :: remove_dup_links t)) in H.
    destruct E eqn:HEx.
    + (* h dropped as a duplicate: H : In x (remove_dup_links t) *)
      apply IH in H.
      exact (or_intror H).
    + (* h kept: H : In x (h :: remove_dup_links t) *)
      inversion H.
      * subst x.
        exact (or_introl eq_refl).
      * apply IH in H0.
        exact (or_intror H0).
Qed.

(** The list of links materialized by the wires of [r]: one link per
    [(EpBound, EpBound)] connection that is not degenerate, deduplicated (several
    wire connections in the same identification path resolve to the same link). *)
Definition wire_links (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) : list (port_ref * port_ref) :=
  remove_dup_links (flat_map (fun c =>
    match wire_link A Ar N a1 a2 r c with
    | None => nil
    | Some l => l :: nil
    end) (ru_conn r)).

(** A materialized wire link is always in canonical ([mk_link]) orientation:
    the only [Some] branch of [wire_link] returns [mk_link qi qj], so any link
    it produces satisfies [l = mk_link (fst l) (snd l)]. This is what lets the
    wire part of [splice_links] satisfy [well_formed.wf_canonical]. *)
Lemma wire_link_canonical (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (c : connection A) (l : port_ref * port_ref)
      (Hwl : wire_link A Ar N a1 a2 r c = Some l) :
  l = mk_link (fst l) (snd l).
Proof.
  set (wp := wire_positions A c).
  change (match wp with
          | None => None
          | Some (i, j) =>
              let aa := Ar (fst (ru_lhs r)) in
              let ab := Ar (snd (ru_lhs r)) in
              let bi := bound_port_of_pos aa ab a1 a2 i in
              let bj := bound_port_of_pos aa ab a1 a2 j in
              let max_steps := aa + ab in
              match resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bi,
                    resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bj with
              | Some qi, Some qj => Some (mk_link qi qj)
              | _, _ => None
              end
          end = Some l) in Hwl.
  destruct wp as [ij|].
  - (* wire_positions = Some (i, j) *)
    destruct ij as [i j].
    set (ms := Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
    set (bi := bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i).
    set (bj := bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j).
    change (match resolve_wire_endpoint_ho A Ar N a1 a2 r ms bi,
            resolve_wire_endpoint_ho A Ar N a1 a2 r ms bj with
           | Some qi, Some qj => Some (mk_link qi qj)
           | _, _ => None end = Some l) in Hwl.
    set (ri := resolve_wire_endpoint_ho A Ar N a1 a2 r ms bi).
    set (rj := resolve_wire_endpoint_ho A Ar N a1 a2 r ms bj).
    change (match ri, rj with
           | Some qi, Some qj => Some (mk_link qi qj)
           | _, _ => None end = Some l) in Hwl.
    destruct ri as [qi|].
    + destruct rj as [qj|].
      * (* Some qi, Some qj: wire_link = Some (mk_link qi qj) *)
        simpl in Hwl.
        injection Hwl as Hl. subst l.
        symmetry.
        exact (mk_link_idempotent qi qj).
      * (* Some qi, None: wire_link = None *)
        simpl in Hwl.
        discriminate Hwl.
    + (* None, _: wire_link = None *)
      simpl in Hwl.
      discriminate Hwl.
  - (* wire_positions = None: wire_link = None *)
    simpl in Hwl.
    discriminate Hwl.
Qed.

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

(**************************************************************************)
(** ** The raw splice *)

(** The agents of [raw_splice A Ar N a1 a2 r]: the agents of [N] other than
    [a1] and [a2], followed by the freshened agents of the RHS of [r]. *)
Definition splice_agents (A : Type) (N : Net A) (a1 a2 : nat) (r : Rule A) : list (nat * A) :=
  filter (fun p => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2)) (nt_agents N)
  ++ map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)).

(** The links of [raw_splice A Ar N a1 a2 r]:
    * the links of [N] other than the main–main link **and** other than the
      links incident to a wire boundary position, with their endpoints rewired
      (hand-off boundary ports are redirected to the freshened RHS port; the
      remaining endpoints are kept);
    * followed by the freshened links of the RHS of [r];
    * followed by the links **materialized** by the wires of [r] (one per
      [(EpBound, EpBound)] connection, joining the far endpoints of the net
      links that were incident to the two boundary positions).

    The wire-boundary links are dropped (not rewired): their far endpoints are
    rejoined by the wire materialization, so rewiring them would either
    reference a removed port or double-connect a far endpoint.

    Every link is stored in its **canonical orientation** ([mk_link] form): the
    rewired and freshened links are canonicalized after their endpoints are
    computed, and the wire links are canonical by construction. This is what
    makes the spliced net satisfy [well_formed.wf_canonical]. *)
Definition splice_links (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) : list (port_ref * port_ref) :=
  map (fun l => mk_link (fst (rewire_link A Ar N a1 a2 r l))
                          (snd (rewire_link A Ar N a1 a2 r l)))
      (filter (fun l => negb (is_main_main_link a1 a2 l)
                        && negb (link_incident_wire_bound A Ar a1 a2 r l))
              (nt_links N))
  ++ map (fun l => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r))
  ++ wire_links A Ar N a1 a2 r.

(** [raw_splice A Ar N a1 a2 r] is the raw rewrite step on the net [N] at the
    active pair ([a1], [a2]) using the rule [r]: it removes the agents [a1]
    and [a2] and the main–main link between them, inserts the RHS of [r] with
    fresh agent ids (disjoint from [N]'s, by [fresh_id]), and rewires every
    link of [N] incident to a boundary port to the matching freshened RHS free
    port.

    **Orientation convention.** [a1] is the agent whose label is
    [fst (ru_lhs r)] and [a2] the agent whose label is [snd (ru_lhs r)].
    Callers enforce this ([step_intro] pins it with an explicit premise).

    **Boundary convention.** The boundary of the pair is the list of the aux
    ports of [a1] in port order [1 .. Ar (fst (ru_lhs r))], followed by the aux
    ports of [a2] in port order [1 .. Ar (snd (ru_lhs r))]. Its length is
    [Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))] = [length (ru_iface r)] (by
    [sys_valid_len]), and position [i] (0-based) of the boundary corresponds
    positionally to the [i]-th element of [ru_iface r].

    The result is well-formed under the premises of [raw_splice_wf]. *)
Definition raw_splice (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) : Net A :=
  mkNet A (splice_agents A N a1 a2 r) (splice_links A Ar N a1 a2 r).

(**************************************************************************)
(** ** Lookup on a concatenation *)

(** The left-to-right lookup in a concatenation: it is the lookup in the first
    list when that finds the id, and the lookup in the second list otherwise. *)
Lemma agent_label_lookup_app (A : Type) (a : nat) (l1 l2 : list (nat * A)) :
  agent_label_lookup A a (l1 ++ l2) =
    match agent_label_lookup A a l1 with
    | Some _ => agent_label_lookup A a l1
    | None => agent_label_lookup A a l2
    end.
Proof.
  induction l1 as [|(id, lbl) rest IH]; simpl.
  - reflexivity.
  - destruct (Nat.eqb id a) eqn:Hb.
    + apply (Nat.eqb_eq id a) in Hb. subst id.
      simpl. reflexivity.
    + simpl.
      rewrite IH.
      reflexivity.
Qed.

(** [negb (Nat.eqb a b) = true] exactly when [a <> b]. *)
Lemma negb_eqb_true (a b : nat) : negb (Nat.eqb a b) = true <-> a <> b.
Proof.
  split.
  - intro H. intro Heq. rewrite <- Heq in H.
    assert (Ht : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
    rewrite Ht in H. simpl in H. discriminate H.
  - intro Hneq. destruct (Nat.eqb a b) eqn:Hb.
    + exfalso. apply Hneq. apply (proj1 (Nat.eqb_eq a b)). exact Hb.
    + simpl. reflexivity.
Qed.

(** If the id is absent from the list, the lookup returns [None]. *)
Lemma agent_label_lookup_None (A : Type) (a : nat) (l : list (nat * A)) :
  ~ In a (map fst l) -> agent_label_lookup A a l = None.
Proof.
  intros Hnot.
  destruct (agent_label_lookup A a l) as [x|] eqn:Hlook.
  - exfalso.
    apply Hnot.
    apply (In_map fst l (a, x)).
    exact (agent_label_lookup_Some_In A a l x Hlook).
  - reflexivity.
Qed.

(**************************************************************************)
(** ** Agent labels in the splice *)

(** The label of a freshened RHS agent in [raw_splice] is the label of the
    original agent in the RHS. *)
Lemma raw_splice_agent_label_fresh (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (x : nat) (la : A) (Hx : In (x, la) (nt_agents (ru_rhs r))) :
  agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N x) = Some la.
Proof.
  unfold agent_label, raw_splice.
  set (fresh := fun p : nat * A => (fresh_id A N (fst p), snd p)).
  change (agent_label_lookup A (fresh_id A N x)
            (splice_agents A N a1 a2 r) = Some la).
  unfold splice_agents.
  set (P := fun p : nat * A => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2)).
  change (agent_label_lookup A (fresh_id A N x)
            (filter P (nt_agents N) ++ map fresh (nt_agents (ru_rhs r))) = Some la).
  (* The freshened id is not in the filtered part of [N]'s agents. *)
  assert (Hnot : ~ In (fresh_id A N x) (map fst (filter P (nt_agents N)))).
  { intros H.
    apply (In_map_inv fst (filter P (nt_agents N)) (fresh_id A N x)) in H as [p [Hp Hfp]].
    apply (proj1 (filter_In P p (nt_agents N))) in Hp.
    destruct Hp as [Hp _].
    assert (Hmap : In (fst p) (map fst (nt_agents N))).
    { apply (In_map fst (nt_agents N) p). exact Hp. }
    rewrite Hfp in Hmap.
    apply (fresh_id_notin_N A N x).
    exact Hmap. }
  (* The lookup in the concatenation reduces to the lookup in the freshened
     RHS part (the id is absent from the filtered part). *)
  rewrite (agent_label_lookup_app A (fresh_id A N x) (filter P (nt_agents N))
                            (map fresh (nt_agents (ru_rhs r)))).
  (* The lookup in the filtered part is None (the freshened id is absent). *)
  assert (Hnone : agent_label_lookup A (fresh_id A N x) (filter P (nt_agents N)) = None).
  { exact (agent_label_lookup_None A (fresh_id A N x) (filter P (nt_agents N)) Hnot). }
  rewrite Hnone.
  simpl.
  (* The freshened agent (fresh_id A N x, la) is present in the freshened RHS
     part, and the part is functional on it (unique RHS ids + injective shift). *)
  apply (agent_label_lookup_In A (fresh_id A N x) (map fresh (nt_agents (ru_rhs r))) la).
  - (* In (fresh_id A N x, la) (map fresh (nt_agents (ru_rhs r))) *)
    apply (In_map fresh (nt_agents (ru_rhs r)) (x, la)).
    exact Hx.
  - (* functional on (fresh_id A N x) *)
    intros l1 l2 H1 H2.
    apply (In_map_inv fresh (nt_agents (ru_rhs r)) (fresh_id A N x, l1)) in H1 as [p1 [Hp1 Hf1]].
    apply (In_map_inv fresh (nt_agents (ru_rhs r)) (fresh_id A N x, l2)) in H2 as [p2 [Hp2 Hf2]].
    destruct p1 as [x1 la1]; destruct p2 as [x2 la2].
    unfold fresh in Hf1, Hf2.
    injection Hf1 as Hf1a Hf1l.
    injection Hf2 as Hf2a Hf2l.
    subst l1 l2.
    apply (fresh_id_inj A N x1 x) in Hf1a.
    apply (fresh_id_inj A N x2 x) in Hf2a.
    subst x1 x2.
    exact (wf_ids_functional Hrhs x la1 la2 Hp1 Hp2).
Qed.

(** The label of a kept agent (neither [a1] nor [a2]) in [raw_splice] is the
    same as in [N]. *)
Lemma raw_splice_agent_label_kept (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hwf : well_formed A Ar N)
      (x : nat) (la : A)
      (Hx1 : x <> a1) (Hx2 : x <> a2)
      (Hlab : agent_label A N x = Some la) :
  agent_label A (raw_splice A Ar N a1 a2 r) x = Some la.
Proof.
  unfold agent_label, raw_splice.
  set (fresh := fun p : nat * A => (fresh_id A N (fst p), snd p)).
  change (agent_label_lookup A x (splice_agents A N a1 a2 r) = Some la).
  unfold splice_agents.
  set (P := fun p : nat * A => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2)).
  change (agent_label_lookup A x
            (filter P (nt_agents N) ++ map fresh (nt_agents (ru_rhs r))) = Some la).
  (* (x, la) is in the filtered part. *)
  assert (Hin : In (x, la) (filter P (nt_agents N))).
  { apply (proj2 (filter_In P (x, la) (nt_agents N))).
    split.
    - exact (agent_label_Some_In A N x la Hlab).
    - simpl.
      apply andb_true_iff.
      split.
      + apply (proj2 (negb_eqb_true x a1)). exact Hx1.
      + apply (proj2 (negb_eqb_true x a2)). exact Hx2. }
  (* The lookup in the filtered part is Some la. *)
  assert (Hlook : agent_label_lookup A x (filter P (nt_agents N)) = Some la).
  { apply (agent_label_lookup_In A x (filter P (nt_agents N)) la Hin).
    intros l1 l2 H1 H2.
    apply (wf_ids_functional Hwf x l1 l2).
    - apply (proj1 (filter_In P (x, l1) (nt_agents N))) in H1. destruct H1 as [H1' _]. exact H1'.
    - apply (proj1 (filter_In P (x, l2) (nt_agents N))) in H2. destruct H2 as [H2' _]. exact H2'. }
  (* x is not in the freshened RHS part. *)
  assert (Hnot : ~ In x (map fst (map fresh (nt_agents (ru_rhs r))))).
  { intros H.
    apply (In_map_inv fst (map fresh (nt_agents (ru_rhs r))) x) in H as [q [Hq Hqx]].
    apply (In_map_inv fresh (nt_agents (ru_rhs r)) q) in Hq as [p [Hp Hqp]].
    subst q.
    simpl in Hqx.
    apply (fresh_id_notin_N A N (fst p)).
    rewrite Hqx.
    apply (proj1 (has_agent_In A N x)).
    unfold has_agent.
    intro Hnone.
    rewrite Hlab in Hnone.
    discriminate Hnone. }
  (* The lookup in the concatenation is the lookup in the filtered part (the
     id is present there), which is Some la. *)
  rewrite (agent_label_lookup_app A x (filter P (nt_agents N))
                            (map fresh (nt_agents (ru_rhs r)))).
  change (match agent_label_lookup A x (filter P (nt_agents N)) with
          | Some _ => agent_label_lookup A x (filter P (nt_agents N))
          | None => agent_label_lookup A x (map fresh (nt_agents (ru_rhs r)))
          end = Some la).
  rewrite Hlook.
  simpl.
  reflexivity.
Qed.

(**************************************************************************)
(** ** List facts for the well-formedness proof *)

(** Mapping [fst] over a filter whose predicate depends only on [fst] commutes
    with filtering the id list: [map fst (filter (Q o fst) l)] is the id list
    [map fst l] filtered by [Q]. This lets [wf_ids] of the kept part of the
    splice be read off directly from [wf_ids] of [N] (via [NoDup_filter])
    without first showing the kept agent list is [NoDup] as a list of pairs. *)
Lemma map_fst_filter_fst (A : Type) (Q : nat -> bool) (l : list (nat * A)) :
  map fst (filter (fun p => Q (fst p)) l) = filter Q (map fst l).
Proof.
  induction l as [|(x, la) rest IH]; simpl.
  - reflexivity.
  - destruct (Q x) eqn:Hq.
    + simpl. f_equal. apply IH.
    + simpl. f_equal. apply IH.
Qed.

(** Unique ids as a list of pairs imply the pair list itself is [NoDup]: two
    equal pairs have equal ids, and a [NoDup] id list forbids a repeated id. *)
Lemma nodup_fst_nodup (A : Type) (l : list (nat * A)) :
  NoDup (map fst l) -> NoDup l.
Proof.
  induction l as [|(x, la) rest IH]; intros Hnd.
  - apply NoDup_nil.
  - apply NoDup_cons_iff.
    split.
    + (* ~ In (x, la) rest *)
      intros Hin.
      apply (NoDup_cons_notin nat x (map fst rest) Hnd).
      apply (In_map fst rest (x, la)).
      exact Hin.
    + (* NoDup rest *)
      apply IH.
      apply (NoDup_cons_nodup nat x (map fst rest) Hnd).
Qed.

(**************************************************************************)
(** ** The main port is used only by the main link *)

(** [is_main_main_link] recognizes the main–main link in either orientation. *)
Lemma is_main_main_link_pos (a1 a2 : nat) :
  is_main_main_link a1 a2 ((a1, 0), (a2, 0)) = true.
Proof.
  unfold is_main_main_link. simpl.
  apply (proj2 (orb_true_iff _ _)).
  left.
  repeat (
    try (apply (proj2 (andb_true_iff _ _)); split);
    try (apply (proj2 (Nat.eqb_eq _ _)); reflexivity);
    try reflexivity
  ).
Qed.

(** The main–main-link test is orientation-independent: the swapped link
    [((a2, 0), (a1, 0))] is also recognized as the main–main link of
    ([a1], [a2]). *)
Lemma is_main_main_link_neg (a1 a2 : nat) :
  is_main_main_link a1 a2 ((a2, 0), (a1, 0)) = true.
Proof.
  unfold is_main_main_link. simpl.
  apply (proj2 (orb_true_iff _ _)).
  right.
  repeat (
    try (apply (proj2 (andb_true_iff _ _)); split);
    try (apply (proj2 (Nat.eqb_eq _ _)); reflexivity);
    try reflexivity
  ).
Qed.
(**************************************************************************)
(** ** The main port is used only by the main link *)

(** In a well-formed net with active pair ([a1], [a2]), the only link ending at
    a main port of the pair — [(a1, 0)] or [(a2, 0)] — is the main–main link.
    Port-injectivity ([link_unique]) forces any two links ending at the same
    port to share their other end, and the active pair supplies the main–main
    link as one such link. This is what makes every other link incident to [a1]
    (resp. [a2]) land on an auxiliary port in range, so that [raw_splice]
    rewires it. *)
Lemma main_port_only_main_link (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
      (Hwf : well_formed A Ar N)
      (Hap : is_active_pair A Ar N a1 a2)
      (l : port_ref * port_ref)
      (Hl : In l (nt_links N))
      (m : port_ref)
      (Hm : m = (a1, 0) \/ m = (a2, 0))
      (He : link_end l m) :
  is_main_main_link a1 a2 l = true.
Proof.
  unfold is_active_pair in Hap.
  destruct Hap as [Hneq [Haa [Hba Hablink]]].
  (* The main–main link joins (a1,0) and (a2,0), in both orientations. *)
  assert (Hhe12 : has_link A N (a1, 0) (a2, 0)). { exact Hablink. }
  assert (Hhe21 : has_link A N (a2, 0) (a1, 0)).
  { exact (proj1 (has_link_sym A N (a1, 0) (a2, 0)) Hablink). }
  destruct Hm as [Hm|Hm].
  - (* m = (a1, 0) *)
    subst m.
    destruct He as [He|He].
    + (* fst l = (a1,0): l = ((a1,0),(b,q)). *)
      change (fst l = (a1, 0)) in He.
      destruct l as [[a p] [b q]].
      injection He as Ha Hpp. subst a p.
      assert (Hl1 : has_link A N (a1, 0) (b, q)).
      { left. exact Hl. }
      assert (Heq : (b, q) = (a2, 0)).
      { exact (link_unique A Ar N Hwf (a1, 0) (b, q) (a2, 0) Hl1 Hhe12). }
      injection Heq as Hb Hq. subst b q.
      change (is_main_main_link a1 a2 ((a1, 0), (a2, 0)) = true).
      exact (is_main_main_link_pos a1 a2).
    + (* snd l = (a1,0): l = ((b,q),(a1,0)). *)
      change (snd l = (a1, 0)) in He.
      destruct l as [[a p] [b q]].
      injection He as Hb Hqq. subst b q.
      assert (Hl1 : has_link A N (a1, 0) (a, p)).
      { right. exact Hl. }
      assert (Heq : (a, p) = (a2, 0)).
      { exact (link_unique A Ar N Hwf (a1, 0) (a, p) (a2, 0) Hl1 Hhe12). }
      injection Heq as Ha Hp. subst a p.
      change (is_main_main_link a1 a2 ((a2, 0), (a1, 0)) = true).
      exact (is_main_main_link_neg a1 a2).
  - (* m = (a2, 0) *)
    subst m.
    destruct He as [He|He].
    + (* fst l = (a2,0): l = ((a2,0),(b,q)). *)
      change (fst l = (a2, 0)) in He.
      destruct l as [[a p] [b q]].
      injection He as Ha Hpp. subst a p.
      assert (Hl1 : has_link A N (a2, 0) (b, q)).
      { left. exact Hl. }
      assert (Heq : (b, q) = (a1, 0)).
      { exact (link_unique A Ar N Hwf (a2, 0) (b, q) (a1, 0) Hl1 Hhe21). }
      injection Heq as Hb Hq. subst b q.
      change (is_main_main_link a1 a2 ((a2, 0), (a1, 0)) = true).
      exact (is_main_main_link_neg a1 a2).
    + (* snd l = (a2,0): l = ((b,q),(a2,0)). *)
      change (snd l = (a2, 0)) in He.
      destruct l as [[a p] [b q]].
      injection He as Hb Hqq. subst b q.
      assert (Hl1 : has_link A N (a2, 0) (a, p)).
      { right. exact Hl. }
      assert (Heq : (a, p) = (a1, 0)).
      { exact (link_unique A Ar N Hwf (a2, 0) (a, p) (a1, 0) Hl1 Hhe21). }
      injection Heq as Ha Hp. subst a p.
      change (is_main_main_link a1 a2 ((a1, 0), (a2, 0)) = true).
      exact (is_main_main_link_pos a1 a2).
Qed.

(**************************************************************************)
(** ** Characterizing [rewire_endpoint] *)

(** The three clauses of [rewire_endpoint], made explicit as equalities. These
    pin down exactly which port reference an endpoint is sent to, and are the
    computational backbone of the well-formedness proof: [rewire_endpoint_valid]
    (the rewired port is a valid splice port) and [rewire_endpoint_inj] (two
    distinct links do not rewire onto a shared port) both reduce to these.

    The proofs evaluate the nested [if]s: the agent test is decided by
    [Nat.eqb_eq] (or by [a1 <> a2] in the [a2] clause), and the port-range test
    by the [Nat.leb] premises. *)

(** An endpoint at [a1] on an in-range auxiliary port [1 .. Ar (fst (ru_lhs r))]
    is redirected from boundary position [p - 1] (see [rewire_at_bound]). *)
Lemma rewire_endpoint_a1 (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (p : nat)
      (Hlo : Nat.leb 1 p = true)
      (Hhi : Nat.leb p (Ar (fst (ru_lhs r))) = true) :
  rewire_endpoint A Ar N a1 a2 r (a1, p)
    = rewire_at_bound A Ar N r (p - 1) (a1, p).
Proof.
  unfold rewire_endpoint.
  simpl.
  assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
  rewrite Heq.
  simpl in Hlo.
  rewrite Hlo, Hhi.
  simpl.
  reflexivity.
Qed.

(** An endpoint at [a2] on an in-range auxiliary port [1 .. Ar (snd (ru_lhs r))]
    is redirected from boundary position
    [Ar (fst (ru_lhs r)) + (p - 1)]. The premise [a1 <> a2] decides the first
    agent test against [a1]. *)
Lemma rewire_endpoint_a2 (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (p : nat)
      (Hlo : Nat.leb 1 p = true)
      (Hhi : Nat.leb p (Ar (snd (ru_lhs r))) = true) :
  rewire_endpoint A Ar N a1 a2 r (a2, p)
    = rewire_at_bound A Ar N r (Ar (fst (ru_lhs r)) + (p - 1)) (a2, p).
Proof.
  unfold rewire_endpoint.
  simpl.
  assert (Hneqb : Nat.eqb a2 a1 = false).
  { apply (not_true_is_false (Nat.eqb a2 a1)).
    intro H.
    apply (proj1 (Nat.eqb_eq a2 a1)) in H.
    apply Hneq. symmetry. exact H. }
  rewrite Hneqb.
  simpl.
  assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
  rewrite Heq.
  simpl in Hlo.
  rewrite Hlo, Hhi.
  simpl.
  reflexivity.
Qed.

(** An endpoint at an agent that is neither [a1] nor [a2] is kept unchanged. *)
Lemma rewire_endpoint_kept (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (x p : nat)
      (Hx1 : Nat.eqb x a1 = false)
      (Hx2 : Nat.eqb x a2 = false) :
  rewire_endpoint A Ar N a1 a2 r (x, p) = (x, p).
Proof.
  unfold rewire_endpoint.
  simpl.
  rewrite Hx1, Hx2.
  simpl.
  reflexivity.
Qed.

(** [rewire_at_bound] on a **hand-off** boundary position: if the connection
    for boundary position [i] is a hand-off carrying port [pr], the result is
    the freshened [pr]. *)
Lemma rewire_at_bound_handoff (A : Type) (Ar : A -> nat) (N : Net A) (r : Rule A)
      (i : nat) (e : port_ref) (c : connection A) (pr : port_ref)
      (Hconn : conn_of_bound A (ru_conn r) i = Some c)
      (Hhp : handoff_port A c = Some pr) :
  rewire_at_bound A Ar N r i e = freshen_pr A N pr.
Proof.
  unfold rewire_at_bound.
  rewrite Hconn.
  rewrite Hhp.
  simpl.
  reflexivity.
Qed.

(** A wire connection carries no hand-off port. *)
Lemma is_wire_conn_no_handoff (A : Type) (c : connection A) :
  is_wire_conn A c = true -> handoff_port A c = None.
Proof.
  intro Hwire.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hwire; try discriminate Hwire.
  reflexivity.
Qed.

(** [rewire_at_bound] on a **wire** boundary position (or a failed lookup): the
    endpoint is kept unchanged. *)
Lemma rewire_at_bound_wire (A : Type) (Ar : A -> nat) (N : Net A) (r : Rule A)
      (i : nat) (e : port_ref) (c : connection A)
      (Hconn : conn_of_bound A (ru_conn r) i = Some c)
      (Hwire : is_wire_conn A c = true) :
  rewire_at_bound A Ar N r i e = e.
Proof.
  unfold rewire_at_bound.
  rewrite Hconn.
  assert (Hhp : handoff_port A c = None).
  { exact (is_wire_conn_no_handoff A c Hwire). }
  rewrite Hhp.
  simpl.
  reflexivity.
Qed.

(**************************************************************************)
(** ** Connection lookup facts *)

(** [In i (bound_flat conn)] means some connection in [conn] carries the
    [EpBound i] endpoint. *)
Lemma bound_flat_In (A : Type) (conn : list (connection A)) (i : nat) :
  In i (bound_flat A conn) -> exists c, In c conn /\ conn_contains_bound A c i = true.
Proof.
  induction conn as [|c rest IH]; intros Hin.
  - inversion Hin.
  - simpl in Hin.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hin.
    + (* (EpBound i1, EpBound i2) *)
      destruct Hin as [H|Hin].
      * subst i. exists (EpBound i1, EpBound i2). split; [left; reflexivity | ].
        simpl. assert (Ht : Nat.eqb i1 i1 = true). { apply (proj2 (Nat.eqb_eq i1 i1)). reflexivity. }
        rewrite Ht. simpl. reflexivity.
      * destruct Hin as [H|Hin].
        ** subst i. exists (EpBound i1, EpBound i2). split; [left; reflexivity | ].
           simpl. assert (Ht : Nat.eqb i2 i2 = true). { apply (proj2 (Nat.eqb_eq i2 i2)). reflexivity. }
           rewrite Ht. rewrite Bool.orb_true_r. reflexivity.
        ** apply IH in Hin. destruct Hin as [c [Hc Hcb]].
           exists c. split; [right; assumption | assumption].
    + (* (EpBound i1, EpAgent p2) *)
      destruct Hin as [H|Hin].
      * subst i. exists (EpBound i1, EpAgent p2). split; [left; reflexivity | ].
        simpl. assert (Ht : Nat.eqb i1 i1 = true). { apply (proj2 (Nat.eqb_eq i1 i1)). reflexivity. }
        rewrite Ht. simpl. reflexivity.
      * apply IH in Hin. destruct Hin as [c [Hc Hcb]].
        exists c. split; [right; assumption | assumption].
    + (* (EpAgent p1, EpBound i2) *)
      destruct Hin as [H|Hin].
      * subst i. exists (EpAgent p1, EpBound i2). split; [left; reflexivity | ].
        simpl. assert (Ht : Nat.eqb i2 i2 = true). { apply (proj2 (Nat.eqb_eq i2 i2)). reflexivity. }
        rewrite Ht. simpl. reflexivity.
      * apply IH in Hin. destruct Hin as [c [Hc Hcb]].
        exists c. split; [right; assumption | assumption].
    + (* (EpAgent _, EpAgent _): the flat contribution is nil *)
      apply IH in Hin. destruct Hin as [c [Hc Hcb]].
      exists c. split; [right; assumption | assumption].
Qed.

(** [find] returns [Some] when some element of the list satisfies the
    predicate. *)
Lemma find_Some (X : Type) (P : X -> bool) (l : list X) :
  (exists x, In x l /\ P x = true) -> exists x, find P l = Some x.
Proof.
  induction l as [|x rest IH]; intros Hex.
  - destruct Hex as [x [Hx _]]. inversion Hx.
  - destruct (P x) eqn:Hpx.
    + destruct Hex as [y [Hy HyP]].
      exists x. simpl. rewrite Hpx. simpl. reflexivity.
    + destruct Hex as [y [Hy HyP]].
      destruct Hy as [|Hy].
      * exfalso. subst y. rewrite Hpx in HyP. discriminate HyP.
      * destruct (IH (ex_intro _ y (conj Hy HyP))) as [z Hz].
        exists z. simpl. rewrite Hpx. simpl. exact Hz.
Qed.

(** Under [conn_valid] and [i] in range, the lookup [conn_of_bound] succeeds:
    there is a connection in [conn] containing [EpBound i]. *)
Lemma conn_of_bound_Some (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn)
      (i : nat) (Hrange : i < Ar (fst lhs) + Ar (snd lhs)) :
  exists c, conn_of_bound A conn i = Some c /\ In c conn.
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  change (i < n) in Hrange.
  assert (Hin : In i (bound_flat A conn)).
  { apply (Permutation_in i (Permutation_sym (conn_valid_bound A Ar lhs rhs conn H))).
    apply (proj2 (in_seq n 0 i)).
    split; [lia | lia]. }
  destruct (bound_flat_In A conn i Hin) as [c [Hc Hcb]].
  set (P := fun c : connection A => conn_contains_bound A c i).
  destruct (find_Some _ P conn (ex_intro _ c (conj Hc Hcb))) as [c' Hfind].
  exists c'.
  split.
  - unfold conn_of_bound. exact Hfind.
  - exact (proj1 (find_some P conn Hfind)).
Qed.

(** The hand-off port of a connection in [cs] occurs in [agent_flat cs]: a
    hand-off contributes exactly its [EpAgent] port to the flattened agent
    list. This is the bridge from a looked-up hand-off port to the RHS
    interface (via [conn_valid_agent]). *)
Lemma handoff_port_in_agent_flat (A : Type) (cs : list (connection A)) (c : connection A)
      (pr : port_ref)
      (Hc : In c cs) (Hhp : handoff_port A c = Some pr) :
  In pr (agent_flat A cs).
Proof.
  induction cs as [|c0 rest IH].
  - inversion Hc.
  - destruct Hc as [Hhead|Htail].
    + subst c.
      destruct c0 as [e1 e2]; destruct e1; destruct e2; simpl in Hhp; try discriminate Hhp.
      * injection Hhp as Hpr. subst p. simpl. left. reflexivity.
      * injection Hhp as Hpr. subst p. simpl. left. reflexivity.
    + apply IH in Htail.
      destruct c0 as [e1 e2]; destruct e1; destruct e2; simpl.
      * exact Htail.
      * right. exact Htail.
      * right. exact Htail.
      * right. right. exact Htail.
Qed.

(** [bound_pos_of] on an in-range aux port of [a1] (resp. [a2]) yields the
    corresponding boundary position. These pin down the positional convention
    used by [rewire_endpoint]. *)
Lemma bound_pos_of_a1 (Ar_alpha Ar_beta : nat) (a1 a2 : nat) (p : nat)
      (Hlo : Nat.leb 1 p = true) (Hhi : Nat.leb p Ar_alpha = true) :
  bound_pos_of Ar_alpha Ar_beta a1 a2 (a1, p) = Some (p - 1).
Proof.
  destruct p eqn:Hp.
  - simpl in Hlo. discriminate Hlo.
  - simpl.
    assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
    rewrite Heq.
    simpl in Hhi.
    rewrite Hhi.
    simpl.
    reflexivity.
Qed.

Lemma bound_pos_of_a2 (Ar_alpha Ar_beta : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (p : nat)
      (Hlo : Nat.leb 1 p = true) (Hhi : Nat.leb p Ar_beta = true) :
  bound_pos_of Ar_alpha Ar_beta a1 a2 (a2, p) = Some (Ar_alpha + (p - 1)).
Proof.
  destruct p eqn:Hp.
  - simpl in Hlo. discriminate Hlo.
  - simpl.
    assert (Hneqb : Nat.eqb a2 a1 = false).
    { apply (not_true_is_false (Nat.eqb a2 a1)).
      intro H. apply (proj1 (Nat.eqb_eq a2 a1)) in H. apply Hneq. symmetry. exact H. }
    rewrite Hneqb.
    simpl.
    assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
    rewrite Heq.
    simpl in Hhi.
    rewrite Hhi.
    simpl.
    reflexivity.
Qed.

(** [is_wire_bound_pos] on a boundary port [e] at position [i] is exactly
    [is_wire_conn] of the connection looked up for [i]. *)
Lemma is_wire_bound_pos_of_conn (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (i : nat) (e : port_ref)
      (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = Some i)
      (c : connection A) (Hc : conn_of_bound A (ru_conn r) i = Some c) :
  is_wire_bound_pos A Ar a1 a2 r e = is_wire_conn A c.
Proof.
  unfold is_wire_bound_pos.
  rewrite Hpos.
  rewrite Hc.
  simpl.
  reflexivity.
Qed.

(** If an end [e] of a link [l] is a wire boundary position, then [l] is
    incident to a wire boundary. *)
Lemma link_incident_wire_bound_end (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (l : port_ref * port_ref) (e : port_ref)
      (He : link_end l e)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r e = true) :
  link_incident_wire_bound A Ar a1 a2 r l = true.
Proof.
  unfold link_incident_wire_bound.
  destruct He as [He|He].
  - subst e. rewrite Hwb. simpl. reflexivity.
  - subst e. rewrite Hwb. rewrite Bool.orb_true_r. reflexivity.
Qed.

(** A connection that carries [EpBound i] but has no hand-off port is a wire. *)
Lemma handoff_port_None_wire (A : Type) (c : connection A) (i : nat)
      (Hhb : conn_contains_bound A c i = true)
      (Hhp : handoff_port A c = None) :
  is_wire_conn A c = true.
Proof.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hhb, Hhp; try discriminate Hhp.
  - (* (EpBound i1, EpBound i2): a wire *)
    reflexivity.
  - (* (EpAgent _, EpAgent _): carries no EpBound — Hhb : false = true *)
    exfalso. discriminate Hhb.
Qed.

(** A **hand-off** boundary position rewires to a valid splice port: the
    hand-off port is a free port of the RHS (it occurs in [agent_flat], which
    is a permutation of the RHS interface), so its freshening is a fresh agent
    of the RHS with an in-range port. The wire case is excluded by
    [Hnotwirec]. This is the per-endpoint ingredient of [raw_splice_wf] for
    hand-off boundary ports. *)
Lemma handoff_rewire_valid (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (i : nat) (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
      (c : connection A) (Hc : conn_of_bound A (ru_conn r) i = Some c) (Hcin : In c (ru_conn r))
      (Hnotwirec : is_wire_conn A c = false)
      (e : port_ref) :
  exists la, agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_at_bound A Ar N r i e)) = Some la
            /\ port_of (rewire_at_bound A Ar N r i e) <= Ar la.
Proof.
  destruct (handoff_port A c) as [pr|] eqn:Hhp.
  - (* hand-off: rewire to freshen_pr pr *)
    assert (Hrw : rewire_at_bound A Ar N r i e = freshen_pr A N pr).
    { exact (rewire_at_bound_handoff A Ar N r i e c pr Hc Hhp). }
    assert (Haf : In pr (agent_flat A (ru_conn r))).
    { exact (handoff_port_in_agent_flat A (ru_conn r) c pr Hcin Hhp). }
    assert (Hiface : In pr (interface A Ar (ru_rhs r))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)). exact Haf. }
    assert (Hfree : is_free A Ar (ru_rhs r) pr).
    { exact (interface_free A Ar (ru_rhs r) Hrhs pr Hiface). }
    destruct Hfree as [la' [Hal' [Hpb _]]].
    assert (Hagent : In (agent_of pr, la') (nt_agents (ru_rhs r))).
    { exact (agent_label_Some_In A (ru_rhs r) (agent_of pr) la' Hal'). }
    exists la'; split; [
      rewrite Hrw;
      exact (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs (agent_of pr) la' Hagent)
    |
      rewrite Hrw;
      exact Hpb
    ].
  - (* wire: impossible (Hnotwirec) *)
    exfalso.
    assert (Hhb : conn_contains_bound A c i = true).
    { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hc)). }
    assert (Hwire : is_wire_conn A c = true).
    { exact (handoff_port_None_wire A c i Hhb Hhp). }
    rewrite Hwire in Hnotwirec. discriminate Hnotwirec.
Qed.

(**************************************************************************)
(** ** Hand-off port uniqueness *)

(** The agent ports carried by a single [connection] (0, 1, or 2): the
    per-connection segment that [agent_flat] flattens. *)
Definition agent_ports_of (A : Type) (c : connection A) : list port_ref :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpAgent p, EpAgent q => p :: q :: nil
      | EpAgent p, EpBound _ => p :: nil
      | EpBound _, EpAgent q => q :: nil
      | _, _ => nil
      end
  end.

(** [agent_flat] is the flattening of [agent_ports_of] over the connections. *)
Lemma agent_flat_unfold (A : Type) (conn : list (connection A)) :
  agent_flat A conn = flat_map (agent_ports_of A) conn.
Proof.
  reflexivity.
Qed.

(** The hand-off port of a connection occurs in its agent-port segment. *)
Lemma handoff_port_Some_in_ports (A : Type) (c : connection A) (pr : port_ref)
      (Hhp : handoff_port A c = Some pr) :
  In pr (agent_ports_of A c).
Proof.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hhp; try discriminate Hhp.
  - (* (EpBound _, EpAgent p) *)
    injection Hhp as Hpr. subst p. left. reflexivity.
  - (* (EpAgent p, EpBound _) *)
    injection Hhp as Hpr. subst p. left. reflexivity.
Qed.

(** An element that occurs in both halves of an append occurs twice, so the
    append is not [NoDup]. *)
Lemma nodup_app_disjoint (B : Type) (l1 l2 : list B) (x : B) :
  NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y t1 IH]; intros Hnd Hx1 Hx2.
  - inversion Hx1.
  - inversion Hnd.
    destruct Hx1 as [Hx1'|Hx1'].
    + subst x.
      apply H1.
      apply (proj2 (in_app_iff t1 l2 y)).
      right.
      exact Hx2.
    + apply IH.
      * exact H2.
      * exact Hx1'.
      * exact Hx2.
Qed.

(** An element of the segment [f a] for [a] in [t] occurs in
    [flat_map f t]. *)
Lemma In_seg_flat_map (A B : Type) (f : A -> list B) (t : list A) (a : A) (x : B)
      (Ha : In a t) (Hxa : In x (f a)) :
  In x (flat_map f t).
Proof.
  induction t as [|h t' IH]; simpl.
  - inversion Ha.
  - destruct Ha as [Ha'|Ha'].
    + subst a.
      apply (proj2 (in_app_iff (f h) (flat_map f t') x)).
      left. exact Hxa.
    + apply (proj2 (in_app_iff (f h) (flat_map f t') x)).
      right. exact (IH Ha').
Qed.

(** An element that occurs in the segments of two distinct elements of [l]
    occurs twice in [flat_map f l]. *)
Lemma flat_map_nodup_disjoint_segments (A B : Type) (f : A -> list B) (l : list A)
      (a b : A) (x : B)
      (Hnd : NoDup (flat_map f l))
      (Ha : In a l) (Hb : In b l) (Hab : a <> b)
      (Hxa : In x (f a)) (Hxb : In x (f b)) : False.
Proof.
  intros.
  revert Hnd Ha Hb Hab Hxa Hxb.
  induction l as [|h t IH]; intros Hnd Ha Hb Hab Hxa Hxb.
  - inversion Ha.
  - simpl in Hnd.
    destruct Ha as [Ha'|Ha'].
    + subst a.
      destruct Hb as [Hb'|Hb'].
      * subst b. apply Hab. reflexivity.
      * exfalso.
        apply (nodup_app_disjoint B (f h) (flat_map f t) x);
          [ exact Hnd | exact Hxa | exact (In_seg_flat_map A B f t b x Hb' Hxb) ].
    + destruct Hb as [Hb'|Hb'].
      * subst b.
        exfalso.
        apply (nodup_app_disjoint B (f h) (flat_map f t) x);
          [ exact Hnd | exact Hxb | exact (In_seg_flat_map A B f t a x Ha' Hxa) ].
      * apply IH; [ exact (NoDup_app_remove_l (f h) (flat_map f t) Hnd)
                  | exact Ha'
                  | exact Hb'
                  | exact Hab
                  | exact Hxa
                  | exact Hxb ].
Qed.

(** A hand-off connection carries exactly one [EpBound] endpoint, so the
    boundary positions it contains coincide. *)
Lemma handoff_conn_single_bound (A : Type) (c : connection A) (pr : port_ref)
      (Hhp : handoff_port A c = Some pr)
      (i j : nat)
      (Hbi : conn_contains_bound A c i = true)
      (Hbj : conn_contains_bound A c j = true) :
  i = j.
Proof.
  destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
    simpl in Hhp, Hbi, Hbj; try discriminate Hhp.
  - (* (EpBound i1, EpAgent p2) *)
    injection Hhp as Hpr. subst p2.
    apply (proj1 (Nat.eqb_eq i1 i)) in Hbi. subst i.
    apply (proj1 (Nat.eqb_eq i1 j)) in Hbj.
    exact Hbj.
  - (* (EpAgent p1, EpBound i2) *)
    injection Hhp as Hpr. subst p1.
    apply (proj1 (Nat.eqb_eq i2 i)) in Hbi. subst i.
    apply (proj1 (Nat.eqb_eq i2 j)) in Hbj.
    exact Hbj.
Qed.

(** An endpoint at [a1] on an in-range auxiliary port of a link that is not
    incident to a wire boundary is a **hand-off**: it rewires to the freshened
    hand-off port of the connection at boundary position [p - 1]. The witness
    carries the connection and the port, for the uniqueness arguments. *)
Lemma rewire_endpoint_a1_handoff (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref)
      (Hnotwire : link_incident_wire_bound A Ar a1 a2 r l = false)
      (p : nat)
      (Hlo : Nat.leb 1 p = true)
      (Hhi : Nat.leb p (Ar (fst (ru_lhs r))) = true)
      (He : link_end l (a1, p)) :
  exists (c : connection A) (pi : port_ref),
    conn_of_bound A (ru_conn r) (p - 1) = Some c
    /\ In c (ru_conn r)
    /\ handoff_port A c = Some pi
    /\ rewire_endpoint A Ar N a1 a2 r (a1, p) = freshen_pr A N pi.
Proof.
  set (i := p - 1).
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  {
    apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r))))) in Hhi.
    apply (proj1 (Nat.leb_le 1 p)) in Hlo.
    lia.
  }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
  assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a1, p) = Some i).
  { exact (bound_pos_of_a1 (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 p Hlo Hhi). }
  assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = is_wire_conn A c).
  { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a1, p) Hpos c Hc). }
  assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = false).
  {
    destruct (is_wire_bound_pos A Ar a1 a2 r (a1, p)) eqn:Hwbv.
    - exfalso.
      assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
      { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a1, p) He Hwbv). }
      rewrite Ht in Hnotwire. discriminate Hnotwire.
    - reflexivity.
  }
  rewrite Hwb in Hnotwb.
  assert (Hhb : conn_contains_bound A c i = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hc)). }
  destruct (handoff_port A c) as [pi|] eqn:Hhp.
  - (* Some pi: the hand-off case *)
    exists c, pi.
    refine (conj Hc (conj Hcin (conj Hhp _))).
    assert (Hrw : rewire_endpoint A Ar N a1 a2 r (a1, p) = rewire_at_bound A Ar N r i (a1, p)).
    { exact (rewire_endpoint_a1 A Ar N a1 a2 r p Hlo Hhi). }
    rewrite Hrw.
    exact (rewire_at_bound_handoff A Ar N r i (a1, p) c pi Hc Hhp).
  - (* None: a wire — impossible (Hnotwb) *)
    exfalso.
    assert (Hwire : is_wire_conn A c = true).
    { exact (handoff_port_None_wire A c i Hhb Hhp). }
    rewrite Hwire in Hnotwb. discriminate Hnotwb.
Qed.

(** The [a2] counterpart of [rewire_endpoint_a1_handoff], at boundary position
    [Ar (fst (ru_lhs r)) + (p - 1)]. *)
Lemma rewire_endpoint_a2_handoff (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref)
      (Hnotwire : link_incident_wire_bound A Ar a1 a2 r l = false)
      (p : nat)
      (Hlo : Nat.leb 1 p = true)
      (Hhi : Nat.leb p (Ar (snd (ru_lhs r))) = true)
      (He : link_end l (a2, p)) :
  exists (c : connection A) (pi : port_ref),
    conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1)) = Some c
    /\ In c (ru_conn r)
    /\ handoff_port A c = Some pi
    /\ rewire_endpoint A Ar N a1 a2 r (a2, p) = freshen_pr A N pi.
Proof.
  set (i := Ar (fst (ru_lhs r)) + (p - 1)).
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  {
    apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r))))) in Hhi.
    apply (proj1 (Nat.leb_le 1 p)) in Hlo.
    lia.
  }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
  assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a2, p) = Some i).
  { exact (bound_pos_of_a2 (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq p Hlo Hhi). }
  assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = is_wire_conn A c).
  { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a2, p) Hpos c Hc). }
  assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = false).
  {
    destruct (is_wire_bound_pos A Ar a1 a2 r (a2, p)) eqn:Hwbv.
    - exfalso.
      assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
      { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a2, p) He Hwbv). }
      rewrite Ht in Hnotwire. discriminate Hnotwire.
    - reflexivity.
  }
  rewrite Hwb in Hnotwb.
  assert (Hhb : conn_contains_bound A c i = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hc)). }
  destruct (handoff_port A c) as [pi|] eqn:Hhp.
  - (* Some pi: the hand-off case *)
    exists c, pi.
    refine (conj Hc (conj Hcin (conj Hhp _))).
    assert (Hrw : rewire_endpoint A Ar N a1 a2 r (a2, p) = rewire_at_bound A Ar N r i (a2, p)).
    { exact (rewire_endpoint_a2 A Ar N a1 a2 r Hneq p Hlo Hhi). }
    rewrite Hrw.
    exact (rewire_at_bound_handoff A Ar N r i (a2, p) c pi Hc Hhp).
  - (* None: a wire — impossible (Hnotwb) *)
    exfalso.
    assert (Hwire : is_wire_conn A c = true).
    { exact (handoff_port_None_wire A c i Hhb Hhp). }
    rewrite Hwire in Hnotwb. discriminate Hnotwb.
Qed.

(** Two in-range boundary positions whose connections are hand-offs carrying
    the same port are the same position: distinct connections carry distinct
    agent ports ([conn_valid_agent_nodup], via [agent_flat_unfold] and
    [flat_map_nodup_disjoint_segments]), and a hand-off connection carries a
    unique [EpBound] ([handoff_conn_single_bound]). This is the [NoDup_nth]-
    style ingredient of [rewire_endpoint_inj] and [rewire_endpoint_distinct_ends]. *)
Lemma handoff_ports_distinct_positions (A : Type) (Ar : A -> nat) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (i j : nat)
      (ci cj : connection A)
      (Hci : conn_of_bound A (ru_conn r) i = Some ci)
      (Hcj : conn_of_bound A (ru_conn r) j = Some cj)
      (Hinci : In ci (ru_conn r)) (Hincj : In cj (ru_conn r))
      (pi pj : port_ref)
      (Hpi : handoff_port A ci = Some pi)
      (Hpj : handoff_port A cj = Some pj)
      (Heq : pi = pj) :
  i = j.
Proof.
  subst pj.
  assert (Hnd : NoDup (agent_flat A (ru_conn r))).
  { exact (conn_valid_agent_nodup A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn Hrhs). }
  rewrite (agent_flat_unfold A (ru_conn r)) in Hnd.
  assert (Hpi1 : In pi (agent_ports_of A ci)).
  { exact (handoff_port_Some_in_ports A ci pi Hpi). }
  assert (Hpi2 : In pi (agent_ports_of A cj)).
  { exact (handoff_port_Some_in_ports A cj pi Hpj). }
  assert (Hcc : ci = cj).
  {
    apply NNPP.
    intro Hneqc.
    apply (flat_map_nodup_disjoint_segments (connection A) port_ref (agent_ports_of A) (ru_conn r) ci cj pi).
    - exact Hnd.
    - exact Hinci.
    - exact Hincj.
    - exact Hneqc.
    - exact Hpi1.
    - exact Hpi2.
  }
  subst cj.
  assert (Hbi : conn_contains_bound A ci i = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hci)). }
  assert (Hbj : conn_contains_bound A ci j = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c j) (ru_conn r) Hcj)). }
  exact (handoff_conn_single_bound A ci pi Hpi i j Hbi Hbj).
Qed.

(**************************************************************************)
(** ** Rewired endpoints are valid splice ports *)

(** Every endpoint of a non-main–main link of [N] rewires to a valid port of
    the splice: the agent it refers to is present in the splice, and the port
    number is in range for that agent's arity. This is the per-endpoint
    ingredient of the [wf_links] field of [raw_splice_wf].

    The proof splits on the agent [x] of the endpoint [(x, p)]:
    * [x] is neither [a1] nor [a2]: the endpoint is kept ([rewire_endpoint_kept])
      and inherits its label and port bound from [N];
    * [x = a1] (resp. [x = a2]): the endpoint must sit on an auxiliary port in
      range — port [0] would make the link the main–main link (excluded by
      [Hnotmm] via [main_port_only_main_link]), and a port above the arity is
      excluded by [wf_links] — so it is rewired ([rewire_endpoint_a1] /
      [rewire_endpoint_a2]) to a freshened RHS free port, whose label and bound
      come from the RHS interface. *)
Lemma rewire_endpoint_valid (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α)
      (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N)
      (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref)
      (Hl : In l (nt_links N))
      (Hnotmm : is_main_main_link a1 a2 l = false)
      (Hnotwire : link_incident_wire_bound A Ar a1 a2 r l = false)
      (e : port_ref)
      (He : link_end l e) :
  exists la, agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r e)) = Some la
            /\ port_of (rewire_endpoint A Ar N a1 a2 r e) <= Ar la.
Proof.
  set (sp := raw_splice A Ar N a1 a2 r).
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  destruct e as [x p].
  (* (x, p) is an endpoint of l, so x is an agent of N and p is in range for
     x's arity: p <= Ar la whenever agent_label N x = Some la. *)
  assert (Hxbound : forall la, agent_label A N x = Some la -> p <= Ar la).
  {
    intros la Hal.
    destruct l as [[a pa] [b pb]].
    destruct He as [He|He].
    - (* e = fst l = (a, pa) *)
      injection He as Ha Hpa. subst a pa.
      destruct (wf_link_agents A Ar N Hwf x b p pb Hl) as [Hxa Hxb].
      destruct (agent_label A N b) as [lb|] eqn:Hlbl.
      + destruct (wf_links Hwf x b p pb Hl) as [_ [_ Hbnd]].
        exact (proj1 (Hbnd la lb Hal Hlbl)).
      + exfalso. apply Hxb. exact Hlbl.
    - (* e = snd l = (b, pb) *)
      injection He as Hb Hpb. subst b pb.
      destruct (wf_link_agents A Ar N Hwf a x pa p Hl) as [Hxa Hxx].
      destruct (agent_label A N a) as [laa|] eqn:Halaa.
      + destruct (wf_links Hwf a x pa p Hl) as [_ [_ Hbnd]].
        exact (proj2 (Hbnd laa la Halaa Hal)).
      + exfalso. apply Hxa. exact Halaa.
  }
  (* Split on whether x is a1, a2, or neither. *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - (* x = a1 *)
    apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* 1 <= p <= Ar (fst (ru_lhs r)): hand-off boundary position p - 1 *)
        set (i := p - 1).
        assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        {
          apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r))))) in Hhi.
          apply (proj1 (Nat.leb_le 1 p)) in Hlo.
          rewrite Hlhs in Hhi. simpl in Hhi.
          rewrite Hlhs. simpl. lia.
        }
        destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
        assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a1, p) = Some i).
        {
          assert (Hhar : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
          rewrite Hhar.
          assert (Hhi' : Nat.leb p (Ar α) = true). { rewrite <- Hhar. exact Hhi. }
          exact (bound_pos_of_a1 (Ar α) (Ar (snd (ru_lhs r))) a1 a2 p Hlo Hhi').
        }
        assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = is_wire_conn A c).
        { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a1, p) Hpos c Hc). }
        assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = false).
        {
          destruct (is_wire_bound_pos A Ar a1 a2 r (a1, p)) eqn:Hwbv.
          - exfalso.
            assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
            { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a1, p) He Hwbv). }
            rewrite Ht in Hnotwire. discriminate Hnotwire.
          - reflexivity.
        }
        rewrite Hwb in Hnotwb.
        (* Hnotwb : is_wire_conn A c = false — the position is a hand-off. *)
        assert (Hh : exists la, agent_label A sp (agent_of (rewire_at_bound A Ar N r i (a1, p))) = Some la
                             /\ port_of (rewire_at_bound A Ar N r i (a1, p)) <= Ar la).
        { exact (handoff_rewire_valid A Ar N a1 a2 r Hrhs Hconn i Hrange c Hc Hcin Hnotwb (a1, p)). }
        destruct Hh as [la [Hal Hpb]].
        assert (Hrw : rw (a1, p) = rewire_at_bound A Ar N r i (a1, p)).
        { exact (rewire_endpoint_a1 A Ar N a1 a2 r p Hlo Hhi). }
        rewrite <- Hrw in Hal, Hpb.
        exists la; split; assumption.
      * (* p > Ar (fst (ru_lhs r)): kept as (a1, p) — impossible *)
        assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
        rewrite Har in Hhi.
        change (Nat.leb p (Ar α) = false) in Hhi.
        assert (Hle : p <= Ar α). { exact (Hxbound α Hla). }
        assert (Ht : Nat.leb p (Ar α) = true).
        { apply (proj2 (Nat.leb_le p (Ar α))). exact Hle. }
        rewrite Ht in Hhi. discriminate Hhi.
    + (* p = 0: kept as (a1, 0) — impossible (would be the main–main link) *)
      (* Nat.leb 1 p = false means p = 0. *)
      assert (Hp0 : p = 0).
      { destruct p eqn:Hp.
        - reflexivity.
        - simpl in Hlo. discriminate Hlo. }
      subst p.
      (* Now e = (a1, 0), so l ends at (a1, 0). *)
      assert (Hmm : is_main_main_link a1 a2 l = true).
      { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He). }
      rewrite Hmm in Hnotmm. discriminate Hnotmm.
  - (* x ≠ a1 *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        { destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        - (* 1 <= p <= Ar (snd (ru_lhs r)): hand-off boundary position
              Ar α + (p - 1) *)
          set (i := Ar (fst (ru_lhs r)) + (p - 1)).
          assert (Hneq : a1 <> a2).
          { unfold is_active_pair in Hap. destruct Hap as [Hneq _]. exact Hneq. }
          assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
          {
            apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r))))) in Hhi.
            apply (proj1 (Nat.leb_le 1 p)) in Hlo.
            rewrite Hlhs in Hhi. simpl in Hhi.
            unfold i. rewrite Hlhs. simpl. lia.
          }
          destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
          assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a2, p) = Some i).
          {
            assert (Hhar : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
            assert (Hhar2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
            rewrite Hhar, Hhar2.
            assert (Hhi' : Nat.leb p (Ar β) = true). { rewrite <- Hhar2. exact Hhi. }
            assert (Hbp : bound_pos_of (Ar α) (Ar β) a1 a2 (a2, p) = Some (Ar α + (p - 1))).
            { exact (bound_pos_of_a2 (Ar α) (Ar β) a1 a2 Hneq p Hlo Hhi'). }
            rewrite Hbp.
            f_equal.
            unfold i.
            rewrite <- Hhar.
            reflexivity.
          }
          assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = is_wire_conn A c).
          { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a2, p) Hpos c Hc). }
          assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = false).
          {
            destruct (is_wire_bound_pos A Ar a1 a2 r (a2, p)) eqn:Hwbv.
            - exfalso.
              assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
              { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a2, p) He Hwbv). }
              rewrite Ht in Hnotwire. discriminate Hnotwire.
            - reflexivity.
          }
          rewrite Hwb in Hnotwb.
          (* Hnotwb : is_wire_conn A c = false — the position is a hand-off. *)
          assert (Hh : exists la, agent_label A sp (agent_of (rewire_at_bound A Ar N r i (a2, p))) = Some la
                               /\ port_of (rewire_at_bound A Ar N r i (a2, p)) <= Ar la).
          { exact (handoff_rewire_valid A Ar N a1 a2 r Hrhs Hconn i Hrange c Hc Hcin Hnotwb (a2, p)). }
          destruct Hh as [la [Hal Hpb]].
          assert (Hrw : rw (a2, p) = rewire_at_bound A Ar N r i (a2, p)).
          { exact (rewire_endpoint_a2 A Ar N a1 a2 r Hneq p Hlo Hhi). }
          rewrite <- Hrw in Hal, Hpb.
          exists la; split; assumption.
        - (* p > Ar (snd (ru_lhs r)): kept as (a2, p) — impossible *)
          assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
          rewrite Har in Hhi.
          change (Nat.leb p (Ar β) = false) in Hhi.
          assert (Hle : p <= Ar β). { exact (Hxbound β Hlb). }
          assert (Ht : Nat.leb p (Ar β) = true).
          { apply (proj2 (Nat.leb_le p (Ar β))). exact Hle. }
          rewrite Ht in Hhi. discriminate Hhi.
        }
      * (* p = 0: kept as (a2, 0) — impossible (would be the main–main link) *)
        (* Nat.leb 1 p = false means p = 0. *)
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        (* Now e = (a2, 0), so l ends at (a2, 0). *)
        assert (Hmm : is_main_main_link a1 a2 l = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He). }
        rewrite Hmm in Hnotmm. discriminate Hnotmm.
    + (* x ≠ a2: kept *)
      (* The endpoint is kept unchanged. *)
      assert (Hrw : rw (x, p) = (x, p)).
      { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
      (* x is an agent of N (an endpoint agent of l). *)
      assert (Hxa : has_agent A N x).
      {
        destruct l as [[a pa] [b pb]].
        destruct He as [He|He].
        + injection He as Ha Hpa. subst a pa.
          exact (proj1 (wf_link_agents A Ar N Hwf x b p pb Hl)).
        + injection He as Hb Hpb. subst b pb.
          exact (proj2 (wf_link_agents A Ar N Hwf a x pa p Hl)).
      }
      destruct (agent_label A N x) as [la|] eqn:Hal.
      * (* x has label la in N; it is kept in the splice with the same label. *)
        assert (Hx1p : x <> a1).
        { intro H. subst x.
          assert (Ht : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
          rewrite Ht in Hx1. discriminate Hx1. }
        assert (Hx2p : x <> a2).
        { intro H. subst x.
          assert (Ht : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
          rewrite Ht in Hx2. discriminate Hx2. }
        exists la; split; [
          (* agent_label sp x = Some la *)
          rewrite Hrw;
          exact (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf x la Hx1p Hx2p Hal)
        |
          (* p <= Ar la *)
          rewrite Hrw;
          exact (Hxbound la eq_refl)
        ].
      * (* x has no label in N — impossible (x is an agent of N). *)
        exfalso. apply Hxa. exact Hal.
Qed.

(**************************************************************************)
(** ** Distinct links do not rewire onto a shared port *)

(** Two distinct links of a well-formed net do not share an endpoint. This is
    the [wf_ports] condition applied to a single shared port. *)
Lemma distinct_links_no_shared_end (A : Type) (Ar : A -> nat) (N : Net A)
      (Hwf : well_formed A Ar N)
      (l1 l2 : port_ref * port_ref)
      (Hl1 : In l1 (nt_links N)) (Hl2 : In l2 (nt_links N))
      (Hneq : l1 <> l2) (e : port_ref)
      (He1 : link_end l1 e) (He2 : link_end l2 e) : False.
Proof.
  exfalso.
  apply (wf_ports Hwf e l1 l2 Hl1 Hl2 Hneq).
  exact (conj He1 He2).
Qed.

(** A freshened port reference is not an endpoint at an agent of [N]: its agent
    is a fresh id, absent from [N]'s agent list. *)
Lemma freshen_pr_not_agent_of_N (A : Type) (N : Net A) (pr : port_ref) (y q : nat)
      (H : freshen_pr A N pr = (y, q)) (Hy : has_agent A N y) : False.
Proof.
  unfold freshen_pr in H.
  injection H as Hy' Hq. subst y.
  apply (fresh_id_notin_N A N (fst pr)).
  apply (proj1 (has_agent_In A N (fresh_id A N (fst pr)))).
  exact Hy.
Qed.

(** The agent of an endpoint of a link of a well-formed net is present in the
    net. This is the existence part of [wf_links] for a single endpoint. *)
Lemma link_end_agent_present (A : Type) (Ar : A -> nat) (N : Net A)
      (Hwf : well_formed A Ar N)
      (l : port_ref * port_ref) (Hl : In l (nt_links N))
      (e : port_ref) (He : link_end l e) :
  has_agent A N (agent_of e).
Proof.
  destruct e as [x p].
  destruct l as [[a pa] [b pb]].
  destruct He as [He|He].
  - injection He as Ha Hpa. subst a pa.
    exact (proj1 (wf_link_agents A Ar N Hwf x b p pb Hl)).
  - injection He as Hb Hpb. subst b pb.
    exact (proj2 (wf_link_agents A Ar N Hwf a x pa p Hl)).
Qed.

(** An endpoint at [a1] on an out-of-range auxiliary port
    [p > Ar (fst (ru_lhs r))] is kept unchanged (the in-range test fails). The
    main port [p = 0] also falls through to [kept], but is excluded separately
    by the non-main–main premise. *)
Lemma rewire_endpoint_a1_out (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (p : nat)
      (Hhi : Nat.leb p (Ar (fst (ru_lhs r))) = false) :
  rewire_endpoint A Ar N a1 a2 r (a1, p) = (a1, p).
Proof.
  unfold rewire_endpoint.
  simpl.
  assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
  rewrite Heq.
  simpl.
  (* The in-range test is false, so the whole condition is false. The
     condition's low test is shown in its reduced form to match the goal. *)
  assert (Hcond : (match p with 0 => false | S _ => true end)
                  && Nat.leb p (Ar (fst (ru_lhs r))) = false).
  {
    rewrite Hhi.
    destruct p as [|p'].
    - simpl. reflexivity.
    - simpl. reflexivity.
  }
  rewrite Hcond.
  simpl.
  reflexivity.
Qed.

(** An endpoint at [a2] on an out-of-range auxiliary port
    [p > Ar (snd (ru_lhs r))] is kept unchanged. The premise [a1 <> a2] decides
    the first agent test against [a1]. *)
Lemma rewire_endpoint_a2_out (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (p : nat)
      (Hhi : Nat.leb p (Ar (snd (ru_lhs r))) = false) :
  rewire_endpoint A Ar N a1 a2 r (a2, p) = (a2, p).
Proof.
  unfold rewire_endpoint.
  simpl.
  assert (Hneqb : Nat.eqb a2 a1 = false).
  { apply (not_true_is_false (Nat.eqb a2 a1)).
    intro H.
    apply (proj1 (Nat.eqb_eq a2 a1)) in H.
    apply Hneq. symmetry. exact H. }
  rewrite Hneqb.
  simpl.
  assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
  rewrite Heq.
  simpl.
  (* The in-range test is false, so the whole condition is false. *)
  assert (Hcond : (match p with 0 => false | S _ => true end)
                  && Nat.leb p (Ar (snd (ru_lhs r))) = false).
  {
    rewrite Hhi.
    destruct p as [|p'].
    - simpl. reflexivity.
    - simpl. reflexivity.
  }
  rewrite Hcond.
  simpl.
  reflexivity.
Qed.

(** Two distinct non-main–main links of [N] that are not incident to a wire
    boundary do not rewire onto a shared port: if [l1] and [l2] are distinct
    non-main–main links, not incident to a wire boundary, and [e1], [e2] are
    endpoints of [l1], [l2] respectively, then [rewire_endpoint e1] and
    [rewire_endpoint e2] differ. This is the [N]-origin ingredient of the
    [wf_ports] field of [raw_splice_wf].

    The proof splits on the agent of each endpoint. An endpoint is either
    *kept* (its agent is neither [a1] nor [a2], or it sits on an out-of-range
    or main port) or *rewired* (it sits on an in-range auxiliary port of [a1]
    or [a2] and is a hand-off, sent to a freshened RHS free port; the
    wire-boundary case is excluded by the [Hnw1]/[Hnw2] premises). The
    combinations contradict:
    * kept + kept: the endpoints coincide, so [l1] and [l2] share an end
      ([distinct_links_no_shared_end]);
    * kept + rewired (either order): a fresh id would be an agent of [N]
      ([freshen_pr_not_agent_of_N]);
    * rewired + rewired, same source agent: the hand-off ports coincide, so
      the boundary positions coincide ([handoff_ports_distinct_positions]),
      so the endpoints coincide ([distinct_links_no_shared_end]);
    * rewired + rewired, different source agents: the boundary position ranges
      are disjoint, so the hand-off ports differ
      ([handoff_ports_distinct_positions] + arithmetic). *)
Lemma rewire_endpoint_inj (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l1 l2 : port_ref * port_ref)
      (Hl1 : In l1 (nt_links N)) (Hl2 : In l2 (nt_links N))
      (Hneq : l1 <> l2)
      (Hnm1 : is_main_main_link a1 a2 l1 = false)
      (Hnm2 : is_main_main_link a1 a2 l2 = false)
      (Hnw1 : link_incident_wire_bound A Ar a1 a2 r l1 = false)
      (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2 = false)
      (e1 : port_ref) (He1 : link_end l1 e1)
      (e2 : port_ref) (He2 : link_end l2 e2) :
  rewire_endpoint A Ar N a1 a2 r e1 <> rewire_endpoint A Ar N a1 a2 r e2.
Proof.
  intro Heq.
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  change (rw e1 = rw e2) in Heq.
  assert (Hneq12 : a1 <> a2).
  { unfold is_active_pair in Hap. destruct Hap as [Hneq12 _]. exact Hneq12. }
  destruct e1 as [x p].
  destruct e2 as [y q].
  (* ================= x = a1 ================= *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* e1 REWIRED (hand-off at position p - 1) *)
        {
          destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l1 Hnw1 p Hlo Hhi He1)
            as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
            change (rw (a1, p) = freshen_pr A N pi1) in Hrw1.
          rewrite Hrw1 in Heq.
          rewrite Har in Hhi.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED (hand-off at position q - 1): fresh-fresh, same source agent *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  rewrite Har2 in Hhi2.
                  apply (freshen_pr_inj A N pi1 pi2) in Heq.
                  assert (Hidx : p - 1 = q - 1).
                  {
                    refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                    - exact Hc1.
                    - exact Hc2.
                    - exact Hcin1.
                    - exact Hcin2.
                    - exact Heq.
                  }
                  (* p, q >= 1 and p - 1 = q - 1 give p = q, so e1 = e2. *)
                  assert (Hpq : p = q).
                  {
                    destruct p as [|p'].
                    - exfalso.
                      assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                      rewrite Ht in Hlo. discriminate Hlo.
                    - destruct q as [|q'].
                      + exfalso.
                        assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                        rewrite Ht in Hlo2. discriminate Hlo2.
                      + simpl in Hidx.
                        f_equal.
                        rewrite !Nat.sub_0_r in Hidx.
                        exact Hidx.
                  }
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                  - exact He1.
                  - subst q. exact He2.
                }
              ** (* e2 KEPT as (a1, q): fresh-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a1, q) He2).
                }
            * (* q = 0: l2 is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 l2 = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                rewrite Hmm in Hnm2. discriminate Hnm2.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position Ar α + q - 1): fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.
                    assert (Hidx : p - 1 = Ar (fst (ru_lhs r)) + (q - 1)).
                    {
                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                      - exact Hc1.
                      - exact Hc2.
                      - exact Hcin1.
                      - exact Hcin2.
                      - exact Heq.
                    }
                    (* p - 1 = Ar α + (q - 1) >= Ar α, so p >= Ar α + 1, but p <= Ar α. *)
                    assert (Hp : p <= Ar α). { apply (proj1 (Nat.leb_le p (Ar α))). exact Hhi. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    exfalso.
                    rewrite Har in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a2, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a2, q) He2).
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            + (* y ≠ a2: e2 KEPT *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi1 y q).
                - exact Heq.
                - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (y, q) He2).
              }
        }
      * (* e1 KEPT as (a1, p) [p > Ar α] *)
        {
          assert (Hrw1 : rw (a1, p) = (a1, p)).
          { exact (rewire_endpoint_a1_out A Ar N a1 a2 r p Hhi). }
          rewrite Hrw1 in Heq.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED (hand-off at position q - 1): kept-fresh *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a1, p) He1).
                }
              ** (* e2 KEPT as (a1, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                  - exact He1.
                  - rewrite <- Heq in He2. exact He2.
                }
            * (* q = 0: l2 is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 l2 = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                rewrite Hmm in Hnm2. discriminate Hnm2.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position Ar α + q - 1): kept-fresh *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a1, p) He1).
                  }
                ** (* e2 KEPT as (a2, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                    - exact He1.
                    - rewrite <- Heq in He2. exact He2.
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            + (* y ≠ a2: e2 KEPT: kept-kept *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                - exact He1.
                - rewrite <- Heq in He2. exact He2.
              }
        }
    + (* p = 0: l1 is the main–main link *)
      {
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        assert (Hmm : is_main_main_link a1 a2 l1 = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He1). }
        rewrite Hmm in Hnm1. discriminate Hnm1.
      }
  - (* ================= x ≠ a1 ================= *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
        destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        ** (* e1 REWIRED (hand-off at position Ar α + p - 1) *)
          {
            destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l1 Hnw1 p Hlo Hhi He1)
              as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
              change (rw (a2, p) = freshen_pr A N pi1) in Hrw1.
            rewrite Hrw1 in Heq.
            rewrite Har in Hhi.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position q - 1): fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.
                    assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = q - 1).
                    {
                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                      - exact Hc1.
                      - exact Hc2.
                      - exact Hcin1.
                      - exact Hcin2.
                      - exact Heq.
                    }
                    (* Ar α + (p - 1) = q - 1, so q = Ar α + p >= Ar α + 1, but q <= Ar α. *)
                    assert (Hq : q <= Ar α). { apply (proj1 (Nat.leb_le q (Ar α))). exact Hhi2. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    exfalso.
                    rewrite Har2 in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a1, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a1, q) He2).
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED (hand-off at position Ar α + q - 1): fresh-fresh, same source agent *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                        change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      rewrite Har2 in Hhi2.
                      apply (freshen_pr_inj A N pi1 pi2) in Heq.
                      assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = Ar (fst (ru_lhs r)) + (q - 1)).
                      {
                        refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                        - exact Hc1.
                        - exact Hc2.
                        - exact Hcin1.
                        - exact Hcin2.
                        - exact Heq.
                      }
                      (* Ar α + (p - 1) = Ar α + (q - 1), so p - 1 = q - 1, so p = q, so e1 = e2. *)
                      assert (Hpq : p = q).
                      {
                        apply Nat.add_cancel_l in Hidx.
                        destruct p as [|p'].
                        - exfalso.
                          assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                          rewrite Ht in Hlo. discriminate Hlo.
                        - destruct q as [|q'].
                          + exfalso.
                            assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                            rewrite Ht in Hlo2. discriminate Hlo2.
                          + simpl in Hidx.
                            f_equal.
                            rewrite !Nat.sub_0_r in Hidx.
                            exact Hidx.
                      }
                      exfalso.
                      apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                      - exact He1.
                      - subst q. exact He2.
                    }
                  ** (* e2 KEPT as (a2, q): fresh-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                      - exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a2, q) He2).
                    }
                * (* q = 0: l2 is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 l2 = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                    rewrite Hmm in Hnm2. discriminate Hnm2.
                  }
              + (* y ≠ a2: e2 KEPT *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 y q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (y, q) He2).
                }
          }
        ** (* e1 KEPT as (a2, p) [p > Ar β] *)
          {
            assert (Hrw1 : rw (a2, p) = (a2, p)).
            { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 p Hhi). }
            rewrite Hrw1 in Heq.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position q - 1): kept-fresh *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a2, p) He1).
                  }
                ** (* e2 KEPT as (a1, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                    - exact He1.
                    - rewrite <- Heq in He2. exact He2.
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED (hand-off at position Ar α + q - 1): kept-fresh *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                        change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                      - symmetry. exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a2, p) He1).
                    }
                  ** (* e2 KEPT as (a2, q): kept-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                      - exact He1.
                      - rewrite <- Heq in He2. exact He2.
                    }
                * (* q = 0: l2 is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 l2 = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                    rewrite Hmm in Hnm2. discriminate Hnm2.
                  }
              + (* y ≠ a2: e2 KEPT: kept-kept *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                  - exact He1.
                  - rewrite <- Heq in He2. exact He2.
                }
          }
      * (* p = 0: l1 is the main–main link *)
        {
          assert (Hp0 : p = 0).
          { destruct p eqn:Hp.
            - reflexivity.
            - simpl in Hlo. discriminate Hlo. }
          subst p.
          assert (Hmm : is_main_main_link a1 a2 l1 = true).
          { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He1). }
          rewrite Hmm in Hnm1. discriminate Hnm1.
        }
    + (* x ≠ a2: e1 KEPT *)
      {
        assert (Hrw1 : rw (x, p) = (x, p)).
        { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
        rewrite Hrw1 in Heq.
        (* ---- y = a1 ---- *)
        destruct (Nat.eqb y a1) eqn:Hy1.
        - apply (Nat.eqb_eq y a1) in Hy1. subst y.
          destruct (Nat.leb 1 q) eqn:Hlo2.
          * (* q >= 1 *)
            assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
            destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
            ** (* e2 REWIRED (hand-off at position q - 1): kept-fresh *)
              {
                destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                  as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi2 x p).
                - symmetry. exact Heq.
                - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (x, p) He1).
              }
            ** (* e2 KEPT as (a1, q): kept-kept *)
              {
                assert (Hrw2 : rw (a1, q) = (a1, q)).
                { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (x, p)).
                - exact He1.
                - rewrite <- Heq in He2. exact He2.
              }
          * (* q = 0: l2 is the main–main link *)
            {
              assert (Hq0 : q = 0).
              { destruct q eqn:Hq.
                - reflexivity.
                - simpl in Hlo2. discriminate Hlo2. }
              subst q.
              assert (Hmm : is_main_main_link a1 a2 l2 = true).
              { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
              rewrite Hmm in Hnm2. discriminate Hnm2.
            }
        - (* y ≠ a1 *)
          destruct (Nat.eqb y a2) eqn:Hy2.
          + (* y = a2 *)
            apply (Nat.eqb_eq y a2) in Hy2. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED (hand-off at position Ar α + q - 1): kept-fresh *)
                {
                  destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 x p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (x, p) He1).
                }
              ** (* e2 KEPT as (a2, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a2, q) = (a2, q)).
                  { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (x, p)).
                  - exact He1.
                  - rewrite <- Heq in He2. exact He2.
                }
            * (* q = 0: l2 is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 l2 = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                rewrite Hmm in Hnm2. discriminate Hnm2.
              }
          + (* y ≠ a2: e2 KEPT: kept-kept *)
            {
              assert (Hrw2 : rw (y, q) = (y, q)).
              { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
              rewrite Hrw2 in Heq.
              exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (x, p)).
              - exact He1.
              - rewrite <- Heq in He2. exact He2.
            }
      }
Qed.
(** A rewired endpoint of a non-main–main link of [N] that is not incident to
    a wire boundary is never equal to a freshened endpoint of a link of the
    RHS: if the endpoint is kept, its agent is an agent of [N] (but a freshened
    port's agent is a fresh id, absent from [N]); if it is rewired (a hand-off),
    it lands on a freshened RHS free port, whereas an endpoint of a link of the
    RHS is a used port. This is the [N]-vs-[RHS] ingredient of the [wf_ports]
    field of [raw_splice_wf]. *)
Lemma rewire_endpoint_neq_fresh_link_end (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l1 : port_ref * port_ref) (Hl1 : In l1 (nt_links N))
      (Hnm1 : is_main_main_link a1 a2 l1 = false)
      (Hnw1 : link_incident_wire_bound A Ar a1 a2 r l1 = false)
      (e1 : port_ref) (He1 : link_end l1 e1)
      (l2 : port_ref * port_ref) (Hl2 : In l2 (nt_links (ru_rhs r)))
      (e2 : port_ref) (He2 : link_end l2 e2) :
  rewire_endpoint A Ar N a1 a2 r e1 <> freshen_pr A N e2.
Proof.
  intro Heq.
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  change (rw e1 = freshen_pr A N e2) in Heq.
  assert (Hneq12 : a1 <> a2).
  { unfold is_active_pair in Hap. destruct Hap as [Hneq12 _]. exact Hneq12. }
  destruct e1 as [x p].
  (* ================= x = a1 ================= *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* e1 REWIRED (hand-off at position p - 1): a freshened RHS free port, but e2 is a used RHS port *)
        {
          destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l1 Hnw1 p Hlo Hhi He1)
            as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
          change (rw (a1, p) = freshen_pr A N pi1) in Hrw1.
          rewrite Hrw1 in Heq.
          apply (freshen_pr_inj A N pi1 e2) in Heq.
          (* e2 is a used port of the RHS *)
          assert (Hused : port_used A (ru_rhs r) e2).
          { exists l2. split; [exact Hl2 | exact He2]. }
          rewrite <- Heq in Hused.
          (* pi1 is a free port of the RHS: it occurs in agent_flat, which permutes the interface *)
          assert (Haf : In pi1 (agent_flat A (ru_conn r))).
          { exact (handoff_port_in_agent_flat A (ru_conn r) c1 pi1 Hcin1 Hhp1). }
          assert (Hiface : In pi1 (interface A Ar (ru_rhs r))).
          { apply (Permutation_in pi1 (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)). exact Haf. }
          assert (Hfree : is_free A Ar (ru_rhs r) pi1).
          { exact (interface_free A Ar (ru_rhs r) Hrhs pi1 Hiface). }
          destruct Hfree as [la [Hal [Hpb Hnotused]]].
          exact (Hnotused Hused).
        }
      * (* e1 KEPT as (a1, p): a fresh id would be an agent of N *)
        {
          assert (Hrw1 : rw (a1, p) = (a1, p)).
          { exact (rewire_endpoint_a1_out A Ar N a1 a2 r p Hhi). }
          rewrite Hrw1 in Heq.
          exfalso.
          apply (freshen_pr_not_agent_of_N A N e2 a1 p).
          - exact (eq_sym Heq).
          - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a1, p) He1).
        }
    + (* p = 0: l1 is the main–main link *)
      {
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        assert (Hmm : is_main_main_link a1 a2 l1 = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He1). }
        rewrite Hmm in Hnm1. discriminate Hnm1.
      }
  - (* ================= x ≠ a1 ================= *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
        destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        ** (* e1 REWIRED (hand-off at position Ar α + p - 1): a freshened RHS free port *)
          {
            destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l1 Hnw1 p Hlo Hhi He1)
              as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
            change (rw (a2, p) = freshen_pr A N pi1) in Hrw1.
            rewrite Hrw1 in Heq.
            apply (freshen_pr_inj A N pi1 e2) in Heq.
            assert (Hused : port_used A (ru_rhs r) e2).
            { exists l2. split; [exact Hl2 | exact He2]. }
            rewrite <- Heq in Hused.
            assert (Haf : In pi1 (agent_flat A (ru_conn r))).
            { exact (handoff_port_in_agent_flat A (ru_conn r) c1 pi1 Hcin1 Hhp1). }
            assert (Hiface : In pi1 (interface A Ar (ru_rhs r))).
            { apply (Permutation_in pi1 (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)). exact Haf. }
            assert (Hfree : is_free A Ar (ru_rhs r) pi1).
            { exact (interface_free A Ar (ru_rhs r) Hrhs pi1 Hiface). }
            destruct Hfree as [la [Hal [Hpb Hnotused]]].
            exact (Hnotused Hused).
          }
        ** (* e1 KEPT as (a2, p): a fresh id would be an agent of N *)
          {
            assert (Hrw1 : rw (a2, p) = (a2, p)).
            { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 p Hhi). }
            rewrite Hrw1 in Heq.
            exfalso.
            apply (freshen_pr_not_agent_of_N A N e2 a2 p).
            - exact (eq_sym Heq).
            - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a2, p) He1).
          }
      * (* p = 0: l1 is the main–main link *)
        {
          assert (Hp0 : p = 0).
          { destruct p eqn:Hp.
            - reflexivity.
            - simpl in Hlo. discriminate Hlo. }
          subst p.
          assert (Hmm : is_main_main_link a1 a2 l1 = true).
          { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He1). }
          rewrite Hmm in Hnm1. discriminate Hnm1.
        }
    + (* x ≠ a2: e1 KEPT: a fresh id would be an agent of N *)
      {
        assert (Hrw1 : rw (x, p) = (x, p)).
        { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
        rewrite Hrw1 in Heq.
        exfalso.
        apply (freshen_pr_not_agent_of_N A N e2 x p).
        - exact (eq_sym Heq).
        - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (x, p) He1).
      }
Qed.
(** The two ends of a single non-main–main link of [N] do not rewire onto the
    same port: if [l] is a non-main–main link of [N], then
    [rewire_endpoint (fst l)] and [rewire_endpoint (snd l)] differ. This is the
    [N]-origin ingredient of the [wf_ends] field of [raw_splice_wf].

    The proof splits on the agent of each end exactly as
    [rewire_endpoint_inj] does; the kept-kept and fresh-fresh-same-source
    leaves contradict the distinctness of the two ends of [l] ([wf_ends])
    instead of the distinctness of two links. *)
Lemma rewire_endpoint_distinct_ends (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref) (Hl : In l (nt_links N))
      (Hnm : is_main_main_link a1 a2 l = false)
      (Hnw : link_incident_wire_bound A Ar a1 a2 r l = false) :
  rewire_endpoint A Ar N a1 a2 r (fst l) <> rewire_endpoint A Ar N a1 a2 r (snd l).
Proof.
  intro Heq.
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  change (rw (fst l) = rw (snd l)) in Heq.
  assert (Hneq12 : a1 <> a2).
  { unfold is_active_pair in Hap. destruct Hap as [Hneq12 _]. exact Hneq12. }
  assert (Hends : fst l <> snd l).
  { exact (wf_ends Hwf l Hl). }
  (* [lp] tracks the components of [l] through the destruct (and the later
     [subst]s of [p] and [q]): set-binders are transparent to conversion, so
     [link_end lp e] reduces to a statement about the components. *)
  set (lp := l).
  destruct l as [[x p] [y q]].
  change (rw (x, p) = rw (y, q)) in Heq.
  simpl in Hends.
  (* ================= x = a1 ================= *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* e1 REWIRED to iface[p-1] *)
        {
          destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw p Hlo Hhi (or_introl eq_refl))
            as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
          change (rw (a1, p) = freshen_pr A N pi1) in Hrw1.
          rewrite Hrw1 in Heq.
          rewrite Har in Hhi.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED to iface[q-1]: fresh-fresh, same source agent *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  rewrite Har2 in Hhi2.
                  apply (freshen_pr_inj A N pi1 pi2) in Heq.

                  assert (Hidx : p - 1 = q - 1).

                  {

                    refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                    - exact Hc1.

                    - exact Hc2.

                    - exact Hcin1.

                    - exact Hcin2.

                    - exact Heq.

                  }
                  (* p, q >= 1 and p - 1 = q - 1 give p = q, so e1 = e2. *)
                  assert (Hpq : p = q).
                  {
                    destruct p as [|p'].
                    - exfalso.
                      assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                      rewrite Ht in Hlo. discriminate Hlo.
                    - destruct q as [|q'].
                      + exfalso.
                        assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                        rewrite Ht in Hlo2. discriminate Hlo2.
                      + simpl in Hidx.
                        f_equal.
                        rewrite !Nat.sub_0_r in Hidx.
                        exact Hidx.
                  }
                  exfalso.
                  apply Hends.
                  subst q.
                  reflexivity.
                }
              ** (* e2 KEPT as (a1, q): fresh-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, q) (or_intror eq_refl)).
                }
            * (* q = 0: l is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 lp = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                change (is_main_main_link a1 a2 lp = false) in Hnm.
                rewrite Hmm in Hnm. discriminate Hnm.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[Ar α + q - 1]: fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.

                    assert (Hidx : p - 1 = Ar (fst (ru_lhs r)) + (q - 1)).

                    {

                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                      - exact Hc1.

                      - exact Hc2.

                      - exact Hcin1.

                      - exact Hcin2.

                      - exact Heq.

                    }
                    (* p - 1 = Ar α + (q - 1) >= Ar α, so p >= Ar α + 1, but p <= Ar α. *)
                    assert (Hp : p <= Ar α). { apply (proj1 (Nat.leb_le p (Ar α))). exact Hhi. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    assert (Har1 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                    exfalso.
                    rewrite Har1 in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a2, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, q) (or_intror eq_refl)).
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            + (* y ≠ a2: e2 KEPT *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi1 y q).
                - exact Heq.
                - exact (link_end_agent_present A Ar N Hwf lp Hl (y, q) (or_intror eq_refl)).
              }
        }
      * (* e1 KEPT as (a1, p) [p > Ar α] *)
        {
          assert (Hrw1 : rw (a1, p) = (a1, p)).
          { exact (rewire_endpoint_a1_out A Ar N a1 a2 r p Hhi). }
          rewrite Hrw1 in Heq.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED to iface[q-1]: kept-fresh *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, p) (or_introl eq_refl)).
                }
              ** (* e2 KEPT as (a1, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply Hends.
                  exact Heq.
                }
            * (* q = 0: l is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 lp = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                change (is_main_main_link a1 a2 lp = false) in Hnm.
                rewrite Hmm in Hnm. discriminate Hnm.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[Ar α + q - 1]: kept-fresh *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, p) (or_introl eq_refl)).
                  }
                ** (* e2 KEPT as (a2, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply Hends.
                    exact Heq.
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            + (* y ≠ a2: e2 KEPT: kept-kept *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply Hends.
                exact Heq.
              }
        }
    + (* p = 0: l is the main–main link *)
      {
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        assert (Hmm : is_main_main_link a1 a2 lp = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_introl eq_refl)). }
        change (is_main_main_link a1 a2 lp = false) in Hnm.
        rewrite Hmm in Hnm. discriminate Hnm.
      }
  - (* ================= x ≠ a1 ================= *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
        destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        ** (* e1 REWIRED to iface[Ar α + p - 1] *)
          {
            destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw p Hlo Hhi (or_introl eq_refl))
              as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
            change (rw (a2, p) = freshen_pr A N pi1) in Hrw1.
            rewrite Hrw1 in Heq.
            rewrite Har in Hhi.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[q-1]: fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.

                    assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = q - 1).

                    {

                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                      - exact Hc1.

                      - exact Hc2.

                      - exact Hcin1.

                      - exact Hcin2.

                      - exact Heq.

                    }
                    (* Ar α + (p - 1) = q - 1, so q = Ar α + p >= Ar α + 1, but q <= Ar α. *)
                    assert (Hq : q <= Ar α). { apply (proj1 (Nat.leb_le q (Ar α))). exact Hhi2. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    assert (Har1 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                    exfalso.
                    rewrite Har1 in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a1, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, q) (or_intror eq_refl)).
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED to iface[Ar α + q - 1]: fresh-fresh, same source agent *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      rewrite Har2 in Hhi2.
                      apply (freshen_pr_inj A N pi1 pi2) in Heq.

                      assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = Ar (fst (ru_lhs r)) + (q - 1)).

                      {

                        refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                        - exact Hc1.

                        - exact Hc2.

                        - exact Hcin1.

                        - exact Hcin2.

                        - exact Heq.

                      }
                      (* Ar α + (p - 1) = Ar α + (q - 1), so p - 1 = q - 1, so p = q, so e1 = e2. *)
                      assert (Hpq : p = q).
                      {
                        apply Nat.add_cancel_l in Hidx.
                        destruct p as [|p'].
                        - exfalso.
                          assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                          rewrite Ht in Hlo. discriminate Hlo.
                        - destruct q as [|q'].
                          + exfalso.
                            assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                            rewrite Ht in Hlo2. discriminate Hlo2.
                          + simpl in Hidx.
                            f_equal.
                            rewrite !Nat.sub_0_r in Hidx.
                            exact Hidx.
                      }
                      exfalso.
                      apply Hends.
                      subst q.
                      reflexivity.
                    }
                  ** (* e2 KEPT as (a2, q): fresh-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                      - exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, q) (or_intror eq_refl)).
                    }
                * (* q = 0: l is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 lp = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                    change (is_main_main_link a1 a2 lp = false) in Hnm.
                    rewrite Hmm in Hnm. discriminate Hnm.
                  }
              + (* y ≠ a2: e2 KEPT *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 y q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (y, q) (or_intror eq_refl)).
                }
          }
        ** (* e1 KEPT as (a2, p) [p > Ar β] *)
          {
            assert (Hrw1 : rw (a2, p) = (a2, p)).
            { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 p Hhi). }
            rewrite Hrw1 in Heq.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[q-1]: kept-fresh *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, p) (or_introl eq_refl)).
                  }
                ** (* e2 KEPT as (a1, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply Hends.
                    exact Heq.
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED to iface[Ar α + q - 1]: kept-fresh *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                      - symmetry. exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, p) (or_introl eq_refl)).
                    }
                  ** (* e2 KEPT as (a2, q): kept-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply Hends.
                      exact Heq.
                    }
                * (* q = 0: l is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 lp = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                    change (is_main_main_link a1 a2 lp = false) in Hnm.
                    rewrite Hmm in Hnm. discriminate Hnm.
                  }
              + (* y ≠ a2: e2 KEPT: kept-kept *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply Hends.
                  exact Heq.
                }
          }
      * (* p = 0: l is the main–main link *)
        {
          assert (Hp0 : p = 0).
          { destruct p eqn:Hp.
            - reflexivity.
            - simpl in Hlo. discriminate Hlo. }
          subst p.
          assert (Hmm : is_main_main_link a1 a2 lp = true).
          { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_introl eq_refl)). }
          change (is_main_main_link a1 a2 lp = false) in Hnm.
          rewrite Hmm in Hnm. discriminate Hnm.
        }
    + (* x ≠ a2: e1 KEPT *)
      {
        assert (Hrw1 : rw (x, p) = (x, p)).
        { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
        rewrite Hrw1 in Heq.
        (* ---- y = a1 ---- *)
        destruct (Nat.eqb y a1) eqn:Hy1.
        - apply (Nat.eqb_eq y a1) in Hy1. subst y.
          destruct (Nat.leb 1 q) eqn:Hlo2.
          * (* q >= 1 *)
            assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
            destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
            ** (* e2 REWIRED to iface[q-1]: kept-fresh *)
              {
                destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                  as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi2 x p).
                - symmetry. exact Heq.
                - exact (link_end_agent_present A Ar N Hwf lp Hl (x, p) (or_introl eq_refl)).
              }
            ** (* e2 KEPT as (a1, q): kept-kept *)
              {
                assert (Hrw2 : rw (a1, q) = (a1, q)).
                { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply Hends.
                exact Heq.
              }
          * (* q = 0: l is the main–main link *)
            {
              assert (Hq0 : q = 0).
              { destruct q eqn:Hq.
                - reflexivity.
                - simpl in Hlo2. discriminate Hlo2. }
              subst q.
              assert (Hmm : is_main_main_link a1 a2 lp = true).
              { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
              change (is_main_main_link a1 a2 lp = false) in Hnm.
              rewrite Hmm in Hnm. discriminate Hnm.
            }
        - (* y ≠ a1 *)
          destruct (Nat.eqb y a2) eqn:Hy2.
          + (* y = a2 *)
            apply (Nat.eqb_eq y a2) in Hy2. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED to iface[Ar α + q - 1]: kept-fresh *)
                {
                  destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 x p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (x, p) (or_introl eq_refl)).
                }
              ** (* e2 KEPT as (a2, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a2, q) = (a2, q)).
                  { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply Hends.
                  exact Heq.
                }
            * (* q = 0: l is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 lp = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                change (is_main_main_link a1 a2 lp = false) in Hnm.
                rewrite Hmm in Hnm. discriminate Hnm.
              }
          + (* y ≠ a2: e2 KEPT: kept-kept *)
            {
              assert (Hrw2 : rw (y, q) = (y, q)).
              { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
              rewrite Hrw2 in Heq.
              exfalso.
              apply Hends.
              exact Heq.
            }
      }
Qed.

(**************************************************************************)
(** ** Wire-component facts *)

(** [port_ref_eqb] is a decidable equality on port references. *)
Lemma port_ref_eqb_spec (p1 p2 : port_ref) :
  port_ref_eqb p1 p2 = true <-> p1 = p2.
Proof.
  destruct p1 as [a p]; destruct p2 as [b q].
  split.
  - intros H.
    apply (andb_true_iff (Nat.eqb a b) (Nat.eqb p q)) in H.
    destruct H as [Hab Hpq].
    apply (Nat.eqb_eq a b) in Hab.
    apply (Nat.eqb_eq p q) in Hpq.
    subst b q.
    reflexivity.
  - intros H.
    injection H as Hab Hpq. subst b q.
    apply andb_true_iff.
    split.
    + exact (proj2 (Nat.eqb_eq a a) eq_refl).
    + exact (proj2 (Nat.eqb_eq p p) eq_refl).
Qed.

(** [existsb P l = true] yields a witness of [l] satisfying [P]. (Stdlib
    ships no [existsb_true_iff].) *)
Lemma existsb_true {X : Type} (P : X -> bool) (l : list X) :
  existsb P l = true -> exists x, In x l /\ P x = true.
Proof.
  induction l as [|h t IH]; simpl; intros Ht.
  - inversion Ht.
  - destruct (P h) eqn:Hp.
    + exists h. split; [exact (or_introl eq_refl) | exact Hp].
    + apply IH in Ht.
      destruct Ht as [x [Hx Hpx]].
      exists x.
      split; [right; exact Hx | exact Hpx].
Qed.

(** [port_ref_pair_eqb] reflects equality on links. *)
Lemma port_ref_pair_eqb_spec (x y : port_ref * port_ref) :
  port_ref_pair_eqb x y = true <-> x = y.
Proof.
  split.
  - (* true -> equal *)
    intros Ht.
    destruct x as [[x1 u1] [x2 u2]]; destruct y as [[y1 v1] [y2 v2]].
    unfold port_ref_pair_eqb, port_ref_eqb in Ht.
    simpl in Ht.
    destruct (Nat.eqb x1 y1) eqn:H1; destruct (Nat.eqb x2 y2) eqn:H2;
    destruct (Nat.eqb u1 v1) eqn:H3; destruct (Nat.eqb u2 v2) eqn:H4;
    simpl in Ht; try discriminate.
    apply (proj1 (Nat.eqb_eq x1 y1)) in H1. subst x1.
    apply (proj1 (Nat.eqb_eq x2 y2)) in H2. subst x2.
    apply (proj1 (Nat.eqb_eq u1 v1)) in H3. subst u1.
    apply (proj1 (Nat.eqb_eq u2 v2)) in H4. subst u2.
    reflexivity.
  - (* equal -> true *)
    intros H.
    rewrite <- H.
    destruct x as [[x1 u1] [x2 u2]].
    unfold port_ref_pair_eqb, port_ref_eqb.
    simpl.
    assert (Ha : Nat.eqb x1 x1 = true). { apply (proj2 (Nat.eqb_eq x1 x1)). reflexivity. }
    assert (Hb : Nat.eqb u1 u1 = true). { apply (proj2 (Nat.eqb_eq u1 u1)). reflexivity. }
    assert (Hc : Nat.eqb x2 x2 = true). { apply (proj2 (Nat.eqb_eq x2 x2)). reflexivity. }
    assert (Hd : Nat.eqb u2 u2 = true). { apply (proj2 (Nat.eqb_eq u2 u2)). reflexivity. }
    rewrite Ha, Hb, Hc, Hd.
    simpl.
    reflexivity.
Qed.

(** Deduplication preserves membership: every element of the input list
    appears in the deduplicated output (its first occurrence is kept). *)
Lemma In_In_remove_dup_links (x : port_ref * port_ref) (ls : list (port_ref * port_ref)) :
  In x ls -> In x (remove_dup_links ls).
Proof.
  induction ls as [|h t IH]; intro H.
  - inversion H.
  - set (E := existsb (fun y : port_ref * port_ref => port_ref_pair_eqb h y) (remove_dup_links t)).
    change (In x (if E then remove_dup_links t else h :: remove_dup_links t)).
    destruct E eqn:HE.
    + (* [h] duplicates a kept element *)
      change (In x (remove_dup_links t)).
      destruct H as [Hx|Hx].
      * subst x.
        apply (existsb_true (fun y : port_ref * port_ref => port_ref_pair_eqb h y)
                            (remove_dup_links t)) in HE.
        destruct HE as [y [Hy Hhy]].
        apply (proj1 (port_ref_pair_eqb_spec h y)) in Hhy.
        rewrite <- Hhy in Hy.
        exact Hy.
      * apply IH in Hx.
        exact Hx.
    + (* [h] is kept *)
      change (In x (h :: remove_dup_links t)).
      destruct H as [Hx|Hx].
      * subst x.
        now (left; reflexivity).
      * now (right; apply IH; exact Hx).
Qed.

(** A [Some] result of [far_endpoint_in] witnesses the incident link: the
    returned port is the other end of a link of [links] that is incident to
    [e]. *)
Lemma far_endpoint_in_Some (A : Type) (links : list (port_ref * port_ref)) (e f : port_ref) :
  far_endpoint_in A links e = Some f -> exists l, In l links /\ link_end l e /\ link_end l f.
Proof.
  induction links as [|h t IH].
  - intros H. simpl in H. discriminate.
  - intros H.
    destruct h as [f1 f2].
    destruct (link_end_b (f1, f2) e) eqn:Hleb.
    + (* h is incident to e *)
      change ((if link_end_b (f1, f2) e then if port_ref_eqb f1 e then Some f2 else Some f1
               else far_endpoint_in A t e) = Some f) in H.
      rewrite Hleb in H.
      change ((if port_ref_eqb f1 e then Some f2 else Some f1) = Some f) in H.
      destruct (port_ref_eqb f1 e) eqn:Hfe.
      * (* f1 = e: the far endpoint is f2 *)
        change (Some f2 = Some f) in H.
        apply (proj1 (port_ref_eqb_spec f1 e)) in Hfe.
        subst f1.
        injection H as Hf. subst f2.
        exists (e, f).
        split. { exact (or_introl eq_refl). }
        split. { left. reflexivity. }
        { right. reflexivity. }
      * (* f1 <> e: the far endpoint is f1 *)
        change (Some f1 = Some f) in H.
        injection H as Hf. subst f.
        exists (f1, f2).
        split. { exact (or_introl eq_refl). }
        split.
        { apply (proj1 (link_end_b_spec (f1, f2) e)). exact Hleb. }
        { left. reflexivity. }
    + (* h is not incident to e *)
      change ((if link_end_b (f1, f2) e then if port_ref_eqb f1 e then Some f2 else Some f1
               else far_endpoint_in A t e) = Some f) in H.
      rewrite Hleb in H.
      change (far_endpoint_in A t e = Some f) in H.
      apply IH in H.
      destruct H as [l Hrest].
      destruct Hrest as [Hl Hrest2].
      destruct Hrest2 as [Hle Hlf].
      exists l.
      split. { right. exact Hl. }
      split. { exact Hle. }
      { exact Hlf. }
Qed.

(** [bound_port_of_pos] is injective on in-range positions (the two segments
    [a1]'s and [a2]'s are disjoint by [a1 <> a2]). *)
Lemma bound_port_of_pos_inj (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2)
      (i j : nat)
      (Hi : i < aa + ab) (Hj : j < aa + ab) :
  bound_port_of_pos aa ab a1 a2 i = bound_port_of_pos aa ab a1 a2 j -> i = j.
Proof.
  intros Heq.
  change ((if Nat.ltb i aa then (a1, i + 1) else (a2, i - aa + 1))
         = (if Nat.ltb j aa then (a1, j + 1) else (a2, j - aa + 1))) in Heq.
  destruct (Nat.ltb i aa) eqn:Hi1.
  - (* i < aa *)
    change ((a1, i + 1) = (if Nat.ltb j aa then (a1, j + 1) else (a2, j - aa + 1))) in Heq.
    destruct (Nat.ltb j aa) eqn:Hj1.
    + (* j < aa: same segment, ports equal *)
      change ((a1, i + 1) = (a1, j + 1)) in Heq.
      injection Heq as Hip.
      lia.
    + (* j >= aa: different agents *)
      change ((a1, i + 1) = (a2, j - aa + 1)) in Heq.
      injection Heq as Hai _.
      exfalso.
      apply Hneq.
      exact Hai.
  - (* i >= aa *)
    change ((a2, i - aa + 1) = (if Nat.ltb j aa then (a1, j + 1) else (a2, j - aa + 1))) in Heq.
    destruct (Nat.ltb j aa) eqn:Hj1.
    + (* j < aa: different agents *)
      change ((a2, i - aa + 1) = (a1, j + 1)) in Heq.
      injection Heq as Hai _.
      exfalso.
      apply Hneq.
      exact (eq_sym Hai).
    + (* both >= aa: same segment, ports equal *)
      change ((a2, i - aa + 1) = (a2, j - aa + 1)) in Heq.
      injection Heq as Hip.
      assert (Hi_ge : aa <= i).
      { apply Nat.nlt_ge.
        intros Hlt.
        pose proof (proj2 (Nat.ltb_lt i aa) Hlt) as Hltb.
        rewrite Hltb in Hi1.
        discriminate Hi1. }
      assert (Hj_ge : aa <= j).
      { apply Nat.nlt_ge.
        intros Hlt.
        pose proof (proj2 (Nat.ltb_lt j aa) Hlt) as Hltb.
        rewrite Hltb in Hj1.
        discriminate Hj1. }
      lia.
Qed.

(** [rewire_at_bound] is either a no-op (the endpoint is kept) or a redirection
    to a freshened RHS port. This isolates the [conn_of_bound] / [handoff_port]
    case split so that [rewire_endpoint_cases] stays flat. *)
Lemma rewire_at_bound_cases (A : Type) (Ar : A -> nat) (N : Net A) (r : Rule A)
      (i : nat) (e : port_ref) :
  rewire_at_bound A Ar N r i e = e
  \/ exists pr, rewire_at_bound A Ar N r i e = freshen_pr A N pr.
Proof.
  unfold rewire_at_bound.
  destruct (conn_of_bound A (ru_conn r) i) as [ | c] eqn:Hc;
  [ (* Some c: case-split on the connection's endpoints *)
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
    [ left (* EpBound,EpBound: wire *)
    | right; exists p2 (* EpBound,EpAgent: hand-off *)
    | right; exists p1 (* EpAgent,EpBound: hand-off *)
    | left (* EpAgent,EpAgent: malformed *) ];
    unfold handoff_port; simpl; reflexivity
  | (* None: kept *)
    left; reflexivity ].
Qed.

(** Every rewire is either a no-op (the endpoint is kept) or a redirection to
    a freshened RHS port. This is the case split used by the wire-component
    arguments of [raw_splice_wf]. *)
Lemma rewire_endpoint_cases (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (e : port_ref) :
  rewire_endpoint A Ar N a1 a2 r e = e
  \/ exists pr, rewire_endpoint A Ar N a1 a2 r e = freshen_pr A N pr.
Proof.
  destruct e as [x p].
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi;
      [ rewrite (rewire_endpoint_a1 A Ar N a1 a2 r p Hlo Hhi);
        exact (rewire_at_bound_cases A Ar N r (p - 1) (a1, p))
      | left;
        exact (rewire_endpoint_a1_out A Ar N a1 a2 r p Hhi) ].
    + (* p = 0: kept *)
      left.
      assert (Hp0 : p = 0).
      { destruct p as [|p']; [ reflexivity | simpl in Hlo; discriminate Hlo ]. }
      subst p.
      unfold rewire_endpoint.
      simpl.
      assert (Heq : Nat.eqb a1 a1 = true). { exact (proj2 (Nat.eqb_eq a1 a1) eq_refl). }
      rewrite Heq.
      simpl.
      reflexivity.
  - (* x <> a1 *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi;
        [ rewrite (rewire_endpoint_a2 A Ar N a1 a2 r Hneq p Hlo Hhi);
          exact (rewire_at_bound_cases A Ar N r (Ar (fst (ru_lhs r)) + (p - 1)) (a2, p))
        | left;
          exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq p Hhi) ].
      * (* p = 0: kept *)
        left.
        assert (Hp0 : p = 0).
        { destruct p as [|p']; [ reflexivity | simpl in Hlo; discriminate Hlo ]. }
        subst p.
        unfold rewire_endpoint.
        simpl.
        assert (Hneq1 : Nat.eqb a2 a1 = false).
        { apply (not_true_is_false (Nat.eqb a2 a1)).
          intro H.
          apply (proj1 (Nat.eqb_eq a2 a1)) in H.
          apply Hneq. symmetry. exact H. }
        rewrite Hneq1.
        simpl.
        assert (Heq : Nat.eqb a2 a2 = true). { exact (proj2 (Nat.eqb_eq a2 a2) eq_refl). }
        rewrite Heq.
        simpl.
        reflexivity.
    + (* x <> a2: kept *)
      left.
      exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2).
Qed.



(** Given the two far-endpoint witnesses and the not-boundary-port fact,
    extract the incident links and the individual not-boundary-port facts. *)
Lemma wire_far_endpoints (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (bi bj : port_ref) (l : port_ref * port_ref)
      (Hfe1 : far_endpoint A N bi = Some (fst l))
      (Hfe2 : far_endpoint A N bj = Some (snd l))
      (Hbp : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (fst l)
             || is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (snd l) = false) :
  exists li, In li (nt_links N) /\ link_end li bi /\ link_end li (fst l)
  /\ exists lj, In lj (nt_links N) /\ link_end lj bj /\ link_end lj (snd l)
  /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (fst l) = false
  /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (snd l) = false.
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  apply (far_endpoint_in_Some A (nt_links N) bi (fst l)) in Hfe1.
  destruct Hfe1 as [li Hli].
  destruct Hli as [Hlin Hli_bi].
  destruct Hli_bi as [Hli_bi' Hli_fl].
  apply (far_endpoint_in_Some A (nt_links N) bj (snd l)) in Hfe2.
  destruct Hfe2 as [lj Hlj].
  destruct Hlj as [Hljn Hlj_bj].
  destruct Hlj_bj as [Hlj_bj' Hlj_sl].
  pose proof (proj1 (orb_false_iff _ _) Hbp) as Hbp_split.
  exists li.
  refine (conj Hlin (conj Hli_bi' (conj Hli_fl _))).
  exists lj.
  refine (conj Hljn (conj Hlj_bj' (conj Hlj_sl (conj (proj1 Hbp_split) (proj2 Hbp_split))))).
Qed.

(** A [Some] result of [resolve_wire_endpoint] is never a boundary port: the
    recursion only returns [Some e] when [e] is not a boundary port. *)
Lemma resolve_wire_endpoint_Some_not_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) :
  forall b e : port_ref,
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some e ->
  is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = false.
Proof.
  induction n as [|n' IHn'].
  - intros b e H. inversion H.
  - intros b e H.
    simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port: recurse on the wire partner *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        -- (* fp exists: H reduces to the recursive call *)
           apply (IHn' fp e). exact H.
        -- (* fp is None: H is None = Some e, contradiction *)
           inversion H.
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        exact Hib.
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

 (** A freshened port [freshen_pr A N pr] is never a boundary port of agents
     [a1] or [a2] (when both are agents of [N]): its agent id is strictly above
     every agent id of [N], hence above [a1] and [a2]. *)
 Lemma freshen_pr_not_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
       (aa ab : nat) (pr : port_ref)
       (Hla : has_agent A N a1) (Hlb : has_agent A N a2) :
   is_bound_port aa ab a1 a2 (freshen_pr A N pr) = false.
 Proof.
   unfold is_bound_port, bound_pos_of, freshen_pr.
   simpl.
   destruct (Nat.eqb (fresh_id A N (fst pr)) a1) eqn:Hxa1.
   - apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) a1)) in Hxa1.
     exfalso.
     pose proof (fresh_id_gt_max A N (fst pr)) as Hgt.
     pose proof (agent_id_le_max_agent_id A N a1 Hla) as Hle.
     lia.
   - destruct (Nat.eqb (fresh_id A N (fst pr)) a2) eqn:Hxa2.
     + apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) a2)) in Hxa2.
       exfalso.
       pose proof (fresh_id_gt_max A N (fst pr)) as Hgt.
       pose proof (agent_id_le_max_agent_id A N a2 Hlb) as Hle.
       lia.
     + simpl. reflexivity.
 Qed.

 (** Hand-off-aware version of [resolve_wire_endpoint_Some_not_bound]: a [Some]
     result of the hand-off-aware resolver is never a boundary port of [a1]/[a2]
     (when both are agents of [N]). In the hand-off case the endpoint is a
     freshened port, which is non-bound by [freshen_pr_not_bound]. *)
 Lemma resolve_wire_endpoint_ho_Some_not_bound (A : Type) (Ar : A -> nat) (N : Net A)
       (a1 a2 : nat) (r : Rule A) (n : nat)
       (Hla : has_agent A N a1) (Hlb : has_agent A N a2) :
   forall b e : port_ref,
   resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some e ->
   is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = false.
 Proof.
   induction n as [|n' IHn'].
   - intros b e H. inversion H.
   - intros b e H.
     simpl in H.
     destruct (far_endpoint A N b) as [f|] eqn:Hfe.
     + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
       * destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
         { (* fp exists: recurse *)
           simpl in H.
           apply (IHn' fp e). exact H. }
         { (* fp is None: hand-off terminal *)
           destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) as [i|] eqn:Hbp.
           { destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcb.
             { destruct (handoff_port A c) as [pr|] eqn:Hho.
               { simpl in H.
                 change (Some (freshen_pr A N pr) = Some e) in H.
                 injection H as He. subst e.
                 exact (freshen_pr_not_bound A Ar N a1 a2 (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) pr Hla Hlb). }
               { simpl in H. inversion H. } }
             { simpl in H. inversion H. } }
           { simpl in H. inversion H. } }
       * (* f is not a boundary port: e = f *)
         simpl in H.
         change (Some f = Some e) in H.
         injection H as He. subst e.
         exact Hib.
     + simpl in H. inversion H.
 Qed.

 (** A [Some] result of [resolve_wire_endpoint] is an end of some link of [N]:
    the resolution chain starts at a link end and each step follows a link, so
    the final endpoint is also a link end. *)
Lemma resolve_wire_endpoint_Some_in_N (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) :
  forall b e : port_ref,
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some e ->
  exists li, In li (nt_links N) /\ link_end li e.
Proof.
  induction n as [|n' IHn'].
  - intros b e H. inversion H.
  - intros b e H.
    simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port: recurse on the wire partner *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        -- (* fp exists: H reduces to the recursive call *)
           apply (IHn' fp e). exact H.
        -- (* fp is None: H is None = Some e, contradiction *)
           inversion H.
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
        destruct Hfe as [li [Hli [Hli_b Hli_f]]].
        exists li. split. { exact Hli. } { exact Hli_f. }
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

(** [is_fresh_handoff_target A N r e] holds when [e] is the freshened image
    of a hand-off port of rule [r]: there exists a connection [c] in
    [ru_conn r] whose hand-off port [pr] satisfies [e = freshen_pr A N pr].
    Such a port is a **free** port of the RHS (disjoint from all RHS link
    endpoints), since freshened agent ids are strictly above every agent of
    [N]. *)
Definition is_fresh_handoff_target (A : Type) (Ar : A -> nat) (N : Net A) (r : Rule A) (e : port_ref) : Prop :=
  exists pr, (exists c, In c (ru_conn r) /\ handoff_port A c = Some pr)
             /\ e = freshen_pr A N pr.

 (** Bridge lemma: a [Some] result of the hand-off-aware resolver is either
     plain-resolvable to the same port, or a freshened hand-off target. This
     is the key fact that lets the endpoint-reasoning lemmas (stated for the
     plain resolver) be reused for the hand-off-aware wire materialization. *)
Lemma resolve_ho_split (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) :
  forall b e : port_ref,
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some e ->
  (resolve_wire_endpoint A Ar N a1 a2 r n b = Some e)
  \/ is_fresh_handoff_target A Ar N r e.
Proof.
  induction n as [|n' IHn']; intros b e H.
  - inversion H.
  - simpl in H.
    simpl.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        { (* fp exists: both resolvers recurse on fp *)
          apply IHn' in H.
          exact H. }
        (* fp is None: hand-off terminal *)
        destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) as [i|] eqn:Hbp.
        destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcb.
        destruct (handoff_port A c) as [pr|] eqn:Hho.
        change (Some (freshen_pr A N pr) = Some e) in H.
        injection H as He. subst e.
        right.
        exists pr.
        split.
        { exists c.
          split.
          { unfold conn_of_bound in Hcb.
            apply (proj1 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 i) (ru_conn r) Hcb)). }
          { exact Hho. } }
        { reflexivity. }
        inversion H.
        inversion H.
        inversion H.
      * (* f is not a boundary port: H = Some f = Some e *)
        left. exact H.
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

(** The hand-off-aware resolver extends the plain resolver: whenever the plain
    resolver succeeds, the hand-off-aware resolver succeeds to the same port.
    The two resolvers differ only at hand-off terminals, where the plain
    resolver returns [None]. *)
Lemma resolve_plain_implies_ho (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) :
  forall b e : port_ref,
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some e ->
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some e.
Proof.
  induction n as [|n' IHn']; intros b e H.
  - inversion H.
  - simpl in H.
    simpl.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        { (* fp exists: both resolvers recurse on fp *)
          apply IHn' in H.
          exact H. }
        { (* fp is None: the plain resolver returns None, contradiction *)
          simpl in H. inversion H. }
      * (* f is not a boundary port: both resolvers return Some f *)
        exact H.
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.




(**************************************************************************)
(** ** Reverse resolution chain *)

(** Resolving a boundary port [b] to an external endpoint [e] traces the path
    [b -link-> f1 -wire-> b1 -link-> f2 -wire-> ... -link-> e] in the graph
    whose edges are the links of [N] and the wire connections of [r]. Walking
    that path **backwards** from [e] is deterministic: from an external port
    take the unique incident link, from a boundary port take the unique wire
    partner, and so on, alternating. [rev_step] is one backward step,
    [rev_chain] the resulting path, and [dist_to] the distance along it. These
    let us reason about which boundary ports resolve to a given external
    endpoint, and how wire partners sit on that path. *)

(** One backward step of the reverse chain from [p] at index [i]: the unique
    link partner when [i] is even, the unique wire partner when [i] is odd.
    ([Nat.even] is the stdlib's boolean parity test.) *)
Definition rev_step (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (p : port_ref) (i : nat) : option port_ref :=
  if Nat.even i then far_endpoint A N p
  else wire_partner_of A Ar a1 a2 r p.

(** The reverse chain from [p] (starting at index [i]), for at most [n] steps:
    [p; w1; w2; ...] with [w(k+1) = rev_step (wk) (i + k)], stopping early
    when a step is [None]. *)
Fixpoint rev_chain (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (n : nat) (p : port_ref) (i : nat) : list port_ref :=
  match n with
  | 0 => p :: nil
  | S n' =>
      match rev_step A Ar N a1 a2 r p i with
      | None => p :: nil
      | Some p' => p :: rev_chain A Ar N a1 a2 r n' p' (S i)
      end
  end.

(** The reverse chain from an external port [e] (its first step is a link). *)
Definition rev_chain_from (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (n : nat) (e : port_ref) : list port_ref :=
  rev_chain A Ar N a1 a2 r n e 0.

(** [dist_to_aux n e p i] is the distance from [e] to [p] along the reverse
    chain starting at [e] with index [i] (at most [n] steps), or [None] when
    [p] is not reached. [dist_to n e p] starts the walk at index 0. *)
Fixpoint dist_to_aux (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (n : nat) (e p : port_ref) (i : nat) : option nat :=
  match n with
  | 0 => if port_ref_eqb e p then Some 0 else None
  | S n' =>
      if port_ref_eqb e p then Some 0
      else
        match rev_step A Ar N a1 a2 r e i with
        | None => None
        | Some e' =>
            match dist_to_aux A Ar N a1 a2 r n' e' p (S i) with
            | None => None
            | Some k => Some (S k)
            end
        end
  end.

Definition dist_to (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (n : nat) (e p : port_ref) : option nat :=
  dist_to_aux A Ar N a1 a2 r n e p 0.

(** A port that is an end of some link of [links] has a [Some] far endpoint:
    the scan finds the incident link. *)
Lemma far_endpoint_in_not_None (A : Type) (links : list (port_ref * port_ref))
      (l : port_ref * port_ref) (f : port_ref)
      (Hl : In l links) (Hlf : link_end l f) :
  far_endpoint_in A links f <> None.
Proof.
  induction links as [|h t IH].
  - inversion Hl.
  - destruct Hl as [Hlh|Hlt].
    + subst h.
      destruct (link_end_b l f) eqn:Hleb.
      * unfold far_endpoint_in. simpl. rewrite Hleb. simpl.
        destruct l as [f1 f2].
        assert (Hsome : exists x, (if port_ref_eqb f1 f then Some f2 else Some f1) = Some x).
        { destruct (port_ref_eqb f1 f).
          - exists f2. reflexivity.
          - exists f1. reflexivity. }
        destruct Hsome as [x Hx]. rewrite Hx. intro H. discriminate H.
      * exfalso.
        apply (proj2 (link_end_b_spec l f)) in Hlf.
        rewrite Hleb in Hlf. discriminate Hlf.
    + destruct (link_end_b h f) eqn:Hheb.
      * unfold far_endpoint_in. simpl. rewrite Hheb. simpl.
        destruct h as [f1 f2].
        assert (Hsome : exists x, (if port_ref_eqb f1 f then Some f2 else Some f1) = Some x).
        { destruct (port_ref_eqb f1 f).
          - exists f2. reflexivity.
          - exists f1. reflexivity. }
        destruct Hsome as [x Hx]. rewrite Hx. intro H. discriminate H.
      * assert (Heq : far_endpoint_in A (h :: t) f = far_endpoint_in A t f).
        { unfold far_endpoint_in. simpl. rewrite Hheb. simpl. reflexivity. }
        rewrite Heq.
        exact (IH Hlt).
Qed.

(** When every link has two distinct ends, the far endpoint of a port is
    distinct from the port itself: the scan returns the **other** end of the
    first incident link. *)
Lemma far_endpoint_in_Some_distinct (A : Type) (links : list (port_ref * port_ref))
      (e f : port_ref)
      (Hdistinct : forall l, In l links -> fst l <> snd l) :
  far_endpoint_in A links e = Some f -> e <> f.
Proof.
  induction links as [|h t IH].
  - intros H. simpl in H. discriminate.
  - intros H.
    destruct h as [f1 f2].
    destruct (link_end_b (f1, f2) e) eqn:Hleb.
    + (* h is incident to e: the far endpoint is the other end of h *)
      change ((if link_end_b (f1, f2) e then if port_ref_eqb f1 e then Some f2 else Some f1
               else far_endpoint_in A t e) = Some f) in H.
      rewrite Hleb in H.
      change ((if port_ref_eqb f1 e then Some f2 else Some f1) = Some f) in H.
      destruct (port_ref_eqb f1 e) eqn:Hfe.
      * (* f1 = e: the far endpoint is f2, distinct from e = f1 *)
        change (Some f2 = Some f) in H.
        apply (proj1 (port_ref_eqb_spec f1 e)) in Hfe.
        subst f1.
        injection H as Hf. subst f2.
        exact (Hdistinct (e, f) (or_introl eq_refl)).
      * (* f1 <> e: the far endpoint is f1; h incident to e forces e = f2 *)
        change (Some f1 = Some f) in H.
        injection H as Hf. subst f.
        intro Heq.
        assert (Htrue : port_ref_eqb f1 e = true).
        { apply (proj2 (port_ref_eqb_spec f1 e)).
          symmetry. exact Heq. }
        rewrite Htrue in Hfe.
        discriminate Hfe.
    + (* h not incident to e: the scan continues on t *)
      change ((if link_end_b (f1, f2) e then if port_ref_eqb f1 e then Some f2 else Some f1
               else far_endpoint_in A t e) = Some f) in H.
      rewrite Hleb in H.
      change (far_endpoint_in A t e = Some f) in H.
      exact (IH (fun l' Hl' => Hdistinct l' (or_intror Hl')) H).
Qed.

(** The far endpoint is symmetric: if [b] is linked to [f] in a well-formed
    net, so is [f] to [b]. The incident link is unique ([wf_ports]) and has
    two distinct ends ([wf_ends]), so the other end seen from [f] is [b]. *)
Lemma far_endpoint_sym (A : Type) (Ar : A -> nat) (N : Net A) (Hwf : well_formed A Ar N)
      (b f : port_ref) :
  far_endpoint A N b = Some f -> far_endpoint A N f = Some b.
Proof.
  intro Hbf.
  set (links := nt_links N).
  assert (Hdistinct : forall l, In l links -> fst l <> snd l).
  { intros l Hl. exact (wf_ends Hwf l Hl). }
  assert (Hbf' : b <> f).
  { apply (far_endpoint_in_Some_distinct A links b f Hdistinct). exact Hbf. }
  apply (far_endpoint_in_Some A links b f) in Hbf.
  destruct Hbf as [l [Hl [Hlb Hlf]]].
  assert (Huniq : forall l', In l' links -> link_end l' f -> l' = l).
  { intros l' Hl' Hl'f.
    destruct (classic (l' = l)) as [H|H].
    - exact H.
    - exfalso.
      apply (wf_ports Hwf f l l' Hl Hl').
      { intro Hneq. apply H. symmetry. exact Hneq. }
      { split; assumption. } }
  (* [l] is the only link containing [f], so the scan for [f]'s far endpoint
     returns the other end of [l], which is [b]. *)
  assert (Hscan : far_endpoint_in A links f = Some b).
  { (* The scan returns the other end of the first link containing [f]; that
       link is [l] (the only one), whose other end is [b]. *)
    induction links as [|h t IH].
    - inversion Hl.
    - destruct (link_end_b h f) eqn:Hheb.
      + (* h is incident to f: by uniqueness h = l; return l's other end *)
        assert (Hhe : link_end h f).
        { apply (proj1 (link_end_b_spec h f)). exact Hheb. }
        assert (Hhin : In h (h :: t)). { left. reflexivity. }
        assert (Hhl : h = l) by (exact (Huniq h Hhin Hhe)).
        subst h.
        unfold far_endpoint_in. simpl. rewrite Hheb. simpl.
        destruct l as [f1 f2].
        assert (Hlends : (f1 = b /\ f2 = f) \/ (f1 = f /\ f2 = b)).
        { destruct Hlb as [Hlb|Hlb].
          - destruct Hlf as [Hlf|Hlf].
            + exfalso. apply Hbf'. rewrite Hlb in Hlf. exact Hlf.
            + left. split; assumption.
          - destruct Hlf as [Hlf|Hlf].
            + right. split; assumption.
            + exfalso. apply Hbf'. rewrite Hlb in Hlf. exact Hlf. }
        destruct Hlends as [Hlends|Hlends].
        * (* l = (b, f): port_ref_eqb b f = false, return f1 = b *)
          destruct Hlends as [Hf1b Hf2f]. subst f1 f2.
          assert (Hneq : port_ref_eqb b f = false).
          { destruct (port_ref_eqb b f) eqn:Hpeq.
            - exfalso. apply Hbf'. apply (proj1 (port_ref_eqb_spec b f)). exact Hpeq.
            - reflexivity. }
          rewrite Hneq. simpl. reflexivity.
        * (* l = (f, b): port_ref_eqb f f = true, return f2 = b *)
          destruct Hlends as [Hf1f Hf2b]. subst f1 f2.
          assert (Heq : port_ref_eqb f f = true).
          { apply (proj2 (port_ref_eqb_spec f f)). reflexivity. }
          rewrite Heq. simpl. reflexivity.
      + (* h not incident to f: the scan continues on t *)
        unfold far_endpoint_in. simpl. rewrite Hheb. simpl.
        destruct Hl as [Hlh|Hlt].
        * (* l = h: but h is not incident to f, contradicting Hlf *)
          exfalso.
          subst l.
          apply (proj2 (link_end_b_spec h f)) in Hlf.
          rewrite Hheb in Hlf. discriminate Hlf.
        * (* l is in t *)
          apply IH.
          { exact Hlt. }
          { intros l' Hl'. apply Hdistinct. right. exact Hl'. }
          { intros l' Hl' Hl'f. exact (Huniq l' (or_intror Hl') Hl'f). } }
  exact Hscan.
Qed.

(** The inverse of [bound_pos_of]: a port whose boundary position is [i] (in
    range) is exactly [bound_port_of_pos i]. *)
Lemma bound_pos_of_Some_inv (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2)
      (f : port_ref) (i : nat) (Hi : i < aa + ab) :
  bound_pos_of aa ab a1 a2 f = Some i -> f = bound_port_of_pos aa ab a1 a2 i.
Proof.
  intro H.
  destruct f as [x p].
  unfold bound_pos_of in H.
  destruct (Nat.eqb x a1) eqn:Hxa1.
  - (* x = a1: i = p - 1, 1 <= p <= aa, so i < aa and bound_port_of_pos i = (a1, i+1) = f *)
    apply (proj1 (Nat.eqb_eq x a1)) in Hxa1. subst x.
    change ((if Nat.leb 1 p && Nat.leb p aa then Some (p - 1) else None) = Some i) in H.
    destruct (Nat.leb 1 p && Nat.leb p aa) eqn:Hrange.
    + apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p aa))) in Hrange.
      destruct Hrange as [Hlo Hhi].
      pose proof (proj1 (Nat.leb_le 1 p) Hlo) as H1le.
      pose proof (proj1 (Nat.leb_le p aa) Hhi) as Hple.
      injection H as Hip. subst i.
      unfold bound_port_of_pos.
      assert (Hlt : Nat.ltb (p - 1) aa = true).
      { apply (proj2 (Nat.ltb_lt (p - 1) aa)). lia. }
      rewrite Hlt. simpl.
      f_equal. lia.
    + inversion H.
  - (* x <> a1 *)
    destruct (Nat.eqb x a2) eqn:Hxa2.
    + (* x = a2: i = aa + (p - 1), 1 <= p <= ab, so i >= aa and bound_port_of_pos i = (a2, i-aa+1) = f *)
      apply (proj1 (Nat.eqb_eq x a2)) in Hxa2. subst x.
      change ((if Nat.leb 1 p && Nat.leb p ab then Some (aa + (p - 1)) else None) = Some i) in H.
      destruct (Nat.leb 1 p && Nat.leb p ab) eqn:Hrange.
      * apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p ab))) in Hrange.
        destruct Hrange as [Hlo Hhi].
        pose proof (proj1 (Nat.leb_le 1 p) Hlo) as H1le.
        pose proof (proj1 (Nat.leb_le p ab) Hhi) as Hple.
        injection H as Hip. subst i.
        unfold bound_port_of_pos.
        assert (Hge : Nat.ltb (aa + (p - 1)) aa = false).
        { destruct (Nat.ltb (aa + (p - 1)) aa) eqn:Hb.
          - exfalso.
            apply (proj1 (Nat.ltb_lt (aa + (p - 1)) aa)) in Hb.
            lia.
          - reflexivity. }
        rewrite Hge. simpl.
        f_equal. lia.
      * inversion H.
    + inversion H.
Qed.

(** [wire_link ... c = Some l] characterizes the materialized wire link: the
    connection [c] is a wire, each end of [l] is the **resolved external
    endpoint** of the corresponding boundary port (via [resolve_wire_endpoint]),
    and neither end is itself a boundary port. *)
Lemma wire_link_Some_char (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (c : connection A) (l : port_ref * port_ref)
      (H : wire_link A Ar N a1 a2 r c = Some l) :
  exists i j qi qj, wire_positions A c = Some (i, j)
  /\ resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
       (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = Some qi
  /\ resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
       (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = Some qj
  /\ l = mk_link qi qj.
Proof.
  destruct c as [e1 e2].
  destruct e1 as [i1|p1].
  - (* EpBound i1 *)
    destruct e2 as [i2|p2].
    + (* EpBound i1, EpBound i2: wire *)
      unfold wire_link in H.
      simpl in H.
      destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r
                 (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i1))
        as [qi|] eqn:Hfe1.
      * (* Some qi: continue *)
        destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r
                   (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                   (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i2))
          as [qj|] eqn:Hfe2.
        ** (* Some qj: both resolved endpoints exist *)
          change (Some (mk_link qi qj) = Some l) in H.
          injection H as Hl. subst l.
          exists i1, i2, qi, qj.
          refine (conj _ (conj _ (conj _ _))) ;
          [ unfold wire_positions; simpl; reflexivity
          | exact Hfe1
          | exact Hfe2
          | reflexivity ].
        ** (* None: bj is dangling *)
          inversion H.
      * (* None: bi is dangling *)
        inversion H.
    + (* EpBound i1, EpAgent p2: not a wire *)
      unfold wire_link in H.
      simpl in H. inversion H.
  - (* EpAgent p1 *)
    destruct e2 as [i2|p2].
    + (* EpAgent p1, EpBound i2: not a wire *)
      unfold wire_link in H.
      simpl in H. inversion H.
    + (* EpAgent p1, EpAgent p2: not a wire *)
      unfold wire_link in H.
      simpl in H. inversion H.
Qed.

(** The main–main link joins [a1]'s port 0 to [a2]'s port 0. *)
Lemma main_main_link_ends (a1 a2 : nat) (l : port_ref * port_ref)
      (H : is_main_main_link a1 a2 l = true) :
  link_end l (a1, 0) /\ link_end l (a2, 0).
Proof.
  unfold is_main_main_link in H.
  destruct l as [[x u] [y v]].
  simpl in H.
  destruct (Nat.eqb x a1 && Nat.eqb u 0 && Nat.eqb y a2 && Nat.eqb v 0
           || Nat.eqb x a2 && Nat.eqb u 0 && Nat.eqb y a1 && Nat.eqb v 0) eqn:Hmml.
  - apply (proj1 (orb_true_iff (Nat.eqb x a1 && Nat.eqb u 0 && Nat.eqb y a2 && Nat.eqb v 0)
                               (Nat.eqb x a2 && Nat.eqb u 0 && Nat.eqb y a1 && Nat.eqb v 0))) in Hmml.
    destruct Hmml as [Hmml|Hmml].
    + apply (proj1 (andb_true_iff (Nat.eqb x a1 && Nat.eqb u 0 && Nat.eqb y a2) (Nat.eqb v 0))) in Hmml.
      destruct Hmml as [Hmml1 Hv].
      apply (proj1 (andb_true_iff (Nat.eqb x a1 && Nat.eqb u 0) (Nat.eqb y a2))) in Hmml1.
      destruct Hmml1 as [Hmml2 Hy].
      apply (proj1 (andb_true_iff (Nat.eqb x a1) (Nat.eqb u 0))) in Hmml2.
      destruct Hmml2 as [Hx Hu].
      apply (Nat.eqb_eq x a1) in Hx. subst x.
      apply (Nat.eqb_eq u 0) in Hu. subst u.
      apply (Nat.eqb_eq y a2) in Hy. subst y.
      apply (Nat.eqb_eq v 0) in Hv. subst v.
      split. { left. reflexivity. } { right. reflexivity. }
    + apply (proj1 (andb_true_iff (Nat.eqb x a2 && Nat.eqb u 0 && Nat.eqb y a1) (Nat.eqb v 0))) in Hmml.
      destruct Hmml as [Hmml1 Hv].
      apply (proj1 (andb_true_iff (Nat.eqb x a2 && Nat.eqb u 0) (Nat.eqb y a1))) in Hmml1.
      destruct Hmml1 as [Hmml2 Hy].
      apply (proj1 (andb_true_iff (Nat.eqb x a2) (Nat.eqb u 0))) in Hmml2.
      destruct Hmml2 as [Hx Hu].
      apply (Nat.eqb_eq x a2) in Hx. subst x.
      apply (Nat.eqb_eq u 0) in Hu. subst u.
      apply (Nat.eqb_eq y a1) in Hy. subst y.
      apply (Nat.eqb_eq v 0) in Hv. subst v.
      split. { right. reflexivity. } { left. reflexivity. }
  - discriminate H.
Qed.

(** A boundary port (the image of [bound_port_of_pos]) always has port number
    at least 1: it is never a main port. *)
Lemma bound_port_of_pos_not_main (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (i : nat) :
  bound_port_of_pos aa ab a1 a2 i <> (a1, 0)
  /\ bound_port_of_pos aa ab a1 a2 i <> (a2, 0).
Proof.
  split.
  - intros H.
    change ((if Nat.ltb i aa then (a1, i + 1) else (a2, i - aa + 1)) = (a1, 0)) in H.
    destruct (Nat.ltb i aa) eqn:Hi.
    + change ((a1, i + 1) = (a1, 0)) in H.
      injection H as Hip. lia.
    + change ((a2, i - aa + 1) = (a1, 0)) in H.
      injection H as Hai Hport.
      exfalso. apply Hneq. exact (eq_sym Hai).
  - intros H.
    change ((if Nat.ltb i aa then (a1, i + 1) else (a2, i - aa + 1)) = (a2, 0)) in H.
    destruct (Nat.ltb i aa) eqn:Hi.
    + change ((a1, i + 1) = (a2, 0)) in H.
      injection H as Hai Hport.
      exfalso. apply Hneq. exact Hai.
    + change ((a2, i - aa + 1) = (a2, 0)) in H.
      injection H as Hip. lia.
Qed.


(** The raw splice of a well-formed net at an active pair, using a rule whose
    RHS is well-formed and whose interface matches the RHS, is well-formed.
    This is the central correctness lemma of [raw_splice]: [step_pres_wf]
    invokes it with the system-validity premises supplying the RHS premises.

    The four fields are proved by origin: every agent or link of the splice is
    either *kept* from [N] (or *rewired*, in the case of links) or *freshened*
    from the RHS. The freshening scheme ([fresh_id]) makes the freshened part
    disjoint from [N]'s, and the boundary convention makes the rewired
    endpoints land on freshened RHS free ports, which no link of the RHS uses. *)
(** A [Some] result of [bound_pos_of] is an in-range position. *)
Lemma bound_pos_of_Some_range (aa ab : nat) (a1 a2 : nat) (b : port_ref) (i : nat) :
  bound_pos_of aa ab a1 a2 b = Some i -> i < aa + ab.
Proof.
  intro H.
  destruct b as [x p].
  unfold bound_pos_of in H.
  destruct (Nat.eqb x a1) eqn:Hxa1.
  - (* x = a1: i = p - 1 with 1 <= p <= aa, so i < aa < aa + ab *)
    apply (proj1 (Nat.eqb_eq x a1)) in Hxa1. subst x.
    change ((if Nat.leb 1 p && Nat.leb p aa then Some (p - 1) else None) = Some i) in H.
    destruct (Nat.leb 1 p && Nat.leb p aa) eqn:Hrange.
    + apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p aa))) in Hrange.
      destruct Hrange as [Hlo Hhi].
      pose proof (proj1 (Nat.leb_le 1 p) Hlo) as H1le.
      pose proof (proj1 (Nat.leb_le p aa) Hhi) as Hple.
      injection H as Hip. subst i.
      lia.
    + inversion H.
  - (* x <> a1 *)
    destruct (Nat.eqb x a2) eqn:Hxa2.
    + (* x = a2: i = aa + (p - 1) with 1 <= p <= ab, so i < aa + ab *)
      apply (proj1 (Nat.eqb_eq x a2)) in Hxa2. subst x.
      change ((if Nat.leb 1 p && Nat.leb p ab then Some (aa + (p - 1)) else None) = Some i) in H.
      destruct (Nat.leb 1 p && Nat.leb p ab) eqn:Hrange.
      * apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p ab))) in Hrange.
        destruct Hrange as [Hlo Hhi].
        pose proof (proj1 (Nat.leb_le 1 p) Hlo) as H1le.
        pose proof (proj1 (Nat.leb_le p ab) Hhi) as Hple.
        injection H as Hip. subst i.
        lia.
      * inversion H.
    + (* x <> a2 *)
      inversion H.
Qed.

(** A boundary port is never a main port. *)
Lemma bound_port_not_main (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (b : port_ref)
      (Hb : is_bound_port aa ab a1 a2 b = true) :
  b <> (a1, 0) /\ b <> (a2, 0).
Proof.
  change (match bound_pos_of aa ab a1 a2 b with None => false | Some _ => true end = true) in Hb.
  destruct (bound_pos_of aa ab a1 a2 b) as [i|] eqn:Hbpo.
  - (* Some i: b is the image of an in-range position, hence not a main port *)
    assert (Hrange : i < aa + ab).
    { exact (bound_pos_of_Some_range aa ab a1 a2 b i Hbpo). }
    assert (Hbeq : b = bound_port_of_pos aa ab a1 a2 i).
    { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq b i Hrange Hbpo). }
    subst b.
    exact (bound_port_of_pos_not_main aa ab a1 a2 Hneq i).
  - (* None: Hb reduces to false = true *)
    discriminate Hb.
Qed.

(** If a link [li] of [N] is incident to [(a,p)] where [(a,p)] is not a boundary
    port and [p] is in range for agent [a] of [N], then [a] is neither [a1] nor
    [a2] (the active pair). The argument: if [a = a1], then [(a1,p)] not being a
    boundary port forces [p = 0] (since [p <= Ar alpha]); but then [li] is
    incident to the main port [(a1,0)], making it a main–main link whose other
    end is [(a2,0)]; yet [li] is also incident to a boundary port, which is
    neither [(a1,0)] nor [(a2,0)] — contradiction. *)
Lemma wire_endpoint_not_main (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
      (Hneq : a1 <> a2) (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (α β : A) (Hla1 : agent_label A N a1 = Some α) (Hla2 : agent_label A N a2 = Some β)
      (a p : nat) (b : port_ref) (li : port_ref * port_ref)
      (Hli : In li (nt_links N))
      (Hli_fl : link_end li (a, p))
      (Hli_b : link_end li b)
      (Hb_bound : is_bound_port (Ar α) (Ar β) a1 a2 b = true)
      (Hnbpi : is_bound_port (Ar α) (Ar β) a1 a2 (a, p) = false)
      (la : A) (Hla : agent_label A N a = Some la) (Hbnd : p <= Ar la) :
  a <> a1 /\ a <> a2.
Proof.
  set (aa := Ar α).
  set (ab := Ar β).
  change (is_bound_port aa ab a1 a2 (a, p) = false) in Hnbpi.
  change (is_bound_port aa ab a1 a2 b = true) in Hb_bound.
  split.
  - (* a <> a1 *)
    intros Ha1. subst a1.
    (* a = a1, so la = α and hence p <= Ar α = aa *)
    rewrite Hla1 in Hla.
    injection Hla as Hla_eq.
    rewrite <- Hla_eq in Hbnd.
    (* Hnbpi : is_bound_port aa ab a a2 (a, p) = false *)
    (* Unfold to get: NOT (1 <= p <= aa) *)
    unfold is_bound_port, bound_pos_of in Hnbpi.
    assert (Heq : Nat.eqb a a = true).
    { exact (proj2 (Nat.eqb_eq a a) eq_refl). }
    rewrite Heq in Hnbpi.
    change (match if Nat.leb 1 p && Nat.leb p aa then Some (p - 1) else None
           with | None => false | Some _ => true end = false) in Hnbpi.
    destruct (Nat.leb 1 p && Nat.leb p aa) eqn:Hleb.
    + simpl in Hnbpi. inversion Hnbpi.
    + (* NOT (1 <= p <= aa), so p = 0 or p > aa *)
      apply (proj1 (andb_false_iff (Nat.leb 1 p) (Nat.leb p aa))) in Hleb.
      destruct Hleb as [Hl1 | Hl2].
      * (* (1 <=? p) = false, so p = 0 *)
        assert (Hnot : ~(1 <= p)).
        { intros Hle.
          pose proof (proj2 (Nat.leb_le 1 p) Hle) as Hleb_t.
          rewrite Hleb_t in Hl1.
          discriminate Hl1. }
        assert (Hp0 : p = 0).
        { lia. }
        subst p.
        (* (a, 0) is a main port; li incident to it => li is main-main *)
        assert (Hm : (a, 0) = (a, 0) \/ (a, 0) = (a2, 0)).
        { left. reflexivity. }
        set (Hmml := main_port_only_main_link A Ar N a a2 Hwf Hap li Hli (a, 0) Hm Hli_fl).
        pose proof (main_main_link_ends a a2 li Hmml) as Hmme.
        destruct Hmme as [Hmme1 Hmme2].
        pose proof (proj1 (bound_port_not_main aa ab a a2 Hneq b Hb_bound)) as Hbi_neq1.
        pose proof (proj2 (bound_port_not_main aa ab a a2 Hneq b Hb_bound)) as Hbi_neq2.
        change (link_end li (a, 0)) in Hmme1.
        change (link_end li (a2, 0)) in Hmme2.
        destruct Hli_b as [Hbi_f | Hbi_s];
        [ (* bi = fst li *)
          destruct Hmme1 as [Hm1f | Hm1s];
          [ (* fst li = (a,0) *)
            apply Hbi_neq1; rewrite Hm1f in Hbi_f; exact (eq_sym Hbi_f)
          | (* snd li = (a,0) *)
            destruct Hmme2 as [Hm2f | Hm2s];
            [ (* fst li = (a2,0) *)
              exfalso; apply Hbi_neq2;
              rewrite Hm2f in Hbi_f; exact (eq_sym Hbi_f)
            | (* snd li = (a2,0) *)
              exfalso;
              rewrite Hm1s in Hm2s;
              injection Hm2s as Ha;
              apply Hneq; exact Ha ] ]
        | (* bi = snd li *)
          destruct Hmme1 as [Hm1f | Hm1s];
          [ (* fst li = (a,0) *)
            destruct Hmme2 as [Hm2f | Hm2s];
            [ (* fst li = (a2,0) *)
              exfalso;
              rewrite Hm1f in Hm2f;
              injection Hm2f as Ha;
              apply Hneq; exact Ha
            | (* snd li = (a2,0) *)
              apply Hbi_neq2;
              rewrite Hm2s in Hbi_s; exact (eq_sym Hbi_s) ]
          | (* snd li = (a,0) *)
            apply Hbi_neq1;
            rewrite Hm1s in Hbi_s; exact (eq_sym Hbi_s) ] ].
      * (* (p <=? aa) = false, so p > aa; contradicts Hbnd : p <= aa *)
        pose proof (proj2 (Nat.leb_le p aa) Hbnd) as Hleb_t.
        rewrite Hleb_t in Hl2.
        discriminate Hl2.
  - (* a <> a2 *)
    intros Ha2. subst a2.
    (* a = a2, so la = β and hence p <= Ar β = ab *)
    rewrite Hla2 in Hla.
    injection Hla as Hla_eq.
    rewrite <- Hla_eq in Hbnd.
    (* Hnbpi : is_bound_port aa ab a1 a (a, p) = false *)
    unfold is_bound_port, bound_pos_of in Hnbpi.
    assert (Hneq1 : Nat.eqb a a1 = false).
    { apply (not_true_is_false (Nat.eqb a a1)).
      intros H. apply (proj1 (Nat.eqb_eq a a1)) in H.
      apply Hneq. symmetry. exact H. }
    rewrite Hneq1 in Hnbpi.
    assert (Heq2 : Nat.eqb a a = true).
    { exact (proj2 (Nat.eqb_eq a a) eq_refl). }
    rewrite Heq2 in Hnbpi.
    change (match if Nat.leb 1 p && Nat.leb p ab then Some (aa + (p - 1)) else None
           with | None => false | Some _ => true end = false) in Hnbpi.
    destruct (Nat.leb 1 p && Nat.leb p ab) eqn:Hleb.
    + simpl in Hnbpi. inversion Hnbpi.
    + apply (proj1 (andb_false_iff (Nat.leb 1 p) (Nat.leb p ab))) in Hleb.
      destruct Hleb as [Hl1 | Hl2].
      * (* p = 0 *)
        assert (Hnot : ~(1 <= p)).
        { intros Hle.
          pose proof (proj2 (Nat.leb_le 1 p) Hle) as Hleb_t.
          rewrite Hleb_t in Hl1.
          discriminate Hl1. }
        assert (Hp0 : p = 0).
        { lia. }
        subst p.
        assert (Hm : (a, 0) = (a1, 0) \/ (a, 0) = (a, 0)).
        { right. reflexivity. }
        set (Hmml := main_port_only_main_link A Ar N a1 a Hwf Hap li Hli (a, 0) Hm Hli_fl).
        pose proof (main_main_link_ends a1 a li Hmml) as Hmme.
        destruct Hmme as [Hmme1 Hmme2].
        pose proof (proj1 (bound_port_not_main aa ab a1 a Hneq b Hb_bound)) as Hbi_neq1.
        pose proof (proj2 (bound_port_not_main aa ab a1 a Hneq b Hb_bound)) as Hbi_neq2.
        change (link_end li (a1, 0)) in Hmme1.
        change (link_end li (a, 0)) in Hmme2.
        destruct Hli_b as [Hbi_f | Hbi_s];
        [ (* bi = fst li *)
          destruct Hmme2 as [Hm2f | Hm2s];
          [ (* fst li = (a,0) *)
            apply Hbi_neq2;
            rewrite Hm2f in Hbi_f;
            exact (eq_sym Hbi_f)
          | (* snd li = (a,0) *)
            destruct Hmme1 as [Hm1f | Hm1s];
            [ (* fst li = (a1,0) *)
              exfalso; apply Hbi_neq1;
              rewrite Hm1f in Hbi_f;
              exact (eq_sym Hbi_f)
            | (* snd li = (a1,0) *)
              exfalso;
              rewrite Hm2s in Hm1s;
              injection Hm1s as Ha;
              apply Hneq;
              exact (eq_sym Ha) ] ]
        | (* bi = snd li *)
          destruct Hmme1 as [Hm1f | Hm1s];
          [ (* fst li = (a1,0) *)
            destruct Hmme2 as [Hm2f | Hm2s];
            [ (* fst li = (a,0) *)
              exfalso;
              rewrite Hm1f in Hm2f;
              injection Hm2f as Ha;
              apply Hneq;
              exact Ha
            | (* snd li = (a,0) *)
              apply Hbi_neq2;
              rewrite Hm2s in Hbi_s;
              exact (eq_sym Hbi_s) ]
          | (* snd li = (a1,0) *)
            apply Hbi_neq1;
            rewrite Hm1s in Hbi_s;
            exact (eq_sym Hbi_s) ] ].
      * (* p > ab; contradicts Hbnd : p <= ab *)
        pose proof (proj2 (Nat.leb_le p ab) Hbnd) as Hleb_t.
        rewrite Hleb_t in Hl2.
        discriminate Hl2.
Qed.

(**************************************************************************)
(** ** Wire-link endpoint separation *)

(** The lemmas in this section separate the endpoints of materialized wire
    links from the endpoints of the other two components of [splice_links]
    (the rewired kept links and the freshened RHS links) and from each other.
    Together with the kept/fresh cases (discharged by [rewire_endpoint_inj]
    and friends) they cover the [wf_ports] and [wf_ends] obligations of
    [raw_splice_wf] for the wire component. *)

(** [bound_pos_of] and [bound_port_of_pos] are inverses on in-range positions. *)
Lemma bound_pos_of_bound_port_of_pos (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (i : nat)
      (Hrange : i < aa + ab) :
  bound_pos_of aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 i) = Some i.
Proof.
  unfold bound_port_of_pos.
  destruct (Nat.ltb i aa) eqn:Hi.
  - (* i < aa: bound port is (a1, i + 1) *)
    change (bound_pos_of aa ab a1 a2 (a1, i + 1) = Some i).
    assert (Hlt : i < aa).
    { apply (proj1 (Nat.ltb_lt i aa)) in Hi. exact Hi. }
    unfold bound_pos_of.
    change ((if Nat.eqb a1 a1 then
              (if Nat.leb 1 (i + 1) && Nat.leb (i + 1) aa then Some ((i + 1) - 1) else None)
             else
              (if Nat.eqb a1 a2 then
                (if Nat.leb 1 (i + 1) && Nat.leb (i + 1) ab then Some (aa + ((i + 1) - 1)) else None)
               else None))
            = Some i).
    destruct (Nat.eqb a1 a1) eqn:Hb1.
    + (* true *)
      destruct (Nat.leb 1 (i + 1) && Nat.leb (i + 1) aa) eqn:Hb2.
      ** (* true *)
        f_equal.
        lia.
      ** (* false: but the condition holds *)
        exfalso.
        assert (Htrue : (1 <=? i + 1) && (i + 1 <=? aa) = true).
        { apply (proj2 (andb_true_iff (1 <=? i + 1) (i + 1 <=? aa))). split.
          * apply (proj2 (Nat.leb_le 1 (i + 1))). lia.
          * apply (proj2 (Nat.leb_le (i + 1) aa)). lia. }
        rewrite Htrue in Hb2.
        discriminate Hb2.
    + (* false: but a1 = a1 *)
      exfalso.
      assert (Htrue : (a1 =? a1) = true).
      { exact (proj2 (Nat.eqb_eq a1 a1) eq_refl). }
      rewrite Htrue in Hb1.
      discriminate Hb1.
  - (* i >= aa: bound port is (a2, i - aa + 1) *)
    change (bound_pos_of aa ab a1 a2 (a2, i - aa + 1) = Some i).
    assert (Hige : aa <= i).
    { apply Nat.nlt_ge.
      intros Hlt.
      pose proof (proj2 (Nat.ltb_lt i aa) Hlt) as Hltb.
      rewrite Hltb in Hi.
      discriminate Hi. }
    unfold bound_pos_of.
    change ((if Nat.eqb a2 a1 then
              (if Nat.leb 1 (i - aa + 1) && Nat.leb (i - aa + 1) aa then Some ((i - aa + 1) - 1) else None)
             else
              (if Nat.eqb a2 a2 then
                (if Nat.leb 1 (i - aa + 1) && Nat.leb (i - aa + 1) ab then Some (aa + ((i - aa + 1) - 1)) else None)
               else None))
            = Some i).
    destruct (Nat.eqb a2 a1) eqn:Hb1.
    + (* true: but a2 <> a1 *)
      exfalso.
      apply Hneq.
      apply (proj1 (Nat.eqb_eq a2 a1)) in Hb1.
      exact (eq_sym Hb1).
    + (* false *)
      destruct (Nat.eqb a2 a2) eqn:Hb2.
      ** (* true *)
        destruct (Nat.leb 1 (i - aa + 1) && Nat.leb (i - aa + 1) ab) eqn:Hb3.
        *** (* true *)
          simpl.
          f_equal.
          lia.
        *** (* false: but the condition holds *)
          exfalso.
          assert (Htrue : (1 <=? i - aa + 1) && (i - aa + 1 <=? ab) = true).
          { apply (proj2 (andb_true_iff (1 <=? i - aa + 1) (i - aa + 1 <=? ab))). split.
            * apply (proj2 (Nat.leb_le 1 (i - aa + 1))). lia.
            * apply (proj2 (Nat.leb_le (i - aa + 1) ab)). lia. }
          rewrite Htrue in Hb3.
          discriminate Hb3.
      ** (* false: but a2 = a2 *)
        exfalso.
        assert (Htrue : (a2 =? a2) = true).
        { exact (proj2 (Nat.eqb_eq a2 a2) eq_refl). }
        rewrite Htrue in Hb2.
        discriminate Hb2.
Qed.

(** The boundary positions carried by a single [connection] (the per-connection
    segment that [bound_flat] flattens). *)
Definition bound_seg (A : Type) (c : connection A) : list nat :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpBound i1, EpBound i2 => i1 :: i2 :: nil
      | EpBound i1, EpAgent _ => i1 :: nil
      | EpAgent _, EpBound i2 => i2 :: nil
      | _, _ => nil
      end
  end.

(** [bound_flat] is the flattening of [bound_seg] over the connection list. *)
Lemma bound_flat_unfold_seg (A : Type) (conn : list (connection A)) :
  bound_flat A conn = flat_map (bound_seg A) conn.
Proof.
  unfold bound_flat.
  change (flat_map (fun c : connection A =>
    match c with
    | (e1, e2) =>
        match e1, e2 with
        | EpBound i1, EpBound i2 => i1 :: i2 :: nil
        | EpBound i1, EpAgent _ => i1 :: nil
        | EpAgent _, EpBound i2 => i2 :: nil
        | _, _ => nil
        end
    end) conn
    = flat_map (bound_seg A) conn).
  reflexivity.
Qed.

(** A boundary position carried by a connection occurs in its [bound_seg]. *)
Lemma conn_contains_bound_In_seg (A : Type) (c : connection A) (i : nat)
      (Hcb : conn_contains_bound A c i = true) :
  In i (bound_seg A c).
Proof.
  unfold conn_contains_bound, bound_seg.
  destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
    simpl in Hcb; try discriminate Hcb.
  - (* (EpBound i1, EpBound i2) *)
    apply (proj1 (orb_true_iff (Nat.eqb i1 i) (Nat.eqb i2 i))) in Hcb.
    destruct Hcb as [Hcb|Hcb].
    + apply (proj1 (Nat.eqb_eq i1 i)) in Hcb. subst i1.
      left. reflexivity.
    + apply (proj1 (Nat.eqb_eq i2 i)) in Hcb. subst i2.
      right. left. reflexivity.
  - (* (EpBound i1, EpAgent _) *)
    apply (proj1 (Nat.eqb_eq i1 i)) in Hcb. subst i1.
    left. reflexivity.
  - (* (EpAgent _, EpBound i2) *)
    apply (proj1 (Nat.eqb_eq i2 i)) in Hcb. subst i2.
    left. reflexivity.
Qed.

(** A boundary position carried by a connection in [conn] occurs in
    [bound_flat conn]. *)
Lemma conn_contains_bound_In_flat (A : Type) (conn : list (connection A)) (c : connection A) (i : nat)
      (Hc : In c conn) (Hcb : conn_contains_bound A c i = true) :
  In i (bound_flat A conn).
Proof.
  rewrite (bound_flat_unfold_seg A conn).
  apply (In_seg_flat_map _ _ (bound_seg A) conn c i Hc).
  exact (conn_contains_bound_In_seg A c i Hcb).
Qed.

(** A boundary position carried by a connection in a valid connection list is
    in range: [i < Ar (fst lhs) + Ar (snd lhs)]. *)
Lemma conn_pos_in_range (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn)
      (c : connection A) (Hc : In c conn) (i : nat)
      (Hcb : conn_contains_bound A c i = true) :
  i < Ar (fst lhs) + Ar (snd lhs).
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  assert (Hinf : In i (bound_flat A conn)).
  { exact (conn_contains_bound_In_flat A conn c i Hc Hcb). }
  assert (Hperm : Permutation (bound_flat A conn) (seq 0 n)).
  { exact (conn_valid_bound A Ar lhs rhs conn H). }
  assert (Hin : In i (seq 0 n)).
  { apply (Permutation_in i Hperm). exact Hinf. }
  apply (proj1 (in_seq n 0 i)) in Hin.
  lia.
Qed.

(** The boundary port at an in-range position is a boundary port. *)
Lemma bound_port_is_bound_port (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (i : nat)
      (Hrange : i < aa + ab) :
  is_bound_port aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 i) = true.
Proof.
  unfold is_bound_port.
  rewrite (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq i Hrange).
  simpl.
  reflexivity.
Qed.

(** A wire connection [c] with positions [(i, j)] carries both [i] and [j]. *)
Lemma wire_positions_contains (A : Type) (c : connection A) (i j : nat)
      (Hwp : wire_positions A c = Some (i, j)) :
  conn_contains_bound A c i = true /\ conn_contains_bound A c j = true.
Proof.
  unfold wire_positions in Hwp.
  destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
    simpl in Hwp; try discriminate Hwp.
  - (* (EpBound i1, EpBound i2) *)
    injection Hwp as Hi1 Hj1. subst i1 i2.
    split.
    + unfold conn_contains_bound. simpl.
      assert (Heq : Nat.eqb i i = true).
      { exact (proj2 (Nat.eqb_eq i i) eq_refl). }
      rewrite Heq. simpl. reflexivity.
    + unfold conn_contains_bound. simpl.
      assert (Heq : Nat.eqb j j = true).
      { exact (proj2 (Nat.eqb_eq j j) eq_refl). }
      rewrite Heq.
      rewrite orb_true_r.
      reflexivity.
Qed.

(** The wire partner of a boundary port is itself a boundary port: under
    [conn_valid] the wire's positions are in range, so both ends are images of
    [bound_port_of_pos]. *)
Lemma wire_partner_Some_is_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (e fp : port_ref) :
  wire_partner_of A Ar a1 a2 r e = Some fp ->
  is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 fp = true.
Proof.
  intro H.
  unfold wire_partner_of in H.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|] eqn:Hbpe.
  (* main flow: e is a boundary port at position i *)
  destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
  (* main flow: c carries position i *)
  destruct (wire_positions A c) as [[j k]|] eqn:Hwp.
  (* main flow: c is the wire (j, k) *)
  simpl in H.
  destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:Heq.
  { (* fp = bound_port_of_pos ... k *)
    change (Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k) = Some fp) in H.
    injection H as Hfp. subst fp.
    assert (Hc_in : In c (ru_conn r)).
    { unfold conn_of_bound in Hcob. apply (proj1 (find_some _ _ Hcob)). }
    assert (Hck : conn_contains_bound A c k = true).
    { exact (proj2 (wire_positions_contains A c j k Hwp)). }
    assert (Hrange_k : k < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
    { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in k Hck). }
    exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq k Hrange_k). }
  { (* fp = bound_port_of_pos ... j *)
    change (Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = Some fp) in H.
    injection H as Hfp. subst fp.
    assert (Hc_in : In c (ru_conn r)).
    { unfold conn_of_bound in Hcob. apply (proj1 (find_some _ _ Hcob)). }
    assert (Hcj : conn_contains_bound A c j = true).
    { exact (proj1 (wire_positions_contains A c j k Hwp)). }
    assert (Hrange_j : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
    { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in j Hcj). }
    exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq j Hrange_j). }
  (* c is not a wire *)
  change (None = Some fp) in H. discriminate H.
  (* no connection carries position i *)
  change (None = Some fp) in H. discriminate H.
  (* e is not a boundary port *)
  change (None = Some fp) in H. discriminate H.
Qed.

(** A [Some] result of [resolve_wire_endpoint] from a boundary port [b] is the
    far end of the **last** link of the resolution chain: there is a link of
    [N] joining [e] to a boundary port. *)
Lemma resolve_wire_endpoint_Some_incident_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) :
  forall b e : port_ref,
  is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 b = true ->
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some e ->
  exists li bp, In li (nt_links N) /\ link_end li e /\ link_end li bp
               /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 bp = true.
Proof.
  induction n as [|n' IHn'].
  - intros b e Hb H. inversion H.
  - intros b e Hb H.
    simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port: recurse on the wire partner *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        -- (* fp exists: H reduces to the recursive call *)
           assert (Hfp_bound : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 fp = true).
           { exact (wire_partner_Some_is_bound A Ar a1 a2 r Hneq Hconn f fp Hwp). }
           apply (IHn' fp e Hfp_bound) in H.
           exact H.
        -- (* fp is None: H is None = Some e, contradiction *)
           inversion H.
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
        destruct Hfe as [li [Hli [Hli_b Hli_f]]].
        exists li, b. split. { exact Hli. }
        split. { exact Hli_f. }
        split. { exact Hli_b. }
        exact Hb.
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

(** A hand-off-aware wire endpoint is a well-formed port of the splice: its
    agent is present in the splice and its port number is in range. In the
    plain case the endpoint is a link end of [N] (kept, label preserved); in
    the hand-off case it is a freshened RHS port (label from the RHS). *)
Lemma wire_endpoint_ho_wf (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hap : is_active_pair A Ar N a1 a2)
      (α β : A) (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (bpos e : port_ref)
      (Hfe : resolve_wire_endpoint_ho A Ar N a1 a2 r
              (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bpos = Some e)
      (Hbpos : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 bpos = true) :
  has_agent A (raw_splice A Ar N a1 a2 r) (fst e)
  /\ (forall la, agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = Some la
        -> snd e <= Ar la).
Proof.
  set (n := Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  pose proof (resolve_ho_split A Ar N a1 a2 r n bpos e Hfe) as Hsplit.
  destruct Hsplit as [Hplain | Hfresh].
  - (* plain: e is a link end of N *)
    pose proof (resolve_wire_endpoint_Some_incident_bound A Ar N a1 a2 r Hneq Hconn
               n bpos e Hbpos Hplain) as Hli_ex.
    destruct Hli_ex as [li [bp [Hli_in [Hli_e [Hli_bp Hli_bp_bound]]]]].
    pose proof (link_end_agent_present A Ar N Hwf li Hli_in e Hli_e) as Hhas.
    destruct (agent_label A N (fst e)) as [la|] eqn:Hal.
    { (* la = the label of (fst e) in N *)
      assert (Hbnd : snd e <= Ar la).
      { destruct li as [[x u] [y v]].
        pose proof (wf_links Hwf x y u v Hli_in) as [Hwa [Hwb Hbnd']].
        destruct e as [ea ep].
        destruct Hli_e as [Hel1 | Hel2].
        - (* e = (x,u) *)
          injection Hel1 as Hea Hep. subst ea ep.
          destruct (agent_label A N y) as [ly|] eqn:Hal_y.
          * exact (proj1 (Hbnd' la ly Hal eq_refl)).
          * exfalso. apply Hwb. exact Hal_y.
        - (* e = (y,v) *)
          injection Hel2 as Hea Hep. subst ea ep.
          destruct (agent_label A N x) as [lx|] eqn:Hal_x.
          * exact (proj2 (Hbnd' lx la eq_refl Hal)).
          * exfalso. apply Hwa. exact Hal_x. }
      assert (Hlhs1 : fst (ru_lhs r) = α).
      { rewrite Hlhs. reflexivity. }
      assert (Hlhs2 : snd (ru_lhs r) = β).
      { rewrite Hlhs. reflexivity. }
      rewrite Hlhs1, Hlhs2 in Hli_bp_bound.
      assert (Henot : is_bound_port (Ar α) (Ar β) a1 a2 e = false).
      { assert (Hha : has_agent A N a1).
        { unfold has_agent. rewrite Hla. discriminate. }
        assert (Hhb : has_agent A N a2).
        { unfold has_agent. rewrite Hlb. discriminate. }
        pose proof (resolve_wire_endpoint_ho_Some_not_bound A Ar N a1 a2 r n Hha Hhb
                   bpos e Hfe) as Henot'.
        rewrite Hlhs1, Hlhs2 in Henot'.
        exact Henot'. }
      assert (He : e = (fst e, snd e)).
      { destruct e; reflexivity. }
      rewrite He in Hli_e, Henot.
      pose proof (wire_endpoint_not_main A Ar N a1 a2 Hneq Hwf Hap α β Hla Hlb
                 (fst e) (snd e) bp li Hli_in Hli_e Hli_bp Hli_bp_bound Henot la Hal Hbnd) as Han.
      destruct Han as [Hna1 Hna2].
      split.
      { (* has_agent in the splice *)
        unfold has_agent.
        intro Hnone.
        change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = None) in Hnone.
        rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf (fst e) la Hna1 Hna2 Hal) in Hnone.
        rewrite <- Hal in Hnone.
        exfalso. apply Hhas. exact Hnone. }
      { (* port bound *)
        intros la' Hal'.
        change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = Some la') in Hal'.
        rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf (fst e) la Hna1 Hna2 Hal) in Hal'.
        injection Hal' as Hal'1. subst la'.
        exact Hbnd. } }
    { (* (fst e) not an agent of N: contradicts Hhas *)
      exfalso. apply Hhas. exact Hal. }
  - (* hand-off: e = freshen_pr A N pr for a hand-off port pr of r *)
    destruct Hfresh as [pr [Hhc Heq]].
    destruct Hhc as [c [Hcin Hhop]].
    assert (Hfa : fst e = fresh_id A N (fst pr)).
    { rewrite Heq. unfold freshen_pr. simpl. reflexivity. }
    assert (Hsa : snd e = snd pr).
    { rewrite Heq. unfold freshen_pr. simpl. reflexivity. }
    assert (Hpr_af : In pr (agent_flat A (ru_conn r))).
    { exact (handoff_port_in_agent_flat A (ru_conn r) c pr Hcin Hhop). }
    assert (Hpr_if : In pr (interface A Ar (ru_rhs r))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)).
      exact Hpr_af. }
    pose proof (interface_free A Ar (ru_rhs r) Hrhs pr Hpr_if) as Hfree.
    destruct Hfree as [la [Hal_rhs [Hbnd_rhs _]]].
    assert (Hx : In (fst pr, la) (nt_agents (ru_rhs r))).
    { apply (agent_label_Some_In A (ru_rhs r) (fst pr) la).
      simpl in Hal_rhs. exact Hal_rhs. }
    split.
    { (* has_agent in the splice *)
      unfold has_agent.
      intro Hnone.
      change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = None) in Hnone.
      rewrite Hfa in Hnone.
      rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs (fst pr) la Hx) in Hnone.
      discriminate Hnone. }
    { (* port bound *)
      intros la' Hal'.
      change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = Some la') in Hal'.
      rewrite Hfa in Hal'.
      rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs (fst pr) la Hx) in Hal'.
      injection Hal' as Hal'1. subst la'.
      rewrite Hsa.
      simpl in Hbnd_rhs.
      exact Hbnd_rhs. }
Qed.


(** The boundary port at a wire position [i] of a wire connection [c] in
    [ru_conn r] is a wire-boundary port. *)
Lemma wire_bound_port_is_wire_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (i : nat) (Hcb : conn_contains_bound A c i = true)
      (Hwire : is_wire_conn A c = true) :
  is_wire_bound_pos A Ar a1 a2 r
    (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = true.
Proof.
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin i Hcb). }
  assert (Hbi : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = Some i).
  { exact (bound_pos_of_bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq i Hrange). }
  unfold is_wire_bound_pos.
  rewrite Hbi.
  assert (Hfind : exists c', conn_of_bound A (ru_conn r) i = Some c').
  { apply (find_Some _ (fun c => conn_contains_bound A c i) (ru_conn r)).
    exists c. split; assumption. }
  destruct Hfind as [c' Hc'].
  rewrite Hc'.
  assert (Hc'cont : conn_contains_bound A c' i = true).
  { exact (proj2 (find_some (fun c => conn_contains_bound A c i) (ru_conn r) Hc')). }
  assert (Hc'in : In c' (ru_conn r)).
  { exact (proj1 (find_some (fun c => conn_contains_bound A c i) (ru_conn r) Hc')). }
  assert (Hsame : c' = c).
  {
    destruct (classic (c' = c)) as [Hsame|Hcontra].
    - exact Hsame.
    - set (Hnd := conn_valid_bound_nodup A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn).
      rewrite (bound_flat_unfold_seg A (ru_conn r)) in Hnd.
      exfalso.
      apply (flat_map_nodup_disjoint_segments _ _ (bound_seg A) (ru_conn r) c' c i Hnd
             Hc'in Hcin Hcontra
             (conn_contains_bound_In_seg A c' i Hc'cont)
             (conn_contains_bound_In_seg A c i Hcb)).
  }
  subst c'.
  exact Hwire.
Qed.


(** An endpoint [e] of a materialized wire link [l] is carried by some link of
    [N]. The link [l = (qi, qj)] is oriented by boundary position ([qi] resolves
    position [i], [qj] resolves position [j]), so [e] is one of the two far
    endpoints; the witness link is the one incident to the corresponding
    boundary position. *)
Lemma wire_end_in_N (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (c : connection A)
      (l : port_ref * port_ref)
      (Hl : wire_link A Ar N a1 a2 r c = Some l)
      (e : port_ref) (He : link_end l e) :
  (exists li, In li (nt_links N) /\ link_end li e)
  \/ is_fresh_handoff_target A Ar N r e.
Proof.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i Hj].
  destruct Hj as [j Hj2].
  destruct Hj2 as [qi Hj3].
  destruct Hj3 as [qj Hrest].
  destruct Hrest as [Hwp Hrest2].
  destruct Hrest2 as [Hfe1 Hrest3].
  destruct Hrest3 as [Hfe2 Hlmk].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  (* [e] is an end of [l = mk_link qi qj], hence [e = qi] or [e = qj]. *)
  assert (Heq : e = qi \/ e = qj).
  { apply mk_link_end_cases. rewrite Hlmk in He. exact He. }
  destruct Heq as [Heq|Heq].
  - (* e = qi *)
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bi qi) in Hfe1.
    destruct Hfe1 as [Hfe1'|Hho].
    + apply (resolve_wire_endpoint_Some_in_N A Ar N a1 a2 r (aa + ab) bi qi) in Hfe1'.
      destruct Hfe1' as [li [Hli Hli_e]].
      left.
      exists li.
      split.
      { exact Hli. }
      { rewrite Heq. exact Hli_e. }
    + right. rewrite Heq. exact Hho.
  - (* e = qj *)
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bj qj) in Hfe2.
    destruct Hfe2 as [Hfe2'|Hho].
    + apply (resolve_wire_endpoint_Some_in_N A Ar N a1 a2 r (aa + ab) bj qj) in Hfe2'.
      destruct Hfe2' as [lj [Hlj Hlj_e]].
      left.
      exists lj.
      split.
      { exact Hlj. }
      { rewrite Heq. exact Hlj_e. }
    + right. rewrite Heq. exact Hho.
Qed.



(** An endpoint of a link with two known distinct ends is one of those ends. *)
Lemma link_end_is_one_of_two (A : Type) (l : port_ref * port_ref) (e1 e2 e : port_ref)
      (He1 : link_end l e1) (He2 : link_end l e2) (He12 : e1 <> e2)
      (He : link_end l e) : e = e1 \/ e = e2.
Proof.
  destruct l as [[x u] [y v]].
  simpl in He1, He2, He.
  (* He1 : (x,u) = e1 \/ (y,v) = e1; He2 : (x,u) = e2 \/ (y,v) = e2; He : (x,u) = e \/ (y,v) = e *)
  destruct He as [Hef|Hes].
  - (* e = (x, u) *)
    subst e.
    destruct He1 as [He1f|He1s].
    + (* e1 = (x, u) = e *)
      left. exact He1f.
    + (* e1 = (y, v) *)
      right.
      destruct He2 as [He2f|He2s].
      * exact He2f.
      * exfalso. apply He12.
        subst e1. exact He2s.
  - (* e = (y, v) *)
    subst e.
    destruct He1 as [He1f|He1s].
    + (* e1 = (x, u) *)
      right.
      destruct He2 as [He2f|He2s].
      * exfalso. apply He12.
        subst e2. exact (eq_sym He1f).
      * exact He2s.
    + (* e1 = (y, v) = e *)
      left. exact He1s.
Qed.



(** A hand-off port of [r] is a RHS free port (by [conn_valid_agent] and
    [handoff_port_in_agent_flat]), hence it is not an endpoint of any RHS link
    of [r] (a free port is unused). This is the fact that keeps the freshened
    hand-off targets produced by [wire_link] disjoint from the freshened RHS
    ports. *)
Lemma handoff_port_not_rhs_link_end (A : Type) (Ar : A -> nat) (r : Rule A)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (pr : port_ref)
      (Hhp : exists c, In c (ru_conn r) /\ handoff_port A c = Some pr)
      (l2r : port_ref * port_ref) (Hl2r : In l2r (nt_links (ru_rhs r))) :
  ~ link_end l2r pr.
Proof.
  intro Hle.
  destruct Hhp as [c [Hcin Hhp']].
  assert (Hflat : In pr (agent_flat A (ru_conn r))).
  { exact (handoff_port_in_agent_flat A (ru_conn r) c pr Hcin Hhp'). }
  assert (Hiface : In pr (interface A Ar (ru_rhs r))).
  { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)).
    exact Hflat. }
  assert (Hfree : is_free A Ar (ru_rhs r) pr).
  { exact (interface_free A Ar (ru_rhs r) Hrhs pr Hiface). }
  destruct Hfree as [la [Hlab [Hport Hnotused]]].
  assert (Hused : port_used A (ru_rhs r) pr).
  { exists l2r. split. { exact Hl2r. } { exact Hle. } }
  exact (Hnotused Hused).
Qed.

(** An endpoint of a materialized wire link cannot be a freshened RHS port:
    the wire endpoint either sits on an agent of [N] (a freshened port sits on
    a fresh id absent from [N]), or it is a freshened hand-off target (a hand-off
    port is a RHS free port, hence not an endpoint of any RHS link). *)
Lemma wire_end_not_fresh (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A)
      (l1 : port_ref * port_ref) (Hl1 : wire_link A Ar N a1 a2 r c = Some l1)
      (pr : port_ref) (Hend : link_end l1 pr)
      (l2r : port_ref * port_ref) (Hl2r : In l2r (nt_links (ru_rhs r))) :
  ~ link_end (freshen_pr A N (fst l2r), freshen_pr A N (snd l2r)) pr.
Proof.
  intro H.
  simpl in Hend.
  destruct Hend as [Hend|Hend].
  - (* pr = fst l1 = (a, p) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hap : link_end ((a, p), (b, q)) (a, p)).
    { unfold link_end. left. reflexivity. }
    simpl in H.
    destruct H as [H|H].
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
      destruct Hli_c as [Hli_c|Hho].
      * destruct Hli_c as [li [Hli Hli_fl]].
        assert (Hhasa : has_agent A N a).
        { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
        exact (freshen_pr_not_agent_of_N A N (fst l2r) a p H Hhasa).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. left. reflexivity.
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
      destruct Hli_c as [Hli_c|Hho].
      * destruct Hli_c as [li [Hli Hli_fl]].
        assert (Hhasa : has_agent A N a).
        { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
        exact (freshen_pr_not_agent_of_N A N (snd l2r) a p H Hhasa).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. right. reflexivity.
  - (* pr = snd l1 = (b, q) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hbq : link_end ((a, p), (b, q)) (b, q)).
    { unfold link_end. right. reflexivity. }
    simpl in H.
    destruct H as [H|H].
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
      destruct Hlj_c as [Hlj_c|Hho].
      * destruct Hlj_c as [lj [Hlj Hlj_fl]].
        assert (Hhasb : has_agent A N b).
        { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
        exact (freshen_pr_not_agent_of_N A N (fst l2r) b q H Hhasb).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. left. reflexivity.
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
      destruct Hlj_c as [Hlj_c|Hho].
      * destruct Hlj_c as [lj [Hlj Hlj_fl]].
        assert (Hhasb : has_agent A N b).
        { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
        exact (freshen_pr_not_agent_of_N A N (snd l2r) b q H Hhasb).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. right. reflexivity.
Qed.


(** Private occurrence counter for the boundary-coverage argument below
    (the stdlib [count_occ] variants are section-bound; this one is
    self-contained). *)
Local Fixpoint occ_count (l : list nat) (x : nat) : nat :=
  match l with
  | nil => 0
  | h :: t => if Nat.eqb h x then S (occ_count t x) else occ_count t x
  end.

Lemma eqb_false_is_ne (n m : nat) (H : Nat.eqb n m = false) : n <> m.
Proof.
  intro Hnm.
  assert (Ht : Nat.eqb n m = true).
  { apply (proj2 (Nat.eqb_eq n m)). exact Hnm. }
  rewrite Ht in H.
  discriminate H.
Qed.

Lemma in_inv_cons {A : Type} (x a : A) (l : list A) :
  In x (a :: l) -> x = a \/ In x l.
Proof.
  intros H.
  destruct H as [H|H].
  - left. symmetry. exact H.
  - right. exact H.
Qed.

Lemma occ_count_app (l1 l2 : list nat) (x : nat) :
  occ_count (l1 ++ l2) x = occ_count l1 x + occ_count l2 x.
Proof.
  induction l1 as [|h l1' IH]; simpl.
  - reflexivity.
  - destruct (Nat.eqb h x) eqn:Heq.
    + apply (proj1 (Nat.eqb_eq h x)) in Heq. subst h.
      rewrite IH.
      lia.
    + apply (eqb_false_is_ne h x) in Heq.
      exact IH.
Qed.

Lemma occ_count_flat_map (A : Type) (f : A -> list nat) (l : list A) (x : nat) :
  occ_count (flat_map f l) x = fold_right (fun a acc => occ_count (f a) x + acc) 0 l.
Proof.
  induction l as [|a l' IH]; simpl.
  - reflexivity.
  - rewrite (occ_count_app (f a) (flat_map f l') x).
    f_equal. apply IH.
Qed.

Lemma In_occ_count (l : list nat) (x : nat) (H : In x l) : 1 <= occ_count l x.
Proof.
  induction l as [|h t IH]; simpl.
  - inversion H.
  - destruct (Nat.eqb h x) eqn:Heq.
    + lia.
    + apply (eqb_false_is_ne h x) in Heq.
      apply (in_inv_cons x h t) in H as [Hh|Ht].
      { exfalso. apply Heq. symmetry. exact Hh. }
      apply IH in Ht.
      exact Ht.
Qed.

Lemma occ_count_not_In (l : list nat) (x : nat) (H : ~ In x l) : occ_count l x = 0.
Proof.
  induction l as [|h t IH]; simpl.
  - reflexivity.
  - destruct (Nat.eqb h x) eqn:Heq.
    + apply (proj1 (Nat.eqb_eq h x)) in Heq. subst h.
      exfalso. apply H.
      exact (in_eq x t).
    + apply (eqb_false_is_ne h x) in Heq.
      rewrite (IH (fun Ht => H (in_cons h x t Ht))).
      reflexivity.
Qed.

Lemma NoDup_occ_count (l : list nat) (Hnd : NoDup l) (x : nat) : occ_count l x <= 1.
Proof.
  induction l as [|h t IH]; simpl.
  - lia.
  - destruct (Nat.eqb h x) eqn:Heq.
    + apply (proj1 (Nat.eqb_eq h x)) in Heq. subst h.
      inversion Hnd.
      rewrite (occ_count_not_In t x H1).
      lia.
    + apply (eqb_false_is_ne h x) in Heq.
      inversion Hnd.
      rewrite (IH H2).
      lia.
Qed.

Lemma fold_right_sum_one_term (A : Type) (f : A -> nat) (l : list A) (a : A)
      (Ha : In a l) :
  fold_right (fun x acc => f x + acc) 0 l >= f a.
Proof.
  induction l as [|h l' IH].
  - inversion Ha.
  - destruct (classic (h = a)) as [Ha_h|Ha_h].
    + subst h.
      simpl.
      lia.
    + apply (in_inv_cons a h l') in Ha as [Ha_head|Ha_tail].
      { exfalso. apply Ha_h. symmetry. exact Ha_head. }
      pose proof (IH Ha_tail) as H1.
      simpl.
      lia.
Qed.

Lemma fold_right_sum_two_terms (A : Type) (f : A -> nat) (l : list A) (a b : A)
      (Ha : In a l) (Hb : In b l) (Hab : a <> b) :
  fold_right (fun x acc => f x + acc) 0 l >= f a + f b.
Proof.
  induction l as [|h l' IH].
  - inversion Ha.
  - destruct (classic (h = a)) as [Ha_h|Ha_h].
    + subst h.
      assert (Hb' : In b l').
      { apply (in_inv_cons b a l') in Hb as [Hb_head|Hb_tail].
        - exfalso. apply Hab. symmetry. exact Hb_head.
        - exact Hb_tail. }
      pose proof (fold_right_sum_one_term _ f l' b Hb') as H1.
      simpl.
      lia.
    + destruct (classic (h = b)) as [Hb_h|Hb_h].
      * subst h.
        assert (Ha' : In a l').
        { apply (in_inv_cons a b l') in Ha as [Ha_head|Ha_tail].
          - exfalso. apply Hab. exact Ha_head.
          - exact Ha_tail. }
        pose proof (fold_right_sum_one_term _ f l' a Ha') as H1.
        simpl.
        lia.
      * assert (Ha' : In a l').
        { apply (in_inv_cons a h l') in Ha as [Ha_head|Ha_tail].
          - exfalso. apply Ha_h. symmetry. exact Ha_head.
          - exact Ha_tail. }
        assert (Hb' : In b l').
        { apply (in_inv_cons b h l') in Hb as [Hb_head|Hb_tail].
          - exfalso. apply Hb_h. symmetry. exact Hb_head.
          - exact Hb_tail. }
        pose proof (IH Ha' Hb') as H1.
        simpl.
        lia.
Qed.


(** Two distinct connections of a valid connection list carry disjoint sets of
    boundary positions: a position occurring in the [bound_seg] of both would
    occur at least twice in [bound_flat], contradicting the boundary-coverage
    permutation (whose target [seq 0 n] has no duplicates). *)
Lemma conn_bound_seg_share_implies_eq (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (Hconn : conn_valid A Ar lhs rhs conn)
      (c1 c2 : connection A) (Hc1 : In c1 conn) (Hc2 : In c2 conn)
      (i : nat) (Hi1 : In i (bound_seg A c1)) (Hi2 : In i (bound_seg A c2)) :
  c1 = c2.
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  destruct (classic (c1 = c2)) as [H|H].
  - exact H.
  - exfalso.
    assert (Hnd : NoDup (bound_flat A conn)).
    { exact (conn_valid_bound_nodup A Ar lhs rhs conn Hconn). }
    assert (Hcnt1 : 1 <= occ_count (bound_seg A c1) i).
    { apply In_occ_count. exact Hi1. }
    assert (Hcnt2 : 1 <= occ_count (bound_seg A c2) i).
    { apply In_occ_count. exact Hi2. }
    assert (Hsum : occ_count (bound_flat A conn) i
             = fold_right (fun c acc => occ_count (bound_seg A c) i + acc) 0 conn).
    { rewrite (bound_flat_unfold_seg A conn).
      exact (occ_count_flat_map (connection A) (bound_seg A) conn i). }
    assert (Hge : fold_right (fun c acc => occ_count (bound_seg A c) i + acc) 0 conn
           >= occ_count (bound_seg A c1) i + occ_count (bound_seg A c2) i).
    { exact (fold_right_sum_two_terms _ (fun c : connection A => occ_count (bound_seg A c) i)
             conn c1 c2 Hc1 Hc2 H). }
    assert (Hcnt : 2 <= occ_count (bound_flat A conn) i).
    { rewrite Hsum.
      lia. }
    assert (Hle : occ_count (bound_flat A conn) i <= 1).
    { exact (NoDup_occ_count (bound_flat A conn) Hnd i). }
    lia.
Qed.
(** The wire partner relation is symmetric: if [fp] is the wire partner of [f],
    then [f] is the wire partner of [fp]. Both are the two boundary ports of the
    same wire connection, and under [conn_valid] a boundary position belongs to
    a unique connection. *)
Lemma wire_partner_sym (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (f fp : port_ref) :
  wire_partner_of A Ar a1 a2 r f = Some fp ->
  wire_partner_of A Ar a1 a2 r fp = Some f.
Proof.
  intro Hwp.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  destruct (bound_pos_of aa ab a1 a2 f) as [i|] eqn:Hbpf.
  (* f is a boundary port at position i — main flow *)
  destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
  (* c carries position i — main flow *)
  assert (Hc_in : In c (ru_conn r)).
  { unfold conn_of_bound in Hcob.
    apply (proj1 (find_some _ _ Hcob)). }
  destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
  (* c is the wire (j, k) — main flow *)
  assert (Hci : conn_contains_bound A c i = true).
  { unfold conn_of_bound in Hcob.
    apply (proj2 (find_some _ _ Hcob)). }
  assert (Hrange_i : i < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in i Hci). }
  assert (Hfi : f = bound_port_of_pos aa ab a1 a2 i).
  { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f i Hrange_i Hbpf). }
  assert (Hik : i = j \/ i = k).
  { unfold conn_contains_bound in Hci.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
      simpl in Hci, Hwpc; try discriminate Hwpc.
    injection Hwpc as Hi1 Hik1. subst i1 i2.
    apply (proj1 (orb_true_iff (Nat.eqb j i) (Nat.eqb k i))) in Hci.
    destruct Hci as [Hci|Hci].
    - apply (proj1 (Nat.eqb_eq j i)) in Hci.
      left. exact (eq_sym Hci).
    - apply (proj1 (Nat.eqb_eq k i)) in Hci.
      right. exact (eq_sym Hci). }
  assert (Hcj : conn_contains_bound A c j = true).
  { exact (proj1 (wire_positions_contains A c j k Hwpc)). }
  assert (Hck : conn_contains_bound A c k = true).
  { exact (proj2 (wire_positions_contains A c j k Hwpc)). }
  assert (Hrange_j : j < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in j Hcj). }
  assert (Hrange_k : k < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in k Hck). }
  assert (Hcobk : conn_of_bound A (ru_conn r) k = Some c).
  { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn k Hrange_k)
      as [c' [Hc' Hc'in]].
    assert (Hc'k : conn_contains_bound A c' k = true).
    { unfold conn_of_bound in Hc'. apply (proj2 (find_some _ _ Hc')). }
    assert (Heqc : c' = c).
    { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
             c' c Hc'in Hc_in k
             (conn_contains_bound_In_seg A c' k Hc'k)
             (conn_contains_bound_In_seg A c k Hck)). }
    subst c'.
    exact Hc'. }
  assert (Hcobj : conn_of_bound A (ru_conn r) j = Some c).
  { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j Hrange_j)
      as [c' [Hc' Hc'in]].
    assert (Hc'j : conn_contains_bound A c' j = true).
    { unfold conn_of_bound in Hc'. apply (proj2 (find_some _ _ Hc')). }
    assert (Heqc : c' = c).
    { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
             c' c Hc'in Hc_in j
             (conn_contains_bound_In_seg A c' j Hc'j)
             (conn_contains_bound_In_seg A c j Hcj)). }
    subst c'.
    exact Hc'. }
  assert (Hbpek : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
               (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k) = Some k).
  { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq k Hrange_k). }
  assert (Hbpej : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
               (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = Some j).
  { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq j Hrange_j). }
  (* Compute wire_partner_of for the two wire ends. *)
  assert (Hpartner_j : wire_partner_of A Ar a1 a2 r (bound_port_of_pos aa ab a1 a2 j) = Some (bound_port_of_pos aa ab a1 a2 k)).
  { unfold wire_partner_of.
    change (match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) with
            | None => None
            | Some i' =>
                match conn_of_bound A (ru_conn r) i' with
                | None => None
                | Some c' =>
                    match wire_positions A c' with
                    | None => None
                    | Some (j', k') =>
                        if port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)
                                        (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                        then Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k')
                        else Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                    end
                end
            end = Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)).
    rewrite Hbpej. simpl.
    rewrite Hcobj. simpl.
    rewrite Hwpc. simpl.
    assert (Htrue : port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)
                                (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = true).
    { apply (proj2 (port_ref_eqb_spec (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)
                                     (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j))). reflexivity. }
    rewrite Htrue.
    reflexivity. }
  assert (Hpartner_k : wire_partner_of A Ar a1 a2 r (bound_port_of_pos aa ab a1 a2 k) = Some (bound_port_of_pos aa ab a1 a2 j)).
  { unfold wire_partner_of.
    change (match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k) with
            | None => None
            | Some i' =>
                match conn_of_bound A (ru_conn r) i' with
                | None => None
                | Some c' =>
                    match wire_positions A c' with
                    | None => None
                    | Some (j', k') =>
                        if port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)
                                        (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                        then Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k')
                        else Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                    end
                end
            end = Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)).
    rewrite Hbpek. simpl.
    rewrite Hcobk. simpl.
    rewrite Hwpc. simpl.
    destruct (port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)
                           (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:Hek.
    { (* true: the if returns Some (bound_port_of_pos ... k) *)
      simpl.
      apply (proj1 (port_ref_eqb_spec (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)
                                      (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j))) in Hek.
      rewrite Hek.
      reflexivity. }
    { (* false: the else branch *)
      reflexivity. }
  }
  destruct Hik as [Hi|Hi].
  { (* i = j: f = bound_port_of_pos aa ab a1 a2 j, so fp = bound_port_of_pos aa ab a1 a2 k; show wire_partner_of bound_port_of_pos aa ab a1 a2 k = Some (bound_port_of_pos aa ab a1 a2 j) *)
    subst i.
    subst f.
    rewrite Hpartner_j in Hwp.
    injection Hwp as Hfp'. subst fp.
    exact Hpartner_k. }
  { (* i = k: f = bound_port_of_pos aa ab a1 a2 k, so fp = bound_port_of_pos aa ab a1 a2 j; show wire_partner_of bound_port_of_pos aa ab a1 a2 j = Some (bound_port_of_pos aa ab a1 a2 k) *)
    subst i.
    subst f.
    rewrite Hpartner_k in Hwp.
    injection Hwp as Hfp'. subst fp.
    exact Hpartner_j. }
  (* c is not a wire *)
  unfold wire_partner_of in Hwp.
  change (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i) in Hbpf.
  rewrite Hbpf in Hwp. simpl.
  rewrite Hcob in Hwp. simpl.
  rewrite Hwpc in Hwp. simpl.
  discriminate Hwp.
  (* no connection carries position i *)
  unfold wire_partner_of in Hwp.
  change (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i) in Hbpf.
  rewrite Hbpf in Hwp. simpl.
  rewrite Hcob in Hwp. simpl.
  discriminate Hwp.
  (* f is not a boundary port *)
  unfold wire_partner_of in Hwp.
  change (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = None) in Hbpf.
  rewrite Hbpf in Hwp. simpl.
  discriminate Hwp.
Qed.


(** If [wire_partner_of e] is [Some], then [e] is a wire-boundary position:
    the lookup only succeeds when [e] is a boundary port of a wire connection. *)
Lemma wire_partner_Some_is_wire_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (e fp : port_ref) :
  wire_partner_of A Ar a1 a2 r e = Some fp ->
  is_wire_bound_pos A Ar a1 a2 r e = true.
Proof.
  intro Hwp.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  unfold wire_partner_of in Hwp.
  change (match bound_pos_of aa ab a1 a2 e with
          | None => None
          | Some i => match conn_of_bound A (ru_conn r) i with
                      | None => None
                      | Some c => match wire_positions A c with
                                  | None => None
                                  | Some (j, k) =>
                                      if port_ref_eqb e (bound_port_of_pos aa ab a1 a2 j)
                                      then Some (bound_port_of_pos aa ab a1 a2 k)
                                      else Some (bound_port_of_pos aa ab a1 a2 j)
                                  end
                      end
          end = Some fp) in Hwp.
  destruct (bound_pos_of aa ab a1 a2 e) as [i|] eqn:Hbp.
  - destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    + destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      * (* [is_wire_bound_pos e = is_wire_conn c], and [c] is a wire *)
        rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r i e Hbp c Hcob).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
          simpl; try discriminate.
        reflexivity.
      * inversion Hwp.
    + inversion Hwp.
  - inversion Hwp.
Qed.


(** The wire partner of a wire-boundary position is also a wire-boundary
    position: both are boundary ports of the same wire connection, and under
    [conn_valid] a boundary position belongs to a unique connection. *)
Lemma wire_partner_preserves_wire_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (f fp : port_ref)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r f = true)
      (Hwp : wire_partner_of A Ar a1 a2 r f = Some fp) :
  is_wire_bound_pos A Ar a1 a2 r fp = true.
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  unfold wire_partner_of in Hwp.
  change (match bound_pos_of aa ab a1 a2 f with
          | None => None
          | Some i => match conn_of_bound A (ru_conn r) i with
                      | None => None
                      | Some c => match wire_positions A c with
                                  | None => None
                                  | Some (j, k) =>
                                      if port_ref_eqb f (bound_port_of_pos aa ab a1 a2 j)
                                      then Some (bound_port_of_pos aa ab a1 a2 k)
                                      else Some (bound_port_of_pos aa ab a1 a2 j)
                                  end
                      end
          end = Some fp) in Hwp.
  destruct (bound_pos_of aa ab a1 a2 f) as [i|] eqn:Hbpf.
  + destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    * destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      -- simpl in Hwp.
         assert (Hcin : In c (ru_conn r)).
         { unfold conn_of_bound. apply (proj1 (find_some _ _ Hcob)). }
         destruct (port_ref_eqb f (bound_port_of_pos aa ab a1 a2 j)) eqn:Heqj.
         *** (* fp = bound_port_of_pos aa ab a1 a2 k *)
             injection Hwp as Hfp. subst fp.
             assert (Hwirec : is_wire_conn A c = true).
             { unfold is_wire_bound_pos in Hwb.
               change (match bound_pos_of aa ab a1 a2 f with
                       | None => false
                       | Some i' => match conn_of_bound A (ru_conn r) i' with
                                    | None => false
                                    | Some c' => is_wire_conn A c'
                                    end
                       end = true) in Hwb.
               rewrite Hbpf in Hwb. rewrite Hcob in Hwb. simpl in Hwb. exact Hwb. }
             assert (Hrange_k : k < aa + ab).
             { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c
                       Hcin k (proj2 (wire_positions_contains A c j k Hwpc))). }
             assert (Hbpk : bound_pos_of aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 k) = Some k).
             { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq k Hrange_k). }
             assert (Hcobk : conn_of_bound A (ru_conn r) k = Some c).
             { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn k Hrange_k)
                 as [c' [Hc' Hc'in]].
               assert (Hc'k : conn_contains_bound A c' k = true).
               { unfold conn_of_bound. apply (proj2 (find_some _ _ Hc')). }
               assert (Hck : conn_contains_bound A c k = true).
               { exact (proj2 (wire_positions_contains A c j k Hwpc)). }
               assert (Heq : c' = c).
               { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
                        c' c Hc'in Hcin k
                        (conn_contains_bound_In_seg A c' k Hc'k)
                        (conn_contains_bound_In_seg A c k Hck)). }
               subst c'. exact Hc'. }
             rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r k (bound_port_of_pos aa ab a1 a2 k)
                      Hbpk c Hcobk).
             exact Hwirec.
         *** (* fp = bound_port_of_pos aa ab a1 a2 j *)
             injection Hwp as Hfp. subst fp.
             assert (Hwirec : is_wire_conn A c = true).
             { unfold is_wire_bound_pos in Hwb.
               change (match bound_pos_of aa ab a1 a2 f with
                       | None => false
                       | Some i' => match conn_of_bound A (ru_conn r) i' with
                                    | None => false
                                    | Some c' => is_wire_conn A c'
                                    end
                       end = true) in Hwb.
               rewrite Hbpf in Hwb. rewrite Hcob in Hwb. simpl in Hwb. exact Hwb. }
             assert (Hrange_j : j < aa + ab).
             { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c
                       Hcin j (proj1 (wire_positions_contains A c j k Hwpc))). }
             assert (Hbpj : bound_pos_of aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 j) = Some j).
             { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq j Hrange_j). }
             assert (Hcobj : conn_of_bound A (ru_conn r) j = Some c).
             { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j Hrange_j)
                 as [c' [Hc' Hc'in]].
               assert (Hc'j : conn_contains_bound A c' j = true).
               { unfold conn_of_bound. apply (proj2 (find_some _ _ Hc')). }
               assert (Hcj : conn_contains_bound A c j = true).
               { exact (proj1 (wire_positions_contains A c j k Hwpc)). }
               assert (Heq : c' = c).
               { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
                        c' c Hc'in Hcin j
                        (conn_contains_bound_In_seg A c' j Hc'j)
                        (conn_contains_bound_In_seg A c j Hcj)). }
               subst c'. exact Hc'. }
             rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r j (bound_port_of_pos aa ab a1 a2 j)
                      Hbpj c Hcobj).
             exact Hwirec.
      -- inversion Hwp.
    * inversion Hwp.
  + inversion Hwp.
Qed.

(** A [Some] result of [resolve_wire_endpoint] starting from a wire-boundary
    position is carried by a link incident to a wire-boundary position: every
    link in the resolution chain is incident to a wire-boundary position. *)
Lemma resolve_wire_endpoint_Some_carried (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) :
  forall b e : port_ref,
  is_wire_bound_pos A Ar a1 a2 r b = true ->
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some e ->
  exists li, In li (nt_links N) /\ link_end li e
    /\ link_incident_wire_bound A Ar a1 a2 r li = true.
Proof.
  induction n as [|n' IHn'].
  - intros b e Hwb H. inversion H.
  - intros b e Hwb H.
    simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port: recurse on the wire partner *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        -- (* fp exists: H reduces to the recursive call; fp is wire-bound *)
           assert (Hf_wb : is_wire_bound_pos A Ar a1 a2 r f = true).
           { exact (wire_partner_Some_is_wire_bound A Ar a1 a2 r f fp Hwp). }
           assert (Hfp_wb : is_wire_bound_pos A Ar a1 a2 r fp = true).
           { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f fp Hf_wb Hwp). }
           apply (IHn' fp e Hfp_wb). exact H.
        -- (* fp is None: H is None = Some e, contradiction *)
           inversion H.
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
        destruct Hfe as [li [Hli [Hli_b Hli_f]]].
        exists li.
        refine (conj Hli (conj Hli_f _)).
        { (* li is incident to b, which is a wire-boundary position *)
          exact (link_incident_wire_bound_end A Ar a1 a2 r li b Hli_b Hwb). }
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

 (** Hand-off-aware analogue of [resolve_wire_endpoint_Some_carried]: a [Some]
     result of the hand-off-aware resolver is either carried by a link of [N]
     incident to a wire-boundary position, or it is a freshened hand-off target
     (in which case the carrier link is the one incident to the hand-off
     position the chain terminated at, still incident to a wire-boundary
     position). *)
Lemma resolve_wire_endpoint_ho_Some_carrier (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) :
  forall b e : port_ref,
  is_wire_bound_pos A Ar a1 a2 r b = true ->
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some e ->
  (exists li, In li (nt_links N) /\ link_incident_wire_bound A Ar a1 a2 r li = true
            /\ link_end li e)
  \/ (exists li f i c pr,
       In li (nt_links N) /\ link_incident_wire_bound A Ar a1 a2 r li = true
       /\ link_end li f
       /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = true
       /\ wire_partner_of A Ar a1 a2 r f = None
       /\ bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i
       /\ conn_of_bound A (ru_conn r) i = Some c
       /\ In c (ru_conn r)
       /\ handoff_port A c = Some pr
       /\ e = freshen_pr A N pr).
Proof.
  induction n as [|n' IHn']; intros b e Hwb H.
  - inversion H.
  - simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        { (* fp exists: recurse *)
          assert (Hf_wb : is_wire_bound_pos A Ar a1 a2 r f = true).
          { exact (wire_partner_Some_is_wire_bound A Ar a1 a2 r f fp Hwp). }
          assert (Hfp_wb : is_wire_bound_pos A Ar a1 a2 r fp = true).
          { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f fp Hf_wb Hwp). }
          apply (IHn' fp e Hfp_wb). exact H. }
        { (* fp is None: hand-off terminal *)
          destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) as [i|] eqn:Hbp; [|inversion H].
          destruct (conn_of_bound A (ru_conn r) i) as [cc|] eqn:Hcb; [|inversion H].
          destruct (handoff_port A cc) as [pr|] eqn:Hho; [|inversion H].
          change (Some (freshen_pr A N pr) = Some e) in H.
          injection H as He. subst e.
          apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
          destruct Hfe as [li [Hli [Hli_b Hli_f]]].
          right.
          exists li. exists f. exists i. exists cc. exists pr.
          assert (Hli_wb : link_incident_wire_bound A Ar a1 a2 r li = true).
          { exact (link_incident_wire_bound_end A Ar a1 a2 r li b Hli_b Hwb). }
          assert (Hccin : In cc (ru_conn r)).
          { unfold conn_of_bound in Hcb.
            apply (proj1 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 i) (ru_conn r) Hcb)). }
          tauto.
         }
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
        destruct Hfe as [li [Hli [Hli_b Hli_f]]].
        left.
        exists li.
        assert (Hli_wb : link_incident_wire_bound A Ar a1 a2 r li = true).
        { exact (link_incident_wire_bound_end A Ar a1 a2 r li b Hli_b Hwb). }
        tauto.
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

(** A wire far endpoint [e] of a materialized wire link [l] is either carried
    by a link of [N] that is incident to a wire-boundary position, or it is a
    freshened hand-off target (the resolution chain terminated at a same-rule
    hand-off port, so no link of [N] carries the freshened endpoint). *)
Lemma wire_end_carried (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (l : port_ref * port_ref)
      (Hl : wire_link A Ar N a1 a2 r c = Some l)
      (e : port_ref) (He : link_end l e) :
  (exists li, In li (nt_links N)
    /\ link_end li e
    /\ link_incident_wire_bound A Ar a1 a2 r li = true)
  \/ is_fresh_handoff_target A Ar N r e.
Proof.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i Hj].
  destruct Hj as [j Hj2].
  destruct Hj2 as [qi Hj3].
  destruct Hj3 as [qj Hrest].
  destruct Hrest as [Hwp Hrest2].
  destruct Hrest2 as [Hfe1 Hrest3].
  destruct Hrest3 as [Hfe2 Hlmk].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  assert (Hwirec : is_wire_conn A c = true).
  { unfold wire_positions in Hwp.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
      simpl in Hwp; try discriminate Hwp.
    - unfold is_wire_conn. simpl. reflexivity. }
  (* [e] is an end of [l = mk_link qi qj], hence [e = qi] or [e = qj]. *)
  assert (Heq : e = qi \/ e = qj).
  { apply mk_link_end_cases. rewrite Hlmk in He. exact He. }
  destruct Heq as [Heq|Heq].
  - (* e = qi: the resolution chain from bi ends at qi, carried by a
       link incident to a wire-boundary position *)
    assert (Hcbi : conn_contains_bound A c i = true).
    { exact (proj1 (wire_positions_contains A c i j Hwp)). }
    assert (Hwbi : is_wire_bound_pos A Ar a1 a2 r bi = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin i Hcbi Hwirec). }
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bi qi) in Hfe1.
    destruct Hfe1 as [Hfe1'|Hho].
    + pose proof (resolve_wire_endpoint_Some_carried A Ar N a1 a2 r Hneq Hconn
                 (aa + ab) bi qi Hwbi Hfe1') as Hcar.
      destruct Hcar as [li [Hli [Hli_qi Hli_wb]]].
      left.
      exists li.
      refine (conj Hli (conj _ _)).
      { rewrite Heq. exact Hli_qi. }
      { exact Hli_wb. }
    + right.
      rewrite <- Heq in Hho.
      exact Hho.
  - (* e = qj: the resolution chain from bj ends at qj, carried by a
       link incident to a wire-boundary position *)
    assert (Hcbj : conn_contains_bound A c j = true).
    { exact (proj2 (wire_positions_contains A c i j Hwp)). }
    assert (Hwjb : is_wire_bound_pos A Ar a1 a2 r bj = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin j Hcbj Hwirec). }
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bj qj) in Hfe2.
    destruct Hfe2 as [Hfe2'|Hho].
    + pose proof (resolve_wire_endpoint_Some_carried A Ar N a1 a2 r Hneq Hconn
                 (aa + ab) bj qj Hwjb Hfe2') as Hcar.
      destruct Hcar as [lj [Hlj [Hlj_qj Hlj_wb]]].
      left.
      exists lj.
      refine (conj Hlj (conj _ _)).
      { rewrite Heq. exact Hlj_qj. }
      { exact Hlj_wb. }
    + right.
      rewrite <- Heq in Hho.
      exact Hho.
Qed.
(** If a wire far endpoint [e] is a freshened hand-off target and a port [x] of
    a link [l2n] of [N] rewires to [e], then [l2n] is incident to a
    wire-boundary position. Indeed, [x] sits at the hand-off position of the
    target port, which is exactly where the wire's resolution chain terminates;
    the last link of that chain (incident to the hand-off position) is therefore
    [l2n], and it is incident to the preceding wire-boundary position. *)
(** If a port [x] of [N] rewires to a freshened RHS port [freshen_pr A N pho],
    then [x] is the boundary port of a hand-off position whose connection
    carries [pho]. This is the case analysis of [rewire_endpoint] at a freshened
    target: the only way to reach a freshened port is to sit at a boundary
    position whose connection is a hand-off. *)
Lemma rewire_to_freshen_is_handoff_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (x : port_ref) (pho : port_ref)
      (Hx_agent : has_agent A N (fst x))
      (Hrw : rewire_endpoint A Ar N a1 a2 r x = freshen_pr A N pho) :
  exists (pos : nat) (c : connection A),
    x = bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 pos
    /\ conn_of_bound A (ru_conn r) pos = Some c
    /\ In c (ru_conn r)
    /\ handoff_port A c = Some pho.
Proof.
  destruct x as [a p].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  subst.
  destruct (Nat.eqb a a1) eqn:Ha1.
  - (* a = a1 *)
    apply (Nat.eqb_eq a a1) in Ha1. subst a.
    unfold rewire_endpoint in Hrw. simpl in Hrw.
    assert (Haa1 : Nat.eqb a1 a1 = true). { exact (proj2 (Nat.eqb_eq a1 a1) eq_refl). }
    rewrite Haa1 in Hrw. simpl in Hrw.
    destruct (Nat.leb 1 p && Nat.leb p aa) eqn:Hrange.
    + (* in range: rewire_at_bound (p-1) (a1, p) = freshen_pr A N pho *)
      unfold aa in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
      unfold rewire_at_bound in Hrw. simpl in Hrw.
      destruct (conn_of_bound A (ru_conn r) (p - 1)) as [c''|] eqn:Hcb''.
      { (* Some c'': the connection at position p-1 *)
        destruct (handoff_port A c'') as [pr''|] eqn:Hho''.
        { (* Some pr'': the hand-off case *)
          simpl in Hrw.
          apply (freshen_pr_inj A N pr'' pho) in Hrw. subst pr''.
          exists (p - 1), c''.
          assert (Hbpp : (a1, p) = bound_port_of_pos aa ab a1 a2 (p - 1)).
          { assert (Hlo : 1 <= p).
            { apply (proj1 (Nat.leb_le 1 p)).
              exact (proj1 (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p aa)) Hrange)). }
            assert (Hhi : p <= aa).
            { apply (proj1 (Nat.leb_le p aa)).
              exact (proj2 (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p aa)) Hrange)). }
            assert (Hbpp' : bound_port_of_pos aa ab a1 a2 (p - 1) = (a1, p)).
            { unfold bound_port_of_pos.
              assert (Hlt : Nat.ltb (p - 1) aa = true).
              { apply (proj2 (Nat.ltb_lt (p - 1) aa)). lia. }
              rewrite Hlt. simpl. f_equal. lia. }
            symmetry. exact Hbpp'. }
          assert (Hccin : In c'' (ru_conn r)).
          { unfold conn_of_bound in Hcb''.
            apply (proj1 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 (p - 1)) (ru_conn r) Hcb'')). }
          tauto. }
        { (* None: a wire — kept, contradiction *)
          simpl in Hrw.
          exfalso.
          symmetry in Hrw.
          exact (freshen_pr_not_agent_of_N A N pho a1 p Hrw Hx_agent). } }
      { (* None: no connection — kept, contradiction *)
        simpl in Hrw.
        exfalso.
        symmetry in Hrw.
        exact (freshen_pr_not_agent_of_N A N pho a1 p Hrw Hx_agent). }
    + (* out of range: kept, contradiction *)
      unfold aa in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
      exfalso.
      symmetry in Hrw.
      exact (freshen_pr_not_agent_of_N A N pho a1 p Hrw Hx_agent).
  - (* a <> a1 *)
    destruct (Nat.eqb a a2) eqn:Ha2.
    + (* a = a2 *)
      apply (Nat.eqb_eq a a2) in Ha2. subst a.
      unfold rewire_endpoint in Hrw. simpl in Hrw.
      assert (Haa2 : Nat.eqb a2 a2 = true). { exact (proj2 (Nat.eqb_eq a2 a2) eq_refl). }
      rewrite Haa2 in Hrw. simpl in Hrw.
      assert (Hna1 : Nat.eqb a2 a1 = false).
      { apply (Nat.eqb_neq a2 a1). intro h. apply Hneq. symmetry. exact h. }
      rewrite Hna1 in Hrw. simpl in Hrw.
      destruct (Nat.leb 1 p && Nat.leb p ab) eqn:Hrange.
      * (* in range: rewire_at_bound (aa + (p-1)) (a2, p) = freshen_pr A N pho *)
        unfold ab in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
        unfold rewire_at_bound in Hrw. simpl in Hrw.
        destruct (conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1))) as [c''|] eqn:Hcb''.
        { (* Some c'': the connection at position aa + (p-1) *)
          destruct (handoff_port A c'') as [pr''|] eqn:Hho''.
          { (* Some pr'': the hand-off case *)
            simpl in Hrw.
            apply (freshen_pr_inj A N pr'' pho) in Hrw. subst pr''.
            exists (aa + (p - 1)), c''.
            assert (Hnot : ~(aa + (p - 1) < aa)).
            { intro Hlt. lia. }
            rewrite <- (Nat.ltb_lt (aa + (p - 1)) aa) in Hnot.
            assert (Hbpp' : bound_port_of_pos aa ab a1 a2 (aa + (p - 1)) = (a2, p)).
            { assert (Hlo : 1 <= p).
              { apply (proj1 (Nat.leb_le 1 p)).
                exact (proj1 (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p ab)) Hrange)). }
              unfold bound_port_of_pos.
              assert (Hge : Nat.ltb (aa + (p - 1)) aa = false).
              { destruct (Nat.ltb (aa + (p - 1)) aa) eqn:Hltb.
                - exfalso. apply Hnot. reflexivity.
                - reflexivity. }
              rewrite Hge. simpl.
              f_equal. lia. }
            assert (Hccin : In c'' (ru_conn r)).
            { unfold conn_of_bound in Hcb''.
              apply (proj1 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 (aa + (p - 1))) (ru_conn r) Hcb'')). }
            assert (Hbpp : (a2, p) = bound_port_of_pos aa ab a1 a2 (aa + (p - 1))).
            { symmetry. exact Hbpp'. }
            tauto. }
          { (* None: a wire — kept, contradiction *)
            simpl in Hrw.
            exfalso.
            symmetry in Hrw.
            exact (freshen_pr_not_agent_of_N A N pho a2 p Hrw Hx_agent). } }
        { (* None: no connection — kept, contradiction *)
          simpl in Hrw.
          exfalso.
          symmetry in Hrw.
          exact (freshen_pr_not_agent_of_N A N pho a2 p Hrw Hx_agent). }
      * (* out of range: kept, contradiction *)
        unfold ab in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
        exfalso.
        symmetry in Hrw.
        exact (freshen_pr_not_agent_of_N A N pho a2 p Hrw Hx_agent).
    + (* a <> a2: kept, contradiction *)
      simpl in Hrw. rewrite Ha1 in Hrw. simpl in Hrw. rewrite Ha2 in Hrw. simpl in Hrw.
      exfalso.
      symmetry in Hrw.
      exact (freshen_pr_not_agent_of_N A N pho a p Hrw Hx_agent).
Qed.

Lemma rewire_to_wire_ho_target_wire_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (l : port_ref * port_ref) (Hl : wire_link A Ar N a1 a2 r c = Some l)
      (e : port_ref) (He : link_end l e)
      (Hho : is_fresh_handoff_target A Ar N r e)
      (x : port_ref) (Hrw : rewire_endpoint A Ar N a1 a2 r x = e)
      (l2n : port_ref * port_ref) (Hl2n : In l2n (nt_links N)) (Hx : link_end l2n x) :
  link_incident_wire_bound A Ar a1 a2 r l2n = true.
Proof.
  destruct Hho as [pho [Hhp Heq_pho]].
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i [j [qi [qj [Hwp [Hfe1 [Hfe2 Hlmk]]]]]]].
  set (aa := Ar (fst (ru_lhs r))). set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i). set (bj := bound_port_of_pos aa ab a1 a2 j).
  rewrite Hlmk in He. apply (mk_link_end_cases qi qj e) in He. destruct He as [Heq|Heq].
  - (* e = qi *)
    assert (Hwirec : is_wire_conn A c = true).
    { unfold wire_positions in Hwp.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      - unfold is_wire_conn. simpl. reflexivity. }
    assert (Hcbi : conn_contains_bound A c i = true).
    { exact (proj1 (wire_positions_contains A c i j Hwp)). }
    assert (Hwbi : is_wire_bound_pos A Ar a1 a2 r bi = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin i Hcbi Hwirec). }
    rewrite <- Heq in Hfe1.
    pose proof (resolve_wire_endpoint_ho_Some_carrier A Ar N a1 a2 r Hneq Hconn (aa + ab) bi e Hwbi Hfe1) as Hcar.
    destruct Hcar as [Hcar1|Hcar2].
    + (* Hcar1: e is a link endpoint of N — impossible, e is freshened *)
      destruct Hcar1 as [li [Hli [Hli_wb Hli_e]]].
      destruct e as [y q].
      exfalso.
      symmetry in Heq_pho.
      pose proof (link_end_agent_present A Ar N Hwf li Hli (y, q) Hli_e) as Hhasa.
      exact (freshen_pr_not_agent_of_N A N pho y q Heq_pho Hhasa).
    + (* Hcar2: e is a freshened hand-off target *)
      destruct Hcar2 as [li [f [i' [c' [pr Hconj]]]]].
      destruct Hconj as [Hli [Hli_wb [Hli_f [Hib [Hwp_f [Hbp [Hcb' [Hccin [Hho Heq_pr]]]]]]]]].
      assert (Hpr_pho : pr = pho).
      { apply (freshen_pr_inj A N pr pho).
        rewrite Heq_pho in Heq_pr.
        symmetry. exact Heq_pr. }
      rewrite Hpr_pho in Hho.
      rewrite Heq_pho in Hrw.
      pose proof (link_end_agent_present A Ar N Hwf l2n Hl2n x Hx) as Hx_agent.
      pose proof (rewire_to_freshen_is_handoff_bound A Ar N a1 a2 r Hneq Hconn Hrhs x pho Hx_agent Hrw) as Hxb.
      destruct Hxb as [pos [c'' [Hx_bound [Hcb'' [Hccin'' Hho'']]]]].
      assert (Hcb'_cont : conn_contains_bound A c' i' = true).
      { unfold conn_of_bound in Hcb'.
        exact (proj2 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 i') (ru_conn r) Hcb')). }
      pose proof (handoff_ports_distinct_positions A Ar r Hconn Hrhs pos i' c'' c' Hcb'' Hcb' Hccin'' Hccin pho pho Hho'' Hho eq_refl) as Hpos_eq.
      assert (Hi_range : i' < aa + ab).
      { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c' Hccin i' Hcb'_cont). }
      pose proof (bound_pos_of_Some_inv aa ab a1 a2 Hneq f i' Hi_range Hbp) as Hf_bound.
      unfold aa in Hf_bound. unfold ab in Hf_bound.
      rewrite Hpos_eq in Hx_bound.
      rewrite <- Hf_bound in Hx_bound.
      rewrite Hx_bound in Hx.
      destruct (classic (l2n = li)) as [Hsame|Hcontra].
      * subst l2n. exact Hli_wb.
      * exfalso.
        apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra f Hx Hli_f).
  - (* e = qj *)
    assert (Hwirec : is_wire_conn A c = true).
    { unfold wire_positions in Hwp.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      - unfold is_wire_conn. simpl. reflexivity. }
    assert (Hcbj : conn_contains_bound A c j = true).
    { exact (proj2 (wire_positions_contains A c i j Hwp)). }
    assert (Hwbj : is_wire_bound_pos A Ar a1 a2 r bj = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin j Hcbj Hwirec). }
    rewrite <- Heq in Hfe2.
    pose proof (resolve_wire_endpoint_ho_Some_carrier A Ar N a1 a2 r Hneq Hconn (aa + ab) bj e Hwbj Hfe2) as Hcar.
    destruct Hcar as [Hcar1|Hcar2].
    + (* Hcar1: e is a link endpoint of N — impossible, e is freshened *)
      destruct Hcar1 as [li [Hli [Hli_wb Hli_e]]].
      destruct e as [y q].
      exfalso.
      symmetry in Heq_pho.
      pose proof (link_end_agent_present A Ar N Hwf li Hli (y, q) Hli_e) as Hhasa.
      exact (freshen_pr_not_agent_of_N A N pho y q Heq_pho Hhasa).
    + (* Hcar2: e is a freshened hand-off target *)
      destruct Hcar2 as [li [f [i' [c' [pr Hconj]]]]].
      destruct Hconj as [Hli [Hli_wb [Hli_f [Hib [Hwp_f [Hbp [Hcb' [Hccin [Hho Heq_pr]]]]]]]]].
      assert (Hpr_pho : pr = pho).
      { apply (freshen_pr_inj A N pr pho).
        rewrite Heq_pho in Heq_pr.
        symmetry. exact Heq_pr. }
      rewrite Hpr_pho in Hho.
      rewrite Heq_pho in Hrw.
      pose proof (link_end_agent_present A Ar N Hwf l2n Hl2n x Hx) as Hx_agent.
      pose proof (rewire_to_freshen_is_handoff_bound A Ar N a1 a2 r Hneq Hconn Hrhs x pho Hx_agent Hrw) as Hxb.
      destruct Hxb as [pos [c'' [Hx_bound [Hcb'' [Hccin'' Hho'']]]]].
      assert (Hcb'_cont : conn_contains_bound A c' i' = true).
      { unfold conn_of_bound in Hcb'.
        exact (proj2 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 i') (ru_conn r) Hcb')). }
      pose proof (handoff_ports_distinct_positions A Ar r Hconn Hrhs pos i' c'' c' Hcb'' Hcb' Hccin'' Hccin pho pho Hho'' Hho eq_refl) as Hpos_eq.
      assert (Hi_range : i' < aa + ab).
      { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c' Hccin i' Hcb'_cont). }
      pose proof (bound_pos_of_Some_inv aa ab a1 a2 Hneq f i' Hi_range Hbp) as Hf_bound.
      unfold aa in Hf_bound. unfold ab in Hf_bound.
      rewrite Hpos_eq in Hx_bound.
      rewrite <- Hf_bound in Hx_bound.
      rewrite Hx_bound in Hx.
      destruct (classic (l2n = li)) as [Hsame|Hcontra].
      * subst l2n. exact Hli_wb.
      * exfalso.
        apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra f Hx Hli_f).
Qed.

(** An endpoint of a materialized wire link cannot be an endpoint of a rewired
    kept link: the only link of [N] carrying a wire far endpoint is the dropped
    incident link, and a rewire is either a no-op or a jump to a fresh port. *)
Lemma wire_end_not_in_kept (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (l1 : port_ref * port_ref) (Hl1 : wire_link A Ar N a1 a2 r c = Some l1)
      (pr : port_ref) (Hend : link_end l1 pr)
      (l2n : port_ref * port_ref) (Hl2n : In l2n (nt_links N))
      (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false) :
  ~ link_end (rewire_link A Ar N a1 a2 r l2n) pr.
Proof.
  simpl in Hend.
  destruct Hend as [Hend|Hend].
  - (* pr = fst l1 = (a, p) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hap : link_end ((a, p), (b, q)) (a, p)).
    { unfold link_end. left. reflexivity. }
    intro H.
    unfold rewire_link in H.
    change (rewire_endpoint A Ar N a1 a2 r (fst l2n) = (a, p) \/
            rewire_endpoint A Ar N a1 a2 r (snd l2n) = (a, p)) in H.
    destruct H as [H|H].
    + (* rw (fst l2n) = (a, p) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (fst l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (fst l2n) = fst l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (a, p)).
        { unfold link_end. left. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hli_c as [li [Hli [Hli_fl Hli_wb]]].
          assert (Hsame : l2n = li).
          { destruct (classic (l2n = li)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra (a, p) Hl2n_end Hli_fl). }
          subst l2n.
          rewrite Hli_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (a, p) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (a, p) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho a p Heq_pho Hhasa). }
      * (* rw (fst l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: li carries (a, p), so has_agent a, contradicts freshen *)
          destruct Hli_c as [li [Hli [Hli_fl _]]].
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' a p H Hhasa). }
        { (* hand-off: fst l2n rewires to (a, p), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (fst l2n) = (a, p)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (fst l2n)).
          { unfold link_end. left. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap Hho (fst l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
    + (* rw (snd l2n) = (a, p) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (snd l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (snd l2n) = snd l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (a, p)).
        { unfold link_end. right. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hli_c as [li [Hli [Hli_fl Hli_wb]]].
          assert (Hsame : l2n = li).
          { destruct (classic (l2n = li)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra (a, p) Hl2n_end Hli_fl). }
          subst l2n.
          rewrite Hli_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (a, p) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (a, p) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho a p Heq_pho Hhasa). }
      * (* rw (snd l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: li carries (a, p), so has_agent a, contradicts freshen *)
          destruct Hli_c as [li [Hli [Hli_fl _]]].
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' a p H Hhasa). }
        { (* hand-off: snd l2n rewires to (a, p), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (snd l2n) = (a, p)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (snd l2n)).
          { unfold link_end. right. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap Hho (snd l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
  - (* pr = snd l1 = (b, q) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hbq : link_end ((a, p), (b, q)) (b, q)).
    { unfold link_end. right. reflexivity. }
    intro H.
    unfold rewire_link in H.
    change (rewire_endpoint A Ar N a1 a2 r (fst l2n) = (b, q) \/
            rewire_endpoint A Ar N a1 a2 r (snd l2n) = (b, q)) in H.
    destruct H as [H|H].
    + (* rw (fst l2n) = (b, q) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (fst l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (fst l2n) = fst l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (b, q)).
        { unfold link_end. left. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl Hlj_wb]]].
          assert (Hsame : l2n = lj).
          { destruct (classic (l2n = lj)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n lj Hl2n Hlj Hcontra (b, q) Hl2n_end Hlj_fl). }
          subst l2n.
          rewrite Hlj_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (b, q) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (b, q) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho b q Heq_pho Hhasb). }
      * (* rw (fst l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: lj carries (b, q), so has_agent b, contradicts freshen *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl _]]].
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' b q H Hhasb). }
        { (* hand-off: fst l2n rewires to (b, q), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (fst l2n) = (b, q)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (fst l2n)).
          { unfold link_end. left. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq Hho (fst l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
    + (* rw (snd l2n) = (b, q) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (snd l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (snd l2n) = snd l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (b, q)).
        { unfold link_end. right. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl Hlj_wb]]].
          assert (Hsame : l2n = lj).
          { destruct (classic (l2n = lj)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n lj Hl2n Hlj Hcontra (b, q) Hl2n_end Hlj_fl). }
          subst l2n.
          rewrite Hlj_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (b, q) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (b, q) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho b q Heq_pho Hhasb). }
      * (* rw (snd l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: lj carries (b, q), so has_agent b, contradicts freshen *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl _]]].
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' b q H Hhasb). }
        { (* hand-off: snd l2n rewires to (b, q), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (snd l2n) = (b, q)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (snd l2n)).
          { unfold link_end. right. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq Hho (snd l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
Qed.
(** A non-boundary port that is the far end of a link incident to boundary
    position [i] is the far end of a link incident to position [j] only when
    [i = j]: the two incident links both carry the port, so by [wf_ports] they
    coincide, and a link has only two ends. *)
Lemma far_end_determines_pos (A : Type) (Ar : A -> nat) (N : Net A)
      (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (i j : nat) (Hi : i < aa + ab) (Hj : j < aa + ab)
      (p : port_ref) (Hnb : is_bound_port aa ab a1 a2 p = false)
      (Hfi : exists li, In li (nt_links N)
             /\ link_end li (bound_port_of_pos aa ab a1 a2 i)
             /\ link_end li p)
      (Hfj : exists lj, In lj (nt_links N)
             /\ link_end lj (bound_port_of_pos aa ab a1 a2 j)
             /\ link_end lj p) :
  i = j.
Proof.
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  destruct Hfi as [li [Hli [Hli_bi Hli_p]]].
  destruct Hfj as [lj [Hlj [Hlj_bj Hlj_p]]].
  (* li and lj both carry p, so they are the same link. *)
  assert (Hsame : li = lj).
  { destruct (classic (li = lj)) as [H|H].
    - exact H.
    - exfalso.
      apply (wf_ports Hwf p li lj Hli Hlj H).
      split.
      { exact Hli_p. }
      { exact Hlj_p. } }
  subst lj.
  (* li carries bi and p, and also bj. *)
  assert (Hbip : bi <> p).
  { intro Heq.
    assert (Hbit : is_bound_port aa ab a1 a2 bi = true).
    { exact (bound_port_is_bound_port aa ab a1 a2 Hneq i Hi). }
    rewrite Heq in Hbit.
    rewrite Hnb in Hbit.
    discriminate Hbit. }
  assert (Hbj_case : bj = bi \/ bj = p).
  { apply (link_end_is_one_of_two A li bi p bj Hli_bi Hli_p Hbip).
    exact Hlj_bj. }
  destruct Hbj_case as [Hbj_bi|Hbj_p].
  - apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i j Hi Hj).
    symmetry. exact Hbj_bi.
  - assert (Hbpt : is_bound_port aa ab a1 a2 bj = true).
    { exact (bound_port_is_bound_port aa ab a1 a2 Hneq j Hj). }
    rewrite Hbj_p in Hbpt.
    rewrite Hnb in Hbpt.
    discriminate Hbpt.
Qed.

(**************************************************************************)
(** ** Resolution-walk descent *)

(** The identification step of the resolution walk: [t_step b] is the next
    boundary port after [b] — the wire partner of the far endpoint of [b] —
    or [None] when the walk terminates at [b] (the far endpoint is absent, is
    not a boundary port, or has no wire partner). *)
Definition t_step (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (aa ab : nat) (b : port_ref) : option port_ref :=
  match far_endpoint A N b with
  | None => None
  | Some f =>
      if is_bound_port aa ab a1 a2 f then
        wire_partner_of A Ar a1 a2 r f
      else None
  end.

(** [t_chain b tl] holds when [tl = b :: ... ] is a chain of boundary ports
    with first element [b] and each next element the [t_step] of the previous:
    the sequence of boundary ports visited by the resolution walk from [b]. *)
Inductive t_chain (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (aa ab : nat) (b : port_ref) : list port_ref -> Prop :=
| tc_base : t_chain A Ar N a1 a2 r aa ab b (b :: nil)
| tc_cons : forall (b' : port_ref) (tl : list port_ref),
    t_step A Ar N a1 a2 r aa ab b = Some b' ->
    t_chain A Ar N a1 a2 r aa ab b' (b' :: tl) ->
    t_chain A Ar N a1 a2 r aa ab b (b :: b' :: tl).

(** The far endpoint of a port is distinct from the port itself (no self-link),
    in a well-formed net. *)
Lemma t_far_distinct (A : Type) (Ar : A -> nat) (N : Net A) (Hwf : well_formed A Ar N)
       (b f : port_ref) :
  far_endpoint A N b = Some f -> b <> f.
Proof.
  intro Hfe.
  apply (far_endpoint_in_Some_distinct A (nt_links N) b f).
  { intros l Hl. exact (wf_ends Hwf l Hl). }
  change (far_endpoint_in A (nt_links N) b = Some f) in Hfe.
  exact Hfe.
Qed.

(** Two ports with the same far endpoint are equal: a port has a unique
    incident link in a well-formed net, so the two links carrying the common
    far endpoint coincide, and their other ends coincide. *)
Lemma far_endpoint_same_far_eq (A : Type) (Ar : A -> nat) (N : Net A) (Hwf : well_formed A Ar N)
      (a b q : port_ref) :
  far_endpoint A N a = Some q -> far_endpoint A N b = Some q -> a = b.
Proof.
  intros Haq Hbq.
  change (far_endpoint_in A (nt_links N) a = Some q) in Haq.
  change (far_endpoint_in A (nt_links N) b = Some q) in Hbq.
  destruct (far_endpoint_in_Some A (nt_links N) a q Haq) as [la [Hla [Hla_a Hla_q]]].
  destruct (far_endpoint_in_Some A (nt_links N) b q Hbq) as [lb [Hlb [Hlb_b Hlb_q]]].
  assert (Hsame : la = lb).
  { destruct (classic (la = lb)) as [H|H].
    - exact H.
    - exfalso.
      apply (wf_ports Hwf q la lb Hla Hlb H).
      split. { exact Hla_q. } { exact Hlb_q. } }
  subst lb.
  assert (Haq' : a <> q).
  { apply (t_far_distinct A Ar N Hwf a q). exact Haq. }
  assert (Hbq' : b <> q).
  { apply (t_far_distinct A Ar N Hwf b q). exact Hbq. }
  assert (Hab : b = a \/ b = q).
  { apply (link_end_is_one_of_two A la a q b Hla_a Hla_q Haq'). exact Hlb_b. }
  destruct Hab as [Hba|Hbq''].
  - symmetry. exact Hba.
  - exfalso. apply Hbq'. exact Hbq''.
Qed.

(** The last element of a list (the resolution walk's terminal boundary port). *)
Fixpoint t_last (l : list port_ref) : option port_ref :=
  match l with
  | nil => None
  | x :: nil => Some x
  | _ :: xs => t_last xs
  end.

(** Consing onto a non-empty list does not change its last element. *)
Lemma t_last_cons (x : port_ref) (tl : list port_ref) (Hne : tl <> nil) :
  t_last (x :: tl) = t_last tl.
Proof.
  destruct tl as [|h t].
  - exfalso. apply Hne. reflexivity.
  - simpl. reflexivity.
Qed.

(** A cons is never the empty list. *)
Lemma cons_ne_nil (x : port_ref) (tl : list port_ref) : x :: tl <> nil.
Proof.
  intro H. inversion H.
Qed.

(** The list without its last element (empty when the input has at most one
    element). *)
Fixpoint drop_last (l : list port_ref) : list port_ref :=
  match l with
  | nil => nil
  | _ :: nil => nil
  | x :: xs => x :: drop_last xs
  end.

(** The wire partner is unique: two boundary ports sharing the same wire
    partner are equal (the connections form a matching). *)
Lemma wire_partner_inj (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (x y1 y2 : port_ref) :
  wire_partner_of A Ar a1 a2 r y1 = Some x ->
  wire_partner_of A Ar a1 a2 r y2 = Some x ->
  y1 = y2.
Proof.
  intros H1 H2.
  assert (H1s : wire_partner_of A Ar a1 a2 r x = Some y1).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn y1 x H1). }
  assert (H2s : wire_partner_of A Ar a1 a2 r x = Some y2).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn y2 x H2). }
  assert (Heq : Some y1 = Some y2).
  { exact (eq_trans (eq_sym H1s) H2s). }
  injection Heq as Hyy. exact Hyy.
Qed.

(** The resolution walk has a unique predecessor: two boundary ports whose
    [t_step] is the same successor are equal. Both are net-linked to the same
    boundary port (the wire partner of the successor is unique), so their
    incident links coincide and, having only two ends, the ports coincide. *)
Lemma t_step_pre_unique (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (x y z : port_ref) :
  t_step A Ar N a1 a2 r aa ab x = Some z ->
  t_step A Ar N a1 a2 r aa ab y = Some z ->
  x = y.
Proof.
  intros Hx Hy.
  assert (Hfx : exists f, far_endpoint A N x = Some f
                        /\ is_bound_port aa ab a1 a2 f = true
                        /\ wire_partner_of A Ar a1 a2 r f = Some z).
  { destruct (far_endpoint A N x) as [g|] eqn:Hfe.
    - destruct (is_bound_port aa ab a1 a2 g) eqn:Hib.
      + assert (Hfar : far_endpoint A N x = Some g). { exact Hfe. }
        assert (Hisb : is_bound_port aa ab a1 a2 g = true). { exact Hib. }
        unfold t_step in Hx.
        rewrite Hfar in Hx.
        simpl in Hx.
        rewrite Hisb in Hx.
        simpl in Hx.
        exists g.
        split; [reflexivity | split; [exact Hisb | exact Hx]].
      + exfalso.
        assert (Hfar : far_endpoint A N x = Some g). { exact Hfe. }
        assert (Hisb : is_bound_port aa ab a1 a2 g = false). { exact Hib. }
        unfold t_step in Hx.
        rewrite Hfar in Hx.
        simpl in Hx.
        rewrite Hisb in Hx.
        simpl in Hx. discriminate Hx.
    - exfalso.
      assert (Hfar : far_endpoint A N x = None). { exact Hfe. }
      unfold t_step in Hx.
      rewrite Hfar in Hx.
      simpl in Hx. discriminate Hx. }
  assert (Hfy : exists f', far_endpoint A N y = Some f'
                         /\ is_bound_port aa ab a1 a2 f' = true
                         /\ wire_partner_of A Ar a1 a2 r f' = Some z).
  { destruct (far_endpoint A N y) as [g'|] eqn:Hfe'.
    - destruct (is_bound_port aa ab a1 a2 g') eqn:Hib'.
      + assert (Hfar' : far_endpoint A N y = Some g'). { exact Hfe'. }
        assert (Hisb' : is_bound_port aa ab a1 a2 g' = true). { exact Hib'. }
        unfold t_step in Hy.
        rewrite Hfar' in Hy.
        simpl in Hy.
        rewrite Hisb' in Hy.
        simpl in Hy.
        exists g'.
        split; [reflexivity | split; [exact Hisb' | exact Hy]].
      + exfalso.
        assert (Hfar' : far_endpoint A N y = Some g'). { exact Hfe'. }
        assert (Hisb' : is_bound_port aa ab a1 a2 g' = false). { exact Hib'. }
        unfold t_step in Hy.
        rewrite Hfar' in Hy.
        simpl in Hy.
        rewrite Hisb' in Hy.
        simpl in Hy. discriminate Hy.
    - exfalso.
      assert (Hfar' : far_endpoint A N y = None). { exact Hfe'. }
      unfold t_step in Hy.
      rewrite Hfar' in Hy.
      simpl in Hy. discriminate Hy. }
  destruct Hfx as [f [Hxfe [Hxfb Hxfz]]].
  destruct Hfy as [f' [Hyfe [Hyfb Hyfz]]].
  assert (Hff : f = f').
  { exact (wire_partner_inj A Ar a1 a2 r Hneq Hconn z f f' Hxfz Hyfz). }
  subst f'.
  assert (Hxf : x <> f).
  { apply (t_far_distinct A Ar N Hwf x f). exact Hxfe. }
  assert (Hyf : y <> f).
  { apply (t_far_distinct A Ar N Hwf y f). exact Hyfe. }
  change (far_endpoint_in A (nt_links N) x = Some f) in Hxfe.
  change (far_endpoint_in A (nt_links N) y = Some f) in Hyfe.
  destruct (far_endpoint_in_Some A (nt_links N) x f Hxfe) as [lx [Hlx [Hlx_x Hlx_f]]].
  destruct (far_endpoint_in_Some A (nt_links N) y f Hyfe) as [ly [Hly [Hly_y Hly_f]]].
  assert (Hsame : lx = ly).
  { destruct (classic (lx = ly)) as [H|H].
    - exact H.
    - exfalso.
      apply (wf_ports Hwf f lx ly Hlx Hly H).
      split. { exact Hlx_f. } { exact Hly_f. } }
  subst ly.
  assert (Hxy : y = x \/ y = f).
  { apply (link_end_is_one_of_two A lx x f y Hlx_x Hlx_f Hxf). exact Hly_y. }
  destruct Hxy as [Hyx|Hyf'].
  - symmetry. exact Hyx.
  - exfalso. apply Hyf. exact Hyf'.
Qed.

(** A successful resolution from [b] to [q] traces a [t_chain] of boundary
    ports from [b] to a terminal boundary port [bterm] whose far endpoint is the
    external port [q]. *)
Lemma resolve_gives_t_chain (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (n : nat) (b q : port_ref)
      (Hres : resolve_wire_endpoint A Ar N a1 a2 r n b = Some q) :
  exists (tl : list port_ref) (bterm : port_ref),
    t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b (b :: tl)
    /\ t_last (b :: tl) = Some bterm
    /\ far_endpoint A N bterm = Some q
    /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false.
Proof.
  intros.
  generalize dependent q.
  generalize dependent b.
  induction n as [|n IH].
  - intros b q Hres.
    unfold resolve_wire_endpoint in Hres. simpl in Hres.
    discriminate Hres.
  - intros b q Hres.
    unfold resolve_wire_endpoint in Hres. simpl in Hres.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* far endpoint is a boundary port: follow its wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          - { (* Some f': continue the walk *)
              simpl in Hres.
              change (resolve_wire_endpoint A Ar N a1 a2 r n f' = Some q) in Hres.
              apply IH in Hres.
              destruct Hres as [tl [bterm [Htl [Hlast [Hfe_t Hnbterm]]]]].
              exists (f' :: tl), bterm.
              split.
              - apply (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b f' tl).
                + unfold t_step. simpl.
                  replace (far_endpoint A N b) with (Some f).
                  simpl.
                  rewrite Hib, Hwp.
                  simpl. reflexivity.
                + exact Htl.
              - split.
                + assert (Hne : (f' :: tl) <> nil). { intro H. discriminate H. }
                  rewrite (t_last_cons b (f' :: tl) Hne).
                  exact Hlast.
                + split.
                  * exact Hfe_t.
                  * exact Hnbterm. }
          - { (* no wire partner: the walk dangles *)
              simpl in Hres. discriminate Hres. } }
      * { (* far endpoint is not a boundary port: the walk terminates at b *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hqq. subst q.
          exists nil, b.
          split.
          - exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b).
          - split.
            + reflexivity.
            + split.
              * exact Hfe.
              * exact Hib. }
    + simpl in Hres. discriminate Hres.
Qed.

(** The hand-off-aware resolution walk from [b] to [q] is a [t_chain] from
    [b] ending at a terminal port [bterm]. Either [bterm]'s far endpoint is
    [q] itself (a non-bound port — the plain case), or [bterm]'s far endpoint
    is a hand-off terminal [f] (a bound port with no wire partner) and [q] is
    the freshened hand-off target of [f]. *)
Lemma resolve_ho_gives_t_chain (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) (b q : port_ref)
      (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some q) :
  exists (tl : list port_ref) (bterm : port_ref),
    t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b (b :: tl)
    /\ t_last (b :: tl) = Some bterm
    /\ ((far_endpoint A N bterm = Some q /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false) \/
        (exists f i c p, far_endpoint A N bterm = Some f
                  /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = true
                  /\ wire_partner_of A Ar a1 a2 r f = None
                  /\ bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i
                  /\ conn_of_bound A (ru_conn r) i = Some c
                  /\ In c (ru_conn r)
                  /\ handoff_port A c = Some p
                  /\ q = freshen_pr A N p)).
Proof.
  intros.
  generalize dependent q.
  generalize dependent b.
  induction n as [|n IH].
  - intros b q Hres.
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    discriminate Hres.
  - intros b q Hres.
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* far endpoint is a boundary port: follow its wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          - { (* Some f': continue the walk *)
              simpl in Hres.
              change (resolve_wire_endpoint_ho A Ar N a1 a2 r n f' = Some q) in Hres.
              apply IH in Hres.
              destruct Hres as [tl [bterm [Htl [Hlast Hfe_or]]]].
              exists (f' :: tl), bterm.
              split.
              - apply (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b f' tl).
                + unfold t_step. simpl.
                  replace (far_endpoint A N b) with (Some f).
                  simpl.
                  rewrite Hib, Hwp.
                  simpl. reflexivity.
                + exact Htl.
              - split.
                + assert (Hne : (f' :: tl) <> nil). { intro H. discriminate H. }
                  rewrite (t_last_cons b (f' :: tl) Hne).
                  exact Hlast.
                + exact Hfe_or. }
          - (* no wire partner: hand-off terminal: the walk terminates at b *)
            destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) as [i|] eqn:Hbp.
            { (* Some i *)
              simpl in Hres.
              assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
              { exact (bound_pos_of_Some_range (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f i Hbp). }
              destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
              rewrite Hc in Hres. simpl in Hres.
              destruct (handoff_port A c) as [pr|] eqn:Hho.
              { (* Some pr: the resolution is Some (freshen_pr A N pr) *)
                simpl in Hres.
                injection Hres as Hqq. subst q.
                exists nil, b.
                split.
                { exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b). }
                { split.
                  { reflexivity. }
                  { right.
                    exists f. exists i. exists c. exists pr.
                    split. { exact Hfe. }
                    split. { exact Hib. }
                    split. { exact Hwp. }
                    split. { exact Hbp. }
                    split. { exact Hc. }
                    split. { exact Hcin. }
                    split. { exact Hho. }
                    { reflexivity. } } } }
              { (* None: the resolution is None *)
                simpl in Hres. discriminate Hres. } }
            { (* None: the resolution is None *)
              simpl in Hres. discriminate Hres. } }
      * { (* far endpoint is not a boundary port: the walk terminates at b *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hqq. subst q.
          exists nil, b.
          split.
          - exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b).
          - split.
            + reflexivity.
            + left.
              split. { exact Hfe. }
              { exact Hib. } }
    + simpl in Hres. discriminate Hres.
Qed.


(** The wire partner of the boundary port at position [i] of the wire
    connection [(EpBound i, EpBound j)] is the boundary port at position [j]:
    the lookup finds the unique connection carrying [i] (which is the wire
    itself, by the boundary-coverage matching) and returns the other end. *)
Lemma wire_partner_of_bound_pos (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A) (Hc : In c (ru_conn r))
      (i j : nat) (Hwp : wire_positions A c = Some (i, j))
      (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) :
  wire_partner_of A Ar a1 a2 r (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i)
    = Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j).
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  change (i < aa + ab) in Hi.
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  change (wire_partner_of A Ar a1 a2 r bi = Some bj).
  unfold wire_partner_of.
  (* Reduce the nested match by rewriting each scrutinee to a constructor.
     The goal's scrutinees use the full [Ar (fst (ru_lhs r))] expressions, so
     state the hypotheses with those exact expressions (bridging the [aa]/[ab]
     aliases by [change]) to keep [rewrite] matching exact. *)
  assert (Hbpi_i : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 bi = Some i).
  { change (bound_pos_of aa ab a1 a2 bi = Some i).
    exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq i Hi). }
  rewrite Hbpi_i.
  simpl.
  destruct (conn_of_bound A (ru_conn r) i) as [c0|] eqn:Hcob.
  + (* c0 carries position i; it is the wire c itself *)
    assert (Hc0c : c0 = c).
    { unfold conn_of_bound in Hcob.
      assert (Hc0in : In c0 (ru_conn r)).
      { apply (proj1 (find_some _ _ Hcob)). }
      assert (Hc0cb : conn_contains_bound A c0 i = true).
      { apply (proj2 (find_some _ _ Hcob)). }
      exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c0 c
             Hc0in Hc i
             (conn_contains_bound_In_seg A c0 i Hc0cb)
             (conn_contains_bound_In_seg A c i (proj1 (wire_positions_contains A c i j Hwp)))). }
    subst c0.
    rewrite Hwp.
    simpl.
    assert (Heq : port_ref_eqb bi (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = true).
    { change (port_ref_eqb bi bi = true).
      apply (proj2 (port_ref_eqb_spec bi bi)). reflexivity. }
    rewrite Heq.
    simpl.
    change (Some (bound_port_of_pos aa ab a1 a2 j) = Some bj).
    reflexivity.
  + (* None branch: contradicts the boundary-coverage guarantee *)
    destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
      as [c' [Hc'eq _]].
    rewrite Hcob in Hc'eq.
    discriminate Hc'eq.
Qed.

(** Unpacking a non-base [t_chain]: the first step and the tail chain. *)
Lemma t_chain_cons_decomp (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b b1 : port_ref) (tl' : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b (b :: b1 :: tl') ->
  t_step A Ar N a1 a2 r aa ab b = Some b1 /\
  t_chain A Ar N a1 a2 r aa ab b1 (b1 :: tl').
Proof.
  inversion 1. subst b1 tl'. split; assumption.
Qed.

(** A [t_chain] list is never empty (it always starts with its head port). *)
Lemma t_chain_nonempty (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l -> l <> nil.
Proof.
  intro Hchain.
  destruct l as [|h t].
  - inversion Hchain.
  - intro Heq. inversion Heq.
Qed.

(** Prepending a valid first step to a [t_chain] yields a [t_chain] from the
    new head. *)
Lemma t_chain_extend_front (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b b' : port_ref) (l' : list port_ref) :
  t_step A Ar N a1 a2 r aa ab b = Some b' ->
  t_chain A Ar N a1 a2 r aa ab b' l' ->
  t_chain A Ar N a1 a2 r aa ab b (b :: l').
Proof.
  intros Hstep Hchain.
  inversion Hchain as [Hsub | b_next tl Hstep'' Htail''].
  - subst l'. exact (tc_cons A Ar N a1 a2 r aa ab b b' nil Hstep (tc_base A Ar N a1 a2 r aa ab b')).
  - subst l'. exact (tc_cons A Ar N a1 a2 r aa ab b b' (b_next :: tl) Hstep
                      (tc_cons A Ar N a1 a2 r aa ab b' b_next tl Hstep'' Htail'')).
Qed.

(** Peeling the last element of a [t_chain] of length at least two: the last
    step, the penultimate port, and the shortened chain (whose last element is
    the penultimate port). *)
Lemma t_chain_peel_last (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l ->
  1 < length l ->
  exists (prev last : port_ref) (l_mid : list port_ref),
    t_last l = Some last /\
    t_last l_mid = Some prev /\
    t_step A Ar N a1 a2 r aa ab prev = Some last /\
    t_chain A Ar N a1 a2 r aa ab b l_mid /\
    l = l_mid ++ last :: nil.
Proof.
  induction 1 as [| hd nxt rest Hstep Htail].
  - (* tc_base: l = hd :: nil, length = 1, contradicts 1 < 1 *)
    intros Hlen. exfalso. simpl in Hlen. lia.
  - (* tc_cons: l = hd :: nxt :: rest *)
    intros Hlen.
    destruct rest as [|b2 rest''].
    + (* rest = nil: l = [hd, nxt]; last = nxt, prev = hd, l_mid = [hd] *)
      exists hd, nxt, (hd :: nil).
      split. { simpl. reflexivity. }
      split. { simpl. reflexivity. }
      split. { exact Hstep. }
      split. { exact (tc_base A Ar N a1 a2 r aa ab hd). }
      simpl. reflexivity.
    + (* rest = b2 :: rest'': peel the tail chain by IH *)
      assert (Hrest_len : 1 < length (nxt :: b2 :: rest'')).
      { simpl. lia. }
      destruct (IHHtail Hrest_len) as [prev' [last' [l_mid' Hconj]]].
      destruct Hconj as [Hlast' [Hprev' [Hstep' [Hchain' Hdecomp']]]].
      exists prev', last', (hd :: l_mid').
      split.
      { rewrite (t_last_cons hd (nxt :: b2 :: rest'') (cons_ne_nil nxt (b2 :: rest''))). exact Hlast'. }
      split.
      { rewrite (t_last_cons hd l_mid' (t_chain_nonempty A Ar N a1 a2 r aa ab nxt l_mid' Hchain')). exact Hprev'. }
      split. { exact Hstep'. }
      split. { exact (t_chain_extend_front A Ar N a1 a2 r aa ab hd nxt l_mid' Hstep Hchain'). }
      change (hd :: nxt :: b2 :: rest'' = hd :: (l_mid' ++ last' :: nil)).
      f_equal. exact Hdecomp'.
Qed.

(** Characterizing a successful [t_step]: the far endpoint is a boundary port
    and the step lands on its wire partner. *)
Lemma t_step_Some_char (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b b1 : port_ref) :
  t_step A Ar N a1 a2 r aa ab b = Some b1 ->
  exists f, far_endpoint A N b = Some f /\
            is_bound_port aa ab a1 a2 f = true /\
            wire_partner_of A Ar a1 a2 r f = Some b1.
Proof.
  intro H.
  unfold t_step in H.
  destruct (far_endpoint A N b) as [f|] eqn:Hfe.
  - destruct (is_bound_port aa ab a1 a2 f) eqn:Hibp.
    + destruct (wire_partner_of A Ar a1 a2 r f) as [w|] eqn:Hwp.
      * injection H as Hw. subst w.
        exists f. repeat split; auto.
      * discriminate H.
    + discriminate H.
  - discriminate H.
Qed.

(** A port is never its own wire partner: the two boundary positions of a wire
    connection are distinct (irreflexivity), and distinct positions give
    distinct boundary ports. *)
Lemma wire_partner_distinct (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (x y : port_ref) :
  wire_partner_of A Ar a1 a2 r x = Some y -> x <> y.
Proof.
  intro Hwp.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  unfold wire_partner_of in Hwp.
  change (match bound_pos_of aa ab a1 a2 x with
          | None => None
          | Some i => match conn_of_bound A (ru_conn r) i with
                      | None => None
                      | Some c => match wire_positions A c with
                                  | None => None
                                  | Some (j, k) =>
                                      if port_ref_eqb x (bound_port_of_pos aa ab a1 a2 j)
                                      then Some (bound_port_of_pos aa ab a1 a2 k)
                                      else Some (bound_port_of_pos aa ab a1 a2 j)
                                  end
                      end
          end = Some y) in Hwp.
  destruct (bound_pos_of aa ab a1 a2 x) as [i|] eqn:Hbpx.
  - (* x is a boundary port at position i *)
    destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    + destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      * (* c is the wire (j, k); y is the boundary port at the other position *)
        assert (Hcin : In c (ru_conn r)).
        { unfold conn_of_bound in Hcob. apply (proj1 (find_some _ _ Hcob)). }
        assert (Hci : conn_contains_bound A c i = true).
        { unfold conn_of_bound in Hcob. apply (proj2 (find_some _ _ Hcob)). }
        assert (Hi : i < aa + ab).
        { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin i Hci). }
        assert (Hxi : x = bound_port_of_pos aa ab a1 a2 i).
        { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq x i Hi Hbpx). }
        (* the wire (j, k) is irreflexive: j <> k *)
        assert (Hjk : j <> k).
        { intro Heq.
          subst k.
          assert (Hirr : match c with (e1, e2) => e1 <> e2 end).
          { apply (conn_valid_irreflexive A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin). }
          destruct c as [e1 e2].
          change (e1 <> e2) in Hirr.
          destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
            simpl in Hwpc; try discriminate Hwpc.
          injection Hwpc as Hi1 Hi2. subst i1 i2.
          exfalso. apply Hirr. reflexivity. }
        (* the wire (j, k) contains i, so i = j or i = k *)
        assert (Hik : i = j \/ i = k).
        { unfold conn_contains_bound in Hci.
          destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
            simpl in Hci, Hwpc; try discriminate Hwpc.
          injection Hwpc as Hj1 Hk1. subst j k.
          apply (proj1 (orb_true_iff (Nat.eqb i1 i) (Nat.eqb i2 i))) in Hci.
          destruct Hci as [Hci|Hci].
          - apply (proj1 (Nat.eqb_eq i1 i)) in Hci. left. exact (eq_sym Hci).
          - apply (proj1 (Nat.eqb_eq i2 i)) in Hci. right. exact (eq_sym Hci). }
        destruct Hik as [Hij|Hik'].
        -- (* i = j: y = bound_port_of_pos k, and i <> k *)
          subst j.
          assert (Hik_neq : i <> k).
          { intro Heq. apply Hjk. exact Heq. }
          destruct (port_ref_eqb x (bound_port_of_pos aa ab a1 a2 i)) eqn:Heqj.
          *** (* condition true: y = bound_port_of_pos k *)
              injection Hwp as Hy. subst y.
              intro Hxy.
              apply Hik_neq.
              apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i k Hi
                     (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin k
                       (proj2 (wire_positions_contains A c i k Hwpc)))).
              subst x. exact Hxy.
          *** (* condition false: impossible since x = bound_port_of_pos i *)
              exfalso.
              rewrite Hxi in Heqj.
              assert (Ht : port_ref_eqb (bound_port_of_pos aa ab a1 a2 i) (bound_port_of_pos aa ab a1 a2 i) = true).
              { apply (proj2 (port_ref_eqb_spec _ _)). reflexivity. }
              rewrite Ht in Heqj. discriminate Heqj.
        -- (* i = k: y = bound_port_of_pos j, and i <> j *)
          subst k.
          assert (Hij_neq : i <> j).
          { intro Heq. apply Hjk. symmetry. exact Heq. }
          destruct (port_ref_eqb x (bound_port_of_pos aa ab a1 a2 j)) eqn:Heqj.
          *** (* condition true: impossible since x = bound_port_of_pos i <> bound_port_of_pos j *)
              exfalso.
              rewrite Hxi in Heqj.
              assert (Ht : port_ref_eqb (bound_port_of_pos aa ab a1 a2 i) (bound_port_of_pos aa ab a1 a2 j) = false).
              { destruct (port_ref_eqb (bound_port_of_pos aa ab a1 a2 i) (bound_port_of_pos aa ab a1 a2 j)) eqn:Hb.
                - exfalso.
                  apply (proj1 (port_ref_eqb_spec _ _)) in Hb.
                  apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i j Hi
                         (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin j
                           (proj1 (wire_positions_contains A c j i Hwpc)))) in Hb.
                  apply Hij_neq. exact Hb.
                - reflexivity. }
              rewrite Ht in Heqj. discriminate Heqj.
          *** (* condition false: y = bound_port_of_pos j *)
              injection Hwp as Hy. subst y.
              intro Hxy.
              apply Hij_neq.
              apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i j Hi
                     (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin j
                       (proj1 (wire_positions_contains A c j i Hwpc)))).
              subst x. exact Hxy.
      * inversion Hwp.
    + inversion Hwp.
  - inversion Hwp.
Qed.

(** A resolution walk that returns to its start through a wire partner is
    impossible: peeling both ends of the walk preserves the wire-closure and
    shortens it, descending to a self-partner or a self-far-endpoint. *)
Lemma w_closed_impossible (A : Type) (Ar : A -> nat) (N : Net A) (Hwf : well_formed A Ar N)
      (a1 a2 : nat) (Hneq : a1 <> a2) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (aa ab : nat) :
  forall (l : list port_ref) (b : port_ref) (last : port_ref),
    t_chain A Ar N a1 a2 r aa ab b l ->
    t_last l = Some last ->
    wire_partner_of A Ar a1 a2 r last = Some b ->
    False.
Proof.
  set (P := fun (n : nat) => forall (l' : list port_ref) (b : port_ref) (last : port_ref),
       length l' = n ->
       t_chain A Ar N a1 a2 r aa ab b l' ->
       t_last l' = Some last ->
       wire_partner_of A Ar a1 a2 r last = Some b -> False).
  intros l b last Hchain Hlast Hwp.
  refine (well_founded_induction (Nat.lt_wf 0) P _ (length l) l b last eq_refl Hchain Hlast Hwp).
  (* induction step *)
  intros n Hn l' b' last' Hlen' Hchain' Hlast' Hwp'.
  destruct l' as [| b0 rest].
  - (* l' = nil: a t_chain is never empty *)
    inversion Hchain'.
  - (* l' = b0 :: rest *)
    inversion Hchain' as [Hsub | b1 tl Hstep1 Htail1].
    + (* tc_base: b0 :: rest = b' :: nil, so l' = [b'], last' = b' *)
      subst b0 rest.
      simpl in Hlast'. injection Hlast' as Hbb. subst last'.
      apply (wire_partner_distinct A Ar a1 a2 r Hneq Hconn b' b' Hwp'). reflexivity.
    + (* tc_cons: b0 :: rest = b' :: b1 :: tl *)
      subst b0 rest.
      destruct tl as [| b2 tl''].
      * (* tl = nil: l' = [b', b1], last' = b1 *)
        simpl in Hlast'. injection Hlast' as Hb1. subst last'.
        destruct (t_step_Some_char A Ar N a1 a2 r aa ab b' b1 Hstep1) as [f [Hfe [Hibp Hwpf]]].
        assert (Hf_eq : f = b').
        { assert (Hsym : wire_partner_of A Ar a1 a2 r b1 = Some f).
          { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f b1 Hwpf). }
          injection (eq_trans (eq_sym Hsym) Hwp') as Hfb. exact Hfb. }
        subst f.
        apply (t_far_distinct A Ar N Hwf b' b' Hfe). reflexivity.
      * (* tl = b2 :: tl'': the main descent step. Peel the head b' and the
         last element last': the walk from b1 to the penultimate port prev is
         closed, because the step prev -> last' resolves through b' (both f2
         and b' are last''s wire partner), so far(prev) = b' = far(f1), giving
         prev = f1 and wp(prev) = wp(f1) = b1. *)
        assert (Hrest_len : 1 < length (b1 :: b2 :: tl'')).
        { simpl. lia. }
        destruct (t_chain_peel_last A Ar N a1 a2 r aa ab b1 (b1 :: b2 :: tl'') Htail1 Hrest_len)
          as [prev [last'' [l_mid [Hlast_rest [Hlast_mid [Hstep_prev [Hchain_mid Hdecomp]]]]]]].
        assert (Hlast'' : last'' = last').
        { rewrite (t_last_cons b' (b1 :: b2 :: tl'') (cons_ne_nil b1 (b2 :: tl''))) in Hlast'.
          rewrite Hlast_rest in Hlast'.
          injection Hlast' as Hll. exact Hll. }
        subst last''.
        destruct (t_step_Some_char A Ar N a1 a2 r aa ab b' b1 Hstep1) as [f1 [Hfe1 [Hib1 Hwpf1]]].
        destruct (t_step_Some_char A Ar N a1 a2 r aa ab prev last' Hstep_prev) as [f2 [Hfe2 [Hib2 Hwpf2]]].
        assert (Hwpb : wire_partner_of A Ar a1 a2 r b' = Some last').
        { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn last' b' Hwp'). }
        assert (Hf2 : f2 = b').
        { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn last' f2 b' Hwpf2 Hwpb). }
        subst f2.
        assert (Hfar_f1 : far_endpoint A N f1 = Some b').
        { exact (far_endpoint_sym A Ar N Hwf b' f1 Hfe1). }
        assert (Hprev : prev = f1).
        { apply (far_endpoint_same_far_eq A Ar N Hwf prev f1 b').
          exact Hfe2. exact Hfar_f1. }
        subst prev.
        assert (Hbound : 0 <= length l_mid < n).
        { rewrite Hdecomp in Hlen'.
          simpl in Hlen'.
          rewrite (length_app l_mid (last' :: nil)) in Hlen'.
          simpl in Hlen'. lia. }
        apply (Hn (length l_mid) Hbound l_mid b1 f1 eq_refl Hchain_mid Hlast_mid Hwpf1).
Qed.


(** A [t_chain] of length one is exactly its head port. *)
Lemma t_chain_len1 (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l -> length l = 1 -> l = b :: nil.
Proof.
  intros Hchain Hlen.
  inversion Hchain.
  - subst l. reflexivity.
  - subst l. exfalso. simpl in Hlen. lia.
Qed.

(** Decomposing a [t_chain] of length at least two into its first step and the
    remaining chain. *)
Lemma t_chain_head2 (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l -> 1 < length l ->
  exists (b1 : port_ref) (tl : list port_ref),
    l = b :: b1 :: tl /\
    t_step A Ar N a1 a2 r aa ab b = Some b1 /\
    t_chain A Ar N a1 a2 r aa ab b1 (b1 :: tl).
Proof.
  intros Hchain Hlen.
  inversion Hchain as [Hsub | b1 tl Hstep Htail].
  - subst l. exfalso. simpl in Hlen. lia.
  - subst l. exists b1, tl. split; auto.
Qed.

(** The resolution chains of two wire partners never meet: if both reached the
    same boundary port, peeling the last step of each chain (or observing the
    self-link when one chain has length two) yields a shorter pair of wire
    partners with the same property, descending to a self-partner or a
    self-link. The measure is [k + m + max k m] on the two chain lengths. *)
Lemma wire_partner_chains_disjoint (A : Type) (Ar : A -> nat) (N : Net A)
      (Hwf : well_formed A Ar N)
      (a1 a2 : nat) (Hneq : a1 <> a2) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)) :
  forall (u v : port_ref) (Huv : wire_partner_of A Ar a1 a2 r u = Some v)
         (k m : nat),
    ~ exists (t : port_ref) (lu lv : list port_ref),
        t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u lu /\ t_last lu = Some t /\ length lu = S k /\
        t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v lv /\ t_last lv = Some t /\ length lv = S m.
Proof.
  set (M := fun (k m : nat) => k + m + max k m).
  set (P := fun (mm : nat) => forall (k m : nat), M k m = mm ->
        forall (u v : port_ref) (Huv : wire_partner_of A Ar a1 a2 r u = Some v),
        ~ exists (t : port_ref) (lu lv : list port_ref),
            t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u lu /\ t_last lu = Some t /\ length lu = S k /\
            t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v lv /\ t_last lv = Some t /\ length lv = S m).
  intros u v Huv k m Hexists.
  refine (well_founded_induction (Nat.lt_wf 0) P _ (M k m) k m eq_refl u v Huv Hexists).
  (* induction step: a strictly smaller measure cannot host such a pair *)
  intros mm Hlt k' m' Hk'm' u' v' Huv'.
  intro Hexists'.
  destruct Hexists' as [t [lu [lv [Hlu [Hlulu [Hlenlu [Hlv [Hlvlv Hlenlv]]]]]]]].
  assert (Hwpv : wire_partner_of A Ar a1 a2 r v' = Some u').
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn u' v' Huv'). }
  destruct k' as [| [|k2'']].
  { (* ===== k' = 0: lu = [u'], so t = u' ===== *)
    assert (Hlu1 : lu = u' :: nil).
    { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu).
      change (length lu = 1) in Hlenlu. exact Hlenlu. }
    subst lu.
    simpl in Hlulu. injection Hlulu as Htu. subst t.
    destruct m' as [|m1'].
    { (* ---- m' = 0: lv = [v'], t = v' = u': a self-partner ---- *)
      assert (Hlv1 : lv = v' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv).
        change (length lv = 1) in Hlenlv. exact Hlenlv. }
      subst lv.
      simpl in Hlvlv. injection Hlvlv as Htv. subst v'.
      apply (wire_partner_distinct A Ar a1 a2 r Hneq Hconn u' u' Huv'). reflexivity. }
    { (* ---- m' >= 1 ---- *)
      destruct m1' as [|m3'].
      { (* m' = 1: lv = [v', u']; the step v' -> u' resolves through v' itself *)
        assert (Hlv_len : 1 < length lv).
        { change (length lv = 2) in Hlenlv. lia. }
        destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [s1 [rest5 [Hlv_shape [Hstep_v Hchain_s1]]]].
        subst lv.
        destruct rest5 as [|x rest6].
        { (* rest5 = nil: lv = v' :: s1 :: nil, length 2 *)
          simpl in Hlvlv. injection Hlvlv as Hs1u. subst s1.
          destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' u' Hstep_v)
            as [f [Hfe [Hib Hwpf]]].
          assert (Hfv : f = v').
          { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn u' f v' Hwpf Hwpv). }
          subst f.
          apply (t_far_distinct A Ar N Hwf v' v' Hfe). reflexivity. }
        { (* rest5 = x :: rest6: length >= 3 contradicts length 2 *)
          exfalso. simpl in Hlenlv. lia. } }
      { (* m' >= 2: descend to (S m3', 1) *)
        assert (Hlv_len : 1 < length lv).
        { change (length lv = S (S (S m3'))) in Hlenlv. lia. }
        destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [prev [last [lmid [Hlast_lv [Hlast_lmid [Hstep_prev [Hchain_lmid Hdecomp]]]]]]].
        assert (Hlast_u : last = u').
        { pose proof (eq_trans (eq_sym Hlast_lv) Hlvlv) as Hsu.
          injection Hsu as Hll. exact Hll. }
        subst last.
        destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) prev u' Hstep_prev)
          as [g [Hfe_g [Hib_g Hwp_g]]].
        assert (Hg : g = v').
        { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn u' g v' Hwp_g Hwpv). }
        subst g.
        destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [s1 [rest5 [Hlv_shape [Hstep_v Hchain_s1]]]].
        rewrite Hlv_shape in Hlvlv.
        rewrite Hlv_shape in Hlenlv.
        destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' s1 Hstep_v)
          as [f [Hfe_f [Hib_f Hwp_f]]].
        assert (Hprev_f : prev = f).
        { apply (far_endpoint_same_far_eq A Ar N Hwf prev f v').
          exact Hfe_g. exact (far_endpoint_sym A Ar N Hwf v' f Hfe_f). }
        subst prev.
        assert (Hwp_s1 : wire_partner_of A Ar a1 a2 r s1 = Some f).
        { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f s1 Hwp_f). }
        assert (Htstep_f : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f = Some u').
        { unfold t_step. simpl.
          assert (Hfe_fv : far_endpoint A N f = Some v').
          { exact (far_endpoint_sym A Ar N Hwf v' f Hfe_f). }
          rewrite Hfe_fv.
          assert (Hib_v : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 v' = true).
          { exact (wire_partner_Some_is_bound A Ar a1 a2 r Hneq Hconn u' v' Huv'). }
          rewrite Hib_v.
          rewrite Hwpv.
          simpl. reflexivity. }
        assert (Hchain_f : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f (f :: u' :: nil)).
        { exact (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f u' nil Htstep_f
                        (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u')). }
        assert (Hbound : 0 <= M (S m3') 1 < mm).
        { rewrite <- Hk'm'. cbn. lia. }
        apply (Hlt (M (S m3') 1) Hbound (S m3') 1 eq_refl s1 f Hwp_s1).
        exists u', (s1 :: rest5), (f :: u' :: nil).
        split. { exact Hchain_s1. }
        split.
        { rewrite <- (t_last_cons v' (s1 :: rest5) (cons_ne_nil s1 rest5)).
          exact Hlvlv. }
        split.
        { simpl in Hlenlv. injection Hlenlv as Hll.
          simpl. rewrite Hll. reflexivity. }
        split. { exact Hchain_f. }
        split. { simpl. reflexivity. }
        { simpl. reflexivity. } } } }
  { (* ===== k' = 1: lu = [u', p1], so t = p1 ===== *)
    assert (Hlu_len : 1 < length lu).
    { change (length lu = 2) in Hlenlu. lia. }
    destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu Hlu_len)
      as [p1 [rest1 [Hlu_shape [Hstep_u Hchain_p1]]]].
    subst lu.
    destruct rest1 as [|x rest2].
    { (* rest1 = nil: lu = u' :: p1 :: nil, length 2 *)
      simpl in Hlulu. injection Hlulu as Hp1t. subst t.
      destruct m' as [|m1'].
      { (* m' = 0: lv = [v'], t = v' = p1; step u' -> v' resolves through u' *)
        assert (Hlv1 : lv = v' :: nil).
        { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv).
          change (length lv = 1) in Hlenlv. exact Hlenlv. }
        subst lv.
        simpl in Hlvlv. injection Hlvlv as Hvp1. subst v'.
        destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' p1 Hstep_u)
          as [f [Hfe [Hib Hwpf]]].
        assert (Hfu : f = u').
        { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn p1 f u' Hwpf Huv'). }
        subst f.
        apply (t_far_distinct A Ar N Hwf u' u' Hfe). reflexivity. }
      { (* m' >= 1: peel the last step of lv; it lands on p1, so (u', v') descends to (0, m1') *)
        assert (Hlv_len : 1 < length lv).
        { change (length lv = S (S m1')) in Hlenlv. lia. }
        destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [prev [last [lmid [Hlast_lv [Hlast_lmid [Hstep_prev [Hchain_lmid Hdecomp]]]]]]].
        assert (Hlast_p1 : last = p1).
        { rewrite Hlast_lv in Hlvlv. injection Hlvlv as Hll. exact Hll. }
        subst last.
        assert (Hprev_u : prev = u').
        { exact (eq_sym (t_step_pre_unique A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) Hneq Hwf Hconn u' prev p1 Hstep_u Hstep_prev)). }
        subst prev.
        assert (Hbound : 0 <= M 0 m1' < mm).
        { rewrite <- Hk'm'. cbn. lia. }
        apply (Hlt (M 0 m1') Hbound 0 m1' eq_refl u' v' Huv').
        exists u', (u' :: nil), lmid.
        split. { exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u'). }
        split. { simpl. reflexivity. }
        split. { simpl. reflexivity. }
        split. { exact Hchain_lmid. }
        split. { exact Hlast_lmid. }
        { change (length lmid = S m1').
          rewrite Hdecomp in Hlenlv.
          simpl in Hlenlv.
          rewrite (length_app lmid (p1 :: nil)) in Hlenlv.
          simpl in Hlenlv. lia. } } }
    { (* rest1 = x :: rest2: length >= 3 contradicts length 2 *)
      exfalso. simpl in Hlenlu. lia. } }
  { (* ===== k' >= 2 ===== *)
    assert (Hlu_len : 1 < length lu).
    { change (length lu = S (S (S k2''))) in Hlenlu. lia. }
    destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu Hlu_len)
      as [pu [lu_last [lmid_u [Hlast_lu [Hlast_lmid_u [Hstep_pu [Hchain_lmid_u Hdecomp_u]]]]]]].
    destruct m' as [|m1'].
    { (* m' = 0: lv = [v'], t = v'; peel gives (p1, f) descending to (S k2'', 1) *)
      assert (Hlv1 : lv = v' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv).
        change (length lv = 1) in Hlenlv. exact Hlenlv. }
      subst lv.
      simpl in Hlvlv. injection Hlvlv as Hvt. subst t.
      assert (Hlu_last_v : lu_last = v').
      { pose proof (eq_trans (eq_sym Hlast_lu) Hlulu) as Hsu. injection Hsu as Hll. exact Hll. }
      subst lu_last.
      destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) pu v' Hstep_pu)
        as [g [Hfe_g [Hib_g Hwp_g]]].
      assert (Hg : g = u').
      { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn v' g u' Hwp_g Huv'). }
      subst g.
      destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu Hlu_len)
        as [p1 [rest1 [Hlu_shape [Hstep_u Hchain_p1]]]].
      rewrite Hlu_shape in Hlulu.
      rewrite Hlu_shape in Hlenlu.
      subst lu.
      destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' p1 Hstep_u)
        as [f [Hfe_f [Hib_f Hwp_f]]].
      assert (Hpu_f : pu = f).
      { apply (far_endpoint_same_far_eq A Ar N Hwf pu f u').
        exact Hfe_g.
        exact (far_endpoint_sym A Ar N Hwf u' f Hfe_f). }
      subst pu.
      assert (Hwp_p1 : wire_partner_of A Ar a1 a2 r p1 = Some f).
      { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f p1 Hwp_f). }
      assert (Htstep_f : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f = Some v').
      { unfold t_step. simpl.
        assert (Hfe_fu : far_endpoint A N f = Some u').
        { exact (far_endpoint_sym A Ar N Hwf u' f Hfe_f). }
        rewrite Hfe_fu.
        assert (Hib_u : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 u' = true).
        { exact (wire_partner_Some_is_bound A Ar a1 a2 r Hneq Hconn v' u' Hwpv). }
        rewrite Hib_u.
        rewrite Huv'.
        simpl. reflexivity. }
      assert (Hchain_f : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f (f :: v' :: nil)).
      { exact (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f v' nil Htstep_f
                      (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v')). }
      assert (Hbound : 0 <= M (S k2'') 1 < mm).
      { rewrite <- Hk'm'. cbn. lia. }
      apply (Hlt (M (S k2'') 1) Hbound (S k2'') 1 eq_refl p1 f Hwp_p1).
      exists v', (p1 :: rest1), (f :: v' :: nil).
      split. { exact Hchain_p1. }
      split.
      { rewrite <- (t_last_cons u' (p1 :: rest1) (cons_ne_nil p1 rest1)).
        exact Hlulu. }
      split.
      { change (length (p1 :: rest1) = S (S k2'')).
        simpl in Hlenlu. injection Hlenlu as Hll.
        simpl. rewrite Hll. reflexivity. }
      split. { exact Hchain_f. }
      split. { simpl. reflexivity. }
      { simpl. reflexivity. } }
    { (* m' >= 1: peel the last step of both; they land on the same port, (u', v') descends *)
      assert (Hlv_len : 1 < length lv).
      { change (length lv = S (S m1')) in Hlenlv. lia. }
      destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
        as [pv [lv_last [lmid_v [Hlast_lv [Hlast_lmid_v [Hstep_pv [Hchain_lmid_v Hdecomp_v]]]]]]].
      assert (Hlu_last_eq : lu_last = lv_last).
      { rewrite Hlast_lu in Hlulu. rewrite Hlast_lv in Hlvlv.
        injection Hlulu as Hll. subst lu_last.
        injection Hlvlv as Hll2. exact (eq_sym Hll2). }
      subst lv_last.
      assert (Hpu_pv : pu = pv).
      { apply (t_step_pre_unique A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) Hneq Hwf Hconn pu pv lu_last Hstep_pu Hstep_pv). }
      subst pv.
      assert (Hbound : 0 <= M (S k2'') m1' < mm).
      { rewrite <- Hk'm'.
        change (0 <= S k2'' + m1' + max (S k2'') m1' < S (S k2'') + S m1' + max (S (S k2'')) (S m1')).
        lia. }
      apply (Hlt (M (S k2'') m1') Hbound (S k2'') m1' eq_refl u' v' Huv').
      exists pu, lmid_u, lmid_v.
      split. { exact Hchain_lmid_u. }
      split. { exact Hlast_lmid_u. }
      split.
      { change (length lmid_u = S (S k2'')).
        rewrite Hdecomp_u in Hlenlu.
        simpl in Hlenlu.
        rewrite (length_app lmid_u (lu_last :: nil)) in Hlenlu.
        simpl in Hlenlu. lia. }
      split. { exact Hchain_lmid_v. }
      split. { exact Hlast_lmid_v. }
      { change (length lmid_v = S m1').
        rewrite Hdecomp_v in Hlenlv.
        simpl in Hlenlv.
        rewrite (length_app lmid_v (lu_last :: nil)) in Hlenlv.
        simpl in Hlenlv. lia. } } }
Qed.

(** The two ends of a materialized wire link are distinct. If they coincided,
    the two resolution chains — one from each of the wire's boundary positions,
    which are wire partners — would both terminate at a port whose far endpoint
    is that common end. By [far_endpoint_same_far_eq] the two terminal ports
    coincide, so the two wire partners' [t_chain]s meet, contradicting
    [wire_partner_chains_disjoint]. *)
Lemma wire_link_ends_distinct (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (c : connection A) (Hc : In c (ru_conn r))
      (l : port_ref * port_ref) (Hl : wire_link A Ar N a1 a2 r c = Some l) :
  fst l <> snd l.
Proof.
  intro Heq.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i [j [qi [qj [Hwp [Hfe1 [Hfe2 Hlmk]]]]]]].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  assert (Hqiqj : qi = qj).
  { rewrite Hlmk in Heq.
    unfold mk_link in Heq.
    destruct (PortRefOrder.leb qi qj) eqn:Hleb.
    { simpl in Heq. exact Heq. }
    { simpl in Heq. exact (eq_sym Heq). } }
  subst qj.
  (* bi and bj are wire partners. *)
  assert (Hi : i < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc i
           (proj1 (wire_positions_contains A c i j Hwp))). }
  assert (Hwpb : wire_partner_of A Ar a1 a2 r bi = Some bj).
  { exact (wire_partner_of_bound_pos A Ar a1 a2 r Hneq Hconn c Hc i j Hwp Hi). }
  (* Each _ho resolution is either plain or a fresh hand-off target. *)
  pose proof (resolve_ho_split A Ar N a1 a2 r (aa + ab) bi qi Hfe1) as Hsplit_i.
  pose proof (resolve_ho_split A Ar N a1 a2 r (aa + ab) bj qi Hfe2) as Hsplit_j.
  destruct Hsplit_i as [Hfe1p|Hho_i].
  - (* bi resolves plainly to qi *)
    destruct Hsplit_j as [Hfe2p|Hho_j].
    + (* both plain: existing chain-disjointness argument *)
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bi qi Hfe1p) as Hch_i.
      destruct Hch_i as [tl_i [t_i [Hchain_i [Hlast_i [Hfe_t_i Hnb_i]]]]].
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bj qi Hfe2p) as Hch_j.
      destruct Hch_j as [tl_j [t_j [Hchain_j [Hlast_j [Hfe_t_j Hnb_j]]]]].
      assert (Htt : t_i = t_j).
      { apply (far_endpoint_same_far_eq A Ar N Hwf t_i t_j qi).
        exact Hfe_t_i. exact Hfe_t_j. }
      subst t_j.
      exfalso.
      apply (wire_partner_chains_disjoint A Ar N Hwf a1 a2 Hneq r Hconn bi bj Hwpb
             (length tl_i) (length tl_j)).
      exists t_i, (bi :: tl_i), (bj :: tl_j).
      split. { exact Hchain_i. }
      split. { exact Hlast_i. }
      split. { simpl. reflexivity. }
      split. { exact Hchain_j. }
      split. { exact Hlast_j. }
      { simpl. reflexivity. }
    + (* bj resolves to a fresh hand-off target: qi is freshened,
         but also a far endpoint in N (from the plain resolution of bi) *)
      destruct Hho_j as [prj [Hhj Heq_pho_j]].
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bi qi Hfe1p) as Hch_i.
      destruct Hch_i as [tl_i [t_i [Hchain_i [Hlast_i [Hfe_t_i Hnb_i]]]]].
      pose proof (far_endpoint_in_Some A (nt_links N) t_i qi Hfe_t_i) as Hlink.
      destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
      destruct qi as [y q].
      pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
      exfalso.
      symmetry in Heq_pho_j.
      exact (freshen_pr_not_agent_of_N A N prj y q Heq_pho_j Hhasa).
  - (* bi resolves to a fresh hand-off target *)
    destruct Hsplit_j as [Hfe2p|Hho_j].
    + (* symmetric: qi is freshened (from bi) but a far endpoint in N (from bj) *)
      destruct Hho_i as [pri [Hhi Heq_pho_i]].
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bj qi Hfe2p) as Hch_j.
      destruct Hch_j as [tl_j [t_j [Hchain_j [Hlast_j [Hfe_t_j Hnb_j]]]]].
      pose proof (far_endpoint_in_Some A (nt_links N) t_j qi Hfe_t_j) as Hlink.
      destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
      destruct qi as [y q].
      pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
      exfalso.
      symmetry in Heq_pho_i.
      exact (freshen_pr_not_agent_of_N A N pri y q Heq_pho_i Hhasa).
    + (* both hand-off: both resolutions reach hand-off terminals producing qi;
          the two t-chains (from wire partners bi and bj) would end at the same
          port, contradicting chain disjointness *)
      pose proof (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn (aa + ab) bi qi Hfe1) as Hch_i.
      destruct Hch_i as [tl_i [t_i [Hchain_i [Hlast_i Hdisj_i]]]].
      pose proof (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn (aa + ab) bj qi Hfe2) as Hch_j.
      destruct Hch_j as [tl_j [t_j [Hchain_j [Hlast_j Hdisj_j]]]].
      destruct Hdisj_i as [Hpi | Hho_i'].
      { (* bi's chain ends plainly at qi: qi is a far endpoint in N, but freshened *)
        destruct Hpi as [Hfe_t_i Hnb_i].
        destruct Hho_i as [pri [Hhi Heq_pho_i]].
        pose proof (far_endpoint_in_Some A (nt_links N) t_i qi Hfe_t_i) as Hlink.
        destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
        destruct qi as [y q].
        pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
        exfalso.
        symmetry in Heq_pho_i.
        exact (freshen_pr_not_agent_of_N A N pri y q Heq_pho_i Hhasa). }
      { (* bi's chain ends at a hand-off terminal f1 *)
        destruct Hho_i' as [f1 [i1 [c1 [p1 [Hfe1_t [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hhop1 Heq1]]]]]]]]]]].
        destruct Hdisj_j as [Hpj | Hho_j'].
        { (* bj's chain ends plainly at qi: symmetric contradiction *)
          destruct Hpj as [Hfe_t_j Hnb_j].
          destruct Hho_j as [prj [Hhj Heq_pho_j]].
          pose proof (far_endpoint_in_Some A (nt_links N) t_j qi Hfe_t_j) as Hlink.
          destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
          destruct qi as [y q].
          pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
          exfalso.
          symmetry in Heq_pho_j.
          exact (freshen_pr_not_agent_of_N A N prj y q Heq_pho_j Hhasa). }
        { (* both chains end at hand-off terminals f1, f2 *)
          destruct Hho_j' as [f2 [i2 [c2 [p2 [Hfe2_t [Hib2 [Hwp2 [Hbp2 [Hcb2 [Hcin2 [Hhop2 Heq2]]]]]]]]]]].
          (* qi = freshen_pr A N p1 = freshen_pr A N p2: p1 = p2 *)
          rewrite Heq1 in Heq2.
          apply (freshen_pr_inj A N p1 p2) in Heq2. subst p2.
          (* same hand-off port at positions i1, i2: i1 = i2 *)
          assert (Hii : i1 = i2).
          { exact (handoff_ports_distinct_positions A Ar r Hconn Hrhs i1 i2 c1 c2
                   Hcb1 Hcb2 Hcin1 Hcin2 p1 p1 Hhop1 Hhop2 eq_refl). }
          subst i2.
          (* f1 = f2 = bound_port_of_pos i1 *)
          assert (Hi1 : i1 < aa + ab).
          { exact (bound_pos_of_Some_range aa ab a1 a2 f1 i1 Hbp1). }
          assert (Hf1 : f1 = bound_port_of_pos aa ab a1 a2 i1).
          { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f1 i1 Hi1 Hbp1). }
          assert (Hf2 : f2 = bound_port_of_pos aa ab a1 a2 i1).
          { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f2 i1 Hi1 Hbp2). }
          subst f1 f2.
          (* both chains end at the same port *)
          assert (Htt : t_i = t_j).
          { apply (far_endpoint_same_far_eq A Ar N Hwf t_i t_j
                   (bound_port_of_pos aa ab a1 a2 i1)).
            exact Hfe1_t. exact Hfe2_t. }
          subst t_j.
          exfalso.
          apply (wire_partner_chains_disjoint A Ar N Hwf a1 a2 Hneq r Hconn bi bj Hwpb
                 (length tl_i) (length tl_j)).
          exists t_i, (bi :: tl_i), (bj :: tl_j).
          split. { exact Hchain_i. }
          split. { exact Hlast_i. }
          split. { simpl. reflexivity. }
          split. { exact Hchain_j. }
          split. { exact Hlast_j. }
          { simpl. reflexivity. } } }
Qed.


(** Mirror step: if t_step p = Some q and p is a boundary port, then there is
   f with wire_partner_of q = Some f and t_step f = wire_partner_of p. *)
Lemma t_step_mirror (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (p q : port_ref)
      (Hstep : t_step A Ar N a1 a2 r aa ab p = Some q)
      (Hpbound : is_bound_port aa ab a1 a2 p = true) :
  exists f, wire_partner_of A Ar a1 a2 r q = Some f /\
            t_step A Ar N a1 a2 r aa ab f = wire_partner_of A Ar a1 a2 r p.
Proof.
  destruct (t_step_Some_char A Ar N a1 a2 r aa ab p q Hstep) as [f [Hfe [Hbound Hwp]]].
  exists f.
  split.
  - exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f q Hwp).
  - assert (Hfesym : far_endpoint A N f = Some p).
    { exact (far_endpoint_sym A Ar N Hwf p f Hfe). }
    change (t_step A Ar N a1 a2 r aa ab f = wire_partner_of A Ar a1 a2 r p).
    unfold t_step.
    rewrite Hfesym.
    cbn.
    rewrite Hpbound.
    reflexivity.
Qed.

(** The last element of a list is an element of the list. *)
Lemma t_last_In (l : list port_ref) (x : port_ref) : t_last l = Some x -> In x l.
Proof.
  induction l as [|h tl IH].
  - intro H. inversion H.
  - intro H. destruct tl as [|x' tl'].
    + simpl in H. injection H as Hh. subst h. left. reflexivity.
    + simpl in H. apply IH in H. right. exact H.
Qed.

(* A t_chain is a non-empty list. *)
(** Two t_chains ending at the same terminal port are comparable: one start
   lies in the other's chain. *)
Lemma t_chain_common_terminal (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (b1 b2 : port_ref) (l1 l2 : list port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l2)
      (t : port_ref) (Ht1 : t_last l1 = Some t) (Ht2 : t_last l2 = Some t) :
  (exists l, t_chain A Ar N a1 a2 r aa ab b1 l /\ In b2 l)
  \/ (exists l, t_chain A Ar N a1 a2 r aa ab b2 l /\ In b1 l).
Proof.
  set (P := fun (mm : nat) => forall (b1 b2 : port_ref) (l1 l2 : list port_ref)
        (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
        (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l2)
        (t : port_ref) (Ht1 : t_last l1 = Some t) (Ht2 : t_last l2 = Some t),
        length l1 + length l2 = mm ->
        (exists l, t_chain A Ar N a1 a2 r aa ab b1 l /\ In b2 l)
        \/ (exists l, t_chain A Ar N a1 a2 r aa ab b2 l /\ In b1 l)).
  refine (well_founded_induction (Nat.lt_wf 0) P _ (length l1 + length l2)
           b1 b2 l1 l2 Hc1 Hc2 t Ht1 Ht2 eq_refl).
  intros mm Hlt b1' b2' l1' l2' Hc1' Hc2' t' Ht1' Ht2' Hsum.
  destruct (classic (exists l, t_chain A Ar N a1 a2 r aa ab b1' l /\ In b2' l)) as [Hfwd|Hnfwd].
  { left. exact Hfwd. }
  destruct (classic (exists l, t_chain A Ar N a1 a2 r aa ab b2' l /\ In b1' l)) as [Hrev|Hnrev].
  { right. exact Hrev. }
  assert (Hlen1 : 1 < length l1').
  { assert (Hne1 : l1' <> nil).
    { exact (t_chain_nonempty A Ar N a1 a2 r aa ab b1' l1' Hc1'). }
    assert (Hge1 : 1 <= length l1').
    { destruct l1' as [|h ht].
      { exfalso. apply Hne1. reflexivity. }
      simpl. lia. }
    assert (Hneq1 : length l1' <> 1).
    { intro Heq.
      assert (Hl1 : l1' = b1' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r aa ab b1' l1' Hc1'). exact Heq. }
      subst l1'.
      simpl in Ht1'. injection Ht1' as Htb. subst t'.
      apply Hnrev.
      exists l2'. split. { exact Hc2'. }
      { exact (t_last_In l2' b1' Ht2'). } }
    lia. }
  assert (Hlen2 : 1 < length l2').
  { assert (Hne2 : l2' <> nil).
    { exact (t_chain_nonempty A Ar N a1 a2 r aa ab b2' l2' Hc2'). }
    assert (Hge2 : 1 <= length l2').
    { destruct l2' as [|h ht].
      { exfalso. apply Hne2. reflexivity. }
      simpl. lia. }
    assert (Hneq2 : length l2' <> 1).
    { intro Heq.
      assert (Hl2 : l2' = b2' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r aa ab b2' l2' Hc2'). exact Heq. }
      subst l2'.
      simpl in Ht2'. injection Ht2' as Htb. subst t'.
      apply Hnfwd.
      exists l1'. split. { exact Hc1'. }
      { exact (t_last_In l1' b2' Ht1'). } }
    lia. }
  destruct (t_chain_peel_last A Ar N a1 a2 r aa ab b1' l1' Hc1' Hlen1)
    as [p1 [last1 [lmid1 [Hlast_l1 [Hlast_mid1 [Hstep_p1 [Hchain_mid1 Hdecomp1]]]]]]].
  destruct (t_chain_peel_last A Ar N a1 a2 r aa ab b2' l2' Hc2' Hlen2)
    as [p2 [last2 [lmid2 [Hlast_l2 [Hlast_mid2 [Hstep_p2 [Hchain_mid2 Hdecomp2]]]]]]].
  assert (Hlast1t : last1 = t').
  { pose proof (eq_trans (eq_sym Hlast_l1) Ht1') as Hs. injection Hs as Hll. exact Hll. }
  assert (Hlast2t : last2 = t').
  { pose proof (eq_trans (eq_sym Hlast_l2) Ht2') as Hs. injection Hs as Hll. exact Hll. }
  subst last1 last2.
  assert (Hp : p1 = p2).
  { apply (t_step_pre_unique A Ar N a1 a2 r aa ab Hneq Hwf Hconn p1 p2 t').
    exact Hstep_p1. exact Hstep_p2. }
  subst p2.
  assert (Hbound : 0 <= length lmid1 + length lmid2 < mm).
  { rewrite Hdecomp1 in Hsum. rewrite Hdecomp2 in Hsum.
    rewrite (length_app lmid1 (t' :: nil)) in Hsum.
    rewrite (length_app lmid2 (t' :: nil)) in Hsum.
    simpl in Hsum. lia. }
  apply (Hlt (length lmid1 + length lmid2) Hbound b1' b2' lmid1 lmid2
         Hchain_mid1 Hchain_mid2 p1 Hlast_mid1 Hlast_mid2 eq_refl).
Qed.

(** If f lies in a t_chain l from b and t_step f = Some g, then either g is
   already in l, or f is the last element of l. *)
Lemma t_chain_step_in_or_last (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat) (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (f g : port_ref) (Hf : In f l) (Hstep : t_step A Ar N a1 a2 r aa ab f = Some g) :
  In g l \/ t_last l = Some f.
Proof.
  induction Hchain.
  - simpl.
    destruct Hf as [Hfb|Hftl].
    + subst f. right. reflexivity.
    + inversion Hftl.
  - destruct Hf as [Hfb|Hftl].
    + subst f.
      pose proof (eq_trans (eq_sym H) Hstep) as Hgg.
      injection Hgg as Hgb. subst g.
      left. right. left. reflexivity.
    + pose proof (IHHchain Hftl) as Hih.
      destruct Hih as [Hgin|Hflast].
      * left. right. exact Hgin.
      * right.
        rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)).
        exact Hflast.
Qed.

(** If f lies in a t_chain l from b, g = t_step f, and g is NOT in l, then f
   is the last element of l. *)
Lemma t_chain_last_of_not_in (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat) (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (f g : port_ref) (Hf : In f l) (Hstep : t_step A Ar N a1 a2 r aa ab f = Some g)
      (Hng : ~ In g l) :
  t_last l = Some f.
Proof.
  pose proof (t_chain_step_in_or_last A Ar N a1 a2 r aa ab b l Hchain f g Hf Hstep) as Hdisj.
  destruct Hdisj as [Hgin|Hflast].
  - exfalso. apply Hng. exact Hgin.
  - exact Hflast.
Qed.

(** If x is in a t_chain from b and t_step x = Some y, then there is a t_chain
   from b containing y. (We can "extend through" x to reach y.) *)
Lemma t_chain_extend_through (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l : list port_ref) (x y : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hx : In x l)
      (Hstep : t_step A Ar N a1 a2 r aa ab x = Some y) :
  exists l', t_chain A Ar N a1 a2 r aa ab b l' /\ In y l'.
Proof.
  induction Hchain.
  - (* tc_base: l = b :: nil *)
    simpl in Hx.
    destruct Hx as [Hxb|Hxnil].
    { subst x.
      exists (b :: y :: nil).
      split.
      { apply tc_cons. { exact Hstep. } { apply tc_base. } }
      { right. left. reflexivity. } }
    { exfalso. exact Hxnil. }
  - (* tc_cons: l = b :: b' :: tl; H : t_step b = Some b'; Hchain : t_chain b' (b' :: tl) *)
    simpl in Hx.
    destruct Hx as [Hxb|Hxtl].
    + (* x = b *)
      subst x.
      exists (b :: y :: nil).
      split.
      { apply tc_cons. { exact Hstep. } { apply tc_base. } }
      { right. left. reflexivity. }
    + (* x is in b' :: tl *)
      pose proof (IHHchain Hxtl) as Hih.
      destruct Hih as [l' [Hchain' Hyn]].
      exists (b :: l').
      split.
      { (* Need: t_chain b (b :: l'). From H : t_step b = Some b' and Hchain' : t_chain b' l'. *)
        inversion Hchain'.
        { subst l'. refine (tc_cons _ _ _ _ _ _ _ _ _ _ _ H Hchain'). }
        { subst l'. refine (tc_cons _ _ _ _ _ _ _ _ _ _ _ H Hchain'). } }
      { right. exact Hyn. }
Qed.

(** Mirror reachability: if v is in a t_chain from u, and all elements of the
   t_chain are boundary ports, then the partner of u is in a t_chain from the
   partner of v. (The mirror of a t_step path is a t_step path, reversed.) *)
Lemma t_step_mirror_reach (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (u v : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab u l)
      (Hvin : In v l)
      (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true)
      (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None) :
  exists pu pv l',
    wire_partner_of A Ar a1 a2 r u = Some pu /\
    wire_partner_of A Ar a1 a2 r v = Some pv /\
    t_chain A Ar N a1 a2 r aa ab pv l' /\ In pu l'.
Proof.
  induction Hchain.
  - (* tc_base: l = b :: nil *)
    simpl in Hvin.
    destruct Hvin as [Hvb|Hvnil].
    { subst v.
      destruct (wire_partner_of A Ar a1 a2 r b) as [pu|] eqn:Hwpu.
      { exists pu, pu, (pu :: nil).
        refine (conj _ (conj _ (conj _ _))).
        { reflexivity. }
        { reflexivity. }
        { apply tc_base. }
        { left. reflexivity. } }
      { exfalso.
        assert (Hin : In b (b :: nil)). { left. reflexivity. }
        exact (Hwire b Hin Hwpu). } }
    { exfalso. exact Hvnil. }
  - (* tc_cons: l = b :: b' :: tl; H : t_step b = Some b'; Hchain : t_chain b' (b' :: tl) *)
    simpl in Hvin.
    destruct Hvin as [Hvb|Hvtl].
    + (* v = b *)
      subst v.
      destruct (wire_partner_of A Ar a1 a2 r b) as [pu|] eqn:Hwpu.
      { exists pu, pu, (pu :: nil).
        refine (conj _ (conj _ (conj _ _))).
        { reflexivity. }
        { reflexivity. }
        { apply tc_base. }
        { left. reflexivity. } }
      { exfalso.
        assert (Hin : In b (b :: b' :: tl)). { left. reflexivity. }
        exact (Hwire b Hin Hwpu). }
    + (* v is in b' :: tl *)
      assert (Hbound_tl : forall z, In z (b' :: tl) -> is_bound_port aa ab a1 a2 z = true).
      { intros z Hz. apply (Hbound z). right. exact Hz. }
      assert (Hwire_tl : forall z, In z (b' :: tl) -> wire_partner_of A Ar a1 a2 r z <> None).
      { intros z Hz. apply (Hwire z). right. exact Hz. }
      pose proof (IHHchain Hvtl Hbound_tl Hwire_tl) as Hih.
      destruct Hih as [px [pv [l' [Hwpx [Hwpv [Hchain' Hpxin]]]]]].
      (* Hwpx : wire_partner_of b' = Some px *)
      (* Hwpv : wire_partner_of v = Some pv *)
      (* Hchain' : t_chain pv l' *)
      (* Hpxin : In px l' *)
      destruct (wire_partner_of A Ar a1 a2 r b) as [pu|] eqn:Hwpu.
      { assert (Hbin : In b (b :: b' :: tl)). { left. reflexivity. }
        pose proof (t_step_mirror A Ar N a1 a2 r aa ab Hneq Hwf Hconn b b' H
            (Hbound b Hbin)) as Hmirror.
        destruct Hmirror as [f [Hwpf Hstep_f]].
        rewrite Hwpf in Hwpx.
        injection Hwpx as Hfpx. subst f.
        rewrite Hwpu in Hstep_f.
        pose proof (t_chain_extend_through A Ar N a1 a2 r aa ab pv l' px pu Hchain' Hpxin Hstep_f) as Hext.
        destruct Hext as [l'' [Hc Hy]].
        exists pu, pv, l''.
        refine (conj _ (conj _ (conj _ _))).
        { reflexivity. }
        { exact Hwpv. }
        { exact Hc. }
        { exact Hy. } }
      { exfalso.
        assert (Hbin : In b (b :: b' :: tl)). { left. reflexivity. }
        exact (Hwire b Hbin Hwpu). }
Qed.

(** If t_step b = None, the only t_chain from b is b :: nil. *)
Lemma t_chain_stop (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hstep : t_step A Ar N a1 a2 r aa ab b = None) :
  l = b :: nil.
Proof.
  induction Hchain.
  - reflexivity.
  - exfalso.
    change (t_step A Ar N a1 a2 r aa ab b = Some b') in H.
    rewrite Hstep in H.
    discriminate.
Qed.

(** Two t_chains from the same start, both ending at terminals, end at the
   same terminal. (The t_step path is deterministic and has a unique end.) *)
Lemma t_chain_terminal_unique (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l1 l2 : list port_ref) (t1 t2 : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b l1)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b l2)
      (Hlast1 : t_last l1 = Some t1)
      (Hstep1 : t_step A Ar N a1 a2 r aa ab t1 = None)
      (Hlast2 : t_last l2 = Some t2)
      (Hstep2 : t_step A Ar N a1 a2 r aa ab t2 = None) :
  t1 = t2.
Proof.
  generalize dependent Hstep2.
  generalize dependent Hlast2.
  generalize dependent t2.
  generalize dependent Hc2.
  generalize dependent l2.
  induction Hc1.
  - (* l1 = b :: nil *)
    intros l2 Hc2 t2 Hlast2 Hstep2.
    assert (Ht1b : t1 = b).
    { unfold t_last in Hlast1. simpl in Hlast1.
      destruct t1 as [ta tp]. destruct b as [ba bp].
      inversion Hlast1. subst ta tp. reflexivity. }
    subst t1.
    assert (Hl2 : l2 = b :: nil).
    { apply (t_chain_stop A Ar N a1 a2 r aa ab b l2 Hc2). exact Hstep1. }
    subst l2.
    assert (Ht2b : t2 = b).
    { unfold t_last in Hlast2. simpl in Hlast2.
      destruct t2 as [u v]. destruct b as [ba bp].
      inversion Hlast2. subst u v. reflexivity. }
    subst t2.
    reflexivity.
  - intros l2 Hc2 t2 Hlast2 Hstep2.
    assert (Hlast1' : t_last (b' :: tl) = Some t1).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast1. exact Hlast1. }
    destruct l2 as [|h2 tl2].
    { exfalso. inversion Hc2. }
    { destruct tl2 as [|b'' tl'].
      { (* l2 = h2 :: nil *)
        inversion Hc2.
        subst h2.
        assert (Ht2b : t2 = b).
        { unfold t_last in Hlast2. simpl in Hlast2.
          destruct t2 as [u v]. destruct b as [ba bp].
          inversion Hlast2. subst u v. reflexivity. }
        subst t2.
        rewrite H in Hstep2. discriminate. }
      { (* l2 = h2 :: b'' :: tl' *)
        inversion Hc2.
        subst h2.
        subst b'0.
        assert (Hbb : b'' = b').
        { pose proof (eq_trans (eq_sym H2) H) as Htmp.
          destruct b'' as [bxa bxp]. destruct b' as [bpa bpb].
          inversion Htmp. subst bxa bxp. reflexivity. }
        subst b''.
        assert (Hlast2' : t_last (b' :: tl') = Some t2).
        { rewrite (t_last_cons b (b' :: tl') (cons_ne_nil b' tl')) in Hlast2.
          exact Hlast2. }
        apply (IHHc1 Hlast1' (b' :: tl') H4 t2 Hlast2' Hstep2). } }
Qed.

(** If b2 lies on a t_chain from b1 that ends at terminal bterm1, then any
   t_chain from b2 ending at a terminal bterm2 has bterm2 = bterm1. (The path
   from b2 is a suffix of the path from b1.) *)
Lemma t_chain_suffix_terminal (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b1 b2 : port_ref) (l l' : list port_ref) (bterm1 bterm2 : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b1 l)
      (Hlast : t_last l = Some bterm1)
      (Hstep1 : t_step A Ar N a1 a2 r aa ab bterm1 = None)
      (Hvin : In b2 l)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l')
      (Hlast2 : t_last l' = Some bterm2)
      (Hstep2 : t_step A Ar N a1 a2 r aa ab bterm2 = None) :
  bterm1 = bterm2.
Proof.
  generalize dependent Hstep2.
  generalize dependent Hlast2.
  generalize dependent bterm2.
  generalize dependent Hc2.
  generalize dependent l'.
  generalize dependent Hvin.
  generalize dependent b2.
  induction Hchain.
  - intros b2 Hvin l' Hc2 bterm2 Hlast2 Hstep2.
    assert (Ht1b : bterm1 = b).
    { unfold t_last in Hlast. simpl in Hlast.
      destruct bterm1 as [ta tp]. destruct b as [ba bp].
      inversion Hlast. subst ta tp. reflexivity. }
    subst bterm1.
    destruct Hvin as [Hvb|Hvnil].
    { subst b2.
      assert (Hlp : l' = b :: nil).
      { apply (t_chain_stop A Ar N a1 a2 r aa ab b l' Hc2). exact Hstep1. }
      subst l'.
      assert (Ht2b : bterm2 = b).
      { unfold t_last in Hlast2. simpl in Hlast2.
        destruct bterm2 as [u v]. destruct b as [ba bp].
        inversion Hlast2. subst u v. reflexivity. }
      subst bterm2.
      reflexivity. }
    { exfalso. inversion Hvnil. }
  - intros b2 Hvin l' Hc2 bterm2 Hlast2 Hstep2.
    assert (Hlast' : t_last (b' :: tl) = Some bterm1).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast. exact Hlast. }
    destruct Hvin as [Hvb|Hvtl].
    { (* b2 = b *)
      subst b2.
      assert (Hchain_full : t_chain A Ar N a1 a2 r aa ab b (b :: b' :: tl)).
      { refine (tc_cons _ _ _ _ _ _ _ _ _ _ _ H Hchain). }
      apply (t_chain_terminal_unique A Ar N a1 a2 r aa ab b (b :: b' :: tl) l'
             bterm1 bterm2 Hchain_full Hc2 Hlast Hstep1 Hlast2 Hstep2). }
    { (* In b2 (b' :: tl) *)
      apply (IHHchain Hlast' b2 Hvtl l' Hc2 bterm2 Hlast2 Hstep2). }
Qed.

(** If l1 is a t_chain from b1 ending at a terminal, then any element of any
   t_chain from b1 is also in l1. (l1 is the full t_step path from b1.) *)
Lemma t_chain_absorb (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b1 b2 : port_ref) (l l1 : list port_ref) (bterm1 : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
      (Hlast1 : t_last l1 = Some bterm1)
      (Hstep1 : t_step A Ar N a1 a2 r aa ab bterm1 = None)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b1 l)
      (Hvin : In b2 l) :
  In b2 l1.
Proof.
  generalize dependent Hstep1.
  generalize dependent Hlast1.
  generalize dependent bterm1.
  generalize dependent Hc1.
  generalize dependent l1.
  generalize dependent Hvin.
  generalize dependent b2.
  induction Hchain.
  - intros b2 Hvin l1 Hc1 bterm1 Hlast1 Hstep1.
    destruct Hvin as [Hvb|Hvnil].
    { subst b2.
      destruct l1 as [|h1 tl1].
      { exfalso. inversion Hc1. }
      { inversion Hc1.
        { left. reflexivity. }
        { left. reflexivity. } } }
    { exfalso. inversion Hvnil. }
  - intros b2 Hvin l1 Hc1 bterm1 Hlast1 Hstep1.
    destruct Hvin as [Hvb|Hvtl].
    { (* b2 = b *)
      subst b2.
      destruct l1 as [|h1 tl1].
      { exfalso. inversion Hc1. }
      { inversion Hc1.
        { left. reflexivity. }
        { left. reflexivity. } } }
    { (* In b2 (b' :: tl) *)
      destruct l1 as [|h1 tl1].
      { exfalso. inversion Hc1. }
      { destruct tl1 as [|b'' tl1'].
        { (* l1 = h1 :: nil *)
          inversion Hc1.
          subst h1.
          assert (Ht1b : bterm1 = b).
          { unfold t_last in Hlast1. simpl in Hlast1.
            destruct bterm1 as [ta tp]. destruct b as [ba bp].
            inversion Hlast1. subst ta tp. reflexivity. }
          subst bterm1.
          rewrite H in Hstep1. discriminate. }
        { (* l1 = h1 :: b'' :: tl1' *)
          inversion Hc1.
          subst h1.
          subst b'0.
          assert (Hbb : b'' = b').
          { pose proof (eq_trans (eq_sym H2) H) as Htmp.
            destruct b'' as [bxa bxp]. destruct b' as [bpa bpb].
            inversion Htmp. subst bxa bxp. reflexivity. }
          subst b''.
          assert (Hlast1' : t_last (b' :: tl1') = Some bterm1).
          { rewrite (t_last_cons b (b' :: tl1') (cons_ne_nil b' tl1')) in Hlast1.
            exact Hlast1. }
          assert (Hih : In b2 (b' :: tl1')).
          { apply (IHHchain b2 Hvtl (b' :: tl1') H4 bterm1 Hlast1' Hstep1). }
          right. exact Hih. } } }
Qed.

(** If b2 lies on a t_chain from b1, then resolve b1 = resolve b2 (both walk
   the same deterministic t_step path to the same terminal, hence the same
   far endpoint). *)
Lemma t_chain_same_resolve (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b1 b2 : port_ref) (l : list port_ref) (q1 q2 : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b1 l)
      (Hvin : In b2 l)
      (Hres1 : resolve_wire_endpoint A Ar N a1 a2 r n b1 = Some q1)
      (Hres2 : resolve_wire_endpoint A Ar N a1 a2 r n b2 = Some q2) :
  q1 = q2.
Proof.
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n b1 q1 Hres1)
    as [tl1 [bterm1 [Hc1 [Hlast1 [Hfe1 Hnb1]]]]].
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n b2 q2 Hres2)
    as [tl2 [bterm2 [Hc2 [Hlast2 [Hfe2 Hnb2]]]]].
  assert (Hstep1 : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) bterm1 = None).
  { unfold t_step. rewrite Hfe1. cbn. rewrite Hnb1. reflexivity. }
  assert (Hstep2 : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) bterm2 = None).
  { unfold t_step. rewrite Hfe2. cbn. rewrite Hnb2. reflexivity. }
  assert (Hvin1 : In b2 (b1 :: tl1)).
  { apply (t_chain_absorb A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r)))
         b1 b2 l (b1 :: tl1) bterm1 Hc1 Hlast1 Hstep1 Hchain Hvin). }
  assert (Hterm : bterm1 = bterm2).
  { apply (t_chain_suffix_terminal A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r)))
         b1 b2 (b1 :: tl1) (b2 :: tl2) bterm1 bterm2
         Hc1 Hlast1 Hstep1 Hvin1 Hc2 Hlast2 Hstep2). }
  subst bterm2.
  pose proof (eq_trans (eq_sym Hfe1) Hfe2) as Hqq.
  destruct q1 as [qa qp]. destruct q2 as [ra rp].
  inversion Hqq. subst ra rp. reflexivity.
Qed.

(** A wire-boundary position has a wire partner. *)
Lemma wire_bound_pos_has_partner (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (e : port_ref) :
  is_wire_bound_pos A Ar a1 a2 r e = true ->
  wire_partner_of A Ar a1 a2 r e <> None.
Proof.
  intro Hwb.
  unfold is_wire_bound_pos in Hwb.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|] eqn:Hbp.
  { destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    { destruct (is_wire_conn A c) eqn:Hwic.
      { intro Hnone.
        unfold wire_partner_of in Hnone.
        destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
        { rewrite Hbp in Hnone. rewrite Hcob in Hnone. rewrite Hwpc in Hnone.
          destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:Heq.
          { discriminate Hnone. }
          { discriminate Hnone. } }
        { destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
            simpl in Hwic; try inversion Hwic.
          simpl in Hwpc. discriminate Hwpc. } }
      { inversion Hwb. } }
    { inversion Hwb. } }
  { inversion Hwb. }
Qed.

(** All elements of a t_chain from a wire-boundary position are wire-boundary
   positions. (t_step only advances to wire partners of wire-boundary ports.) *)
Lemma t_chain_elems_wire_bound (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r b = true) :
  forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true.
Proof.
  induction Hchain.
  - intros x Hx. destruct Hx as [Hxb|Hxtl].
    { subst x. exact Hwb. }
    { inversion Hxtl. }
  - intros x Hx. destruct Hx as [Hxb|Hxtl].
    { subst x. exact Hwb. }
    { destruct (t_step_Some_char A Ar N a1 a2 r aa ab b b' H) as [f [Hfe [Hbound Hwp]]].
      assert (Hwbf : is_wire_bound_pos A Ar a1 a2 r f = true).
      { exact (wire_partner_Some_is_wire_bound A Ar a1 a2 r f b' Hwp). }
      assert (Hwbb : is_wire_bound_pos A Ar a1 a2 r b' = true).
      { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f b' Hwbf Hwp). }
      apply (IHHchain Hwbb). exact Hxtl. }
Qed.

(** A wire-boundary position is in particular a boundary position. *)
Lemma wire_bound_implies_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (e : port_ref) :
  is_wire_bound_pos A Ar a1 a2 r e = true ->
  is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = true.
Proof.
  intro H.
  unfold is_wire_bound_pos in H.
  unfold is_bound_port.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|].
  { reflexivity. }
  { inversion H. }
Qed.

(** Mirror argument: if wire-boundary ports [bx] and [cy] (positions of two
   wire connections) both resolve to the same external endpoint [pr], then
   their wire partners [bxp] and [cyp] also resolve to the same endpoint.
   The t_step walk from [bx] through [cy] mirrors to the t_step walk from
   [cyp] through [bxp]. *)
Lemma mirror_other_ends_equal (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (bx bxp cy cyp : port_ref) (pr qxp qyp : port_ref)
      (Hwpb : wire_partner_of A Ar a1 a2 r bx = Some bxp)
      (Hwpc : wire_partner_of A Ar a1 a2 r cy = Some cyp)
      (Hwbx : is_wire_bound_pos A Ar a1 a2 r bx = true)
      (Hwcy : is_wire_bound_pos A Ar a1 a2 r cy = true)
      (Hresx : resolve_wire_endpoint A Ar N a1 a2 r n bx = Some pr)
      (Hresc : resolve_wire_endpoint A Ar N a1 a2 r n cy = Some pr)
      (Hresxp : resolve_wire_endpoint A Ar N a1 a2 r n bxp = Some qxp)
      (Hresyp : resolve_wire_endpoint A Ar N a1 a2 r n cyp = Some qyp) :
  qxp = qyp.
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n bx pr Hresx)
    as [tl1 [bterm1 [Hc1 [Hlast1 [Hfe1 Hnb1]]]]].
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n cy pr Hresc)
    as [tl2 [bterm2 [Hc2 [Hlast2 [Hfe2 Hnb2]]]]].
  assert (Hterm : bterm1 = bterm2).
  { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 pr Hfe1 Hfe2). }
  subst bterm2.
  destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
           bx cy (bx :: tl1) (cy :: tl2) Hc1 Hc2 bterm1 Hlast1 Hlast2)
    as [Hfwd|Hrev].
  - (* cy lies on a t_chain from bx *)
    destruct Hfwd as [l [Hcl Hcyin]].
    assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
    { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bx l Hcl Hwbx). }
    assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
    { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
    { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
               bx cy l Hcl Hcyin Hbound Hwire)
      as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
    rewrite Hwpb in Hwpu. injection Hwpu as Hbpu. subst pu.
    rewrite Hwpc in Hwpv. injection Hwpv as Hcvp. subst pv.
    symmetry.
    apply (t_chain_same_resolve A Ar N a1 a2 r n cyp bxp l' qyp qxp
           Hcl' Hpuin Hresyp Hresxp).
  - (* bx lies on a t_chain from cy *)
    destruct Hrev as [l [Hcl Hbxin]].
    assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
    { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn cy l Hcl Hwcy). }
    assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
    { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
    { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
               cy bx l Hcl Hbxin Hbound Hwire)
      as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
    rewrite Hwpc in Hwpu. injection Hwpu as Hcpu. subst pu.
    rewrite Hwpb in Hwpv. injection Hwpv as Hcbv. subst pv.
    apply (t_chain_same_resolve A Ar N a1 a2 r n bxp cyp l' qxp qyp
           Hcl' Hpuin Hresxp Hresyp).
Qed.

(** Monotonicity of the resolution walk in the step budget: if [bp] resolves
    to [qp] within [n] steps, then it also resolves to [qp] within [S n]
    steps. (Granting an extra step cannot lose a resolution.) *)
Lemma resolve_step_mono (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat) (bp qp : port_ref)
      (Hres : resolve_wire_endpoint A Ar N a1 a2 r n bp = Some qp) :
  resolve_wire_endpoint A Ar N a1 a2 r (S n) bp = Some qp.
Proof.
  generalize dependent qp.
  generalize dependent bp.
  induction n as [|n IH]; intros bp qp Hres.
  - unfold resolve_wire_endpoint in Hres. simpl in Hres. discriminate Hres.
  - unfold resolve_wire_endpoint in Hres. simpl in Hres.
    unfold resolve_wire_endpoint. simpl.
    destruct (far_endpoint A N bp) as [f|] eqn:Hfe.
    + simpl. simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { simpl. simpl in Hres.
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { simpl. simpl in Hres. exact (IH f' qp Hres). }
          { simpl. simpl in Hres. discriminate Hres. } }
      * { simpl. simpl in Hres. exact Hres. }
    + simpl in Hres. discriminate Hres.
Qed.

(** Monotonicity of the hand-off-aware resolution walk in the step budget:
    if [bp] resolves to [qp] within [n] steps, then it also resolves to [qp]
    within [S n] steps. (Granting an extra step cannot lose a resolution.) *)
Lemma resolve_step_mono_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat) (bp qp : port_ref)
      (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n bp = Some qp) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r (S n) bp = Some qp.
Proof.
  generalize dependent qp.
  generalize dependent bp.
  induction n as [|n IH]; intros bp qp Hres.
  - unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. discriminate Hres.
  - unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    unfold resolve_wire_endpoint_ho. simpl.
    destruct (far_endpoint A N bp) as [f|] eqn:Hfe.
    + simpl. simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { simpl. simpl in Hres.
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { simpl. simpl in Hres. exact (IH f' qp Hres). }
          { simpl. simpl in Hres. exact Hres. } }
      * { simpl. simpl in Hres. exact Hres. }
    + simpl in Hres. discriminate Hres.
Qed.

(** Every boundary port on the [t_chain] from [y] resolves to the same
    endpoint as [y]: the chain follows the resolution walk, so a port reached
    after [m] chain steps needs at most [n - m] further steps to reach the
    same terminal that [y] reaches in [n] steps. *)
Lemma t_chain_on_resolves (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (y x q : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l)
      (Hvin : In x l)
      (Hres : resolve_wire_endpoint A Ar N a1 a2 r n y = Some q) :
  resolve_wire_endpoint A Ar N a1 a2 r n x = Some q.
Proof.
  generalize dependent Hres.
  generalize dependent Hvin.
  generalize dependent Hchain.
  generalize dependent l.
  generalize dependent y.
  induction n as [|k IHn]; intros y l Hchain Hvin Hres.
  - (* n = 0: resolve 0 y = None *)
    unfold resolve_wire_endpoint in Hres. simpl in Hres. discriminate Hres.
  - (* n = S k: one resolution step from y, then the chain continues *)
    unfold resolve_wire_endpoint in Hres. simpl in Hres.
    assert (HresS : resolve_wire_endpoint A Ar N a1 a2 r (S k) y = Some q).
    { exact Hres. }
    unfold resolve_wire_endpoint. simpl.
    destruct (far_endpoint A N y) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* f bound: the walk follows the wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { (* Some f': the walk continues at f' *)
            simpl in Hres.
            (* Hres : resolve k f' = Some q *)
            assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = Some f').
            { unfold t_step. rewrite Hfe. simpl. rewrite Hib, Hwp. reflexivity. }
            destruct Hchain.
            { (* tc_base: l = y :: nil *)
              destruct Hvin as [Hxy|Hnil].
              { subst x. exact HresS. }
              { exfalso. inversion Hnil. } }
            { (* tc_cons: l = y :: b' :: tl, H : t_step y = Some b',
                 Hchain : t_chain b' (b' :: tl) *)
              rewrite Hstep in H.
              injection H as Hbf.
              subst b'.
              destruct Hvin as [Hxy|Hvtl].
              { subst x. exact HresS. }
              { assert (Hresx : resolve_wire_endpoint A Ar N a1 a2 r k x = Some q).
                { apply (IHn f' (f' :: tl) Hchain Hvtl Hres). }
                apply (resolve_step_mono A Ar N a1 a2 r k x q Hresx). } } }
          { (* None: resolve (S k) y = None *)
            simpl in Hres. discriminate Hres. } }
      * { (* f unbound: y is a terminal, resolve (S k) y = Some f *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hfq. subst q.
          assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = None).
          { unfold t_step. rewrite Hfe. simpl. rewrite Hib. reflexivity. }
          assert (Hl : l = y :: nil).
          { apply (t_chain_stop A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l Hchain). exact Hstep. }
          subst l.
          destruct Hvin as [Hxy|Hnil].
          { subst x. exact HresS. }
          { exfalso. inversion Hnil. } }
    + { (* far_endpoint y = None: resolve (S k) y = None *)
        simpl in Hres. discriminate Hres. }
Qed.

(** Every boundary port on the [t_chain] from [y] resolves to the same
    endpoint as [y] under the hand-off-aware resolver: the chain follows the
    resolution walk, so a port reached after [m] chain steps needs at most
    [n - m] further steps to reach the same terminal that [y] reaches in
    [n] steps. *)
Lemma t_chain_on_resolves_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (y x q : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l)
      (Hvin : In x l)
      (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n y = Some q) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n x = Some q.
Proof.
  generalize dependent Hres.
  generalize dependent Hvin.
  generalize dependent Hchain.
  generalize dependent l.
  generalize dependent y.
  induction n as [|k IHn]; intros y l Hchain Hvin Hres.
  - (* n = 0: resolve_ho 0 y = None *)
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. discriminate Hres.
  - (* n = S k: one resolution step from y, then the chain continues *)
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    assert (HresS : resolve_wire_endpoint_ho A Ar N a1 a2 r (S k) y = Some q).
    { exact Hres. }
    unfold resolve_wire_endpoint_ho. simpl.
    destruct (far_endpoint A N y) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* f bound: the walk follows the wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { (* Some f': the walk continues at f' *)
            simpl in Hres.
            (* Hres : resolve_ho k f' = Some q *)
            assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = Some f').
            { unfold t_step. rewrite Hfe. simpl. rewrite Hib, Hwp. reflexivity. }
            destruct Hchain.
            { (* tc_base: l = y :: nil *)
              destruct Hvin as [Hxy|Hnil].
              { subst x. exact HresS. }
              { exfalso. inversion Hnil. } }
            { (* tc_cons: l = y :: b' :: tl, H : t_step y = Some b',
                 Hchain : t_chain b' (b' :: tl) *)
              rewrite Hstep in H.
              injection H as Hbf.
              subst b'.
              destruct Hvin as [Hxy|Hvtl].
              { subst x. exact HresS. }
              { assert (Hresx : resolve_wire_endpoint_ho A Ar N a1 a2 r k x = Some q).
                { apply (IHn f' (f' :: tl) Hchain Hvtl Hres). }
                apply (resolve_step_mono_ho A Ar N a1 a2 r k x q Hresx). } } }
          { (* None: hand-off terminal: y is a terminal of the walk *)
            assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = None).
            { unfold t_step. rewrite Hfe. simpl. rewrite Hib, Hwp. reflexivity. }
            assert (Hl : l = y :: nil).
            { apply (t_chain_stop A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l Hchain). exact Hstep. }
            subst l.
            destruct Hvin as [Hxy|Hnil].
            { subst x. exact HresS. }
            { exfalso. inversion Hnil. } } }
      * { (* f unbound: y is a terminal, resolve_ho (S k) y = Some f *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hfq. subst q.
          assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = None).
          { unfold t_step. rewrite Hfe. simpl. rewrite Hib. reflexivity. }
          assert (Hl : l = y :: nil).
          { apply (t_chain_stop A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l Hchain). exact Hstep. }
          subst l.
          destruct Hvin as [Hxy|Hnil].
          { subst x. exact HresS. }
          { exfalso. inversion Hnil. } }
    + { (* far_endpoint y = None: resolve_ho (S k) y = None *)
        simpl in Hres. discriminate Hres. }
Qed.

(** Hand-off-aware version of [mirror_other_ends_equal]: if two wire
    partners [bx] and [cy] both resolve (under the hand-off-aware resolver)
    to the same port [pr], then their other partners [bxp] and [cyp] resolve
    to the same endpoint. The proof mirrors the plain version, using
    [resolve_ho_gives_t_chain] to obtain the resolution walks and
    [t_chain_on_resolves_ho] to compare the other endpoints. *)
Lemma mirror_other_ends_equal_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (bx bxp cy cyp : port_ref) (pr qxp qyp : port_ref)
      (Hwpb : wire_partner_of A Ar a1 a2 r bx = Some bxp)
      (Hwpc : wire_partner_of A Ar a1 a2 r cy = Some cyp)
      (Hwbx : is_wire_bound_pos A Ar a1 a2 r bx = true)
      (Hwcy : is_wire_bound_pos A Ar a1 a2 r cy = true)
      (Hresx : resolve_wire_endpoint_ho A Ar N a1 a2 r n bx = Some pr)
      (Hresc : resolve_wire_endpoint_ho A Ar N a1 a2 r n cy = Some pr)
      (Hresxp : resolve_wire_endpoint_ho A Ar N a1 a2 r n bxp = Some qxp)
      (Hresyp : resolve_wire_endpoint_ho A Ar N a1 a2 r n cyp = Some qyp) :
  qxp = qyp.
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n bx pr Hresx)
    as [tl1 [bterm1 [Hc1 [Hlast1 Hfe1_or]]]].
  destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n cy pr Hresc)
    as [tl2 [bterm2 [Hc2 [Hlast2 Hfe2_or]]]].
  destruct Hfe1_or as [Hfe1|Hho1].
  - (* bx plain *)
    destruct Hfe2_or as [Hfe2|Hho2].
    { (* both plain: the existing chain-disjointness argument *)
    assert (Hterm : bterm1 = bterm2).
    { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 pr (proj1 Hfe1) (proj1 Hfe2)). }
    subst bterm2.
    destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
             bx cy (bx :: tl1) (cy :: tl2) Hc1 Hc2 bterm1 Hlast1 Hlast2)
      as [Hfwd|Hrev].
    { (* cy lies on a t_chain from bx *)
      destruct Hfwd as [l [Hcl Hcyin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bx l Hcl Hwbx). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 bx cy l Hcl Hcyin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpb in Hwpu. injection Hwpu as Hbpu. subst pu.
      rewrite Hwpc in Hwpv. injection Hwpv as Hcvp. subst pv.
      assert (Hresxp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n bxp = Some qyp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n cyp bxp qyp l' Hcl' Hpuin Hresyp). }
      rewrite Hresxp in Hresxp'.
      injection Hresxp' as Hqq.
      exact Hqq. }
    { (* bx lies on a t_chain from cy *)
      destruct Hrev as [l [Hcl Hbxin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn cy l Hcl Hwcy). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 cy bx l Hcl Hbxin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpc in Hwpu. injection Hwpu as Hcpu. subst pu.
      rewrite Hwpb in Hwpv. injection Hwpv as Hcbv. subst pv.
      assert (Hresyp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n cyp = Some qxp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n bxp cyp qxp l' Hcl' Hpuin Hresxp). }
      rewrite Hresyp' in Hresyp.
      injection Hresyp as Hqq.
      exact Hqq. }
    }
    { (* bx plain, cy hand-off: pr is both a far endpoint in N and a freshened port *)
    destruct Hho2 as [f2 [i2 [c2 [p2 [Hfe2f [Hib2 [Hwp2 [Hbp2 [Hcb2 [Hcin2 [Hho2p Hq2]]]]]]]]]]].
    pose proof (far_endpoint_in_Some A (nt_links N) bterm1 pr (proj1 Hfe1)) as Hlink.
    destruct Hlink as [ll [Hll [Hle_t Hle_pr]]].
    destruct pr as [y q].
    pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_pr) as Hhasa.
    exfalso.
    symmetry in Hq2.
    exact (freshen_pr_not_agent_of_N A N p2 y q Hq2 Hhasa).
    }
  - (* bx hand-off *)
    destruct Hfe2_or as [Hfe2|Hho2].
    { (* bx hand-off, cy plain: symmetric *)
    destruct Hho1 as [f1 [i1 [c1 [p1 [Hfe1f [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hho1p Hq1]]]]]]]]]]].
    pose proof (far_endpoint_in_Some A (nt_links N) bterm2 pr (proj1 Hfe2)) as Hlink.
    destruct Hlink as [ll [Hll [Hle_t Hle_pr]]].
    destruct pr as [y q].
    pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_pr) as Hhasa.
    exfalso.
    symmetry in Hq1.
    exact (freshen_pr_not_agent_of_N A N p1 y q Hq1 Hhasa).
    }
    { (* both hand-off: both resolutions reach hand-off terminals producing pr *)
    destruct Hho1 as [f1 [i1 [c1 [p1 [Hfe1f [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hho1p Hq1]]]]]]]]]]].
    destruct Hho2 as [f2 [i2 [c2 [p2 [Hfe2f [Hib2 [Hwp2 [Hbp2 [Hcb2 [Hcin2 [Hho2p Hq2]]]]]]]]]]].
    (* Both resolutions reach hand-off terminals f1 and f2 producing the same
       freshened port pr. The hand-off terminal is determined by the hand-off
       port (same port -> same connection -> same bound position -> same port),
       so f1 = f2. *)
    assert (Hff : f1 = f2).
    {
      assert (Hpij : p1 = p2).
      { apply (freshen_pr_inj A N p1 p2).
        rewrite Hq1 in Hq2. exact Hq2. }
      subst p2.
      assert (Hiij : i1 = i2).
      { exact (handoff_ports_distinct_positions A Ar r Hconn Hrhs i1 i2 c1 c2
               Hcb1 Hcb2 Hcin1 Hcin2 p1 p1 Hho1p Hho2p eq_refl). }
      subst i2.
      assert (Hf1 : f1 = bound_port_of_pos aa ab a1 a2 i1).
      { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f1 i1
               (bound_pos_of_Some_range aa ab a1 a2 f1 i1 Hbp1) Hbp1). }
      assert (Hf2 : f2 = bound_port_of_pos aa ab a1 a2 i1).
      { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f2 i1
               (bound_pos_of_Some_range aa ab a1 a2 f2 i1 Hbp2) Hbp2). }
      rewrite Hf1, Hf2. reflexivity.
    }
    subst f2.
    assert (Hterm : bterm1 = bterm2).
    { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 f1 Hfe1f Hfe2f). }
    subst bterm2.
    destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
             bx cy (bx :: tl1) (cy :: tl2) Hc1 Hc2 bterm1 Hlast1 Hlast2)
      as [Hfwd|Hrev].
    { (* cy lies on a t_chain from bx *)
      destruct Hfwd as [l [Hcl Hcyin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bx l Hcl Hwbx). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 bx cy l Hcl Hcyin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpb in Hwpu. injection Hwpu as Hbpu. subst pu.
      rewrite Hwpc in Hwpv. injection Hwpv as Hcvp. subst pv.
      assert (Hresxp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n bxp = Some qyp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n cyp bxp qyp l' Hcl' Hpuin Hresyp). }
      rewrite Hresxp in Hresxp'.
      injection Hresxp' as Hqq.
      exact Hqq. }
    { (* bx lies on a t_chain from cy *)
      destruct Hrev as [l [Hcl Hbxin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn cy l Hcl Hwcy). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 cy bx l Hcl Hbxin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpc in Hwpu. injection Hwpu as Hcpu. subst pu.
      rewrite Hwpb in Hwpv. injection Hwpv as Hcbv. subst pv.
      assert (Hresyp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n cyp = Some qxp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n bxp cyp qxp l' Hcl' Hpuin Hresxp). }
      rewrite Hresyp' in Hresyp.
      injection Hresyp as Hqq.
      exact Hqq. }
    }
Qed.

(* ============ In-over-app lemmas (general list facts) ============ *)

(** Membership is preserved when appending to the right. *)
Lemma in_app_l {A : Type} (x : A) (l1 l2 : list A) : In x l1 -> In x (l1 ++ l2).
Proof.
  induction l1 as [|h tl1 IHl1]; intros H.
  - simpl. inversion H.
  - simpl.
    destruct H as [Hh|Hhtl].
    + left. subst x. reflexivity.
    + right. apply IHl1. exact Hhtl.
Qed.

(** Membership is preserved when appending to the left. *)
Lemma in_app_r {A : Type} (x : A) (l1 l2 : list A) : In x l2 -> In x (l1 ++ l2).
Proof.
  induction l1 as [|h tl1 IHl1]; intros H.
  - simpl. exact H.
  - simpl. right. apply IHl1. exact H.
Qed.

(** Membership in an append decomposes into the two halves. *)
Lemma in_app {A : Type} (x : A) (l1 l2 : list A) : In x (l1 ++ l2) -> In x l1 \/ In x l2.
Proof.
  induction l1 as [|h tl1 IHl1]; intros H.
  - simpl. right. exact H.
  - simpl.
    destruct H as [Hh|Hhtl].
    + left. left. subst x. reflexivity.
    + apply IHl1 in Hhtl. destruct Hhtl as [Hh1|Hh2].
      { left. right. exact Hh1. }
      { right. exact Hh2. }
Qed.

(** Membership is preserved when consing to the front: [In x (a :: l)]
    unfolds to [a = x \/ In x l], whose second disjunct is the hypothesis. *)
Lemma in_cons_front {A : Type} (x a : A) (l : list A) : In x l -> In x (a :: l).
Proof.
  intro H. simpl. right. exact H.
Qed.

(** A member of [l] splits [l] around its first occurrence. *)
Lemma in_split_eq {A : Type} (x : A) (l : list A) (Hx : In x l) :
  exists l1 l2, l = l1 ++ x :: l2.
Proof.
  induction l as [|h tl IHl].
  - inversion Hx.
  - destruct Hx as [Hhx|Hhtl].
    + (* x = h *)
      subst x. exists nil. exists tl. simpl. reflexivity.
    + (* In x tl *)
      apply IHl in Hhtl. destruct Hhtl as [l1 [l2 Heq]].
      exists (h :: l1). exists l2.
      rewrite Heq. simpl. reflexivity.
Qed.

(** No-duplicates predicate on a list, built without assuming decidable
    equality on the element type. [tn_cons] requires the new head to be absent
    from the tail, so every element of the list is pairwise distinct. Polymorphic
    in the element type so it can be reused for counting arguments over lists of
    boundary positions ([nat]). *)
Inductive t_nodup {A : Type} : list A -> Prop :=
| tn_nil : t_nodup nil
| tn_cons : forall (x : A) (l : list A),
    ~ In x l -> t_nodup l -> t_nodup (x :: l).

(* ============ t_nodup over appends ============ *)

(** [t_nodup] is preserved under append of disjoint lists. *)
Lemma t_nodup_app {A : Type} (l1 l2 : list A) :
  t_nodup l1 -> t_nodup l2 -> (forall x, In x l1 -> ~ In x l2) -> t_nodup (l1 ++ l2).
Proof.
  induction l1 as [|h tl1 IHl1]; intros Htl1 Hl2 Hdisj.
  - simpl. exact Hl2.
  - inversion Htl1. subst x l.
    rename H1 into Hnh. rename H2 into Htl1'.
    apply (tn_cons h (tl1 ++ l2)).
    { (* ~ In h (tl1 ++ l2) *)
      intro Hh.
      pose proof (in_app h tl1 l2 Hh) as Hhapp.
      destruct Hhapp as [Hh1|Hh2].
      { exact (Hnh Hh1). }
      { apply (Hdisj h).
        { simpl. left. reflexivity. }
        { exact Hh2. } } }
    { apply (IHl1 Htl1' Hl2).
      { intros x Hx. apply Hdisj. apply in_cons_front. exact Hx. } }
Qed.

(** [t_nodup] over an append implies [t_nodup] on both halves and disjointness. *)
Lemma t_nodup_app_inv {A : Type} (l1 l2 : list A) :
  t_nodup (l1 ++ l2) -> t_nodup l1 /\ t_nodup l2 /\ (forall x, In x l1 -> ~ In x l2).
Proof.
  induction l1 as [|h tl1 IHl1]; intros Htn.
  - simpl in Htn.
    split.
    { apply tn_nil. }
    { split.
      { exact Htn. }
      { intros x Hx. inversion Hx. } }
  - inversion Htn. subst x l.
    rename H1 into Hnh. rename H2 into Hrest.
    pose proof (IHl1 Hrest) as HIH.
    destruct HIH as [Htl1 [Hl2 Hdisj]].
    split.
    { (* t_nodup (h :: tl1) *)
      apply (tn_cons h tl1).
      { (* ~ In h tl1 *)
        intro Hh.
        apply Hnh.
        apply in_app_l.
        exact Hh. }
      { exact Htl1. } }
    { split.
      { exact Hl2. }
      { (* forall x, In x (h :: tl1) -> ~ In x l2 *)
        intros x Hx.
        destruct Hx as [Hxh|Hxtl1].
        { (* x = h *)
          subst x.
          intro Hh.
          apply Hnh.
          apply in_app_r.
          exact Hh. }
        { (* In x tl1 *)
          intro Hx2.
          apply (Hdisj x Hxtl1).
          exact Hx2. } } }
Qed.

(** Removing one element from a [t_nodup] list preserves [t_nodup] and the
    removed element is absent from the remainder. *)
Lemma t_nodup_split_rem {A : Type} (a : A) (tl : list A) (Htn : t_nodup tl) :
  forall (tl1 tl2 : list A), tl = tl1 ++ a :: tl2 ->
    t_nodup (tl1 ++ tl2) /\ ~ In a (tl1 ++ tl2).
Proof.
  intros tl1 tl2 Hsplit.
  rewrite Hsplit in Htn.
  pose proof (t_nodup_app_inv tl1 (a :: tl2) Htn) as Hinv.
  destruct Hinv as [Htl1 [Hta Hdisj]].
  inversion Hta. subst x l.
  rename H1 into Hna. rename H2 into Htl2.
  split.
  - apply (t_nodup_app tl1 tl2 Htl1 Htl2).
    { intros y Hy.
      intro Hyx.
      apply (Hdisj y Hy).
      apply in_cons_front.
      exact Hyx. }
  - intro Ha.
    pose proof (in_app a tl1 tl2 Ha) as Haapp.
    destruct Haapp as [Ha1|Ha2].
    { apply (Hdisj a Ha1).
      simpl. left. reflexivity. }
    { apply Hna. exact Ha2. }
Qed.

(* ============ counting ============ *)

(** Decidable equality on [nat] as a sum type, for use with [In_dec]. Built
    from [Nat.eqb]; the [eqn:] equality is what [Nat.eqb_eq]/[Nat.eqb_neq]
    consume. *)
Definition nat_eq_dec (x y : nat) : {x = y} + {x <> y}.
Proof.
  destruct (Nat.eqb x y) eqn:H.
  - left. apply (proj1 (Nat.eqb_eq x y)). exact H.
  - right. apply (proj1 (Nat.eqb_neq x y)). exact H.
Qed.

(** A [t_nodup] list of naturals all strictly below [n] has length at most
    [n]: its elements are distinct members of the [n]-element range
    [0 .. n-1]. Induct on [n]; when the head is not [n-1] but [n-1] occurs in
    the tail, swap the two (the swapped list is again [t_nodup], still bounded
    by [n-1], and has the same length as the tail). *)
Lemma t_nodup_range_len (n : nat) (l : list nat)
      (Htn : t_nodup l)
      (Hrange : forall x, In x l -> x < n) :
  length l <= n.
Proof.
  generalize dependent l.
  induction n as [|m IHm]; intros l Htn Hrange.
  - (* n = 0: no element can be < 0, so l is empty *)
    destruct l as [|h tl].
    { simpl. lia. }
    { assert (Hhlt0 : h < 0).
      { apply (Hrange h). left. reflexivity. }
      lia. }
  - (* n = S m *)
    destruct l as [|h tl].
    { simpl. lia. }
    { inversion Htn. subst x l.
      rename H1 into Hnh. rename H2 into Htl.
      destruct (Nat.eqb h m) eqn:Hhm.
      - (* h = m: the tail is bounded by m *)
        apply (proj1 (Nat.eqb_eq h m)) in Hhm. subst h.
        assert (Hrange' : forall x, In x tl -> x < m).
        { intros x Hx.
          assert (HxSm : x < S m).
          { apply (Hrange x). apply in_cons_front. exact Hx. }
          assert (Hxm : x <> m).
          { intro H. subst x. apply Hnh. exact Hx. }
          lia. }
        assert (Hlen : length tl <= m).
        { exact (IHm tl Htl Hrange'). }
        simpl. lia.
      - (* h <> m, hence h < m *)
        apply (proj1 (Nat.eqb_neq h m)) in Hhm.
        assert (Hhlt : h < m).
        { assert (HhSm : h < S m).
          { apply (Hrange h). left. reflexivity. }
          lia. }
        destruct (In_dec (fun x y => nat_eq_dec x y) m tl) as [Hmin|Hmnot].
        + (* m in tl: swap h and m *)
          apply in_split_eq in Hmin.
          destruct Hmin as [tl1 [tl2 Hsplit]].
          (* tl = tl1 ++ m :: tl2 *)
          pose proof (t_nodup_split_rem m tl Htl tl1 tl2 Hsplit) as Hrem.
          destruct Hrem as [Hremtn Hremnotin].
          (* m' = h :: tl1 ++ tl2: t_nodup, all elements < m, length = length tl *)
          assert (Hmtn : t_nodup (h :: tl1 ++ tl2)).
          { apply (tn_cons h (tl1 ++ tl2)).
            { (* ~ In h (tl1 ++ tl2) *)
              intro Hh.
              apply Hnh.
              rewrite Hsplit.
              pose proof (in_app h tl1 tl2 Hh) as Hhapp.
              destruct Hhapp as [Hh1|Hh2].
              { apply in_app_l. exact Hh1. }
              { apply in_app_r. apply in_cons_front. exact Hh2. } }
            { exact Hremtn. } }
          assert (Hmrange : forall x, In x (h :: tl1 ++ tl2) -> x < m).
          { intros x Hx.
            destruct Hx as [Hxh|Hxrest].
            { subst x. exact Hhlt. }
            { assert (Hxltl : In x tl).
              { rewrite Hsplit.
                pose proof (in_app x tl1 tl2 Hxrest) as Hxapp.
                destruct Hxapp as [Hx1|Hx2].
                { apply in_app_l. exact Hx1. }
                { apply in_app_r. apply in_cons_front. exact Hx2. } }
              assert (HxSm : x < S m).
              { apply (Hrange x). apply in_cons_front. exact Hxltl. }
              assert (Hxm : x <> m).
              { intro H. subst x. apply Hremnotin. exact Hxrest. }
              lia. } }
          pose proof (IHm (h :: tl1 ++ tl2) Hmtn Hmrange) as Hlen.
          (* Hlen : length (h :: tl1 ++ tl2) <= m *)
          assert (Hlenm : length (h :: tl1 ++ tl2) = length tl).
          { rewrite Hsplit.
            simpl.
            rewrite (List.length_app tl1 (m :: tl2)).
            rewrite (List.length_cons tl2 m).
            rewrite (List.length_app tl1 tl2).
            lia. }
          rewrite Hlenm in Hlen.
          simpl. lia.
        + (* m not in tl: the tail is bounded by m *)
          assert (Hrange' : forall x, In x tl -> x < m).
          { intros x Hx.
            assert (HxSm : x < S m).
            { apply (Hrange x). apply in_cons_front. exact Hx. }
            assert (Hxm : x <> m).
            { intro H. subst x. apply Hmnot. exact Hx. }
            lia. }
          assert (Hlen : length tl <= m).
          { exact (IHm tl Htl Hrange'). }
          simpl. lia. }
Qed.

(** A terminating resolution walk is deterministic. If two [t_chain] walks
    from the same start port both end at the same terminal port [t] at which
    the walk stops ([t_step t = None]), the walks are identical lists.
    Induct on the first walk: the base forces the second walk to stop
    immediately ([t_chain_stop]); the step case peels one step off both walks
    (the second walk's head must equal the first's, by the step equation) and
    applies the induction hypothesis to the tails. *)
Lemma t_chain_terminating_unique (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l1 l2 : list port_ref) (t : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b l1)
      (Hlast1 : t_last l1 = Some t)
      (Hstep : t_step A Ar N a1 a2 r aa ab t = None)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b l2)
      (Hlast2 : t_last l2 = Some t) :
  l1 = l2.
Proof.
  generalize dependent Hlast2.
  generalize dependent Hc2.
  generalize dependent l2.
  induction Hc1.
  - (* l1 = b :: nil *)
    intros l2 Hc2 Hlast2.
    assert (Ht : t = b).
    { unfold t_last in Hlast1. simpl in Hlast1.
      destruct t as [ta tp]. destruct b as [ba bp].
      inversion Hlast1. subst ta tp. reflexivity. }
    subst t.
    assert (Hl2 : l2 = b :: nil).
    { apply (t_chain_stop A Ar N a1 a2 r aa ab b l2 Hc2). exact Hstep. }
    subst l2.
    reflexivity.
  - (* l1 = b :: b' :: tl *)
    intros l2 Hc2 Hlast2.
    assert (Hlast' : t_last (b' :: tl) = Some t).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast1. exact Hlast1. }
    destruct l2 as [|h2 tl2].
    { exfalso. inversion Hc2. }
    { destruct tl2 as [|b'' tl'].
      { (* l2 = h2 :: nil *)
        inversion Hc2.
        subst h2.
        assert (Ht : t = b).
        { unfold t_last in Hlast2. simpl in Hlast2.
          destruct t as [u v]. destruct b as [ba bp].
          inversion Hlast2. subst u v. reflexivity. }
        subst t.
        rewrite H in Hstep. discriminate. }
      { (* l2 = h2 :: b'' :: tl' *)
        inversion Hc2.
        subst h2.
        subst b'0.
        assert (Hbb : b'' = b').
        { pose proof (eq_trans (eq_sym H2) H) as Htmp.
          destruct b'' as [bxa bxp]. destruct b' as [bpa bpb].
          inversion Htmp. subst bxa bxp. reflexivity. }
        subst b''.
        assert (Hlast2' : t_last (b' :: tl') = Some t).
        { rewrite (t_last_cons b (b' :: tl') (cons_ne_nil b' tl')) in Hlast2.
          exact Hlast2. }
        apply (f_equal (fun x => b :: x)).
        apply (IHHc1 Hlast' (b' :: tl') H4 Hlast2'). } }
Qed.

(** Suffix extraction from a terminating walk. If [x] lies anywhere on a
    [t_chain] walk from [b1] that terminates at [t] (where the walk stops,
    [t_step t = None]), then the walk from [x] to [t] is itself a valid
    [t_chain] ending at [t], no longer than the original walk. Induct on the
    walk: if [x] is the head, the suffix is the whole walk; otherwise [x] is
    in the tail and the induction hypothesis extracts the suffix from the
    tail walk. *)
Lemma t_chain_suffix (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (x : port_ref) (t : port_ref) :
  forall (b1 : port_ref) (l : list port_ref),
  t_chain A Ar N a1 a2 r aa ab b1 l ->
  t_last l = Some t ->
  t_step A Ar N a1 a2 r aa ab t = None ->
  In x l ->
  exists l', t_chain A Ar N a1 a2 r aa ab x l' /\
             t_last l' = Some t /\
             length l' <= length l.
Proof.
  intros b1 l Hc Hlast Hstep Hx.
  induction Hc.
  - (* tc_base: l = b :: nil *)
    destruct Hx as [Hxb|Hxnil].
    { subst x.
      exists (b :: nil).
      split.
      { apply tc_base. }
      { split. { exact Hlast. } { reflexivity. } } }
    { inversion Hxnil. }
  - (* tc_cons: l = b :: b' :: tl *)
    assert (Hlast' : t_last (b' :: tl) = Some t).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast. exact Hlast. }
    destruct Hx as [Hxb|Hxtl].
    { (* x = b: suffix is the whole chain *)
      subst x.
      exists (b :: b' :: tl).
      split.
      { apply tc_cons. { exact H. } { exact Hc. } }
      { split. { exact Hlast. } { reflexivity. } } }
    { (* x in tail: use IH on the tail chain *)
      pose proof (IHHc Hlast' Hxtl) as Hih.
      destruct Hih as [l' [Hc' [Hlast'2 Hlen]]].
      exists l'.
      split.
      { exact Hc'. }
      { split.
        { exact Hlast'2. }
        { apply (Nat.le_trans _ _ _ Hlen).
          constructor. reflexivity. } } }
Qed.

(** A terminating resolution walk visits each port at most once. If the head
    [b] of a step appeared again in the tail, the suffix walk from that later
    occurrence to the terminal [t] would be a second terminating walk from
    [b] to [t], contradicting [t_chain_terminating_unique] (the two walks
    would be equal, but the suffix is strictly shorter). Induct on the walk,
    peeling the head off at each step. *)
Lemma t_chain_terminating_distinct (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l : list port_ref) (t : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r aa ab t = None) :
  t_nodup l.
Proof.
  induction Hchain.
  - (* l = b :: nil *)
    apply (tn_cons b nil).
    { intro H. inversion H. }
    { apply tn_nil. }
  - (* l = b :: b' :: tl *)
    assert (Hlast' : t_last (b' :: tl) = Some t).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast. exact Hlast. }
    apply (tn_cons b (b' :: tl)).
    { (* ~ In b (b' :: tl) *)
      intro Hin.
      pose proof (t_chain_suffix A Ar N a1 a2 r aa ab b t b' (b' :: tl)
                   Hchain Hlast' Hstep Hin) as Hsuf.
      destruct Hsuf as [lsuf [Hcsuf [Hlastsuf Hlensuf]]].
      pose proof (t_chain_terminating_unique A Ar N a1 a2 r aa ab b
                   (b :: b' :: tl) lsuf t
                   (tc_cons A Ar N a1 a2 r aa ab b b' tl H Hchain)
                   Hlast Hstep Hcsuf Hlastsuf) as Heq.
      subst lsuf.
      simpl in Hlensuf.
      lia. }
    { (* t_nodup (b' :: tl) *)
      apply (IHHchain Hlast'). }
Qed.


(* ============ position map ============ *)

(** The boundary position of [e], or [0] if [e] is not a boundary port. *)
Definition pos_of (aa ab : nat) (a1 a2 : nat) (e : port_ref) : nat :=
  match bound_pos_of aa ab a1 a2 e with
  | None => 0
  | Some i => i
  end.

(** Membership in a mapped list lifts to membership in the source list. *)
Lemma in_map {A B : Type} (f : A -> B) (l : list A) (b : B) :
  In b (map f l) -> exists a, In a l /\ f a = b.
Proof.
  induction l as [|h tl IHl]; intros H.
  - simpl in H. inversion H.
  - simpl in H.
    destruct H as [Hh|Hhtl].
    + exists h. split.
      { left. reflexivity. }
      { rewrite <- Hh. reflexivity. }
    + apply IHl in Hhtl. destruct Hhtl as [a [Ha Ha']].
      exists a. split.
      { right. exact Ha. }
      { exact Ha'. }
Qed.

(** An injective-on-[l] map preserves [t_nodup]. *)
Lemma map_inj_nodup {A B : Type} (f : A -> B) (l : list A) (Htn : t_nodup l)
      (Hinj : forall x y, In x l -> In y l -> x <> y -> f x <> f y) :
  t_nodup (map f l).
Proof.
  induction l as [|h tl IHl]; simpl.
  - apply tn_nil.
  - inversion Htn. subst x l.
    rename H1 into Hnh. rename H2 into Htl.
    apply (tn_cons (f h) (map f tl)).
    { (* ~ In (f h) (map f tl) *)
      intro Hfh.
      apply in_map in Hfh.
      destruct Hfh as [y [Hy Hyf]].
      assert (Hyh : y <> h).
      { intro H. subst y. apply Hnh. exact Hy. }
      assert (Hyin : In y (h :: tl)). { right. exact Hy. }
      assert (Hhin : In h (h :: tl)). { left. reflexivity. }
      pose proof (Hinj y h Hyin Hhin Hyh) as Hfneq.
      exact (Hfneq Hyf). }
    { apply (IHl Htl).
      { intros x y Hx Hy Hxy.
        assert (Hxin : In x (h :: tl)). { right. exact Hx. }
        assert (Hyin : In y (h :: tl)). { right. exact Hy. }
        exact (Hinj x y Hxin Hyin Hxy). } }
Qed.

(* ============ the length bound ============ *)

(** A terminating resolution walk from a wire-boundary position visits at most
    one port per boundary position: every element of the walk is a
    wire-boundary port (hence a boundary port with a position in
    [0 .. aa'-1 + ab'-1]), the walk is [t_nodup], and distinct boundary ports
    have distinct positions. Counting positions gives the bound. *)
Lemma t_chain_terminating_len_bound (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (b : port_ref) (l : list port_ref) (t : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r aa ab t = None)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r b = true) :
  length l <= Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)).
Proof.
  set (aa' := Ar (fst (ru_lhs r))).
  set (ab' := Ar (snd (ru_lhs r))).
  pose proof (t_chain_terminating_distinct A Ar N a1 a2 r aa ab b l t Hchain Hlast Hstep) as Hnodup.
  (* Hnodup : t_nodup l *)
  pose proof (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn b l Hchain Hwb) as Hwbelems.
  (* Hwbelems : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true *)
  (* Every element is a boundary port with an in-range position. *)
  assert (Hpos : forall x, In x l -> exists i, bound_pos_of aa' ab' a1 a2 x = Some i /\ i < aa' + ab').
  { intros x Hx.
    pose proof (wire_bound_implies_bound A Ar a1 a2 r x (Hwbelems x Hx)) as Hbound.
    unfold is_bound_port in Hbound.
    destruct (bound_pos_of aa' ab' a1 a2 x) as [i|] eqn:Hposx.
    { exists i. split.
      { reflexivity. }
      { exact (bound_pos_of_Some_range aa' ab' a1 a2 x i Hposx). } }
    { exfalso. unfold aa' in Hposx. unfold ab' in Hposx.
      rewrite Hposx in Hbound. simpl in Hbound. inversion Hbound. } }
  (* Distinct elements of the walk have distinct positions. *)
  assert (Hposinj : forall x y, In x l -> In y l -> x <> y ->
    pos_of aa' ab' a1 a2 x <> pos_of aa' ab' a1 a2 y).
  { intros x y Hx Hy Hxy.
    destruct (Hpos x Hx) as [ix [Hpx Hix]].
    destruct (Hpos y Hy) as [iy [Hpy Hiy]].
    intro Hpeq.
    unfold pos_of in Hpeq.
    rewrite Hpx in Hpeq.
    rewrite Hpy in Hpeq.
    simpl in Hpeq.
    subst iy.
    pose proof (bound_pos_of_Some_inv aa' ab' a1 a2 Hneq x ix Hix Hpx) as Hxport.
    pose proof (bound_pos_of_Some_inv aa' ab' a1 a2 Hneq y ix Hiy Hpy) as Hyport.
    apply Hxy.
    rewrite Hxport.
    rewrite <- Hyport.
    reflexivity. }
  (* The position list is t_nodup and bounded by aa' + ab'. *)
  pose proof (map_inj_nodup (pos_of aa' ab' a1 a2) l Hnodup Hposinj) as Hmapnodup.
  assert (Hmaprange : forall x, In x (map (pos_of aa' ab' a1 a2) l) -> x < aa' + ab').
  { intros x Hx.
    apply in_map in Hx.
    destruct Hx as [y [Hy Hyf]].
    destruct (Hpos y Hy) as [iy [Hpy Hiy]].
    rewrite <- Hyf.
    unfold pos_of.
    rewrite Hpy.
    simpl.
    exact Hiy. }
  pose proof (t_nodup_range_len (aa' + ab') (map (pos_of aa' ab' a1 a2) l) Hmapnodup Hmaprange) as Hlen.
  rewrite (List.length_map (pos_of aa' ab' a1 a2) l) in Hlen.
  exact Hlen.
Qed.

(** A terminating t_chain from [b] of length at most [n] whose terminal [t]
    has unbound far endpoint [q] resolves to [q] within fuel [n]: the walk
    makes [length l - 1] jumps and one final check, totalling [length l] fuel
    units, which is at most [n]. *)
Lemma t_chain_terminating_resolves (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b t : port_ref) (l : list port_ref) (q : port_ref)
      (Hc : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) t = None)
      (Hfe : far_endpoint A N t = Some q)
      (Hnb : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false)
      (Hlen : length l <= n) :
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some q.
Proof.
  generalize dependent Hlast.
  generalize dependent Hlen.
  generalize dependent n.
  induction Hc as [|b1 l1 Hs Hc1 IH1]; intros n Hlen Hlast.
  - (* l = b :: nil; t = b; need n >= 1 *)
    assert (Hn : n <> 0). { intro Hn0. subst n. simpl in Hlen. lia. }
    destruct n as [|n0].
    { exfalso. apply Hn. reflexivity. }
    simpl.
    assert (Htb : t = b).
    { unfold t_last in Hlast. simpl in Hlast.
      destruct t as [ta tp]. destruct b as [ba bp].
      inversion Hlast. subst ta tp. reflexivity. }
    subst t.
    rewrite Hfe. simpl. rewrite Hnb. simpl. reflexivity.
  - (* l = b1 :: l1 :: Hs; IH is IHIH1 (auto-named) *)
    assert (Hlast' : t_last (l1 :: Hs) = Some t).
    { rewrite (t_last_cons b1 (l1 :: Hs) (cons_ne_nil l1 Hs)) in Hlast. exact Hlast. }
    assert (HnS : exists n0, n = S n0 /\ length (l1 :: Hs) <= n0).
    { destruct n as [|n0].
      { exfalso. simpl in Hlen. lia. }
      { exists n0. split. { reflexivity. } { simpl. simpl in Hlen. lia. } } }
    destruct HnS as [n0 [Hn Hlen']]. subst n.
    simpl.
    pose proof (t_step_Some_char A Ar N a1 a2 r
               (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b1 l1 Hc1) as Hchar.
    destruct Hchar as [e [Hfeb [Hib Hwp]]].
    rewrite Hfeb. simpl.
    rewrite Hib. simpl.
    rewrite Hwp. simpl.
    exact (IHIH1 n0 Hlen' Hlast').
Qed.

Lemma t_chain_terminating_resolves_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b t : port_ref) (l : list port_ref) (q : port_ref)
      (Hc : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) t = None)
      (Hfe : far_endpoint A N t = Some q)
      (Hnb : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false)
      (Hlen : length l <= n) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some q.
Proof.
  generalize dependent Hlast.
  generalize dependent Hlen.
  generalize dependent n.
  induction Hc as [|b1 l1 Hs Hc1 IH1]; intros n Hlen Hlast.
  - (* l = b :: nil; t = b; need n >= 1 *)
    assert (Hn : n <> 0). { intro Hn0. subst n. simpl in Hlen. lia. }
    destruct n as [|n0].
    { exfalso. apply Hn. reflexivity. }
    simpl.
    assert (Htb : t = b).
    { unfold t_last in Hlast. simpl in Hlast.
      destruct t as [ta tp]. destruct b as [ba bp].
      inversion Hlast. subst ta tp. reflexivity. }
    subst t.
    rewrite Hfe. simpl. rewrite Hnb. simpl. reflexivity.
  - (* l = b1 :: l1 :: Hs; IH is IHIH1 (auto-named) *)
    assert (Hlast' : t_last (l1 :: Hs) = Some t).
    { rewrite (t_last_cons b1 (l1 :: Hs) (cons_ne_nil l1 Hs)) in Hlast. exact Hlast. }
    assert (HnS : exists n0, n = S n0 /\ length (l1 :: Hs) <= n0).
    { destruct n as [|n0].
      { exfalso. simpl in Hlen. lia. }
      { exists n0. split. { reflexivity. } { simpl. simpl in Hlen. lia. } } }
    destruct HnS as [n0 [Hn Hlen']]. subst n.
    simpl.
    pose proof (t_step_Some_char A Ar N a1 a2 r
               (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b1 l1 Hc1) as Hchar.
    destruct Hchar as [e [Hfeb [Hib Hwp]]].
    rewrite Hfeb. simpl.
    rewrite Hib. simpl.
    rewrite Hwp. simpl.
    exact (IHIH1 n0 Hlen' Hlast').
Qed.

(** If [b2] lies on a t_chain from [b1], and [b2] has a terminating t_chain
    ending at [t2], then [b1] has a terminating t_chain ending at the same
    [t2]: the walk from [b1] reaches [b2] and then follows the same
    deterministic [t_step] path as the walk from [b2]. *)
Lemma t_chain_reach_terminating (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b1 b2 : port_ref) (l1 l2 : list port_ref) (t2 : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
      (Hb2in : In b2 l1)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l2)
      (Hlast2 : t_last l2 = Some t2)
      (Hstep2 : t_step A Ar N a1 a2 r aa ab t2 = None) :
  exists l, t_chain A Ar N a1 a2 r aa ab b1 l /\
            t_last l = Some t2 /\
            t_step A Ar N a1 a2 r aa ab t2 = None.
Proof.
  generalize dependent Hb2in.
  induction Hc1 as [|b1' tl1 H Hc1' IHc1']; intros Hb2in.
  - (* l1 = b1 :: nil; hence b2 = b1 *)
    simpl in Hb2in.
    destruct Hb2in as [Hb2b|Hb2nil].
    { subst b2.
      exists l2. split.
      { exact Hc2. }
      { split. { exact Hlast2. } { exact Hstep2. } } }
    { exfalso. exact Hb2nil. }
  - (* l1 = b1' :: tl1 :: H; IH is IHIHc1' (auto-named) *)
    simpl in Hb2in.
    destruct Hb2in as [Hb2b|Hb2rest].
    + (* b2 = b1': use the terminating chain from b2 = b1' directly *)
      subst b2.
      exists l2. split.
      { exact Hc2. }
      { split. { exact Hlast2. } { exact Hstep2. } }
    + (* b2 in tl1 :: H: prepend b1' to a terminating chain from tl1 *)
      destruct Hb2rest as [Hb2tl1|Hb2H].
      * (* b2 = tl1 *)
        subst b2.
        exists (b1' :: l2). split.
        { apply (t_chain_extend_front A Ar N a1 a2 r aa ab b1' tl1 l2).
          { exact Hc1'. }
          { exact Hc2. } }
        { split.
          { rewrite (t_last_cons b1' l2 (t_chain_nonempty A Ar N a1 a2 r aa ab tl1 l2 Hc2)).
            exact Hlast2. }
          { exact Hstep2. } }
      * (* b2 in H: use the IH chain from tl1 *)
        assert (Hb2in' : In b2 (tl1 :: H)). { right. exact Hb2H. }
        pose proof (IHIHc1' Hb2in') as Hih.
        destruct Hih as [l' [Hcl' [Hlastl' Hstepl']]].
        exists (b1' :: l'). split.
        { apply (t_chain_extend_front A Ar N a1 a2 r aa ab b1' tl1 l').
          { exact Hc1'. }
          { exact Hcl'. } }
        { split.
          { rewrite (t_last_cons b1' l' (t_chain_nonempty A Ar N a1 a2 r aa ab tl1 l' Hcl')).
            exact Hlastl'. }
          { exact Hstep2. } }
Qed.

(** Two distinct wire links do not share an endpoint. If [pr] were an end of
    both, one position of each connection would resolve to [pr]; the two
    resolution walks ([t_chain]) end at the same terminal port, so one start
    lies on the other's walk. Mirroring that walk across the wires puts the
    two wire partners on a single walk, which forces them to resolve to the
    same endpoint — the two links then have identical ends, contradicting
    [l1 <> l2]. *)
Lemma wire_links_disjoint_ends (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c1 c2 : connection A) (Hc1 : In c1 (ru_conn r)) (Hc2 : In c2 (ru_conn r))
      (l1 l2 : port_ref * port_ref)
      (Hl1 : wire_link A Ar N a1 a2 r c1 = Some l1)
      (Hl2 : wire_link A Ar N a1 a2 r c2 = Some l2)
      (Hneql : l1 <> l2)
      (pr : port_ref) (Hend1 : link_end l1 pr) :
  ~ link_end l2 pr.
Proof.
  intro Hend2.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c1 l1 Hl1) as Hwc1.
  destruct Hwc1 as [i1 [j1 [qi1 [qj1 [Hwp1 [Hfe1a [Hfe1b Hlmk1]]]]]]].
  pose proof (wire_link_Some_char A Ar N a1 a2 r c2 l2 Hl2) as Hwc2.
  destruct Hwc2 as [i2 [j2 [qi2 [qj2 [Hwp2 [Hfe2a [Hfe2b Hlmk2]]]]]]].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi1 := bound_port_of_pos aa ab a1 a2 i1).
  set (bj1 := bound_port_of_pos aa ab a1 a2 j1).
  set (bi2 := bound_port_of_pos aa ab a1 a2 i2).
  set (bj2 := bound_port_of_pos aa ab a1 a2 j2).
  (* [pr] is one of the two resolved endpoints of each link. *)
  assert (Hpr1 : pr = qi1 \/ pr = qj1).
  { apply mk_link_end_cases. rewrite Hlmk1 in Hend1. exact Hend1. }
  assert (Hpr2 : pr = qi2 \/ pr = qj2).
  { apply mk_link_end_cases. rewrite Hlmk2 in Hend2. exact Hend2. }
  (* Wire-partner and wire-bound facts for both connections. *)
  assert (Hi1 : i1 < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c1 Hc1 i1
           (proj1 (wire_positions_contains A c1 i1 j1 Hwp1))). }
  assert (Hi2 : i2 < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c2 Hc2 i2
           (proj1 (wire_positions_contains A c2 i2 j2 Hwp2))). }
  assert (Hwpb1 : wire_partner_of A Ar a1 a2 r bi1 = Some bj1).
  { exact (wire_partner_of_bound_pos A Ar a1 a2 r Hneq Hconn c1 Hc1 i1 j1 Hwp1 Hi1). }
  assert (Hwpb2 : wire_partner_of A Ar a1 a2 r bi2 = Some bj2).
  { exact (wire_partner_of_bound_pos A Ar a1 a2 r Hneq Hconn c2 Hc2 i2 j2 Hwp2 Hi2). }
  assert (Hwpbj1 : wire_partner_of A Ar a1 a2 r bj1 = Some bi1).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn bi1 bj1 Hwpb1). }
  assert (Hwpbj2 : wire_partner_of A Ar a1 a2 r bj2 = Some bi2).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn bi2 bj2 Hwpb2). }
  assert (Hwirec1 : is_wire_conn A c1 = true).
  { unfold wire_positions in Hwp1.
    destruct c1 as [e1 e2]; destruct e1 as [i1'|p1]; destruct e2 as [i2'|p2];
      simpl in Hwp1; try discriminate Hwp1.
    unfold is_wire_conn. simpl. reflexivity. }
  assert (Hwirec2 : is_wire_conn A c2 = true).
  { unfold wire_positions in Hwp2.
    destruct c2 as [e1 e2]; destruct e1 as [i1'|p1]; destruct e2 as [i2'|p2];
      simpl in Hwp2; try discriminate Hwp2.
    unfold is_wire_conn. simpl. reflexivity. }
  assert (Hwb1 : is_wire_bound_pos A Ar a1 a2 r bi1 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c1 Hc1 i1
           (proj1 (wire_positions_contains A c1 i1 j1 Hwp1)) Hwirec1). }
  assert (Hwb2 : is_wire_bound_pos A Ar a1 a2 r bi2 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c2 Hc2 i2
           (proj1 (wire_positions_contains A c2 i2 j2 Hwp2)) Hwirec2). }
  assert (Hwbj1 : is_wire_bound_pos A Ar a1 a2 r bj1 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c1 Hc1 j1
           (proj2 (wire_positions_contains A c1 i1 j1 Hwp1)) Hwirec1). }
  assert (Hwbj2 : is_wire_bound_pos A Ar a1 a2 r bj2 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c2 Hc2 j2
           (proj2 (wire_positions_contains A c2 i2 j2 Hwp2)) Hwirec2). }
  destruct Hpr1 as [Hpr1|Hpr1].
  - (* pr = qi1 *)
    subst qi1.
    destruct Hpr2 as [Hpr2|Hpr2].
    + (* pr = qi2: bi1 and bi2 both resolve to pr *)
      subst qi2.
      assert (Hqq : qj1 = qj2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bi1 bj1 bi2 bj2 pr qj1 qj2
             Hwpb1 Hwpb2 Hwb1 Hwb2 Hfe1a Hfe2a Hfe1b Hfe2b). }
      subst qj2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql. reflexivity.
    + (* pr = qj2: bi1 and bj2 both resolve to pr *)
      subst qj2.
      assert (Hqq : qj1 = qi2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bi1 bj1 bj2 bi2 pr qj1 qi2
             Hwpb1 Hwpbj2 Hwb1 Hwbj2 Hfe1a Hfe2b Hfe1b Hfe2a). }
      subst qi2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql.
      exact (mk_link_comm pr qj1).
  - (* pr = qj1 *)
    subst qj1.
    destruct Hpr2 as [Hpr2|Hpr2].
    + (* pr = qi2: bj1 and bi2 both resolve to pr *)
      subst qi2.
      assert (Hqq : qi1 = qj2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bj1 bi1 bi2 bj2 pr qi1 qj2
             Hwpbj1 Hwpb2 Hwbj1 Hwb2 Hfe1b Hfe2a Hfe1a Hfe2b). }
      subst qj2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql.
      exact (mk_link_comm qi1 pr).
    + (* pr = qj2: bj1 and bj2 both resolve to pr *)
      subst qj2.
      assert (Hqq : qi1 = qi2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bj1 bi1 bj2 bi2 pr qi1 qi2
             Hwpbj1 Hwpbj2 Hwbj1 Hwbj2 Hfe1b Hfe2b Hfe1a Hfe2a). }
      subst qi2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql. reflexivity.
Qed.

(**************************************************************************)
(** ** Orientation-symmetry (half-swap) lemmas *)

(* These lemmas support [orientation_symmetric_swap] (ListNet.v): under a
   half-swap-symmetric interface ([Agent.conn_half_sym]), splicing a rule at
   ([a],[b]) and at ([b],[a]) yields isomorphic nets. The core fact is that the
   boundary position of a port in one order is the half-swap of its position in
   the other order. *)

(** The core half-swap fact: the boundary port at position [half_swap K i] in
    the ([a2],[a1]) order is the same physical port as the one at position [i]
    in the ([a1],[a2]) order. Holds for [i] in the boundary range [0 .. 2*K-1]. *)
Lemma bound_port_of_pos_half_swap (K a1 a2 : nat) (i : nat) (Hi : i < 2 * K) :
  bound_port_of_pos K K a2 a1 (half_swap K i) = bound_port_of_pos K K a1 a2 i.
Proof.
  destruct (Nat.ltb i K) eqn:Hlt.
  - (* i < K: half_swap K i = K + i; both sides = (a1, i + 1). *)
    unfold half_swap, bound_port_of_pos.
    rewrite Hlt. simpl.
    destruct (K + i <? K) eqn:Hb.
    + exfalso. apply (Nat.ltb_lt (K + i) K) in Hb. lia.
    + f_equal. rewrite Nat.add_simpl_l. reflexivity.
  - (* i >= K: half_swap K i = i - K; both sides = (a2, i - K + 1). *)
    unfold half_swap, bound_port_of_pos.
    rewrite Hlt. simpl.
    destruct (i - K <? K) eqn:Hb.
    + simpl. reflexivity.
    + exfalso. rewrite (Nat.ltb_ge (i - K) K) in Hb. lia.
Qed.

(**************************************************************************)
(** ** Half-swap invariance of the splice (the orientation-symmetry crux) *)

(** Swapping the orientation of a rule whose two LHS agents share arity [K]
    exchanges the two halves of the boundary: position [i] goes to
    [half_swap K i]. The lemmas below show that, under [conn_half_sym] (the
    interface is unchanged up to permutation when reindexed by the half-swap),
    the splice's rewiring and wire materialization are invariant under this
    exchange — which is what makes [splice_links a b r] and [splice_links b a r]
    permutations of each other. *)

(** [half_swap] is an involution on the boundary range [0 .. 2*K-1]. *)
Lemma half_swap_involution (K i : nat) (Hi : i < 2 * K) :
  half_swap K (half_swap K i) = i.
Proof.
  unfold half_swap.
  destruct (Nat.ltb i K) eqn:Hlt.
  - (* i < K: half_swap K i = K + i; then (K + i) - K = i. *)
    destruct (K + i <? K) eqn:Hb.
    + exfalso. apply (Nat.ltb_lt (K + i) K) in Hb. lia.
    + exact (Nat.add_simpl_l K i).
  - (* i >= K: half_swap K i = i - K; then K + (i - K) = i. *)
    destruct (i - K <? K) eqn:Hb.
    + assert (Hle : K <= i). { exact (proj1 (Nat.ltb_ge i K) Hlt). } lia.
    + exfalso. rewrite (Nat.ltb_ge (i - K) K) in Hb. lia.
Qed.

(** Reindexing a connection by the half-swap carries its [EpBound i] endpoint to
    [EpBound (half_swap K i)]: containment of [i] implies containment of
    [half_swap K i]. *)
Lemma sigma_conn_maps_bound (A : Type) (K : nat) (c : connection A) (i : nat) :
  conn_contains_bound A c i = true ->
  conn_contains_bound A (sigma_conn A K c) (half_swap K i) = true.
Proof.
  intro Hcont.
  unfold sigma_conn, sigma_endpoint, conn_contains_bound.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hcont; try discriminate Hcont.
  - (* (EpBound n, EpBound n0): the matching endpoint is carried to half_swap K i. *)
    destruct (n =? i) eqn:Hn; destruct (n0 =? i) eqn:Hn0; simpl in Hcont; try discriminate Hcont.
    + apply (Nat.eqb_eq n i) in Hn. subst n.
      assert (Ht : half_swap K i =? half_swap K i = true).
      { apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity. }
      rewrite Ht. simpl. reflexivity.
    + apply (Nat.eqb_eq n i) in Hn. subst n.
      assert (Ht : half_swap K i =? half_swap K i = true).
      { apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity. }
      rewrite Ht. simpl. reflexivity.
    + apply (Nat.eqb_eq n0 i) in Hn0. subst n0.
      assert (Ht : half_swap K i =? half_swap K i = true).
      { apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity. }
      rewrite Ht. destruct (half_swap K n =? half_swap K i); simpl; reflexivity.
  - (* (EpBound n, EpAgent p) *)
    apply (Nat.eqb_eq n i) in Hcont. subst n.
    apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity.
  - (* (EpAgent p, EpBound n) *)
    apply (Nat.eqb_eq n i) in Hcont. subst n.
    apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity.
Qed.

(** Canonical form preserves which boundary positions a connection occupies. *)
Lemma canon_conn_preserves_bound (A : Type) (c : connection A) (j : nat) :
  conn_contains_bound A (canon_conn A c) j = true ->
  conn_contains_bound A c j = true.
Proof.
  intro Hj.
  unfold canon_conn, conn_contains_bound.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hj; try discriminate Hj.
  - (* (EpBound n, EpBound n0): a wire; canonical form only reorders the two. *)
    destruct (n <=? n0) eqn:Hleb; simpl in Hj;
    destruct (n =? j) eqn:Hn; destruct (n0 =? j) eqn:Hn0; simpl in Hj;
    try discriminate Hj; simpl; reflexivity.
  - (* (EpBound n, EpAgent p): unchanged by canon. *)
    exact Hj.
  - (* (EpAgent p, EpBound n): rewritten EpBound-first; same position. *)
    exact Hj.
Qed.

(** Canonical form preserves the hand-off port. *)
Lemma canon_conn_handoff (A : Type) (c : connection A) :
  handoff_port A (canon_conn A c) = handoff_port A c.
Proof.
  unfold canon_conn, handoff_port.
  destruct c as [e1 e2]; destruct e1 as [i|p1]; destruct e2 as [j|p2]; simpl.
  - (* (EpBound i, EpBound j): a wire, no hand-off port in either order. *)
    destruct (Nat.leb i j); simpl; reflexivity.
  - (* (EpBound i, EpAgent p2): unchanged by canon. *)
    reflexivity.
  - (* (EpAgent p1, EpBound j): rewritten EpBound-first; same port. *)
    reflexivity.
  - (* (EpAgent p1, EpAgent p2): unchanged. *)
    reflexivity.
Qed.

(** Reindexing by the half-swap preserves the hand-off port (port numbers are
    untouched). *)
Lemma sigma_conn_handoff (A : Type) (K : nat) (c : connection A) :
  handoff_port A (sigma_conn A K c) = handoff_port A c.
Proof.
  unfold sigma_conn, sigma_endpoint, handoff_port.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl; reflexivity.
Qed.

(** Converse of [canon_conn_preserves_bound]: canonical form also reflects the
    boundary positions a connection occupies (it only reorders endpoints). *)
Lemma canon_conn_reflects_bound (A : Type) (c : connection A) (j : nat) :
  conn_contains_bound A c j = true ->
  conn_contains_bound A (canon_conn A c) j = true.
Proof.
  intro Hj.
  unfold canon_conn, conn_contains_bound.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hj; try discriminate Hj.
  - (* (EpBound n, EpBound n0): a wire; canonical form only reorders the two. *)
    destruct (n <=? n0) eqn:Hleb; simpl;
    [ exact Hj
    | destruct (n =? j); destruct (n0 =? j); simpl in Hj;
      try discriminate Hj; simpl; reflexivity ].
  - (* (EpBound n, EpAgent p): unchanged by canon. *)
    exact Hj.
  - (* (EpAgent p, EpBound n): rewritten EpBound-first; same position. *)
    exact Hj.
Qed.

(** The half-swap maps the boundary range [0 .. 2*K-1] to itself. *)
Lemma half_swap_range (K i : nat) (Hi : i < 2 * K) : half_swap K i < 2 * K.
Proof.
  unfold half_swap.
  destruct (Nat.ltb i K) eqn:Hlt.
  - apply (Nat.ltb_lt i K) in Hlt. lia.
  - assert (Hle : K <= i). { exact (proj1 (Nat.ltb_ge i K) Hlt). } lia.
Qed.

(** The crux bridge: under a half-swap-symmetric, valid, label-symmetric
    interface, redirecting an endpoint from boundary position [i] gives the same
    result as redirecting it from [half_swap K i] (the position the same physical
    port occupies in the swapped orientation). This is what makes the splice's
    rewiring invariant under the orientation swap. *)
Lemma rewire_at_bound_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (i : nat) (Hi : i < 2 * Ar (fst (ru_lhs r)))
      (e : port_ref) :
  rewire_at_bound A Ar N r i e
    = rewire_at_bound A Ar N r (half_swap (Ar (fst (ru_lhs r))) i) e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  (* Both [i] and [half_swap K i] are in the boundary range, so the lookups succeed. *)
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { rewrite Haa. unfold K. lia. }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hrange)
    as [ci [Hci Hcini]].
  assert (Heq : 2 * K = Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { rewrite Haa. lia. }
  assert (Hrange2 : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { rewrite <- Heq. exact (half_swap_range K i Hi). }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hrange2)
    as [cj [Hcj Hcjn]].
  (* [ci] carries [EpBound i]; reindexing carries it to [EpBound (half_swap K i)]. *)
  assert (Hcii : conn_contains_bound A ci i = true).
  { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
  assert (Hsig : conn_contains_bound A (sigma_conn A K ci) (half_swap K i) = true).
  { exact (sigma_conn_maps_bound A K ci i Hcii). }
  (* [canon (sigma ci)] is in the LHS multiset; by [conn_half_sym] it is in the RHS. *)
  set (F := fun c : connection A => canon_conn A (sigma_conn A K c)).
  assert (HinL : In (F ci) (map F (ru_conn r))).
  { exact (In_map F (ru_conn r) ci Hcini). }
  assert (HinR : In (F ci) (map (canon_conn A) (ru_conn r))).
  { exact (Permutation_in (F ci) Hsym HinL). }
  destruct (In_map_inv (canon_conn A) (ru_conn r) (F ci) HinR) as [cj' [Hcj'n Hcj'e]].
  (* [canon (sigma ci)] carries [EpBound (half_swap K i)], so does [canon cj'] = [canon (sigma ci)]. *)
  assert (Hcanon : conn_contains_bound A (canon_conn A (sigma_conn A K ci)) (half_swap K i) = true).
  { exact (canon_conn_reflects_bound A (sigma_conn A K ci) (half_swap K i) Hsig). }
  unfold F in Hcj'e. rewrite <- Hcj'e in Hcanon.
  assert (Hcj'b : conn_contains_bound A cj' (half_swap K i) = true).
  { exact (canon_conn_preserves_bound A cj' (half_swap K i) Hcanon). }
  (* [cj'] and [cj] both carry [EpBound (half_swap K i)]; under [conn_valid] they coincide. *)
  assert (Hseg1 : In (half_swap K i) (bound_seg A cj')).
  { exact (conn_contains_bound_In_seg A cj' (half_swap K i) Hcj'b). }
  assert (Hcjb : conn_contains_bound A cj (half_swap K i) = true).
  { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
  assert (Hseg2 : In (half_swap K i) (bound_seg A cj)).
  { exact (conn_contains_bound_In_seg A cj (half_swap K i) Hcjb). }
  assert (Hcj'eq : cj' = cj).
  { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
           cj' cj Hcj'n Hcjn (half_swap K i) Hseg1 Hseg2). }
  subst cj'.
  (* The hand-off port is invariant along the chain ci -> sigma ci -> canon (sigma ci) = canon cj. *)
  assert (Hhp : handoff_port A ci = handoff_port A cj).
  { rewrite <- (sigma_conn_handoff A K ci), <- (canon_conn_handoff A (sigma_conn A K ci)),
            <- Hcj'e, (canon_conn_handoff A cj). reflexivity. }
  unfold rewire_at_bound. rewrite Hci, Hcj. rewrite Hhp. reflexivity.
Qed.

(** Pointwise form of the bridge: under a label-symmetric, valid, half-swap-
    symmetric interface, rewiring an endpoint is invariant under swapping the
    orientation ([a1,a2] -> [a2,a1]). Trivial when [a1 = a2]; otherwise each
    boundary port of [a1] (resp. [a2]) sits at the half-swap of its position in
    the other order, so the bridge applies. *)
Lemma rewire_endpoint_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  rewire_endpoint A Ar N a1 a2 r e = rewire_endpoint A Ar N a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    destruct e as [x p].
    destruct (Nat.eqb x a1) eqn:Hx1.
    + (* x = a1 *)
      apply (Nat.eqb_eq x a1) in Hx1. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo; destruct (Nat.leb p K) eqn:Hhi.
      * (* 1 <= p <= K: in range; the bridge applies. *)
        rewrite (rewire_endpoint_a1 A Ar N a1 a2 r p Hlo Hhi).
        simpl. rewrite Heq. simpl.
        assert (Heq1 : a1 =? a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
        rewrite Heq1. simpl.
        destruct p as [|p'] eqn:Hp.
        -- exfalso. simpl in Hlo. discriminate Hlo.
        -- assert (Hsp : S p' <= K). { exact (proj1 (Nat.leb_le (S p') K) Hhi). }
           assert (Hprange : p' < 2 * K). { lia. }
           rewrite Haa. rewrite Hhi. simpl.
           rewrite Nat.sub_0_r.
           change (rewire_at_bound A Ar N r p' (a1, S p') = rewire_at_bound A Ar N r (K + p') (a1, S p')).
           rewrite (rewire_at_bound_half_swap A Ar N r Hlabel Hvalid Hsym p' Hprange (a1, S p')).
           f_equal. change (half_swap K p' = K + p').
           unfold half_swap. destruct (Nat.ltb p' K) eqn:Hlt.
           { reflexivity. }
           exfalso. rewrite (Nat.ltb_ge p' K) in Hlt. lia.
      * (* p > K: out of range; both orders keep (a1, p). *)
        simpl. destruct p as [|p'] eqn:Hp.
        -- exfalso. simpl in Hlo. discriminate Hlo.
        -- rewrite Heq.
           assert (Heq1 : a1 =? a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
           rewrite Heq1.
           assert (Hlf : S p' <=? Ar (fst (ru_lhs r)) = false). { unfold K in Hhi. exact Hhi. }
           rewrite Hlf.
           assert (Hrs : S p' <=? Ar (snd (ru_lhs r)) = false). { rewrite Haa. exact Hhi. }
           rewrite Hrs.
           simpl. reflexivity.
      * (* p < 1: out of range; both orders keep (a1, p). *)
        simpl. destruct p as [|p'] eqn:Hp.
        -- rewrite Heq.
           assert (Heq1 : a1 =? a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
           rewrite Heq1. simpl. reflexivity.
        -- exfalso. simpl in Hlo. discriminate Hlo.
      * (* p < 1 and p > K: contradictory. *)
        destruct p as [|p'] eqn:Hp.
        -- simpl in Hhi. discriminate Hhi.
        -- simpl in Hlo. discriminate Hlo.
    + (* x <> a1 *)
      destruct (Nat.eqb x a2) eqn:Hx2.
      * (* x = a2: symmetric to x = a1. *)
        apply (Nat.eqb_eq x a2) in Hx2. subst x.
        destruct (Nat.leb 1 p) eqn:Hlo; destruct (Nat.leb p K) eqn:Hhi.
        -- (* 1 <= p <= K: in range; the bridge applies. *)
          assert (Hneq : a1 <> a2).
          { intro H.
            apply (proj2 (Nat.eqb_eq a1 a2)) in H.
            rewrite H in Heq.
            discriminate Heq. }
          assert (Hhis : p <=? Ar (snd (ru_lhs r)) = true). { rewrite Haa. exact Hhi. }
          rewrite (rewire_endpoint_a2 A Ar N a1 a2 r Hneq p Hlo Hhis).
          simpl.
          assert (Heq2 : a2 =? a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
          rewrite Heq2. simpl.
          destruct p as [|p'] eqn:Hp.
          --- exfalso. simpl in Hlo. discriminate Hlo.
          --- assert (Hhi' : S p' <=? Ar (fst (ru_lhs r)) = true). { unfold K in Hhi. exact Hhi. }
             rewrite Hhi'.
             simpl.
             rewrite Nat.sub_0_r.
             change (rewire_at_bound A Ar N r (K + p') (a2, S p') = rewire_at_bound A Ar N r p' (a2, S p')).
             assert (Hsp : S p' <= K). { exact (proj1 (Nat.leb_le (S p') K) Hhi). }
             assert (Hprange : K + p' < 2 * K). { lia. }
             rewrite (rewire_at_bound_half_swap A Ar N r Hlabel Hvalid Hsym (K + p') Hprange (a2, S p')).
             f_equal. change (half_swap K (K + p') = p').
             unfold half_swap. destruct (Nat.ltb (K + p') K) eqn:Hlt.
             { exfalso. apply (Nat.ltb_lt (K + p') K) in Hlt. lia. }
             rewrite Nat.add_simpl_l. reflexivity.
        -- (* p > K: out of range; both orders keep (a2, p). *)
          simpl. destruct p as [|p'] eqn:Hp.
          --- exfalso. simpl in Hlo. discriminate Hlo.
          --- assert (Hneq : a2 =? a1 = false). { rewrite Nat.eqb_sym. exact Heq. }
             rewrite Hneq.
             assert (Heq2 : a2 =? a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
             rewrite Heq2.
             assert (Hlf : S p' <=? Ar (fst (ru_lhs r)) = false). { unfold K in Hhi. exact Hhi. }
             rewrite Hlf.
             assert (Hrs : S p' <=? Ar (snd (ru_lhs r)) = false). { rewrite Haa. exact Hhi. }
             rewrite Hrs.
             simpl. reflexivity.
        -- (* p < 1: out of range; both orders keep (a2, p). *)
          simpl. destruct p as [|p'] eqn:Hp.
          --- assert (Hneq : a2 =? a1 = false). { rewrite Nat.eqb_sym. exact Heq. }
             rewrite Hneq.
             assert (Heq2 : a2 =? a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
             rewrite Heq2. simpl. reflexivity.
          --- exfalso. simpl in Hlo. discriminate Hlo.
        -- (* p < 1 and p > K: contradictory. *)
          destruct p as [|p'] eqn:Hp.
          --- simpl in Hhi. discriminate Hhi.
          --- simpl in Hlo. discriminate Hlo.
      * (* x <> a1 and x <> a2: both orders keep (x, p). *)
        simpl. rewrite Hx1. rewrite Hx2. simpl. reflexivity.
  Qed.

(** The main–main-link test is symmetric in the orientation: swapping
    ([a1],[a2]) leaves [is_main_main_link] unchanged (the two disjuncts are
    exchanged). *)
Lemma is_main_main_link_sym (a1 a2 : nat) (l : port_ref * port_ref) :
  is_main_main_link a1 a2 l = is_main_main_link a2 a1 l.
Proof.
  unfold is_main_main_link.
  destruct l as [[x u] [y v]]; simpl.
  destruct (Nat.eqb x a1) eqn:H1; destruct (Nat.eqb u 0) eqn:H2;
    destruct (Nat.eqb y a2) eqn:H3; destruct (Nat.eqb v 0) eqn:H4;
    destruct (Nat.eqb x a2) eqn:H5; destruct (Nat.eqb y a1) eqn:H6;
    simpl; reflexivity.
Qed.

(** Reindexing a connection by the half-swap preserves whether it is a wire
    (both endpoints stay [EpBound]). *)
Lemma is_wire_conn_sigma (A : Type) (K : nat) (c : connection A) :
  is_wire_conn A (sigma_conn A K c) = is_wire_conn A c.
Proof.
  unfold is_wire_conn, sigma_conn, sigma_endpoint.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl; reflexivity.
Qed.

(** Canonical form preserves whether a connection is a wire (it only reorders
    the two endpoints). *)
Lemma is_wire_conn_canon (A : Type) (c : connection A) :
  is_wire_conn A (canon_conn A c) = is_wire_conn A c.
Proof.
  unfold is_wire_conn, canon_conn.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl.
  - (* (EpBound n, EpBound n0): a wire; canon only reorders the two. *)
    destruct (Nat.leb n n0); simpl; reflexivity.
  - (* (EpBound n, EpAgent p): unchanged by canon. *)
    reflexivity.
  - (* (EpAgent p, EpBound n0): rewritten EpBound-first; not a wire either way. *)
    reflexivity.
  - (* (EpAgent p, EpAgent p0): unchanged. *)
    reflexivity.
Qed.

(** Swapping the orientation ([a1],[a2]) -> ([a2],[a1]) with [a1 <> a2]
    reindexes the boundary position of a port by the half-swap: a port at
    position [i] in the ([a1],[a2]) order sits at position [half_swap K i] in
    the ([a2],[a1]) order, and a non-boundary port stays non-boundary. *)
Lemma bound_pos_of_swap_neq (K a1 a2 : nat) (Hneq : a1 <> a2) (e : port_ref) :
  (forall i, bound_pos_of K K a1 a2 e = Some i ->
            bound_pos_of K K a2 a1 e = Some (half_swap K i)) /\
  (bound_pos_of K K a1 a2 e = None -> bound_pos_of K K a2 a1 e = None).
Proof.
  split.
  - (* Some i -> Some (half_swap K i) *)
    intros i Hi.
    destruct e as [x p].
    unfold bound_pos_of in Hi.
    destruct (Nat.eqb x a1) eqn:Hx1.
    + (* x = a1 (hence x <> a2): position p - 1, half-swap to K + (p - 1). *)
      apply (proj1 (Nat.eqb_eq x a1)) in Hx1. subst x.
      change ((if Nat.leb 1 p && Nat.leb p K then Some (p - 1) else None) = Some i) in Hi.
      destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
      * apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p K))) in Hrange.
        destruct Hrange as [Hlo Hhi].
        injection Hi as Hip. subst i.
        assert (Hneqb : Nat.eqb a1 a2 = false).
        { apply (not_true_is_false (Nat.eqb a1 a2)).
          intro H. apply (proj1 (Nat.eqb_eq a1 a2)) in H. apply Hneq. exact H. }
        unfold bound_pos_of.
        rewrite Hneqb.
        assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
        rewrite Heq.
        rewrite Hlo, Hhi.
        simpl.
        assert (Hipr : p - 1 < K).
        { pose proof (proj1 (Nat.leb_le 1 p) Hlo) as H1le.
          pose proof (proj1 (Nat.leb_le p K) Hhi) as Hple.
          lia. }
        unfold half_swap.
        destruct (Nat.ltb (p - 1) K) eqn:Hlt.
        { reflexivity. }
        exfalso. rewrite (Nat.ltb_ge (p - 1) K) in Hlt. lia.
      * inversion Hi.
    + (* x <> a1 *)
      destruct (Nat.eqb x a2) eqn:Hx2.
      * (* x = a2 (hence x <> a1): position K + (p - 1), half-swap to p - 1. *)
        apply (proj1 (Nat.eqb_eq x a2)) in Hx2. subst x.
        change ((if Nat.leb 1 p && Nat.leb p K then Some (K + (p - 1)) else None) = Some i) in Hi.
        destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
        ** apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p K))) in Hrange.
           destruct Hrange as [Hlo Hhi].
           injection Hi as Hip. subst i.
           unfold bound_pos_of.
           assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
           rewrite Heq.
           rewrite Hlo, Hhi.
           simpl.
           unfold half_swap.
           destruct (Nat.ltb (K + (p - 1)) K) eqn:Hlt.
           { exfalso. apply (Nat.ltb_lt (K + (p - 1)) K) in Hlt. lia. }
           rewrite Nat.add_simpl_l. reflexivity.
        ** inversion Hi.
      * (* x <> a1 and x <> a2: not a boundary port in either order. *)
        inversion Hi.
  - (* None -> None *)
    intro Hnone.
    destruct e as [x p].
    unfold bound_pos_of in Hnone.
    destruct (Nat.eqb x a1) eqn:Hx1.
    + (* x = a1 (hence x <> a2) *)
      apply (proj1 (Nat.eqb_eq x a1)) in Hx1. subst x.
      change ((if Nat.leb 1 p && Nat.leb p K then Some (p - 1) else None) = None) in Hnone.
      destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
      * inversion Hnone.
      * unfold bound_pos_of.
        assert (Hneqb : Nat.eqb a1 a2 = false).
        { apply (not_true_is_false (Nat.eqb a1 a2)).
          intro H. apply (proj1 (Nat.eqb_eq a1 a2)) in H. apply Hneq. exact H. }
        rewrite Hneqb.
        assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
        rewrite Heq.
        rewrite Hrange.
        simpl.
        reflexivity.
    + (* x <> a1 *)
      destruct (Nat.eqb x a2) eqn:Hx2.
      * (* x = a2 (hence x <> a1) *)
        apply (proj1 (Nat.eqb_eq x a2)) in Hx2. subst x.
        change ((if Nat.leb 1 p && Nat.leb p K then Some (K + (p - 1)) else None) = None) in Hnone.
        destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
        ** inversion Hnone.
        ** unfold bound_pos_of.
           assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
           rewrite Heq.
           rewrite Hrange.
           simpl.
           reflexivity.
      * (* x <> a1 and x <> a2: not a boundary port in either order. *)
        unfold bound_pos_of.
        rewrite Hx2.
        rewrite Hx1.
        simpl.
        reflexivity.
Qed.

Lemma is_wire_bound_pos_half_swap (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  is_wire_bound_pos A Ar a1 a2 r e = is_wire_bound_pos A Ar a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  unfold is_wire_bound_pos.
  rewrite Haa.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    destruct (bound_pos_of (Ar (fst (ru_lhs r))) K a1 a2 e) as [i|] eqn:Hbp.
    + (* e is a boundary port at position i in the (a1,a2) order. *)
      assert (Hswap : bound_pos_of (Ar (fst (ru_lhs r))) K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap.
      assert (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
      { apply (bound_pos_of_Some_range (Ar (fst (ru_lhs r))) K a1 a2 e i) in Hbp.
        rewrite <- Haa in Hbp.
        exact Hbp. }
      assert (Hi2 : i < 2 * K). { lia. }
      assert (Hhs2 : half_swap K i < 2 * K). { exact (half_swap_range K i Hi2). }
      assert (Hhs : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
      { lia. }
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hi)
        as [ci [Hci Hcini]].
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hhs)
        as [cj [Hcj Hcjn]].
      rewrite Hci, Hcj.
      simpl.
      (* ci carries EpBound i; reindexing carries it to EpBound (half_swap K i). *)
      assert (Hcii : conn_contains_bound A ci i = true).
      { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
      assert (Hsig : conn_contains_bound A (sigma_conn A K ci) (half_swap K i) = true).
      { exact (sigma_conn_maps_bound A K ci i Hcii). }
      set (F := fun c : connection A => canon_conn A (sigma_conn A K c)).
      assert (HinL : In (F ci) (map F (ru_conn r))).
      { exact (In_map F (ru_conn r) ci Hcini). }
      assert (HinR : In (F ci) (map (canon_conn A) (ru_conn r))).
      { exact (Permutation_in (F ci) Hsym HinL). }
      destruct (In_map_inv (canon_conn A) (ru_conn r) (F ci) HinR) as [cj' [Hcj'n Hcj'e]].
      assert (Hcanon : conn_contains_bound A (canon_conn A (sigma_conn A K ci)) (half_swap K i) = true).
      { exact (canon_conn_reflects_bound A (sigma_conn A K ci) (half_swap K i) Hsig). }
      unfold F in Hcj'e. rewrite <- Hcj'e in Hcanon.
      assert (Hcj'b : conn_contains_bound A cj' (half_swap K i) = true).
      { exact (canon_conn_preserves_bound A cj' (half_swap K i) Hcanon). }
      assert (Hseg1 : In (half_swap K i) (bound_seg A cj')).
      { exact (conn_contains_bound_In_seg A cj' (half_swap K i) Hcj'b). }
      assert (Hcjb : conn_contains_bound A cj (half_swap K i) = true).
      { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
      assert (Hseg2 : In (half_swap K i) (bound_seg A cj)).
      { exact (conn_contains_bound_In_seg A cj (half_swap K i) Hcjb). }
      assert (Hcj'eq : cj' = cj).
      { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
               cj' cj Hcj'n Hcjn (half_swap K i) Hseg1 Hseg2). }
      subst cj'.
      assert (Hwc : is_wire_conn A ci = is_wire_conn A cj).
      { rewrite <- (is_wire_conn_canon A cj).
        rewrite Hcj'e.
        rewrite (is_wire_conn_canon A (sigma_conn A K ci)).
        rewrite (is_wire_conn_sigma A K ci).
        reflexivity. }
      exact Hwc.
    + (* e is not a boundary port in the (a1,a2) order. *)
      assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r))) K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone.
      simpl.
      reflexivity.
Qed.
(** The P1 filter predicate of [splice_links] — "not the main–main link and not
    incident to a wire boundary" — is orientation-independent under a
    label-symmetric, valid, half-swap-symmetric interface. This is what lets the
    filtered (and rewired) original links of [splice_links a b r] and
    [splice_links b a r] coincide. *)
Lemma splice_filter_half_swap (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (l : port_ref * port_ref) :
  negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound A Ar a1 a2 r l)
  = negb (is_main_main_link a2 a1 l) && negb (link_incident_wire_bound A Ar a2 a1 r l).
Proof.
  assert (Hmm : is_main_main_link a1 a2 l = is_main_main_link a2 a1 l).
  { exact (is_main_main_link_sym a1 a2 l). }
  assert (Hw1 : is_wire_bound_pos A Ar a1 a2 r (fst l) = is_wire_bound_pos A Ar a2 a1 r (fst l)).
  { exact (is_wire_bound_pos_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym (fst l)). }
  assert (Hw2 : is_wire_bound_pos A Ar a1 a2 r (snd l) = is_wire_bound_pos A Ar a2 a1 r (snd l)).
  { exact (is_wire_bound_pos_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym (snd l)). }
  unfold link_incident_wire_bound.
  rewrite Hw1, Hw2.
  rewrite Hmm.
  reflexivity.
Qed.

(** The first segment of [splice_links] — the rewired, filtered original links —
    is orientation-independent under a label-symmetric, valid, half-swap-symmetric
    interface: the filter predicate coincides ([splice_filter_half_swap]) and each
    rewired link coincides endpoint-wise ([rewire_endpoint_half_swap]), so the
    whole segment is *equal*, not merely permuted. *)
Lemma splice_links_P1_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r) :
  map (fun l => mk_link (fst (rewire_link A Ar N a1 a2 r l))
                        (snd (rewire_link A Ar N a1 a2 r l)))
      (filter (fun l => negb (is_main_main_link a1 a2 l)
                    && negb (link_incident_wire_bound A Ar a1 a2 r l))
              (nt_links N))
  =
  map (fun l => mk_link (fst (rewire_link A Ar N a2 a1 r l))
                        (snd (rewire_link A Ar N a2 a1 r l)))
      (filter (fun l => negb (is_main_main_link a2 a1 l)
                    && negb (link_incident_wire_bound A Ar a2 a1 r l))
              (nt_links N)).
Proof.
  rewrite <- (filter_ext
                (fun l => negb (is_main_main_link a1 a2 l)
                     && negb (link_incident_wire_bound A Ar a1 a2 r l))
                (fun l => negb (is_main_main_link a2 a1 l)
                     && negb (link_incident_wire_bound A Ar a2 a1 r l))
                (fun l => splice_filter_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym l)
                (nt_links N)).
  apply map_ext.
  intros l.
  unfold rewire_link.
  f_equal.
  - exact (rewire_endpoint_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (fst l)).
  - exact (rewire_endpoint_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (snd l)).
Qed.

(**************************************************************************)
(** ** Wire materialization under the half-swap (helper 5) *)

(** [wire_links a1 a2 r] and [wire_links a2 a1 r] are permutations of each other
    under a label-symmetric, valid, half-swap-symmetric interface. The route:
    the wire materialization depends on the rule only through the identification
    graph on the boundary ports, and that graph is invariant under the half-swap
    (same physical ports, same net, same wire connections up to permutation).
    The lemmas below establish the invariance bottom-up: the resolver, the
    single wire link, and finally the deduplicated list of wire links. *)

(** [flat_map] commutes with [map] on the outer list: folding [f] after mapping
    [g] is the same as folding [f o g] directly. *)
Lemma flat_map_comp (A B C : Type) (f : B -> list C) (g : A -> B) (l : list A) :
  flat_map (fun x => f (g x)) l = flat_map f (map g l).
Proof.
  induction l as [|h t IH]; simpl.
  - reflexivity.
  - f_equal. apply IH.
Qed.

(** A port is a boundary port in the ([a1],[a2]) order exactly when it is one in
    the ([a2],[a1]) order: the boundary set is orientation-independent. *)
Lemma is_bound_port_sym (K a1 a2 : nat) (e : port_ref) :
  is_bound_port K K a1 a2 e = is_bound_port K K a2 a1 e.
Proof.
  unfold is_bound_port.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    destruct (bound_pos_of K K a1 a2 e) as [i|] eqn:Hbp.
    + (* e is a boundary port: both orders report true. *)
      simpl.
      assert (Hswap : bound_pos_of K K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap. simpl. reflexivity.
    + (* e is not a boundary port: both orders report false. *)
      simpl.
      assert (Hnone : bound_pos_of K K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone. simpl. reflexivity.
Qed.

(** A wire link is invariant under swapping its two boundary positions: the two
    resolved endpoints are exchanged and [mk_link] is symmetric. This is what
    makes [wire_link] insensitive to the endpoint order of a wire connection
    (and hence to [canon_conn]). *)
Lemma wire_link_swap_positions (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (i j : nat) :
  wire_link A Ar N a1 a2 r (EpBound i, EpBound j)
  = wire_link A Ar N a1 a2 r (EpBound j, EpBound i).
Proof.
  unfold wire_link.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (ms := aa + ab).
  set (Ri := resolve_wire_endpoint_ho A Ar N a1 a2 r ms (bound_port_of_pos aa ab a1 a2 i)).
  set (Rj := resolve_wire_endpoint_ho A Ar N a1 a2 r ms (bound_port_of_pos aa ab a1 a2 j)).
  change (match Ri, Rj with
          | Some qi, Some qj => Some (mk_link qi qj)
          | _, _ => None
          end
  =
  match Rj, Ri with
          | Some qi, Some qj => Some (mk_link qi qj)
          | _, _ => None
          end).
  destruct Ri as [qi|]; destruct Rj as [qj|].
  - simpl. rewrite (mk_link_comm qi qj). reflexivity.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - simpl. reflexivity.
Qed.

(** [wire_link] is invariant under [canon_conn]: canonicalization only reorders a
    wire's two boundary positions (or a hand-off's endpoints), neither of which
    changes the materialized link. *)
Lemma wire_link_canon_inv (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (c : connection A) :
  wire_link A Ar N a1 a2 r c = wire_link A Ar N a1 a2 r (canon_conn A c).
Proof.
  unfold canon_conn.
  destruct c as [e1 e2].
  destruct e1 as [i | p].
  destruct e2 as [j | q].
  - (* (EpBound i, EpBound j): a wire. *)
    destruct (i <=? j) eqn:Hle.
    + (* i <= j: canon c = c. *)
      reflexivity.
    + (* i > j: canon c = (EpBound j, EpBound i). *)
      exact (wire_link_swap_positions A Ar N a1 a2 r i j).
  - (* (EpBound i, EpAgent q): canon c = c; not a wire, both None. *)
    reflexivity.
  - (* (EpAgent p, e2): destruct e2. *)
    destruct e2 as [j | q].
    + (* (EpAgent p, EpBound j): canon c = (EpBound j, EpAgent p); not a wire, both None. *)
      unfold wire_link. simpl.
      reflexivity.
    + (* (EpAgent p, EpAgent q): canon c = c. *)
      reflexivity.
Qed.

(** Under [conn_half_sym], the connection carrying boundary position [i] and the
    connection carrying the half-swapped position [half_swap K i] are canonically
    sigma-related: canonicalizing the half-swap reindexing of the former yields
    the latter. This is the bridge that transfers wire-ness, hand-off ports, and
    partner positions across the orientation swap. *)
Lemma canon_sigma_ci_eq_canon_cj (A : Type) (Ar : A -> nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (ci cj : connection A)
      (Hcini : In ci (ru_conn r)) (Hcjn : In cj (ru_conn r))
      (i : nat)
      (Hci : conn_contains_bound A ci i = true)
      (Hcj : conn_contains_bound A cj (half_swap (Ar (fst (ru_lhs r))) i) = true) :
  canon_conn A (sigma_conn A (Ar (fst (ru_lhs r))) ci) = canon_conn A cj.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Hsig : conn_contains_bound A (sigma_conn A K ci) (half_swap K i) = true).
  { exact (sigma_conn_maps_bound A K ci i Hci). }
  set (F := fun c : connection A => canon_conn A (sigma_conn A K c)).
  assert (HinL : In (F ci) (map F (ru_conn r))).
  { exact (In_map F (ru_conn r) ci Hcini). }
  assert (HinR : In (F ci) (map (canon_conn A) (ru_conn r))).
  { exact (Permutation_in (F ci) Hsym HinL). }
  destruct (In_map_inv (canon_conn A) (ru_conn r) (F ci) HinR) as [cj' [Hcj'n Hcj'e]].
  assert (Hcanon : conn_contains_bound A (canon_conn A (sigma_conn A K ci)) (half_swap K i) = true).
  { exact (canon_conn_reflects_bound A (sigma_conn A K ci) (half_swap K i) Hsig). }
  unfold F in Hcj'e. rewrite <- Hcj'e in Hcanon.
  assert (Hcj'b : conn_contains_bound A cj' (half_swap K i) = true).
  { exact (canon_conn_preserves_bound A cj' (half_swap K i) Hcanon). }
  assert (Hseg1 : In (half_swap K i) (bound_seg A cj')).
  { exact (conn_contains_bound_In_seg A cj' (half_swap K i) Hcj'b). }
  assert (Hseg2 : In (half_swap K i) (bound_seg A cj)).
  { exact (conn_contains_bound_In_seg A cj (half_swap K i) Hcj). }
  assert (Hcj'eq : cj' = cj).
  { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
           cj' cj Hcj'n Hcjn (half_swap K i) Hseg1 Hseg2). }
  subst cj'.
  symmetry. exact Hcj'e.
Qed.

(** Being a wire (a [EpBound]/[EpBound] connection) is invariant under the
    half-swap reindexing: [sigma] only changes boundary positions, never endpoint
    kinds. *)
Lemma wire_positions_none_sigma (A : Type) (K : nat) (c : connection A) :
  wire_positions A c = None <-> wire_positions A (sigma_conn A K c) = None.
Proof.
  split.
  - intro H.
    destruct c as [e1 e2]; destruct e1; destruct e2.
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
  - intro H.
    destruct c as [e1 e2]; destruct e1; destruct e2.
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
Qed.

(** [wire_positions c = None] is the same as [c] not being a wire ([is_wire_conn]). *)
Lemma wire_positions_none_iff_is_wire (A : Type) (c : connection A) :
  wire_positions A c = None <-> is_wire_conn A c = false.
Proof.
  split.
  - intro H.
    destruct c as [e1 e2]; destruct e1 as [i | p]; destruct e2 as [j | q].
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
  - intro H.
    destruct c as [e1 e2]; destruct e1 as [i | p]; destruct e2 as [j | q].
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
Qed.



(** If [c] is a wire at positions [(j,k)] and [c'] is a wire at positions
    [(j',k')], and [canon (sigma c) = canon c'], then the position-pair of [c']
    is a permutation of the half-swap of the position-pair of [c]: either
    [(j',k') = (half_swap K j, half_swap K k)] or [(j',k') = (half_swap K k,
    half_swap K j)]. *)
Lemma wire_positions_sigma_canon (A : Type) (K : nat) (c c' : connection A)
      (j k j' k' : nat)
      (Hc : wire_positions A c = Some (j, k))
      (Hc' : wire_positions A c' = Some (j', k'))
      (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c') :
  (j' = half_swap K j /\ k' = half_swap K k)
  \/ (j' = half_swap K k /\ k' = half_swap K j).
Proof.
  set (hsj := half_swap K j).
  set (hsk := half_swap K k).
  assert (Hceq : c = (EpBound j, EpBound k)).
  { unfold wire_positions in Hc.
    destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hc; try discriminate Hc.
    - injection Hc. intros. subst. reflexivity. }
  subst c.
  assert (Hc'eq : c' = (EpBound j', EpBound k')).
  { unfold wire_positions in Hc'.
    destruct c' as [f1 f2]; destruct f1; destruct f2; simpl in Hc'.
    + injection Hc'. intros. subst. reflexivity.
    + discriminate Hc'.
    + discriminate Hc'.
    + discriminate Hc'. }
  subst c'.
  change (canon_conn A (EpBound hsj, EpBound hsk) = canon_conn A (EpBound j', EpBound k')) in Hcanon.
  unfold canon_conn in Hcanon.
  simpl in Hcanon.
  destruct (hsj <=? hsk) eqn:Hs.
  - (* hsj <= hsk: canon (sigma c) = (EpBound hsj, EpBound hsk). *)
    change (hsj <=? hsk) with true in Hcanon.
    simpl in Hcanon.
    destruct (j' <=? k') eqn:Ht.
    ++ (* j' <= k': (hsj,hsk) = (j',k'), so j' = hsj, k' = hsk. *)
       change (j' <=? k') with true in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       left. split. reflexivity. reflexivity.
    ++ (* j' > k': (hsj,hsk) = (k',j'), so j' = hsk, k' = hsj. *)
       change (j' <=? k') with false in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       right. split. reflexivity. reflexivity.
  - (* hsj > hsk: canon (sigma c) = (EpBound hsk, EpBound hsj). *)
    change (hsj <=? hsk) with false in Hcanon.
    simpl in Hcanon.
    destruct (j' <=? k') eqn:Ht.
    ++ (* j' <= k': (hsk,hsj) = (j',k'), so j' = hsk, k' = hsj. *)
       change (j' <=? k') with true in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       right. split. reflexivity. reflexivity.
    ++ (* j' > k': (hsk,hsj) = (k',j'), so j' = hsj, k' = hsk. *)
       change (j' <=? k') with false in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       left. split. reflexivity. reflexivity.
Qed.

(** A boundary position carried by a connection of a valid interface lies in
    the boundary range [0 .. Ar (fst lhs) + Ar (snd lhs)). *)
Lemma conn_bound_pos_range (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn)
      (c : connection A) (Hc : In c conn) (i : nat) (Hi : In i (bound_seg A c)) :
  i < Ar (fst lhs) + Ar (snd lhs).
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  assert (Hflat : In i (bound_flat A conn)).
  { unfold bound_flat. change (In i (flat_map (bound_seg A) conn)).
    apply (proj2 (in_flat_map (bound_seg A) conn i)).
    exists c. split; [exact Hc | exact Hi]. }
  apply (Permutation_in i (conn_valid_bound A Ar lhs rhs conn H)) in Hflat.
  apply (proj1 (in_seq n 0 i)) in Hflat.
  exact (proj2 Hflat).
Qed.

(** The half-swap is injective on the boundary range [0 .. 2*K). *)
Lemma half_swap_inj (K j k : nat) (Hj : j < 2*K) (Hk : k < 2*K) :
  half_swap K j = half_swap K k -> j = k.
Proof.
  intro H.
  unfold half_swap in H.
  destruct (Nat.ltb j K) eqn:Hjb.
  - change (K + j = if Nat.ltb k K then K + k else k - K) in H.
    destruct (Nat.ltb k K) eqn:Hkb.
    + change (K + j = K + k) in H. apply Nat.add_cancel_l in H. exact H.
    + change (K + j = k - K) in H. exfalso. lia.
  - change (j - K = if Nat.ltb k K then K + k else k - K) in H.
    destruct (Nat.ltb k K) eqn:Hkb.
    + change (j - K = K + k) in H. exfalso. lia.
    + change (j - K = k - K) in H.
      apply (proj1 (Nat.ltb_ge j K)) in Hjb.
      apply (proj1 (Nat.ltb_ge k K)) in Hkb.
      assert (Hj' : j = (j - K) + K). { symmetry. exact (Nat.sub_add K j Hjb). }
      assert (Hk' : k = (k - K) + K). { symmetry. exact (Nat.sub_add K k Hkb). }
      rewrite Hj', Hk'. rewrite H. reflexivity.
Qed.

(** Two in-range bound ports (with distinct agents) are equal exactly when
    their positions are equal. *)
Lemma bp_eqb_iff_eqb (K a1 a2 : nat) (Hneq : a1 <> a2) (x y : nat)
      (Hx : x < 2*K) (Hy : y < 2*K) :
  port_ref_eqb (bound_port_of_pos K K a1 a2 x) (bound_port_of_pos K K a1 a2 y)
  = Nat.eqb x y.
Proof.
  assert (Hx' : x < K + K). { lia. }
  assert (Hy' : y < K + K). { lia. }
  destruct (Nat.eqb x y) eqn:Hxy.
  - (* x = y *)
    apply (proj1 (Nat.eqb_eq x y)) in Hxy. subst y.
    change (port_ref_eqb (bound_port_of_pos K K a1 a2 x) (bound_port_of_pos K K a1 a2 x) = true).
    apply (proj2 (port_ref_eqb_spec _ _)). reflexivity.
  - (* x <> y *)
    assert (Hneq_xy : x <> y).
    { intro H. apply (proj2 (Nat.eqb_eq x y)) in H. rewrite H in Hxy. discriminate Hxy. }
    assert (Hne : bound_port_of_pos K K a1 a2 x <> bound_port_of_pos K K a1 a2 y).
    { intro Heq. apply Hneq_xy.
      exact (bound_port_of_pos_inj K K a1 a2 Hneq x y Hx' Hy' Heq). }
    destruct (port_ref_eqb (bound_port_of_pos K K a1 a2 x) (bound_port_of_pos K K a1 a2 y)) eqn:Hpb.
    + exfalso. apply Hne. apply (proj1 (port_ref_eqb_spec _ _)). exact Hpb.
    + reflexivity.
Qed.

(** The "other position" of a wire is preserved by the half-swap: when the
    position-pair [(j',k')] is a permutation of [(half_swap K j, half_swap K k)],
    the partner position of [i] (the other of {j,k}) is the half-swap of the
    partner position in the swapped orientation. *)
Lemma partner_other_half_swap (K : nat) (i j k j' k' : nat)
      (Hi : i < 2*K) (Hj : j < 2*K) (Hk : k < 2*K)
      (Hmem : i = j \/ i = k)
      (Hneq : j <> k)
      (Hperm : (j' = half_swap K j /\ k' = half_swap K k)
             \/ (j' = half_swap K k /\ k' = half_swap K j)) :
  (if Nat.eqb (half_swap K i) j' then k' else j')
  = half_swap K (if Nat.eqb i j then k else j).
Proof.
  destruct Hmem as [Hij | Hik].
  - (* i = j *)
    subst j.
    assert (Hik' : i <> k). { intro H. apply Hneq. exact H. }
    destruct Hperm as [[Hjp Hkp] | [Hjp Hkp]].
    + (* j' = hs i, k' = hs k *)
      rewrite Hjp, Hkp.
      assert (Heq1 : Nat.eqb (half_swap K i) (half_swap K i) = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      assert (Heq2 : Nat.eqb i i = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      rewrite Heq1, Heq2. simpl. reflexivity.
    + (* j' = hs k, k' = hs i *)
      rewrite Hjp, Hkp.
      assert (Hne : Nat.eqb (half_swap K i) (half_swap K k) = false).
      { destruct (Nat.eqb (half_swap K i) (half_swap K k)) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq (half_swap K i) (half_swap K k))) in Hb.
          apply Hik'. exact (half_swap_inj K i k Hi Hk Hb).
        - reflexivity. }
      assert (Heq2 : Nat.eqb i i = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      rewrite Hne, Heq2. simpl. reflexivity.
  - (* i = k *)
    subst k.
    assert (Hij' : i <> j). { intro H. apply Hneq. symmetry. exact H. }
    destruct Hperm as [[Hjp Hkp] | [Hjp Hkp]].
    + (* j' = hs j, k' = hs i *)
      rewrite Hjp, Hkp.
      assert (Hne : Nat.eqb (half_swap K i) (half_swap K j) = false).
      { destruct (Nat.eqb (half_swap K i) (half_swap K j)) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq (half_swap K i) (half_swap K j))) in Hb.
          apply Hij'. exact (half_swap_inj K i j Hi Hj Hb).
        - reflexivity. }
      assert (Heq3 : Nat.eqb i j = false).
      { destruct (Nat.eqb i j) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq i j)) in Hb. apply Hij'. exact Hb.
        - reflexivity. }
      rewrite Hne, Heq3. simpl. reflexivity.
    + (* j' = hs i, k' = hs j *)
      rewrite Hjp, Hkp.
      assert (Heq1 : Nat.eqb (half_swap K i) (half_swap K i) = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      assert (Heq3 : Nat.eqb i j = false).
      { destruct (Nat.eqb i j) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq i j)) in Hb. apply Hij'. exact Hb.
        - reflexivity. }
      rewrite Heq1, Heq3. simpl. reflexivity.
Qed.

(** The wire partner of a boundary port is orientation-independent under a
    label-symmetric, valid, half-swap-symmetric interface: the wire connection
    containing the port is canonically the same in either orientation (up to the
    half-swap reindexing), so the **other** boundary port of that wire — the
    partner — is the same physical port. *)
Lemma wire_partner_of_half_swap (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  wire_partner_of A Ar a1 a2 r e = wire_partner_of A Ar a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
  unfold wire_partner_of.
  rewrite Hfa, Haa.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    assert (Hneq' : a2 <> a1). { intro H. apply Hneq. symmetry. exact H. }
    destruct (bound_pos_of K K a1 a2 e) as [i|] eqn:Hbp.
    + (* e is a boundary port at position i in the (a1,a2) order. *)
      assert (Hi_kk : i < K + K).
      { exact (bound_pos_of_Some_range K K a1 a2 e i Hbp). }
      assert (Hi : i < 2*K). { lia. }
      assert (Hswap : bound_pos_of K K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap. simpl.
      assert (Hhs : half_swap K i < 2*K).
      { exact (half_swap_range K i Hi). }
      assert (Hi_conn : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      assert (Hhs_conn : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hi_conn)
        as [c [Hci Hcini]].
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hhs_conn)
        as [c' [Hcj Hcjn]].
      rewrite Hci, Hcj.
      simpl.
      assert (Hci_b : conn_contains_bound A c i = true).
      { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
      assert (Hcj_b : conn_contains_bound A c' (half_swap K i) = true).
      { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
      assert (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c').
      { exact (canon_sigma_ci_eq_canon_cj A Ar r Hlabel Hvalid Hsym c c' Hcini Hcjn i Hci_b Hcj_b). }
      destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      * (* c a wire at (j, k). *)
        assert (Hc : c = (EpBound j, EpBound k)).
        { unfold wire_positions in Hwpc.
          destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hwpc; try discriminate Hwpc.
          - injection Hwpc. intros. subst. reflexivity. }
        subst c.
        assert (Hjin : In j (bound_seg A (EpBound j, EpBound k))).
        { unfold bound_seg. left. reflexivity. }
        assert (Hkin : In k (bound_seg A (EpBound j, EpBound k))).
        { unfold bound_seg. right. left. reflexivity. }
        assert (Hj0 : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                 (EpBound j, EpBound k) Hcini j Hjin). }
        assert (Hj : j < 2*K). { lia. }
        assert (Hk0 : k < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                 (EpBound j, EpBound k) Hcini k Hkin). }
        assert (Hk : k < 2*K). { lia. }
        assert (Hmem : i = j \/ i = k).
        { unfold conn_contains_bound in Hci_b. simpl in Hci_b.
          destruct (Nat.eqb j i) eqn:Hji.
          - left. apply (proj1 (Nat.eqb_eq j i)) in Hji. symmetry. exact Hji.
          - right.
            simpl in Hci_b.
            apply (proj1 (Nat.eqb_eq k i)) in Hci_b. symmetry. exact Hci_b. }
        assert (Hjk : j <> k).
        { intro H.
          set (Hirr := conn_valid_irreflexive A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                       (EpBound j, EpBound k) Hcini).
          apply Hirr. rewrite H. reflexivity. }
        (* c' is a wire too (wire-ness is sigma/canon-invariant). *)
        assert (Hwc' : is_wire_conn A c' = true).
        { assert (Hws : is_wire_conn A (sigma_conn A K (EpBound j, EpBound k)) = true).
          { rewrite (is_wire_conn_sigma A K (EpBound j, EpBound k)). simpl. reflexivity. }
          assert (Hwc : is_wire_conn A (canon_conn A (sigma_conn A K (EpBound j, EpBound k))) = true).
          { rewrite (is_wire_conn_canon A (sigma_conn A K (EpBound j, EpBound k))). exact Hws. }
          rewrite <- (is_wire_conn_canon A c').
          rewrite <- Hcanon.
          exact Hwc. }
        destruct (wire_positions A c') as [[j' k']|] eqn:Hwpc'.
        ** (* c' a wire at (j', k'). *)
           assert (Hc' : c' = (EpBound j', EpBound k')).
           { unfold wire_positions in Hwpc'.
             destruct c' as [f1 f2]; destruct f1; destruct f2; simpl in Hwpc'; try discriminate Hwpc'.
             - injection Hwpc'. intros. subst. reflexivity. }
           subst c'.
           assert (Hj'n : In j' (bound_seg A (EpBound j', EpBound k'))).
           { unfold bound_seg. left. reflexivity. }
           assert (Hk'n : In k' (bound_seg A (EpBound j', EpBound k'))).
           { unfold bound_seg. right. left. reflexivity. }
           assert (Hj'0 : j' < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
           { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                    (EpBound j', EpBound k') Hcjn j' Hj'n). }
           assert (Hj' : j' < 2*K). { lia. }
           assert (Hk'0 : k' < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
           { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                    (EpBound j', EpBound k') Hcjn k' Hk'n). }
           assert (Hk' : k' < 2*K). { lia. }
           assert (Hperm : (j' = half_swap K j /\ k' = half_swap K k)
                         \/ (j' = half_swap K k /\ k' = half_swap K j)).
           { exact (wire_positions_sigma_canon A K (EpBound j, EpBound k) (EpBound j', EpBound k')
                    j k j' k' Hwpc Hwpc' Hcanon). }
           assert (He : e = bound_port_of_pos K K a1 a2 i).
           { exact (bound_pos_of_Some_inv K K a1 a2 Hneq e i Hi_kk Hbp). }
           assert (He' : e = bound_port_of_pos K K a2 a1 (half_swap K i)).
           { rewrite He. symmetry. exact (bound_port_of_pos_half_swap K a1 a2 i Hi). }
           (* LHS = Some (bp a1a2 (the other of {j,k} besides i)). *)
           assert (HL : (if port_ref_eqb e (bound_port_of_pos K K a1 a2 j)
                          then Some (bound_port_of_pos K K a1 a2 k)
                          else Some (bound_port_of_pos K K a1 a2 j))
                     = Some (bound_port_of_pos K K a1 a2 (if Nat.eqb i j then k else j))).
           { rewrite He.
             rewrite (bp_eqb_iff_eqb K a1 a2 Hneq i j Hi Hj).
             destruct (Nat.eqb i j). simpl. reflexivity. simpl. reflexivity. }
           (* RHS = Some (bp a2a1 (the other of {j',k'} besides hs i)). *)
           assert (HR : (if port_ref_eqb e (bound_port_of_pos K K a2 a1 j')
                          then Some (bound_port_of_pos K K a2 a1 k')
                          else Some (bound_port_of_pos K K a2 a1 j'))
                     = Some (bound_port_of_pos K K a2 a1
                             (if Nat.eqb (half_swap K i) j' then k' else j'))).
           { rewrite He'.
             rewrite (bp_eqb_iff_eqb K a2 a1 Hneq' (half_swap K i) j' Hhs Hj').
             destruct (Nat.eqb (half_swap K i) j'). simpl. reflexivity. simpl. reflexivity. }
           rewrite HL, HR.
           assert (Hother : (if Nat.eqb (half_swap K i) j' then k' else j')
                          = half_swap K (if Nat.eqb i j then k else j)).
           { exact (partner_other_half_swap K i j k j' k' Hi Hj Hk Hmem Hjk Hperm). }
           rewrite Hother.
           assert (Hother_range : (if Nat.eqb i j then k else j) < 2*K).
           { destruct (Nat.eqb i j). - exact Hk. - exact Hj. }
           rewrite (bound_port_of_pos_half_swap K a1 a2 (if Nat.eqb i j then k else j) Hother_range).
           reflexivity.
        ** (* c' not a wire: contradicts Hwc'. *)
           apply (proj1 (wire_positions_none_iff_is_wire A c')) in Hwpc'.
           rewrite Hwc' in Hwpc'.
           discriminate Hwpc'.
      * (* c not a wire: LHS = None. Show c' not a wire: RHS = None. *)
        apply (proj1 (wire_positions_none_iff_is_wire A c)) in Hwpc.
        (* Hwpc : is_wire_conn A c = false *)
        assert (Hnws : is_wire_conn A (sigma_conn A K c) = false).
        { rewrite (is_wire_conn_sigma A K c). exact Hwpc. }
        assert (Hnwc : is_wire_conn A (canon_conn A (sigma_conn A K c)) = false).
        { rewrite (is_wire_conn_canon A (sigma_conn A K c)). exact Hnws. }
        assert (Hnwc' : is_wire_conn A (canon_conn A c') = false).
        { rewrite <- Hcanon. exact Hnwc. }
        rewrite (is_wire_conn_canon A c') in Hnwc'.
        (* Hnwc' : is_wire_conn A c' = false *)
        apply (proj2 (wire_positions_none_iff_is_wire A c')) in Hnwc'.
        (* Hnwc' : wire_positions A c' = None *)
        rewrite Hnwc'. simpl. reflexivity.
     + (* e not a boundary port: LHS = None. Show RHS = None. *)
      assert (Hnone : bound_pos_of K K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone. simpl. reflexivity.
Qed.

(** Reindexing a connection by the half-swap preserves its hand-off port
    (the [EpAgent] port is untouched by the half-swap). *)
Lemma handoff_port_sigma (A : Type) (K : nat) (c : connection A) :
  handoff_port A (sigma_conn A K c) = handoff_port A c.
Proof.
  unfold handoff_port, sigma_conn, sigma_endpoint.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl; reflexivity.
Qed.

(** Canonical form preserves the hand-off port (it only reorders the two
    endpoints, keeping the [EpAgent] port). *)
Lemma handoff_port_canon (A : Type) (c : connection A) :
  handoff_port A (canon_conn A c) = handoff_port A c.
Proof.
  unfold handoff_port, canon_conn.
  destruct c as [e1 e2]; destruct e1 as [i|p]; destruct e2 as [j|q].
  - (* (EpBound i, EpBound j): not a hand-off; canon reorders, still not. *)
    destruct (Nat.leb i j); simpl; reflexivity.
  - (* (EpBound i, EpAgent q): a hand-off; canon leaves it unchanged. *)
    simpl. reflexivity.
  - (* (EpAgent p, EpBound j): a hand-off; canon rewrites EpBound-first. *)
    simpl. reflexivity.
  - (* (EpAgent p, EpAgent q): not a hand-off. *)
    simpl. reflexivity.
Qed.

(** The hand-off port is invariant under the combined sigma-then-canon
    transformation: if [canon (sigma_K c) = canon c'], then [c'] has the same
    hand-off port as [c] (the [EpAgent] port is untouched by both). *)
Lemma handoff_port_canon_sigma (A : Type) (K : nat) (c c' : connection A)
      (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c') :
  handoff_port A c' = handoff_port A c.
Proof.
  rewrite <- (handoff_port_canon A c').
  rewrite <- Hcanon.
  rewrite (handoff_port_canon A (sigma_conn A K c)).
  exact (handoff_port_sigma A K c).
Qed.

(** The hand-off resolution of a bound port [e]: when [e] is a hand-off
    terminal (a bound port whose wire partner is absent), follow its bound
    position to the hand-off connection and return the **freshened** hand-off
    port. This is the hand-off branch of [resolve_wire_endpoint_ho], factored
    out so its orientation-invariance can be stated and proved independently. *)
Definition handoff_branch (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (e : port_ref) : option port_ref :=
  match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e with
  | None => None
  | Some i =>
      match conn_of_bound A (ru_conn r) i with
      | None => None
      | Some c =>
          match handoff_port A c with
          | None => None
          | Some pr => Some (freshen_pr A N pr)
          end
      end
  end.

(** The hand-off resolution of a bound port is orientation-independent under a
    label-symmetric, valid, half-swap-symmetric interface: the hand-off
    connection containing the port is canonically the same in either orientation
    (up to the half-swap reindexing), and the hand-off port is untouched by the
    half-swap, so the freshened hand-off port is the same. *)
Lemma handoff_branch_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  handoff_branch A Ar N a1 a2 r e = handoff_branch A Ar N a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
  unfold handoff_branch.
  rewrite Hfa, Haa.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    destruct (bound_pos_of K K a1 a2 e) as [i|] eqn:Hbp.
    + (* e a bound port at position i in the (a1,a2) order. *)
      assert (Hi_kk : i < K + K).
      { exact (bound_pos_of_Some_range K K a1 a2 e i Hbp). }
      assert (Hswap : bound_pos_of K K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap. simpl.
      assert (Hi : i < 2*K). { lia. }
      assert (Hhs : half_swap K i < 2*K). { exact (half_swap_range K i Hi). }
      assert (Hi_conn : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      assert (Hhs_conn : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hi_conn)
        as [c [Hci Hcini]].
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hhs_conn)
        as [c' [Hcj Hcjn]].
      rewrite Hci, Hcj. simpl.
      assert (Hci_b : conn_contains_bound A c i = true).
      { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
      assert (Hcj_b : conn_contains_bound A c' (half_swap K i) = true).
      { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
      assert (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c').
      { exact (canon_sigma_ci_eq_canon_cj A Ar r Hlabel Hvalid Hsym c c' Hcini Hcjn i Hci_b Hcj_b). }
      assert (Hhp : handoff_port A c' = handoff_port A c).
      { exact (handoff_port_canon_sigma A K c c' Hcanon). }
      destruct (handoff_port A c) as [pr|].
      * (* c a hand-off with port pr *)
        rewrite Hhp. simpl. reflexivity.
      * (* c not a hand-off *)
        rewrite Hhp. simpl. reflexivity.
    + (* e not a bound port: both None. *)
      assert (Hnone : bound_pos_of K K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone. simpl. reflexivity.
Qed.

(** Resolving a port to its ultimate external endpoint is orientation-
    independent under a label-symmetric, valid, half-swap-symmetric interface:
    the far endpoint is orientation-free, a port is a bound port in one order
    iff in the other ([is_bound_port_sym]), the wire partner of a bound port is
    the same in either order ([wire_partner_of_half_swap]), and the hand-off
    resolution is the same in either order ([handoff_branch_half_swap]). *)
Lemma resolve_wire_endpoint_ho_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (n : nat) (b : port_ref) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = resolve_wire_endpoint_ho A Ar N a2 a1 r n b.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
  revert b.
  induction n as [| n' IH].
  - (* n = 0: both None. *)
    intro b. simpl. reflexivity.
  - (* n = S n' *)
    intro b.
    unfold resolve_wire_endpoint_ho. simpl.
    rewrite Hfa.
    destruct (far_endpoint A N b) as [e|].
    + (* far endpoint e *)
      (* Bridge the is_bound_port guards to the K K form (the hand-off branch
         keeps [Ar (snd)] so it matches [handoff_branch]). *)
      assert (Hbp_b : is_bound_port K (Ar (snd (ru_lhs r))) a1 a2 e = is_bound_port K K a1 a2 e).
      { rewrite Haa. reflexivity. }
      assert (Hbp2_b : is_bound_port K (Ar (snd (ru_lhs r))) a2 a1 e = is_bound_port K K a2 a1 e).
      { rewrite Haa. reflexivity. }
      rewrite Hbp_b, Hbp2_b.
      destruct (is_bound_port K K a1 a2 e) eqn:Hbp.
      * (* e a bound port *)
        assert (Hbp2 : is_bound_port K K a2 a1 e = true).
        { rewrite <- (is_bound_port_sym K a1 a2 e). exact Hbp. }
        rewrite Hbp2. simpl.
        destruct (wire_partner_of A Ar a1 a2 r e) as [e'|] eqn:Hwp.
        ** (* wire partner e' *)
           rewrite <- (wire_partner_of_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym e).
           rewrite Hwp. simpl.
           exact (IH e').
        ** (* no wire partner: hand-off branch *)
           rewrite <- (wire_partner_of_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym e).
           rewrite Hwp. simpl.
           exact (handoff_branch_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym e).
      * (* e not a bound port: both Some e. *)
        assert (Hbp2 : is_bound_port K K a2 a1 e = false).
        { rewrite <- (is_bound_port_sym K a1 a2 e). exact Hbp. }
        rewrite Hbp2. simpl. reflexivity.
    + (* no far endpoint: both None *)
      simpl. reflexivity.
Qed.

(** Canonical form is idempotent: applying [canon] twice gives the same
    result as applying it once. *)
Lemma canon_idempotent (A : Type) (c : connection A) :
  canon_conn A (canon_conn A c) = canon_conn A c.
Proof.
  destruct c as [e1 e2].
  destruct e1 as [i | p].
  - (* e1 = EpBound i *)
    destruct e2 as [j | q].
    + (* (EpBound i, EpBound j) *)
      unfold canon_conn. simpl.
      destruct (i <=? j) eqn:Hle.
      * (* i <= j: resolve the if via Hle, both sides reduce to (EpBound i, EpBound j) *)
        cbn. rewrite Hle. cbn. reflexivity.
      * (* i > j: canon c = (EpBound j, EpBound i), a fixed point of canon *)
        cbn.
        assert (Hlt : j < i). { apply (proj1 (Nat.leb_gt i j)); exact Hle. }
        assert (Hji : j <=? i = true). { apply (proj2 (Nat.leb_le j i)); lia. }
        rewrite Hji. cbn. reflexivity.
    + (* (EpBound i, EpAgent q): canon c = c *)
      simpl. reflexivity.
  - (* e1 = EpAgent p *)
    destruct e2 as [j | q].
    + (* (EpAgent p, EpBound j): canon c = (EpBound j, EpAgent p) *)
      simpl. reflexivity.
    + (* (EpAgent p, EpAgent q): canon c = c *)
      simpl. reflexivity.
Qed.

(** A wire link is invariant under the half-swap of the orientation, up to
    canonical form of the connection: the positions are half-swapped
    ([wire_positions_sigma_canon]), the bound ports at the half-swapped
    positions are the same ([bound_port_of_pos_half_swap]), the resolved
    endpoints are the same ([resolve_wire_endpoint_ho_half_swap]), and the
    link is commutative ([mk_link_comm]). *)
Lemma wire_link_sigma_canon (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (c : connection A)
      (Hpos : forall i j, wire_positions A c = Some (i, j) ->
               i < 2 * Ar (fst (ru_lhs r)) /\ j < 2 * Ar (fst (ru_lhs r))) :
  wire_link A Ar N a1 a2 r c =
  wire_link A Ar N a2 a1 r (canon_conn A (sigma_conn A (Ar (fst (ru_lhs r))) c)).
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  unfold wire_link.
  destruct (wire_positions A c) as [[i j]|] eqn:Hwp.
  - (* LHS: wire_positions A c = Some (i, j) *)
    destruct (wire_positions A (canon_conn A (sigma_conn A K c))) as [[i' j']|] eqn:Hwp2.
    + (* RHS: wire_positions A (canon (sigma c)) = Some (i', j') *)
      (* c = (EpBound i, EpBound j) *)
      assert (Hceq : c = (EpBound i, EpBound j)).
      { unfold wire_positions in Hwp.
        destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hwp; try discriminate Hwp.
        injection Hwp. intros. subst. reflexivity. }
      subst c.
      set (cs := canon_conn A (sigma_conn A K (EpBound i, EpBound j))).
      (* The positions (i', j') are the half-swapped positions of (i, j), up to order. *)
      assert (Hpos' : (i' = half_swap K i /\ j' = half_swap K j) \/
                     (i' = half_swap K j /\ j' = half_swap K i)).
      { exact (wire_positions_sigma_canon A K (EpBound i, EpBound j) cs
                i j i' j' Hwp Hwp2
                (eq_sym (canon_idempotent A (sigma_conn A K (EpBound i, EpBound j))))). }
      assert (Hposij : i < 2*K /\ j < 2*K). { exact (Hpos i j Hwp). }
      destruct Hpos' as [Hpos1|Hpos2].
      * (* (i', j') = (hs i, hs j): same order *)
        destruct Hpos1 as [Hi' Hj']. subst i' j'.
        assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
        rewrite Hfa, Haa.
        assert (Hbi : bound_port_of_pos K K a2 a1 (half_swap K i) = bound_port_of_pos K K a1 a2 i).
        { exact (bound_port_of_pos_half_swap K a1 a2 i (proj1 Hposij)). }
        assert (Hbj : bound_port_of_pos K K a2 a1 (half_swap K j) = bound_port_of_pos K K a1 a2 j).
        { exact (bound_port_of_pos_half_swap K a1 a2 j (proj2 Hposij)). }
        assert (Hri : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 i) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 i)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 i)). }
        assert (Hrj : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 j) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 j)). }
        rewrite Hbi, Hbj, Hri, Hrj.
        reflexivity.
      * (* (i', j') = (hs j, hs i): swapped order *)
        destruct Hpos2 as [Hi' Hj']. subst i' j'.
        assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
        rewrite Hfa, Haa.
        assert (Hbj : bound_port_of_pos K K a2 a1 (half_swap K j) = bound_port_of_pos K K a1 a2 j).
        { exact (bound_port_of_pos_half_swap K a1 a2 j (proj2 Hposij)). }
        assert (Hbi : bound_port_of_pos K K a2 a1 (half_swap K i) = bound_port_of_pos K K a1 a2 i).
        { exact (bound_port_of_pos_half_swap K a1 a2 i (proj1 Hposij)). }
        assert (Hrj : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 j) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 j)). }
        assert (Hri : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 i) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 i)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 i)). }
        rewrite Hbj, Hbi, Hrj, Hri.
        simpl.
        (* Now both sides are matches on the same two resolves, but in swapped order. *)
        destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 i)) as [qi|].
        ** destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)) as [qj|].
          *** simpl. rewrite mk_link_comm. reflexivity.
          *** simpl. reflexivity.
        ** destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)) as [qj|].
          *** simpl. reflexivity.
          *** simpl. reflexivity.
    + (* RHS: wire_positions A (canon (sigma c)) = None *)
      (* Impossible: c is a wire, so canon (sigma c) is also a wire. *)
      assert (Hw : is_wire_conn A c = true).
      { destruct (is_wire_conn A c) eqn:Hwic.
        - reflexivity.
        - apply (proj2 (wire_positions_none_iff_is_wire A c)) in Hwic.
          rewrite Hwic in Hwp. discriminate Hwp. }
      assert (Hw2 : is_wire_conn A (canon_conn A (sigma_conn A K c)) = true).
      { rewrite (is_wire_conn_canon A (sigma_conn A K c)).
        rewrite (is_wire_conn_sigma A K c).
        rewrite Hw. reflexivity. }
      apply (proj1 (wire_positions_none_iff_is_wire A (canon_conn A (sigma_conn A K c)))) in Hwp2.
      rewrite Hw2 in Hwp2. simpl in Hwp2. discriminate Hwp2.
  - (* LHS: wire_positions A c = None *)
    assert (Hnw : is_wire_conn A c = false).
    { exact (proj1 (wire_positions_none_iff_is_wire A c) Hwp). }
    assert (Hnw2 : is_wire_conn A (canon_conn A (sigma_conn A K c)) = false).
    { rewrite (is_wire_conn_canon A (sigma_conn A K c)).
      rewrite (is_wire_conn_sigma A K c).
      rewrite Hnw. reflexivity. }
    assert (Hwp2 : wire_positions A (canon_conn A (sigma_conn A K c)) = None).
    { exact (proj2 (wire_positions_none_iff_is_wire A (canon_conn A (sigma_conn A K c))) Hnw2). }
    rewrite Hwp2. simpl. reflexivity.
Qed.

(** [remove_dup_links] produces a list with no duplicates: each distinct link
    appears at most once in the result. *)
Lemma NoDup_remove_dup_links (ls : list (port_ref * port_ref)) :
  NoDup (remove_dup_links ls).
Proof.
  induction ls as [|h t IH]; simpl.
  - apply NoDup_nil.
  - set (E := existsb (fun y : port_ref * port_ref => port_ref_pair_eqb h y) (remove_dup_links t)).
    change (NoDup (if E then remove_dup_links t else h :: remove_dup_links t)).
    destruct E eqn:HEx.
    + (* h dropped as a duplicate: result = remove_dup_links t *)
      exact IH.
    + (* h kept: result = h :: remove_dup_links t *)
      apply NoDup_cons.
      * (* h not in remove_dup_links t *)
        intro Hhin.
        assert (Htrue : existsb (fun y : port_ref * port_ref => port_ref_pair_eqb h y) (remove_dup_links t) = true).
        { apply (proj2 (existsb_exists (fun y : port_ref * port_ref => port_ref_pair_eqb h y) (remove_dup_links t))).
          exists h. split; [exact Hhin | apply (proj2 (port_ref_pair_eqb_spec h h)); reflexivity]. }
        change (E = true) in Htrue.
        rewrite Htrue in HEx.
        discriminate HEx.
      * exact IH.
Qed.

(** Deduplication is stable under Permutation: two lists that are permutations
    deduplicate to lists that are permutations (each keeps one representative per
    equality class, and permutations have the same classes). *)
Lemma remove_dup_links_permutation (l1 l2 : list (port_ref * port_ref)) :
  Permutation l1 l2 -> Permutation (remove_dup_links l1) (remove_dup_links l2).
Proof.
  intro HP.
  apply NoDup_Permutation.
  - exact (NoDup_remove_dup_links l1).
  - exact (NoDup_remove_dup_links l2).
  - intro x. split.
    + intro H. apply (In_remove_dup_links x l1) in H.
      apply (Permutation_in x HP) in H.
      apply (In_In_remove_dup_links x l2). exact H.
    + intro H. apply (In_remove_dup_links x l2) in H.
      apply (Permutation_in x (Permutation_sym HP)) in H.
      apply (In_In_remove_dup_links x l1). exact H.
Qed.

(** [flat_map] respects pointwise equality on the elements of the list: if [f]
    and [g] agree on every element of [l], then [flat_map f l = flat_map g l]. *)
Lemma flat_map_ext_In (A B : Type) (f g : A -> list B) (l : list A) :
  (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
Proof.
  intro Hfg. induction l as [|h t IH]; simpl.
  - reflexivity.
  - assert (Hh : f h = g h). { apply Hfg. exact (or_introl eq_refl). }
    rewrite Hh.
    apply (f_equal (fun x : list B => g h ++ x)).
    apply IH.
    intro a. intro Hat.
    apply Hfg. exact (or_intror Hat).
Qed.

(** The wire links are invariant under the orientation swap, up to Permutation:
    the [flat_map] over [ru_conn r] is reindexed by [σ] pointwise
    ([wire_link_sigma_canon]), the [σ]-reindexed connection list is permuted with
    the canonical one ([conn_half_sym]), canonicalization preserves each link
    ([wire_link_canon_inv]), and deduplication is Permutation-stable
    ([remove_dup_links_permutation]). *)
Lemma wire_links_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r) :
  Permutation (wire_links A Ar N a1 a2 r) (wire_links A Ar N a2 a1 r).
Proof.
  set (K := Ar (fst (ru_lhs r))).
  set (f1 := fun c : connection A => match wire_link A Ar N a1 a2 r c with None => nil | Some l => l :: nil end).
  set (f2 := fun c : connection A => match wire_link A Ar N a2 a1 r c with None => nil | Some l => l :: nil end).
  set (sg := fun c : connection A => canon_conn A (sigma_conn A K c)).
  change (Permutation (remove_dup_links (flat_map f1 (ru_conn r))) (remove_dup_links (flat_map f2 (ru_conn r)))).
  apply (remove_dup_links_permutation (flat_map f1 (ru_conn r)) (flat_map f2 (ru_conn r))).
  (* H1: flat_map f1 (ru_conn r) = flat_map f2 (map sg (ru_conn r)) *)
  assert (H1 : flat_map f1 (ru_conn r) = flat_map f2 (map sg (ru_conn r))).
  { assert (H1a : flat_map f1 (ru_conn r) = flat_map (fun c => f2 (sg c)) (ru_conn r)).
    { apply (flat_map_ext_In _ _ f1 (fun c => f2 (sg c)) (ru_conn r)).
      intro c. intro Hc_in.
      (* The wire positions of c lie in the boundary range (conn_valid). *)
      assert (Hpos_c : forall i j, wire_positions A c = Some (i, j) -> i < 2*K /\ j < 2*K).
      { intro i. intro j. intro Hwp.
        assert (Hcc : conn_contains_bound A c i = true /\ conn_contains_bound A c j = true).
        { exact (wire_positions_contains A c i j Hwp). }
        assert (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid c Hc_in i (proj1 Hcc)). }
        assert (Hj : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid c Hc_in j (proj2 Hcc)). }
        assert (Hsum : Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)) = 2*K).
        { unfold K. rewrite Hlabel. lia. }
        rewrite Hsum in Hi, Hj.
        split; assumption. }
      change (match wire_link A Ar N a1 a2 r c with None => nil | Some l => l :: nil end =
              match wire_link A Ar N a2 a1 r (sg c) with None => nil | Some l => l :: nil end).
      rewrite (wire_link_sigma_canon A Ar N a1 a2 r Hlabel Hvalid Hsym c Hpos_c).
      reflexivity. }
    rewrite H1a.
    exact (flat_map_comp _ _ _ f2 sg (ru_conn r)). }
  (* H3: flat_map f2 (map (canon_conn A) (ru_conn r)) = flat_map f2 (ru_conn r) *)
  assert (H3 : flat_map f2 (map (canon_conn A) (ru_conn r)) = flat_map f2 (ru_conn r)).
  { rewrite <- (flat_map_comp _ _ _ f2 (canon_conn A) (ru_conn r)).
    apply (flat_map_ext_In _ _ (fun c => f2 (canon_conn A c)) f2 (ru_conn r)).
    intro c. intro Hc_in.
    change (match wire_link A Ar N a2 a1 r (canon_conn A c) with None => nil | Some l => l :: nil end =
            match wire_link A Ar N a2 a1 r c with None => nil | Some l => l :: nil end).
    rewrite (wire_link_canon_inv A Ar N a2 a1 r c).
    reflexivity. }
  (* H2: the sigma-reindexed and canonical connection lists give permuted flat_maps *)
  assert (H2 : Permutation (flat_map f2 (map sg (ru_conn r))) (flat_map f2 (map (canon_conn A) (ru_conn r)))).
  { exact (Permutation_flat_map f2 Hsym). }
  rewrite H1, <- H3.
  exact H2.
Qed.

(** Every link produced by [splice_links] is already in canonical ([mk_link])
    orientation — the first two segments are built from [mk_link] and the wire
    segment is canonical ([wire_link_canonical]) — so re-canonicalizing the list
    is the identity. *)
Lemma splice_links_canonical (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) :
  map (fun l => mk_link (fst l) (snd l)) (splice_links A Ar N a1 a2 r) = splice_links A Ar N a1 a2 r.
Proof.
  rewrite <- map_id.
  apply (map_ext_in (fun l => mk_link (fst l) (snd l)) (fun l => l) (splice_links A Ar N a1 a2 r)).
  intro l. intro Hl.
  unfold splice_links in Hl.
  set (P1 := map (fun l => mk_link (fst (rewire_link A Ar N a1 a2 r l)) (snd (rewire_link A Ar N a1 a2 r l))) (filter (fun l => negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound A Ar a1 a2 r l)) (nt_links N))).
  set (P2 := map (fun l => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r))).
  set (P3 := wire_links A Ar N a1 a2 r).
  change (In l (P1 ++ P2 ++ P3)) in Hl.
  apply (in_app l P1 (P2 ++ P3)) in Hl.
  destruct Hl as [Hl1 | Hl23].
  - (* In l P1: l = mk_link _ _ for some rewired link *)
    apply (in_map (fun l' => mk_link (fst (rewire_link A Ar N a1 a2 r l')) (snd (rewire_link A Ar N a1 a2 r l'))) (filter (fun l => negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound A Ar a1 a2 r l)) (nt_links N)) l) in Hl1.
    destruct Hl1 as [l' [Hl'in Hleq]].
    subst l.
    exact (mk_link_idempotent (fst (rewire_link A Ar N a1 a2 r l')) (snd (rewire_link A Ar N a1 a2 r l'))).
  - (* In l (P2 ++ P3) *)
    apply (in_app l P2 P3) in Hl23.
    destruct Hl23 as [Hl2 | Hl3].
    + (* In l P2: l = mk_link _ _ for some freshened RHS link *)
      apply (in_map (fun l' => mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l'))) (nt_links (ru_rhs r)) l) in Hl2.
      destruct Hl2 as [l' [Hl'in Hleq]].
      subst l.
      exact (mk_link_idempotent (freshen_pr A N (fst l')) (freshen_pr A N (snd l'))).
    + (* In l P3: l is a materialized wire link, hence canonical *)
      unfold P3 in Hl3.
      set (L := flat_map (fun c => match wire_link A Ar N a1 a2 r c with None => nil | Some l' => l' :: nil end) (ru_conn r)).
      change (In l (remove_dup_links L)) in Hl3.
      apply (In_remove_dup_links l L) in Hl3.
      apply (proj1 (in_flat_map (fun c => match wire_link A Ar N a1 a2 r c with None => nil | Some l' => l' :: nil end) (ru_conn r) l)) in Hl3.
      destruct Hl3 as [c [Hc Hwc]].
      assert (Hwl : wire_link A Ar N a1 a2 r c = Some l).
      { change (In l (match wire_link A Ar N a1 a2 r c with None => nil | Some l' => l' :: nil end)) in Hwc.
        destruct (wire_link A Ar N a1 a2 r c) as [l'|].
        - simpl in Hwc.
          destruct Hwc as [Hleq | Hnil].
          + subst l. reflexivity.
          + inversion Hnil.
        - simpl in Hwc. inversion Hwc. }
      exact (eq_sym (wire_link_canonical A Ar N a1 a2 r c l Hwl)).
Qed.


