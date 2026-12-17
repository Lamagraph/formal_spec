(**
 * Rewrite — reduction on interaction nets.
 *
 * Defines the rewrite step ([raw_splice], [step]), its reflexive-transitive
 * closure [step_star], normal forms, and the confluence results (diamond,
 * confluence, unique normal forms), all stated modulo [net_iso].
 *
 * This module sits at the top of the [INet] stack in the
 * {@ docs/design.md} layout: it depends on [Net] and [Agent] and is depended
 * on by nothing inside [INet].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import Agent.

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
(** ** Freshening *)

(** [fresh_id A N a] shifts an id [a] of the RHS above every agent id of [N]:
    the result is strictly greater than [max_agent_id A N], so the freshened
    ids are disjoint from [N]'s agent ids. This is the freshening scheme used
    by [raw_splice]. *)
Definition fresh_id (A : Type) (N : Net A) (a : nat) : nat :=
  max_agent_id A N + 1 + a.

(** [freshen_pr A N pr] freshens the agent component of a port reference,
    leaving the port number unchanged. *)
Definition freshen_pr (A : Type) (N : Net A) (pr : port_ref) : port_ref :=
  (fresh_id A N (fst pr), snd pr).

(**************************************************************************)
(** ** Connection lookup *)

(** Boolean equality on port references: [true] exactly when the two port
    references are equal (same agent id and same port number). *)
Definition port_ref_eqb (p1 p2 : port_ref) : bool :=
  match p1, p2 with
  | (a1, p), (a2, q) => Nat.eqb a1 a2 && Nat.eqb p q
  end.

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
      match resolve_wire_endpoint A Ar N a1 a2 r max_steps bi,
            resolve_wire_endpoint A Ar N a1 a2 r max_steps bj with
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
              match resolve_wire_endpoint A Ar N a1 a2 r max_steps bi,
                    resolve_wire_endpoint A Ar N a1 a2 r max_steps bj with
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
    change (match resolve_wire_endpoint A Ar N a1 a2 r ms bi,
            resolve_wire_endpoint A Ar N a1 a2 r ms bj with
           | Some qi, Some qj => Some (mk_link qi qj)
           | _, _ => None end = Some l) in Hwl.
    set (ri := resolve_wire_endpoint A Ar N a1 a2 r ms bi).
    set (rj := resolve_wire_endpoint A Ar N a1 a2 r ms bj).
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
(** ** Freshening facts *)

(** A freshened id is strictly above every agent id of [N]: it is
    [max_agent_id A N + 1 + a]. *)
Lemma fresh_id_gt_max (A : Type) (N : Net A) (a : nat) :
  max_agent_id A N < fresh_id A N a.
Proof.
  unfold fresh_id. lia.
Qed.

(** A freshened id is not an agent id of [N]. *)
Lemma fresh_id_notin_N (A : Type) (N : Net A) (a : nat) :
  ~ In (fresh_id A N a) (map fst (nt_agents N)).
Proof.
  intros H.
  specialize (list_max_upper_bound (map fst (nt_agents N)) (fresh_id A N a) H) as Hle.
  assert (Hgt : max_agent_id A N < fresh_id A N a). { exact (fresh_id_gt_max A N a). }
  change (max_agent_id A N) with (list_max (map fst (nt_agents N))) in Hgt.
  apply (Nat.lt_irrefl (fresh_id A N a)).
  exact (Nat.le_lt_trans (fresh_id A N a) (list_max (map fst (nt_agents N))) (fresh_id A N a) Hle Hgt).
Qed.

(** The freshening shift is injective. *)
Lemma fresh_id_inj (A : Type) (N : Net A) (a b : nat) :
  fresh_id A N a = fresh_id A N b -> a = b.
Proof.
  intros H. unfold fresh_id in H. lia.
Qed.

(** Freshening a port reference is injective. *)
Lemma freshen_pr_inj (A : Type) (N : Net A) (pr1 pr2 : port_ref) :
  freshen_pr A N pr1 = freshen_pr A N pr2 -> pr1 = pr2.
Proof.
  intros H.
  destruct pr1 as [x p]; destruct pr2 as [y q].
  unfold freshen_pr in H.
  injection H as H1 H2.
  subst q.
  apply (fresh_id_inj A N x y) in H1.
  subst y.
  reflexivity.
Qed.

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
  /\ resolve_wire_endpoint A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
       (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = Some qi
  /\ resolve_wire_endpoint A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
       (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = Some qj
  /\ l = mk_link qi qj
  /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 qi = false
  /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 qj = false.
Proof.
  destruct c as [e1 e2].
  destruct e1 as [i1|p1].
  - (* EpBound i1 *)
    destruct e2 as [i2|p2].
    + (* EpBound i1, EpBound i2: wire *)
      unfold wire_link in H.
      simpl in H.
      destruct (resolve_wire_endpoint A Ar N a1 a2 r
                 (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i1))
        as [qi|] eqn:Hfe1.
      * (* Some qi: continue *)
        destruct (resolve_wire_endpoint A Ar N a1 a2 r
                   (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                   (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i2))
          as [qj|] eqn:Hfe2.
        ** (* Some qj: both resolved endpoints exist *)
          change (Some (mk_link qi qj) = Some l) in H.
          injection H as Hl. subst l.
          exists i1, i2, qi, qj.
          refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))) ;
          [ unfold wire_positions; simpl; reflexivity
          | exact Hfe1
          | exact Hfe2
          | reflexivity
          | exact (resolve_wire_endpoint_Some_not_bound A Ar N a1 a2 r
                     (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                     (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i1) qi Hfe1)
          | exact (resolve_wire_endpoint_Some_not_bound A Ar N a1 a2 r
                     (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                     (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i2) qj Hfe2) ].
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
  exists li, In li (nt_links N) /\ link_end li e.
Proof.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i Hj].
  destruct Hj as [j Hj2].
  destruct Hj2 as [qi Hj3].
  destruct Hj3 as [qj Hrest].
  destruct Hrest as [Hwp Hrest2].
  destruct Hrest2 as [Hfe1 Hrest3].
  destruct Hrest3 as [Hfe2 Hrest4].
  destruct Hrest4 as [Hlmk Hrest5].
  destruct Hrest5 as [Hnbqi Hnbqj].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  (* [e] is an end of [l = mk_link qi qj], hence [e = qi] or [e = qj]. *)
  assert (Heq : e = qi \/ e = qj).
  { apply mk_link_end_cases. rewrite Hlmk in He. exact He. }
  destruct Heq as [Heq|Heq].
  - (* e = qi: the witness is a link carrying the resolved endpoint *)
    apply (resolve_wire_endpoint_Some_in_N A Ar N a1 a2 r (aa + ab) bi qi) in Hfe1.
    destruct Hfe1 as [li [Hli Hli_e]].
    exists li.
    split.
    { exact Hli. }
    { rewrite Heq. exact Hli_e. }
  - (* e = qj: the witness is a link carrying the resolved endpoint *)
    apply (resolve_wire_endpoint_Some_in_N A Ar N a1 a2 r (aa + ab) bj qj) in Hfe2.
    destruct Hfe2 as [lj [Hlj Hlj_e]].
    exists lj.
    split.
    { exact Hlj. }
    { rewrite Heq. exact Hlj_e. }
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



(** An endpoint of a materialized wire link cannot be a freshened RHS port:
    the wire endpoint sits on an agent of [N], while a freshened port sits on a
    fresh id absent from [N]. *)
Lemma wire_end_not_fresh (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hwf : well_formed A Ar N)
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
      destruct Hli_c as [li [Hli Hli_fl]].
      assert (Hhasa : has_agent A N a).
      { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
      exact (freshen_pr_not_agent_of_N A N (fst l2r) a p H Hhasa).
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
      destruct Hli_c as [li [Hli Hli_fl]].
      assert (Hhasa : has_agent A N a).
      { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
      exact (freshen_pr_not_agent_of_N A N (snd l2r) a p H Hhasa).
  - (* pr = snd l1 = (b, q) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hbq : link_end ((a, p), (b, q)) (b, q)).
    { unfold link_end. right. reflexivity. }
    simpl in H.
    destruct H as [H|H].
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
      destruct Hlj_c as [lj [Hlj Hlj_fl]].
      assert (Hhasb : has_agent A N b).
      { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
      exact (freshen_pr_not_agent_of_N A N (fst l2r) b q H Hhasb).
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
      destruct Hlj_c as [lj [Hlj Hlj_fl]].
      assert (Hhasb : has_agent A N b).
      { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
      exact (freshen_pr_not_agent_of_N A N (snd l2r) b q H Hhasb).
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

(** A wire far endpoint [e] of a materialized wire link [l] is carried by a
    link of [N] that is incident to a wire-boundary position. *)
Lemma wire_end_carried (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (l : port_ref * port_ref)
      (Hl : wire_link A Ar N a1 a2 r c = Some l)
      (e : port_ref) (He : link_end l e) :
  exists li, In li (nt_links N)
    /\ link_end li e
    /\ link_incident_wire_bound A Ar a1 a2 r li = true.
Proof.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i Hj].
  destruct Hj as [j Hj2].
  destruct Hj2 as [qi Hj3].
  destruct Hj3 as [qj Hrest].
  destruct Hrest as [Hwp Hrest2].
  destruct Hrest2 as [Hfe1 Hrest3].
  destruct Hrest3 as [Hfe2 Hrest4].
  destruct Hrest4 as [Hlmk Hrest5].
  destruct Hrest5 as [Hnbqi Hnbqj].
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
    pose proof (resolve_wire_endpoint_Some_carried A Ar N a1 a2 r Hneq Hconn
               (aa + ab) bi qi Hwbi Hfe1) as Hcar.
    destruct Hcar as [li [Hli [Hli_qi Hli_wb]]].
    exists li.
    refine (conj Hli (conj _ _)).
    { rewrite Heq. exact Hli_qi. }
    { exact Hli_wb. }
  - (* e = qj: the resolution chain from bj ends at qj, carried by a
       link incident to a wire-boundary position *)
    assert (Hcbj : conn_contains_bound A c j = true).
    { exact (proj2 (wire_positions_contains A c i j Hwp)). }
    assert (Hwjb : is_wire_bound_pos A Ar a1 a2 r bj = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin j Hcbj Hwirec). }
    pose proof (resolve_wire_endpoint_Some_carried A Ar N a1 a2 r Hneq Hconn
               (aa + ab) bj qj Hwjb Hfe2) as Hcar.
    destruct Hcar as [lj [Hlj [Hlj_qj Hlj_wb]]].
    exists lj.
    refine (conj Hlj (conj _ _)).
    { rewrite Heq. exact Hlj_qj. }
    { exact Hlj_wb. }
Qed.
(** An endpoint of a materialized wire link cannot be an endpoint of a rewired
    kept link: the only link of [N] carrying a wire far endpoint is the dropped
    incident link, and a rewire is either a no-op or a jump to a fresh port. *)
Lemma wire_end_not_in_kept (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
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
        destruct Hli_c as [li [Hli [Hli_fl Hli_wb]]].
        assert (Hsame : l2n = li).
        { destruct (classic (l2n = li)) as [Hsame|Hcontra].
          - exact Hsame.
          - exfalso.
            apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra (a, p) Hl2n_end Hli_fl). }
        subst l2n.
        rewrite Hli_wb in Hnw2.
        discriminate Hnw2.
      * (* rw (fst l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [li [Hli [Hli_fl _]]].
        assert (Hhasa : has_agent A N a).
        { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
        exact (freshen_pr_not_agent_of_N A N pr' a p H Hhasa).
    + (* rw (snd l2n) = (a, p) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (snd l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (snd l2n) = snd l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (a, p)).
        { unfold link_end. right. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [li [Hli [Hli_fl Hli_wb]]].
        assert (Hsame : l2n = li).
        { destruct (classic (l2n = li)) as [Hsame|Hcontra].
          - exact Hsame.
          - exfalso.
            apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra (a, p) Hl2n_end Hli_fl). }
        subst l2n.
        rewrite Hli_wb in Hnw2.
        discriminate Hnw2.
      * (* rw (snd l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [li [Hli [Hli_fl _]]].
        assert (Hhasa : has_agent A N a).
        { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
        exact (freshen_pr_not_agent_of_N A N pr' a p H Hhasa).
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
        destruct Hlj_c as [lj [Hlj [Hlj_fl Hlj_wb]]].
        assert (Hsame : l2n = lj).
        { destruct (classic (l2n = lj)) as [Hsame|Hcontra].
          - exact Hsame.
          - exfalso.
            apply (distinct_links_no_shared_end A Ar N Hwf l2n lj Hl2n Hlj Hcontra (b, q) Hl2n_end Hlj_fl). }
        subst l2n.
        rewrite Hlj_wb in Hnw2.
        discriminate Hnw2.
      * (* rw (fst l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [lj [Hlj [Hlj_fl _]]].
        assert (Hhasb : has_agent A N b).
        { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
        exact (freshen_pr_not_agent_of_N A N pr' b q H Hhasb).
    + (* rw (snd l2n) = (b, q) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (snd l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (snd l2n) = snd l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (b, q)).
        { unfold link_end. right. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [lj [Hlj [Hlj_fl Hlj_wb]]].
        assert (Hsame : l2n = lj).
        { destruct (classic (l2n = lj)) as [Hsame|Hcontra].
          - exact Hsame.
          - exfalso.
            apply (distinct_links_no_shared_end A Ar N Hwf l2n lj Hl2n Hlj Hcontra (b, q) Hl2n_end Hlj_fl). }
        subst l2n.
        rewrite Hlj_wb in Hnw2.
        discriminate Hnw2.
      * (* rw (snd l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [lj [Hlj [Hlj_fl _]]].
        assert (Hhasb : has_agent A N b).
        { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
        exact (freshen_pr_not_agent_of_N A N pr' b q H Hhasb).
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
      (c : connection A) (Hc : In c (ru_conn r))
      (l : port_ref * port_ref) (Hl : wire_link A Ar N a1 a2 r c = Some l) :
  fst l <> snd l.
Proof.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i [j [qi [qj [Hwp [Hfe1 [Hfe2 [Hlmk [Hnbqi Hnbqj]]]]]]]]].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  intro Heq.
  (* The two resolved endpoints coincide. *)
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
  (* Each resolution is a t_chain whose terminal port has far endpoint qi. *)
  pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bi qi Hfe1) as Hch_i.
  destruct Hch_i as [tl_i [t_i [Hchain_i [Hlast_i [Hfe_t_i Hnb_i]]]]].
  pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bj qi Hfe2) as Hch_j.
  destruct Hch_j as [tl_j [t_j [Hchain_j [Hlast_j [Hfe_t_j Hnb_j]]]]].
  (* Both chains end at the same port. *)
  assert (Htt : t_i = t_j).
  { apply (far_endpoint_same_far_eq A Ar N Hwf t_i t_j qi).
    exact Hfe_t_i. exact Hfe_t_j. }
  subst t_j.
  (* The two wire partners' chains meet at t_i: contradiction. *)
  apply (wire_partner_chains_disjoint A Ar N Hwf a1 a2 Hneq r Hconn bi bj Hwpb
         (length tl_i) (length tl_j)).
  exists t_i, (bi :: tl_i), (bj :: tl_j).
  split. { exact Hchain_i. }
  split. { exact Hlast_i. }
  split. { simpl. reflexivity. }
  split. { exact Hchain_j. }
  split. { exact Hlast_j. }
  { simpl. reflexivity. }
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
  destruct Hwc1 as [i1 [j1 [qi1 [qj1 [Hwp1 [Hfe1a [Hfe1b [Hlmk1 [Hnbqi1 Hnbqj1]]]]]]]]].
  pose proof (wire_link_Some_char A Ar N a1 a2 r c2 l2 Hl2) as Hwc2.
  destruct Hwc2 as [i2 [j2 [qi2 [qj2 [Hwp2 [Hfe2a [Hfe2b [Hlmk2 [Hnbqi2 Hnbqj2]]]]]]]]].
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
      { apply (mirror_other_ends_equal A Ar N a1 a2 r (aa + ab) Hneq Hwf Hconn
             bi1 bj1 bi2 bj2 pr qj1 qj2
             Hwpb1 Hwpb2 Hwb1 Hwb2 Hfe1a Hfe2a Hfe1b Hfe2b). }
      subst qj2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql. reflexivity.
    + (* pr = qj2: bi1 and bj2 both resolve to pr *)
      subst qj2.
      assert (Hqq : qj1 = qi2).
      { apply (mirror_other_ends_equal A Ar N a1 a2 r (aa + ab) Hneq Hwf Hconn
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
      { apply (mirror_other_ends_equal A Ar N a1 a2 r (aa + ab) Hneq Hwf Hconn
             bj1 bi1 bi2 bj2 pr qi1 qj2
             Hwpbj1 Hwpb2 Hwbj1 Hwb2 Hfe1b Hfe2a Hfe1a Hfe2b). }
      subst qj2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql.
      exact (mk_link_comm qi1 pr).
    + (* pr = qj2: bj1 and bj2 both resolve to pr *)
      subst qj2.
      assert (Hqq : qi1 = qi2).
      { apply (mirror_other_ends_equal A Ar N a1 a2 r (aa + ab) Hneq Hwf Hconn
             bj1 bi1 bj2 bi2 pr qi1 qi2
             Hwpbj1 Hwpbj2 Hwbj1 Hwbj2 Hfe1b Hfe2b Hfe1a Hfe2a). }
      subst qi2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql. reflexivity.
Qed.


Lemma raw_splice_wf (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)) :
  well_formed A Ar (raw_splice A Ar N a1 a2 r).
Proof.
  set (sp := raw_splice A Ar N a1 a2 r).
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  set (rwlink := fun l : port_ref * port_ref =>
           mk_link (fst (rewire_link A Ar N a1 a2 r l))
                   (snd (rewire_link A Ar N a1 a2 r l))).
  set (frlink := fun l : port_ref * port_ref =>
           mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))).
  set (fresh := fun p : nat * A => (fresh_id A N (fst p), snd p)).
  set (Q2 := fun l : port_ref * port_ref =>
             negb (is_main_main_link a1 a2 l)
             && negb (link_incident_wire_bound A Ar a1 a2 r l)).
  set (Qid := fun a : nat => negb (Nat.eqb a a1) && negb (Nat.eqb a a2)).
  change (well_formed A Ar sp).
  constructor.
  (* ==================== wf_ids ==================== *)
  - (* NoDup (map fst (nt_agents sp)) *)
    simpl.
    unfold splice_agents.
    change (NoDup (map fst (filter (fun p : nat * A => Qid (fst p)) (nt_agents N) ++ map fresh (nt_agents (ru_rhs r))))).
    rewrite map_app.
    rewrite (map_fst_filter_fst A Qid (nt_agents N)).
    apply NoDup_app.
    + (* kept part: NoDup is inherited from N *)
      apply NoDup_filter.
      exact (wf_ids Hwf).
    + (* freshened RHS part: freshening is injective on the RHS ids *)
      rewrite (map_map fresh fst (nt_agents (ru_rhs r))).
      simpl.
      apply (Injective_map_NoDup_in (fun p : nat * A => fresh_id A N (fst p))).
      * intros p1 p2 Hp1 Hp2 H.
        apply (fresh_id_inj A N (fst p1) (fst p2)) in H.
        destruct p1 as [x la1]; destruct p2 as [x' la2].
        simpl in H.
        subst x'.
        assert (Hlaeq : la1 = la2).
        { exact (wf_ids_functional Hrhs x la1 la2 Hp1 Hp2). }
        subst la2.
        reflexivity.
      * exact (nodup_fst_nodup A (nt_agents (ru_rhs r)) (wf_ids Hrhs)).
    + (* disjoint: a fresh id is not an id of N *)
      intros x Hx1 Hx2.
      rewrite (map_map fresh fst (nt_agents (ru_rhs r))) in Hx2.
      simpl in Hx2.
      apply (In_map_inv (fun p : nat * A => fresh_id A N (fst p)) (nt_agents (ru_rhs r)) x) in Hx2 as [p [Hp Hxp]].
      apply (fresh_id_notin_N A N (fst p)).
      rewrite Hxp.
      apply (proj1 (filter_In Qid x (map fst (nt_agents N)))) in Hx1.
      destruct Hx1 as [Hx1' _].
      exact Hx1'.
  (* ==================== wf_links ==================== *)
  - (* every link joins present agents with in-range ports *)
    intros a b p q Hl.
    change (In ((a, p), (b, q)) (splice_links A Ar N a1 a2 r)) in Hl.
    unfold splice_links in Hl.
    rewrite <- app_ass in Hl.
    apply (in_app_or (map rwlink (filter Q2 (nt_links N)) ++ map frlink (nt_links (ru_rhs r)))
                     (wire_links A Ar N a1 a2 r) ((a, p), (b, q))) in Hl.
    destruct Hl as [Hl12 | Hlw].
    + (* kept/rewired N link or freshened RHS link *)
      apply (in_app_or (map rwlink (filter Q2 (nt_links N))) (map frlink (nt_links (ru_rhs r))) ((a, p), (b, q))) in Hl12.
      destruct Hl12 as [Hl|Hl].
      { (* N-origin: ((a,p),(b,q)) = rwlink l' for a kept link l' of N *)
        apply (In_map_inv rwlink (filter Q2 (nt_links N)) ((a, p), (b, q))) in Hl as [l' [Hl' Hrw]].
        apply (proj1 (filter_In Q2 l' (nt_links N))) in Hl' as [Hln Hq2n].
        set (lp := l').
        apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l'))
                                    (negb (link_incident_wire_bound A Ar a1 a2 r l')))) in Hq2n.
        destruct Hq2n as [Hnn Hnw0].
        assert (Hqn' : is_main_main_link a1 a2 lp = false).
        { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 lp)) Hnn). }
        assert (Hnw' : link_incident_wire_bound A Ar a1 a2 r lp = false).
        { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r lp)) Hnw0). }
        destruct l' as [[x u] [y v]].
        apply eq_sym in Hrw.
        change (((a, p), (b, q)) = mk_link (rw (x, u)) (rw (y, v))) in Hrw.
        destruct (PortRefOrder.leb (rw (x, u)) (rw (y, v))) eqn:Hleb.
        - (* (a,p) = rw (x,u) and (b,q) = rw (y,v) *)
          rewrite (mk_link_leb_true (rw (x, u)) (rw (y, v)) Hleb) in Hrw.
          injection Hrw as Heqa Heqb.
          assert (Ha : a = agent_of (rw (x, u))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hpa : p = port_of (rw (x, u))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hb : b = agent_of (rw (y, v))).
          { simpl. rewrite <- Heqb. reflexivity. }
          assert (Hqb : q = port_of (rw (y, v))).
          { simpl. rewrite <- Heqb. reflexivity. }
          rewrite Ha, Hpa, Hb, Hqb.
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (x, u) (or_introl eq_refl)) as [la1 [Hla1 Hpb1]].
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (y, v) (or_intror eq_refl)) as [la2 [Hla2 Hpb2]].
          split.
          * unfold has_agent.
            intro Hnone.
            change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = None) in Hnone.
            rewrite Hla1 in Hnone.
            discriminate Hnone.
          * split.
            { unfold has_agent.
              intro Hnone.
              change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = None) in Hnone.
              rewrite Hla2 in Hnone.
              discriminate Hnone. }
            { intros la lb Hal Halb.
              split.
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = Some la) in Hal.
                rewrite Hla1 in Hal.
                injection Hal as Hal1. subst la.
                exact Hpb1. }
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = Some lb) in Halb.
                rewrite Hla2 in Halb.
                injection Halb as Halb1. subst lb.
                exact Hpb2. } }
        - (* (a,p) = rw (y,v) and (b,q) = rw (x,u) *)
          rewrite (mk_link_leb_false (rw (x, u)) (rw (y, v)) Hleb) in Hrw.
          injection Hrw as Heqa Heqb.
          assert (Ha : a = agent_of (rw (y, v))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hpa : p = port_of (rw (y, v))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hb : b = agent_of (rw (x, u))).
          { simpl. rewrite <- Heqb. reflexivity. }
          assert (Hqb : q = port_of (rw (x, u))).
          { simpl. rewrite <- Heqb. reflexivity. }
          rewrite Ha, Hpa, Hb, Hqb.
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (x, u) (or_introl eq_refl)) as [la1 [Hla1 Hpb1]].
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (y, v) (or_intror eq_refl)) as [la2 [Hla2 Hpb2]].
          split.
          * unfold has_agent.
            intro Hnone.
            change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = None) in Hnone.
            rewrite Hla2 in Hnone.
            discriminate Hnone.
          * split.
            { unfold has_agent.
              intro Hnone.
              change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = None) in Hnone.
              rewrite Hla1 in Hnone.
              discriminate Hnone. }
            { intros la lb Hal Halb.
              split.
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = Some la) in Hal.
                rewrite Hla2 in Hal.
                injection Hal as Hal1. subst la.
                exact Hpb2. }
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = Some lb) in Halb.
                rewrite Hla1 in Halb.
                injection Halb as Halb1. subst lb.
                exact Hpb1. } }
      }
      { (* RHS-origin: ((a,p),(b,q)) = frlink l' for a link l' of the RHS *)
        apply (In_map_inv frlink (nt_links (ru_rhs r)) ((a, p), (b, q))) in Hl as [l' [Hlr Hrw]].
      destruct l' as [[x u] [y v]].
      apply eq_sym in Hrw.
      change (((a, p), (b, q)) = mk_link (freshen_pr A N (x, u)) (freshen_pr A N (y, v))) in Hrw.
      (* The canonical-order statement, proved once and reused for both
         orientations of the canonical link: the two freshened endpoints are
         agents of the splice carrying the RHS labels and port ranges. *)
      assert (Hcan_goal : has_agent A (raw_splice A Ar N a1 a2 r) (fresh_id A N x)
                         /\ has_agent A (raw_splice A Ar N a1 a2 r) (fresh_id A N y)
                         /\ forall la lb,
                            agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N x) = Some la
                            -> agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N y) = Some lb
                            -> u <= Ar la /\ v <= Ar lb).
      { destruct (wf_links Hrhs x y u v Hlr) as [Hax [Hby Hbnd]].
        destruct (agent_label A (ru_rhs r) x) as [la'|] eqn:Halx.
        * (* label of x present *)
          destruct (agent_label A (ru_rhs r) y) as [lb'|] eqn:Haly.
          { (* both labels present *)
            assert (Hagentx : In (x, la') (nt_agents (ru_rhs r))).
            { exact (agent_label_Some_In A (ru_rhs r) x la' Halx). }
            assert (Hagenty : In (y, lb') (nt_agents (ru_rhs r))).
            { exact (agent_label_Some_In A (ru_rhs r) y lb' Haly). }
            split.
            { unfold has_agent.
              intro Hnone.
              change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N x) = None) in Hnone.
              rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs x la' Hagentx) in Hnone.
              discriminate Hnone. }
            { split.
              { unfold has_agent.
                intro Hnone.
                change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N y) = None) in Hnone.
                rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs y lb' Hagenty) in Hnone.
                discriminate Hnone. }
              { intros la lb Hal Halb.
                split.
                { change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N x) = Some la) in Hal.
                  rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs x la' Hagentx) in Hal.
                  injection Hal as Hal1. subst la.
                  exact (proj1 (Hbnd la' lb' eq_refl eq_refl)). }
                { change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N y) = Some lb) in Halb.
                  rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs y lb' Hagenty) in Halb.
                  injection Halb as Halb1. subst lb.
                  exact (proj2 (Hbnd la' lb' eq_refl eq_refl)). } } } }
          { (* label of y absent *)
            exfalso.
            apply Hby.
            exact Haly. }
        * (* label of x absent *)
          exfalso.
          apply Hax.
          exact Halx. }
      destruct (PortRefOrder.leb (freshen_pr A N (x, u)) (freshen_pr A N (y, v))) eqn:Hleb.
      - (* (a,p) = freshen (x,u) and (b,q) = freshen (y,v) *)
        rewrite (mk_link_leb_true (freshen_pr A N (x, u)) (freshen_pr A N (y, v)) Hleb) in Hrw.
        injection Hrw as Hax0 Hpx0 Hbx0 Hqx0.
        rewrite Hax0, Hbx0, Hpx0, Hqx0.
        exact Hcan_goal.
      - (* (a,p) = freshen (y,v) and (b,q) = freshen (x,u) *)
        rewrite (mk_link_leb_false (freshen_pr A N (x, u)) (freshen_pr A N (y, v)) Hleb) in Hrw.
        injection Hrw as Hax0 Hpx0 Hbx0 Hqx0.
        rewrite Hax0, Hbx0, Hpx0, Hqx0.
        split.
        { exact (proj1 (proj2 Hcan_goal)). }
        { split.
          { exact (proj1 Hcan_goal). }
          { intros la lb Hal Halb.
            pose proof (proj2 (proj2 Hcan_goal) lb la Halb Hal) as Huv.
            split.
            { exact (proj2 Huv). }
            { exact (proj1 Huv). } } }
      }
    + (* wire-origin: ((a,p),(b,q)) is a materialized wire link *)
      unfold wire_links in Hlw.
      apply (In_remove_dup_links _ _) in Hlw.
      apply (proj1 (in_flat_map _ _ _)) in Hlw.
      destruct Hlw as [c [Hcin Hlc]].
      simpl in Hlc.
      assert (Hwl : wire_link A Ar N a1 a2 r c = Some ((a, p), (b, q))).
      { change (In ((a, p), (b, q)) (match wire_link A Ar N a1 a2 r c with
                                     | None => nil
                                     | Some l => l :: nil end)) in Hlc.
        destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
        - simpl in Hlc.
          destruct Hlc as [Hpair | Hnil].
          * exact (f_equal (fun z => Some z) Hpair).
          * exfalso. apply Hnil.
        - simpl in Hlc.
          inversion Hlc. }
      assert (Hlhs1 : fst (ru_lhs r) = α).
      { rewrite Hlhs. reflexivity. }
      assert (Hlhs2 : snd (ru_lhs r) = β).
      { rewrite Hlhs. reflexivity. }
      pose proof (wire_link_Some_char A Ar N a1 a2 r c ((a, p), (b, q)) Hwl) as Hwlc.
      destruct Hwlc as [i Hj].
      destruct Hj as [j Hj2].
      destruct Hj2 as [qi Hj3].
      destruct Hj3 as [qj Hrest].
      destruct Hrest as [Hwp Hrest2].
      destruct Hrest2 as [Hfe1 Hrest3].
      destruct Hrest3 as [Hfe2 Hrest4].
      destruct Hrest4 as [Hlmk Hrest5].
      destruct Hrest5 as [Hnbqi Hnbqj].
      assert (Hneq : a1 <> a2).
      { unfold is_active_pair in Hap. destruct Hap as [Hneq _]. exact Hneq. }
      set (aa := Ar α).
      set (ab := Ar β).
      rewrite Hlhs1, Hlhs2 in Hnbqi, Hnbqj.
        (* [mk_link qi qj = (a,p),(b,q)]: the two ends are (a,p) and (b,q), in
           sorted order. Position i resolves to qi (carried by li), position j
           resolves to qj (carried by lj). Depending on the orientation, (a,p)
           is carried by li or by lj; set up uniform names for agent a's link
           (lia) and agent b's link (lib) so the downstream proof is shared. *)
         assert (Hci : conn_contains_bound A c i = true).
         { exact (proj1 (wire_positions_contains A c i j Hwp)). }
         assert (Hrange_i : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
         { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin i Hci). }
         assert (Hbi_bound : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                            (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = true).
         { exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq i Hrange_i). }
         pose proof (resolve_wire_endpoint_Some_incident_bound A Ar N a1 a2 r Hneq Hconn
                    (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                    (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) qi Hbi_bound Hfe1) as Hli_ex.
         destruct Hli_ex as [li Hli].
         destruct Hli as [bpi Hli].
         destruct Hli as [Hli_in Hli_rest].
         destruct Hli_rest as [Hli_qi Hli_bp_and].
         destruct Hli_bp_and as [Hli_bpi Hli_bpi_bound].
         rewrite Hlhs1, Hlhs2 in Hli_bpi_bound.
         assert (Hcj : conn_contains_bound A c j = true).
         { exact (proj2 (wire_positions_contains A c i j Hwp)). }
         assert (Hrange_j : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
         { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin j Hcj). }
         assert (Hbj_bound : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                            (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = true).
         { exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq j Hrange_j). }
         pose proof (resolve_wire_endpoint_Some_incident_bound A Ar N a1 a2 r Hneq Hconn
                    (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
                    (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) qj Hbj_bound Hfe2) as Hlj_ex.
         destruct Hlj_ex as [lj Hlj].
         destruct Hlj as [bpj Hlj].
         destruct Hlj as [Hlj_in Hlj_rest].
         destruct Hlj_rest as [Hlj_qj Hlj_bp_and].
         destruct Hlj_bp_and as [Hlj_bpj Hlj_bpj_bound].
         rewrite Hlhs1, Hlhs2 in Hlj_bpj_bound.
         (* [mk_link qi qj = (a,p),(b,q)]: the ends are (a,p) and (b,q). *)
         assert (Hends : qi = (a, p) /\ qj = (b, q) \/ qi = (b, q) /\ qj = (a, p)).
         { unfold mk_link in Hlmk.
           destruct (PortRefOrder.leb qi qj) eqn:Hle.
           - injection Hlmk as H1 H2. left. split.
             + symmetry. exact H1.
             + symmetry. exact H2.
           - injection Hlmk as H1 H2. right. split.
             + symmetry. exact H2.
             + symmetry. exact H1. }
         destruct Hends as [Hconj | Hconj].
         { (* qi = (a,p), qj = (b,q): li carries (a,p), lj carries (b,q) *)
           destruct Hconj as [Hap_qi Hbq_qj].
           set (lia := li).
           set (lib := lj).
           set (bpa := bpi).
           set (bpb := bpj).
           (* branch1: rewrite endpoints into the goal *)
           assert (Hlia_in : In lia (nt_links N)). { exact Hli_in. }
           assert (Hlia_ap : link_end lia (a, p)).
            { unfold link_end. unfold link_end in Hli_qi.
              destruct Hli_qi as [H|H].
              + left. exact (eq_trans H Hap_qi).
              + right. exact (eq_trans H Hap_qi). }
           assert (Hlia_bpa : link_end lia bpa). { exact Hli_bpi. }
           assert (Hlia_bpa_bound : is_bound_port aa ab a1 a2 bpa = true). { exact Hli_bpi_bound. }
           assert (Hnba : is_bound_port aa ab a1 a2 (a, p) = false). { simpl. rewrite <- Hap_qi. exact Hnbqi. }
           assert (Hlib_in : In lib (nt_links N)). { exact Hlj_in. }
           assert (Hlib_bq : link_end lib (b, q)).
            { unfold link_end. unfold link_end in Hlj_qj.
              destruct Hlj_qj as [H|H].
              + left. exact (eq_trans H Hbq_qj).
              + right. exact (eq_trans H Hbq_qj). }
           assert (Hlib_bpb : link_end lib bpb). { exact Hlj_bpj. }
           assert (Hlib_bpb_bound : is_bound_port aa ab a1 a2 bpb = true). { exact Hlj_bpj_bound. }
           assert (Hnbb : is_bound_port aa ab a1 a2 (b, q) = false). { simpl. rewrite <- Hbq_qj. exact Hnbqj. }
           (* --- agent a: present in N, port in range, not a1/a2 --- *)
           pose proof (link_end_agent_present A Ar N Hwf lia Hlia_in (a, p) Hlia_ap) as Hhasa.
           destruct (agent_label A N a) as [la|] eqn:Hal_a.
           { (* la = agent_label A N a *)
             assert (Hbnda : p <= Ar la).
             { destruct lia as [[x u] [y v]].
               pose proof (wf_links Hwf x y u v Hlia_in) as [Hwa [Hwb Hbnd]].
               destruct Hlia_ap as [Hfl1 | Hfl2].
               - (* (a,p) = (x,u) *)
                 injection Hfl1 as Ha Hpa. subst x u.
                 destruct (agent_label A N y) as [ly|] eqn:Hal_y.
                 * exact (proj1 (Hbnd la ly Hal_a eq_refl)).
                 * exfalso. apply Hwb. exact Hal_y.
               - (* (a,p) = (y,v) *)
                 injection Hfl2 as Ha Hpa. subst y v.
                 destruct (agent_label A N x) as [lx|] eqn:Hal_x.
                 * exact (proj2 (Hbnd lx la eq_refl Hal_a)).
                 * exfalso. apply Hwa. exact Hal_x. }
             pose proof (wire_endpoint_not_main A Ar N a1 a2 Hneq Hwf Hap α β Hla Hlb
                        a p bpa lia Hlia_in Hlia_ap Hlia_bpa Hlia_bpa_bound Hnba la Hal_a Hbnda) as Han.
             destruct Han as [Hna1 Hna2].
             (* --- agent b: present in N, port in range, not a1/a2 --- *)
             pose proof (link_end_agent_present A Ar N Hwf lib Hlib_in (b, q) Hlib_bq) as Hhasb.
             destruct (agent_label A N b) as [lb|] eqn:Hal_b.
             { (* lb = agent_label A N b *)
               assert (Hbndb : q <= Ar lb).
               { destruct lib as [[x u] [y v]].
                 pose proof (wf_links Hwf x y u v Hlib_in) as [Hwa [Hwb Hbnd]].
                 destruct Hlib_bq as [Hsl1 | Hsl2].
                 - (* (b,q) = (x,u) *)
                   injection Hsl1 as Hb Hqb. subst x u.
                   destruct (agent_label A N y) as [ly|] eqn:Hal_y.
                   * exact (proj1 (Hbnd lb ly Hal_b eq_refl)).
                   * exfalso. apply Hwb. exact Hal_y.
                 - (* (b,q) = (y,v) *)
                   injection Hsl2 as Hb Hqb. subst y v.
                   destruct (agent_label A N x) as [lx|] eqn:Hal_x.
                   * exact (proj2 (Hbnd lx lb eq_refl Hal_b)).
                   * exfalso. apply Hwa. exact Hal_x. }
               pose proof (wire_endpoint_not_main A Ar N a1 a2 Hneq Hwf Hap α β Hla Hlb
                          b q bpb lib Hlib_in Hlib_bq Hlib_bpb Hlib_bpb_bound Hnbb lb Hal_b Hbndb) as Hbn.
               destruct Hbn as [Hnb1 Hnb2].
               (* --- assemble the goal --- *)
               split.
               { (* has_agent A sp a *)
                 unfold has_agent.
                 intro Hnone.
                 change (agent_label A (raw_splice A Ar N a1 a2 r) a = None) in Hnone.
                 rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf a la Hna1 Hna2 Hal_a) in Hnone.
                 rewrite <- Hal_a in Hnone.
                 exfalso. apply Hhasa. exact Hnone. }
               { (* has_agent A sp b /\ port bounds *)
                 split.
                 { (* has_agent A sp b *)
                   unfold has_agent.
                   intro Hnone.
                   change (agent_label A (raw_splice A Ar N a1 a2 r) b = None) in Hnone.
                   rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf b lb Hnb1 Hnb2 Hal_b) in Hnone.
                   rewrite <- Hal_b in Hnone.
                   exfalso. apply Hhasb. exact Hnone. }
                 { (* port bounds *)
                   intros la' lb' Hal' Halb'.
                   split.
                   { (* p <= Ar la' *)
                     change (agent_label A (raw_splice A Ar N a1 a2 r) a = Some la') in Hal'.
                     rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf a la Hna1 Hna2 Hal_a) in Hal'.
                     injection Hal' as Hal'1. subst la'.
                     exact Hbnda. }
                   { (* q <= Ar lb' *)
                     change (agent_label A (raw_splice A Ar N a1 a2 r) b = Some lb') in Halb'.
                     rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf b lb Hnb1 Hnb2 Hal_b) in Halb'.
                     injection Halb' as Halb'1. subst lb'.
                     exact Hbndb. } } } }
             { (* agent_label A N b = None: impossible, b is an endpoint of lib *)
               exfalso. apply Hhasb. exact Hal_b. }
           }
           { (* agent_label A N a = None: impossible, a is an endpoint of lia *)
             exfalso. apply Hhasa. exact Hal_a. }
         }
         { (* qi = (b,q), qj = (a,p): lj carries (a,p), li carries (b,q) *)
           destruct Hconj as [Hbq_qi Hap_qj].
           set (lia := lj).
           set (lib := li).
           set (bpa := bpj).
           set (bpb := bpi).
           (* branch2: rewrite endpoints into the goal *)
           assert (Hlia_in : In lia (nt_links N)). { exact Hlj_in. }
           assert (Hlia_ap : link_end lia (a, p)).
            { unfold link_end. unfold link_end in Hlj_qj.
              destruct Hlj_qj as [H|H].
              + left. exact (eq_trans H Hap_qj).
              + right. exact (eq_trans H Hap_qj). }
           assert (Hlia_bpa : link_end lia bpa). { exact Hlj_bpj. }
           assert (Hlia_bpa_bound : is_bound_port aa ab a1 a2 bpa = true). { exact Hlj_bpj_bound. }
           assert (Hnba : is_bound_port aa ab a1 a2 (a, p) = false). { simpl. rewrite <- Hap_qj. exact Hnbqj. }
           assert (Hlib_in : In lib (nt_links N)). { exact Hli_in. }
           assert (Hlib_bq : link_end lib (b, q)).
            { unfold link_end. unfold link_end in Hli_qi.
              destruct Hli_qi as [H|H].
              + left. exact (eq_trans H Hbq_qi).
              + right. exact (eq_trans H Hbq_qi). }
           assert (Hlib_bpb : link_end lib bpb). { exact Hli_bpi. }
           assert (Hlib_bpb_bound : is_bound_port aa ab a1 a2 bpb = true). { exact Hli_bpi_bound. }
           assert (Hnbb : is_bound_port aa ab a1 a2 (b, q) = false). { simpl. rewrite <- Hbq_qi. exact Hnbqi. }
           (* --- agent a: present in N, port in range, not a1/a2 --- *)
           pose proof (link_end_agent_present A Ar N Hwf lia Hlia_in (a, p) Hlia_ap) as Hhasa.
           destruct (agent_label A N a) as [la|] eqn:Hal_a.
           { (* la = agent_label A N a *)
             assert (Hbnda : p <= Ar la).
             { destruct lia as [[x u] [y v]].
               pose proof (wf_links Hwf x y u v Hlia_in) as [Hwa [Hwb Hbnd]].
               destruct Hlia_ap as [Hfl1 | Hfl2].
               - (* (a,p) = (x,u) *)
                 injection Hfl1 as Ha Hpa. subst x u.
                 destruct (agent_label A N y) as [ly|] eqn:Hal_y.
                 * exact (proj1 (Hbnd la ly Hal_a eq_refl)).
                 * exfalso. apply Hwb. exact Hal_y.
               - (* (a,p) = (y,v) *)
                 injection Hfl2 as Ha Hpa. subst y v.
                 destruct (agent_label A N x) as [lx|] eqn:Hal_x.
                 * exact (proj2 (Hbnd lx la eq_refl Hal_a)).
                 * exfalso. apply Hwa. exact Hal_x. }
             pose proof (wire_endpoint_not_main A Ar N a1 a2 Hneq Hwf Hap α β Hla Hlb
                        a p bpa lia Hlia_in Hlia_ap Hlia_bpa Hlia_bpa_bound Hnba la Hal_a Hbnda) as Han.
             destruct Han as [Hna1 Hna2].
             (* --- agent b: present in N, port in range, not a1/a2 --- *)
             pose proof (link_end_agent_present A Ar N Hwf lib Hlib_in (b, q) Hlib_bq) as Hhasb.
             destruct (agent_label A N b) as [lb|] eqn:Hal_b.
             { (* lb = agent_label A N b *)
               assert (Hbndb : q <= Ar lb).
               { destruct lib as [[x u] [y v]].
                 pose proof (wf_links Hwf x y u v Hlib_in) as [Hwa [Hwb Hbnd]].
                 destruct Hlib_bq as [Hsl1 | Hsl2].
                 - (* (b,q) = (x,u) *)
                   injection Hsl1 as Hb Hqb. subst x u.
                   destruct (agent_label A N y) as [ly|] eqn:Hal_y.
                   * exact (proj1 (Hbnd lb ly Hal_b eq_refl)).
                   * exfalso. apply Hwb. exact Hal_y.
                 - (* (b,q) = (y,v) *)
                   injection Hsl2 as Hb Hqb. subst y v.
                   destruct (agent_label A N x) as [lx|] eqn:Hal_x.
                   * exact (proj2 (Hbnd lx lb eq_refl Hal_b)).
                   * exfalso. apply Hwa. exact Hal_x. }
               pose proof (wire_endpoint_not_main A Ar N a1 a2 Hneq Hwf Hap α β Hla Hlb
                          b q bpb lib Hlib_in Hlib_bq Hlib_bpb Hlib_bpb_bound Hnbb lb Hal_b Hbndb) as Hbn.
               destruct Hbn as [Hnb1 Hnb2].
               (* --- assemble the goal --- *)
               split.
               { (* has_agent A sp a *)
                 unfold has_agent.
                 intro Hnone.
                 change (agent_label A (raw_splice A Ar N a1 a2 r) a = None) in Hnone.
                 rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf a la Hna1 Hna2 Hal_a) in Hnone.
                 rewrite <- Hal_a in Hnone.
                 exfalso. apply Hhasa. exact Hnone. }
               { (* has_agent A sp b /\ port bounds *)
                 split.
                 { (* has_agent A sp b *)
                   unfold has_agent.
                   intro Hnone.
                   change (agent_label A (raw_splice A Ar N a1 a2 r) b = None) in Hnone.
                   rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf b lb Hnb1 Hnb2 Hal_b) in Hnone.
                   rewrite <- Hal_b in Hnone.
                   exfalso. apply Hhasb. exact Hnone. }
                 { (* port bounds *)
                   intros la' lb' Hal' Halb'.
                   split.
                   { (* p <= Ar la' *)
                     change (agent_label A (raw_splice A Ar N a1 a2 r) a = Some la') in Hal'.
                     rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf a la Hna1 Hna2 Hal_a) in Hal'.
                     injection Hal' as Hal'1. subst la'.
                     exact Hbnda. }
                   { (* q <= Ar lb' *)
                     change (agent_label A (raw_splice A Ar N a1 a2 r) b = Some lb') in Halb'.
                     rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf b lb Hnb1 Hnb2 Hal_b) in Halb'.
                     injection Halb' as Halb'1. subst lb'.
                     exact Hbndb. } } } }
             { (* agent_label A N b = None: impossible, b is an endpoint of lib *)
               exfalso. apply Hhasb. exact Hal_b. }
           }
           { (* agent_label A N a = None: impossible, a is an endpoint of lia *)
             exfalso. apply Hhasa. exact Hal_a. }
         }


  (* ==================== wf_ports ==================== *)
  - (* no port is an end of two distinct links *)
    intros pr l1 l2 Hl1 Hl2 Hneq.
    simpl in Hl1, Hl2.
    set (kept := map rwlink (filter Q2 (nt_links N))).
    set (fresh_l := map frlink (nt_links (ru_rhs r))).
    set (wire := wire_links A Ar N a1 a2 r).
    change (In l1 (kept ++ fresh_l ++ wire)) in Hl1.
    change (In l2 (kept ++ fresh_l ++ wire)) in Hl2.
    rewrite <- app_ass in Hl1, Hl2.
    apply (in_app_or (kept ++ fresh_l) wire l1) in Hl1.
    apply (in_app_or (kept ++ fresh_l) wire l2) in Hl2.
    destruct Hl1 as [Hl1kf|Hl1w].
    + (* l1 is kept/fresh *)
      apply (in_app_or kept fresh_l l1) in Hl1kf.
      destruct Hl1kf as [Hl1|Hl1].
      * (* l1 is N-origin *)
        {
          apply (In_map_inv rwlink (filter Q2 (nt_links N)) l1) in Hl1 as [l1n [Hl1n Hrw1]].
          apply (proj1 (filter_In Q2 l1n (nt_links N))) in Hl1n as [Hl1n' Hq1].
          apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l1n))
                                      (negb (link_incident_wire_bound A Ar a1 a2 r l1n)))) in Hq1.
          destruct Hq1 as [Hq1mm Hq1wb].
          assert (Hq1' : is_main_main_link a1 a2 l1n = false).
          { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 l1n)) Hq1mm). }
          assert (Hnw1 : link_incident_wire_bound A Ar a1 a2 r l1n = false).
          { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l1n)) Hq1wb). }
          destruct Hl2 as [Hl2kf|Hl2w].
          {
            (* l2 is kept/fresh *)
            apply (in_app_or kept fresh_l l2) in Hl2kf.
            destruct Hl2kf as [Hl2|Hl2].
            {
              (* l2 is N-origin: NN *)
              apply (In_map_inv rwlink (filter Q2 (nt_links N)) l2) in Hl2 as [l2n [Hl2n Hrw2]].
              apply (proj1 (filter_In Q2 l2n (nt_links N))) in Hl2n as [Hl2n' Hq2].
              apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l2n))
                                          (negb (link_incident_wire_bound A Ar a1 a2 r l2n)))) in Hq2.
              destruct Hq2 as [Hq2mm Hq2wb].
              assert (Hq2' : is_main_main_link a1 a2 l2n = false).
              { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 l2n)) Hq2mm). }
              assert (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false).
              { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l2n)) Hq2wb). }
              (* l1 <> l2 implies l1n <> l2n *)
              assert (Hneqn : l1n <> l2n).
              { intro Heq.
                apply Hneq.
                rewrite <- Hrw1, <- Hrw2.
                f_equal.
                exact Heq. }
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1n as [[x u] [y v]].
              destruct l2n as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((rw (x, u)), (rw (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x, u)), (rw (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((rw (x', u')), (rw (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x', u')), (rw (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = rw (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (x, u) (or_introl eq_refl) (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (x, u) (or_introl eq_refl) (y', v') (or_intror eq_refl) He1). }
              }
              { (* pr = rw (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (y, v) (or_intror eq_refl) (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (y, v) (or_intror eq_refl) (y', v') (or_intror eq_refl) He1). }
              }
            }
            {
              (* l2 is RHS-origin: NR *)
              apply (In_map_inv frlink (nt_links (ru_rhs r)) l2) in Hl2 as [l2r [Hl2r Hrw2]].
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1n as [[x u] [y v]].
              destruct l2r as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((rw (x, u)), (rw (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x, u)), (rw (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = rw (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (x, u) (or_introl eq_refl) ((x', u'), (y', v')) Hl2r (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (x, u) (or_introl eq_refl) ((x', u'), (y', v')) Hl2r (y', v') (or_intror eq_refl) He1). }
              }
              { (* pr = rw (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (y, v) (or_intror eq_refl) ((x', u'), (y', v')) Hl2r (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (y, v) (or_intror eq_refl) ((x', u'), (y', v')) Hl2r (y', v') (or_intror eq_refl) He1). }
              }
            }
          }
          {
            (* l2 is wire: NW *)
            unfold wire_links in Hl2w.
            apply (In_remove_dup_links _ _) in Hl2w.
            apply (proj1 (in_flat_map _ _ _)) in Hl2w.
            destruct Hl2w as [c [Hcin Hl2c]].
            simpl in Hl2c.
            assert (Hwl2 : wire_link A Ar N a1 a2 r c = Some l2).
            { change (In l2 (match wire_link A Ar N a1 a2 r c with
                          | None => nil
                          | Some l => l :: nil end)) in Hl2c.
              destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
              - simpl in Hl2c.
                destruct Hl2c as [Hpair | Hnil].
                * exact (f_equal (fun z => Some z) Hpair).
                * exfalso. apply Hnil.
              - simpl in Hl2c.
                inversion Hl2c. }
            intro Hends.
            destruct Hends as [He1 He2].
            rewrite <- Hrw1 in He1.
            assert (Hneqaa : a1 <> a2).
            { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
            apply (wire_end_not_in_kept A Ar N a1 a2 r Hneqaa Hwf Hconn c Hcin l2 Hwl2 pr He2 l1n Hl1n' Hnw1).
            exact (proj1 (link_end_mk_link (rewire_link A Ar N a1 a2 r l1n) pr) He1).
          }
        }
      * (* l1 is RHS-origin *)
        {
          apply (In_map_inv frlink (nt_links (ru_rhs r)) l1) in Hl1 as [l1r [Hl1r Hrw1]].
          destruct Hl2 as [Hl2kf|Hl2w].
          {
            (* l2 is kept/fresh *)
            apply (in_app_or kept fresh_l l2) in Hl2kf.
            destruct Hl2kf as [Hl2|Hl2].
            {
              (* l2 is N-origin: RN *)
              apply (In_map_inv rwlink (filter Q2 (nt_links N)) l2) in Hl2 as [l2n [Hl2n Hrw2]].
              apply (proj1 (filter_In Q2 l2n (nt_links N))) in Hl2n as [Hl2n' Hq2].
              apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l2n))
                                          (negb (link_incident_wire_bound A Ar a1 a2 r l2n)))) in Hq2.
              destruct Hq2 as [Hq2mm Hq2wb].
              assert (Hq2' : is_main_main_link a1 a2 l2n = false).
              { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 l2n)) Hq2mm). }
              assert (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false).
              { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l2n)) Hq2wb). }
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1r as [[x u] [y v]].
              destruct l2n as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((rw (x', u')), (rw (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x', u')), (rw (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = freshen_pr (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (x', u') (or_introl eq_refl) ((x, u), (y, v)) Hl1r (x, u) (or_introl eq_refl) He2). }
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (y', v') (or_intror eq_refl) ((x, u), (y, v)) Hl1r (x, u) (or_introl eq_refl) He2). }
              }
              { (* pr = freshen_pr (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (x', u') (or_introl eq_refl) ((x, u), (y, v)) Hl1r (y, v) (or_intror eq_refl) He2). }
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (y', v') (or_intror eq_refl) ((x, u), (y, v)) Hl1r (y, v) (or_intror eq_refl) He2). }
              }
            }
            {
              (* l2 is RHS-origin: RR *)
              apply (In_map_inv frlink (nt_links (ru_rhs r)) l2) in Hl2 as [l2r [Hl2r Hrw2]].
              (* l1 <> l2 implies l1r <> l2r *)
              assert (Hneqr : l1r <> l2r).
              { intro Heq.
                apply Hneq.
                rewrite <- Hrw1, <- Hrw2.
                f_equal.
                exact Heq. }
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1r as [[x u] [y v]].
              destruct l2r as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = freshen_pr (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (x, u) (x', u')) in He1.
                  injection He1 as Hx Hu. subst x. subst u.
                  apply (wf_ports Hrhs (x', u') ((x', u'), (y, v)) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_introl eq_refl). }
                  { exact (or_introl eq_refl). } }
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (x, u) (y', v')) in He1.
                  injection He1 as Hx Hu. subst x. subst u.
                  apply (wf_ports Hrhs (y', v') ((y', v'), (y, v)) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_introl eq_refl). }
                  { exact (or_intror eq_refl). } }
              }
              { (* pr = freshen_pr (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (y, v) (x', u')) in He1.
                  injection He1 as Hx Hy. subst y. subst v.
                  apply (wf_ports Hrhs (x', u') ((x, u), (x', u')) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_intror eq_refl). }
                  { exact (or_introl eq_refl). } }
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (y, v) (y', v')) in He1.
                  injection He1 as Hx Hy. subst y. subst v.
                  apply (wf_ports Hrhs (y', v') ((x, u), (y', v')) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_intror eq_refl). }
                  { exact (or_intror eq_refl). } }
              }
            }
          }
          {
            (* l2 is wire: RW *)
            unfold wire_links in Hl2w.
            apply (In_remove_dup_links _ _) in Hl2w.
            apply (proj1 (in_flat_map _ _ _)) in Hl2w.
            destruct Hl2w as [c [Hcin Hl2c]].
            simpl in Hl2c.
            assert (Hwl2 : wire_link A Ar N a1 a2 r c = Some l2).
            { change (In l2 (match wire_link A Ar N a1 a2 r c with
                          | None => nil
                          | Some l => l :: nil end)) in Hl2c.
              destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
              - simpl in Hl2c.
                destruct Hl2c as [Hpair | Hnil].
                * exact (f_equal (fun z => Some z) Hpair).
                * exfalso. apply Hnil.
              - simpl in Hl2c.
                inversion Hl2c. }
            intro Hends.
            destruct Hends as [He1 He2].
            rewrite <- Hrw1 in He1.
            apply (wire_end_not_fresh A Ar N a1 a2 r Hwf c l2 Hwl2 pr He2 l1r Hl1r).
            exact (proj1 (link_end_mk_link ((freshen_pr A N (fst l1r)), (freshen_pr A N (snd l1r))) pr) He1).
          }
        }
    + (* l1 is wire *)
      unfold wire_links in Hl1w.
      apply (In_remove_dup_links _ _) in Hl1w.
      apply (proj1 (in_flat_map _ _ _)) in Hl1w.
      destruct Hl1w as [c1 [Hc1in Hc1c]].
      simpl in Hc1c.
      assert (Hwl1 : wire_link A Ar N a1 a2 r c1 = Some l1).
      { change (In l1 (match wire_link A Ar N a1 a2 r c1 with
                    | None => nil
                    | Some l => l :: nil end)) in Hc1c.
        destruct (wire_link A Ar N a1 a2 r c1) as [l'|] eqn:Hwl0.
        - simpl in Hc1c.
          destruct Hc1c as [Hpair | Hnil].
          * exact (f_equal (fun z => Some z) Hpair).
          * exfalso. apply Hnil.
        - simpl in Hc1c.
          inversion Hc1c. }
      destruct Hl2 as [Hl2kf|Hl2w].
      {
        (* l2 is kept/fresh *)
        apply (in_app_or kept fresh_l l2) in Hl2kf.
        destruct Hl2kf as [Hl2|Hl2].
        {
          (* l2 is N-origin: WN *)
          apply (In_map_inv rwlink (filter Q2 (nt_links N)) l2) in Hl2 as [l2n [Hl2n Hrw2]].
          apply (proj1 (filter_In Q2 l2n (nt_links N))) in Hl2n as [Hl2n' Hq2].
          apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l2n))
                                      (negb (link_incident_wire_bound A Ar a1 a2 r l2n)))) in Hq2.
          destruct Hq2 as [Hq2mm Hq2wb].
          assert (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false).
          { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l2n)) Hq2wb). }
          intro Hends.
          destruct Hends as [He1 He2].
          rewrite <- Hrw2 in He2.
          assert (Hneqaa : a1 <> a2).
          { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
          apply (wire_end_not_in_kept A Ar N a1 a2 r Hneqaa Hwf Hconn c1 Hc1in l1 Hwl1 pr He1 l2n Hl2n' Hnw2).
          exact (proj1 (link_end_mk_link (rewire_link A Ar N a1 a2 r l2n) pr) He2).
        }
        {
          (* l2 is RHS-origin: WR *)
          apply (In_map_inv frlink (nt_links (ru_rhs r)) l2) in Hl2 as [l2r [Hl2r Hrw2]].
          intro Hends.
          destruct Hends as [He1 He2].
          rewrite <- Hrw2 in He2.
          apply (wire_end_not_fresh A Ar N a1 a2 r Hwf c1 l1 Hwl1 pr He1 l2r Hl2r).
          exact (proj1 (link_end_mk_link ((freshen_pr A N (fst l2r)), (freshen_pr A N (snd l2r))) pr) He2).
        }
      }
      {
        (* l2 is wire: WW *)
        unfold wire_links in Hl2w.
        apply (In_remove_dup_links _ _) in Hl2w.
        apply (proj1 (in_flat_map _ _ _)) in Hl2w.
        destruct Hl2w as [c2 [Hc2in Hl2c]].
        simpl in Hl2c.
        assert (Hwl2 : wire_link A Ar N a1 a2 r c2 = Some l2).
        { change (In l2 (match wire_link A Ar N a1 a2 r c2 with
                      | None => nil
                      | Some l => l :: nil end)) in Hl2c.
          destruct (wire_link A Ar N a1 a2 r c2) as [l'|] eqn:Hwl0.
          - simpl in Hl2c.
            destruct Hl2c as [Hpair | Hnil].
            * exact (f_equal (fun z => Some z) Hpair).
            * exfalso. apply Hnil.
          - simpl in Hl2c.
            inversion Hl2c. }
        intro Hends.
        destruct Hends as [He1 He2].
        assert (Hneqaa : a1 <> a2).
        { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
        apply (wire_links_disjoint_ends A Ar N a1 a2 r Hneqaa Hwf Hconn c1 c2 Hc1in Hc2in l1 l2 Hwl1 Hwl2 Hneq pr He1).
        exact He2.
      }
  (* ==================== wf_canonical ==================== *)
  - (* every link is stored in canonical (mk_link) orientation *)
    intros l Hl.
    simpl in Hl.
    set (kept := map rwlink (filter Q2 (nt_links N))).
    set (fresh_l := map frlink (nt_links (ru_rhs r))).
    set (wire := wire_links A Ar N a1 a2 r).
    change (In l (kept ++ fresh_l ++ wire)) in Hl.
    rewrite <- app_ass in Hl.
    apply (in_app_or (kept ++ fresh_l) wire l) in Hl.
    destruct Hl as [Hl12 | Hlw].
    + (* kept/fresh: rwlink and frlink are mk_link, hence idempotent *)
      apply (in_app_or kept fresh_l l) in Hl12.
      destruct Hl12 as [Hl|Hl].
      { apply (In_map_inv rwlink (filter Q2 (nt_links N)) l) in Hl as [lk [Hlk Hrw]].
        subst l.
        symmetry.
        destruct lk as [[x u] [y v]].
        exact (mk_link_idempotent (rw (x, u)) (rw (y, v))). }
      { apply (In_map_inv frlink (nt_links (ru_rhs r)) l) in Hl as [lk [Hlk Hrw]].
        subst l.
        symmetry.
        destruct lk as [[x u] [y v]].
        exact (mk_link_idempotent (freshen_pr A N (x, u)) (freshen_pr A N (y, v))). }
    + (* wire: a materialized wire link is a mk_link, hence idempotent *)
      unfold wire_links in Hlw.
      apply (In_remove_dup_links _ _) in Hlw.
      apply (proj1 (in_flat_map _ _ _)) in Hlw.
      destruct Hlw as [c [Hcin Hlc]].
      simpl in Hlc.
      destruct (wire_link A Ar N a1 a2 r c) as [lw|] eqn:Hwl.
      { (* Some lw: l = lw, a materialized wire link *)
        change (In l (lw :: nil)) in Hlc.
        destruct Hlc as [Hl|Hl].
        { subst l.
          exact (wire_link_canonical A Ar N a1 a2 r c lw Hwl). }
        { exfalso. apply Hl. }
      }
      { (* None: l is not in nil *)
        change (In l nil) in Hlc.
        inversion Hlc.
      }
(* ==================== wf_ends ==================== *)
  - (* the two ends of each link differ *)
    intros l Hl.
    simpl in Hl.
    set (kept := map rwlink (filter Q2 (nt_links N))).
    set (fresh_l := map frlink (nt_links (ru_rhs r))).
    set (wire := wire_links A Ar N a1 a2 r).
    change (In l (kept ++ fresh_l ++ wire)) in Hl.
    rewrite <- app_ass in Hl.
    apply (in_app_or (kept ++ fresh_l) wire l) in Hl.
    destruct Hl as [Hl12 | Hlw].
    + (* kept/fresh *)
      apply (in_app_or kept fresh_l l) in Hl12.
      destruct Hl12 as [Hl|Hl].
      { (* N-origin: the two ends of a non-main–main link of N rewire apart *)
        apply (In_map_inv rwlink (filter Q2 (nt_links N)) l) in Hl as [ln [Hln Hrw]].
        apply (proj1 (filter_In Q2 ln (nt_links N))) in Hln as [Hln' Hq].
        apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 ln))
                                    (negb (link_incident_wire_bound A Ar a1 a2 r ln)))) in Hq.
        destruct Hq as [Hqmm Hqwb].
        assert (Hq' : is_main_main_link a1 a2 ln = false).
        { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 ln)) Hqmm). }
        assert (Hnw : link_incident_wire_bound A Ar a1 a2 r ln = false).
        { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r ln)) Hqwb). }
        intro Heq.
        rewrite <- Hrw in Heq.
        change (fst (mk_link (rw (fst ln)) (rw (snd ln)))
               = snd (mk_link (rw (fst ln)) (rw (snd ln)))) in Heq.
        (* Heq equates the two ends of the canonical link mk_link (rw (fst ln))
           (rw (snd ln)): whichever orientation, the raw rewired ends coincide. *)
        destruct (PortRefOrder.leb (rw (fst ln)) (rw (snd ln))) eqn:Hleb.
        - rewrite (mk_link_leb_true (rw (fst ln)) (rw (snd ln)) Hleb) in Heq.
          simpl in Heq.
          exact (rewire_endpoint_distinct_ends A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ln Hln' Hq' Hnw Heq).
        - rewrite (mk_link_leb_false (rw (fst ln)) (rw (snd ln)) Hleb) in Heq.
          simpl in Heq.
          symmetry in Heq.
          exact (rewire_endpoint_distinct_ends A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ln Hln' Hq' Hnw Heq). }
      { (* RHS-origin: freshening is injective, so the distinct ends of a RHS link stay distinct *)
        apply (In_map_inv frlink (nt_links (ru_rhs r)) l) in Hl as [lr [Hlr Hrw]].
        intro Heq.
        rewrite <- Hrw in Heq.
        change (fst (mk_link (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)))
               = snd (mk_link (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)))) in Heq.
        (* Heq equates the two ends of the canonical link mk_link (freshen (fst lr))
           (freshen (snd lr)): whichever orientation, the raw freshened ends coincide. *)
        destruct (PortRefOrder.leb (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr))) eqn:Hleb.
        - rewrite (mk_link_leb_true (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)) Hleb) in Heq.
          simpl in Heq.
          apply (freshen_pr_inj A N (fst lr) (snd lr)) in Heq.
          exact (wf_ends Hrhs lr Hlr Heq).
        - rewrite (mk_link_leb_false (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)) Hleb) in Heq.
          simpl in Heq.
          symmetry in Heq.
          apply (freshen_pr_inj A N (fst lr) (snd lr)) in Heq.
          exact (wf_ends Hrhs lr Hlr Heq). }
    + (* l is a wire link: its two ends are distinct by construction *)
      unfold wire_links in Hlw.
      apply (In_remove_dup_links _ _) in Hlw.
      apply (proj1 (in_flat_map _ _ _)) in Hlw.
      destruct Hlw as [c [Hcin Hlc]].
      simpl in Hlc.
      assert (Hwl : wire_link A Ar N a1 a2 r c = Some l).
      { change (In l (match wire_link A Ar N a1 a2 r c with
                    | None => nil
                    | Some l => l :: nil end)) in Hlc.
        destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
        - simpl in Hlc.
          destruct Hlc as [Hpair | Hnil].
          * exact (f_equal (fun z => Some z) Hpair).
          * exfalso. apply Hnil.
        - simpl in Hlc.
          inversion Hlc. }
      assert (Hneqaa : a1 <> a2).
      { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
      exact (wire_link_ends_distinct A Ar N a1 a2 r Hneqaa Hwf Hconn c Hcin l Hwl).
Qed.

(**************************************************************************)
(** ** The step relation *)

(** [is_active_pair] is symmetric in its two agents: the main–main link
    joining them is undirected. *)
Lemma is_active_pair_sym (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat)
      (H : is_active_pair A Ar N a b) : is_active_pair A Ar N b a.
Proof.
  unfold is_active_pair in H.
  unfold is_active_pair.
  destruct H as [Hneq H1].
  destruct H1 as [Ha H2].
  destruct H2 as [Hb Hl].
  unfold has_link in Hl.
  unfold has_link.
  split.
  { intro Heq. exact (Hneq (eq_sym Heq)). }
  split.
  { exact Hb. }
  split.
  { exact Ha. }
  { destruct Hl as [Hl|Hl].
    { right. exact Hl. }
    { left. exact Hl. } }
Qed.

(** [step A S N N'] holds when [N'] is obtained from [N] by firing one rule
    of the system [S]: for some active pair ([a], [b]) of [N] whose labels
    are ([α], [β]) in the orientation of the rule's LHS, with
    [sys_rules S α β = Some r] and [ru_lhs r = (α, β)], the net [N'] is
    isomorphic to the raw splice of [N] at ([a], [b]) with [r].

    The orientation premise [ru_lhs r = (α, β)] pins which agent of the pair
    plays the "first" role of the rule (see the orientation convention of
    [raw_splice]); [sys_valid_lhs] alone yields only the disjunction of the
    two orders. The final premise lets [N'] be any representative of the
    isomorphism class of the raw splice; [step_iso_compat_r] exploits this.

    [step] is [Type]-sorted (not [Prop]) because its constructor carries the
    computational [net_iso] witness and the fired [Rule]; this lets a proof
    that packages such witnesses (e.g. the [Type]-sorted [step_star_iso] used
    by the diamond) be built by destructing a [step]. *)
Inductive step (A : Type) (S : System A) : Net A -> Net A -> Type :=
step_intro : forall (N N' : Net A) (a b : nat) (α β : A) (r : Rule A),
  well_formed A (sys_arity S) N
  -> is_active_pair A (sys_arity S) N a b
  -> agent_label A N a = Some α
  -> agent_label A N b = Some β
  -> sys_rules S α β = Some r
  -> ru_lhs r = (α, β)
  -> net_iso A (sys_arity S) (raw_splice A (sys_arity S) N a b r) N'
  -> step A S N N'.

(** Firing a rule of [S] on a well-formed net yields a well-formed net. *)
Lemma step_pres_wf (A : Type) (S : System A) (N N' : Net A)
      (H : step A S N N') : well_formed A (sys_arity S) N'.
Proof.
  set (Ar := sys_arity S).
  destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso].
  assert (Hrhs : well_formed A Ar (ru_rhs r)).
  { exact (sys_valid_wf A S α β r Hr). }
  assert (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn A S α β r Hr). }
  assert (Hsp : well_formed A Ar (raw_splice A Ar N a b r)).
  { exact (raw_splice_wf A Ar N a b r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn). }
  exact (net_iso_pres_wf A Ar (raw_splice A Ar N a b r) N' Hiso Hsp).
Qed.

(** A step starts from a well-formed net: the well-formedness premise of
    [step_intro] is recorded in the step itself. *)
Lemma step_pres_wf_source (A : Type) (S : System A) (N N' : Net A)
      (H : step A S N N') : well_formed A (sys_arity S) N.
Proof.
  destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso].
  exact Hwf.
Qed.

(** [step] is compatible with isomorphism of the target: if [N] steps to
    [N'] and [N''] is isomorphic to [N'], then [N] steps to [N'']. *)
Lemma step_iso_compat_r (A : Type) (S : System A) (N N' N'' : Net A)
      (H : step A S N N') (Hiso : net_iso A (sys_arity S) N' N'') :
  step A S N N''.
Proof.
  set (Ar := sys_arity S).
  destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso0].
  refine (step_intro A S N N'' a b α β r Hwf Hap Hla Hlb Hr Hlhs _).
  exact (net_iso_transitive A Ar (raw_splice A Ar N a b r) N' N'' Hiso0 Hiso).
Qed.

(**************************************************************************)
(** ** The star closure *)

(** [step_star A S N M] holds when [M] is reachable from [N] by a finite
    (possibly empty) sequence of steps of [S]. Defined as its own inductive
    rather than via [ReflTransCl], which is not available in this Stdlib.

    [step_star] is [Type]-sorted (not [Prop]) so that the confluence proof,
    whose goal is a [Type]-sorted sig, can induct on a [step_star] hypothesis:
    a [Prop] inductive cannot be eliminated into a [Type] goal. This makes
    [normalizes_to] and [is_normalizable] [Type]-sorted as well (see below). *)
Inductive step_star (A : Type) (S : System A) : Net A -> Net A -> Type :=
| step_star_refl : forall (N : Net A), step_star A S N N
| step_star_cons : forall (N N' M : Net A),
    step A S N N' -> step_star A S N' M -> step_star A S N M.

(** [step_star] is transitive. *)
Lemma step_star_trans (A : Type) (S : System A) (N M P : Net A)
      (H1 : step_star A S N M) (H2 : step_star A S M P) :
  step_star A S N P.
Proof.
  induction H1 as [N | N N' M Hstep Hstar IH].
  { exact H2. }
  { exact (step_star_cons A S N N' P Hstep (IH H2)). }
Qed.

(** [step_star] closes under a further step, up to isomorphism of the
    target: a star sequence from [N] to [M] followed by one step from [M]
    to [M'] reaches any net isomorphic to [M'] (in particular [M'] itself,
    by [net_iso_reflexive]).

    This is the correct replacement for the naive statement "a star
    sequence is invariant under isomorphism of its target" ([step_star N M]
    and [net_iso M M'] implying [step_star N M']), which is false in the
    zero-step case: in a rule-free system [N] star-reaches only itself, yet
    [N] is isomorphic to other nets. *)
Lemma step_star_step_iso (A : Type) (S : System A) (N M M' M'' : Net A)
      (Hstar : step_star A S N M)
      (Hstep : step A S M M')
      (Hiso : net_iso A (sys_arity S) M' M'') :
  step_star A S N M''.
Proof.
  assert (Hstep' : step A S M M'').
  { exact (step_iso_compat_r A S M M' M'' Hstep Hiso). }
  induction Hstar as [N | N N' M Hstep0 Hstar IH].
  { exact (step_star_cons A S N M'' M'' Hstep' (step_star_refl A S M'')). }
  { exact (step_star_cons A S N N' M'' Hstep0 (IH Hstep Hstep')). }
Qed.

(** [step_star_iso A S N1 N2] holds when [N2] is reachable from [N1] by a
    finite (possibly empty) sequence of steps of [S], up to renaming: some
    concrete net [M] with [N1 ->* M] is isomorphic to [N2]. This is the
    reachability notion appropriate for the "nets up to renaming" model: the
    concrete [step_star] is not closed under isomorphism of its target in the
    zero-step case (see [step_star_step_iso]), so a diamond stated with
    [step_star] is false when two steps fire the same pair and yield distinct
    representatives of one isomorphism class. [step_star_iso] fixes this by
    allowing the target to be matched up to [net_iso]. *)
Definition step_star_iso (A : Type) (S : System A) (N1 N2 : Net A) : Type :=
  { M : Net A & step_star A S N1 M * net_iso A (sys_arity S) M N2 }.

(**************************************************************************)
(** ** Normal forms and normalizability *)

(** [is_normal_form A Ar N] holds when [N] contains no active (reducible)
    pair: no rule can fire on it. *)
Definition is_normal_form (A : Type) (Ar : A -> nat) (N : Net A) : Prop :=
  forall a b, ~ is_active_pair A Ar N a b.

(** [normalizes_to A S N N'] holds when [N'] is a normal form reachable
    from [N] by a (possibly empty) sequence of steps of [S].
    [Type]-sorted (a pair of the normal-form proof and the star witness)
    because [step_star] is [Type]-sorted; a [Prop] conjunction cannot hold a
    [Type] component. *)
Definition normalizes_to (A : Type) (S : System A) (N N' : Net A) : Type :=
  is_normal_form A (sys_arity S) N' * step_star A S N N'.

(** [is_normalizable A S N] holds when some normal form is reachable from
    [N] by a (possibly empty) sequence of steps of [S]. [Type]-sorted
    (a sig carrying the witnessing normal form) because [normalizes_to] is
    [Type]-sorted; a [Prop] existential cannot hold a [Type] component. *)
Definition is_normalizable (A : Type) (S : System A) (N : Net A) : Type :=
  { N' : Net A & normalizes_to A S N N' }.

(** [is_strongly_normalizable A S N] holds when no infinite step-sequence
    starts from [N] — equivalently, every reduction sequence from [N] is
    finite. This is the "no infinite sequence" characterization,
    chosen over the inductive one because it is the form used by the
    normalizable-implies-SN result. *)
Definition is_strongly_normalizable (A : Type) (S : System A) (N : Net A) : Prop :=
  forall (f : nat -> Net A), f 0 = N -> (forall n, step A S (f n) (f (n + 1))) -> False.

(** A normal form has no outgoing step: no rule can fire on it. *)
Lemma nf_no_step (A : Type) (S : System A) (N N' : Net A)
      (Hnf : is_normal_form A (sys_arity S) N) :
  step A S N N' -> False.
Proof.
  intro Hstep.
  destruct Hstep as [N N' a b α β r Hwf Hap _ _ _ _ _].
  apply Hnf in Hap.
  exact Hap.
Qed.

(** A single step is a (one-element) star sequence. *)
Lemma step_star_step (A : Type) (S : System A) (N N' : Net A)
      (H : step A S N N') : step_star A S N N'.
Proof.
  exact (step_star_cons A S N N' N' H (step_star_refl A S N')).
Qed.

(** A normal form normalizes to itself (the empty sequence). *)
Lemma normalizes_to_of_nf (A : Type) (S : System A) (N : Net A)
      (Hnf : is_normal_form A (sys_arity S) N) :
  normalizes_to A S N N.
Proof.
  exact (pair Hnf (step_star_refl A S N)).
Qed.

(** A normal form is normalizable (to itself). *)
Lemma is_normalizable_of_nf (A : Type) (S : System A) (N : Net A)
      (Hnf : is_normal_form A (sys_arity S) N) :
  is_normalizable A S N.
Proof.
  exact (existT (fun N' => normalizes_to A S N N') N (normalizes_to_of_nf A S N Hnf)).
Qed.

(**************************************************************************)
(** ** Pair preservation and commutation *)

(** Two DISTINCT active pairs in a well-formed net share no agents at all:
    they are pairwise disjoint. This is the four-inequality form of
    [pair_disjoint] and is the disjointness precondition for
    [raw_splice_pres_pair] and [step_commuting]. The premise [Hdist] says the
    two pairs are not the same pair in either orientation. *)
Lemma pair_disjoint_full (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a b c d : nat)
      (Hab : is_active_pair A Ar N a b)
      (Hcd : is_active_pair A Ar N c d)
      (Hdist : ~ ((a = c /\ b = d) \/ (a = d /\ b = c))) :
  a <> c /\ a <> d /\ b <> c /\ b <> d.
Proof.
  split; [ | split; [ | split; [ | ]]].
  - (* a <> c *)
    intro Hac.
    apply Hdist. left. split; [exact Hac | ].
    apply (pair_disjoint A Ar N H a b c d Hab Hcd). exact Hac.
  - (* a <> d *)
    intro Had.
    apply Hdist. right. split; [exact Had | ].
    apply (pair_disjoint A Ar N H a b d c Hab (is_active_pair_sym A Ar N c d Hcd)).
    exact Had.
  - (* b <> c *)
    intro Hbc.
    apply Hdist. right. split.
    + apply (pair_disjoint A Ar N H b a c d (is_active_pair_sym A Ar N a b Hab) Hcd).
      exact Hbc.
    + exact Hbc.
  - (* b <> d *)
    intro Hbd.
    apply Hdist. left. split.
    + apply (pair_disjoint A Ar N H b a d c
         (is_active_pair_sym A Ar N a b Hab) (is_active_pair_sym A Ar N c d Hcd)).
      exact Hbd.
    + exact Hbd.
Qed.

(** A link of [N] whose two ends sit on agents other than [a] and [b] is kept
    unchanged by [raw_splice N a b r]: it is not the main–main link (so it
    survives the filter) and both of its endpoints are off the boundary (so
    [rewire_endpoint_kept] leaves them fixed). This is the link-level form of
    the disjointness preservation. *)
Lemma raw_splice_link_kept (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) (r : Rule A)
      (l : port_ref * port_ref)
      (Hl : In l (nt_links N))
      (Hnotmm : is_main_main_link a b l = false)
      (Hend : forall e, link_end l e -> agent_of e <> a /\ agent_of e <> b)
      (Hwf : well_formed A Ar N) :
  In l (nt_links (raw_splice A Ar N a b r)).
Proof.
  change (In l (splice_links A Ar N a b r)).
  unfold splice_links.
  apply in_or_app. left.
  (* rewire_link l = l: both endpoints are off the boundary. *)
  assert (Hrw : rewire_link A Ar N a b r l = l).
  { unfold rewire_link.
    assert (Hf : rewire_endpoint A Ar N a b r (fst l) = fst l).
    { destruct (fst l) as [x p] eqn:Hfl.
      assert (Hle : link_end l (x, p)). { left. exact Hfl. }
      apply (rewire_endpoint_kept A Ar N a b r x p).
      + apply (not_true_is_false (Nat.eqb x a)).
        intro Heq.
        apply (proj1 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x a)) in Heq. exact Heq.
      + apply (not_true_is_false (Nat.eqb x b)).
        intro Heq.
        apply (proj2 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x b)) in Heq. exact Heq. }
    assert (Hs : rewire_endpoint A Ar N a b r (snd l) = snd l).
    { destruct (snd l) as [x p] eqn:Hsl.
      assert (Hle : link_end l (x, p)). { right. exact Hsl. }
      apply (rewire_endpoint_kept A Ar N a b r x p).
      + apply (not_true_is_false (Nat.eqb x a)).
        intro Heq.
        apply (proj1 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x a)) in Heq. exact Heq.
      + apply (not_true_is_false (Nat.eqb x b)).
        intro Heq.
        apply (proj2 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x b)) in Heq. exact Heq. }
    rewrite Hf, Hs.
    destruct l as [[x1 p1] [x2 p2]]. reflexivity. }
  (* l is not incident to a wire-boundary port: both endpoints are off a/b. *)
  assert (Hnw : link_incident_wire_bound A Ar a b r l = false).
  { destruct l as [[x1 p1] [x2 p2]].
    unfold link_incident_wire_bound, is_wire_bound_pos, bound_pos_of.
    simpl.
    assert (Hle1 : link_end ((x1, p1), (x2, p2)) (x1, p1)). { simpl. left. reflexivity. }
    assert (Hle2 : link_end ((x1, p1), (x2, p2)) (x2, p2)). { simpl. right. reflexivity. }
    assert (Hx1a : Nat.eqb x1 a = false).
    { apply (not_true_is_false (Nat.eqb x1 a)).
      intro Heq.
      apply (proj1 (Hend (x1, p1) Hle1)).
      apply (proj1 (Nat.eqb_eq x1 a)) in Heq. exact Heq. }
    assert (Hx1b : Nat.eqb x1 b = false).
    { apply (not_true_is_false (Nat.eqb x1 b)).
      intro Heq.
      apply (proj2 (Hend (x1, p1) Hle1)).
      apply (proj1 (Nat.eqb_eq x1 b)) in Heq. exact Heq. }
    assert (Hx2a : Nat.eqb x2 a = false).
    { apply (not_true_is_false (Nat.eqb x2 a)).
      intro Heq.
      apply (proj1 (Hend (x2, p2) Hle2)).
      apply (proj1 (Nat.eqb_eq x2 a)) in Heq. exact Heq. }
    assert (Hx2b : Nat.eqb x2 b = false).
    { apply (not_true_is_false (Nat.eqb x2 b)).
      intro Heq.
      apply (proj2 (Hend (x2, p2) Hle2)).
      apply (proj1 (Nat.eqb_eq x2 b)) in Heq. exact Heq. }
    rewrite Hx1a, Hx1b, Hx2a, Hx2b.
    simpl. reflexivity. }
  (* l survives the filter: it is a link of N, not the main–main link,
     and not incident to a wire-boundary port. The kept map canonicalizes
     each rewire; on [l] itself this is the identity, since [l] is
     canonical ([wf_canonical]) and [rewire_link l = l]. *)
  set (F := fun l => mk_link (fst (rewire_link A Ar N a b r l))
                          (snd (rewire_link A Ar N a b r l))).
  assert (HF : F l = l).
  { change (mk_link (fst (rewire_link A Ar N a b r l))
                  (snd (rewire_link A Ar N a b r l)) = l).
    rewrite Hrw.
    rewrite <- (wf_canonical Hwf l Hl).
    reflexivity. }
  rewrite <- HF.
  apply (In_map F
         (filter (fun l => negb (is_main_main_link a b l)
                     && negb (link_incident_wire_bound A Ar a b r l))
                (nt_links N)) l).
  apply (proj2 (filter_In (fun l => negb (is_main_main_link a b l)
                                && negb (link_incident_wire_bound A Ar a b r l))
                            l (nt_links N))).
  split.
  - exact Hl.
  - change (negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r l) = true).
    apply (proj2 (andb_true_iff _ _)).
    split.
    + apply (proj2 (negb_true_iff _)). exact Hnotmm.
    + apply (proj2 (negb_true_iff _)). exact Hnw.
Qed.

(** Reducing an active pair ([a], [b]) leaves every OTHER active pair intact:
    if ([c], [d]) is an active pair of [N] disjoint from ([a], [b]), then
    ([c], [d]) is still an active pair of [raw_splice N a b r] — the agents
    [c], [d] and their main link are untouched by the splice, which only
    removes ([a], [b]) and rewires links incident to the pair's boundary.
    Concrete (same ids), no isomorphism needed. This disjointness-driven
    preservation gates the commuting lemma. *)
Lemma raw_splice_pres_pair (A : Type) (Ar : A -> nat) (N : Net A) (a b c d : nat) (r : Rule A)
      (Hwf : well_formed A Ar N)
      (Hap_ab : is_active_pair A Ar N a b)
      (Hap_cd : is_active_pair A Ar N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d) :
  is_active_pair A Ar (raw_splice A Ar N a b r) c d.
Proof.
  set (M := raw_splice A Ar N a b r).
  unfold is_active_pair.
  destruct Hap_cd as [Hcd_neq [Hc_ag [Hd_ag Hcd_link]]].
  destruct Hdisj as [Hac [Had [Hbc Hbd]]].
  refine (conj Hcd_neq (conj _ (conj _ _))).
  - (* has_agent M c: c is an agent of N, c <> a, c <> b, so it survives. *)
    apply (proj2 (has_agent_In A M c)).
    change (In c (map fst (splice_agents A N a b r))).
    unfold splice_agents.
    rewrite map_app.
    apply in_or_app. left.
    apply (proj2 (in_map_iff (fun p : nat * A => fst p)
           (filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)) c)).
    apply (proj1 (has_agent_In A N c)) in Hc_ag.
    apply (proj1 (in_map_iff (fun p : nat * A => fst p) (nt_agents N) c)) in Hc_ag.
    destruct Hc_ag as [p [Hpc Hin]].
    exists p.
    split.
    + exact Hpc.
    + apply (proj2 (filter_In (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) p (nt_agents N))).
      split.
      * exact Hin.
      * { rewrite Hpc.
          change (negb (Nat.eqb c a) && negb (Nat.eqb c b) = true).
          apply (proj2 (andb_true_iff _ _)); split.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb c a) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq c a)) in Hb.
              exfalso.
              apply Hac. symmetry. exact Hb.
            + reflexivity.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb c b) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq c b)) in Hb.
              exfalso.
              apply Hbc. symmetry. exact Hb.
            + reflexivity. }
  - (* has_agent M d: symmetric. *)
    apply (proj2 (has_agent_In A M d)).
    change (In d (map fst (splice_agents A N a b r))).
    unfold splice_agents.
    rewrite map_app.
    apply in_or_app. left.
    apply (proj2 (in_map_iff (fun p : nat * A => fst p)
           (filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)) d)).
    apply (proj1 (has_agent_In A N d)) in Hd_ag.
    apply (proj1 (in_map_iff (fun p : nat * A => fst p) (nt_agents N) d)) in Hd_ag.
    destruct Hd_ag as [p [Hpd Hin]].
    exists p.
    split.
    + exact Hpd.
    + apply (proj2 (filter_In (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) p (nt_agents N))).
      split.
      * exact Hin.
      * { rewrite Hpd.
          change (negb (Nat.eqb d a) && negb (Nat.eqb d b) = true).
          apply (proj2 (andb_true_iff _ _)); split.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb d a) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq d a)) in Hb.
              exfalso.
              apply Had. symmetry. exact Hb.
            + reflexivity.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb d b) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq d b)) in Hb.
              exfalso.
              apply Hbd. symmetry. exact Hb.
            + reflexivity. }
  - (* has_link M (c,0) (d,0): the main link of (c,d) survives unchanged. *)
    unfold has_link in Hcd_link.
    destruct Hcd_link as [Hl|Hl].
    + (* l = ((c,0),(d,0)) is a link of N. *)
      left.
      assert (Hca_f : Nat.eqb c a = false). { destruct (Nat.eqb c a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c a)) in Hb. apply Hac. symmetry. exact Hb. - reflexivity. }
      assert (Hdb_f : Nat.eqb d b = false). { destruct (Nat.eqb d b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d b)) in Hb. apply Hbd. symmetry. exact Hb. - reflexivity. }
      assert (Hcb_f : Nat.eqb c b = false). { destruct (Nat.eqb c b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c b)) in Hb. apply Hbc. symmetry. exact Hb. - reflexivity. }
      assert (Hda_f : Nat.eqb d a = false). { destruct (Nat.eqb d a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d a)) in Hb. apply Had. symmetry. exact Hb. - reflexivity. }
      assert (Hnotmm : is_main_main_link a b ((c, 0), (d, 0)) = false).
      { unfold is_main_main_link. cbn.
        rewrite Hca_f, Hdb_f, Hcb_f, Hda_f.
        simpl. reflexivity. }
      assert (Hend : forall e, link_end ((c, 0), (d, 0)) e -> agent_of e <> a /\ agent_of e <> b).
      { intros e He.
        destruct He as [He|He].
        - rewrite <- He. split.
          + intro H. apply Hac. symmetry. exact H.
          + intro H. apply Hbc. symmetry. exact H.
        - rewrite <- He. split.
          + intro H. apply Had. symmetry. exact H.
          + intro H. apply Hbd. symmetry. exact H. }
      exact (raw_splice_link_kept A Ar N a b r ((c, 0), (d, 0)) Hl Hnotmm Hend Hwf).
    + (* l = ((d,0),(c,0)) is a link of N. *)
      right.
      assert (Hca_f : Nat.eqb c a = false). { destruct (Nat.eqb c a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c a)) in Hb. apply Hac. symmetry. exact Hb. - reflexivity. }
      assert (Hdb_f : Nat.eqb d b = false). { destruct (Nat.eqb d b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d b)) in Hb. apply Hbd. symmetry. exact Hb. - reflexivity. }
      assert (Hcb_f : Nat.eqb c b = false). { destruct (Nat.eqb c b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c b)) in Hb. apply Hbc. symmetry. exact Hb. - reflexivity. }
      assert (Hda_f : Nat.eqb d a = false). { destruct (Nat.eqb d a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d a)) in Hb. apply Had. symmetry. exact Hb. - reflexivity. }
      assert (Hnotmm : is_main_main_link a b ((d, 0), (c, 0)) = false).
      { unfold is_main_main_link. cbn.
        rewrite Hca_f, Hdb_f, Hcb_f, Hda_f.
        simpl. reflexivity. }
      assert (Hend : forall e, link_end ((d, 0), (c, 0)) e -> agent_of e <> a /\ agent_of e <> b).
      { intros e He.
        destruct He as [He|He].
        - rewrite <- He. split.
          + intro H. apply Had. symmetry. exact H.
          + intro H. apply Hbd. symmetry. exact H.
        - rewrite <- He. split.
          + intro H. apply Hac. symmetry. exact H.
          + intro H. apply Hbc. symmetry. exact H. }
      exact (raw_splice_link_kept A Ar N a b r ((d, 0), (c, 0)) Hl Hnotmm Hend Hwf).
Qed.

(** Reducing one active pair ([a], [b]) leaves every other active pair
    ([c], [d]) intact, up to the isomorphism by which the reduction's target
    [N'] represents the raw splice of [N] at ([a], [b]) with [r]. This is the
    step-level form of [raw_splice_pres_pair]: a [step] is exactly a raw
    splice plus an isomorphism, so we state the preservation in terms of the
    raw splice [raw_splice N a b r] and the isomorphism [Hiso] to [N']
    (rather than the [step] inductive, which hides which pair was fired).
    The preserved pair in [N'] is ([ni_map Hiso c], [ni_map Hiso d]): the
    isomorphism's map carries the surviving agents ([c], [d]) to their images
    in [N']. (Injectivity of the map on the raw splice's agents is available
    to callers directly from [ni_inj Hiso].) Uses [net_iso_pres_active_pair]. *)
Lemma step_preserves_pair (A : Type) (S : System A) (N N' : Net A)
      (a b c d : nat) (r : Rule A)
      (Hiso : net_iso A (sys_arity S) (raw_splice A (sys_arity S) N a b r) N')
      (Hwf : well_formed A (sys_arity S) N)
      (Hap_ab : is_active_pair A (sys_arity S) N a b)
      (Hap_cd : is_active_pair A (sys_arity S) N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d) :
  is_active_pair A (sys_arity S) N' (ni_map Hiso c) (ni_map Hiso d).
Proof.
  set (Ar := sys_arity S).
  apply (net_iso_pres_active_pair A Ar (raw_splice A Ar N a b r) N' Hiso c d).
  apply (raw_splice_pres_pair A Ar N a b c d r Hwf Hap_ab Hap_cd Hdisj).
Qed.

(**************************************************************************)
(** ** Disjoint-pair commutation *)

(** [shift a b x] is the signed translation [x + (a - b)] computed in [nat]:
    it adds [a - b] when [a >= b] and subtracts [b - a] otherwise. The two
    double-splices in [step_commuting] freshen the same RHS relative to
    different base maxima, so the corresponding agents differ by a possibly
    negative shift; [shift] makes that translation total. *)
Definition shift (a b x : nat) : nat :=
  if Nat.leb b a then x + (a - b) else x - (b - a).

(** The renaming witnessing [step_commuting]. With
    [M = max_agent_id N], [M1 = max_agent_id (raw_splice N a b r1)],
    [M2 = max_agent_id (raw_splice N c d r2)] (the maxima range over the agent
    ids, so the identity block covers every agent id of the relevant net), the
    agents of
    [raw_splice (raw_splice N a b r1) c d r2] split into three id-disjoint
    blocks: the common agents of [N] (ids [<= min M M1]), the freshened
    [r1]-RHS agents (ids in [(min M M1, M1]], present only when [M1 > M]),
    and the freshened [r2]-RHS agents (ids [> M1]). The map is the identity
    on the common block, shifts the [r1]-RHS block by [M2 - M] (landing it on
    the [r1]-RHS block of the other order), and shifts the [r2]-RHS block by
    [M - M1] (landing it on the [r2]-RHS block of the other order). *)
Definition comm_map (M M1 M2 : nat) (x : nat) : nat :=
  if Nat.leb x (Nat.min M M1) then x
  else if Nat.leb x M1 then shift M2 M x
  else shift M M1 x.

(** A freshened id of [N] is strictly greater than every agent id of [N]
    (each agent id is [<= max_agent_id A N < fresh_id A N x]). *)
Lemma fresh_id_above_all (A : Type) (N : Net A) (x y : nat) :
  has_agent A N y -> fresh_id A N x > y.
Proof.
  intros Hy.
  specialize (agent_id_le_max_agent_id A N y Hy) as Hle.
  unfold fresh_id.
  lia.
Qed.

(** Filtering the freshened RHS agents of [r] (relative to [N]) by "id not in
    {[c, d]}\" keeps them all: every freshened id is above every agent id of
    [N], in particular above [c] and [d]. *)
Lemma splice_keep_keeps_fresh (A : Type) (N : Net A) (c d : nat) (r : Rule A)
      (Hc : has_agent A N c) (Hd : has_agent A N d) :
  filter (fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d))
      (map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)))
  = map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)).
Proof.
  set (P := fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d)).
  set (L := map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r))).
  assert (Hext : filter P L = filter (fun _ : nat * A => true) L).
  { apply (filter_ext_in P (fun _ : nat * A => true) L).
    intros p Hp.
    apply (proj1 (in_map_iff (fun q : nat * A => (fresh_id A N (fst q), snd q))
           (nt_agents (ru_rhs r)) p)) in Hp.
    destruct Hp as [q [Hpq Hq]].
    subst p.
    change (negb (Nat.eqb (fresh_id A N (fst q)) c) && negb (Nat.eqb (fresh_id A N (fst q)) d) = true).
    apply (proj2 (andb_true_iff _ _)); split.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb (fresh_id A N (fst q)) c) eqn:Hb.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N (fst q)) c)) in Hb.
        assert (Hgt : fresh_id A N (fst q) > c).
        { exact (fresh_id_above_all A N (fst q) c Hc). }
        rewrite <- Hb in Hgt. lia.
      + reflexivity.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb (fresh_id A N (fst q)) d) eqn:Hb.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N (fst q)) d)) in Hb.
        assert (Hgt : fresh_id A N (fst q) > d).
        { exact (fresh_id_above_all A N (fst q) d Hd). }
        rewrite <- Hb in Hgt. lia.
      + reflexivity. }
  rewrite Hext.
  apply filter_true.
Qed.

(**************************************************************************)
(** ** Confluence support lemmas *)

(** Support lemmas for the confluence development ([diamond], [confluence],
    [nf_unique]): step/iso compatibility, splice-preservation facts, the
    active-pair trichotomy, and the [step_star_iso] closure properties. *)

(* Helper: filtering a list by a predicate that keeps every occurrence of
   [p] does not change the lookup of [p]. Used by [raw_splice_pres_label]. *)
Lemma filter_lookup_kept (A : Type) (p : nat) (l : list (nat * A)) (P : (nat * A) -> bool)
      (Hkeep : forall la, P (p, la) = true) :
  agent_label_lookup A p (filter P l) = agent_label_lookup A p l.
Proof.
  induction l as [| (id, la) rest IH].
  - reflexivity.
  - destruct (Nat.eqb id p) eqn:Hb.
    + (* id = p: both lookups return Some la. *)
      apply (Nat.eqb_eq id p) in Hb. subst id.
      assert (Hfilt : filter P ((p, la) :: rest) = (p, la) :: filter P rest).
      { change ((if P (p, la) then (p, la) :: filter P rest else filter P rest)
                = (p, la) :: filter P rest).
        rewrite (Hkeep la).
        simpl.
        reflexivity. }
      rewrite Hfilt.
      assert (HL : agent_label_lookup A p ((p, la) :: filter P rest) = Some la).
      { change ((if Nat.eqb p p then Some la else agent_label_lookup A p (filter P rest))
                = Some la).
        assert (Htt : Nat.eqb p p = true). { apply (proj2 (Nat.eqb_eq p p)). reflexivity. }
        rewrite Htt. simpl. reflexivity. }
      assert (HR : agent_label_lookup A p ((p, la) :: rest) = Some la).
      { change ((if Nat.eqb p p then Some la else agent_label_lookup A p rest)
                = Some la).
        assert (Htt : Nat.eqb p p = true). { apply (proj2 (Nat.eqb_eq p p)). reflexivity. }
        rewrite Htt. simpl. reflexivity. }
      rewrite HL, HR.
      reflexivity.
    + (* id <> p: both lookups skip the head. Hb : (id =? p) = false. *)
      destruct (P (id, la)) eqn:HP.
      * (* P (id, la) = true: filter keeps (id, la); the lookup of p skips it. *)
        assert (Hfilt : filter P ((id, la) :: rest) = (id, la) :: filter P rest).
        { change ((if P (id, la) then (id, la) :: filter P rest else filter P rest)
                  = (id, la) :: filter P rest).
          rewrite HP. simpl. reflexivity. }
        rewrite Hfilt.
        assert (HL : agent_label_lookup A p ((id, la) :: filter P rest)
                   = agent_label_lookup A p (filter P rest)).
        { change ((if Nat.eqb id p then Some la else agent_label_lookup A p (filter P rest))
                  = agent_label_lookup A p (filter P rest)).
          rewrite Hb. simpl. reflexivity. }
        assert (HR : agent_label_lookup A p ((id, la) :: rest)
                   = agent_label_lookup A p rest).
        { change ((if Nat.eqb id p then Some la else agent_label_lookup A p rest)
                  = agent_label_lookup A p rest).
          rewrite Hb. simpl. reflexivity. }
        rewrite HL, HR.
        exact IH.
      * (* P (id, la) = false: filter drops (id, la). *)
        assert (Hfilt : filter P ((id, la) :: rest) = filter P rest).
        { change ((if P (id, la) then (id, la) :: filter P rest else filter P rest)
                  = filter P rest).
          rewrite HP. simpl. reflexivity. }
        rewrite Hfilt.
        assert (HR : agent_label_lookup A p ((id, la) :: rest)
                   = agent_label_lookup A p rest).
        { change ((if Nat.eqb id p then Some la else agent_label_lookup A p rest)
                  = agent_label_lookup A p rest).
          rewrite Hb. simpl. reflexivity. }
        rewrite HR.
        exact IH.
Qed.

(** [raw_splice] preserves the label of any agent other than the fired pair:
    if [p] is an agent of [N] with [p <> a] and [p <> b], its label in
    [raw_splice N a b r] is the same as in [N] (the surviving agent is kept
    verbatim, and the freshened RHS ids are disjoint from [N]'s). *)
Lemma raw_splice_pres_label (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) (r : Rule A) (p : nat)
      (Hpna : p <> a) (Hpnb : p <> b) (Hp : has_agent A N p) :
  agent_label A (raw_splice A Ar N a b r) p = agent_label A N p.
Proof.
  unfold agent_label, raw_splice, splice_agents.
  set (P := fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b)).
  set (fresh := fun q : nat * A => (fresh_id A N (fst q), snd q)).
  change (agent_label_lookup A p (filter P (nt_agents N) ++ map fresh (nt_agents (ru_rhs r)))
          = agent_label_lookup A p (nt_agents N)).
  rewrite (agent_label_lookup_app A p (filter P (nt_agents N)) (map fresh (nt_agents (ru_rhs r)))).
  (* The filtered lookup equals the N lookup (P keeps every occurrence of p). *)
  assert (Hkeep : forall la, P (p, la) = true).
  { intros la.
    change (negb (Nat.eqb p a) && negb (Nat.eqb p b) = true).
    apply (proj2 (andb_true_iff _ _)); split.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb p a) eqn:Hb.
      + apply (proj1 (Nat.eqb_eq p a)) in Hb.
        exfalso. apply Hpna. exact Hb.
      + reflexivity.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb p b) eqn:Hb.
      + apply (proj1 (Nat.eqb_eq p b)) in Hb.
        exfalso. apply Hpnb. exact Hb.
      + reflexivity. }
  assert (Hfilt : agent_label_lookup A p (filter P (nt_agents N)) = agent_label_lookup A p (nt_agents N)).
  { exact (filter_lookup_kept A p (nt_agents N) P Hkeep). }
  (* The N lookup is Some (p is an agent of N), so the match takes the Some
     branch and the result is the N lookup itself. *)
  destruct (agent_label_lookup A p (nt_agents N)) as [la|] eqn:Hn.
  - rewrite Hfilt.
    simpl.
    reflexivity.
  - exfalso.
    apply (proj1 (has_agent_In A N p)) in Hp.
    apply (agent_label_In_map A p (nt_agents N)) in Hp.
    change (agent_label_lookup A p (nt_agents N) <> None) in Hp.
    apply Hp.
    exact Hn.
Qed.

(** The agent population of [raw_splice N a b r] is, up to permutation, the
    agents of [N] other than [a] and [b] followed by the freshened agents of
    the RHS of [r]: the fired pair's agents are removed and replaced by the
    (freshened) RHS agents, every other agent is preserved. *)
Lemma raw_splice_pres_agent (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) (r : Rule A) :
  Permutation (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)
                ++ map (fun p : nat * A => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)))
          (nt_agents (raw_splice A Ar N a b r)).
Proof.
  unfold raw_splice, splice_agents.
  apply Permutation_refl.
Qed.

(** Two active pairs in a well-formed net are either the same pair (in either
    orientation) or fully disjoint (sharing no agent). This trichotomy is the
    case split used by the confluence proof. *)
Lemma active_pairs_trichotomy (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a b c d : nat)
      (Hab : is_active_pair A Ar N a b)
      (Hcd : is_active_pair A Ar N c d) :
  (a = c /\ b = d) \/ (a = d /\ b = c) \/ (a <> c /\ a <> d /\ b <> c /\ b <> d).
Proof.
  destruct (classic (a = c)) as [Hac|Hac].
  - (* a = c: then b = d by pair_disjoint. *)
    left. split; [exact Hac | ].
    apply (pair_disjoint A Ar N H a b c d Hab Hcd). exact Hac.
  - (* a <> c *)
    destruct (classic (a = d)) as [Had|Had].
    + (* a = d: then b = c by pair_disjoint (second pair swapped). *)
      right. left. split; [exact Had | ].
      apply (pair_disjoint A Ar N H a b d c Hab (is_active_pair_sym A Ar N c d Hcd)). exact Had.
    + (* a <> c and a <> d: the pairs are distinct in both orientations, hence
         fully disjoint. *)
      right. right.
      apply (pair_disjoint_full A Ar N H a b c d Hab Hcd).
      { intro Hsame.
        destruct Hsame as [H1|H1].
        - destruct H1 as [Hac' Hbd]. apply Hac. exact Hac'.
        - destruct H1 as [Had' Hbc]. apply Had. exact Had'. }
Qed.

(** [step_star] preserves well-formedness forward: a star sequence from a
    well-formed net ends in a well-formed net. *)
Lemma step_star_pres_wf (A : Type) (S : System A) (N M : Net A)
      (Hstar : step_star A S N M) (Hwf : well_formed A (sys_arity S) N) :
  well_formed A (sys_arity S) M.
Proof.
  set (Ar := sys_arity S).
  induction Hstar as [N | N N' M Hstep Hstar IH].
  - exact Hwf.
  - exact (IH (step_pres_wf A S N N' Hstep)).
Qed.

(** [step_star_iso] carries well-formedness from source to target: if [N2] is
    reachable from [N1] up to renaming and [N1] is well-formed, so is [N2]. *)
Lemma star_iso_source (A : Type) (S : System A) (N1 N2 : Net A)
      (H : step_star_iso A S N1 N2) (Hwf : well_formed A (sys_arity S) N1) :
  well_formed A (sys_arity S) N2.
Proof.
  set (Ar := sys_arity S).
  destruct H as [M [Hstar Hiso]].
  assert (HwfM : well_formed A Ar M).
  { exact (step_star_pres_wf A S N1 M Hstar Hwf). }
  exact (net_iso_pres_wf A Ar M N2 Hiso HwfM).
Qed.

(** A single step is a [step_star_iso] (witness the target, reflexive iso). *)
Lemma atmost1_to_star_iso (A : Type) (S : System A) (N M : Net A)
      (H : step A S N M) :
  step_star_iso A S N M.
Proof.
  set (Ar := sys_arity S).
  refine (existT _ M _).
  constructor.
  - exact (step_star_step A S N M H).
  - exact (net_iso_reflexive A Ar M (step_pres_wf A S N M H)).
Qed.

(** A [step_star] sequence is a [step_star_iso] (witness the target, reflexive
    iso). The source must be well-formed so the target is, for the reflexive
    iso. *)
Lemma star_to_star_iso (A : Type) (S : System A) (N M : Net A)
      (Hstar : step_star A S N M) (Hwf : well_formed A (sys_arity S) N) :
  step_star_iso A S N M.
Proof.
  set (Ar := sys_arity S).
  refine (existT _ M _).
  constructor.
  - exact Hstar.
  - exact (net_iso_reflexive A Ar M (step_star_pres_wf A S N M Hstar Hwf)).
Qed.

(** A [net_iso] is a [step_star_iso] (witness the source, reflexive star). *)
Lemma iso_to_star_iso (A : Type) (S : System A) (N M : Net A)
      (Hiso : net_iso A (sys_arity S) N M) :
  step_star_iso A S N M.
Proof.
  set (Ar := sys_arity S).
  refine (existT _ N _).
  constructor.
  - exact (step_star_refl A S N).
  - exact Hiso.
Qed.

(** A star sequence starting from a normal form is trivial: its endpoint is
    isomorphic to the start. The [step_star_cons] case contradicts the
    normal-form hypothesis via [nf_no_step]. The source must be well-formed for
    the reflexive iso in the base case. *)
Lemma star_from_nf_is_refl (A : Type) (S : System A) (N M : Net A)
      (Hnf : is_normal_form A (sys_arity S) N)
      (Hstar : step_star A S N M)
      (Hwf : well_formed A (sys_arity S) N) :
  net_iso A (sys_arity S) N M.
Proof.
  set (Ar := sys_arity S).
  induction Hstar as [N | N N' M Hstep Hstar IH].
  - exact (net_iso_reflexive A Ar N Hwf).
  - exfalso.
    exact (nf_no_step A S N N' Hnf Hstep).
Qed.

(**************************************************************************)
(** ** Disjoint-pair commutation: the isomorphism witness *)

(** Reducing two DISJOINT active pairs commutes up to renaming: the two
    double-splices [raw_splice (raw_splice N a b r1) c d r2] and
    [raw_splice (raw_splice N c d r2) a b r1] are isomorphic. This Section
    builds that isomorphism as a [net_iso] record, witnessing
    [step_commuting].

    The agents of the first double-splice split into three id-disjoint blocks:
    the COMMON agents of [N] (those other than [a, b, c, d]), the freshened
    [r1]-RHS agents, and the freshened [r2]-RHS agents. The second
    double-splice has the same three blocks, with the [r1]- and [r2]-RHS
    blocks freshened relative to different base maxima. [comm_map] is the
    identity on the common block and a (possibly negative) shift on each RHS
    block, landing it on the corresponding block of the other order. The
    links follow by the endpoint-rewiring facts. *)

Section Commutation.
  Variable (A : Type) (Ar : A -> nat) (N : Net A) (a b c d : nat) (r1 r2 : Rule A).
  Hypothesis Hwf : well_formed A Ar N.
  Hypothesis Hap_ab : is_active_pair A Ar N a b.
  Hypothesis Hap_cd : is_active_pair A Ar N c d.
  Hypothesis Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d.

  (* The two rules are valid in the usual sense: their RHS is well-formed and
     their declared interface ([ru_conn]) is a valid unified interface
     ([conn_valid] — it covers every boundary position and every RHS free port
     exactly once). The orientation premises pin each fired agent to its role
     in the rule's LHS (as [step_intro] does). Together they ensure that every
     kept link endpoint on [a b c d] is in the rewiring range, and that every
     freshened endpoint id is an agent id of the corresponding RHS. *)
  Hypothesis Hr1 : well_formed A Ar (ru_rhs r1).
  Hypothesis Hr2 : well_formed A Ar (ru_rhs r2).
  Hypothesis Hc1 : conn_valid A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1).
  Hypothesis Hc2 : conn_valid A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2).
  Hypothesis Hol1 : agent_label A N a = Some (fst (ru_lhs r1)).
  Hypothesis Hol2 : agent_label A N b = Some (snd (ru_lhs r1)).
  Hypothesis Hol3 : agent_label A N c = Some (fst (ru_lhs r2)).
  Hypothesis Hol4 : agent_label A N d = Some (snd (ru_lhs r2)).

  (* The four agents of the two pairs are present in [N], and each pair is
     joined by its main–main link. *)
  Local Lemma Ha : has_agent A N a.
  Proof. exact (proj1 (proj2 Hap_ab)). Qed.
  Local Lemma Hb : has_agent A N b.
  Proof. exact (proj1 (proj2 (proj2 Hap_ab))). Qed.
  Local Lemma Hc : has_agent A N c.
  Proof. exact (proj1 (proj2 Hap_cd)). Qed.
  Local Lemma Hd : has_agent A N d.
  Proof. exact (proj1 (proj2 (proj2 Hap_cd))). Qed.
  Local Lemma Hlink_ab : has_link A N (a, 0) (b, 0).
  Proof. exact (proj2 (proj2 (proj2 Hap_ab))). Qed.
  Local Lemma Hlink_cd : has_link A N (c, 0) (d, 0).
  Proof. exact (proj2 (proj2 (proj2 Hap_cd))). Qed.

  (* The single and double splices, and their base maxima. *)
  Definition sc_N1  := raw_splice A Ar N a b r1.
  Definition sc_N2  := raw_splice A Ar N c d r2.
  Definition sc_N12 := raw_splice A Ar sc_N1 c d r2.
  Definition sc_N21 := raw_splice A Ar sc_N2 a b r1.
  (* The base maxima range over the agent ids: the identity block of
     [comm_map] must cover every agent id of the relevant net. *)
  Local Definition sc_M  := max_agent_id A N.
  Local Definition sc_M1 := max_agent_id A sc_N1.
  Local Definition sc_M2 := max_agent_id A sc_N2.

  (* [sc_rem2 x y p] is [true] when the agent id of [p] is neither [x] nor [y]. *)
  Local Definition sc_rem2 (x y : nat) (p : nat * A) : bool :=
    negb (Nat.eqb (fst p) x) && negb (Nat.eqb (fst p) y).

  (* The three agent blocks of the double-splices. [sc_C] is the common block
     (present, identically, in both orders); [sc_F1]/[sc_F2] are the [r1]/[r2]
     RHS freshened relative to [N]; [sc_F1p]/[sc_F2p] are the [r1]/[r2] RHS
     freshened relative to [sc_N2]/[sc_N1] (the other order's base). *)
  Local Definition sc_C   := filter (sc_rem2 a b) (filter (sc_rem2 c d) (nt_agents N)).
  Local Definition sc_F1  := map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r1)).
  Local Definition sc_F2  := map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r2)).
  Local Definition sc_F1p := map (fun p => (fresh_id A sc_N2 (fst p), snd p)) (nt_agents (ru_rhs r1)).
  Local Definition sc_F2p := map (fun p => (fresh_id A sc_N1 (fst p), snd p)) (nt_agents (ru_rhs r2)).

  (* [Nat.min sc_M sc_M1] is bounded by each argument. *)
  Local Lemma sc_min_le_l : Nat.min sc_M sc_M1 <= sc_M.
  Proof.
    destruct (Nat.leb sc_M sc_M1) eqn:Hb.
    - apply (proj1 (Nat.leb_le sc_M sc_M1)) in Hb.
      rewrite (Nat.min_l sc_M sc_M1 Hb). lia.
    - assert (Hnot : ~ sc_M <= sc_M1).
      { intro Hle. apply (proj2 (Nat.leb_le sc_M sc_M1)) in Hle.
        rewrite Hle in Hb. discriminate Hb. }
      assert (Hle : sc_M1 <= sc_M). { lia. }
      rewrite (Nat.min_r sc_M sc_M1 Hle). lia.
  Qed.

  Local Lemma sc_min_le_r : Nat.min sc_M sc_M1 <= sc_M1.
  Proof.
    destruct (Nat.leb sc_M sc_M1) eqn:Hb.
    - apply (proj1 (Nat.leb_le sc_M sc_M1)) in Hb.
      rewrite (Nat.min_l sc_M sc_M1 Hb). lia.
    - assert (Hnot : ~ sc_M <= sc_M1).
      { intro Hle. apply (proj2 (Nat.leb_le sc_M sc_M1)) in Hle.
        rewrite Hle in Hb. discriminate Hb. }
      assert (Hle : sc_M1 <= sc_M). { lia. }
      rewrite (Nat.min_r sc_M sc_M1 Hle). lia.
  Qed.

  (* --- [comm_map] pointwise behaviour on the three blocks --- *)

  Local Lemma cm_id (x : nat) : x <= Nat.min sc_M sc_M1 -> comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    intros Hx. unfold comm_map.
    assert (Hb : Nat.leb x (Nat.min sc_M sc_M1) = true).
    { apply (proj2 (Nat.leb_le x (Nat.min sc_M sc_M1))). exact Hx. }
    rewrite Hb. reflexivity.
  Qed.

  Local Lemma cm_r1 (x : nat) : sc_M < x -> x <= sc_M1 -> comm_map sc_M sc_M1 sc_M2 x = shift sc_M2 sc_M x.
  Proof.
    intros Hlo Hhi. unfold comm_map.
    assert (Hb1 : Nat.leb x (Nat.min sc_M sc_M1) = false).
    { destruct (Nat.leb x (Nat.min sc_M sc_M1)) eqn:Hd.
      - exfalso.
        apply (proj1 (Nat.leb_le x (Nat.min sc_M sc_M1))) in Hd.
        assert (Hmn : Nat.min sc_M sc_M1 <= sc_M). { exact sc_min_le_l. }
        lia.
      - reflexivity. }
    rewrite Hb1.
    assert (Hb2 : Nat.leb x sc_M1 = true).
    { apply (proj2 (Nat.leb_le x sc_M1)). exact Hhi. }
    rewrite Hb2. reflexivity.
  Qed.

  Local Lemma cm_r2 (x : nat) : x > sc_M1 -> comm_map sc_M sc_M1 sc_M2 x = shift sc_M sc_M1 x.
  Proof.
    intros Hx. unfold comm_map.
    assert (Hb1 : Nat.leb x (Nat.min sc_M sc_M1) = false).
    { destruct (Nat.leb x (Nat.min sc_M sc_M1)) eqn:Hd.
      - exfalso.
        apply (proj1 (Nat.leb_le x (Nat.min sc_M sc_M1))) in Hd.
        assert (Hmn : Nat.min sc_M sc_M1 <= sc_M1). { exact sc_min_le_r. }
        lia.
      - reflexivity. }
    rewrite Hb1.
    assert (Hb2 : Nat.leb x sc_M1 = false).
    { destruct (Nat.leb x sc_M1) eqn:Hd.
      - exfalso.
        apply (proj1 (Nat.leb_le x sc_M1)) in Hd.
        lia.
      - reflexivity. }
    rewrite Hb2. reflexivity.
  Qed.

  (* The shifts land the RHS blocks exactly on the other order's RHS blocks. *)
  Local Lemma shift_r1 (u : nat) : shift sc_M2 sc_M (u + sc_M + 1) = u + sc_M2 + 1.
  Proof.
    unfold shift. destruct (Nat.leb sc_M sc_M2) eqn:Hb.
    - apply (proj1 (Nat.leb_le sc_M sc_M2)) in Hb. lia.
    - assert (Hnot : ~ sc_M <= sc_M2).
      { intro Hle. apply (proj2 (Nat.leb_le sc_M sc_M2)) in Hle.
        rewrite Hle in Hb. discriminate Hb. }
      lia.
  Qed.

  Local Lemma shift_r2 (v : nat) : shift sc_M sc_M1 (v + sc_M1 + 1) = v + sc_M + 1.
  Proof.
    unfold shift. destruct (Nat.leb sc_M1 sc_M) eqn:Hb.
    - apply (proj1 (Nat.leb_le sc_M1 sc_M)) in Hb. lia.
    - assert (Hnot : ~ sc_M1 <= sc_M).
      { intro Hle. apply (proj2 (Nat.leb_le sc_M1 sc_M)) in Hle.
        rewrite Hle in Hb. discriminate Hb. }
      lia.
  Qed.

  (* --- Filter fusion and commutation (for the common-agent block) --- *)

  Local Lemma filter_fusion (P Q : (nat * A) -> bool) (l : list (nat * A)) :
    filter P (filter Q l) = filter (fun x => P x && Q x) l.
  Proof.
    induction l as [|h t IH].
    - reflexivity.
    - cbn [filter].
      destruct (Q h) eqn:Hq; destruct (P h) eqn:Hp; cbn [filter].
      + rewrite Hp. cbn [filter]. rewrite IH. reflexivity.
      + rewrite Hp. cbn [filter]. rewrite IH. reflexivity.
      + rewrite IH. reflexivity.
      + rewrite IH. reflexivity.
  Qed.

  Local Lemma filter_comm (P Q : (nat * A) -> bool) (l : list (nat * A)) :
    filter P (filter Q l) = filter Q (filter P l).
  Proof.
    rewrite (filter_fusion P Q l), (filter_fusion Q P l).
    apply (filter_ext_in (fun x => P x && Q x) (fun x => Q x && P x) l).
    intros x Hx.
    change ((P x && Q x) = (Q x && P x)).
    destruct (P x) eqn:Hp; destruct (Q x) eqn:Hq; simpl; reflexivity.
  Qed.

  (* --- Structural decomposition of the double-splices' agent lists --- *)

  Local Lemma sc_agents_N1 : nt_agents sc_N1 = filter (sc_rem2 a b) (nt_agents N) ++ sc_F1.
  Proof.
    unfold sc_N1, raw_splice, splice_agents, sc_F1, sc_rem2. reflexivity.
  Qed.

  Local Lemma sc_agents_N2 : nt_agents sc_N2 = filter (sc_rem2 c d) (nt_agents N) ++ sc_F2.
  Proof.
    unfold sc_N2, raw_splice, splice_agents, sc_F2, sc_rem2. reflexivity.
  Qed.

  (* The freshened RHS blocks survive the "remove the other pair" filter. *)
  Local Lemma sc_keep_fresh_cd : filter (sc_rem2 c d) sc_F1 = sc_F1.
  Proof.
    change (filter (fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d)) sc_F1 = sc_F1).
    exact (splice_keep_keeps_fresh A N c d r1 Hc Hd).
  Qed.

  Local Lemma sc_keep_fresh_ab : filter (sc_rem2 a b) sc_F2 = sc_F2.
  Proof.
    change (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) sc_F2 = sc_F2).
    exact (splice_keep_keeps_fresh A N a b r2 Ha Hb).
  Qed.

  Local Lemma sc_agents_N12 : nt_agents sc_N12 = (sc_C ++ sc_F1) ++ sc_F2p.
  Proof.
    assert (HL : nt_agents sc_N12 = (filter (sc_rem2 c d) (filter (sc_rem2 a b) (nt_agents N)) ++ sc_F1) ++ sc_F2p).
    { unfold sc_N12, raw_splice, splice_agents.
      change (filter (sc_rem2 c d) (nt_agents sc_N1) ++ sc_F2p
              = (filter (sc_rem2 c d) (filter (sc_rem2 a b) (nt_agents N)) ++ sc_F1) ++ sc_F2p).
      rewrite sc_agents_N1.
      rewrite (filter_app (sc_rem2 c d) (filter (sc_rem2 a b) (nt_agents N)) sc_F1).
      rewrite sc_keep_fresh_cd.
      reflexivity. }
    assert (HR : (sc_C ++ sc_F1) ++ sc_F2p = (filter (sc_rem2 c d) (filter (sc_rem2 a b) (nt_agents N)) ++ sc_F1) ++ sc_F2p).
    { unfold sc_C.
      rewrite (filter_comm (sc_rem2 a b) (sc_rem2 c d) (nt_agents N)).
      reflexivity. }
    rewrite HL, HR. reflexivity.
  Qed.

  Local Lemma sc_agents_N21 : nt_agents sc_N21 = (sc_C ++ sc_F2) ++ sc_F1p.
  Proof.
    assert (HL : nt_agents sc_N21 = (filter (sc_rem2 a b) (filter (sc_rem2 c d) (nt_agents N)) ++ sc_F2) ++ sc_F1p).
    { unfold sc_N21, raw_splice, splice_agents.
      change (filter (sc_rem2 a b) (nt_agents sc_N2) ++ sc_F1p
              = (filter (sc_rem2 a b) (filter (sc_rem2 c d) (nt_agents N)) ++ sc_F2) ++ sc_F1p).
      rewrite sc_agents_N2.
      rewrite (filter_app (sc_rem2 a b) (filter (sc_rem2 c d) (nt_agents N)) sc_F2).
      rewrite sc_keep_fresh_ab.
      reflexivity. }
    assert (HR : (sc_C ++ sc_F2) ++ sc_F1p = (filter (sc_rem2 a b) (filter (sc_rem2 c d) (nt_agents N)) ++ sc_F2) ++ sc_F1p).
    { unfold sc_C. reflexivity. }
    rewrite HL, HR. reflexivity.
  Qed.

  (* --- The renaming applied to an agent pair, and map helpers --- *)

  (* Shift the id by [comm_map], keep the label. *)
  Local Definition cm_pair (p : nat * A) : nat * A :=
    (comm_map sc_M sc_M1 sc_M2 (fst p), snd p).

  (* [x <= u] and [x <= v] imply [x <= min u v]. *)
  Local Lemma nat_le_min (x u v : nat) : x <= u -> x <= v -> x <= Nat.min u v.
  Proof.
    intros Hxu Hxv.
    destruct (Nat.leb u v) eqn:Huv.
    - apply (proj1 (Nat.leb_le u v)) in Huv.
      rewrite (Nat.min_l u v Huv). exact Hxu.
    - assert (Hnot : ~ u <= v).
      { intro H. apply (proj2 (Nat.leb_le u v)) in H. rewrite H in Huv. discriminate. }
      assert (Hle : v <= u). { lia. }
      rewrite (Nat.min_r u v Hle). exact Hxv.
  Qed.

  (* Pointwise equality on the elements of [l] implies equality of the maps. *)
  Local Lemma map_ptw (f g : nat * A -> nat * A) (l : list (nat * A)) :
    (forall x, In x l -> f x = g x) -> map f l = map g l.
  Proof.
    induction l as [|h t IH]; intros Hpt; simpl.
    - reflexivity.
    - assert (Hh : f h = g h). { exact (Hpt h (in_eq h t)). }
      rewrite Hh.
      assert (Ht : forall x, In x t -> f x = g x).
      { intros x Hx. exact (Hpt x (in_cons h x t Hx)). }
      rewrite (IH Ht). reflexivity.
  Qed.

  (* A freshened id of [N] (relative to the [r1] RHS) is an agent of [sc_N1],
     hence bounded by [sc_M1]. *)
  Local Lemma sc_M1_ge_fresh1 (q : nat * A) (Hq : In q (nt_agents (ru_rhs r1))) :
    fresh_id A N (fst q) <= sc_M1.
  Proof.
    assert (Hag : In (fresh_id A N (fst q), snd q) (nt_agents sc_N1)).
    { unfold sc_N1, raw_splice, splice_agents.
      apply in_or_app. right.
      apply (proj2 (in_map_iff (fun p : nat * A => (fresh_id A N (fst p), snd p))
             (nt_agents (ru_rhs r1)) (fresh_id A N (fst q), snd q))).
      exists q. split.
      - reflexivity.
      - exact Hq. }
    apply (agent_id_le_max_agent_id A sc_N1 (fresh_id A N (fst q))).
    apply (proj2 (has_agent_In A sc_N1 (fresh_id A N (fst q)))).
    exact (In_map fst (nt_agents sc_N1) (fresh_id A N (fst q), snd q) Hag).
  Qed.

  (* --- [cm_pair] acts as the identity on the common block --- *)

  Local Lemma sc_map_C : map cm_pair sc_C = sc_C.
  Proof.
    assert (Hpt : forall p, In p sc_C -> cm_pair p = p).
    { intros p Hp.
      destruct p as [pid plbl].
      unfold cm_pair.
      f_equal.
      apply cm_id.
      apply nat_le_min.
      - apply (proj1 (filter_In (sc_rem2 a b) (pid, plbl) (filter (sc_rem2 c d) (nt_agents N)))) in Hp.
        destruct Hp as [Hp _].
        apply (proj1 (filter_In (sc_rem2 c d) (pid, plbl) (nt_agents N))) in Hp.
        destruct Hp as [Hp _].
        apply (agent_id_le_max_agent_id A N pid).
        apply (proj2 (has_agent_In A N pid)).
        exact (In_map fst (nt_agents N) (pid, plbl) Hp).
      - apply (proj1 (filter_In (sc_rem2 a b) (pid, plbl) (filter (sc_rem2 c d) (nt_agents N)))) in Hp.
        destruct Hp as [Hp Hab].
        apply (proj1 (filter_In (sc_rem2 c d) (pid, plbl) (nt_agents N))) in Hp.
        destruct Hp as [Hp _].
        assert (Hp_ab : In (pid, plbl) (filter (sc_rem2 a b) (nt_agents N))).
        { apply (proj2 (filter_In (sc_rem2 a b) (pid, plbl) (nt_agents N))). split.
          - exact Hp.
          - exact Hab. }
        assert (Hp_N1 : In (pid, plbl) (nt_agents sc_N1)).
        { unfold sc_N1, raw_splice, splice_agents.
          apply in_or_app. left. exact Hp_ab. }
        apply (agent_id_le_max_agent_id A sc_N1 pid).
        apply (proj2 (has_agent_In A sc_N1 pid)).
        exact (In_map fst (nt_agents sc_N1) (pid, plbl) Hp_N1). }
    assert (H1 : map cm_pair sc_C = map (fun p : nat * A => p) sc_C).
    { exact (map_ptw cm_pair (fun p : nat * A => p) sc_C Hpt). }
    rewrite H1.
    apply map_id.
  Qed.

  (* --- [cm_pair] lands the [r1]-RHS block on the other order's [r1]-RHS block --- *)

  Local Lemma sc_map_F1 : map cm_pair sc_F1 = sc_F1p.
  Proof.
    unfold sc_F1, sc_F1p.
    rewrite (map_map (fun q : nat * A => (fresh_id A N (fst q), snd q)) cm_pair (nt_agents (ru_rhs r1))).
    apply (map_ptw (fun q : nat * A => cm_pair (fresh_id A N (fst q), snd q))
                   (fun q : nat * A => (fresh_id A sc_N2 (fst q), snd q))
                   (nt_agents (ru_rhs r1))).
    intros q Hq.
    unfold cm_pair.
    simpl.
    f_equal.
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst q)) = shift sc_M2 sc_M (fresh_id A N (fst q))).
    { apply cm_r1.
      - unfold fresh_id, sc_M. lia.
      - exact (sc_M1_ge_fresh1 q Hq). }
    rewrite Hcm.
    change (shift sc_M2 sc_M (sc_M + 1 + fst q) = sc_M2 + 1 + fst q).
    assert (Harg : sc_M + 1 + fst q = fst q + sc_M + 1). { lia. }
    rewrite Harg.
    rewrite (shift_r1 (fst q)).
    lia.
  Qed.

  (* --- [cm_pair] lands the [r2]-RHS block on the other order's [r2]-RHS block --- *)

  Local Lemma sc_map_F2p : map cm_pair sc_F2p = sc_F2.
  Proof.
    unfold sc_F2p, sc_F2.
    rewrite (map_map (fun q : nat * A => (fresh_id A sc_N1 (fst q), snd q)) cm_pair (nt_agents (ru_rhs r2))).
    apply (map_ptw (fun q : nat * A => cm_pair (fresh_id A sc_N1 (fst q), snd q))
                   (fun q : nat * A => (fresh_id A N (fst q), snd q))
                   (nt_agents (ru_rhs r2))).
    intros q Hq.
    unfold cm_pair.
    simpl.
    f_equal.
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 (fst q)) = shift sc_M sc_M1 (fresh_id A sc_N1 (fst q))).
    { apply cm_r2.
      - unfold fresh_id, sc_M1. lia. }
    rewrite Hcm.
    change (shift sc_M sc_M1 (sc_M1 + 1 + fst q) = sc_M + 1 + fst q).
    assert (Harg : sc_M1 + 1 + fst q = fst q + sc_M1 + 1). { lia. }
    rewrite Harg.
    rewrite (shift_r2 (fst q)).
    lia.
  Qed.

  (* --- Swapping the two RHS blocks (the common block stays put) --- *)

  Local Lemma sc_perm_blocks : Permutation ((sc_C ++ sc_F1p) ++ sc_F2) ((sc_C ++ sc_F2) ++ sc_F1p).
  Proof.
    rewrite <- app_assoc.
    rewrite <- app_assoc.
    apply Permutation_app_head.
    apply Permutation_app_comm.
  Qed.

  (* --- The [ni_agents] field: the renamed agents of [sc_N12] permute [sc_N21] --- *)

  Local Lemma sc_ni_agents : Permutation (map cm_pair (nt_agents sc_N12)) (nt_agents sc_N21).
  Proof.
    rewrite sc_agents_N12, sc_agents_N21.
    rewrite (map_app cm_pair (sc_C ++ sc_F1) sc_F2p).
    rewrite (map_app cm_pair sc_C sc_F1).
    rewrite sc_map_C, sc_map_F1, sc_map_F2p.
    exact sc_perm_blocks.
  Qed.

  (* --- [ni_inj]: [comm_map] is injective on the agents of [sc_N12] --- *)

  (* The three blocks of [sc_N12]'s agents, by id. *)
  Local Definition ids_C   := map fst sc_C.
  Local Definition ids_F1  := map fst sc_F1.
  Local Definition ids_F2p := map fst sc_F2p.

  (* [x] in the [r1]-RHS id block means [x = fresh_id A N (fst p)] for some [p]
     in the [r1] RHS (two-level [in_map_iff] through [sc_F1]). *)
  Local Lemma in_ids_F1 (x : nat) (Hx : In x ids_F1) :
    exists p, In p (nt_agents (ru_rhs r1)) /\ x = fresh_id A N (fst p).
  Proof.
    unfold ids_F1 in Hx.
    apply (proj1 (in_map_iff fst sc_F1 x)) in Hx.
    destruct Hx as [q [Hqx Hq]].
    unfold sc_F1 in Hq.
    apply (proj1 (in_map_iff (fun p : nat * A => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r1)) q)) in Hq.
    destruct Hq as [p [Hqp Hp]].
    exists p.
    split.
    - exact Hp.
    - subst q.
      simpl in Hqx.
      symmetry.
      exact Hqx.
  Qed.

  (* Same for the [r2]-RHS id block, relative to [sc_N1]. *)
  Local Lemma in_ids_F2p (x : nat) (Hx : In x ids_F2p) :
    exists p, In p (nt_agents (ru_rhs r2)) /\ x = fresh_id A sc_N1 (fst p).
  Proof.
    unfold ids_F2p in Hx.
    apply (proj1 (in_map_iff fst sc_F2p x)) in Hx.
    destruct Hx as [q [Hqx Hq]].
    unfold sc_F2p in Hq.
    apply (proj1 (in_map_iff (fun p : nat * A => (fresh_id A sc_N1 (fst p), snd p)) (nt_agents (ru_rhs r2)) q)) in Hq.
    destruct Hq as [p [Hqp Hp]].
    exists p.
    split.
    - exact Hp.
    - subst q.
      simpl in Hqx.
      symmetry.
      exact Hqx.
  Qed.

  (* [x] in the common block: [comm_map] fixes it. *)
  Local Lemma blkC (x : nat) : In x ids_C -> comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    intros Hx.
    unfold ids_C in Hx.
    apply (proj1 (in_map_iff fst sc_C x)) in Hx.
    destruct Hx as [p [Hpx Hp]].
    subst x.
    apply cm_id.
    apply nat_le_min.
    - apply (proj1 (filter_In (sc_rem2 a b) p (filter (sc_rem2 c d) (nt_agents N)))) in Hp.
      destruct Hp as [Hp _].
      apply (proj1 (filter_In (sc_rem2 c d) p (nt_agents N))) in Hp.
      destruct Hp as [Hp _].
      apply (agent_id_le_max_agent_id A N (fst p)).
      apply (proj2 (has_agent_In A N (fst p))).
      exact (In_map fst (nt_agents N) p Hp).
    - apply (proj1 (filter_In (sc_rem2 a b) p (filter (sc_rem2 c d) (nt_agents N)))) in Hp.
      destruct Hp as [Hp Hab].
      apply (proj1 (filter_In (sc_rem2 c d) p (nt_agents N))) in Hp.
      destruct Hp as [Hp _].
      assert (Hp_ab : In p (filter (sc_rem2 a b) (nt_agents N))).
      { apply (proj2 (filter_In (sc_rem2 a b) p (nt_agents N))). split.
        - exact Hp.
        - exact Hab. }
      assert (Hp_N1 : In p (nt_agents sc_N1)).
      { unfold sc_N1, raw_splice, splice_agents.
        apply in_or_app. left. exact Hp_ab. }
      apply (agent_id_le_max_agent_id A sc_N1 (fst p)).
      apply (proj2 (has_agent_In A sc_N1 (fst p))).
      exact (In_map fst (nt_agents sc_N1) p Hp_N1).
  Qed.

  (* [x] in the [r1]-RHS block: [comm_map] shifts it by [sc_M2 - sc_M]. *)
  Local Lemma blkF1 (x : nat) : In x ids_F1 -> comm_map sc_M sc_M1 sc_M2 x = shift sc_M2 sc_M x.
  Proof.
    intros Hx.
    destruct (in_ids_F1 x Hx) as [p [Hp Hxp]].
    subst x.
    apply cm_r1.
    - unfold fresh_id, sc_M. lia.
    - exact (sc_M1_ge_fresh1 p Hp).
  Qed.

  (* [x] in the [r2]-RHS block: [comm_map] shifts it by [sc_M - sc_M1]. *)
  Local Lemma blkF2p (x : nat) : In x ids_F2p -> comm_map sc_M sc_M1 sc_M2 x = shift sc_M sc_M1 x.
  Proof.
    intros Hx.
    destruct (in_ids_F2p x Hx) as [p [Hp Hxp]].
    subst x.
    apply cm_r2.
    - unfold fresh_id, sc_M1. lia.
  Qed.

  (* The common block's ids are bounded by [sc_M2] (it is a subset of [sc_N2]). *)
  Local Lemma C_le_M2 (x : nat) : In x ids_C -> x <= sc_M2.
  Proof.
    intros Hx.
    unfold ids_C in Hx.
    apply (proj1 (in_map_iff fst sc_C x)) in Hx.
    destruct Hx as [p [Hpx Hp]].
    subst x.
    assert (Hp_N2 : In p (nt_agents sc_N2)).
    { unfold sc_N2, raw_splice, splice_agents.
      apply in_or_app. left.
      apply (proj2 (filter_In (sc_rem2 c d) p (nt_agents N))). split.
      - apply (proj1 (filter_In (sc_rem2 a b) p (filter (sc_rem2 c d) (nt_agents N)))) in Hp.
        destruct Hp as [Hp _].
        apply (proj1 (filter_In (sc_rem2 c d) p (nt_agents N))) in Hp.
        destruct Hp as [Hp _].
        exact Hp.
      - apply (proj1 (filter_In (sc_rem2 a b) p (filter (sc_rem2 c d) (nt_agents N)))) in Hp.
        destruct Hp as [Hp _].
        apply (proj1 (filter_In (sc_rem2 c d) p (nt_agents N))) in Hp.
        destruct Hp as [_ Hcd].
        exact Hcd. }
    apply (agent_id_le_max_agent_id A sc_N2 (fst p)).
    apply (proj2 (has_agent_In A sc_N2 (fst p))).
    exact (In_map fst (nt_agents sc_N2) p Hp_N2).
  Qed.

  (* Image bounds: the three blocks land in pairwise disjoint id ranges. *)
  Local Lemma img_C (x : nat) : In x ids_C -> comm_map sc_M sc_M1 sc_M2 x <= sc_M2.
  Proof.
    intros Hx. rewrite (blkC x Hx). exact (C_le_M2 x Hx).
  Qed.

  Local Lemma img_F1 (x : nat) : In x ids_F1 -> comm_map sc_M sc_M1 sc_M2 x > sc_M2.
  Proof.
    intros Hx.
    destruct (in_ids_F1 x Hx) as [p [Hp Hxp]].
    subst x.
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst p)) = shift sc_M2 sc_M (fresh_id A N (fst p))).
    { apply cm_r1.
      - unfold fresh_id, sc_M. lia.
      - exact (sc_M1_ge_fresh1 p Hp). }
    rewrite Hcm.
    change (shift sc_M2 sc_M (sc_M + 1 + fst p) > sc_M2).
    assert (Harg : sc_M + 1 + fst p = fst p + sc_M + 1). { lia. }
    rewrite Harg.
    rewrite (shift_r1 (fst p)).
    lia.
  Qed.

  Local Lemma img_F2p (x : nat) : In x ids_F2p -> comm_map sc_M sc_M1 sc_M2 x > sc_M.
  Proof.
    intros Hx.
    destruct (in_ids_F2p x Hx) as [p [Hp Hxp]].
    subst x.
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 (fst p)) = shift sc_M sc_M1 (fresh_id A sc_N1 (fst p))).
    { apply cm_r2.
      - unfold fresh_id, sc_M1. lia. }
    rewrite Hcm.
    change (shift sc_M sc_M1 (sc_M1 + 1 + fst p) > sc_M).
    assert (Harg : sc_M1 + 1 + fst p = fst p + sc_M1 + 1). { lia. }
    rewrite Harg.
    rewrite (shift_r2 (fst p)).
    lia.
  Qed.

  (* The [r2]-RHS block's image is also bounded by [sc_M2] (so it is disjoint
     from the [r1]-RHS block's image, which lies above [sc_M2]). *)
  Local Lemma img_F2p_le_M2 (x : nat) : In x ids_F2p -> comm_map sc_M sc_M1 sc_M2 x <= sc_M2.
  Proof.
    intros Hx.
    destruct (in_ids_F2p x Hx) as [p [Hp Hxp]].
    subst x.
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 (fst p)) = sc_M + 1 + fst p).
    { assert (Hcm1 : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 (fst p)) = shift sc_M sc_M1 (fresh_id A sc_N1 (fst p))).
      { apply cm_r2.
        unfold fresh_id, sc_M1. lia. }
      rewrite Hcm1.
      change (shift sc_M sc_M1 (sc_M1 + 1 + fst p) = sc_M + 1 + fst p).
      assert (Harg : sc_M1 + 1 + fst p = fst p + sc_M1 + 1). { lia. }
      rewrite Harg.
      rewrite (shift_r2 (fst p)).
      lia. }
    rewrite Hcm.
    change (fresh_id A N (fst p) <= sc_M2).
    assert (Hag : In (fresh_id A N (fst p), snd p) (nt_agents sc_N2)).
    { unfold sc_N2, raw_splice, splice_agents.
      apply in_or_app. right.
      apply (proj2 (in_map_iff (fun q : nat * A => (fresh_id A N (fst q), snd q))
             (nt_agents (ru_rhs r2)) (fresh_id A N (fst p), snd p))).
      exists p. split.
      - reflexivity.
      - exact Hp. }
    apply (agent_id_le_max_agent_id A sc_N2 (fresh_id A N (fst p))).
    apply (proj2 (has_agent_In A sc_N2 (fresh_id A N (fst p)))).
    exact (In_map fst (nt_agents sc_N2) (fresh_id A N (fst p), snd p) Hag).
  Qed.

  (* The common block's image is bounded by [sc_M] (sharper than [img_C]; needed
     to separate it from the [r2]-RHS block's image, which lies above [sc_M]). *)
  Local Lemma img_C_le_M (x : nat) : In x ids_C -> comm_map sc_M sc_M1 sc_M2 x <= sc_M.
  Proof.
    intros Hx.
    rewrite (blkC x Hx).
    unfold ids_C in Hx.
    apply (proj1 (in_map_iff fst sc_C x)) in Hx.
    destruct Hx as [p [Hpx Hp]].
    subst x.
    apply (proj1 (filter_In (sc_rem2 a b) p (filter (sc_rem2 c d) (nt_agents N)))) in Hp.
    destruct Hp as [Hp _].
    apply (proj1 (filter_In (sc_rem2 c d) p (nt_agents N))) in Hp.
    destruct Hp as [Hp _].
    apply (agent_id_le_max_agent_id A N (fst p)).
    apply (proj2 (has_agent_In A N (fst p))).
    exact (In_map fst (nt_agents N) p Hp).
  Qed.

  (* --- Exact image values on the two RHS blocks (for within-block injectivity) --- *)

  Local Lemma cm_F1_val (p : nat * A) (Hp : In p (nt_agents (ru_rhs r1))) :
    comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst p)) = fst p + sc_M2 + 1.
  Proof.
    assert (Hin : In (fresh_id A N (fst p)) ids_F1).
    { unfold ids_F1.
      apply (proj2 (in_map_iff fst sc_F1 (fresh_id A N (fst p)))).
      exists (fresh_id A N (fst p), snd p).
      split.
      - reflexivity.
      - unfold sc_F1.
        apply (proj2 (in_map_iff (fun q : nat * A => (fresh_id A N (fst q), snd q)) (nt_agents (ru_rhs r1)) (fresh_id A N (fst p), snd p))).
        exists p.
        split.
        + reflexivity.
        + exact Hp. }
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst p)) = shift sc_M2 sc_M (fresh_id A N (fst p))).
    { exact (blkF1 (fresh_id A N (fst p)) Hin). }
    rewrite Hcm.
    unfold fresh_id.
    assert (Harg : max_agent_id A N + 1 + fst p = fst p + sc_M + 1). { unfold sc_M. lia. }
    rewrite Harg.
    rewrite (shift_r1 (fst p)).
    reflexivity.
  Qed.

  Local Lemma cm_F2p_val (p : nat * A) (Hp : In p (nt_agents (ru_rhs r2))) :
    comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 (fst p)) = fst p + sc_M + 1.
  Proof.
    assert (Hin : In (fresh_id A sc_N1 (fst p)) ids_F2p).
    { unfold ids_F2p.
      apply (proj2 (in_map_iff fst sc_F2p (fresh_id A sc_N1 (fst p)))).
      exists (fresh_id A sc_N1 (fst p), snd p).
      split.
      - reflexivity.
      - unfold sc_F2p.
        apply (proj2 (in_map_iff (fun q : nat * A => (fresh_id A sc_N1 (fst q), snd q)) (nt_agents (ru_rhs r2)) (fresh_id A sc_N1 (fst p), snd p))).
        exists p.
        split.
        + reflexivity.
        + exact Hp. }
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 (fst p)) = shift sc_M sc_M1 (fresh_id A sc_N1 (fst p))).
    { exact (blkF2p (fresh_id A sc_N1 (fst p)) Hin). }
    rewrite Hcm.
    unfold fresh_id.
    assert (Harg : max_agent_id A sc_N1 + 1 + fst p = fst p + sc_M1 + 1). { unfold sc_M1. lia. }
    rewrite Harg.
    rewrite (shift_r2 (fst p)).
    reflexivity.
  Qed.

  (* --- [comm_map] is injective on each block --- *)

  Local Lemma inj_C (a1 a2 : nat) : In a1 ids_C -> In a2 ids_C ->
    comm_map sc_M sc_M1 sc_M2 a1 = comm_map sc_M sc_M1 sc_M2 a2 -> a1 = a2.
  Proof.
    intros H1 H2 Heq.
    rewrite (blkC a1 H1), (blkC a2 H2) in Heq.
    exact Heq.
  Qed.

  Local Lemma inj_F1 (a1 a2 : nat) : In a1 ids_F1 -> In a2 ids_F1 ->
    comm_map sc_M sc_M1 sc_M2 a1 = comm_map sc_M sc_M1 sc_M2 a2 -> a1 = a2.
  Proof.
    intros H1 H2 Heq.
    destruct (in_ids_F1 a1 H1) as [p1 [Hp1 H1e]].
    destruct (in_ids_F1 a2 H2) as [p2 [Hp2 H2e]].
    subst a1 a2.
    rewrite (cm_F1_val p1 Hp1), (cm_F1_val p2 Hp2) in Heq.
    assert (Hcancel : fst p1 = fst p2). { lia. }
    exact (f_equal (fresh_id A N) Hcancel).
  Qed.

  Local Lemma inj_F2p (a1 a2 : nat) : In a1 ids_F2p -> In a2 ids_F2p ->
    comm_map sc_M sc_M1 sc_M2 a1 = comm_map sc_M sc_M1 sc_M2 a2 -> a1 = a2.
  Proof.
    intros H1 H2 Heq.
    destruct (in_ids_F2p a1 H1) as [p1 [Hp1 H1e]].
    destruct (in_ids_F2p a2 H2) as [p2 [Hp2 H2e]].
    subst a1 a2.
    rewrite (cm_F2p_val p1 Hp1), (cm_F2p_val p2 Hp2) in Heq.
    assert (Hcancel : fst p1 = fst p2). { lia. }
    exact (f_equal (fresh_id A sc_N1) Hcancel).
  Qed.

  (* --- Decomposing membership in the union of the three id blocks --- *)

  Local Definition ids_N12 := (ids_C ++ ids_F1) ++ ids_F2p.

  Local Lemma in_ids_N12 (x : nat) : In x ids_N12 -> In x ids_C \/ In x ids_F1 \/ In x ids_F2p.
  Proof.
    intros Hx.
    unfold ids_N12.
    apply in_app_or in Hx.
    destruct Hx as [Hleft|Hright].
    - apply in_app_or in Hleft.
      destruct Hleft as [Hc|Hf1].
      + left. exact Hc.
      + right. left. exact Hf1.
    - right. right. exact Hright.
  Qed.

  Local Lemma ids_N12_eq :
    map fst (nt_agents sc_N12) = ids_N12.
  Proof.
    unfold ids_N12, ids_C, ids_F1, ids_F2p.
    rewrite sc_agents_N12.
    rewrite (map_app fst (sc_C ++ sc_F1) sc_F2p).
    rewrite (map_app fst sc_C sc_F1).
    reflexivity.
  Qed.

  (* --- [ni_inj]: [comm_map] is injective on the ids of [sc_N12] --- *)

  (* [comm_map] is injective on the agents of [sc_N12]. *)
  Local Lemma sc_ni_inj : forall a1 a2,
    has_agent A sc_N12 a1 -> has_agent A sc_N12 a2 ->
    comm_map sc_M sc_M1 sc_M2 a1 = comm_map sc_M sc_M1 sc_M2 a2 -> a1 = a2.
  Proof.
    intros a1 a2 H1 H2 Heq.
    apply (proj1 (has_agent_In A sc_N12 a1)) in H1.
    apply (proj1 (has_agent_In A sc_N12 a2)) in H2.
    rewrite ids_N12_eq in H1, H2.
    assert (H1b : In a1 ids_C \/ In a1 ids_F1 \/ In a1 ids_F2p). { exact (in_ids_N12 a1 H1). }
    assert (H2b : In a2 ids_C \/ In a2 ids_F1 \/ In a2 ids_F2p). { exact (in_ids_N12 a2 H2). }
    destruct H1b as [H1c|H1rest].
    - (* a1 in the common block *)
      destruct H2b as [H2c|H2rest].
      + (* a2 in the common block *)
        exact (inj_C a1 a2 H1c H2c Heq).
      + (* a2 in an RHS block *)
        destruct H2rest as [H2f1|H2f2p].
        * (* a2 in the [r1]-RHS block *)
          exfalso.
          assert (Hc : comm_map sc_M sc_M1 sc_M2 a1 <= sc_M2). { exact (img_C a1 H1c). }
          assert (Hf : sc_M2 < comm_map sc_M sc_M1 sc_M2 a2). { exact (img_F1 a2 H2f1). }
          rewrite Heq in Hc. lia.
        * (* a2 in the [r2]-RHS block *)
          exfalso.
          assert (Hc : comm_map sc_M sc_M1 sc_M2 a1 <= sc_M). { exact (img_C_le_M a1 H1c). }
          assert (Hf : sc_M < comm_map sc_M sc_M1 sc_M2 a2). { exact (img_F2p a2 H2f2p). }
          rewrite Heq in Hc. lia.
    - (* a1 in an RHS block *)
      destruct H1rest as [H1f1|H1f2p].
      * (* a1 in the [r1]-RHS block *)
        destruct H2b as [H2c|H2rest].
        + (* a2 in the common block *)
          exfalso.
          assert (Hf : sc_M2 < comm_map sc_M sc_M1 sc_M2 a1). { exact (img_F1 a1 H1f1). }
          assert (Hc : comm_map sc_M sc_M1 sc_M2 a2 <= sc_M2). { exact (img_C a2 H2c). }
          rewrite <- Heq in Hc. lia.
        + (* a2 in an RHS block *)
          { destruct H2rest as [H2f1|H2f2p].
            - (* a2 in the [r1]-RHS block *)
              exact (inj_F1 a1 a2 H1f1 H2f1 Heq).
            - (* a2 in the [r2]-RHS block *)
              exfalso.
              assert (Hf : sc_M2 < comm_map sc_M sc_M1 sc_M2 a1). { exact (img_F1 a1 H1f1). }
              assert (Hf2 : comm_map sc_M sc_M1 sc_M2 a2 <= sc_M2). { exact (img_F2p_le_M2 a2 H2f2p). }
              rewrite <- Heq in Hf2. lia. }
      * (* a1 in the [r2]-RHS block *)
        destruct H2b as [H2c|H2rest].
        + (* a2 in the common block *)
          exfalso.
          assert (Hf : sc_M < comm_map sc_M sc_M1 sc_M2 a1). { exact (img_F2p a1 H1f2p). }
          assert (Hc : comm_map sc_M sc_M1 sc_M2 a2 <= sc_M). { exact (img_C_le_M a2 H2c). }
          rewrite <- Heq in Hc. lia.
        + (* a2 in an RHS block *)
          { destruct H2rest as [H2f1|H2f2p].
            - (* a2 in the [r1]-RHS block *)
              exfalso.
              assert (Hf2 : comm_map sc_M sc_M1 sc_M2 a1 <= sc_M2). { exact (img_F2p_le_M2 a1 H1f2p). }
              assert (Hf : sc_M2 < comm_map sc_M sc_M1 sc_M2 a2). { exact (img_F1 a2 H2f1). }
              rewrite Heq in Hf2. lia.
            - (* a2 in the [r2]-RHS block *)
              exact (inj_F2p a1 a2 H1f2p H2f2p Heq). }
  Qed.

  (* ========================================================================== *)
  (* Stage 5: the [ni_links] field.                                             *)
  (*                                                                            *)
  (* The links of [sc_N12] decompose into three blocks: the kept links (from    *)
  (* [N], surviving both fired pairs), the [r1]-RHS fresh links, and the        *)
  (* [r2]-RHS fresh links. The renaming [comm_map] carries the kept block to    *)
  (* the kept block of [sc_N21] (the crux: the endpoint correspondence) and     *)
  (* swaps the two fresh blocks.                                                *)
  (* ========================================================================== *)

  (* Rename both endpoints of a link by [comm_map]. *)
  Local Definition cm_pair_link (l : port_ref * port_ref) : port_ref * port_ref :=
    ((comm_map sc_M sc_M1 sc_M2 (fst (fst l)), snd (fst l)),
     (comm_map sc_M sc_M1 sc_M2 (fst (snd l)), snd (snd l))).

  (* Rename both endpoints of a link by [comm_map] and re-canonicalize: this is
     exactly the [ni_links] renaming applied to a link of [sc_N12]. *)
  Local Definition canon_rename (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (cm_pair_link l)) (snd (cm_pair_link l)).

  (* The four rewire maps (by [r1] or [r2], relative to [N], [sc_N1], or [sc_N2]). *)
  Local Definition rw1  (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar N a b r1 l.
  Local Definition rw2' (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar N c d r2 l.
  Local Definition rw2  (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar sc_N1 c d r2 l.
  Local Definition rw1' (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar sc_N2 a b r1 l.

  (* The fresh-link blocks (RHS links, freshened relative to the indicated net). *)
  Local Definition fl1  := map (fun l : port_ref * port_ref => (freshen_pr A N (fst l), freshen_pr A N (snd l))) (nt_links (ru_rhs r1)).
  Local Definition fl2  := map (fun l : port_ref * port_ref => (freshen_pr A N (fst l), freshen_pr A N (snd l))) (nt_links (ru_rhs r2)).
  Local Definition fl1p := map (fun l : port_ref * port_ref => (freshen_pr A sc_N2 (fst l), freshen_pr A sc_N2 (snd l))) (nt_links (ru_rhs r1)).
  Local Definition fl2p := map (fun l : port_ref * port_ref => (freshen_pr A sc_N1 (fst l), freshen_pr A sc_N1 (snd l))) (nt_links (ru_rhs r2)).

  (* The wire-link blocks: the links **materialized** by the wires of the
     indicated rule, relative to the indicated net (one per [(EpBound, EpBound)]
     connection, joining the far endpoints of the incident net links). *)
  Local Definition wl1  := wire_links A Ar N a b r1.
  Local Definition wl2  := wire_links A Ar N c d r2.
  Local Definition wl1p := wire_links A Ar sc_N2 a b r1.
  Local Definition wl2p := wire_links A Ar sc_N1 c d r2.

  (* The kept links of each single splice: links of [N] that are neither the
     fired main–main link nor incident to a wire-boundary port of the rule
     (such links are dropped and rejoined by the wire materialization). *)
  Local Definition Lk1 :=
    filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l)
             && negb (link_incident_wire_bound A Ar a b r1 l)) (nt_links N).
  Local Definition Lk2 :=
    filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)) (nt_links N).

  (* The kept links: links of [N] that are neither of the two fired main–main links. *)
  Local Definition Lk :=
    filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l) && negb (is_main_main_link c d l)) (nt_links N).

  (* The links of [N] that survive **both** splices: neither fired main–main link
     and incident to neither rule's wire-boundary ports. Grouped as the two
     single-splice kept-predicates conjoined, so that [filter_fusion_link] lands
     on it directly. *)
  Local Definition Lk12 :=
    filter (fun l : port_ref * port_ref =>
             (negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l))
             && (negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l))) (nt_links N).

  (* The [r1] wire links that survive the [c d] splice (kept and rewired by
     [rw2]) and the [r2] wire links that survive the [a b] splice (kept and
     rewired by [rw1']). These are the "old" wire links that the second splice
     does not drop; the dropped ones are rejoined by the second splice's own
     wire materialization ([wl2p] / [wl1p]). *)
  Local Definition wl1s :=
    map rw2 (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)) wl1).
  Local Definition wl2s :=
    map rw1' (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l)
             && negb (link_incident_wire_bound A Ar a b r1 l)) wl2).


  (* Canonicalized counterparts of the rewire and freshen maps: [splice_links]
     stores every link in its [mk_link] orientation, so the link blocks of the
     [sc_N*] nets are the images of the kept / fresh / wire blocks under these
     canonicalizing maps (the wire blocks [wl*] are already canonical). *)
  Local Definition crw1  (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw1 l)) (snd (rw1 l)).
  Local Definition crw2' (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw2' l)) (snd (rw2' l)).
  Local Definition crw2  (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw2 l)) (snd (rw2 l)).
  Local Definition crw1' (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw1' l)) (snd (rw1' l)).
  Local Definition cfl1  := map (fun l : port_ref * port_ref => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r1)).
  Local Definition cfl2  := map (fun l : port_ref * port_ref => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r2)).
  Local Definition cfl1p := map (fun l : port_ref * port_ref => mk_link (freshen_pr A sc_N2 (fst l)) (freshen_pr A sc_N2 (snd l))) (nt_links (ru_rhs r1)).
  Local Definition cfl2p := map (fun l : port_ref * port_ref => mk_link (freshen_pr A sc_N1 (fst l)) (freshen_pr A sc_N1 (snd l))) (nt_links (ru_rhs r2)).
  Local Definition cwl1s :=
    map crw2 (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)) wl1).
  Local Definition cwl2s :=
    map crw1' (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l)
             && negb (link_incident_wire_bound A Ar a b r1 l)) wl2).

  (* The **combined** wire resolution in [N]: follow the identification chain
     through the wire graphs of **both** [r1] and [r2]. At each step, take the
     far endpoint in [N]; if it is a wire-bound port of [r1], jump to its [r1]
     wire partner; if it is a wire-bound port of [r2], jump to its [r2] wire
     partner; otherwise terminate. [n] bounds the number of steps. This is the
     order-independent resolution that both single-splice resolutions
     ([resolve_wire_endpoint] over [sc_N2] for [r1], over [sc_N1] for [r2])
     simulate: the [sc_N2] resolution of an [r1] wire-bound port equals
     [comb_resolve] rewired by [rw2'], and the [sc_N1] resolution of an [r2]
     wire-bound port equals [comb_resolve] rewired by [rw1]. *)
  Local Fixpoint comb_resolve (n : nat) (p : port_ref) : option port_ref :=
    match n with
    | 0 => None
    | S n' =>
        match far_endpoint A N p with
        | None => None
        | Some e =>
            if is_wire_bound_pos A Ar a b r1 e then
              match wire_partner_of A Ar a b r1 e with
              | None => None
              | Some e' => comb_resolve n' e'
              end
            else if is_wire_bound_pos A Ar c d r2 e then
              match wire_partner_of A Ar c d r2 e with
              | None => None
              | Some e' => comb_resolve n' e'
              end
            else Some e
        end
    end.

  (* The step bounds for the combined resolution and the single-splice
     resolutions. [sc_bb1] / [sc_bb2] are the boundary counts of [r1] / [r2];
     [sc_cb] is the combined bound (the sum), which suffices for
     [comb_resolve] to traverse the full identification chain. *)
  Local Definition sc_bb1 := Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)).
  Local Definition sc_bb2 := Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)).
  Local Definition sc_cb  := sc_bb1 + sc_bb2.

  (* The combined (r1 ∨ r2) resolution walk as a **list** of boundary ports:
     the direction-independent counterpart of [comb_resolve]. Starting from [b],
     repeatedly take the far endpoint in [N]; if it is a wire-bound port of
     [r1] (resp. [r2]), jump to its [r1] (resp. [r2]) wire partner and continue;
     otherwise stop. The list records every port visited, starting at [b] and
     ending at the terminal port; the far endpoint of the terminal port is the
     resolved external port (when the walk stops on a non-wire-bound endpoint).
     [n] bounds the number of steps. *)
  Local Fixpoint comb_walk (n : nat) (bs : port_ref) : list port_ref :=
    match n with
    | 0 => nil
    | S n' =>
        match far_endpoint A N bs with
        | None => bs :: nil
        | Some e =>
            if is_wire_bound_pos A Ar a b r1 e then
              match wire_partner_of A Ar a b r1 e with
              | None => bs :: nil
              | Some e' => bs :: comb_walk n' e'
              end
            else if is_wire_bound_pos A Ar c d r2 e then
              match wire_partner_of A Ar c d r2 e with
              | None => bs :: nil
              | Some e' => bs :: comb_walk n' e'
              end
            else bs :: nil
        end
    end.

  (* A [Some] result of the combined resolution means the walk list ends at a
     position [bl] whose far endpoint is [e] (non-wire-bound by both [r1] and
     [r2]): the walk stopped at [bl] because [e] is not a wire-bound port of
     either rule. *)
  Local Lemma comb_walk_reaches_last (n : nat) :
    forall bs e : port_ref,
    comb_resolve n bs = Some e ->
    exists bl pre, comb_walk n bs = pre ++ bl :: nil
    /\ far_endpoint A N bl = Some e
    /\ is_wire_bound_pos A Ar a b r1 e = false
    /\ is_wire_bound_pos A Ar c d r2 e = false.
  Proof.
    induction n as [|n' IHn']; intros bs e H.
    - simpl in H. inversion H.
    - simpl in H.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        * (* f r1-wire-bound: the walk continues to the r1 wire partner *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* Some fp *)
            apply IHn' in H as [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
            exists bl, (bs :: pre).
            split.
            { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hwp1. simpl.
              rewrite Hwalk. reflexivity. }
            { exact (conj Hfe_bl (conj Hnb1 Hnb2)). } }
          { (* None *)
            inversion H. }
        * (* f not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* f r2-wire-bound: the walk continues to the r2 wire partner *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* Some fp *)
              apply IHn' in H as [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
              exists bl, (bs :: pre).
              split.
              { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
                rewrite Hwp2. simpl. rewrite Hwalk. reflexivity. }
              { exact (conj Hfe_bl (conj Hnb1 Hnb2)). } }
            { (* None *)
              inversion H. } }
          { (* f non-wire-bound by both: the walk stops at [bs], returning [f] *)
            change (Some f = Some e) in H.
            injection H as He. subst e.
            exists bs, nil.
            split.
            { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
              reflexivity. }
            { exact (conj Hfe (conj Hib1 Hib2)). } }
      + inversion H.
  Qed.

  (* A non-empty [comb_walk] list starts at its start port. *)
  Local Lemma comb_walk_head (n : nat) :
    forall (bs : port_ref) (l : list port_ref) (H : comb_walk n bs = l)
           (Hnl : l <> nil) (x : port_ref) (rest : list port_ref),
      l = x :: rest -> x = bs.
  Proof.
    induction n as [|n' IHn']; intros bs l H Hnl x rest Hlr.
    - (* [n = 0]: [comb_walk 0 bs = nil] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold comb_walk in Hcomb. simpl in Hcomb.
      inversion Hcomb.
    - (* [n = S n'] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold comb_walk in Hcomb. cbn in Hcomb.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      { (* far endpoint present: [Some f] *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { (* r1 wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* walk continues via r1: [Hcomb : bs :: comb_walk n' fp = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. }
          { (* no r1 wire partner: [Hcomb : bs :: nil = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. } }
        { (* r1 not wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* r2 wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* walk continues via r2: [Hcomb : bs :: comb_walk n' fp = x :: rest] *)
              injection Hcomb as Hx Hrest. subst x. reflexivity. }
            { (* no r2 wire partner: [Hcomb : bs :: nil = x :: rest] *)
              injection Hcomb as Hx Hrest. subst x. reflexivity. } }
          { (* far endpoint not wire-bound by either: [Hcomb : bs :: nil = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. } } }
      { (* no far endpoint: [Hcomb : bs :: nil = x :: rest] *)
        injection Hcomb as Hx Hrest. subst x. reflexivity. }
  Qed.

  (* The bridge between the combined resolution and its walk: [comb_resolve n p]
     is [Some e] exactly when the walk from [p] ends at a port [bl] whose far
     endpoint is [e] and [e] is non-wire-bound by both [r1] and [r2]. The forward
     direction is [comb_walk_reaches_last]; the backward direction is a direct
     induction on [n] unfolding both fixpoints in lockstep. *)
  Local Lemma comb_resolve_from_walk (n : nat) (p : port_ref) :
    forall e : port_ref, comb_resolve n p = Some e <->
      exists bl pre, comb_walk n p = pre ++ bl :: nil
      /\ far_endpoint A N bl = Some e
      /\ is_wire_bound_pos A Ar a b r1 e = false
      /\ is_wire_bound_pos A Ar c d r2 e = false.
  Proof.
    revert p.
    induction n as [|n' IHn'].
    - (* [n = 0]: both sides are empty *)
      intros p e. split.
      + intros H. simpl in H. inversion H.
      + intros [bl [pre [Hwalk [Hfe [Hnb1 Hnb2]]]]].
        unfold comb_walk in Hwalk. simpl in Hwalk.
        destruct pre.
        { inversion Hwalk. }
        { inversion Hwalk. }
    - (* [n = S n'] *)
      intros p e. split.
      + (* forward: [comb_walk_reaches_last] *)
        intros H. exact (comb_walk_reaches_last (S n') p e H).
      + (* backward: direct induction unfolding both fixpoints *)
        intros [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
        unfold comb_walk in Hwalk. cbn beta iota in Hwalk.
        destruct (far_endpoint A N p) as [f|] eqn:Hfe_p.
        { (* far endpoint [f]: [comb_walk (S n') p] continues or stops at [f] *)
          destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
          { (* r1 wire-bound *)
            destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
            { (* r1 partner [fp]: [comb_walk (S n') p = p :: comb_walk n' fp] *)
              destruct pre as [|x pre'].
              { (* [pre = nil]: [bl = p], so [e = f] is r1-wire-bound, contradicting [Hnb1] *)
                rewrite app_nil_l in Hwalk.
                injection Hwalk as Hpb Hnil2. subst bl.
                pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                injection Hef as He. subst e.
                rewrite Hib1 in Hnb1. inversion Hnb1. }
              { (* [pre = x :: pre']: apply the IH to [fp] *)
                injection Hwalk as Hpx Hrest. subst x.
                simpl. rewrite Hfe_p. simpl. rewrite Hib1. simpl. rewrite Hwp1. simpl.
                apply (proj2 (IHn' fp e)).
                exists bl, pre'.
                exact (conj Hrest (conj Hfe_bl (conj Hnb1 Hnb2))). } }
            { (* r1 partner absent: [comb_walk (S n') p = p :: nil] *)
              destruct pre as [|x pre'].
              { rewrite app_nil_l in Hwalk.
                injection Hwalk as Hbl. subst bl.
                pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                injection Hef as He. subst e.
                rewrite Hib1 in Hnb1. inversion Hnb1. }
              { injection Hwalk as Hpx Htail. subst x.
                destruct pre'.
                { rewrite app_nil_l in Htail. inversion Htail. }
                { inversion Htail. } } } }
          { (* r1 not wire-bound *)
            destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
            { (* r2 wire-bound *)
              destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
              { (* r2 partner [fp]: [comb_walk (S n') p = p :: comb_walk n' fp] *)
                destruct pre as [|x pre'].
                { (* [pre = nil]: [bl = p], so [e = f] is r2-wire-bound, contradicting [Hnb2] *)
                  rewrite app_nil_l in Hwalk.
                  injection Hwalk as Hpb Hnil2. subst bl.
                  pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                  injection Hef as He. subst e.
                  rewrite Hib2 in Hnb2. inversion Hnb2. }
                { (* [pre = x :: pre']: apply the IH to [fp] *)
                  injection Hwalk as Hpx Hrest. subst x.
                  simpl. rewrite Hfe_p. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
                  rewrite Hwp2. simpl.
                  apply (proj2 (IHn' fp e)).
                  exists bl, pre'.
                  exact (conj Hrest (conj Hfe_bl (conj Hnb1 Hnb2))). } }
              { (* r2 partner absent: [comb_walk (S n') p = p :: nil] *)
                destruct pre as [|x pre'].
                { rewrite app_nil_l in Hwalk.
                  injection Hwalk as Hbl. subst bl.
                  pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                  injection Hef as He. subst e.
                  rewrite Hib2 in Hnb2. inversion Hnb2. }
                { injection Hwalk as Hpx Htail. subst x.
                  destruct pre'.
                  { rewrite app_nil_l in Htail. inversion Htail. }
                  { inversion Htail. } } } }
            { (* neither wire-bound: [comb_walk (S n') p = p :: nil] *)
              destruct pre as [|x pre'].
              { (* [pre = nil]: [bl = p], so [e = f] *)
                rewrite app_nil_l in Hwalk.
                injection Hwalk as Hbl. subst bl.
                pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                injection Hef as He. subst e.
                simpl. rewrite Hfe_p. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
                reflexivity. }
              { (* [pre = x :: pre']: impossible ([comb_walk (S n') p = p :: nil]) *)
                injection Hwalk as Hpx Htail. subst x.
                destruct pre'.
                { rewrite app_nil_l in Htail. inversion Htail. }
                { inversion Htail. } } } } }
        { (* far endpoint absent: [comb_walk (S n') p = p :: nil] *)
          destruct pre as [|x pre'].
          { (* [pre = nil]: [p :: nil = bl :: nil], so [bl = p], contradicting [Hfe_bl] *)
            rewrite app_nil_l in Hwalk.
            injection Hwalk as Hbl. subst bl.
            pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
            inversion Hef. }
          { (* [pre = x :: pre']: [p :: nil = x :: _], so [nil = pre' ++ bl :: nil] *)
            injection Hwalk as Hpx Htail. subst x.
            destruct pre'.
            { rewrite app_nil_l in Htail. inversion Htail. }
            { inversion Htail. } } }
  Qed.

  (* --- Foundational facts --- *)

  (* A fresh id of [N] is strictly above [sc_M], hence distinct from [a b c d]. *)
  Local Lemma fresh_id_gt_scM (x : nat) : fresh_id A N x > sc_M.
  Proof.
    unfold fresh_id, sc_M. lia.
  Qed.

  (* [a b c d] are agents of [N], hence bounded by [sc_M]. *)
  Local Lemma abcd_le_scM (x : nat) (Hx : has_agent A N x) : x <= sc_M.
  Proof.
    exact (agent_id_le_max_agent_id A N x Hx).
  Qed.

  (* [rewire_endpoint ... a1 a2 r] leaves [(x, p)] unchanged when [x] is neither [a1] nor [a2]. *)
  Local Lemma rewire_endpoint_fixed (a1 a2 : nat) (r : Rule A) (x : nat) (p : nat)
        (Hx1 : x <> a1) (Hx2 : x <> a2) :
    rewire_endpoint A Ar N a1 a2 r (x, p) = (x, p).
  Proof.
    unfold rewire_endpoint.
    destruct (Nat.eqb x a1) eqn:H1.
    - exfalso. apply (proj1 (Nat.eqb_eq x a1)) in H1. apply Hx1. exact H1.
    - destruct (Nat.eqb x a2) eqn:H2.
      + exfalso. apply (proj1 (Nat.eqb_eq x a2)) in H2. apply Hx2. exact H2.
      + reflexivity.
  Qed.

  (* [rewire_endpoint ... a1 a2 r] cannot produce a main port [(t, 0)] with [t <= sc_M]
     unless the input already was [(t, 0)]: a rewired endpoint is a fresh id (> [sc_M]). *)
  Local Lemma rewire_endpoint_t0 (a1 a2 : nat) (r : Rule A) (e : port_ref) (t : nat) (Ht : t <= sc_M) :
    rewire_endpoint A Ar N a1 a2 r e = (t, 0) -> e = (t, 0).
  Proof.
    intros H.
    destruct e as [x p].
    unfold rewire_endpoint in H.
    destruct (Nat.eqb x a1) eqn:Hxa.
    - destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hr.
      + (* in range: [rewire_at_bound] yields either the freshened hand-off
           port or [e] itself (a wire / no connection). *)
        simpl in H.
        unfold rewire_at_bound in H.
        destruct (conn_of_bound A (ru_conn r) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { simpl in H.
            destruct pr as [ia pa].
            change ((fresh_id A N ia, pa) = (t, 0)) in H.
            injection H as Ht0 Hp0.
            unfold fresh_id in Ht0.
            unfold sc_M in Ht.
            lia. }
          { simpl in H. exact H. } }
        { simpl in H. exact H. }
      + simpl in H.
        injection H as Hx Hp0.
        subst x. subst p.
        reflexivity.
    - destruct (Nat.eqb x a2) eqn:Hxb.
      + destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hr.
        * simpl in H.
          unfold rewire_at_bound in H.
          destruct (conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { simpl in H.
              destruct pr as [ib pb].
              change ((fresh_id A N ib, pb) = (t, 0)) in H.
              injection H as Ht0 Hp0.
              unfold fresh_id in Ht0.
              unfold sc_M in Ht.
              lia. }
            { simpl in H. exact H. } }
          { simpl in H. exact H. }
        * simpl in H.
          injection H as Hx Hp0.
          subst x. subst p.
          reflexivity.
      + simpl in H.
        injection H as Hx Hp0.
        subst x. subst p.
        reflexivity.
  Qed.

  (* The cross-disjointness facts, in the orientations the rewiring lemmas need. *)
  Local Lemma Hca : c <> a.
  Proof. intro H. apply (proj1 Hdisj). symmetry. exact H. Qed.
  Local Lemma Hcb : c <> b.
  Proof. intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H. Qed.
  Local Lemma Hda : d <> a.
  Proof. intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H. Qed.
  Local Lemma Hdb : d <> b.
  Proof. intro H. apply (proj2 (proj2 Hdisj)). symmetry. exact H. Qed.
  Local Lemma Hac : a <> c.
  Proof. exact (proj1 Hdisj). Qed.
  Local Lemma Had : a <> d.
  Proof. exact (proj1 (proj2 Hdisj)). Qed.
  Local Lemma Hbc : b <> c.
  Proof. exact (proj1 (proj2 (proj2 Hdisj))). Qed.
  Local Lemma Hbd : b <> d.
  Proof. exact (proj2 (proj2 (proj2 Hdisj))). Qed.

  (* The two agents of each fired pair are distinct (the first conjunct of
     [is_active_pair]), in both orientations. *)
  Local Lemma Hab : a <> b.
  Proof.
    change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
    exact (proj1 Hap_ab).
  Qed.
  Local Lemma Hba : b <> a.
  Proof. intro H. apply Hab. symmetry. exact H. Qed.
  Local Lemma Hcd : c <> d.
  Proof.
    change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
    exact (proj1 Hap_cd).
  Qed.
  Local Lemma Hdc : d <> c.
  Proof. intro H. apply Hcd. symmetry. exact H. Qed.

  (* Rewiring an endpoint by [r1] (at [a b]) preserves the [r2] (at [c d])
     wire-boundary test: a rewired endpoint is either unchanged or a fresh id
     (strictly above [sc_M] ≥ [c d]), so it is never a [c d] port; a [c d]
     endpoint is fixed. The [cd_ab] variant is symmetric. *)
  Local Lemma rewire_endpoint_pres_wb_ab_cd (e : port_ref) :
    is_wire_bound_pos A Ar c d r2 (rewire_endpoint A Ar N a b r1 e)
      = is_wire_bound_pos A Ar c d r2 e.
  Proof.
    destruct e as [x p].
    unfold rewire_endpoint.
    destruct (Nat.eqb x a) eqn:H1.
    - apply (proj1 (Nat.eqb_eq x a)) in H1. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r1)))) eqn:Hr.
      + simpl.
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r1) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { simpl.
            change (is_wire_bound_pos A Ar c d r2 (fresh_id A N (fst pr), snd pr)
                   = is_wire_bound_pos A Ar c d r2 (a, p)).
            unfold is_wire_bound_pos, bound_pos_of.
            assert (Hfc : Nat.eqb (fresh_id A N (fst pr)) c = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) c)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) c)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
              lia. }
            assert (Hfd : Nat.eqb (fresh_id A N (fst pr)) d = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) d)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) d)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
              lia. }
            assert (Hac_f : Nat.eqb a c = false).
            { apply (not_true_is_false (Nat.eqb a c)).
              intro Heq. apply (proj1 (Nat.eqb_eq a c)) in Heq.
              apply Hca. symmetry. exact Heq. }
            assert (Had_f : Nat.eqb a d = false).
            { apply (not_true_is_false (Nat.eqb a d)).
              intro Heq. apply (proj1 (Nat.eqb_eq a d)) in Heq.
              apply Hda. symmetry. exact Heq. }
            rewrite Hfc, Hfd, Hac_f, Had_f.
            simpl.
            reflexivity. }
          { simpl. reflexivity. } }
        { simpl. reflexivity. }
      + simpl. reflexivity.
    - destruct (Nat.eqb x b) eqn:H2.
      + apply (proj1 (Nat.eqb_eq x b)) in H2. subst x.
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r1)))) eqn:Hr.
        * simpl.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r1) (Ar (fst (ru_lhs r1)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { simpl.
              change (is_wire_bound_pos A Ar c d r2 (fresh_id A N (fst pr), snd pr)
                     = is_wire_bound_pos A Ar c d r2 (b, p)).
              unfold is_wire_bound_pos, bound_pos_of.
              assert (Hfc : Nat.eqb (fresh_id A N (fst pr)) c = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) c)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) c)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
                lia. }
              assert (Hfd : Nat.eqb (fresh_id A N (fst pr)) d = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) d)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) d)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
                lia. }
              assert (Hbc_f : Nat.eqb b c = false).
              { apply (not_true_is_false (Nat.eqb b c)).
                intro Heq. apply (proj1 (Nat.eqb_eq b c)) in Heq.
                apply Hcb. symmetry. exact Heq. }
              assert (Hbd_f : Nat.eqb b d = false).
              { apply (not_true_is_false (Nat.eqb b d)).
                intro Heq. apply (proj1 (Nat.eqb_eq b d)) in Heq.
                apply Hdb. symmetry. exact Heq. }
              rewrite Hfc, Hfd, Hbc_f, Hbd_f.
              simpl.
              reflexivity. }
            { simpl. reflexivity. } }
          { simpl. reflexivity. }
        * simpl. reflexivity.
      + simpl. reflexivity.
  Qed.
  Local Lemma rewire_endpoint_pres_wb_cd_ab (e : port_ref) :
    is_wire_bound_pos A Ar a b r1 (rewire_endpoint A Ar N c d r2 e)
      = is_wire_bound_pos A Ar a b r1 e.
  Proof.
    destruct e as [x p].
    unfold rewire_endpoint.
    destruct (Nat.eqb x c) eqn:H1.
    - apply (proj1 (Nat.eqb_eq x c)) in H1. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r2)))) eqn:Hr.
      + simpl.
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r2) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { simpl.
            change (is_wire_bound_pos A Ar a b r1 (fresh_id A N (fst pr), snd pr)
                   = is_wire_bound_pos A Ar a b r1 (c, p)).
            unfold is_wire_bound_pos, bound_pos_of.
            assert (Hfa : Nat.eqb (fresh_id A N (fst pr)) a = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) a)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) a)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
              lia. }
            assert (Hfb : Nat.eqb (fresh_id A N (fst pr)) b = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) b)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) b)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
              lia. }
            assert (Hca_f : Nat.eqb c a = false).
            { apply (not_true_is_false (Nat.eqb c a)).
              intro Heq. apply (proj1 (Nat.eqb_eq c a)) in Heq.
              apply Hac. symmetry. exact Heq. }
            assert (Hcb_f : Nat.eqb c b = false).
            { apply (not_true_is_false (Nat.eqb c b)).
              intro Heq. apply (proj1 (Nat.eqb_eq c b)) in Heq.
              apply Hbc. symmetry. exact Heq. }
            rewrite Hfa, Hfb, Hca_f, Hcb_f.
            simpl.
            reflexivity. }
          { simpl. reflexivity. } }
        { simpl. reflexivity. }
      + simpl. reflexivity.
    - destruct (Nat.eqb x d) eqn:H2.
      + apply (proj1 (Nat.eqb_eq x d)) in H2. subst x.
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r2)))) eqn:Hr.
        * simpl.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (Ar (fst (ru_lhs r2)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { simpl.
              change (is_wire_bound_pos A Ar a b r1 (fresh_id A N (fst pr), snd pr)
                     = is_wire_bound_pos A Ar a b r1 (d, p)).
              unfold is_wire_bound_pos, bound_pos_of.
              assert (Hfa : Nat.eqb (fresh_id A N (fst pr)) a = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) a)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) a)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
                lia. }
              assert (Hfb : Nat.eqb (fresh_id A N (fst pr)) b = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) b)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) b)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
                lia. }
              assert (Hda_f : Nat.eqb d a = false).
              { apply (not_true_is_false (Nat.eqb d a)).
                intro Heq. apply (proj1 (Nat.eqb_eq d a)) in Heq.
                apply Had. symmetry. exact Heq. }
              assert (Hdb_f : Nat.eqb d b = false).
              { apply (not_true_is_false (Nat.eqb d b)).
                intro Heq. apply (proj1 (Nat.eqb_eq d b)) in Heq.
                apply Hbd. symmetry. exact Heq. }
              rewrite Hfa, Hfb, Hda_f, Hdb_f.
              simpl.
              reflexivity. }
            { simpl. reflexivity. } }
          { simpl. reflexivity. }
        * simpl. reflexivity.
      + simpl. reflexivity.
  Qed.

  (* [rw1] preserves the [r2] wire-boundary test (and [rw2'] the [r1] one). *)
  Local Lemma rw1_pres_wb2 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar c d r2 (rw1 l) = link_incident_wire_bound A Ar c d r2 l.
  Proof.
    unfold rw1, rewire_link, link_incident_wire_bound.
    f_equal.
    - exact (rewire_endpoint_pres_wb_ab_cd (fst l)).
    - exact (rewire_endpoint_pres_wb_ab_cd (snd l)).
  Qed.
  Local Lemma rw2'_pres_wb1 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar a b r1 (rw2' l) = link_incident_wire_bound A Ar a b r1 l.
  Proof.
    unfold rw2', rewire_link, link_incident_wire_bound.
    f_equal.
    - exact (rewire_endpoint_pres_wb_cd_ab (fst l)).
    - exact (rewire_endpoint_pres_wb_cd_ab (snd l)).
  Qed.

  (* [rewire_endpoint ... a b r1] cannot produce [(c, 0)] or [(d, 0)] unless the
     input already was that port: a rewired endpoint carries a fresh id (> [sc_M]),
     while [c] and [d] are bounded by [sc_M]. *)
  Local Lemma rw1_fixes_c0 (e : port_ref) :
    rewire_endpoint A Ar N a b r1 e = (c, 0) -> e = (c, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 a b r1 e c (abcd_le_scM c Hc)) in H.
    exact H.
  Qed.
  Local Lemma rw1_fixes_d0 (e : port_ref) :
    rewire_endpoint A Ar N a b r1 e = (d, 0) -> e = (d, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 a b r1 e d (abcd_le_scM d Hd)) in H.
    exact H.
  Qed.

  (* A link with [is_main_main_link c d l = true] has both [(c, 0)] and [(d, 0)] as endpoints. *)
  Local Lemma mm_cd_endpoints (l : port_ref * port_ref) (H : is_main_main_link c d l = true) :
    link_end l (c, 0) /\ link_end l (d, 0).
  Proof.
    destruct l as [[x u] [y v]].
    unfold is_main_main_link in H.
    simpl in H.
    destruct (Nat.eqb x c) eqn:Hxc.
    - (* x = c: the first disjunct holds *)
      apply (proj1 (Nat.eqb_eq x c)) in Hxc.
      assert (Hxd : Nat.eqb x d = false).
      { destruct (Nat.eqb x d) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq x d)) in Hb.
          change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
          apply (proj1 Hap_cd).
          rewrite Hxc in Hb.
          exact Hb.
        - reflexivity. }
      rewrite Hxd in H.
      simpl in H.
      { destruct (Nat.eqb u 0) eqn:Hu0.
        - destruct (Nat.eqb y d) eqn:Hyd.
          + destruct (Nat.eqb v 0) eqn:Hv0.
            * { split.
                - left.
                  apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                  subst x. subst u.
                  reflexivity.
                - right.
                  apply (proj1 (Nat.eqb_eq y d)) in Hyd.
                  apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                  subst y. subst v.
                  reflexivity. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
    - (* x <> c: the second disjunct holds *)
      simpl in H.
      { destruct (Nat.eqb x d) eqn:Hxd.
        - destruct (Nat.eqb u 0) eqn:Hu0.
          + destruct (Nat.eqb y c) eqn:HyC.
            * { destruct (Nat.eqb v 0) eqn:Hv0.
                + split.
                  - right.
                    apply (proj1 (Nat.eqb_eq y c)) in HyC.
                    apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                    subst y. subst v.
                    reflexivity.
                  - left.
                    apply (proj1 (Nat.eqb_eq x d)) in Hxd.
                    apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                    subst x. subst u.
                    reflexivity.
                + exfalso. simpl in H. discriminate H. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
  Qed.

  (* [rewire_endpoint ... c d r2] cannot produce [(a, 0)] or [(b, 0)] unless the
     input already was that port (symmetric to [rw1_fixes_c0]/[rw1_fixes_d0]). *)
  Local Lemma rw2'_fixes_a0 (e : port_ref) :
    rewire_endpoint A Ar N c d r2 e = (a, 0) -> e = (a, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 c d r2 e a (abcd_le_scM a Ha)) in H.
    exact H.
  Qed.
  Local Lemma rw2'_fixes_b0 (e : port_ref) :
    rewire_endpoint A Ar N c d r2 e = (b, 0) -> e = (b, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 c d r2 e b (abcd_le_scM b Hb)) in H.
    exact H.
  Qed.

  (* A link with [is_main_main_link a b l = true] has both [(a, 0)] and [(b, 0)]
     as endpoints (symmetric to [mm_cd_endpoints]). *)
  Local Lemma mm_ab_endpoints (l : port_ref * port_ref) (H : is_main_main_link a b l = true) :
    link_end l (a, 0) /\ link_end l (b, 0).
  Proof.
    destruct l as [[x u] [y v]].
    unfold is_main_main_link in H.
    simpl in H.
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a: the first disjunct holds *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa.
      assert (Hxb : Nat.eqb x b = false).
      { destruct (Nat.eqb x b) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq x b)) in Hb.
          change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
          apply (proj1 Hap_ab).
          rewrite Hxa in Hb.
          exact Hb.
        - reflexivity. }
      rewrite Hxb in H.
      simpl in H.
      { destruct (Nat.eqb u 0) eqn:Hu0.
        - destruct (Nat.eqb y b) eqn:Hyb.
          + destruct (Nat.eqb v 0) eqn:Hv0.
            * { split.
                - left.
                  apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                  subst x. subst u.
                  reflexivity.
                - right.
                  apply (proj1 (Nat.eqb_eq y b)) in Hyb.
                  apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                  subst y. subst v.
                  reflexivity. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
    - (* x <> a: the second disjunct holds *)
      simpl in H.
      { destruct (Nat.eqb x b) eqn:Hxb.
        - destruct (Nat.eqb u 0) eqn:Hu0.
          + destruct (Nat.eqb y a) eqn:HyA.
            * { destruct (Nat.eqb v 0) eqn:Hv0.
                + split.
                  - right.
                    apply (proj1 (Nat.eqb_eq y a)) in HyA.
                    apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                    subst y. subst v.
                    reflexivity.
                  - left.
                    apply (proj1 (Nat.eqb_eq x b)) in Hxb.
                    apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                    subst x. subst u.
                    reflexivity.
                + exfalso. simpl in H. discriminate H. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
  Qed.

  (* The main–main tests compute to [true] on the two concrete orientations
     (the [eqb]s on the variable agents [c d] / [a b] do not compute, so the
     equalities are proved by [Nat.eqb_eq] and the disjointness). *)
  Local Lemma mm_cd_true_concrete :
    is_main_main_link c d ((c, 0), (d, 0)) = true
    /\ is_main_main_link c d ((d, 0), (c, 0)) = true.
  Proof.
    split.
    - unfold is_main_main_link. simpl.
      assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
      assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
      assert (Hcd_f : Nat.eqb c d = false).
      { destruct (Nat.eqb c d) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb.
          change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
          apply (proj1 Hap_cd). exact Hb.
        - reflexivity. }
      rewrite Hcc, Hdd, Hcd_f.
      simpl.
      reflexivity.
    - unfold is_main_main_link. simpl.
      assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
      assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
      assert (Hdc_f : Nat.eqb d c = false).
      { destruct (Nat.eqb d c) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb.
          change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
          apply (proj1 Hap_cd). symmetry. exact Hb.
        - reflexivity. }
      rewrite Hcc, Hdd, Hdc_f.
      simpl.
      reflexivity.
  Qed.

  Local Lemma mm_ab_true_concrete :
    is_main_main_link a b ((a, 0), (b, 0)) = true
    /\ is_main_main_link a b ((b, 0), (a, 0)) = true.
  Proof.
    split.
    - unfold is_main_main_link. simpl.
      assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
      assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
      assert (Hab_f : Nat.eqb a b = false).
      { destruct (Nat.eqb a b) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb.
          change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
          apply (proj1 Hap_ab). exact Hb.
        - reflexivity. }
      rewrite Haa, Hbb, Hab_f.
      simpl.
      reflexivity.
    - unfold is_main_main_link. simpl.
      assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
      assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
      assert (Hba_f : Nat.eqb b a = false).
      { destruct (Nat.eqb b a) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb.
          change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
          apply (proj1 Hap_ab). symmetry. exact Hb.
        - reflexivity. }
      rewrite Haa, Hbb, Hba_f.
      simpl.
      reflexivity.
  Qed.

  (* --- [rw1] preserves the [c d] main–main test --- *)

  (* If [rw1 l] is the [c d] main–main link, so is [l]: each endpoint of [rw1 l]
     is either the original endpoint or a fresh id (> [sc_M]), and [c d] are
     bounded by [sc_M]. *)
  Local Lemma rw1_mm_cd_true (l : port_ref * port_ref) :
    is_main_main_link c d (rw1 l) = true -> is_main_main_link c d l = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    set (e1 := rewire_endpoint A Ar N a b r1 (x, u)).
    set (e2 := rewire_endpoint A Ar N a b r1 (y, v)).
    change (is_main_main_link c d (e1, e2) = true) in H.
    assert (Hep : link_end (e1, e2) (c, 0) /\ link_end (e1, e2) (d, 0)).
    { exact (mm_cd_endpoints (e1, e2) H). }
    destruct Hep as [Hc0 Hd0].
    destruct Hc0 as [Hcf|Hcs].
    - (* e1 = (c, 0) *)
      assert (Hxf : (x, u) = (c, 0)).
      { exact (rw1_fixes_c0 (x, u) Hcf). }
      destruct Hd0 as [Hdf|Hds].
      + (* e1 = (d, 0) as well: forces [c = d]. *)
        assert (Hxd : (x, u) = (d, 0)).
        { exact (rw1_fixes_d0 (x, u) Hdf). }
        exfalso.
        rewrite Hxf in Hxd.
        injection Hxd as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
      + (* e2 = (d, 0): [l] is the [c d] main–main link. *)
        assert (Hys : (y, v) = (d, 0)).
        { exact (rw1_fixes_d0 (y, v) Hds). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj1 mm_cd_true_concrete).
    - (* e2 = (c, 0) *)
      assert (Hys : (y, v) = (c, 0)).
      { exact (rw1_fixes_c0 (y, v) Hcs). }
      destruct Hd0 as [Hdf|Hds].
      + (* e1 = (d, 0): [l] is the [c d] main–main link (swapped). *)
        assert (Hxf : (x, u) = (d, 0)).
        { exact (rw1_fixes_d0 (x, u) Hdf). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj2 mm_cd_true_concrete).
      + (* e2 = (d, 0) as well: forces [c = d]. *)
        assert (Hyd : (y, v) = (d, 0)).
        { exact (rw1_fixes_d0 (y, v) Hds). }
        exfalso.
        rewrite Hys in Hyd.
        injection Hyd as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
  Qed.

  (* If [l] is the [c d] main–main link, so is [rw1 l]: [c d] are neither [a]
     nor [b], so [rw1] fixes both endpoints. *)
  Local Lemma rw1_mm_cd_false (l : port_ref * port_ref) :
    is_main_main_link c d l = true -> is_main_main_link c d (rw1 l) = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    assert (Hep : link_end ((x, u), (y, v)) (c, 0) /\ link_end ((x, u), (y, v)) (d, 0)).
    { exact (mm_cd_endpoints ((x, u), (y, v)) H). }
    destruct Hep as [Hc0 Hd0].
    destruct Hc0 as [Hcf|Hcs].
    - (* (x, u) = (c, 0) *)
      injection Hcf as Hx Hu.
      subst x. subst u.
      destruct Hd0 as [Hdf|Hds].
      + (* (c, 0) = (d, 0): impossible. *)
        exfalso.
        injection Hdf as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
      + (* (y, v) = (d, 0): [rw1] fixes both endpoints, so [rw1 l = l]. *)
        injection Hds as Hy Hv.
        subst y. subst v.
        assert (Hrw : rw1 ((c, 0), (d, 0)) = ((c, 0), (d, 0))).
        { unfold rw1, rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed a b r1 c 0 Hca Hcb).
          - exact (rewire_endpoint_fixed a b r1 d 0 Hda Hdb). }
        exact (eq_trans (f_equal (is_main_main_link c d) Hrw)
                        (proj1 mm_cd_true_concrete)).
    - (* (y, v) = (c, 0) *)
      injection Hcs as Hy Hv.
      subst y. subst v.
      destruct Hd0 as [Hdf|Hds].
      + (* (x, u) = (d, 0): [rw1] fixes both endpoints, so [rw1 l = l]. *)
        injection Hdf as Hx Hu.
        subst x. subst u.
        assert (Hrw : rw1 ((d, 0), (c, 0)) = ((d, 0), (c, 0))).
        { unfold rw1, rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed a b r1 d 0 Hda Hdb).
          - exact (rewire_endpoint_fixed a b r1 c 0 Hca Hcb). }
        exact (eq_trans (f_equal (is_main_main_link c d) Hrw)
                        (proj2 mm_cd_true_concrete)).
      + (* (c, 0) = (d, 0): impossible. *)
        exfalso.
        injection Hds as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
  Qed.

  Local Lemma rw1_pres_mm_cd (l : port_ref * port_ref) :
    is_main_main_link c d (rw1 l) = is_main_main_link c d l.
  Proof.
    destruct (is_main_main_link c d (rw1 l)) eqn:H1.
    - destruct (is_main_main_link c d l) eqn:H2.
      + reflexivity.
      + exfalso.
        apply (rw1_mm_cd_true l) in H1.
        rewrite H1 in H2.
        discriminate H2.
    - destruct (is_main_main_link c d l) eqn:H2.
      + exfalso.
        apply (rw1_mm_cd_false l) in H2.
        rewrite H2 in H1.
        discriminate H1.
      + reflexivity.
  Qed.

  (* The symmetric facts for [rw2'] and the [a b] main–main test. *)

  Local Lemma rw2'_mm_ab_true (l : port_ref * port_ref) :
    is_main_main_link a b (rw2' l) = true -> is_main_main_link a b l = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    set (e1 := rewire_endpoint A Ar N c d r2 (x, u)).
    set (e2 := rewire_endpoint A Ar N c d r2 (y, v)).
    change (is_main_main_link a b (e1, e2) = true) in H.
    assert (Hep : link_end (e1, e2) (a, 0) /\ link_end (e1, e2) (b, 0)).
    { exact (mm_ab_endpoints (e1, e2) H). }
    destruct Hep as [Ha0 Hb0].
    destruct Ha0 as [Haf|Has].
    - (* e1 = (a, 0) *)
      assert (Hxf : (x, u) = (a, 0)).
      { exact (rw2'_fixes_a0 (x, u) Haf). }
      destruct Hb0 as [Hbf|Hbs].
      + (* e1 = (b, 0) as well: forces [a = b]. *)
        assert (Hxb : (x, u) = (b, 0)).
        { exact (rw2'_fixes_b0 (x, u) Hbf). }
        exfalso.
        rewrite Hxf in Hxb.
        injection Hxb as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
      + (* e2 = (b, 0): [l] is the [a b] main–main link. *)
        assert (Hys : (y, v) = (b, 0)).
        { exact (rw2'_fixes_b0 (y, v) Hbs). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj1 mm_ab_true_concrete).
    - (* e2 = (a, 0) *)
      assert (Hys : (y, v) = (a, 0)).
      { exact (rw2'_fixes_a0 (y, v) Has). }
      destruct Hb0 as [Hbf|Hbs].
      + (* e1 = (b, 0): [l] is the [a b] main–main link (swapped). *)
        assert (Hxf : (x, u) = (b, 0)).
        { exact (rw2'_fixes_b0 (x, u) Hbf). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj2 mm_ab_true_concrete).
      + (* e2 = (b, 0) as well: forces [a = b]. *)
        assert (Hyb : (y, v) = (b, 0)).
        { exact (rw2'_fixes_b0 (y, v) Hbs). }
        exfalso.
        rewrite Hys in Hyb.
        injection Hyb as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
  Qed.

  Local Lemma rw2'_mm_ab_false (l : port_ref * port_ref) :
    is_main_main_link a b l = true -> is_main_main_link a b (rw2' l) = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    assert (Hep : link_end ((x, u), (y, v)) (a, 0) /\ link_end ((x, u), (y, v)) (b, 0)).
    { exact (mm_ab_endpoints ((x, u), (y, v)) H). }
    destruct Hep as [Ha0 Hb0].
    destruct Ha0 as [Haf|Has].
    - (* (x, u) = (a, 0) *)
      injection Haf as Hx Hu.
      subst x. subst u.
      destruct Hb0 as [Hbf|Hbs].
      + (* (a, 0) = (b, 0): impossible. *)
        exfalso.
        injection Hbf as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
      + (* (y, v) = (b, 0): [rw2'] fixes both endpoints, so [rw2' l = l]. *)
        injection Hbs as Hy Hv.
        subst y. subst v.
        assert (Hrw : rw2' ((a, 0), (b, 0)) = ((a, 0), (b, 0))).
        { unfold rw2', rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed c d r2 a 0 Hac Had).
          - exact (rewire_endpoint_fixed c d r2 b 0 Hbc Hbd). }
        exact (eq_trans (f_equal (is_main_main_link a b) Hrw)
                        (proj1 mm_ab_true_concrete)).
    - (* (y, v) = (a, 0) *)
      injection Has as Hy Hv.
      subst y. subst v.
      destruct Hb0 as [Hbf|Hbs].
      + (* (x, u) = (b, 0): [rw2'] fixes both endpoints, so [rw2' l = l]. *)
        injection Hbf as Hx Hu.
        subst x. subst u.
        assert (Hrw : rw2' ((b, 0), (a, 0)) = ((b, 0), (a, 0))).
        { unfold rw2', rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed c d r2 b 0 Hbc Hbd).
          - exact (rewire_endpoint_fixed c d r2 a 0 Hac Had). }
        exact (eq_trans (f_equal (is_main_main_link a b) Hrw)
                        (proj2 mm_ab_true_concrete)).
      + (* (a, 0) = (b, 0): impossible. *)
        exfalso.
        injection Hbs as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
  Qed.

  Local Lemma rw2'_pres_mm_ab (l : port_ref * port_ref) :
    is_main_main_link a b (rw2' l) = is_main_main_link a b l.
  Proof.
    destruct (is_main_main_link a b (rw2' l)) eqn:H1.
    - destruct (is_main_main_link a b l) eqn:H2.
      + reflexivity.
      + exfalso.
        apply (rw2'_mm_ab_true l) in H1.
        rewrite H1 in H2.
        discriminate H2.
    - destruct (is_main_main_link a b l) eqn:H2.
      + exfalso.
        apply (rw2'_mm_ab_false l) in H2.
        rewrite H2 in H1.
        discriminate H1.
      + reflexivity.
  Qed.

  (* ========================================================================== *)
  (* Stage 5 (cont.): fresh-link facts and filter machinery.                    *)
  (* ========================================================================== *)

  (* Pointwise equality on the elements of [l] implies equality of the maps
     (the [port_ref * port_ref] analogue of [map_ptw]). *)
  Local Lemma map_ptw_link
      (f g : port_ref * port_ref -> port_ref * port_ref) (l : list (port_ref * port_ref)) :
    (forall x, In x l -> f x = g x) -> map f l = map g l.
  Proof.
    induction l as [|h t IH]; intros Hpt; simpl.
    - reflexivity.
    - assert (Hh : f h = g h). { exact (Hpt h (in_eq h t)). }
      rewrite Hh.
      assert (Ht : forall x, In x t -> f x = g x).
      { intros x Hx. exact (Hpt x (in_cons h x t Hx)). }
      rewrite (IH Ht). reflexivity.
  Qed.

  (* [rw2] fixes the fresh links of [r1] (relative to [N]): their agent ids are
     fresh ids of [N] (> [sc_M]), hence distinct from [c d]. *)
  Local Lemma rw2_fresh_fixed (x p : nat) :
    rewire_endpoint A Ar sc_N1 c d r2 (fresh_id A N x, p) = (fresh_id A N x, p).
  Proof.
    assert (Hc_le : c <= sc_M). { exact (abcd_le_scM c Hc). }
    assert (Hd_le : d <= sc_M). { exact (abcd_le_scM d Hd). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold rewire_endpoint.
    destruct (Nat.eqb (fresh_id A N x) c) eqn:H1.
    - exfalso.
      apply (proj1 (Nat.eqb_eq (fresh_id A N x) c)) in H1.
      unfold fresh_id, sc_M in H1, Hgt, Hc_le.
      lia.
    - destruct (Nat.eqb (fresh_id A N x) d) eqn:H2.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N x) d)) in H2.
        unfold fresh_id, sc_M in H2, Hgt, Hd_le.
        lia.
      + reflexivity.
  Qed.

  (* [rw1'] fixes the fresh links of [r2] (relative to [N]): their agent ids are
     fresh ids of [N] (> [sc_M]), hence distinct from [a b]. *)
  Local Lemma rw1'_fresh_fixed (x p : nat) :
    rewire_endpoint A Ar sc_N2 a b r1 (fresh_id A N x, p) = (fresh_id A N x, p).
  Proof.
    assert (Ha_le : a <= sc_M). { exact (abcd_le_scM a Ha). }
    assert (Hb_le : b <= sc_M). { exact (abcd_le_scM b Hb). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold rewire_endpoint.
    destruct (Nat.eqb (fresh_id A N x) a) eqn:H1.
    - exfalso.
      apply (proj1 (Nat.eqb_eq (fresh_id A N x) a)) in H1.
      unfold fresh_id, sc_M in H1, Hgt, Ha_le.
      lia.
    - destruct (Nat.eqb (fresh_id A N x) b) eqn:H2.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N x) b)) in H2.
        unfold fresh_id, sc_M in H2, Hgt, Hb_le.
        lia.
      + reflexivity.
  Qed.

  (* [rw2] is the identity on the fresh links of [r1] (elementwise). *)
  Local Lemma rw2_fixes_fl1_elem (l : port_ref * port_ref) :
    rw2 ((freshen_pr A N (fst l), freshen_pr A N (snd l)))
      = (freshen_pr A N (fst l), freshen_pr A N (snd l)).
  Proof.
    unfold rw2, rewire_link.
    destruct l as [[x u] [y v]].
    simpl.
    f_equal.
    - exact (rw2_fresh_fixed x u).
    - exact (rw2_fresh_fixed y v).
  Qed.

  Local Lemma map_rw2_fl1_gen (L : list (port_ref * port_ref)) :
    map rw2 (map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : rw2 ((freshen_pr A N (fst h), freshen_pr A N (snd h)))
               = (freshen_pr A N (fst h), freshen_pr A N (snd h))).
      { exact (rw2_fixes_fl1_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_rw2_fl1 : map rw2 fl1 = fl1.
  Proof.
    unfold fl1.
    exact (map_rw2_fl1_gen (nt_links (ru_rhs r1))).
  Qed.

  (* [rw1'] is the identity on the fresh links of [r2] (elementwise). *)
  Local Lemma rw1'_fixes_fl2_elem (l : port_ref * port_ref) :
    rw1' ((freshen_pr A N (fst l), freshen_pr A N (snd l)))
      = (freshen_pr A N (fst l), freshen_pr A N (snd l)).
  Proof.
    unfold rw1', rewire_link.
    destruct l as [[x u] [y v]].
    simpl.
    f_equal.
    - exact (rw1'_fresh_fixed x u).
    - exact (rw1'_fresh_fixed y v).
  Qed.

  Local Lemma map_rw1'_fl2_gen (L : list (port_ref * port_ref)) :
    map rw1' (map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : rw1' ((freshen_pr A N (fst h), freshen_pr A N (snd h)))
               = (freshen_pr A N (fst h), freshen_pr A N (snd h))).
      { exact (rw1'_fixes_fl2_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_rw1'_fl2 : map rw1' fl2 = fl2.
  Proof.
    unfold fl2.
    exact (map_rw1'_fl2_gen (nt_links (ru_rhs r2))).
  Qed.

  (* A fresh link of [r1] is never the [c d] main–main link: both endpoint agent
     ids are fresh ids of [N] (> [sc_M]), while [c d] are bounded by [sc_M]. *)
  Local Lemma fl1_mm_cd_false (x y p q : nat) :
    is_main_main_link c d ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    assert (Hc_le : c <= sc_M). { exact (abcd_le_scM c Hc). }
    assert (Hd_le : d <= sc_M). { exact (abcd_le_scM d Hd). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold is_main_main_link. simpl.
    assert (Hxc : Nat.eqb (fresh_id A N x) c = false).
    { destruct (Nat.eqb (fresh_id A N x) c) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) c)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Hc_le. lia.
      - reflexivity. }
    assert (Hxd : Nat.eqb (fresh_id A N x) d = false).
    { destruct (Nat.eqb (fresh_id A N x) d) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) d)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Hd_le. lia.
      - reflexivity. }
    rewrite Hxc, Hxd.
    simpl.
    reflexivity.
  Qed.

  (* A fresh link of [r2] is never the [a b] main–main link (symmetric). *)
  Local Lemma fl2_mm_ab_false (x y p q : nat) :
    is_main_main_link a b ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    assert (Ha_le : a <= sc_M). { exact (abcd_le_scM a Ha). }
    assert (Hb_le : b <= sc_M). { exact (abcd_le_scM b Hb). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold is_main_main_link. simpl.
    assert (Hxa : Nat.eqb (fresh_id A N x) a = false).
    { destruct (Nat.eqb (fresh_id A N x) a) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) a)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Ha_le. lia.
      - reflexivity. }
    assert (Hxb : Nat.eqb (fresh_id A N x) b = false).
    { destruct (Nat.eqb (fresh_id A N x) b) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) b)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Hb_le. lia.
      - reflexivity. }
    rewrite Hxa, Hxb.
    simpl.
    reflexivity.
  Qed.

  (* A fresh link of [r1] is never incident to a [c d] wire-boundary port: both
     endpoint agent ids are fresh ids of [N] (> [sc_M]), while [c d] are bounded
     by [sc_M], so neither endpoint is a [c d] boundary port. *)
  Local Lemma fl1_wb2_false (x y p q : nat) :
    link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    unfold link_incident_wire_bound.
    change (is_wire_bound_pos A Ar c d r2 (fresh_id A N x, p)
            || is_wire_bound_pos A Ar c d r2 (fresh_id A N y, q) = false).
    assert (H1 : is_wire_bound_pos A Ar c d r2 (fresh_id A N x, p) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hxc : Nat.eqb (fresh_id A N x) c = false).
      { destruct (Nat.eqb (fresh_id A N x) c) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) c)) in Hb.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
          lia.
        - reflexivity. }
      assert (Hxd : Nat.eqb (fresh_id A N x) d = false).
      { destruct (Nat.eqb (fresh_id A N x) d) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) d)) in Hb.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
          lia.
        - reflexivity. }
      rewrite Hxc, Hxd. simpl. reflexivity. }
    assert (H2 : is_wire_bound_pos A Ar c d r2 (fresh_id A N y, q) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hyc : Nat.eqb (fresh_id A N y) c = false).
      { destruct (Nat.eqb (fresh_id A N y) c) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) c)) in Hb.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
          lia.
        - reflexivity. }
      assert (Hyd : Nat.eqb (fresh_id A N y) d = false).
      { destruct (Nat.eqb (fresh_id A N y) d) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) d)) in Hb.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
          lia.
        - reflexivity. }
      rewrite Hyc, Hyd. simpl. reflexivity. }
    rewrite H1, H2. simpl. reflexivity.
  Qed.

  (* A fresh link of [r2] is never incident to an [a b] wire-boundary port
     (symmetric). *)
  Local Lemma fl2_wb1_false (x y p q : nat) :
    link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    unfold link_incident_wire_bound.
    change (is_wire_bound_pos A Ar a b r1 (fresh_id A N x, p)
            || is_wire_bound_pos A Ar a b r1 (fresh_id A N y, q) = false).
    assert (H1 : is_wire_bound_pos A Ar a b r1 (fresh_id A N x, p) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hxa : Nat.eqb (fresh_id A N x) a = false).
      { destruct (Nat.eqb (fresh_id A N x) a) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) a)) in Hb.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
          lia.
        - reflexivity. }
      assert (Hxb : Nat.eqb (fresh_id A N x) b = false).
      { destruct (Nat.eqb (fresh_id A N x) b) eqn:Hbe.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) b)) in Hbe.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
          lia.
        - reflexivity. }
      rewrite Hxa, Hxb. simpl. reflexivity. }
    assert (H2 : is_wire_bound_pos A Ar a b r1 (fresh_id A N y, q) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hya : Nat.eqb (fresh_id A N y) a = false).
      { destruct (Nat.eqb (fresh_id A N y) a) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) a)) in Hb.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
          lia.
        - reflexivity. }
      assert (Hyb : Nat.eqb (fresh_id A N y) b = false).
      { destruct (Nat.eqb (fresh_id A N y) b) eqn:Hbe.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) b)) in Hbe.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
          lia.
        - reflexivity. }
      rewrite Hya, Hyb. simpl. reflexivity. }
    rewrite H1, H2. simpl. reflexivity.
  Qed.

  (* The [c d] main–main filter keeps all of [fl1] (and the [a b] filter keeps
     all of [fl2]). *)
  Local Lemma filter_fl1_mm_cd :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) fl1 = fl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (is_main_main_link c d ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_mm_cd_false x y u v)).
  Qed.

  Local Lemma filter_fl2_mm_ab :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) fl2 = fl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (is_main_main_link a b ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_mm_ab_false x y u v)).
  Qed.

  (* The [c d] wire-boundary filter keeps all of [fl1] (and the [a b] filter
     keeps all of [fl2]): fresh links are never incident to the other rule's
     wire-boundary ports. *)
  Local Lemma filter_fl1_wb2 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar c d r2 l)) fl1 = fl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_wb2_false x y u v)).
  Qed.

  Local Lemma filter_fl2_wb1 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar a b r1 l)) fl2 = fl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_wb1_false x y u v)).
  Qed.

  (* --- Filter machinery --- *)

  (* Filtering twice is filtering with the conjunction (the [port_ref * port_ref]
     analogue of [filter_fusion]). *)
  Local Lemma filter_fusion_link (f g : (port_ref * port_ref) -> bool)
      (l : list (port_ref * port_ref)) :
    filter g (filter f l) = filter (fun x => f x && g x) l.
  Proof.
    induction l as [|h t IH]; simpl.
    - reflexivity.
    - destruct (f h) eqn:Hf.
      + destruct (g h) eqn:Hg.
        * change ((if g h then h :: filter g (filter f t) else filter g (filter f t))
                  = h :: filter (fun x : port_ref * port_ref => f x && g x) t).
          rewrite Hg. rewrite IH. reflexivity.
        * change ((if g h then h :: filter g (filter f t) else filter g (filter f t))
                  = filter (fun x : port_ref * port_ref => f x && g x) t).
          rewrite Hg. rewrite IH. reflexivity.
      + change (filter g (filter f t)
                = filter (fun x : port_ref * port_ref => f x && g x) t).
        rewrite IH. reflexivity.
  Qed.

  (* [rw1] commutes with the [c d] main–main filter: [rw1] preserves the test
     ([rw1_pres_mm_cd]), so a link survives the filter after [rw1] iff it did
     before. *)
  Local Lemma filter_map_rw1 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) (map rw1 L)
      = map rw1 (filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw1 h) then rw1 h :: filter P (map rw1 t) else filter P (map rw1 t))
              = map rw1 (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw1 h) = P h).
      { unfold P. exact (f_equal negb (rw1_pres_mm_cd h)). }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [rw2'] commutes with the [a b] main–main filter (symmetric). *)
  Local Lemma filter_map_rw2' (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) (map rw2' L)
      = map rw2' (filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw2' h) then rw2' h :: filter P (map rw2' t) else filter P (map rw2' t))
              = map rw2' (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw2' h) = P h).
      { unfold P. exact (f_equal negb (rw2'_pres_mm_ab h)). }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [rw1] commutes with the combined [c d] main–main + wire-boundary filter:
     [rw1] preserves both tests ([rw1_pres_mm_cd], [rw1_pres_wb2]). *)
  Local Lemma filter_map_rw1_wb2 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)) (map rw1 L)
      = map rw1 (filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw1 h) then rw1 h :: filter P (map rw1 t) else filter P (map rw1 t))
              = map rw1 (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw1 h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link c d (rw1 h)) = negb (is_main_main_link c d h)).
        { exact (f_equal negb (rw1_pres_mm_cd h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar c d r2 (rw1 h))
                    = negb (link_incident_wire_bound A Ar c d r2 h)).
        { exact (f_equal negb (rw1_pres_wb2 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [rw2'] commutes with the combined [a b] main–main + wire-boundary filter
     (symmetric). *)
  Local Lemma filter_map_rw2'_wb1 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)) (map rw2' L)
      = map rw2' (filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw2' h) then rw2' h :: filter P (map rw2' t) else filter P (map rw2' t))
              = map rw2' (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw2' h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link a b (rw2' h)) = negb (is_main_main_link a b h)).
        { exact (f_equal negb (rw2'_pres_mm_ab h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar a b r1 (rw2' h))
                    = negb (link_incident_wire_bound A Ar a b r1 h)).
        { exact (f_equal negb (rw2'_pres_wb1 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [filter P (filter Q l)] commutes (the [port_ref * port_ref] analogue of
     [filter_comm]). *)
  Local Lemma filter_comm_link (P Q : (port_ref * port_ref) -> bool)
      (l : list (port_ref * port_ref)) :
    filter P (filter Q l) = filter Q (filter P l).
  Proof.
    rewrite (filter_fusion_link P Q l), (filter_fusion_link Q P l).
    apply (filter_ext_in (fun x => Q x && P x) (fun x => P x && Q x) l).
    intros x Hx.
    change ((Q x && P x) = (P x && Q x)).
    destruct (P x) eqn:Hp; destruct (Q x) eqn:Hq; simpl; reflexivity.
  Qed.

  (* ========================================================================== *)
  (* Canonical bridge lemmas.                                                   *)
  (*                                                                            *)
  (* [splice_links] stores every link in its [mk_link] orientation, so the link *)
  (* blocks of the [sc_N*] nets are the images of the kept / fresh / wire       *)
  (* blocks under the canonicalizing maps [crw*] / [cfl*] / [cwl*]. These       *)
  (* lemmas connect the canonical blocks back to the raw rewire / freshen maps  *)
  (* so the [sc_links_N*] decompositions (and the [ni_links] field) go through. *)
  (* ========================================================================== *)

  (* The main–main and wire-boundary tests are invariant under canonicalizing a
     link's orientation ([mk_link] only swaps the two endpoints). *)
  Local Lemma mm_mk_link (a1 a2 : nat) (p : port_ref * port_ref) :
    is_main_main_link a1 a2 (mk_link (fst p) (snd p)) = is_main_main_link a1 a2 p.
  Proof.
    destruct p as [[x u] [y v]].
    change (is_main_main_link a1 a2 (mk_link (x, u) (y, v))
            = is_main_main_link a1 a2 ((x, u), (y, v))).
    destruct (PortRefOrder.leb (x, u) (y, v)) eqn:Hleb.
    - rewrite (mk_link_leb_true (x, u) (y, v) Hleb).
      reflexivity.
    - rewrite (mk_link_leb_false (x, u) (y, v) Hleb).
      unfold is_main_main_link.
      simpl.
      destruct (Nat.eqb x a1); destruct (Nat.eqb x a2);
      destruct (Nat.eqb y a1); destruct (Nat.eqb y a2);
      destruct (Nat.eqb u 0); destruct (Nat.eqb v 0);
      simpl; reflexivity.
  Qed.

  Local Lemma wb_mk_link (a1 a2 : nat) (r : Rule A) (p : port_ref * port_ref) :
    link_incident_wire_bound A Ar a1 a2 r (mk_link (fst p) (snd p)) = link_incident_wire_bound A Ar a1 a2 r p.
  Proof.
    destruct p as [[x u] [y v]].
    change (link_incident_wire_bound A Ar a1 a2 r (mk_link (x, u) (y, v))
            = link_incident_wire_bound A Ar a1 a2 r ((x, u), (y, v))).
    destruct (PortRefOrder.leb (x, u) (y, v)) eqn:Hleb.
    - rewrite (mk_link_leb_true (x, u) (y, v) Hleb).
      reflexivity.
    - rewrite (mk_link_leb_false (x, u) (y, v) Hleb).
      unfold link_incident_wire_bound.
      simpl.
      rewrite orb_comm.
      reflexivity.
  Qed.

  (* Rewiring both endpoints of a link and then canonicalizing is the same as
     canonicalizing first and then rewiring: [f] distributes over the two
     endpoints of [mk_link (fst p) (snd p)]. *)
  Local Lemma mk_link_endpoint_map (f : port_ref -> port_ref) (p : port_ref * port_ref) :
    mk_link (f (fst (mk_link (fst p) (snd p)))) (f (snd (mk_link (fst p) (snd p))))
      = mk_link (f (fst p)) (f (snd p)).
  Proof.
    destruct p as [[x u] [y v]].
    set (e1 := (x, u)).
    set (e2 := (y, v)).
    change (mk_link (f (fst (mk_link e1 e2))) (f (snd (mk_link e1 e2))) = mk_link (f e1) (f e2)).
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - rewrite ! (mk_link_leb_true e1 e2 Hleb).
      simpl.
      reflexivity.
    - rewrite ! (mk_link_leb_false e1 e2 Hleb).
      simpl.
      change (mk_link (f e2) (f e1) = mk_link (f e1) (f e2)).
      rewrite (mk_link_comm (f e1) (f e2)).
      reflexivity.
  Qed.

  (* The canonicalizing rewire maps preserve the main–main / wire-boundary tests
     (they compose the raw rewire map, which preserves them, with [mk_link],
     which is test-invariant). *)
  Local Lemma crw1_pres_mm_cd (l : port_ref * port_ref) :
    is_main_main_link c d (crw1 l) = is_main_main_link c d l.
  Proof.
    unfold crw1.
    rewrite (mm_mk_link c d (rw1 l)).
    exact (rw1_pres_mm_cd l).
  Qed.

  Local Lemma crw1_pres_wb2 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar c d r2 (crw1 l) = link_incident_wire_bound A Ar c d r2 l.
  Proof.
    unfold crw1.
    rewrite (wb_mk_link c d r2 (rw1 l)).
    exact (rw1_pres_wb2 l).
  Qed.

  Local Lemma crw2'_pres_mm_ab (l : port_ref * port_ref) :
    is_main_main_link a b (crw2' l) = is_main_main_link a b l.
  Proof.
    unfold crw2'.
    rewrite (mm_mk_link a b (rw2' l)).
    exact (rw2'_pres_mm_ab l).
  Qed.

  Local Lemma crw2'_pres_wb1 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar a b r1 (crw2' l) = link_incident_wire_bound A Ar a b r1 l.
  Proof.
    unfold crw2'.
    rewrite (wb_mk_link a b r1 (rw2' l)).
    exact (rw2'_pres_wb1 l).
  Qed.

  (* Canonicalizing commutes with the rewire maps: [crw2 (crw1 l)] is the
     canonical form of [rw2 (rw1 l)], which is [crw2 (rw1 l)]. (The endpoint
     crux [mk_link_endpoint_map] carries the rewire through the canonicalization.) *)
  Local Lemma crw2_crw1_eq (l : port_ref * port_ref) :
    crw2 (crw1 l) = crw2 (rw1 l).
  Proof.
    set (rw2e := rewire_endpoint A Ar sc_N1 c d r2).
    set (rw1e := rewire_endpoint A Ar N a b r1).
    unfold crw2, crw1, rw2, rw1, rewire_link.
    destruct l as [[x u] [y v]].
    change (mk_link (rw2e (fst (mk_link (rw1e (x, u)) (rw1e (y, v)))))
                   (rw2e (snd (mk_link (rw1e (x, u)) (rw1e (y, v)))))
           = mk_link (rw2e (rw1e (x, u))) (rw2e (rw1e (y, v)))).
    exact (mk_link_endpoint_map rw2e (rw1e (x, u), rw1e (y, v))).
  Qed.

  Local Lemma crw1'_crw2'_eq (l : port_ref * port_ref) :
    crw1' (crw2' l) = crw1' (rw2' l).
  Proof.
    set (rw1'e := rewire_endpoint A Ar sc_N2 a b r1).
    set (rw2'e := rewire_endpoint A Ar N c d r2).
    unfold crw1', crw2', rw1', rw2', rewire_link.
    destruct l as [[x u] [y v]].
    change (mk_link (rw1'e (fst (mk_link (rw2'e (x, u)) (rw2'e (y, v)))))
                   (rw1'e (snd (mk_link (rw2'e (x, u)) (rw2'e (y, v)))))
           = mk_link (rw1'e (rw2'e (x, u))) (rw1'e (rw2'e (y, v)))).
    exact (mk_link_endpoint_map rw1'e (rw2'e (x, u), rw2'e (y, v))).
  Qed.

  (* The canonicalizing rewire maps commute with the combined main–main +
     wire-boundary filters (they preserve both tests). *)
  Local Lemma filter_map_crw1_wb2 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)) (map crw1 L)
      = map crw1 (filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (crw1 h) then crw1 h :: filter P (map crw1 t) else filter P (map crw1 t))
              = map crw1 (if P h then h :: filter P t else filter P t)).
      assert (HP : P (crw1 h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link c d (crw1 h)) = negb (is_main_main_link c d h)).
        { exact (f_equal negb (crw1_pres_mm_cd h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar c d r2 (crw1 h))
                    = negb (link_incident_wire_bound A Ar c d r2 h)).
        { exact (f_equal negb (crw1_pres_wb2 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  Local Lemma filter_map_crw2'_wb1 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)) (map crw2' L)
      = map crw2' (filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (crw2' h) then crw2' h :: filter P (map crw2' t) else filter P (map crw2' t))
              = map crw2' (if P h then h :: filter P t else filter P t)).
      assert (HP : P (crw2' h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link a b (crw2' h)) = negb (is_main_main_link a b h)).
        { exact (f_equal negb (crw2'_pres_mm_ab h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar a b r1 (crw2' h))
                    = negb (link_incident_wire_bound A Ar a b r1 h)).
        { exact (f_equal negb (crw2'_pres_wb1 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* The main–main / wire-boundary filters keep all of the canonical fresh blocks
     (the raw fresh blocks are test-negative, and the tests are canonical-invariant). *)
  Local Lemma filter_cfl1_mm_cd :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) cfl1 = cfl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (is_main_main_link c d (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : is_main_main_link c d (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = is_main_main_link c d ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (mm_mk_link c d ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (is_main_main_link c d ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_mm_cd_false x y u v)).
  Qed.

  Local Lemma filter_cfl2_mm_ab :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) cfl2 = cfl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (is_main_main_link a b (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : is_main_main_link a b (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = is_main_main_link a b ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (mm_mk_link a b ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (is_main_main_link a b ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_mm_ab_false x y u v)).
  Qed.

  Local Lemma filter_cfl1_wb2 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar c d r2 l)) cfl1 = cfl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (link_incident_wire_bound A Ar c d r2 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : link_incident_wire_bound A Ar c d r2 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (wb_mk_link c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_wb2_false x y u v)).
  Qed.

  Local Lemma filter_cfl2_wb1 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar a b r1 l)) cfl2 = cfl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (link_incident_wire_bound A Ar a b r1 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : link_incident_wire_bound A Ar a b r1 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (wb_mk_link a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_wb1_false x y u v)).
  Qed.

  (* The canonicalizing rewire maps fix the canonical fresh blocks: [rw2] fixes
     the [r1] fresh ids (and [rw1'] the [r2] fresh ids), and [mk_link] is
     idempotent, so canonicalizing after the (identity) rewire is a no-op. *)
  (* [crw2] fixes the canonical [r1] fresh links: [rw2] fixes their fresh
     endpoints ([rw2_fresh_fixed]), so [rw2] fixes the whole link, and
     [mk_link] is idempotent. *)
  Local Lemma crw2_fixes_cfl1_elem (l : port_ref * port_ref) :
    crw2 (mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)))
      = mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)).
  Proof.
    destruct l as [[x u] [y v]].
    set (e1 := (fresh_id A N x, u)).
    set (e2 := (fresh_id A N y, v)).
    change (crw2 (mk_link e1 e2) = mk_link e1 e2).
    unfold crw2.
    assert (Hrw : rw2 (mk_link e1 e2) = mk_link e1 e2).
    { unfold rw2, rewire_link.
      set (rw2e := rewire_endpoint A Ar sc_N1 c d r2).
      change ((rw2e (fst (mk_link e1 e2)), rw2e (snd (mk_link e1 e2))) = mk_link e1 e2).
      destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
      + rewrite ! (mk_link_leb_true e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw2_fresh_fixed x u).
        * exact (rw2_fresh_fixed y v).
      + rewrite ! (mk_link_leb_false e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw2_fresh_fixed y v).
        * exact (rw2_fresh_fixed x u). }
    rewrite Hrw.
    exact (mk_link_idempotent e1 e2).
  Qed.

  Local Lemma map_crw2_cfl1_gen (L : list (port_ref * port_ref)) :
    map crw2 (map (fun l : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : crw2 (mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h)))
                = mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h))).
      { exact (crw2_fixes_cfl1_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_crw2_cfl1 : map crw2 cfl1 = cfl1.
  Proof.
    unfold cfl1.
    exact (map_crw2_cfl1_gen (nt_links (ru_rhs r1))).
  Qed.

  (* Symmetric for [crw1'] on the canonical [r2] fresh links. *)
  Local Lemma crw1'_fixes_cfl2_elem (l : port_ref * port_ref) :
    crw1' (mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)))
      = mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)).
  Proof.
    destruct l as [[x u] [y v]].
    set (e1 := (fresh_id A N x, u)).
    set (e2 := (fresh_id A N y, v)).
    change (crw1' (mk_link e1 e2) = mk_link e1 e2).
    unfold crw1'.
    assert (Hrw : rw1' (mk_link e1 e2) = mk_link e1 e2).
    { unfold rw1', rewire_link.
      set (rw1'e := rewire_endpoint A Ar sc_N2 a b r1).
      change ((rw1'e (fst (mk_link e1 e2)), rw1'e (snd (mk_link e1 e2))) = mk_link e1 e2).
      destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
      + rewrite ! (mk_link_leb_true e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw1'_fresh_fixed x u).
        * exact (rw1'_fresh_fixed y v).
      + rewrite ! (mk_link_leb_false e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw1'_fresh_fixed y v).
        * exact (rw1'_fresh_fixed x u). }
    rewrite Hrw.
    exact (mk_link_idempotent e1 e2).
  Qed.

  Local Lemma map_crw1'_cfl2_gen (L : list (port_ref * port_ref)) :
    map crw1' (map (fun l : port_ref * port_ref =>
              mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : crw1' (mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h)))
                = mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h))).
      { exact (crw1'_fixes_cfl2_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_crw1'_cfl2 : map crw1' cfl2 = cfl2.
  Proof.
    unfold cfl2.
    exact (map_crw1'_cfl2_gen (nt_links (ru_rhs r2))).
  Qed.

  (* --- Link block decompositions --- *)

  (* The links of [sc_N1]: the rewired kept links of [N] (minus the [a b]
     main–main link and the links incident to a [r1] wire-boundary port),
     followed by the fresh links of the [r1] RHS and the links materialized by
     the [r1] wires. *)
  Local Lemma sc_links_N1 :
    nt_links sc_N1 = map crw1 Lk1 ++ cfl1 ++ wl1.
  Proof.
    change (map crw1 (filter (fun l : port_ref * port_ref =>
              negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l)) (nt_links N))
           ++ cfl1 ++ wl1
           = map crw1 Lk1 ++ cfl1 ++ wl1).
    unfold Lk1.
    reflexivity.
  Qed.

  (* Symmetric for [sc_N2]. *)
  Local Lemma sc_links_N2 :
    nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2.
  Proof.
    change (map crw2' (filter (fun l : port_ref * port_ref =>
              negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l)) (nt_links N))
           ++ cfl2 ++ wl2
           = map crw2' Lk2 ++ cfl2 ++ wl2).
    unfold Lk2.
    reflexivity.
  Qed.

  (* The links of [sc_N12] (= splice [r2] over [sc_N1]): the links of [N] that
     survive both splices, rewired by [rw1] then [rw2]; the [r1] fresh links
     (untouched by [rw2]); the [r1] wire links that survive the [c d] splice
     (rewired by [rw2]); the [r2] fresh links (freshened relative to [sc_N1]);
     and the links materialized by the [r2] wires. *)
  Local Lemma sc_links_N12 :
    nt_links sc_N12
      = map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12 ++ cfl1 ++ cwl1s ++ cfl2p ++ wl2p.
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)).
    change (map crw2 (filter P (nt_links sc_N1)) ++ cfl2p ++ wl2p
           = map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12 ++ cfl1 ++ cwl1s ++ cfl2p ++ wl2p).
    rewrite sc_links_N1.
    rewrite filter_app.
    rewrite filter_app.
    rewrite map_app.
    rewrite map_app.
    (* LHS: map crw2 (filter P (map crw1 Lk1)) ++ map crw2 (filter P cfl1)
              ++ map crw2 (filter P wl1) ++ cfl2p ++ wl2p *)
    assert (Ht1 : map crw2 (filter P (map crw1 Lk1))
                  = map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12).
    { rewrite filter_map_crw1_wb2.
      rewrite map_map.
      unfold Lk1.
      rewrite filter_fusion_link.
      unfold Lk12, P.
      apply map_ptw_link.
      intros l Hl.
      exact (crw2_crw1_eq l). }
    rewrite Ht1.
    assert (Ht2 : map crw2 (filter P cfl1) = cfl1).
    { unfold P.
      rewrite <- filter_fusion_link.
      rewrite filter_cfl1_mm_cd.
      rewrite filter_cfl1_wb2.
      rewrite map_crw2_cfl1.
      reflexivity. }
    rewrite Ht2.
    assert (Ht3 : map crw2 (filter P wl1) = cwl1s).
    { unfold P, cwl1s. reflexivity. }
    rewrite Ht3.
    (* The [filter_app]/[map_app] rewrites left the LHS grouped as
       [(M ++ (cfl1 ++ cwl1s)) ++ (cfl2p ++ wl2p)]; regroup to the right-leaning
       spine of the RHS. *)
    rewrite <- app_assoc.
    rewrite <- app_assoc.
    reflexivity.
  Qed.

  (* Symmetric for [sc_N21] (= splice [r1] over [sc_N2]). *)
  Local Lemma sc_links_N21 :
    nt_links sc_N21
      = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12 ++ cfl2 ++ cwl2s ++ cfl1p ++ wl1p.
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)).
    change (map crw1' (filter P (nt_links sc_N2)) ++ cfl1p ++ wl1p
           = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12 ++ cfl2 ++ cwl2s ++ cfl1p ++ wl1p).
    rewrite sc_links_N2.
    rewrite filter_app.
    rewrite filter_app.
    rewrite map_app.
    rewrite map_app.
    (* LHS: map crw1' (filter P (map crw2' Lk2)) ++ map crw1' (filter P cfl2)
              ++ map crw1' (filter P wl2) ++ cfl1p ++ wl1p *)
    assert (Ht1 : map crw1' (filter P (map crw2' Lk2))
                  = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12).
    { rewrite filter_map_crw2'_wb1.
      rewrite map_map.
      unfold Lk2.
      rewrite filter_comm_link.
      rewrite filter_fusion_link.
      unfold Lk12, P.
      apply map_ptw_link.
      intros l Hl.
      exact (crw1'_crw2'_eq l). }
    rewrite Ht1.
    assert (Ht2 : map crw1' (filter P cfl2) = cfl2).
    { unfold P.
      rewrite <- filter_fusion_link.
      rewrite filter_cfl2_mm_ab.
      rewrite filter_cfl2_wb1.
      rewrite map_crw1'_cfl2.
      reflexivity. }
    rewrite Ht2.
    assert (Ht3 : map crw1' (filter P wl2) = cwl2s).
    { unfold P, cwl2s. reflexivity. }
    rewrite Ht3.
    (* Regroup the LHS to the right-leaning spine of the RHS (as in
       [sc_links_N12]). *)
    rewrite <- app_assoc.
    rewrite <- app_assoc.
    reflexivity.
  Qed.

  (* --- Fresh-block map equalities --- *)

  (* A fresh id of [N] (relative to the [r1] RHS) is mapped by [comm_map] to
     the corresponding fresh id of [sc_N2] (relative to the [r1] RHS). *)
  Local Lemma cm_fresh1 (x : nat) (Hx : In x (map fst (nt_agents (ru_rhs r1)))) :
    comm_map sc_M sc_M1 sc_M2 (fresh_id A N x) = fresh_id A sc_N2 x.
  Proof.
    apply (proj1 (in_map_iff fst (nt_agents (ru_rhs r1)) x)) in Hx.
    destruct Hx as [q [Hqx Hqin]].
    subst x.
    assert (Hle : fresh_id A N (fst q) <= sc_M1). { exact (sc_M1_ge_fresh1 q Hqin). }
    assert (Hgt : sc_M < fresh_id A N (fst q)). { exact (fresh_id_gt_scM (fst q)). }
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst q))
               = shift sc_M2 sc_M (fresh_id A N (fst q))).
    { apply cm_r1. exact Hgt. exact Hle. }
    rewrite Hcm.
    unfold fresh_id, sc_M, sc_M2.
    assert (Harg : max_agent_id A N + 1 + fst q = fst q + max_agent_id A N + 1). { lia. }
    rewrite Harg.
    change (shift sc_M2 sc_M (fst q + sc_M + 1) = sc_M2 + 1 + fst q).
    rewrite (shift_r1 (fst q)).
    unfold sc_M2.
    lia.
  Qed.

  (* [cm_pair_link] sends the [r1] fresh links (freshened rel. [N]) to the
     [r1] fresh links freshened rel. [sc_N2] (= [fl1p]). *)
  Local Lemma map_cm_fl1 : map cm_pair_link fl1 = fl1p.
  Proof.
    unfold fl1, fl1p.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    assert (Hx : In x (map fst (nt_agents (ru_rhs r1)))).
    { apply (proj1 (has_agent_In A (ru_rhs r1) x)).
      exact (proj1 (wf_links Hr1 x y u v Hl)). }
    assert (Hy : In y (map fst (nt_agents (ru_rhs r1)))).
    { apply (proj1 (has_agent_In A (ru_rhs r1) y)).
      exact (proj1 (proj2 (wf_links Hr1 x y u v Hl))). }
    assert (Hcx : cm_pair_link ((fresh_id A N x, u), (fresh_id A N y, v))
             = ((fresh_id A sc_N2 x, u), (fresh_id A sc_N2 y, v))).
    { unfold cm_pair_link.
      simpl.
      assert (H1 : comm_map sc_M sc_M1 sc_M2 (fresh_id A N x) = fresh_id A sc_N2 x).
      { apply cm_fresh1. exact Hx. }
      assert (H2 : comm_map sc_M sc_M1 sc_M2 (fresh_id A N y) = fresh_id A sc_N2 y).
      { apply cm_fresh1. exact Hy. }
      rewrite H1, H2.
      reflexivity. }
    exact Hcx.
  Qed.

  (* A fresh id of [sc_N1] is strictly above [sc_M1]. *)
  Local Lemma fresh_id_scN1_gt_scM1 (x : nat) : fresh_id A sc_N1 x > sc_M1.
  Proof.
    unfold fresh_id, sc_M1. lia.
  Qed.

  (* A fresh id of [sc_N1] (relative to the [r2] RHS) is mapped by [comm_map]
     to the corresponding fresh id of [N] (relative to the [r2] RHS). No
     premise is needed: such ids are above [sc_M1] by construction. *)
  Local Lemma cm_fresh2p (x : nat) :
    comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 x) = fresh_id A N x.
  Proof.
    assert (Hgt : fresh_id A sc_N1 x > sc_M1). { exact (fresh_id_scN1_gt_scM1 x). }
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 x)
               = shift sc_M sc_M1 (fresh_id A sc_N1 x)).
    { apply cm_r2. exact Hgt. }
    rewrite Hcm.
    unfold fresh_id, sc_M, sc_M1.
    assert (Harg : max_agent_id A sc_N1 + 1 + x = x + max_agent_id A sc_N1 + 1). { lia. }
    rewrite Harg.
    change (shift sc_M sc_M1 (x + sc_M1 + 1) = sc_M + 1 + x).
    rewrite (shift_r2 x).
    unfold sc_M.
    lia.
  Qed.

  (* [cm_pair_link] sends the [r2] fresh links (freshened rel. [sc_N1]) back
     to the [r2] fresh links freshened rel. [N] (= [fl2]). *)
  Local Lemma map_cm_fl2p : map cm_pair_link fl2p = fl2.
  Proof.
    unfold fl2p, fl2.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    assert (Hcx : cm_pair_link ((fresh_id A sc_N1 x, u), (fresh_id A sc_N1 y, v))
             = ((fresh_id A N x, u), (fresh_id A N y, v))).
    { unfold cm_pair_link.
      simpl.
      assert (H1 : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 x) = fresh_id A N x).
      { exact (cm_fresh2p x). }
      assert (H2 : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 y) = fresh_id A N y).
      { exact (cm_fresh2p y). }
      rewrite H1, H2.
      reflexivity. }
    exact Hcx.
  Qed.

  (* --- The crux: renaming commutes with the two rewirings on kept links --- *)

  (* Endpoint-level versions of the four rewire maps. *)
  Local Definition rw1e  (e : port_ref) : port_ref := rewire_endpoint A Ar N a b r1 e.
  Local Definition rw2e  (e : port_ref) : port_ref := rewire_endpoint A Ar sc_N1 c d r2 e.
  Local Definition rw1'e (e : port_ref) : port_ref := rewire_endpoint A Ar sc_N2 a b r1 e.
  Local Definition rw2'e (e : port_ref) : port_ref := rewire_endpoint A Ar N c d r2 e.

  (* [rewire_endpoint] is the identity off its two agents, for any net. *)
  Local Lemma rewire_endpoint_fixed_net (M : Net A) (a1 a2 : nat) (r : Rule A) (x : nat) (p : nat)
        (Hx1 : x <> a1) (Hx2 : x <> a2) :
    rewire_endpoint A Ar M a1 a2 r (x, p) = (x, p).
  Proof.
    unfold rewire_endpoint.
    destruct (Nat.eqb x a1) eqn:H1.
    - exfalso. apply (proj1 (Nat.eqb_eq x a1)) in H1. apply Hx1. exact H1.
    - destruct (Nat.eqb x a2) eqn:H2.
      + exfalso. apply (proj1 (Nat.eqb_eq x a2)) in H2. apply Hx2. exact H2.
      + reflexivity.
  Qed.

  (* The agent of an endpoint of a link of [N] is an agent of [N]. *)
  Local Lemma kept_ep_agent (l : port_ref * port_ref) (Hln : In l (nt_links N)) (e : port_ref)
        (He : link_end l e) :
    has_agent A N (fst e).
  Proof.
    destruct l as [[lx lu] [ly lv]].
    destruct e as [x p].
    destruct He as [He1 | He2].
    - injection He1 as Hlx Hlu. subst lx. subst lu.
      exact (proj1 (wf_links Hwf x ly p lv Hln)).
    - injection He2 as Hly Hlv. subst ly. subst lv.
      exact (proj1 (proj2 (wf_links Hwf lx x lu p Hln))).
  Qed.

  (* The port of an endpoint of a link of [N] is bounded by the arity of the
     label of its agent. *)
  Local Lemma kept_ep_port (l : port_ref * port_ref) (Hln : In l (nt_links N)) (e : port_ref)
        (He : link_end l e) (la : A) (Hla : agent_label A N (fst e) = Some la) :
    snd e <= Ar la.
  Proof.
    destruct l as [[lx lu] [ly lv]].
    destruct e as [x p].
    destruct He as [He1 | He2].
    - injection He1 as Hlx Hlu. subst lx. subst lu.
      destruct (wf_links Hwf x ly p lv Hln) as [_ Hrest].
      destruct Hrest as [Hly Hw].
      destruct (agent_label A N ly) as [lb |] eqn:Hlbl.
      + exact (proj1 (Hw la lb Hla (eq_refl (Some lb)))).
      + exfalso. apply Hly. exact Hlbl.
    - injection He2 as Hly Hlv. subst ly. subst lv.
      destruct (wf_links Hwf lx x lu p Hln) as [Hlx Hrest].
      destruct Hrest as [_ Hw].
      destruct (agent_label A N lx) as [lb |] eqn:Hlbl.
      + exact (proj2 (Hw lb la (eq_refl (Some lb)) Hla)).
      + exfalso. apply Hlx. exact Hlbl.
  Qed.

  (* An agent of [N] other than [a b] survives in [sc_N1], hence is bounded
     by [sc_M1]. *)
  Local Lemma surv_scN1 (x : nat) (Hx : has_agent A N x) (Hxa : x <> a) (Hxb : x <> b) :
    x <= sc_M1.
  Proof.
    apply (proj1 (has_agent_In A N x)) in Hx.
    apply (proj1 (in_map_iff fst (nt_agents N) x)) in Hx.
    destruct Hx as [q [Hqx Hqin]].
    subst x.
    assert (Hqf : In q (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N))).
    { apply (proj2 (filter_In (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) q (nt_agents N))).
      split.
      - exact Hqin.
      - assert (Hna : negb (Nat.eqb (fst q) a) = true).
        { destruct (Nat.eqb (fst q) a) eqn:Hb.
          + exfalso. apply (proj1 (Nat.eqb_eq (fst q) a)) in Hb. apply Hxa. exact Hb.
          + reflexivity. }
        assert (Hnb : negb (Nat.eqb (fst q) b) = true).
        { destruct (Nat.eqb (fst q) b) eqn:Hb.
          + exfalso. apply (proj1 (Nat.eqb_eq (fst q) b)) in Hb. apply Hxb. exact Hb.
          + reflexivity. }
        rewrite Hna, Hnb.
        simpl.
        reflexivity. }
    assert (HxN1 : In (fst q) (map fst (nt_agents sc_N1))).
    { change (In (fst q) (map fst (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)
                                     ++ map (fun p : nat * A => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r1))))).
      rewrite map_app.
      apply in_or_app. left.
      apply (proj2 (in_map_iff fst (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)) (fst q))).
      exists q.
      split.
      - reflexivity.
      - exact Hqf. }
    apply (agent_id_le_max_agent_id A sc_N1 (fst q)).
    apply (proj2 (has_agent_In A sc_N1 (fst q))).
    exact HxN1.
  Qed.

  (* The connection at an in-range boundary position [i] of [r] that is
     incident to a kept link [l] (one that survives both splices, hence not
     wire-bound for [r]) is a **hand-off**, not a wire: a wire would make [l]
     incident to a wire-boundary port of [r], contradicting [Hwb]. The
     hand-off port is a free port of the RHS (it occurs in [agent_flat], a
     permutation of the RHS interface). This is the per-endpoint ingredient of
     [crux_ep] for boundary endpoints. *)
  Local Lemma crux_conn_handoff (l : port_ref * port_ref)
        (r : Rule A) (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
        (Hrhs : well_formed A Ar (ru_rhs r))
        (a1 a2 : nat) (Hwb : link_incident_wire_bound A Ar a1 a2 r l = false)
        (e : port_ref) (He : link_end l e)
        (i : nat) (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
        (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = Some i) :
    exists cc pr, conn_of_bound A (ru_conn r) i = Some cc
                /\ handoff_port A cc = Some pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r))).
  Proof.
    destruct (conn_of_bound A (ru_conn r) i) as [cc|] eqn:Hcb.
    - (* The connection at [i] is a hand-off, not a wire. *)
      assert (Hfind : In cc (ru_conn r) /\ conn_contains_bound A cc i = true).
      { unfold conn_of_bound in Hcb.
        exact (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r) Hcb). }
      assert (Hnotwire : is_wire_conn A cc = false).
      { apply (not_true_is_false (is_wire_conn A cc)).
        intro Hw.
        assert (Hwbp : is_wire_bound_pos A Ar a1 a2 r e = true).
        { rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r i e Hpos cc Hcb).
          exact Hw. }
        assert (Hwb' : link_incident_wire_bound A Ar a1 a2 r l = true).
        { exact (link_incident_wire_bound_end A Ar a1 a2 r l e He Hwbp). }
        rewrite Hwb' in Hwb.
        simpl in Hwb.
        discriminate Hwb. }
      destruct (handoff_port A cc) as [pr|] eqn:Hhp.
      + (* hand-off: [cc] carries the hand-off port [pr]. *)
        exists cc, pr.
        split; [reflexivity | ].
        split; [exact Hhp | ].
        assert (Hflat : In pr (agent_flat A (ru_conn r))).
        { exact (handoff_port_in_agent_flat A (ru_conn r) cc pr (proj1 Hfind) Hhp). }
        assert (Hin : In pr (interface A Ar (ru_rhs r))).
        { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)).
          exact Hflat. }
        assert (Hfree : is_free A Ar (ru_rhs r) pr).
        { exact (interface_free A Ar (ru_rhs r) Hrhs pr Hin). }
        destruct Hfree as [la [Hal _]].
        apply (proj2 (in_map_iff fst (nt_agents (ru_rhs r)) (fst pr))).
        exists (fst pr, la).
        split.
        * reflexivity.
        * exact (agent_label_Some_In A (ru_rhs r) (fst pr) la Hal).
      + (* wire: contradicts [Hnotwire]. *)
        exfalso.
        assert (Hw : is_wire_conn A cc = true).
        { exact (handoff_port_None_wire A cc i (proj2 Hfind) Hhp). }
        rewrite Hw in Hnotwire.
        simpl in Hnotwire.
        discriminate Hnotwire.
    - (* No connection at an in-range position: impossible under [conn_valid]. *)
      exfalso.
      pose proof (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi) as [c' Hc'].
      destruct Hc' as [Hcb' _].
      rewrite Hcb' in Hcb.
      simpl in Hcb.
      discriminate Hcb.
  Qed.

  (* The crux, endpoint form: for a kept link [l] (one that survives both
     splices, [l] in [Lk12]) and one of its endpoints [e], renaming the agent
     of [rw2 (rw1 e)] yields the agent of [rw1' (rw2' e)], with the port
     unchanged on both sides. A boundary endpoint of a kept link is
     necessarily a hand-off (never a wire): a wire-boundary endpoint would
     make [l] incident to a wire-boundary port and drop it from [Lk12]. *)
  Local Lemma crux_ep (l : port_ref * port_ref) (Hl : In l Lk12) (e : port_ref) (He : link_end l e) :
    (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e))), snd (rw2e (rw1e e))) = rw1'e (rw2'e e).
  Proof.
    destruct e as [x p].
    (* Kept-link facts: [l] is a link of [N], not either fired main--main link,
       and incident to neither rule's wire-boundary ports. *)
    apply (proj1 (filter_In (fun k : port_ref * port_ref =>
           (negb (is_main_main_link a b k)
            && negb (link_incident_wire_bound A Ar a b r1 k))
           && (negb (is_main_main_link c d k)
            && negb (link_incident_wire_bound A Ar c d r2 k))) l (nt_links N))) in Hl.
    destruct Hl as [Hln HPl].
    apply (proj1 (andb_true_iff (negb (is_main_main_link a b l) && negb (link_incident_wire_bound A Ar a b r1 l))
                                (negb (is_main_main_link c d l) && negb (link_incident_wire_bound A Ar c d r2 l)))) in HPl.
    destruct HPl as [HP12 HP34].
    apply (proj1 (andb_true_iff (negb (is_main_main_link a b l)) (negb (link_incident_wire_bound A Ar a b r1 l)))) in HP12.
    destruct HP12 as [Hmab Hwb1].
    apply (proj1 (andb_true_iff (negb (is_main_main_link c d l)) (negb (link_incident_wire_bound A Ar c d r2 l)))) in HP34.
    destruct HP34 as [Hmcd Hwb2].
    apply (proj1 (negb_true_iff (is_main_main_link a b l))) in Hmab.
    apply (proj1 (negb_true_iff (is_main_main_link c d l))) in Hmcd.
    apply (proj1 (negb_true_iff (link_incident_wire_bound A Ar a b r1 l))) in Hwb1.
    apply (proj1 (negb_true_iff (link_incident_wire_bound A Ar c d r2 l))) in Hwb2.
    (* Case split on the agent of the endpoint. *)
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa.
      subst x.
      destruct (Nat.eqb p 0) eqn:Hpz.
      + (* p = 0: [l] touches (a, 0), hence [l] is the [a b] main--main link. *)
        exfalso.
        apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
        subst p.
        destruct l as [[lx lu] [ly lv]].
        destruct He as [He1 | He2].
        * injection He1 as Hlx Hlu. subst lx. subst lu.
          assert (Hhl : has_link A N (a, 0) (ly, lv)).
          { left. exact Hln. }
          assert (Heq : (b, 0) = (ly, lv)).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) (ly, lv) Hlink_ab Hhl). }
          injection Heq as Hly Hlv. subst ly. subst lv.
          simpl in Hmab.
          assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          assert (Hab_f : Nat.eqb a b = false).
          { destruct (Nat.eqb a b) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
            - reflexivity. }
          assert (Hba_f : Nat.eqb b a = false).
          { destruct (Nat.eqb b a) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
            - reflexivity. }
          rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
          simpl in Hmab.
          discriminate Hmab.
        * injection He2 as Hly Hlv. subst ly. subst lv.
          assert (Hhl : has_link A N (a, 0) (lx, lu)).
          { right. exact Hln. }
          assert (Heq : (b, 0) = (lx, lu)).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) (lx, lu) Hlink_ab Hhl). }
          injection Heq as Hlx Hlu. subst lx. subst lu.
          simpl in Hmab.
          assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          assert (Hab_f : Nat.eqb a b = false).
          { destruct (Nat.eqb a b) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
            - reflexivity. }
          assert (Hba_f : Nat.eqb b a = false).
          { destruct (Nat.eqb b a) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
            - reflexivity. }
          rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
          simpl in Hmab.
          discriminate Hmab.
      + (* 1 <= p *)
        assert (Hnz : p <> 0).
        { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
        assert (H1 : (1 <=? p) = true).
        { apply (proj2 (Nat.leb_le 1 p)). lia. }
        destruct (Nat.leb p (Ar (fst (ru_lhs r1)))) eqn:H2.
        * (* 1 <= p <= Ar (fst (ru_lhs r1)): in range. The connection at
             position [p - 1] is a hand-off (not a wire, else [l] would be
             wire-bound for [r1] and not in [Lk12]). *)
          assert (Hi : p - 1 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
          { apply (proj1 (Nat.leb_le 1 p)) in H1.
            apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r1))))) in H2.
            lia. }
          pose proof (crux_conn_handoff l r1 Hc1 Hr1 a b Hwb1 (a, p) He (p - 1) Hi
                      (bound_pos_of_a1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b p H1 H2))
               as [c1 [pra Hcha]].
          destruct Hcha as [Hlka [Hhoa Hia]].
          set (ia := fst pra).
          set (ipp := snd pra).
          assert (Hr1e : rw1e (a, p) = (fresh_id A N ia, ipp)).
          { unfold rw1e, rewire_endpoint.
            assert (Heqa : Nat.eqb a a = true).
            { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            rewrite Heqa, H1, H2.
            simpl.
            unfold rewire_at_bound.
            rewrite Hlka.
            simpl.
            rewrite Hhoa.
            simpl.
            unfold freshen_pr.
            reflexivity. }
          assert (Hr2e : rw2e (fresh_id A N ia, ipp) = (fresh_id A N ia, ipp)).
          { unfold rw2e.
            apply rewire_endpoint_fixed_net.
            - intro Heq.
              assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
              rewrite <- Heq in HcM.
              assert (Hgt : fresh_id A N ia > sc_M). { exact (fresh_id_gt_scM ia). }
              lia.
            - intro Heq.
              assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
              rewrite <- Heq in HdM.
              assert (Hgt : fresh_id A N ia > sc_M). { exact (fresh_id_gt_scM ia). }
              lia. }
          assert (Hr2'e : rw2'e (a, p) = (a, p)).
          { unfold rw2'e.
            apply rewire_endpoint_fixed.
            - exact Hac.
            - exact Had. }
          assert (Hr1'e : rw1'e (a, p) = (fresh_id A sc_N2 ia, ipp)).
          { unfold rw1'e, rewire_endpoint.
            assert (Heqa : Nat.eqb a a = true).
            { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            rewrite Heqa, H1, H2.
            simpl.
            unfold rewire_at_bound.
            rewrite Hlka.
            simpl.
            rewrite Hhoa.
            simpl.
            unfold freshen_pr.
            reflexivity. }
          assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N ia) = fresh_id A sc_N2 ia).
          { apply cm_fresh1. exact Hia. }
          rewrite Hr1e.
          rewrite Hr2e.
          rewrite Hr2'e.
          rewrite Hr1'e.
          exact (f_equal (fun q : nat => (q, ipp)) Hcm).
        * (* p > Ar (fst (ru_lhs r1)): contradicts the well-formedness bound. *)
          exfalso.
          assert (Hnot : ~ (p <= Ar (fst (ru_lhs r1)))).
          { intro Hle.
            assert (Ht : (p <=? Ar (fst (ru_lhs r1))) = true).
            { apply (proj2 (Nat.leb_le p (Ar (fst (ru_lhs r1))))). exact Hle. }
            assert (Hcontra : false = true).
            { exact (eq_trans (eq_sym H2) Ht). }
            discriminate Hcontra. }
          assert (Hle : p <= Ar (fst (ru_lhs r1))).
          { exact (kept_ep_port l Hln (a, p) He (fst (ru_lhs r1)) Hol1). }
          apply Hnot. exact Hle.
    - (* x <> a *)
      destruct (Nat.eqb x b) eqn:Hxb.
      + (* x = b *)
        apply (proj1 (Nat.eqb_eq x b)) in Hxb.
        subst x.
        destruct (Nat.eqb p 0) eqn:Hpz.
        * (* p = 0: [l] touches (b, 0), hence [l] is the [a b] main--main link. *)
          exfalso.
          apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
          subst p.
          destruct l as [[lx lu] [ly lv]].
          destruct He as [He1 | He2].
          { injection He1 as Hlx Hlu. subst lx. subst lu.
            assert (Hhl : has_link A N (b, 0) (ly, lv)).
            { left. exact Hln. }
            assert (Hhl0 : has_link A N (b, 0) (a, 0)).
            { exact (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab). }
            assert (Heq : (a, 0) = (ly, lv)).
            { exact (link_unique A Ar N Hwf (b, 0) (a, 0) (ly, lv) Hhl0 Hhl). }
            injection Heq as Hly Hlv. subst ly. subst lv.
            simpl in Hmab.
            assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
            assert (Hab_f : Nat.eqb a b = false).
            { destruct (Nat.eqb a b) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
              - reflexivity. }
            assert (Hba_f : Nat.eqb b a = false).
            { destruct (Nat.eqb b a) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
              - reflexivity. }
            rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
            simpl in Hmab.
            discriminate Hmab. }
          { injection He2 as Hly Hlv. subst ly. subst lv.
            assert (Hhl : has_link A N (b, 0) (lx, lu)).
            { right. exact Hln. }
            assert (Hhl0 : has_link A N (b, 0) (a, 0)).
            { exact (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab). }
            assert (Heq : (a, 0) = (lx, lu)).
            { exact (link_unique A Ar N Hwf (b, 0) (a, 0) (lx, lu) Hhl0 Hhl). }
            injection Heq as Hlx Hlu. subst lx. subst lu.
            simpl in Hmab.
            assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
            assert (Hab_f : Nat.eqb a b = false).
            { destruct (Nat.eqb a b) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
              - reflexivity. }
            assert (Hba_f : Nat.eqb b a = false).
            { destruct (Nat.eqb b a) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
              - reflexivity. }
            rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
            simpl in Hmab.
            discriminate Hmab. }
        * (* 1 <= p *)
          assert (Hnz : p <> 0).
          { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
          assert (H1 : (1 <=? p) = true).
          { apply (proj2 (Nat.leb_le 1 p)). lia. }
          destruct (Nat.leb p (Ar (snd (ru_lhs r1)))) eqn:H2.
          { (* 1 <= p <= Ar (snd (ru_lhs r1)): in range. The connection at
               position [Ar (fst (ru_lhs r1)) + (p - 1)] is a hand-off. *)
            assert (Hi : Ar (fst (ru_lhs r1)) + (p - 1) < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
            { apply (proj1 (Nat.leb_le 1 p)) in H1.
              apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r1))))) in H2.
              lia. }
            pose proof (crux_conn_handoff l r1 Hc1 Hr1 a b Hwb1 (b, p) He (Ar (fst (ru_lhs r1)) + (p - 1)) Hi
                        (bound_pos_of_a2 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b Hab p H1 H2))
                 as [c1 [prb Hchb]].
            destruct Hchb as [Hlkb [Hhob Hib]].
            set (ib := fst prb).
            set (ipp := snd prb).
            assert (Hr1e : rw1e (b, p) = (fresh_id A N ib, ipp)).
            { unfold rw1e, rewire_endpoint.
              assert (Heqb : Nat.eqb b b = true).
              { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
              assert (Heqba : Nat.eqb b a = false).
              { destruct (Nat.eqb b a) eqn:Hb.
                + exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
                + reflexivity. }
              rewrite Heqb, Heqba, H1, H2.
              simpl.
              unfold rewire_at_bound.
              rewrite Hlkb.
              simpl.
              rewrite Hhob.
              simpl.
              unfold freshen_pr.
              reflexivity. }
            assert (Hr2e : rw2e (fresh_id A N ib, ipp) = (fresh_id A N ib, ipp)).
            { unfold rw2e.
              apply rewire_endpoint_fixed_net.
              - intro Heq.
                assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
                rewrite <- Heq in HcM.
                assert (Hgt : fresh_id A N ib > sc_M). { exact (fresh_id_gt_scM ib). }
                lia.
              - intro Heq.
                assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
                rewrite <- Heq in HdM.
                assert (Hgt : fresh_id A N ib > sc_M). { exact (fresh_id_gt_scM ib). }
                lia. }
            assert (Hr2'e : rw2'e (b, p) = (b, p)).
            { unfold rw2'e.
              apply rewire_endpoint_fixed.
              - exact Hbc.
              - exact Hbd. }
            assert (Hr1'e : rw1'e (b, p) = (fresh_id A sc_N2 ib, ipp)).
            { unfold rw1'e, rewire_endpoint.
              assert (Heqb : Nat.eqb b b = true).
              { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
              assert (Heqba : Nat.eqb b a = false).
              { destruct (Nat.eqb b a) eqn:Hb.
                + exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
                + reflexivity. }
              rewrite Heqb, Heqba, H1, H2.
              simpl.
              unfold rewire_at_bound.
              rewrite Hlkb.
              simpl.
              rewrite Hhob.
              simpl.
              unfold freshen_pr.
              reflexivity. }
            assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N ib) = fresh_id A sc_N2 ib).
            { apply cm_fresh1. exact Hib. }
            rewrite Hr1e.
            rewrite Hr2e.
            rewrite Hr2'e.
            rewrite Hr1'e.
            exact (f_equal (fun q : nat => (q, ipp)) Hcm). }
          { (* p > Ar (snd (ru_lhs r1)): contradicts the well-formedness bound. *)
            exfalso.
            assert (Hnot : ~ (p <= Ar (snd (ru_lhs r1)))).
            { intro Hle.
              assert (Ht : (p <=? Ar (snd (ru_lhs r1))) = true).
              { apply (proj2 (Nat.leb_le p (Ar (snd (ru_lhs r1))))). exact Hle. }
              rewrite Ht in H2.
              discriminate H2. }
            assert (Hle : p <= Ar (snd (ru_lhs r1))).
            { exact (kept_ep_port l Hln (b, p) He (snd (ru_lhs r1)) Hol2). }
            apply Hnot. exact Hle. }
      + (* x <> b *)
        destruct (Nat.eqb x c) eqn:Hxc.
        * (* x = c *)
          apply (proj1 (Nat.eqb_eq x c)) in Hxc.
          subst x.
          destruct (Nat.eqb p 0) eqn:Hpz.
          { (* p = 0: [l] touches (c, 0), hence [l] is the [c d] main--main link. *)
            exfalso.
            apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
            subst p.
            destruct l as [[lx lu] [ly lv]].
            destruct He as [He1 | He2].
            { injection He1 as Hlx Hlu. subst lx. subst lu.
              assert (Hhl : has_link A N (c, 0) (ly, lv)).
              { left. exact Hln. }
              assert (Heq : (d, 0) = (ly, lv)).
              { exact (link_unique A Ar N Hwf (c, 0) (d, 0) (ly, lv) Hlink_cd Hhl). }
              injection Heq as Hly Hlv. subst ly. subst lv.
              simpl in Hmcd.
              assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
              assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
              assert (Hcd_f : Nat.eqb c d = false).
              { destruct (Nat.eqb c d) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                - reflexivity. }
              assert (Hdc_f : Nat.eqb d c = false).
              { destruct (Nat.eqb d c) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                - reflexivity. }
              rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
              simpl in Hmcd.
              discriminate Hmcd. }
            { injection He2 as Hly Hlv. subst ly. subst lv.
              assert (Hhl : has_link A N (c, 0) (lx, lu)).
              { right. exact Hln. }
              assert (Heq : (d, 0) = (lx, lu)).
              { exact (link_unique A Ar N Hwf (c, 0) (d, 0) (lx, lu) Hlink_cd Hhl). }
              injection Heq as Hlx Hlu. subst lx. subst lu.
              simpl in Hmcd.
              assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
              assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
              assert (Hcd_f : Nat.eqb c d = false).
              { destruct (Nat.eqb c d) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                - reflexivity. }
              assert (Hdc_f : Nat.eqb d c = false).
              { destruct (Nat.eqb d c) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                - reflexivity. }
              rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
              simpl in Hmcd.
              discriminate Hmcd. } }
          { (* 1 <= p *)
            assert (Hnz : p <> 0).
            { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
            assert (H1 : (1 <=? p) = true).
            { apply (proj2 (Nat.leb_le 1 p)). lia. }
            destruct (Nat.leb p (Ar (fst (ru_lhs r2)))) eqn:H2.
            { (* 1 <= p <= Ar (fst (ru_lhs r2)): in range. The connection at
                 position [p - 1] is a hand-off. *)
              assert (Hi : p - 1 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
              { apply (proj1 (Nat.leb_le 1 p)) in H1.
                apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r2))))) in H2.
                lia. }
              pose proof (crux_conn_handoff l r2 Hc2 Hr2 c d Hwb2 (c, p) He (p - 1) Hi
                          (bound_pos_of_a1 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d p H1 H2))
                   as [c2 [prc Hchc]].
              destruct Hchc as [Hlkc [Hhoc _]].
              set (ic := fst prc).
              set (ipc := snd prc).
              assert (Hr1e : rw1e (c, p) = (c, p)).
              { unfold rw1e.
                apply rewire_endpoint_fixed.
                - exact Hca.
                - exact Hcb. }
              assert (Hr2e : rw2e (c, p) = (fresh_id A sc_N1 ic, ipc)).
              { unfold rw2e, rewire_endpoint.
                assert (Heqc : Nat.eqb c c = true).
                { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                rewrite Heqc, H1, H2.
                simpl.
                unfold rewire_at_bound.
                rewrite Hlkc.
                simpl.
                rewrite Hhoc.
                simpl.
                unfold freshen_pr.
                reflexivity. }
              assert (Hr2'e : rw2'e (c, p) = (fresh_id A N ic, ipc)).
              { unfold rw2'e, rewire_endpoint.
                assert (Heqc : Nat.eqb c c = true).
                { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                rewrite Heqc, H1, H2.
                simpl.
                unfold rewire_at_bound.
                rewrite Hlkc.
                simpl.
                rewrite Hhoc.
                simpl.
                unfold freshen_pr.
                reflexivity. }
              assert (Hr1'e : rw1'e (fresh_id A N ic, ipc) = (fresh_id A N ic, ipc)).
              { unfold rw1'e.
                apply rewire_endpoint_fixed_net.
                - intro Heq.
                  assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
                  rewrite <- Heq in HaM.
                  assert (Hgt : fresh_id A N ic > sc_M). { exact (fresh_id_gt_scM ic). }
                  lia.
                - intro Heq.
                  assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
                  rewrite <- Heq in HbM.
                  assert (Hgt : fresh_id A N ic > sc_M). { exact (fresh_id_gt_scM ic). }
                  lia. }
              rewrite Hr1e.
              rewrite Hr2e.
              rewrite Hr2'e.
              rewrite Hr1'e.
              exact (f_equal (fun q : nat => (q, ipc)) (cm_fresh2p ic)). }
            { (* p > Ar (fst (ru_lhs r2)): contradicts the well-formedness bound. *)
              exfalso.
              assert (Hnot : ~ (p <= Ar (fst (ru_lhs r2)))).
              { intro Hle.
                assert (Ht : (p <=? Ar (fst (ru_lhs r2))) = true).
                { apply (proj2 (Nat.leb_le p (Ar (fst (ru_lhs r2))))). exact Hle. }
                rewrite Ht in H2.
                discriminate H2. }
              assert (Hle : p <= Ar (fst (ru_lhs r2))).
              { exact (kept_ep_port l Hln (c, p) He (fst (ru_lhs r2)) Hol3). }
              apply Hnot. exact Hle. } }
        * (* x <> c *)
          destruct (Nat.eqb x d) eqn:Hxd.
          { (* x = d *)
            apply (proj1 (Nat.eqb_eq x d)) in Hxd.
            subst x.
            destruct (Nat.eqb p 0) eqn:Hpz.
            { (* p = 0: [l] touches (d, 0), hence [l] is the [c d] main--main link. *)
              exfalso.
              apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
              subst p.
              destruct l as [[lx lu] [ly lv]].
              destruct He as [He1 | He2].
              { injection He1 as Hlx Hlu. subst lx. subst lu.
                assert (Hhl : has_link A N (d, 0) (ly, lv)).
                { left. exact Hln. }
                assert (Hhl0 : has_link A N (d, 0) (c, 0)).
                { exact (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd). }
                assert (Heq : (c, 0) = (ly, lv)).
                { exact (link_unique A Ar N Hwf (d, 0) (c, 0) (ly, lv) Hhl0 Hhl). }
                injection Heq as Hly Hlv. subst ly. subst lv.
                simpl in Hmcd.
                assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                assert (Hcd_f : Nat.eqb c d = false).
                { destruct (Nat.eqb c d) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                  - reflexivity. }
                assert (Hdc_f : Nat.eqb d c = false).
                { destruct (Nat.eqb d c) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                  - reflexivity. }
                rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
                simpl in Hmcd.
                discriminate Hmcd. }
              { injection He2 as Hly Hlv. subst ly. subst lv.
                assert (Hhl : has_link A N (d, 0) (lx, lu)).
                { right. exact Hln. }
                assert (Hhl0 : has_link A N (d, 0) (c, 0)).
                { exact (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd). }
                assert (Heq : (c, 0) = (lx, lu)).
                { exact (link_unique A Ar N Hwf (d, 0) (c, 0) (lx, lu) Hhl0 Hhl). }
                injection Heq as Hlx Hlu. subst lx. subst lu.
                simpl in Hmcd.
                assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                assert (Hcd_f : Nat.eqb c d = false).
                { destruct (Nat.eqb c d) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                  - reflexivity. }
                assert (Hdc_f : Nat.eqb d c = false).
                { destruct (Nat.eqb d c) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                  - reflexivity. }
                rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
                simpl in Hmcd.
                discriminate Hmcd. } }
            { (* 1 <= p *)
              assert (Hnz : p <> 0).
              { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
              assert (H1 : (1 <=? p) = true).
              { apply (proj2 (Nat.leb_le 1 p)). lia. }
              destruct (Nat.leb p (Ar (snd (ru_lhs r2)))) eqn:H2.
              { (* 1 <= p <= Ar (snd (ru_lhs r2)): in range. The connection at
                   position [Ar (fst (ru_lhs r2)) + (p - 1)] is a hand-off. *)
                assert (Hi : Ar (fst (ru_lhs r2)) + (p - 1) < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
                { apply (proj1 (Nat.leb_le 1 p)) in H1.
                  apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r2))))) in H2.
                  lia. }
                pose proof (crux_conn_handoff l r2 Hc2 Hr2 c d Hwb2 (d, p) He (Ar (fst (ru_lhs r2)) + (p - 1)) Hi
                            (bound_pos_of_a2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d Hcd p H1 H2))
                     as [c2 [prd Hchd]].
                destruct Hchd as [Hlkd [Hhod _]].
                set (id := fst prd).
                set (ipd := snd prd).
                assert (Hr1e : rw1e (d, p) = (d, p)).
                { unfold rw1e.
                  apply rewire_endpoint_fixed.
                  - exact Hda.
                  - exact Hdb. }
                assert (Hr2e : rw2e (d, p) = (fresh_id A sc_N1 id, ipd)).
                { unfold rw2e, rewire_endpoint.
                  assert (Heqd : Nat.eqb d d = true).
                  { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                  assert (Heqdc : Nat.eqb d c = false).
                  { destruct (Nat.eqb d c) eqn:Hb.
                    + exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                    + reflexivity. }
                  rewrite Heqd, Heqdc, H1, H2.
                  simpl.
                  unfold rewire_at_bound.
                  rewrite Hlkd.
                  simpl.
                  rewrite Hhod.
                  simpl.
                  unfold freshen_pr.
                  reflexivity. }
                assert (Hr2'e : rw2'e (d, p) = (fresh_id A N id, ipd)).
                { unfold rw2'e, rewire_endpoint.
                  assert (Heqd : Nat.eqb d d = true).
                  { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                  assert (Heqdc : Nat.eqb d c = false).
                  { destruct (Nat.eqb d c) eqn:Hb.
                    + exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                    + reflexivity. }
                  rewrite Heqd, Heqdc, H1, H2.
                  simpl.
                  unfold rewire_at_bound.
                  rewrite Hlkd.
                  simpl.
                  rewrite Hhod.
                  simpl.
                  unfold freshen_pr.
                  reflexivity. }
                assert (Hr1'e : rw1'e (fresh_id A N id, ipd) = (fresh_id A N id, ipd)).
                { unfold rw1'e.
                  apply rewire_endpoint_fixed_net.
                  - intro Heq.
                    assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
                    rewrite <- Heq in HaM.
                    assert (Hgt : fresh_id A N id > sc_M). { exact (fresh_id_gt_scM id). }
                    lia.
                  - intro Heq.
                    assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
                    rewrite <- Heq in HbM.
                    assert (Hgt : fresh_id A N id > sc_M). { exact (fresh_id_gt_scM id). }
                    lia. }
                rewrite Hr1e.
                rewrite Hr2e.
                rewrite Hr2'e.
                rewrite Hr1'e.
                exact (f_equal (fun q : nat => (q, ipd)) (cm_fresh2p id)). }
              { (* p > Ar (snd (ru_lhs r2)): contradicts the well-formedness bound. *)
                exfalso.
                assert (Hnot : ~ (p <= Ar (snd (ru_lhs r2)))).
                { intro Hle.
                  assert (Ht : (p <=? Ar (snd (ru_lhs r2))) = true).
                  { apply (proj2 (Nat.leb_le p (Ar (snd (ru_lhs r2))))). exact Hle. }
                  rewrite Ht in H2.
                  discriminate H2. }
                assert (Hle : p <= Ar (snd (ru_lhs r2))).
                { exact (kept_ep_port l Hln (d, p) He (snd (ru_lhs r2)) Hol4). }
                apply Hnot. exact Hle. } } }
          { (* x is none of [a b c d]: all four rewirings fix the endpoint. *)
            assert (Hne1 : x <> a).
            { intro Heq.
              assert (Ht : (x =? a) = true).
              { apply (proj2 (Nat.eqb_eq x a)). exact Heq. }
              rewrite Ht in Hxa.
              discriminate Hxa. }
            assert (Hne2 : x <> b).
            { intro Heq.
              assert (Ht : (x =? b) = true).
              { apply (proj2 (Nat.eqb_eq x b)). exact Heq. }
              rewrite Ht in Hxb.
              discriminate Hxb. }
            assert (Hne3 : x <> c).
            { intro Heq.
              assert (Ht : (x =? c) = true).
              { apply (proj2 (Nat.eqb_eq x c)). exact Heq. }
              rewrite Ht in Hxc.
              discriminate Hxc. }
            assert (Hne4 : x <> d).
            { intro Heq.
              assert (Ht : (x =? d) = true).
              { apply (proj2 (Nat.eqb_eq x d)). exact Heq. }
              rewrite Ht in Hxd.
              discriminate Hxd. }
            assert (Hr1e : rw1e (x, p) = (x, p)).
            { unfold rw1e.
              apply rewire_endpoint_fixed.
              - exact Hne1.
              - exact Hne2. }
            assert (Hr2e : rw2e (x, p) = (x, p)).
            { unfold rw2e.
              apply rewire_endpoint_fixed_net.
              - exact Hne3.
              - exact Hne4. }
            assert (Hr2'e : rw2'e (x, p) = (x, p)).
            { unfold rw2'e.
              apply rewire_endpoint_fixed.
              - exact Hne3.
              - exact Hne4. }
            assert (Hr1'e : rw1'e (x, p) = (x, p)).
            { unfold rw1'e.
              apply rewire_endpoint_fixed_net.
              - exact Hne1.
              - exact Hne2. }
            rewrite Hr1e.
            rewrite Hr2e.
            rewrite Hr2'e.
            rewrite Hr1'e.
            assert (HxM : x <= sc_M).
            { apply abcd_le_scM. exact (kept_ep_agent l Hln (x, p) He). }
            assert (HxM1 : x <= sc_M1).
            { apply surv_scN1.
              - exact (kept_ep_agent l Hln (x, p) He).
              - exact Hne1.
              - exact Hne2. }
            assert (Hcm : comm_map sc_M sc_M1 sc_M2 x = x).
            { apply cm_id. apply nat_le_min. exact HxM. exact HxM1. }
            exact (f_equal (fun q : nat => (q, p)) Hcm). }
  Qed.

  (* The link-level crux: a kept link, rewired by [r1] then [r2] and renamed by
     [comm_map], equals the same kept link rewired by [r2] then [r1]. This is
     the endpoint crux ([crux_ep]) applied to both endpoints and paired. *)
  Local Lemma sc_crux (l : port_ref * port_ref) (Hl : In l Lk12) :
    cm_pair_link (rw2 (rw1 l)) = rw1' (rw2' l).
  Proof.
    destruct l as [[x u] [y v]].
    set (e1 := (x, u)).
    set (e2 := (y, v)).
    unfold cm_pair_link, rw1, rw2, rw1', rw2', rewire_link.
    assert (H1 : (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e1))), snd (rw2e (rw1e e1))) = rw1'e (rw2'e e1)).
    { apply (crux_ep ((x, u), (y, v)) Hl e1). left. reflexivity. }
    assert (H2 : (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e2))), snd (rw2e (rw1e e2))) = rw1'e (rw2'e e2)).
    { apply (crux_ep ((x, u), (y, v)) Hl e2). right. reflexivity. }
    exact (eq_trans
             (f_equal (fun q : port_ref => (q, (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e2))), snd (rw2e (rw1e e2))))) H1)
             (f_equal (fun r : port_ref => (rw1'e (rw2'e e1), r)) H2)).
  Qed.

  (* --- Wire-link characterization --- *)

  (* The [r2] wire resolution of a port [f] in [N], bounded by [sc_bb2] steps. *)
  Local Definition r2res (f : port_ref) : option port_ref :=
    resolve_wire_endpoint A Ar N c d r2 sc_bb2 f.

  (* The [r2] wire jump: the resolved external endpoint of the other side of the
     [r2] wire containing [f] (when [f] is [r2] wire-bound). *)
  Local Definition r2_jump (f : port_ref) : option port_ref :=
    match wire_partner_of A Ar c d r2 f with
    | Some f' => r2res f'
    | None => None
    end.

  (* A port [p] of [N] (outside [c d]) is not an endpoint of any fresh link of
     [sc_N2]: fresh links carry freshened ids, strictly above [sc_M]. *)
  Local Lemma sc_p_not_in_cfl2 (p : port_ref) (Hp : has_agent A N (fst p)) :
    forall l, In l cfl2 -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    unfold cfl2 in Hl.
    apply (proj1 (in_map_iff (fun l0 : port_ref * port_ref => mk_link (freshen_pr A N (fst l0)) (freshen_pr A N (snd l0))) (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l0 [Hl0 Hle']].
    subst l.
    destruct p as [pa pp].
    assert (Hpa : pa <= max_agent_id A N).
    { apply (proj1 (has_agent_In A N pa)) in Hp as Hin.
      apply (list_max_upper_bound (map fst (nt_agents N)) pa Hin). }
    unfold link_end in Hle.
    destruct Hle as [Hle|Hle].
    { (* p = fst (mk_link e1 e2) *)
      set (e1 := freshen_pr A N (fst l0)).
      set (e2 := freshen_pr A N (snd l0)).
      change (fst (mk_link e1 e2) = (pa, pp)) in Hle.
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (fst l0))).
        { exact (fresh_id_gt_max A N (fst (fst l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (fst l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (fst l0))) (max_agent_id A N) (fresh_id A N (fst (fst l0))) Hpa Hlt).
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (snd l0))).
        { exact (fresh_id_gt_max A N (fst (snd l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (snd l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (snd l0))) (max_agent_id A N) (fresh_id A N (fst (snd l0))) Hpa Hlt).
    }
    { (* p = snd (mk_link e1 e2) *)
      set (e1 := freshen_pr A N (fst l0)).
      set (e2 := freshen_pr A N (snd l0)).
      change (snd (mk_link e1 e2) = (pa, pp)) in Hle.
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (snd l0))).
        { exact (fresh_id_gt_max A N (fst (snd l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (snd l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (snd l0))) (max_agent_id A N) (fresh_id A N (fst (snd l0))) Hpa Hlt).
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (fst l0))).
        { exact (fresh_id_gt_max A N (fst (fst l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (fst l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (fst l0))) (max_agent_id A N) (fresh_id A N (fst (fst l0))) Hpa Hlt).
    }
  Qed.

  (* [rewire_endpoint] either fixes its input or redirects it to a freshened
     RHS port: there is no third possibility. *)
  Local Lemma rewire_endpoint_char (M : Net A) (a1 a2 : nat) (r : Rule A) (e : port_ref) :
    rewire_endpoint A Ar M a1 a2 r e = e
    \/ exists pr, rewire_endpoint A Ar M a1 a2 r e = freshen_pr A M pr.
  Proof.
    unfold rewire_endpoint.
    destruct e as [x p].
    destruct (Nat.eqb x a1) eqn:H1.
    { destruct (Nat.leb 1 p) eqn:Hlo.
      { destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
        { change (rewire_at_bound A Ar M r (p - 1) (x, p) = (x, p)
                 \/ exists pr, rewire_at_bound A Ar M r (p - 1) (x, p) = freshen_pr A M pr).
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r) (p - 1)) as [cc|].
          { destruct (handoff_port A cc) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { left. reflexivity. } }
      { left. reflexivity. } }
    { destruct (Nat.eqb x a2) eqn:H2.
      { destruct (Nat.leb 1 p) eqn:Hlo.
        { destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
          { change (rewire_at_bound A Ar M r (Ar (fst (ru_lhs r)) + (p - 1)) (x, p) = (x, p)
                   \/ exists pr, rewire_at_bound A Ar M r (Ar (fst (ru_lhs r)) + (p - 1)) (x, p) = freshen_pr A M pr).
            unfold rewire_at_bound.
            destruct (conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1))) as [cc|].
            { destruct (handoff_port A cc) as [pr|].
              { right. exists pr. reflexivity. }
              { left. reflexivity. } }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { left. reflexivity. } }
      { left. reflexivity. } }
  Qed.

  (* [rw2'e] is injective onto non-fresh ports: if it maps [x] to [p] and [p]
     is not a freshened port, then [x = p] (the only non-identity branch of
     [rewire_endpoint] lands on a freshened port). *)
  Local Lemma rw2'e_inj (x : port_ref) (p : port_ref)
        (Hpe : rw2'e x = p) (Hpf : fst p <= max_agent_id A N) :
    x = p.
  Proof.
    unfold rw2'e in Hpe.
    destruct (rewire_endpoint_char N c d r2 x) as [Hsame | [pr Hfresh]].
    { rewrite Hsame in Hpe. exact Hpe. }
    { rewrite Hfresh in Hpe.
      unfold freshen_pr in Hpe.
      destruct p as [pa pp].
      injection Hpe as Hpa Hpp.
      assert (Hgt : max_agent_id A N < fresh_id A N (fst pr)).
      { exact (fresh_id_gt_max A N (fst pr)). }
      rewrite <- Hpa in Hpf.
      exfalso.
      apply (Nat.lt_irrefl (fresh_id A N (fst pr))).
      apply (Nat.le_lt_trans (fresh_id A N (fst pr)) (max_agent_id A N) (fresh_id A N (fst pr)) Hpf Hgt). }
  Qed.

  (* If [p] is an end of [mk_link e1 e2], then [p] is [e1] or [e2]. (Distinct
     from the top-level [mk_link_ends], which states both ends are link-ends.) *)
  Local Lemma mk_link_ends_case (e1 e2 p : port_ref) :
    link_end (mk_link e1 e2) p -> e1 = p \/ e2 = p.
  Proof.
    intros Hle.
    destruct (PortRefOrder.leb e1 e2) eqn:Hord.
    { (* mk_link e1 e2 = (e1, e2) *)
      assert (Hml : mk_link e1 e2 = (e1, e2)).
      { unfold mk_link. rewrite Hord. simpl. reflexivity. }
      rewrite Hml in Hle.
      unfold link_end in Hle.
      destruct Hle as [Hle|Hle].
      { left. exact Hle. }
      { right. exact Hle. } }
    { (* mk_link e1 e2 = (e2, e1) *)
      assert (Hml : mk_link e1 e2 = (e2, e1)).
      { unfold mk_link. rewrite Hord. simpl. reflexivity. }
      rewrite Hml in Hle.
      unfold link_end in Hle.
      destruct Hle as [Hle|Hle].
      { right. exact Hle. }
      { left. exact Hle. } }
  Qed.

  (* [far_endpoint_in] returns [None] exactly when no link of the list is
     incident to the port. *)
  Local Lemma far_endpoint_in_None_char (links : list (port_ref * port_ref)) (p : port_ref) :
    far_endpoint_in A links p = None -> forall l, In l links -> ~ link_end l p.
  Proof.
    induction links as [|h t IH].
    - intros Hnone l Hl Hle. inversion Hl.
    - intros Hnone l Hl Hle.
      destruct (link_end_b h p) eqn:Hheb.
      { (* h incident to p: the scan returns Some, not None *)
        exfalso.
        unfold far_endpoint_in in Hnone.
        simpl in Hnone.
        rewrite Hheb in Hnone.
        simpl in Hnone.
        destruct h as [f1 f2].
        destruct (port_ref_eqb f1 p) eqn:Hfe.
        { change (Some f2 = None) in Hnone. inversion Hnone. }
        { change (Some f1 = None) in Hnone. inversion Hnone. } }
      { (* h not incident: continue on t *)
        unfold far_endpoint_in in Hnone.
        simpl in Hnone.
        rewrite Hheb in Hnone.
        simpl in Hnone.
        change (far_endpoint_in A t p = None) in Hnone.
        specialize (IH Hnone) as Hrest.
        destruct Hl as [Hlh|Hlt].
        { exfalso.
          subst l.
          apply (proj2 (link_end_b_spec h p)) in Hle.
          rewrite Hheb in Hle.
          discriminate Hle. }
        { exfalso. apply (Hrest l Hlt Hle). } }
  Qed.

  (* An agent id of [N] is at most [max_agent_id A N] (hence not fresh). *)
  Local Lemma sc_pf (p : port_ref) (Hp : has_agent A N (fst p)) :
    fst p <= max_agent_id A N.
  Proof.
    apply (proj1 (has_agent_In A N (fst p))) in Hp as Hin.
    apply (list_max_upper_bound (map fst (nt_agents N)) (fst p) Hin).
  Qed.

  (* If [p] is an end of some link of [N], then [far_endpoint A N p] is not
     [None] (the scan finds that link). *)
  Local Lemma far_endpoint_Some_when_link (l : port_ref * port_ref) (Hl : In l (nt_links N))
        (p : port_ref) (Hle : link_end l p) :
    far_endpoint A N p <> None.
  Proof.
    intro Hnone.
    unfold far_endpoint in Hnone.
    exact (far_endpoint_in_None_char (nt_links N) p Hnone l Hl Hle).
  Qed.

  (* If no link of [links] is incident to [p], then the scan returns [None]
     (the converse of [far_endpoint_in_None_char]). *)
  Local Lemma far_endpoint_in_None_when_no_link (links : list (port_ref * port_ref)) (p : port_ref) :
    (forall l, In l links -> ~ link_end l p) -> far_endpoint_in A links p = None.
  Proof.
    induction links as [|h t IH].
    - intro Hnl. reflexivity.
    - intro Hnl.
      destruct (link_end_b h p) eqn:Hheb.
      { (* h incident to p: contradicts the hypothesis *)
        exfalso.
        apply (proj1 (link_end_b_spec h p)) in Hheb.
        apply (Hnl h).
        { left. reflexivity. }
        { exact Hheb. } }
      { (* h not incident: the scan continues on t *)
        simpl. rewrite Hheb. simpl.
        apply IH.
        intros l Hl Hle.
        apply (Hnl l).
        { right. exact Hl. }
        { exact Hle. } }
  Qed.

  (* If [l] is the unique link of [links] incident to [p] and its other end is
     [q] ([p <> q]), then the scan returns [Some q]. *)
  Local Lemma far_endpoint_in_Some_of_unique (links : list (port_ref * port_ref)) (p q : port_ref) (Hpq : p <> q) :
    (exists l, In l links /\ link_end l p /\ link_end l q /\
      (forall l', In l' links -> link_end l' p -> l' = l)) ->
    far_endpoint_in A links p = Some q.
  Proof.
    intro H.
    destruct H as [l [Hl [Hlp [Hlq Huniq]]]].
    induction links as [|h t IH].
    - exfalso. exact Hl.
    - destruct (link_end_b h p) eqn:Hheb.
      { (* h incident to p: h = l *)
        assert (Hhl : h = l).
        { apply Huniq.
          { exact (or_introl eq_refl). }
          { apply (proj1 (link_end_b_spec h p)). exact Hheb. } }
        subst l.
        simpl. rewrite Hheb. simpl.
        destruct h as [f1 f2].
        destruct (port_ref_eqb f1 p) eqn:Hfe.
        { (* f1 = p: the far endpoint is f2, which must be q *)
          apply (proj1 (port_ref_eqb_spec f1 p)) in Hfe. subst f1.
          unfold link_end in Hlq. simpl in Hlq.
          destruct Hlq as [Hlq|Hlq].
          { exfalso. apply Hpq. exact Hlq. }
          { subst f2. reflexivity. } }
        { (* f1 <> p: the far endpoint is f1, which must be q *)
          simpl in Hlp.
          destruct Hlp as [Hlp|Hlp].
          { exfalso.
            apply (proj2 (port_ref_eqb_spec f1 p)) in Hlp.
            rewrite Hlp in Hfe. discriminate Hfe. }
          { simpl in Hlq.
            destruct Hlq as [Hlq|Hlq].
            { subst q. reflexivity. }
            { exfalso. apply Hpq. rewrite Hlp in Hlq. exact Hlq. } } } }
      { (* h not incident: the scan continues on t *)
        simpl. rewrite Hheb. simpl.
        apply IH.
        { (* In l t: from Hl : In l (h :: t), since h <> l *)
          apply (proj1 (in_app_iff (h :: nil) t l)) in Hl.
          destruct Hl as [Hl1|Hl2].
          { change (h = l \/ In l nil) in Hl1.
            destruct Hl1 as [Hl1|Hl1].
            { subst l.
              apply (proj2 (link_end_b_spec h p)) in Hlp.
              rewrite Hlp in Hheb. discriminate Hheb. }
            { exfalso. exact Hl1. } }
          { exact Hl2. } }
        { (* forall l', In l' t -> link_end l' p -> l' = l *)
          intros l' Hl' Hl'p.
          apply Huniq.
          { apply (proj2 (in_app_iff (h :: nil) t l')). right. exact Hl'. }
          { exact Hl'p. } } }
  Qed.

  (* An end of a materialized [r2] wire link is a link-end of [N]: each wire
     link joins two resolved external endpoints, and each such endpoint is a
     link-end of [N]. *)
  Local Lemma wl2_ends_in_N (l : port_ref * port_ref) (Hl : In l wl2) (p : port_ref)
        (Hle : link_end l p) :
    exists li, In li (nt_links N) /\ link_end li p.
  Proof.
    set (F := fun cc : connection A =>
           match wire_link A Ar N c d r2 cc with
           | None => nil
           | Some l' => l' :: nil
           end).
    unfold wl2, wire_links in Hl.
    change (In l (remove_dup_links (flat_map F (ru_conn r2)))) in Hl.
    assert (Hl1 : In l (flat_map F (ru_conn r2))).
    { exact (In_remove_dup_links l (flat_map F (ru_conn r2)) Hl). }
    assert (Hl2 : exists cc, In cc (ru_conn r2) /\ In l (F cc)).
    { exact (proj1 (in_flat_map F (ru_conn r2) l) Hl1). }
    destruct Hl2 as [cc [Hc Hlin]].
    unfold F in Hlin.
    destruct (wire_link A Ar N c d r2 cc) as [wlk|] eqn:Hwl.
    { (* Some: F cc = wlk :: nil: l is the materialized wire link *)
      destruct Hlin as [Hlin|Hlin].
      { (* Hlin : l = wlk *)
        subst l.
        set (aa := Ar (fst (ru_lhs r2))).
        set (ab := Ar (snd (ru_lhs r2))).
        set (Hchar := wire_link_Some_char A Ar N c d r2 cc wlk Hwl).
        destruct Hchar as [i [j [qi [qj Hrest]]]].
        destruct Hrest as [Hwp [Hqi [Hqj [Hlqj [Hbqi Hbqj]]]]].
        rewrite Hlqj in Hle.
        apply (mk_link_ends_case qi qj p) in Hle.
        destruct Hle as [Hle|Hle].
        { subst p.
          exact (resolve_wire_endpoint_Some_in_N A Ar N c d r2 (aa + ab) (bound_port_of_pos aa ab c d i) qi Hqi). }
        { subst p.
          exact (resolve_wire_endpoint_Some_in_N A Ar N c d r2 (aa + ab) (bound_port_of_pos aa ab c d j) qj Hqj). } }
      { inversion Hlin. } }
    { (* None: F cc = nil: l is in no list *)
      inversion Hlin. }
  Qed.

  (* If [p] is an end of no link of [N], then it is an end of no materialized
     [r2] wire link. *)
  Local Lemma sc_p_not_in_wl2 (p : port_ref) (Hnone : far_endpoint A N p = None) :
    forall l, In l wl2 -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    pose proof (wl2_ends_in_N l Hl p Hle) as Hw.
    destruct Hw as [li [Hli Hlei]].
    exfalso.
    apply (far_endpoint_Some_when_link li Hli p Hlei) in Hnone.
    contradiction Hnone.
  Qed.

  (* If [p] (an agent port of [N] outside [c d]) is an end of no link of [N],
     then it is an end of no link of [sc_N2]: the kept block only rewires
     ([rw2'e] is injective off fresh ports), the fresh block carries freshened
     ids, and the wire block's ends are link-ends of [N]. *)
  Local Lemma sc_p_no_link_when_none (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpc : fst p <> c) (Hpd : fst p <> d)
        (Hnone : far_endpoint A N p = None) :
    forall l, In l (nt_links sc_N2) -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    rewrite sc_links_N2 in Hl.
    apply (proj1 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l)) in Hl.
    destruct Hl as [Hl1 | Hl23].
    { (* l in map crw2' Lk2 *)
      set (Pk2 := fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)).
      apply (proj1 (in_map_iff crw2' Lk2 l)) in Hl1.
      destruct Hl1 as [l0 [Hrw Hl0]].
      subst l.
      unfold crw2' in Hle.
      unfold rw2' in Hle.
      unfold rewire_link in Hle.
      simpl in Hle.
      assert (Hep : rw2'e (fst l0) = p \/ rw2'e (snd l0) = p).
      { apply (mk_link_ends_case (rw2'e (fst l0)) (rw2'e (snd l0)) p) in Hle.
        tauto. }
      destruct Hep as [Hep|Hep].
      { assert (Hl0p : link_end l0 p). { left. exact (rw2'e_inj (fst l0) p Hep (sc_pf p Hp)). }
        assert (Hl0N : In l0 (nt_links N)).
        { apply (proj1 (filter_In Pk2 l0 (nt_links N))) in Hl0. exact (proj1 Hl0). }
        exfalso.
        apply (far_endpoint_Some_when_link l0 Hl0N p Hl0p) in Hnone.
        contradiction Hnone. }
      { assert (Hl0p : link_end l0 p). { right. exact (rw2'e_inj (snd l0) p Hep (sc_pf p Hp)). }
        assert (Hl0N : In l0 (nt_links N)).
        { apply (proj1 (filter_In Pk2 l0 (nt_links N))) in Hl0. exact (proj1 Hl0). }
        exfalso.
        apply (far_endpoint_Some_when_link l0 Hl0N p Hl0p) in Hnone.
        contradiction Hnone. } }
    { (* l in cfl2 ++ wl2 *)
      apply (proj1 (in_app_iff cfl2 wl2 l)) in Hl23.
      destruct Hl23 as [Hl2 | Hl3].
      { (* l in cfl2 *)
        exact (sc_p_not_in_cfl2 p Hp l Hl2 Hle). }
      { (* l in wl2 *)
        exact (sc_p_not_in_wl2 p Hnone l Hl3 Hle). } }
  Qed.

  (* If [bound_pos_of] is [None], then [is_wire_bound_pos] is [false]. *)
  Local Lemma is_wire_bound_pos_None (e : port_ref) :
    bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = None
      -> is_wire_bound_pos A Ar c d r2 e = false.
  Proof.
    intro H.
    change (match bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e with None => false | Some i => match conn_of_bound A (ru_conn r2) i with None => false | Some c => is_wire_conn A c end end = false).
    rewrite H.
    simpl.
    reflexivity.
  Qed.

  (* An [r2] wire-bound port is a [c d] port. *)
  Local Lemma is_wire_bound_pos_cd (e : port_ref) :
    is_wire_bound_pos A Ar c d r2 e = true -> fst e = c \/ fst e = d.
  Proof.
    intro H.
    destruct e as [ea ep].
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (ea, ep)) as [i|] eqn:Hbp.
    { (* bound_pos_of = Some i: ea = c or ea = d *)
      destruct (Nat.eqb ea c) eqn:Hac.
      { apply (proj1 (Nat.eqb_eq ea c)) in Hac. left. exact Hac. }
      destruct (Nat.eqb ea d) eqn:Had.
      { apply (proj1 (Nat.eqb_eq ea d)) in Had. right. exact Had. }
      { exfalso.
        unfold bound_pos_of in Hbp.
        rewrite Hac, Had in Hbp.
        simpl in Hbp.
        discriminate Hbp. } }
    { (* bound_pos_of = None: is_wire_bound_pos = false, contradicting [H] *)
      exfalso.
      assert (Hfalse : is_wire_bound_pos A Ar c d r2 (ea, ep) = false).
      { exact (is_wire_bound_pos_None (ea, ep) Hbp). }
      rewrite Hfalse in H. discriminate H. }
  Qed.

  (* A port [p] outside [c d] is not an [r2] wire-bound port. *)
  Local Lemma sc_p_not_wire_bound (p : port_ref) (Hpc : fst p <> c) (Hpd : fst p <> d) :
    is_wire_bound_pos A Ar c d r2 p = false.
  Proof.
    destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hwb.
    { (* true: a wire-bound port is a [c d] port, contradicting [Hpc]/[Hpd] *)
      apply (is_wire_bound_pos_cd p) in Hwb.
      destruct Hwb as [H|H].
      { exfalso. apply Hpc. exact H. }
      { exfalso. apply Hpd. exact H. } }
    { (* false *)
      reflexivity. }
  Qed.

  (* [sc_N2] (= splice [r2] over [N]) is well-formed. *)
  Local Lemma sc_wf2 : well_formed A Ar sc_N2.
  Proof.
    unfold sc_N2.
    apply (raw_splice_wf A Ar N c d r2 (fst (ru_lhs r2)) (snd (ru_lhs r2))).
    - exact Hol3.
    - exact Hol4.
    - destruct (ru_lhs r2) as [α β]; reflexivity.
    - exact Hwf.
    - exact Hap_cd.
    - exact Hr2.
    - exact Hc2.
  Qed.

  Local Lemma app_cons_local (x : port_ref) (l l2 : list port_ref) :
    (x :: l) ++ l2 = x :: (l ++ l2).
  Proof.
    reflexivity.
  Qed.

  (* The list of bound ports visited by the [r2] resolution walk from [b] with
     budget [n], including the starting port. Mirrors [resolve_wire_endpoint]:
     the walk stops when the budget is exhausted, the far endpoint is absent,
     the far endpoint is a bound port without a wire partner, or the far
     endpoint is a non-bound port. *)
  Local Fixpoint sc_walk (n : nat) (b : port_ref) : list port_ref :=
    match n with
    | 0 => nil
    | S n' =>
        match far_endpoint A N b with
        | None => b :: nil
        | Some e =>
            if is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e then
              match wire_partner_of A Ar c d r2 e with
              | None => b :: nil
              | Some e' => b :: sc_walk n' e'
              end
            else b :: nil
        end
    end.

  (* A [Some] result of the [r2] resolution walk means the walk list ends at a
     position [bl] whose far endpoint is [e] (a non-bound port): the walk
     stopped at [bl] because [e] is not a bound port. *)
  Local Lemma sc_walk_reaches_last (n : nat) :
    forall bs e : port_ref,
    resolve_wire_endpoint A Ar N c d r2 n bs = Some e ->
    exists bl pre, sc_walk n bs = pre ++ bl :: nil
    /\ far_endpoint A N bl = Some e
    /\ is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false.
  Proof.
    induction n as [|n' IHn']; intros bs e H.
    - inversion H.
    - simpl in H.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      + destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hib.
        * (* f bound: the walk continues to the wire partner *)
          destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp.
          -- apply IHn' in H as [bl [pre [Hwalk [Hfe_bl Hnb]]]].
             exists bl, (bs :: pre).
             split.
             { simpl. rewrite Hfe. simpl. rewrite Hib. simpl. rewrite Hwp. simpl. rewrite Hwalk. reflexivity. }
             { exact (conj Hfe_bl Hnb). }
          -- inversion H.
        * (* f non-bound: the walk stops at [bs], returning [f] *)
          change (Some f = Some e) in H.
          injection H as He.
          exists bs, nil.
          split.
          ** simpl. rewrite Hfe. simpl. rewrite Hib. simpl. reflexivity.
          ** rewrite <- He. exact (conj Hfe Hib).
      + inversion H.
  Qed.

  (* The next port of the [r2] resolution walk from [b]: [Some b'] if the walk
     steps from [b] to [b'], [None] if the walk stops at [b]. *)
  Local Definition sc_next (bs : port_ref) : option port_ref :=
    match far_endpoint A N bs with
    | None => None
    | Some e => if is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e then
                 wire_partner_of A Ar c d r2 e
               else None
    end.


  (* A wire-bound port is a bound port. *)
  Local Lemma sc_wire_bound_implies_bound (x xp : port_ref)
        (Hxp : wire_partner_of A Ar c d r2 x = Some xp) :
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d x = true.
  Proof.
    unfold is_bound_port, wire_partner_of in *.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d x) as [i|] eqn:Hbp.
    { simpl. reflexivity. }
    { simpl in Hxp. inversion Hxp. }
  Qed.

  (* The walk step is reversible through the wire involution: if the walk steps
     from [x] to [y] (via far endpoint [e]) and both are wire-bound (partners
     [xp], [yp]), then the walk steps from [yp] to [xp] (via far endpoint [x]). *)
  Local Lemma sc_step_rev (x y xp yp e : port_ref)
        (Hfe : far_endpoint A N x = Some e)
        (Hib : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true)
        (Hwpe : wire_partner_of A Ar c d r2 e = Some y)
        (Hxp : wire_partner_of A Ar c d r2 x = Some xp)
        (Hyp : wire_partner_of A Ar c d r2 y = Some yp) :
    far_endpoint A N yp = Some x
    /\ is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d x = true
    /\ wire_partner_of A Ar c d r2 x = Some xp.
  Proof.
    assert (Hcd : c <> d).
    { unfold is_active_pair in Hap_cd.
      destruct Hap_cd as [Hcd _]. exact Hcd. }
    (* [yp = e] (wire involution: the partner of [y] is [e]) *)
    assert (Hype : yp = e).
    { apply (wire_partner_sym A Ar c d r2 Hcd Hc2 e y) in Hwpe as Hwpe'.
      rewrite Hyp in Hwpe'.
      injection Hwpe' as He. subst yp. reflexivity. }
    (* [far_endpoint yp = Some x] (far-endpoint symmetry) *)
    assert (Hfey : far_endpoint A N yp = Some x).
    { subst yp.
      exact (far_endpoint_sym A Ar N Hwf x e Hfe). }
    split.
    { exact Hfey. }
    { split.
      { exact (sc_wire_bound_implies_bound x xp Hxp). }
      { exact Hxp. } }
  Qed.

  (* A list [l] is a valid [r2] resolution walk: every consecutive pair is a
     walk step. *)
  Inductive sc_walks : list port_ref -> Prop :=
  | sc_walks_nil : sc_walks nil
  | sc_walks_single (x : port_ref) : sc_walks (x :: nil)
  | sc_walks_step (x y : port_ref) (rest : list port_ref)
      (H : sc_next x = Some y) (Hrest : sc_walks (y :: rest)) :
      sc_walks (x :: y :: rest).

  (* A non-empty [sc_walk] list starts at its start port. *)
  Local Lemma sc_walk_head (n : nat) :
    forall (bs : port_ref) (l : list port_ref) (H : sc_walk n bs = l)
           (Hnl : l <> nil) (x : port_ref) (rest : list port_ref),
      l = x :: rest -> x = bs.
  Proof.
    induction n as [|n' IHn']; intros bs l H Hnl x rest Hlr.
    - (* [n = 0]: [sc_walk 0 bs = nil] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold sc_walk in Hcomb. simpl in Hcomb.
      inversion Hcomb.
    - (* [n = S n'] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold sc_walk in Hcomb. cbn in Hcomb.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      { (* far endpoint present: [Some f] *)
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hib.
        { destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp.
          { (* walk continues: [Hcomb : bs :: sc_walk n' fp = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. }
          { (* no wire partner: [Hcomb : bs :: nil = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. } }
        { (* far endpoint not a bound port: [Hcomb : bs :: nil = x :: rest] *)
          injection Hcomb as Hx Hrest. subst x. reflexivity. } }
      { (* no far endpoint: [Hcomb : bs :: nil = x :: rest] *)
        injection Hcomb as Hx Hrest. subst x. reflexivity. }
  Qed.

  (* Every [sc_walk] list is a valid walk. *)
  Local Lemma sc_walk_is_walks (n : nat) : forall bs, sc_walks (sc_walk n bs).
  Proof.
    induction n as [|n' IHn']; intros bs.
    - simpl. now exact sc_walks_nil.
    - destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      { (* far endpoint present: case-split on whether it is a bound port *)
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hib.
        { destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp.
          { (* walk continues to the wire partner [fp] *)
            unfold sc_walk.
            rewrite Hfe. rewrite Hib. rewrite Hwp.
            simpl.
            (* goal: [sc_walks (bs :: sc_walk n' fp)]; split on the tail *)
            destruct (sc_walk n' fp) as [|fp' rest] eqn:Hsw.
            { (* tail is nil: single-element walk *)
              fold sc_walk.
              rewrite Hsw.
              now exact (sc_walks_single bs). }
            { (* tail is [fp' :: rest] *)
              fold sc_walk.
              rewrite Hsw.
              apply (sc_walks_step bs fp' rest).
              { (* [sc_next bs = Some fp'] *)
                unfold sc_next.
                rewrite Hfe. rewrite Hib. rewrite Hwp.
                (* goal: [Some fp = Some fp']; the tail head [fp'] is [fp] *)
                assert (Hfp' : fp' = fp).
                { refine (sc_walk_head n' fp (fp' :: rest) Hsw _ fp' rest eq_refl).
                  intro Hnil. inversion Hnil. }
                subst fp'. reflexivity. }
              { (* [sc_walks (fp' :: rest)] is [sc_walks (sc_walk n' fp)] *)
                pose proof (IHn' fp) as Hih.
                rewrite Hsw in Hih.
                exact Hih. } } }
          { (* no wire partner: the walk stops at [bs] *)
            unfold sc_walk.
            rewrite Hfe. rewrite Hib. rewrite Hwp.
            simpl. now exact (sc_walks_single bs). } }
        { (* far endpoint not a bound port: the walk stops at [bs] *)
          unfold sc_walk.
          rewrite Hfe. rewrite Hib.
          simpl. now exact (sc_walks_single bs). } }
      { (* no far endpoint: the walk stops at [bs] *)
        unfold sc_walk.
        rewrite Hfe.
        simpl. now exact (sc_walks_single bs). }
  Qed.

  (* The wire partner of [x], or [x] itself if [x] has no wire partner. *)
  Local Definition sc_partner (x : port_ref) : port_ref :=
    match wire_partner_of A Ar c d r2 x with
    | Some y => y
    | None => x
    end.

  (* Two bound ports with the same non-bound far endpoint are equal
     (far-endpoint symmetry). *)
  Local Lemma sc_walk_last_is_f (bl f qi : port_ref)
        (Hfe_bl : far_endpoint A N bl = Some qi)
        (Hff : far_endpoint A N f = Some qi) :
    bl = f.
  Proof.
    assert (H1 : far_endpoint A N qi = Some bl).
    { exact (far_endpoint_sym A Ar N Hwf bl qi Hfe_bl). }
    assert (H2 : far_endpoint A N qi = Some f).
    { exact (far_endpoint_sym A Ar N Hwf f qi Hff). }
    rewrite H2 in H1.
    injection H1 as He.
    exact (eq_sym He).
  Qed.



  (* If [f] and [bi] are wire-bound ports resolving to the same endpoint [qi],
     and [bi]'s wire partner [bj] resolves to [qj], then [f]'s wire partner
     [fp] also resolves to [qj]. Both resolution walks end at the same
     terminal port (same far endpoint), so one start lies on the other's walk;
     mirroring that walk across the wires puts the two partners on a single
     walk, which forces them to resolve to the same endpoint. *)
  Local Lemma none_neq_some (x : port_ref) : None <> Some x.
  Proof. intros H. discriminate H. Qed.
  Local Lemma r2_partner_resolves (a1 a2 : nat) (r : Rule A)
        (Hneq : a1 <> a2)
        (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
        (f fp bi bj qi qj : port_ref)
        (Hwpf : wire_partner_of A Ar a1 a2 r f  = Some fp)
        (Hwpbi: wire_partner_of A Ar a1 a2 r bi = Some bj)
        (Hwbf : is_wire_bound_pos A Ar a1 a2 r f  = true)
        (Hwbbi: is_wire_bound_pos A Ar a1 a2 r bi = true)
        (Hresf : resolve_wire_endpoint A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) f  = Some qi)
        (Hresbi: resolve_wire_endpoint A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bi = Some qi)
        (Hresbj: resolve_wire_endpoint A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bj = Some qj) :
    resolve_wire_endpoint A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) fp = Some qj.
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    set (nbb := aa + ab).
    change (resolve_wire_endpoint A Ar N a1 a2 r nbb fp = Some qj).
    destruct (resolve_gives_t_chain A Ar N a1 a2 r nbb f qi Hresf)
      as [tl1 [t1 [Hcf1 [Hlf1 [Hfe1 Hnb1]]]]].
    destruct (resolve_gives_t_chain A Ar N a1 a2 r nbb bi qi Hresbi)
      as [tl2 [t2 [Hcf2 [Hlf2 [Hfe2 Hnb2]]]]].
    pose proof (far_endpoint_same_far_eq A Ar N Hwf t1 t2 qi Hfe1 Hfe2) as Ht.
    subst t2.
    destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
               f bi (f :: tl1) (bi :: tl2) Hcf1 Hcf2 t1 Hlf1 Hlf2)
      as [Hfwd|Hrev].
    - (* Case A: bi on a t_chain from f; mirror gives fp on a chain from bj *)
      destruct Hfwd as [l [Hcl Hbiin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn f l Hcl Hwbf). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x). apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x). apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn f bi l Hcl Hbiin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpf in Hwpu. injection Hwpu as Hfpu. subst pu.
      rewrite Hwpbi in Hwpv. injection Hwpv as Hbipv. subst pv.
      exact (t_chain_on_resolves A Ar N a1 a2 r nbb bj fp qj l' Hcl' Hpuin Hresbj).
    - (* Case B: f on a t_chain from bi; mirror gives bj on a chain from fp *)
      destruct Hrev as [l [Hcl Hfin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bi l Hcl Hwbbi). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x). apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x). apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn bi f l Hcl Hfin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpbi in Hwpu. injection Hwpu as Hbipu. subst pu.
      rewrite Hwpf in Hwpv. injection Hwpv as Hfvp. subst pv.
      (* Hcl' : t_chain ... fp l'; Hpuin : In bj l'; Hresbj : resolve nbb bj = Some qj *)
      destruct (resolve_wire_endpoint A Ar N a1 a2 r nbb fp) as [qy|] eqn:Hresfp.
      + (* Some qy: fp resolves; bj on chain from fp => qy = qj *)
        f_equal.
        apply (t_chain_same_resolve A Ar N a1 a2 r nbb fp bj l' qy qj
               Hcl' Hpuin Hresfp Hresbj).
      + (* None: derive resolve nbb fp = Some qj, contradicting Hresfp *)
        (* Get the terminating chain from bj (via resolve_gives_t_chain on Hresbj) *)
        destruct (resolve_gives_t_chain A Ar N a1 a2 r nbb bj qj Hresbj)
          as [tl_bj [t_bj [Hcbj [Hlastbj [Hfebj Hnbqj]]]]].
        (* Hcbj : t_chain bj (bj :: tl_bj); Hlastbj : t_last (bj :: tl_bj) = Some t_bj;
           Hfebj : far_endpoint t_bj = Some qj; Hnbqj : is_bound_port ... qj = false *)
        (* Derive t_step t_bj = None from Hfebj + Hnbqj *)
        assert (Hstepbj : t_step A Ar N a1 a2 r aa ab t_bj = None).
        { unfold t_step. rewrite Hfebj. simpl.
          unfold aa. unfold ab.
          rewrite Hnbqj. simpl. reflexivity. }
        (* Build a terminating chain from fp through bj *)
        pose proof (t_chain_reach_terminating A Ar N a1 a2 r aa ab fp bj l' (bj :: tl_bj) t_bj
                   Hcl' Hpuin Hcbj Hlastbj Hstepbj) as Hreach.
        destruct Hreach as [l_term [Hclterm [Hlastterm Hstepterm]]].
        (* fp is wire-bound (partner of wire-bound f) *)
        pose proof (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f fp Hwbf Hwpf) as Hwbfp.
        (* Length bound: length l_term <= nbb *)
        pose proof (t_chain_terminating_len_bound A Ar N a1 a2 r aa ab Hneq Hconn fp l_term t_bj
                   Hclterm Hlastterm Hstepterm Hwbfp) as Hlen.
        (* Resolve: resolve nbb fp = Some qj *)
        pose proof (t_chain_terminating_resolves A Ar N a1 a2 r nbb fp t_bj l_term qj
                   Hclterm Hlastterm Hstepterm Hfebj Hnbqj Hlen) as Hsome.
        exfalso.
        rewrite Hresfp in Hsome.
        inversion Hsome.
  Qed.

  (* The far endpoint of a port [p] of [N] outside [c d], in [sc_N2], is the
     [r2]-absorbed image of its far endpoint in [N]: if the far endpoint [f] is
     an [r2] wire-bound port, [p]'s link is dropped and rejoined by the [r2] wire
     materialization, so the far endpoint jumps to the resolved external endpoint
     of the other side of the [r2] wire; otherwise the link is kept and rewired
     by [rw2'e]. *)
  Local Lemma sc_far_endpoint (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpc : fst p <> c) (Hpd : fst p <> d) :
    far_endpoint A sc_N2 p
      = match far_endpoint A N p with
        | None => None
        | Some f => if is_wire_bound_pos A Ar c d r2 f then r2_jump f else Some (rw2'e f)
        end.
  Proof.
    destruct (far_endpoint A N p) as [f|] eqn:Hfp.
    { (* Some f *)
      destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb.
      { (* f wire-bound: r2_jump f *)
        (* [f]'s far endpoint in [N] is [p] (symmetry), and [p] is not a
           bound port, so [r2res f = Some p] when [sc_bb2 > 0]. The
           materialized wire link joins [r2res f] and [r2_jump f]. *)
        assert (Hff : far_endpoint A N f = Some p).
        { apply (far_endpoint_sym A Ar N Hwf p f). exact Hfp. }
        assert (Hnb : is_bound_port (Ar (fst (ru_lhs r2)))
                             (Ar (snd (ru_lhs r2))) c d p = false).
        { unfold is_bound_port, bound_pos_of.
          destruct p as [px pp].
          destruct (Nat.eqb px c) eqn:Hxc.
          { exfalso. apply (proj1 (Nat.eqb_eq px c)) in Hxc.
            apply Hpc. exact Hxc. }
          destruct (Nat.eqb px d) eqn:Hxd.
          { exfalso. apply (proj1 (Nat.eqb_eq px d)) in Hxd.
            apply Hpd. exact Hxd. }
          simpl. reflexivity. }
        destruct (r2_jump f) as [t|] eqn:Hjump.
        { (* Some t: p's unique link in sc_N2 joins p and t *)
          destruct (r2res f) as [p'|] eqn:Hr2resf.
          { (* r2res f = Some p': show p' = p *)
            assert (Hpp : p' = p).
            { unfold r2res in Hr2resf.
              destruct sc_bb2 as [|nbb].
              { (* sc_bb2 = 0: r2res f = None, contradiction *)
                unfold resolve_wire_endpoint in Hr2resf.
                change (None = Some p') in Hr2resf.
                inversion Hr2resf. }
              { (* sc_bb2 = S nbb *)
                unfold resolve_wire_endpoint in Hr2resf.
                change (match far_endpoint A N f with
                        | None => None
                        | Some e => if is_bound_port (Ar (fst (ru_lhs r2)))
                                                  (Ar (snd (ru_lhs r2))) c d e
                                    then match wire_partner_of A Ar c d r2 e with
                                         | None => None
                                         | Some e' =>
                                             resolve_wire_endpoint A Ar N c d r2 nbb e'
                                         end
                                    else Some e
                        end = Some p') in Hr2resf.
                rewrite Hff in Hr2resf.
                rewrite Hnb in Hr2resf.
                change (Some p = Some p') in Hr2resf.
                inversion Hr2resf. subst p'. reflexivity. } }
            subst p'.
            (* [l0] is the link of [N] joining [p] and [f]; it is dropped
               from [Lk2] because [f] is wire-bound *)
            apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
              as [l0 [Hl0N [Hl0p Hl0f]]].
            (* [f] is wire-bound and [l0] is incident to [f], so [l0] is
               dropped from [Lk2]. *)
            assert (Hliwb : link_incident_wire_bound A Ar c d r2 l0 = true).
            { change (is_wire_bound_pos A Ar c d r2 (fst l0) ||
                      is_wire_bound_pos A Ar c d r2 (snd l0) = true).
              destruct Hl0f as [Hl0f|Hl0f].
              { now (rewrite Hl0f; rewrite Hwb; simpl; reflexivity). }
              { now (rewrite Hl0f; rewrite Hwb;
                    rewrite (orb_true_r (is_wire_bound_pos A Ar c d r2
                                          (fst l0)));
                    reflexivity). } }
            assert (Hl0drop : ~ In l0 Lk2).
            { intro H.
              apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link c d l')
                     && negb (link_incident_wire_bound A Ar c d r2 l'))
                     l0 (nt_links N))) in H.
              destruct H as [_ Hfilt].
              rewrite Hliwb in Hfilt.
              now lia. }
            (* [p] is not an end of any fresh link of [sc_N2] *)
            assert (Hpnfresh : forall l, In l cfl2 -> ~ link_end l p).
            { intros l Hl Hle.
              exact (sc_p_not_in_cfl2 p Hp l Hl Hle). }
            (* [c <> d] (from the active pair) *)
            assert (Hcd : c <> d).
            { unfold is_active_pair in Hap_cd.
              destruct Hap_cd as [Hcd _]. exact Hcd. }
            (* [rw2'e] reflects into [p]: if [rw2'e e = p] then [e = p]
               ([p] is not a freshened port) *)
            assert (Hrwe_p : forall e, rw2'e e = p -> e = p).
            { intros e He.
              unfold rw2'e in He.
              pose proof (rewire_endpoint_cases A Ar N c d r2 Hcd e) as Hrc.
              destruct Hrc as [Heq|Hfr].
              { rewrite Heq in He. exact He. }
              { destruct Hfr as [pr Hfr].
                rewrite Hfr in He.
                destruct p as [py pq].
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pr py pq).
                { exact He. }
                { exact Hp. } } }
            (* [p] is not an end of any kept link of [sc_N2] *)
            assert (Hpnkept : forall l, In l (map crw2' Lk2) -> ~ link_end l p).
            { intros l Hl Hle.
              apply (proj1 (in_map_iff crw2' Lk2 l)) in Hl
                as [l0' [Hl0'l Hl0N']].
              assert (Hl0'p : link_end l0' p).
              { unfold crw2', rw2', rewire_link in Hl0'l.
                subst l.
                apply (proj1 (link_end_mk_link
                       (rewire_endpoint A Ar N c d r2 (fst l0'),
                        rewire_endpoint A Ar N c d r2 (snd l0')) p)) in Hle.
                destruct Hle as [Hle|Hle].
                { assert (Hf : fst l0' = p).
                  { apply (Hrwe_p (fst l0')). exact Hle. }
                  now (left; exact Hf). }
                { assert (Hs : snd l0' = p).
                  { apply (Hrwe_p (snd l0')). exact Hle. }
                  now (right; exact Hs). } }
              assert (Hl0'N : In l0' (nt_links N)).
              { apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link c d l')
                     && negb (link_incident_wire_bound A Ar c d r2 l'))
                     l0' (nt_links N))) in Hl0N'.
                exact (proj1 Hl0N'). }
              assert (Hneq : l0 <> l0').
              { intro Heq.
                apply Hl0drop.
                rewrite <- Heq in Hl0N'.
                exact Hl0N'. }
              exfalso.
              apply (wf_ports Hwf p l0 l0' Hl0N Hl0'N Hneq).
              split.
              { exact Hl0p. }
              { exact Hl0'p. } }
            (* Extract the wire connection [c0] containing [f] at position [i] *)
            unfold is_wire_bound_pos in Hwb.
            destruct (bound_pos_of (Ar (fst (ru_lhs r2)))
                                   (Ar (snd (ru_lhs r2))) c d f)
              as [i|] eqn:Hbp.
            { destruct (conn_of_bound A (ru_conn r2) i) as [c0|] eqn:Hcob.
              { change (is_wire_conn A c0 = true) in Hwb.
                (* [f'] is [f]'s wire partner; [r2res f' = Some t] *)
                unfold r2_jump in Hjump.
                destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp.
                { unfold r2res in Hjump.
                  (* [c0] is in [ru_conn r2] *)
                  assert (Hc0in : In c0 (ru_conn r2)).
                  { unfold conn_of_bound in Hcob.
                    apply (proj1 (find_some _ _ Hcob)). }
                  (* The wire positions of [c0] *)
                  destruct (wire_positions A c0) as [[wj wk]|] eqn:Hwpc.
                  { (* Some (wj, wk): case-split on which position is [f]'s *)
                    destruct (Nat.eqb wj i) eqn:Hwji.
                    { (* wj = i: [f] at [wj], [f'] at [wk] *)
                      (* [f = bound_port_of_pos ... wj] *)
                      assert (Hfwj : f = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wj).
                      { apply (bound_pos_of_Some_inv
                             (Ar (fst (ru_lhs r2)))
                             (Ar (snd (ru_lhs r2))) c d Hcd f wj).
                        { set (Hi := bound_pos_of_Some_range
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d f i Hbp).
                          now (rewrite <- (proj1 (Nat.eqb_eq wj i) Hwji)
                                in Hi; exact Hi). }
                        { now (rewrite <- (proj1 (Nat.eqb_eq wj i) Hwji)
                              in Hbp; exact Hbp). } }
                      (* [f' = bound_port_of_pos ... wk] (from [wire_partner_of]) *)
                      assert (Hfwk : f' = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wk).
                      { unfold wire_partner_of in Hwp.
                        rewrite Hbp in Hwp.
                        rewrite Hcob in Hwp.
                        rewrite Hwpc in Hwp.
                        rewrite Hfwj in Hwp.
                        assert (Heq : port_ref_eqb
                                       (bound_port_of_pos
                                          (Ar (fst (ru_lhs r2)))
                                          (Ar (snd (ru_lhs r2))) c d wj)
                                       (bound_port_of_pos
                                          (Ar (fst (ru_lhs r2)))
                                          (Ar (snd (ru_lhs r2))) c d wj)
                              = true).
                        { apply (proj2 (port_ref_eqb_spec
                               (bound_port_of_pos
                                  (Ar (fst (ru_lhs r2)))
                                  (Ar (snd (ru_lhs r2))) c d wj)
                               (bound_port_of_pos
                                  (Ar (fst (ru_lhs r2)))
                                  (Ar (snd (ru_lhs r2))) c d wj))).
                          reflexivity. }
                        rewrite Heq in Hwp.
                        simpl in Hwp.
                        injection Hwp as Hinj.
                        subst f'.
                        reflexivity. }
                      (* The wire link for [c0] is [mk_link p t] *)
                      assert (Hwlc0 : wire_link A Ar N c d r2 c0
                                     = Some (mk_link p t)).
                      { unfold wire_link.
                        rewrite Hwpc.
                        rewrite <- Hfwj.
                        rewrite <- Hfwk.
                        change (match resolve_wire_endpoint A Ar N c d r2 sc_bb2 f,
                                 resolve_wire_endpoint A Ar N c d r2 sc_bb2 f' with
                                | Some qi, Some qj => Some (mk_link qi qj)
                                | _, _ => None
                                end = Some (mk_link p t)).
                        unfold r2res in Hr2resf.
                        rewrite Hr2resf.
                        rewrite Hjump.
                        now (simpl; reflexivity). }
                      (* [mk_link p t] is a link of [wl2] (materialized by [c0]) *)
                      assert (Hwl : In (mk_link p t) wl2).
                      { unfold wl2, wire_links.
                        apply (In_In_remove_dup_links (mk_link p t) _).
                        apply (proj2 (in_flat_map _ (ru_conn r2) (mk_link p t))).
                        exists c0.
                        split.
                        { exact Hc0in. }
                        { rewrite Hwlc0.
                          now (simpl; left; reflexivity). } }
                      set (lt := mk_link p t).
                      (* [lt] is a link of [sc_N2] *)
                      assert (HltN2 : In lt (nt_links sc_N2)).
                      { rewrite sc_links_N2.
                        apply (proj2 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2)
                                                lt)).
                        right.
                        apply (proj2 (in_app_iff cfl2 wl2 lt)).
                        right.
                        exact Hwl. }
                      (* [p] <> [t] (the two ends of the link) *)
                      assert (Hpt : p <> t).
                      { intro Heq.
                        assert (Hends : fst (mk_link p t) <> snd (mk_link p t)).
                        { exact (wf_ends sc_wf2 (mk_link p t) HltN2). }
                        unfold mk_link in Hends.
                        destruct (PortRefOrder.leb p t) eqn:Hord.
                        { change (p <> t) in Hends.
                          exfalso. apply Hends. exact Heq. }
                        { change (t <> p) in Hends.
                          exfalso. apply Hends. symmetry. exact Heq. } }
                      (* [lt] is the unique link of [sc_N2] incident to [p]
                         (well-formedness of [sc_N2]) *)
                      assert (Huniq : forall l', In l' (nt_links sc_N2)
                                                 -> link_end l' p
                                                 -> l' = lt).
                      { intros l' Hl'N2 Hl'p.
                        destruct (classic (l' = lt)) as [H|H].
                        { exact H. }
                        { exfalso.
                          apply (wf_ports sc_wf2 p lt l'
                                 HltN2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                          split.
                          { apply (proj2 (link_end_mk_link (p, t) p)).
                            now (simpl; left; reflexivity). }
                          { exact Hl'p. } } }
                      (* [lt] joins [p] and [t] *)
                      assert (Hltp : link_end lt p).
                      { apply (proj2 (link_end_mk_link (p, t) p)).
                        now (simpl; left; reflexivity). }
                      assert (Hltt : link_end lt t).
                      { apply (proj2 (link_end_mk_link (p, t) t)).
                        now (simpl; right; reflexivity). }
                      (* conclude *)
                      change (far_endpoint_in A (nt_links sc_N2) p = Some t).
                      apply (far_endpoint_in_Some_of_unique
                             (nt_links sc_N2) p t Hpt).
                      exists lt.
                      tauto. }
                    { (* wk = i: [f] at [wk], [f'] at [wj] *)
                      (* [c0] carries bound [i] at one of its wire positions *)
                      assert (Hci : conn_contains_bound A c0 i = true).
                      { unfold conn_of_bound in Hcob.
                        apply (proj2 (find_some _ _ Hcob)). }
                      assert (Hik : i = wj \/ i = wk).
                      { unfold conn_contains_bound in Hci.
                        destruct c0 as [e1 e2]; destruct e1 as [i1|p1];
                          destruct e2 as [i2|p2];
                          simpl in Hci, Hwpc; try discriminate Hwpc.
                        injection Hwpc as Hi1 Hik1. subst i1 i2.
                        apply (proj1 (orb_true_iff (Nat.eqb wj i)
                                                   (Nat.eqb wk i))) in Hci.
                        destruct Hci as [Hci|Hci].
                        - apply (proj1 (Nat.eqb_eq wj i)) in Hci.
                          left. exact (eq_sym Hci).
                        - apply (proj1 (Nat.eqb_eq wk i)) in Hci.
                          right. exact (eq_sym Hci). }
                      destruct Hik as [Hik|Hik].
                      { (* i = wj: contradicts [(wj =? i) = false] *)
                        rewrite Hik in Hwji.
                        assert (Htt : (wj =? wj) = true).
                        { apply (proj2 (Nat.eqb_eq wj wj)). reflexivity. }
                        rewrite Htt in Hwji.
                        discriminate Hwji. }
                      (* [i = wk] *)
                      subst i.
                      (* [f = bound_port_of_pos ... wk] *)
                      assert (Hfwk : f = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wk).
                      { apply (bound_pos_of_Some_inv
                             (Ar (fst (ru_lhs r2)))
                             (Ar (snd (ru_lhs r2))) c d Hcd f wk).
                        { exact (bound_pos_of_Some_range
                                 (Ar (fst (ru_lhs r2)))
                                 (Ar (snd (ru_lhs r2))) c d f wk Hbp). }
                        { exact Hbp. } }
                      (* [f' = bound_port_of_pos ... wj] (the other side of
                         the wire) *)
                      assert (Hfwj : f' = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wj).
                      { unfold wire_partner_of in Hwp.
                        rewrite Hbp in Hwp.
                        rewrite Hcob in Hwp.
                        rewrite Hwpc in Hwp.
                        rewrite Hfwk in Hwp.
                        (* the if-condition is false: [bpp wk] <> [bpp wj] *)
                        assert (Hwjk : wj <> wk).
                        { intro Heq.
                          rewrite Heq in Hwji.
                          assert (Htt : (wk =? wk) = true).
                          { apply (proj2 (Nat.eqb_eq wk wk)). reflexivity. }
                          rewrite Htt in Hwji.
                          discriminate Hwji. }
                        assert (Hneq : port_ref_eqb
                                        (bound_port_of_pos
                                           (Ar (fst (ru_lhs r2)))
                                           (Ar (snd (ru_lhs r2))) c d wk)
                                        (bound_port_of_pos
                                           (Ar (fst (ru_lhs r2)))
                                           (Ar (snd (ru_lhs r2))) c d wj)
                             = false).
                        { destruct (port_ref_eqb
                                    (bound_port_of_pos
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d wk)
                                    (bound_port_of_pos
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d wj))
                          eqn:Htrue.
                          { (* true: [bpp wk] = [bpp wj], so [wk = wj] *)
                            apply (proj1 (port_ref_eqb_spec
                                  (bound_port_of_pos
                                     (Ar (fst (ru_lhs r2)))
                                     (Ar (snd (ru_lhs r2))) c d wk)
                                  (bound_port_of_pos
                                     (Ar (fst (ru_lhs r2)))
                                     (Ar (snd (ru_lhs r2))) c d wj))) in Htrue.
                            assert (Hww : wk = wj).
                            { apply (bound_port_of_pos_inj
                                   (Ar (fst (ru_lhs r2)))
                                   (Ar (snd (ru_lhs r2))) c d Hcd wk wj).
                              { exact (bound_pos_of_Some_range
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d f wk Hbp). }
                              { exact (conn_pos_in_range A Ar
                                       (ru_lhs r2) (ru_rhs r2) (ru_conn r2)
                                       Hc2 c0 Hc0in wj
                                       (proj1 (wire_positions_contains A c0
                                                  wj wk Hwpc))). }
                              { exact Htrue. } }
                            exfalso. apply Hwjk. symmetry. exact Hww. }
                          { (* false *)
                            reflexivity. } }
                        rewrite Hneq in Hwp.
                        simpl in Hwp.
                        injection Hwp as Hinj.
                        subst f'.
                        reflexivity. }
                      (* The wire link for [c0] is [mk_link p t] *)
                      assert (Hwlc0 : wire_link A Ar N c d r2 c0
                                     = Some (mk_link p t)).
                      { unfold wire_link.
                        rewrite Hwpc.
                        rewrite <- Hfwj.
                        rewrite <- Hfwk.
                        change (match resolve_wire_endpoint A Ar N c d r2
                                                     sc_bb2 f',
                                 resolve_wire_endpoint A Ar N c d r2 sc_bb2 f
                                 with
                                | Some qi, Some qj => Some (mk_link qi qj)
                                | _, _ => None
                                end = Some (mk_link p t)).
                        unfold r2res in Hr2resf.
                        rewrite Hjump.
                        rewrite Hr2resf.
                        now (rewrite (mk_link_comm t p); reflexivity). }
                      (* [mk_link p t] is a link of [wl2] (materialized by
                         [c0]) *)
                      assert (Hwl : In (mk_link p t) wl2).
                      { unfold wl2, wire_links.
                        apply (In_In_remove_dup_links (mk_link p t) _).
                        apply (proj2 (in_flat_map _ (ru_conn r2)
                                               (mk_link p t))).
                        exists c0.
                        split.
                        { exact Hc0in. }
                        { rewrite Hwlc0.
                          now (simpl; left; reflexivity). } }
                      set (lt := mk_link p t).
                      (* [lt] is a link of [sc_N2] *)
                      assert (HltN2 : In lt (nt_links sc_N2)).
                      { rewrite sc_links_N2.
                        apply (proj2 (in_app_iff (map crw2' Lk2)
                                                 (cfl2 ++ wl2) lt)).
                        right.
                        apply (proj2 (in_app_iff cfl2 wl2 lt)).
                        right.
                        exact Hwl. }
                      (* [p] <> [t] (the two ends of the link) *)
                      assert (Hpt : p <> t).
                      { intro Heq.
                        assert (Hends : fst (mk_link p t)
                                               <> snd (mk_link p t)).
                        { exact (wf_ends sc_wf2 (mk_link p t) HltN2). }
                        unfold mk_link in Hends.
                        destruct (PortRefOrder.leb p t) eqn:Hord.
                        { change (p <> t) in Hends.
                          exfalso. apply Hends. exact Heq. }
                        { change (t <> p) in Hends.
                          exfalso. apply Hends. symmetry. exact Heq. } }
                      (* [lt] is the unique link of [sc_N2] incident to [p]
                         (well-formedness of [sc_N2]) *)
                      assert (Huniq : forall l', In l' (nt_links sc_N2)
                                                 -> link_end l' p
                                                 -> l' = lt).
                      { intros l' Hl'N2 Hl'p.
                        destruct (classic (l' = lt)) as [H|H].
                        { exact H. }
                        { exfalso.
                          apply (wf_ports sc_wf2 p lt l'
                                 HltN2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                          split.
                          { apply (proj2 (link_end_mk_link (p, t) p)).
                            now (simpl; left; reflexivity). }
                          { exact Hl'p. } } }
                      (* [lt] joins [p] and [t] *)
                      assert (Hltp : link_end lt p).
                      { apply (proj2 (link_end_mk_link (p, t) p)).
                        now (simpl; left; reflexivity). }
                      assert (Hltt : link_end lt t).
                      { apply (proj2 (link_end_mk_link (p, t) t)).
                        now (simpl; right; reflexivity). }
                      (* conclude *)
                      change (far_endpoint_in A (nt_links sc_N2) p
                             = Some t).
                      apply (far_endpoint_in_Some_of_unique
                             (nt_links sc_N2) p t Hpt).
                      exists lt.
                      tauto. } }
                  { (* None: [c0] is not a wire, contradicting [Hwb] *)
                    unfold is_wire_conn in Hwb.
                    unfold wire_positions in Hwpc.
                    destruct c0 as [e1 e2]; destruct e1 as [i1|p1];
                      destruct e2 as [i2|p2];
                      simpl in Hwb, Hwpc;
                      now (try discriminate Hwpc; discriminate Hwb). } }
                { inversion Hjump. } }
              { inversion Hwb. } }
            { inversion Hwb. } }
          { (* r2res f = None: contradicts [r2_jump f = Some t] *)
            unfold r2_jump in Hjump.
            unfold r2res in Hjump, Hr2resf.
            destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp2.
            { (* wire_partner_of f = Some f' *)
              destruct sc_bb2 as [|nbb].
              { (* sc_bb2 = 0: [r2res f' = None] *)
                change (None = Some t) in Hjump.
                inversion Hjump. }
              { (* sc_bb2 = S nbb: [r2res f = Some p] *)
                unfold resolve_wire_endpoint in Hr2resf.
                change (match far_endpoint A N f with
                        | None => None
                        | Some e => if is_bound_port
                                              (Ar (fst (ru_lhs r2)))
                                              (Ar (snd (ru_lhs r2))) c d e
                                    then match wire_partner_of A Ar c d r2 e with
                                         | None => None
                                         | Some e' =>
                                             resolve_wire_endpoint
                                               A Ar N c d r2 nbb e'
                                         end
                                    else Some e
                        end = None) in Hr2resf.
                rewrite Hff in Hr2resf.
                rewrite Hnb in Hr2resf.
                change (Some p = None) in Hr2resf.
                inversion Hr2resf. } }
            { inversion Hjump. } } }
        { (* None: [r2_jump f = None] — [p] is an end of no link of [sc_N2] *)
          change (far_endpoint_in A (nt_links sc_N2) p = None).
          apply (far_endpoint_in_None_when_no_link (nt_links sc_N2) p).
          intros l Hl Hle.
          rewrite sc_links_N2 in Hl.
          apply (proj1 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l)) in Hl.
          destruct Hl as [Hl1 | Hl23].
          { (* [map crw2' Lk2]: [p]'s link [l0] is dropped, [rw2'e] reflects into [p] *)
            apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
              as [l0 [Hl0N [Hl0p Hl0f]]].
            assert (Hliwb : link_incident_wire_bound A Ar c d r2 l0 = true).
            { change (is_wire_bound_pos A Ar c d r2 (fst l0) ||
                      is_wire_bound_pos A Ar c d r2 (snd l0) = true).
              destruct Hl0f as [Hl0f|Hl0f].
              { now (rewrite Hl0f; rewrite Hwb; simpl; reflexivity). }
              { now (rewrite Hl0f; rewrite Hwb;
                    rewrite (orb_true_r (is_wire_bound_pos A Ar c d r2
                                          (fst l0)));
                    reflexivity). } }
            assert (Hl0drop : ~ In l0 Lk2).
            { intro H.
              apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link c d l')
                     && negb (link_incident_wire_bound A Ar c d r2 l'))
                     l0 (nt_links N))) in H.
              destruct H as [_ Hfilt].
              rewrite Hliwb in Hfilt.
              now lia. }
            assert (Hcd : c <> d).
            { unfold is_active_pair in Hap_cd.
              destruct Hap_cd as [Hcd _]. exact Hcd. }
            assert (Hrwe_p : forall e, rw2'e e = p -> e = p).
            { intros e He.
              unfold rw2'e in He.
              pose proof (rewire_endpoint_cases A Ar N c d r2 Hcd e) as Hrc.
              destruct Hrc as [Heq|Hfr].
              { rewrite Heq in He. exact He. }
              { destruct Hfr as [pr Hfr].
                rewrite Hfr in He.
                destruct p as [py pq].
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pr py pq).
                { exact He. }
                { exact Hp. } } }
            apply (proj1 (in_map_iff crw2' Lk2 l)) in Hl1
              as [l0' [Hl0'l Hl0N']].
            assert (Hl0'p : link_end l0' p).
            { unfold crw2', rw2', rewire_link in Hl0'l.
              subst l.
              apply (proj1 (link_end_mk_link
                     (rewire_endpoint A Ar N c d r2 (fst l0'),
                      rewire_endpoint A Ar N c d r2 (snd l0')) p)) in Hle.
              destruct Hle as [Hle|Hle].
              { assert (Hf : fst l0' = p).
                { apply (Hrwe_p (fst l0')). exact Hle. }
                now (left; exact Hf). }
              { assert (Hs : snd l0' = p).
                { apply (Hrwe_p (snd l0')). exact Hle. }
                now (right; exact Hs). } }
            assert (Hl0'N : In l0' (nt_links N)).
            { apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                   negb (is_main_main_link c d l')
                   && negb (link_incident_wire_bound A Ar c d r2 l'))
                   l0' (nt_links N))) in Hl0N'.
              exact (proj1 Hl0N'). }
            assert (Hneq : l0 <> l0').
            { intro Heq.
              apply Hl0drop.
              rewrite <- Heq in Hl0N'.
              exact Hl0N'. }
            exfalso.
            apply (wf_ports Hwf p l0 l0' Hl0N Hl0'N Hneq).
            split.
            { exact Hl0p. }
            { exact Hl0'p. } }
          { (* [cfl2 ++ wl2] *)
            apply (proj1 (in_app_iff cfl2 wl2 l)) in Hl23.
            destruct Hl23 as [Hl2 | Hl3].
            { (* [cfl2] *)
              exact (sc_p_not_in_cfl2 p Hp l Hl2 Hle). }
            { (* [wl2]: [p] is an end of no wire link (r2_jump f = None) *)
              set (F := fun cc : connection A =>
                     match wire_link A Ar N c d r2 cc with
                     | None => nil
                     | Some l' => l' :: nil
                     end).
              unfold wl2, wire_links in Hl3.
              change (In l (remove_dup_links (flat_map F (ru_conn r2)))) in Hl3.
              assert (Hl31 : In l (flat_map F (ru_conn r2))).
              { exact (In_remove_dup_links l (flat_map F (ru_conn r2)) Hl3). }
              assert (Hl32 : exists cc, In cc (ru_conn r2) /\ In l (F cc)).
              { exact (proj1 (in_flat_map F (ru_conn r2) l) Hl31). }
              destruct Hl32 as [cc [Hc Hlin]].
              unfold F in Hlin.
              destruct (wire_link A Ar N c d r2 cc) as [wlk|] eqn:Hwl.
              { (* Some wlk: [l] is the materialized wire link for [cc] *)
                destruct Hlin as [Hlin|Hlin].
                { (* [l = wlk] *)
                  subst l.
                  pose proof (wire_link_Some_char A Ar N c d r2 cc wlk Hwl) as Hchar.
                  destruct Hchar as [wi [wj [qi [qj [Hwpos [Hresi [Hresj [Hlq [Hnbqi Hnbqj]]]]]]]]].
                  (* [p] is an end of [mk_link qi qj] *)
                  assert (Hpq : p = qi \/ p = qj).
                  { apply (mk_link_end_cases qi qj p).
                    rewrite Hlq in Hle.
                    exact Hle. }
                  (* fp is f's wire partner; [r2_jump f = None] forces [r2res fp = None],
                     but [r2_partner_resolves] forces [r2res fp = Some qj] (or [qi]) —
                     contradiction. *)
                  pose proof (wire_bound_pos_has_partner A Ar c d r2 f Hwb) as Hwbp.
                  destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwpf.
                  { (* Some fp *)
                    destruct Hpq as [Hpqi|Hpqj].
                    { (* p = qi *)
                      subst p.
                      set (bi := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wi).
                      set (bj := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wj).
                      assert (Hresf : r2res f = Some qi).
                      { unfold r2res.
                        unfold r2res in Hresi.
                        destruct sc_bb2 as [|nbb] eqn:Hscbb2.
                        { (* sc_bb2 = 0: r2res bi = None, contradicting Hresi *)
                          unfold sc_bb2 in Hscbb2.
                          rewrite Hscbb2 in Hresi.
                          unfold resolve_wire_endpoint in Hresi.
                          simpl in Hresi.
                          discriminate Hresi. }
                        { (* sc_bb2 = S nbb *)
                          unfold resolve_wire_endpoint.
                          rewrite Hff. simpl.
                          rewrite Hnbqi. simpl.
                          reflexivity. } }
                      assert (Hcd : c <> d).
                      { unfold is_active_pair in Hap_cd.
                        destruct Hap_cd as [Hcd _]. exact Hcd. }
                      assert (Hcbi : conn_contains_bound A cc wi = true).
                      { destruct (wire_positions_contains A cc wi wj Hwpos) as [Hcbi _]. exact Hcbi. }
                      assert (Hi : wi < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
                      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hc wi Hcbi). }
                      assert (Hwpbi : wire_partner_of A Ar c d r2 bi = Some bj).
                      { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hc wi wj Hwpos Hi). }
                      assert (Hwbbi : is_wire_bound_pos A Ar c d r2 bi = true).
                      { exact (wire_partner_Some_is_wire_bound A Ar c d r2 bi bj Hwpbi). }
                      pose proof (r2_partner_resolves c d r2 Hcd Hc2 f fp bi bj qi qj
                                 Hwpf Hwpbi Hwb Hwbbi Hresf Hresi Hresj) as Hresfp.
                      unfold r2_jump in Hjump.
                      rewrite Hwpf in Hjump.
                      unfold r2res in Hjump.
                      unfold sc_bb2 in Hjump.
                      rewrite Hjump in Hresfp.
                      exact (none_neq_some qj Hresfp). }
                    { (* p = qj *)
                      subst p.
                      set (bi := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wi).
                      set (bj := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wj).
                      assert (Hresf : r2res f = Some qj).
                      { unfold r2res.
                        unfold r2res in Hresj.
                        destruct sc_bb2 as [|nbb] eqn:Hscbb2.
                        { (* sc_bb2 = 0: r2res bj = None, contradicting Hresj *)
                          unfold sc_bb2 in Hscbb2.
                          rewrite Hscbb2 in Hresj.
                          unfold resolve_wire_endpoint in Hresj.
                          simpl in Hresj.
                          discriminate Hresj. }
                        { (* sc_bb2 = S nbb *)
                          unfold resolve_wire_endpoint.
                          rewrite Hff. simpl.
                          rewrite Hnbqj. simpl.
                          reflexivity. } }
                      assert (Hcd : c <> d).
                      { unfold is_active_pair in Hap_cd.
                        destruct Hap_cd as [Hcd _]. exact Hcd. }
                      assert (Hcbi : conn_contains_bound A cc wi = true).
                      { destruct (wire_positions_contains A cc wi wj Hwpos) as [Hcbi _]. exact Hcbi. }
                      assert (Hi : wi < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
                      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hc wi Hcbi). }
                      assert (Hwpbi : wire_partner_of A Ar c d r2 bi = Some bj).
                      { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hc wi wj Hwpos Hi). }
                      assert (Hwpbj : wire_partner_of A Ar c d r2 bj = Some bi).
                      { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 bi bj Hwpbi). }
                      assert (Hwbbj : is_wire_bound_pos A Ar c d r2 bj = true).
                      { exact (wire_partner_Some_is_wire_bound A Ar c d r2 bj bi Hwpbj). }
                      pose proof (r2_partner_resolves c d r2 Hcd Hc2 f fp bj bi qj qi
                                 Hwpf Hwpbj Hwb Hwbbj Hresf Hresj Hresi) as Hresfp.
                      unfold r2_jump in Hjump.
                      rewrite Hwpf in Hjump.
                      unfold r2res in Hjump.
                      unfold sc_bb2 in Hjump.
                      rewrite Hjump in Hresfp.
                      discriminate Hresfp. } }
                  { (* None *)
                    destruct Hpq as [Hpqi|Hpqj].
                    { subst p. exact (Hwbp (eq_refl : None = None)). }
                    { subst p. exact (Hwbp (eq_refl : None = None)). } }
                  }
                { inversion Hlin. } }
              { inversion Hlin. } } } } }
      { (* f not wire-bound: Some (rw2'e f) *)
        change (far_endpoint_in A (nt_links N) p = Some f) in Hfp.
        (* [p] and [f] are the two distinct ends of a link of [N] *)
        assert (Hpnf : p <> f).
        { apply (far_endpoint_in_Some_distinct A (nt_links N) p f
                 (fun l Hl => wf_ends Hwf l Hl)).
          exact Hfp. }
        (* [l0] is the link of [N] joining [p] and [f] *)
        apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
          as [l0 [Hl0N [Hl0p Hl0f]]].
        (* [rw2'e] fixes [p] (a port outside [c d]) *)
        assert (Hrwp : rw2'e p = p).
        { unfold rw2'e.
          destruct p as [px pp].
          exact (rewire_endpoint_fixed_net N c d r2 px pp Hpc Hpd). }
        destruct p as [px pp].
        set (p := (px, pp)).
        destruct l0 as [[lx lu] [ly lv]].
        set (l0 := ((lx, lu), (ly, lv))).
        destruct Hl0p as [Hl0p|Hl0p].
        { (* [l0] = [p, f]: the first end is [p] *)
          injection Hl0p as Hlx Hlu. subst lx. subst lu.
          destruct Hl0f as [Hl0f|Hl0fs].
          { exfalso. apply Hpnf. exact Hl0f. }
          { (* [Hl0fs : (ly,lv) = f], so [l0] = [p, f] *)
            set (l2 := crw2' l0).
            (* [l2] = [mk_link p (rw2'e f)] *)
            assert (Hl2form : l2 = mk_link (px, pp) (rw2'e f)).
            { change ((ly, lv) = f) in Hl0fs.
              unfold l2. unfold crw2'. unfold rw2'.
              f_equal.
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (px, pp) = (px, pp)).
                exact (rewire_endpoint_fixed_net N c d r2 px pp Hpc Hpd). }
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (ly, lv) = rw2'e f).
                unfold rw2'e.
                rewrite <- Hl0fs.
                simpl.
                reflexivity. } }
            (* [l0] is kept in [Lk2] *)
            assert (Hl0Lk : In l0 Lk2).
            { unfold Lk2.
              apply (proj2 (filter_In (fun l : port_ref * port_ref =>
                     negb (is_main_main_link c d l)
                     && negb (link_incident_wire_bound A Ar c d r2 l))
                     l0 (nt_links N))).
              split.
              { exact Hl0N. }
              { assert (Hmml : is_main_main_link c d l0 = false).
                { simpl.
                  destruct (Nat.eqb px c) eqn:Hpcb.
                  { apply (proj1 (Nat.eqb_eq px c)) in Hpcb.
                    exfalso. apply Hpc. exact Hpcb. }
                  destruct (Nat.eqb px d) eqn:Hpdb.
                  { apply (proj1 (Nat.eqb_eq px d)) in Hpdb.
                    exfalso. apply Hpd. exact Hpdb. }
                  simpl. reflexivity. }
                assert (Hiwb : link_incident_wire_bound A Ar c d r2 l0 = false).
                { change ((ly, lv) = f) in Hl0fs.
                  change (is_wire_bound_pos A Ar c d r2 (px, pp)
                         || is_wire_bound_pos A Ar c d r2 (ly, lv) = false).
                  rewrite Hl0fs.
                  rewrite (sc_p_not_wire_bound (px, pp) Hpc Hpd).
                  rewrite Hwb.
                  reflexivity. }
                rewrite Hmml, Hiwb.
                reflexivity. } }
            (* [l2] is a link of [sc_N2] *)
            assert (Hl2N2 : In l2 (nt_links sc_N2)).
            { rewrite sc_links_N2.
              apply (proj2 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l2)).
              left.
              apply (proj2 (in_map_iff crw2' Lk2 l2)).
              exists l0.
              split. { reflexivity. } { exact Hl0Lk. } }
            (* [l2] joins [p] and [rw2'e f] *)
            assert (Hl2p : link_end l2 p).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((px, pp), (rw2'e f)) p)).
              simpl. left. reflexivity. }
            assert (Hl2f : link_end l2 (rw2'e f)).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((px, pp), (rw2'e f)) (rw2'e f))).
              simpl. right. reflexivity. }
            (* [p] <> [rw2'e f] (the two ends of the link [l2]) *)
            assert (Hpnrf : p <> rw2'e f).
            { intro Heq.
              set (Hends := wf_ends sc_wf2 l2 Hl2N2).
              rewrite Hl2form in Hends.
              unfold mk_link in Hends.
              destruct (PortRefOrder.leb (px, pp) (rw2'e f)) eqn:Hord.
              { change ((px, pp) <> rw2'e f) in Hends.
                exfalso. apply Hends. exact Heq. }
              { change (rw2'e f <> (px, pp)) in Hends.
                exfalso. apply Hends. symmetry. exact Heq. } }
            (* [l2] is the unique link of [sc_N2] incident to [p] *)
            assert (Huniq : forall l', In l' (nt_links sc_N2) -> link_end l' p -> l' = l2).
            { intros l' Hl'N2 Hl'p.
              destruct (classic (l' = l2)) as [H|H].
              { exact H. }
              { exfalso.
                apply (wf_ports sc_wf2 p l2 l' Hl2N2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                split. { exact Hl2p. } { exact Hl'p. } } }
            (* conclude *)
            change (far_endpoint_in A (nt_links sc_N2) p = Some (rw2'e f)).
            apply (far_endpoint_in_Some_of_unique (nt_links sc_N2) p (rw2'e f) Hpnrf).
            exists l2.
            tauto. } }
        { (* [l0] = [f, p]: the second end is [p] *)
          injection Hl0p as Hly' Hlv'. subst ly. subst lv.
          destruct Hl0f as [Hl0fs|Hl0f].
          { (* [Hl0fs : (lx,lu) = f], so [l0] = [f, p] *)
            set (l2 := crw2' l0).
            (* [l2] = [mk_link (rw2'e f) p] *)
            assert (Hl2form : l2 = mk_link (rw2'e f) (px, pp)).
            { change ((lx, lu) = f) in Hl0fs.
              unfold l2. unfold crw2'. unfold rw2'.
              f_equal.
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (lx, lu) = rw2'e f).
                unfold rw2'e.
                rewrite <- Hl0fs.
                simpl.
                reflexivity. }
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (px, pp) = (px, pp)).
                exact (rewire_endpoint_fixed_net N c d r2 px pp Hpc Hpd). } }
            assert (Hl0Lk : In l0 Lk2).
            { unfold Lk2.
              apply (proj2 (filter_In (fun l : port_ref * port_ref =>
                     negb (is_main_main_link c d l)
                     && negb (link_incident_wire_bound A Ar c d r2 l))
                     l0 (nt_links N))).
              split.
              { exact Hl0N. }
              { assert (Hmml : is_main_main_link c d l0 = false).
                { simpl.
                  destruct (Nat.eqb px c) eqn:Hpcb.
                  { apply (proj1 (Nat.eqb_eq px c)) in Hpcb.
                    exfalso. apply Hpc. exact Hpcb. }
                  destruct (Nat.eqb px d) eqn:Hpdb.
                  { apply (proj1 (Nat.eqb_eq px d)) in Hpdb.
                    exfalso. apply Hpd. exact Hpdb. }
                  now (simpl; destruct (Nat.eqb lx c); destruct (Nat.eqb lx d);
                      destruct (Nat.eqb lu 0); destruct (Nat.eqb pp 0);
                      simpl; reflexivity). }
                assert (Hiwb : link_incident_wire_bound A Ar c d r2 l0 = false).
                { change ((lx, lu) = f) in Hl0fs.
                  change (is_wire_bound_pos A Ar c d r2 (lx, lu)
                         || is_wire_bound_pos A Ar c d r2 (px, pp) = false).
                  rewrite Hl0fs.
                  rewrite Hwb.
                  rewrite (sc_p_not_wire_bound (px, pp) Hpc Hpd).
                  reflexivity. }
                rewrite Hmml, Hiwb.
                reflexivity. } }
            assert (Hl2N2 : In l2 (nt_links sc_N2)).
            { rewrite sc_links_N2.
              apply (proj2 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l2)).
              left.
              apply (proj2 (in_map_iff crw2' Lk2 l2)).
              exists l0.
              split. { reflexivity. } { exact Hl0Lk. } }
            assert (Hl2p : link_end l2 p).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((rw2'e f), (px, pp)) p)).
              simpl. right. reflexivity. }
            assert (Hl2f : link_end l2 (rw2'e f)).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((rw2'e f), (px, pp)) (rw2'e f))).
              simpl. left. reflexivity. }
            assert (Hpnrf : p <> rw2'e f).
            { intro Heq.
              set (Hends := wf_ends sc_wf2 l2 Hl2N2).
              rewrite Hl2form in Hends.
              unfold mk_link in Hends.
              destruct (PortRefOrder.leb (rw2'e f) (px, pp)) eqn:Hord.
              { change (rw2'e f <> (px, pp)) in Hends.
                exfalso. apply Hends. symmetry. exact Heq. }
              { change ((px, pp) <> rw2'e f) in Hends.
                exfalso. apply Hends. exact Heq. } }
            assert (Huniq : forall l', In l' (nt_links sc_N2) -> link_end l' p -> l' = l2).
            { intros l' Hl'N2 Hl'p.
              destruct (classic (l' = l2)) as [H|H].
              { exact H. }
              { exfalso.
                apply (wf_ports sc_wf2 p l2 l' Hl2N2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                split. { exact Hl2p. } { exact Hl'p. } } }
            change (far_endpoint_in A (nt_links sc_N2) p = Some (rw2'e f)).
            apply (far_endpoint_in_Some_of_unique (nt_links sc_N2) p (rw2'e f) Hpnrf).
            exists l2.
            tauto. }
          { exfalso. simpl in Hl0f. apply Hpnf. exact Hl0f. } } } }
    { (* None *)
      simpl.
      change (far_endpoint_in A (nt_links sc_N2) p = None).
      apply (far_endpoint_in_None_when_no_link (nt_links sc_N2) p).
      intros l Hl Hle.
      exact (sc_p_no_link_when_none p Hp Hpc Hpd Hfp l Hl Hle). }
  Qed.

  (* The terminal of the [r1] resolution of [p] in [sc_N2] (where [r2]'s wires
     are already materialized) is the [rw2'e]-image of the terminal of the
     order-independent combined resolution [comb_resolve] in [N]. The
     [n + sc_bb2] bound accounts for the extra steps [comb_resolve] takes to
     walk the [r2] wire sub-chain step-by-step. *)
  (* --- Helpers for [sc_wl_char] --- *)

  (* An [r2]-wire-bound port is a [c d] port, hence (by [Hdisj]) not an [a b]
     port, so it is not an [r1]-wire-bound port. *)
  Local Lemma sc_f_not_r1wb (f : port_ref) (Hwb : is_wire_bound_pos A Ar c d r2 f = true) :
    is_wire_bound_pos A Ar a b r1 f = false.
  Proof.
    destruct f as [fx fp].
    apply (is_wire_bound_pos_cd (fx, fp)) in Hwb.
    simpl in Hwb.
    destruct Hwb as [Hfc|Hfd].
    - subst fx.
      unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (c, fp)) as [i|] eqn:Hbp.
      { destruct (Nat.eqb c a) eqn:Hca.
        { apply (proj1 (Nat.eqb_eq c a)) in Hca. exfalso. apply (proj1 Hdisj). exact (eq_sym Hca). }
        destruct (Nat.eqb c b) eqn:Hcb.
        { apply (proj1 (Nat.eqb_eq c b)) in Hcb. exfalso. apply (proj1 (proj2 (proj2 Hdisj))). exact (eq_sym Hcb). }
        unfold bound_pos_of in Hbp. rewrite Hca, Hcb in Hbp. simpl in Hbp. discriminate Hbp. }
      { reflexivity. }
    - subst fx.
      unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (d, fp)) as [i|] eqn:Hbp.
      { destruct (Nat.eqb d a) eqn:Hda.
        { apply (proj1 (Nat.eqb_eq d a)) in Hda. exfalso. apply (proj1 (proj2 Hdisj)). exact (eq_sym Hda). }
        destruct (Nat.eqb d b) eqn:Hdb.
        { apply (proj1 (Nat.eqb_eq d b)) in Hdb. exfalso. apply (proj2 (proj2 (proj2 Hdisj))). exact (eq_sym Hdb). }
        unfold bound_pos_of in Hbp. rewrite Hda, Hdb in Hbp. simpl in Hbp. discriminate Hbp. }
      { reflexivity. }
  Qed.

  (* A [Some] result of [r2_jump] pins down the wire partner and the [r2]
     resolution of that partner. *)
  Local Lemma r2_jump_Some_char (f : port_ref) (e : port_ref) (H : r2_jump f = Some e) :
    exists f', wire_partner_of A Ar c d r2 f = Some f' /\ r2res f' = Some e.
  Proof.
    unfold r2_jump in H.
    destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp.
    - change (r2res f' = Some e) in H.
      exists f'. split.
      { reflexivity. }
      { exact H. }
    - change (None = Some e) in H.
      discriminate H.
  Qed.

  (* A port whose agent is neither [a] nor [b] is not an [r1] boundary port. *)
  Local Lemma not_ab_port_not_r1bound (x : nat) (Hxa : x <> a) (Hxb : x <> b) (p : nat) :
    is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, p) = false.
  Proof.
    unfold is_bound_port.
    assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, p) = None).
    { unfold bound_pos_of.
      assert (Hfa : Nat.eqb x a = false). { exact (proj2 (Nat.eqb_neq x a) Hxa). }
      assert (Hfb : Nat.eqb x b = false). { exact (proj2 (Nat.eqb_neq x b) Hxb). }
      rewrite Hfa. simpl. rewrite Hfb. simpl. reflexivity. }
    rewrite Hnone. simpl. reflexivity.
  Qed.

  (* A freshened RHS port is not an [r1] boundary port: its fresh agent id is
     absent from [N], hence distinct from [a] and [b]. *)
  Local Lemma fresh_port_not_r1bound (pr : port_ref) :
    is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (freshen_pr A N pr) = false.
  Proof.
    unfold is_bound_port, freshen_pr.
    assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b ((fresh_id A N (fst pr)), snd pr) = None).
    { unfold bound_pos_of.
      assert (Ha : has_agent A N a). { unfold has_agent. rewrite Hol1. intro H. discriminate H. }
      assert (Hb : has_agent A N b). { unfold has_agent. rewrite Hol2. intro H. discriminate H. }
      assert (Hneq_a : fresh_id A N (fst pr) <> a).
      { intro Hc.
        assert (Hina : In a (map fst (nt_agents N))). { exact (proj1 (has_agent_In A N a) Ha). }
        rewrite <- Hc in Hina.
        apply (fresh_id_notin_N A N (fst pr)) in Hina.
        exact Hina. }
      assert (Hneq_b : fresh_id A N (fst pr) <> b).
      { intro Hc.
        assert (Hinb : In b (map fst (nt_agents N))). { exact (proj1 (has_agent_In A N b) Hb). }
        rewrite <- Hc in Hinb.
        apply (fresh_id_notin_N A N (fst pr)) in Hinb.
        exact Hinb. }
      assert (Hfa : Nat.eqb (fresh_id A N (fst pr)) a = false). { exact (proj2 (Nat.eqb_neq (fresh_id A N (fst pr)) a) Hneq_a). }
      assert (Hfb : Nat.eqb (fresh_id A N (fst pr)) b = false). { exact (proj2 (Nat.eqb_neq (fresh_id A N (fst pr)) b) Hneq_b). }
      rewrite Hfa. simpl. rewrite Hfb. simpl. reflexivity. }
    rewrite Hnone. simpl. reflexivity.
  Qed.

  (* Rewiring a [c] port of [N] by [r2] either keeps it or freshens it to an
     RHS port; it never yields an [r1] boundary port. *)
  Local Lemma rw2e_c_fp (fp : nat) :
    rw2'e (c, fp) = (c, fp) \/ exists pr : port_ref, rw2'e (c, fp) = freshen_pr A N pr.
  Proof.
    unfold rw2'e, rewire_endpoint.
    cbn.
    assert (Heq : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
    rewrite Heq.
    cbn.
    destruct fp as [| fp'].
    { (* fp = 0 *)
      cbn.
      left. reflexivity. }
    { (* fp = S fp' *)
      cbn.
      destruct (Ar (fst (ru_lhs r2))) as [| m'].
      { (* Ar = 0 *)
        cbn.
        left. reflexivity. }
      { (* Ar = S m' *)
        cbn.
        destruct (Nat.leb fp' m') eqn:Hhi.
        { (* in range *)
          cbn.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (fp' - 0)) as [c2|].
          { destruct (handoff_port A c2) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { (* out of range *)
          left. reflexivity. } } }
  Qed.

  (* Rewiring a [d] port of [N] by [r2] either keeps it or freshens it to an
     RHS port; it never yields an [r1] boundary port. *)
  Local Lemma rw2e_d_fp (fp : nat) :
    rw2'e (d, fp) = (d, fp) \/ exists pr : port_ref, rw2'e (d, fp) = freshen_pr A N pr.
  Proof.
    unfold rw2'e, rewire_endpoint.
    cbn.
    assert (Hneqc : Nat.eqb d c = false). { apply (proj2 (Nat.eqb_neq d c)). exact (fun H => proj1 Hap_cd (eq_sym H)). }
    assert (Heq : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
    rewrite Hneqc.
    cbn.
    rewrite Heq.
    cbn.
    destruct fp as [| fp'].
    { (* fp = 0 *)
      cbn.
      left. reflexivity. }
    { (* fp = S fp' *)
      cbn.
      destruct (Ar (snd (ru_lhs r2))) as [| m'].
      { (* Ar = 0 *)
        cbn.
        left. reflexivity. }
      { (* Ar = S m' *)
        cbn.
        destruct (Nat.leb fp' m') eqn:Hhi.
        { (* in range *)
          cbn.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (Ar (fst (ru_lhs r2)) + (fp' - 0))) as [c2|].
          { destruct (handoff_port A c2) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { (* out of range *)
          left. reflexivity. } } }
  Qed.

  (* If [rw2'e f] is an [r1] boundary port, then [f] is fixed by [rw2'e]:
     [rewire_endpoint] only moves [c]/[d] ports (to themselves or to a fresh
     RHS port), so an [r1]-boundary result forces [f] to be an [a]/[b] port,
     which [rewire_endpoint] leaves unchanged. *)
  Local Lemma rw2e_r1bound_fixed (f : port_ref)
        (H : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e f) = true) :
    f = rw2'e f.
  Proof.
    destruct f as [fx fp].
    destruct (Nat.eqb fx c) eqn:Hfc.
    { (* fx = c *)
      apply (proj1 (Nat.eqb_eq fx c)) in Hfc. subst fx.
      exfalso.
      destruct (rw2e_c_fp fp) as [Hcfp | [pr Hpr]].
      { rewrite Hcfp in H.
        rewrite (not_ab_port_not_r1bound c (fun H => proj1 Hdisj (eq_sym H)) (fun H => proj1 (proj2 (proj2 Hdisj)) (eq_sym H)) fp) in H.
        discriminate H. }
      { rewrite Hpr in H.
        rewrite (fresh_port_not_r1bound pr) in H.
        discriminate H. } }
    destruct (Nat.eqb fx d) eqn:Hfd.
    { (* fx = d *)
      apply (proj1 (Nat.eqb_eq fx d)) in Hfd. subst fx.
      exfalso.
      destruct (rw2e_d_fp fp) as [Hdfp | [pr Hpr]].
      { rewrite Hdfp in H.
        rewrite (not_ab_port_not_r1bound d (fun H => proj1 (proj2 Hdisj) (eq_sym H)) (fun H => proj2 (proj2 (proj2 Hdisj)) (eq_sym H)) fp) in H.
        discriminate H. }
      { rewrite Hpr in H.
        rewrite (fresh_port_not_r1bound pr) in H.
        discriminate H. } }
    { (* fx <> c, fx <> d *)
      symmetry.
      unfold rw2'e.
      apply (rewire_endpoint_fixed_net N c d r2 fx fp (eqb_false_is_ne fx c Hfc) (eqb_false_is_ne fx d Hfd)). }
  Qed.

  (* An [r1] boundary port is an [a] or [b] port. *)
  Local Lemma r1bound_ab_port (e : port_ref)
        (H : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true) :
    fst e = a \/ fst e = b.
  Proof.
    destruct e as [ex ep].
    unfold is_bound_port in H.
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (ex, ep)) as [i|] eqn:Hbp.
    { destruct (Nat.eqb ex a) eqn:Hfa.
      { apply (proj1 (Nat.eqb_eq ex a)) in Hfa. subst ex. left. reflexivity. }
      destruct (Nat.eqb ex b) eqn:Hfb.
      { apply (proj1 (Nat.eqb_eq ex b)) in Hfb. subst ex. right. reflexivity. }
      { exfalso.
        unfold bound_pos_of in Hbp.
        rewrite Hfa, Hfb in Hbp.
        simpl in Hbp.
        discriminate Hbp. } }
    { simpl in H. discriminate H. }
  Qed.

  (* [comb_resolve] is monotone in its step budget: extending the budget by
     one step preserves a [Some] result. [comb_resolve n p = Some e] means the
     deterministic walk from [p] reaches a non-wire-bound port [e] within
     [<= n] steps (each far-endpoint hop or wire jump consumes one step), so
     the extra step is simply unused. Base case: a 1-step walk terminates
     immediately at a non-wire-bound endpoint, hence so does the 2-step walk. *)
  Local Lemma comb_resolve_mono (n : nat) (wlp e : port_ref) :
    comb_resolve (S n) wlp = Some e -> comb_resolve (S (S n)) wlp = Some e.
  Proof.
    revert wlp e.
    induction n as [|n' IHn']; intros wlp e H.
    { (* [n = 0]: one-level [change] on both sides, then case-split the walk *)
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve 0 e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve 0 e'
              end
            else Some e0
        end = Some e) in H.
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve 1 e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve 1 e'
              end
            else Some e0
        end = Some e).
      destruct (far_endpoint A N wlp) as [f|] eqn:Hfe.
      { (* [Some f] *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { (* [f] r1-wire-bound: the 1-step walk is [None] *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { simpl in H. discriminate H. }
          { discriminate H. } }
        { (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound: the 1-step walk is [None] *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { simpl in H. discriminate H. }
            { discriminate H. } }
          { (* [f] not wire-bound: both walks terminate at [f] *)
            exact H. } } }
      { (* [None] *)
        discriminate H. } }
    { (* [n = S n']: the wire-bound branches consume one step, so the IH
          lands on the partner; the non-wire-bound branch terminates at [f]. *)
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve (S n') e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve (S n') e'
              end
            else Some e0
        end = Some e) in H.
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve (S (S n')) e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve (S (S n')) e'
              end
            else Some e0
        end = Some e).
      destruct (far_endpoint A N wlp) as [f|] eqn:Hfe.
      { (* [Some f] *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { (* [f] r1-wire-bound: continuation from the partner [fp] *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { apply (IHn' fp e). exact H. }
          { discriminate H. } }
        { (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound: continuation from the partner [fp] *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { apply (IHn' fp e). exact H. }
            { discriminate H. } }
          { (* [f] not wire-bound: both walks terminate at [f] *)
            exact H. } } }
      { (* [None] *)
        discriminate H. } }
  Qed.

  (* Multi-step monotonicity: extending the budget by any amount preserves
     a [Some] result. Follows by iterating [comb_resolve_mono]. *)
  Local Lemma comb_resolve_mono_multi (n m : nat) (wlp e : port_ref) :
    comb_resolve (S n) wlp = Some e -> comb_resolve (S (n + m)) wlp = Some e.
  Proof.
    induction m as [|m' IHm']; intro H.
    { rewrite Nat.add_0_r. exact H. }
    { rewrite Nat.add_succ_r.
      apply (comb_resolve_mono (n + m') wlp e).
      apply IHm'. exact H. }
  Qed.



  (* [comb_resolve] simulates the [r2] wire resolution: if the [r2] resolution
     of [q] (bounded by [n]) reaches [e] and [e] is not [r1]-wire-bound, then
     the combined walk from [q] (with the same budget) also reaches [e]. The
     [r2] chain is followed because every [r2]-wire-bound port is not
     [r1]-wire-bound ([sc_f_not_r1wb]). *)
  Local Lemma comb_resolve_sim_r2 (n : nat) (q : port_ref) :
    forall e, resolve_wire_endpoint A Ar N c d r2 n q = Some e ->
    is_wire_bound_pos A Ar a b r1 e = false ->
    comb_resolve n q = Some e.
  Proof.
    revert q.
    induction n as [|n' IHn']; intros q e Hres Hnb1.
    { simpl in Hres. discriminate Hres. }
    { cbn in Hres.
      destruct (far_endpoint A N q) as [g|] eqn:Hfe.
      { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g) eqn:Hbg.
        { destruct (wire_partner_of A Ar c d r2 g) as [gp|] eqn:Hwp.
          { change (resolve_wire_endpoint A Ar N c d r2 n' gp = Some e) in Hres.
            assert (Hgwb : is_wire_bound_pos A Ar c d r2 g = true).
            { exact (wire_partner_Some_is_wire_bound A Ar c d r2 g gp Hwp). }
            assert (Hgnb1 : is_wire_bound_pos A Ar a b r1 g = false).
            { exact (sc_f_not_r1wb g Hgwb). }
            pose proof (IHn' gp e Hres Hnb1) as HIH.
            unfold comb_resolve. cbn. rewrite Hfe. cbn.
            destruct (is_wire_bound_pos A Ar a b r1 g) eqn:Hwb1.
            { discriminate Hgnb1. }
            destruct (is_wire_bound_pos A Ar c d r2 g) eqn:Hwb2.
            { rewrite Hwp. change (comb_resolve n' gp = Some e). exact HIH. }
            { discriminate Hgwb. } }
          { change (None = Some e) in Hres. discriminate Hres. } }
        { change (Some g = Some e) in Hres. injection Hres as He. subst e.
          assert (Hgnb2 : is_wire_bound_pos A Ar c d r2 g = false).
          { destruct (is_wire_bound_pos A Ar c d r2 g) eqn:Hb.
            { assert (Hbound : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g = true).
              { apply (wire_bound_implies_bound A Ar c d r2 g). exact Hb. }
              rewrite Hbg in Hbound. discriminate Hbound. }
            { reflexivity. } }
          unfold comb_resolve. cbn. rewrite Hfe. cbn.
          destruct (is_wire_bound_pos A Ar a b r1 g) eqn:Hwb1.
          { discriminate Hnb1. }
          destruct (is_wire_bound_pos A Ar c d r2 g) eqn:Hwb2.
          { discriminate Hgnb2. }
          { reflexivity. } } }
      { cbn in Hres. discriminate Hres. } }
  Qed.

  (* Extending the [comb_resolve] budget preserves a [Some] result: a walk that
     terminates within [n] steps also terminates within [n + m] steps. *)
  Local Lemma comb_resolve_ext (n m : nat) (wlp e : port_ref) :
    comb_resolve n wlp = Some e -> comb_resolve (n + m) wlp = Some e.
  Proof.
    intro H.
    destruct n as [|n0].
    { simpl in H. discriminate H. }
    { rewrite Nat.add_succ_l.
      exact (comb_resolve_mono_multi n0 m wlp e H). }
  Qed.

  (* [rewire_endpoint] is the identity on a port that is not a boundary port
     of the rule: the rewire only touches the two boundary positions. *)
  Local Lemma rewire_endpoint_not_bound (e : port_ref) :
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false ->
    rewire_endpoint A Ar N c d r2 e = e.
  Proof.
    intro Hnb.
    unfold is_bound_port, bound_pos_of in Hnb.
    unfold rewire_endpoint.
    destruct e as [x p].
    destruct p as [|p0].
    { destruct (Nat.eqb x c); [reflexivity | destruct (Nat.eqb x d); [reflexivity | reflexivity]]. }
    { simpl.
      destruct (Nat.eqb x c) eqn:Hx1.
      { apply (proj1 (Nat.eqb_eq x c)) in Hx1. subst x.
        destruct (Nat.leb (S p0) (Ar (fst (ru_lhs r2)))) eqn:Hhi.
        { simpl in Hnb. discriminate Hnb. }
        { destruct (Ar (fst (ru_lhs r2))) as [|m'].
          { simpl. reflexivity. }
          { simpl in Hhi.
            destruct (p0 <=? m') eqn:Hpm.
            { discriminate Hhi. }
            { simpl. reflexivity. } } } }
      { destruct (Nat.eqb x d) eqn:Hx2.
        { apply (proj1 (Nat.eqb_eq x d)) in Hx2. subst x.
          destruct (Nat.leb (S p0) (Ar (snd (ru_lhs r2)))) eqn:Hhi.
          { simpl in Hnb. discriminate Hnb. }
          { destruct (Ar (snd (ru_lhs r2))) as [|m'].
            { simpl. reflexivity. }
            { simpl in Hhi.
              destruct (p0 <=? m') eqn:Hpm.
              { discriminate Hhi. }
              { simpl. reflexivity. } } } }
        { simpl. reflexivity. } } }
  Qed.

  (* bound_pos_of Some -> the port's agent is one of the two rule agents. *)
  Local Lemma bound_pos_agent (aa ab a1 a2 : nat) (e : port_ref) (i : nat) :
    bound_pos_of aa ab a1 a2 e = Some i -> fst e = a1 \/ fst e = a2.
  Proof.
    intro H.
    destruct e as [x p].
    unfold bound_pos_of in H.
    destruct (Nat.eqb x a1) eqn:Hx1.
    { left. apply (proj1 (Nat.eqb_eq x a1)) in Hx1. exact Hx1. }
    destruct (Nat.eqb x a2) eqn:Hx2.
    { right. apply (proj1 (Nat.eqb_eq x a2)) in Hx2. exact Hx2. }
    change (None = Some i) in H. discriminate H.
  Qed.
  
  (* If e is r2-boundary (is_bound_port c d), then e is not r1-wire-bound. *)
  Local Lemma sc_bound_r2_not_r1wb (e : port_ref)
      (Hbp : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true) :
    is_wire_bound_pos A Ar a b r1 e = false.
  Proof.
    unfold is_bound_port in Hbp.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i'|] eqn:Hbp2.
    { unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|] eqn:Hbp1.
      { pose proof (bound_pos_agent (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i Hbp1) as Hag1.
        pose proof (bound_pos_agent (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i' Hbp2) as Hag2.
        destruct Hag1 as [Hfa|Hfb].
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc. }
          { exfalso. apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd. } }
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc. }
          { exfalso. apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. } } }
      { simpl. reflexivity. } }
    { simpl in Hbp. discriminate Hbp. }
  Qed.
  
  (* The combined walk from [q] follows the r2 t_chain [l] to its terminal [t],
     whose far endpoint [e] is r1-wire-bound with partner [esc]; the walk then
     jumps to [esc]. Total [length l] steps. *)
  Local Lemma comb_resolve_r2chain_step (n : nat) (q : port_ref) (l : list port_ref)
        (t e esc : port_ref)
        (Hchain : t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) q l)
        (Hlast : t_last l = Some t)
        (Hstep : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) t = None)
        (Hfe_t : far_endpoint A N t = Some e)
        (Hwbe : is_wire_bound_pos A Ar a b r1 e = true)
        (Hwpe : wire_partner_of A Ar a b r1 e = Some esc) :
    comb_resolve (n + length l) q = comb_resolve n esc.
  Proof.
    induction Hchain as [Hbase | pb ptl Hrest Hch Hch2 IH].
    { (* base: l = q :: nil, t = q (q is now Hbase) *)
      injection Hlast as Htq. subst t.
      simpl.
      assert (Hb : n + 1 = S n). { lia. }
      rewrite Hb.
      unfold comb_resolve. cbn.
      rewrite Hfe_t. cbn.
      destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1.
      { destruct (wire_partner_of A Ar a b r1 e) eqn:Hwp1.
        { injection Hwpe as Hesc. subst esc.
          reflexivity. }
        { discriminate Hwpe. } }
      { discriminate Hwbe. } }
    { (* inductive: l = pb :: ptl :: Hrest *)
      simpl.
      rewrite Nat.add_succ_r.
      unfold comb_resolve. cbn.
      destruct (far_endpoint A N pb) as [e0|] eqn:Hfe_q.
      { (* Some e0 *)
        unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e0) eqn:Hbp.
        { (* true: Hch : wire_partner_of ... r2 e0 = Some ptl *)
          destruct (is_wire_bound_pos A Ar a b r1 e0) eqn:Hwb1.
          { (* e0 r1-wire-bound: contradicts e0 r2-boundary *)
            pose proof (sc_bound_r2_not_r1wb e0 Hbp) as Hcontra.
            change (is_wire_bound_pos A Ar a b r1 e0 = false) in Hcontra.
            rewrite Hcontra in Hwb1. discriminate Hwb1. }
          destruct (is_wire_bound_pos A Ar c d r2 e0) eqn:Hwb2.
          { (* e0 r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 e0) eqn:Hwp2.
            { (* Some p: walk takes comb_resolve (n + length (ptl :: Hrest)) p *)
              injection Hch as Hpp. subst p.
              assert (Hlast' : t_last (ptl :: Hrest) = Some t).
              { rewrite (t_last_cons pb (ptl :: Hrest) (cons_ne_nil ptl Hrest)) in Hlast.
                exact Hlast. }
              exact (IH Hlast'). }
            { (* None: contradicts Hch *)
              change (None = Some ptl) in Hch. discriminate Hch. } }
          { (* e0 not r2-wire-bound *)
            pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e0 ptl Hch) as Hwb2t.
            change (is_wire_bound_pos A Ar c d r2 e0 = true) in Hwb2t.
            rewrite Hwb2t in Hwb2. discriminate Hwb2. } }
        { (* false: t_step pb = None, contradicts Hch *)
          change (None = Some ptl) in Hch. discriminate Hch. } }
      { (* None: t_step pb = None *)
        unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        change (None = Some ptl) in Hch. discriminate Hch. } }
  Qed.


  (* The combined walk from [q] (head of an r2 t_chain [lq] ending at [bterm],
     whose far endpoint [e] is r1-wire-bound with partner [esc]) follows the
     chain to [bterm] then jumps to [esc]; hence [esc] is visited after
     [length lq + 1] steps. *)
  Local Lemma comb_walk_r2chain_reaches_esc (q bterm e esc : port_ref) (lq : list port_ref)
      (Hclq : t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) q lq)
      (Hlastq : t_last lq = Some bterm)
      (Hfe_t : far_endpoint A N bterm = Some e)
      (Hwbe_e : is_wire_bound_pos A Ar a b r1 e = true)
      (Hwp_e : wire_partner_of A Ar a b r1 e = Some esc) :
    In esc (comb_walk (length lq + 1) q).
  Proof.
    induction Hclq.
    - (* base: lq = b0 :: nil, bterm = b0 *)
      injection Hlastq as Hb0b. subst bterm.
      assert (Hb : length (b0 :: nil) + 1 = 2). { simpl. reflexivity. }
      rewrite Hb.
      (* [comb_walk 2 b0 = b0 :: comb_walk 1 esc]: b0's far endpoint [e] is
         r1-wire-bound with partner [esc] *)
      assert (Hw2 : comb_walk 2 b0 = b0 :: comb_walk 1 esc).
      { unfold comb_walk. cbn.
        rewrite Hfe_t. cbn.
        destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1.
        { destruct (wire_partner_of A Ar a b r1 e) eqn:Hwp1.
          { injection Hwp_e as Hesc. subst esc. simpl. reflexivity. }
          { discriminate Hwp_e. } }
        { discriminate Hwbe_e. } }
      rewrite Hw2.
      right.
      (* [comb_walk 1 esc = esc :: nil] (one step always records the start) *)
      assert (Hw1 : comb_walk 1 esc = esc :: nil).
      { unfold comb_walk. cbn.
        destruct (far_endpoint A N esc) as [f|] eqn:Hfe2.
        { destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
          { destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp2.
            { simpl. reflexivity. } { simpl. reflexivity. } }
          { destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
            { destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp3.
              { simpl. reflexivity. } { simpl. reflexivity. } }
            { simpl. reflexivity. } } }
        { simpl. reflexivity. } }
      rewrite Hw1. left. reflexivity.
    - (* inductive: lq = b0 :: b' :: tl *)
      assert (Hb : length (b0 :: b' :: tl) + 1 = S (S (length (b' :: tl)))).
      { simpl. lia. }
      rewrite Hb.
      pose proof (t_step_Some_char A Ar N c d r2
                (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) b0 b' H) as Hstc.
      destruct Hstc as [f [Hfe0 [Hbp0 Hwp0]]].
      (* [f] is r2-boundary, hence not r1-wire-bound *)
      assert (Hf_not_r1wb : is_wire_bound_pos A Ar a b r1 f = false).
      { exact (sc_bound_r2_not_r1wb f Hbp0). }
      (* [f] is r2-wire-bound (it has wire partner [b']) *)
      assert (Hf_r2wb : is_wire_bound_pos A Ar c d r2 f = true).
      { exact (wire_partner_Some_is_wire_bound A Ar c d r2 f b' Hwp0). }
      (* the walk from [b0] takes the r2 branch to [b'] *)
      assert (Hw : comb_walk (S (S (length (b' :: tl)))) b0
                   = b0 :: comb_walk (S (length (b' :: tl))) b').
      { unfold comb_walk. cbn.
        rewrite Hfe0. cbn.
        rewrite Hf_not_r1wb. cbn.
        rewrite Hf_r2wb. cbn.
        destruct (wire_partner_of A Ar c d r2 f) eqn:Hwp2.
        { injection Hwp0 as Hbb. subst b'. simpl. reflexivity. }
        { discriminate Hwp0. } }
      rewrite Hw.
      right.
      (* goal: [In esc (comb_walk (S (length (b' :: tl))) b')] = IH *)
      assert (Hb2 : S (length (b' :: tl)) = length (b' :: tl) + 1). { lia. }
      rewrite Hb2.
      assert (Hlast' : t_last (b' :: tl) = Some bterm).
      { rewrite (t_last_cons b0 (b' :: tl) (cons_ne_nil b' tl)) in Hlastq.
        exact Hlastq. }
      exact (IHHclq Hlast').
  Qed.

  (* The next port of the combined walk from [bs]: [Some e'] when the walk
     jumps from [bs] to [e'] (the far endpoint of [bs] is a wire-bound port of
     [r1] or [r2] with partner [e']), and [None] when the walk stops at [bs]. *)
  Local Definition comb_next (bs : port_ref) : option port_ref :=
    match far_endpoint A N bs with
    | None => None
    | Some e =>
        if is_wire_bound_pos A Ar a b r1 e then
          match wire_partner_of A Ar a b r1 e with
          | None => None
          | Some e' => Some e'
          end
        else if is_wire_bound_pos A Ar c d r2 e then
          match wire_partner_of A Ar c d r2 e with
          | None => None
          | Some e' => Some e'
          end
        else None
    end.

  (* One step of [comb_walk]: peel off the start port and continue from the
     next port (or stop). *)
  Local Lemma comb_walk_step (n : nat) (bs : port_ref) :
    comb_walk (S n) bs =
      match comb_next bs with
      | Some e' => bs :: comb_walk n e'
      | None => bs :: nil
      end.
  Proof.
    unfold comb_next.
    destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
    - (* far endpoint [f] present *)
      assert (Hlhs : comb_walk (S n) bs =
            match far_endpoint A N bs with
            | None => bs :: nil
            | Some e =>
                if is_wire_bound_pos A Ar a b r1 e then
                  match wire_partner_of A Ar a b r1 e with
                  | None => bs :: nil
                  | Some e' => bs :: comb_walk n e'
                  end
                else if is_wire_bound_pos A Ar c d r2 e then
                  match wire_partner_of A Ar c d r2 e with
                  | None => bs :: nil
                  | Some e' => bs :: comb_walk n e'
                  end
                else bs :: nil
            end).
      { reflexivity. }
      rewrite Hlhs.
      rewrite Hfe.
      cbn.
      destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
      + destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
        * cbn. reflexivity.
        * cbn. reflexivity.
      + destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
        * destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
          { cbn. reflexivity. }
          { cbn. reflexivity. }
        * cbn. reflexivity.
    - (* far endpoint absent *)
      simpl. rewrite Hfe. simpl. reflexivity.
  Qed.

  (* A terminating combined walk is stable under one extra step: once the walk
     reaches its terminal (a port whose far endpoint is non-wire-bound), a
     further step adds nothing. Induct on [n]; in the step case the first jump
     of both walks is the same, so the induction hypothesis applies to the
     continuation. *)
  Local Lemma comb_walk_stable_one (n : nat) (p e : port_ref) :
    comb_resolve n p = Some e -> comb_walk (S n) p = comb_walk n p.
  Proof.
    revert p e.
    induction n as [|n' IHn']; intros p e H.
    - (* [n = 0]: [comb_resolve 0 p = None] *)
      simpl in H. inversion H.
    - (* [n = S n'] *)
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + (* far endpoint [f] present *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        * (* [f] r1-wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* partner [fp]: both walks jump to [fp] *)
            simpl in H. rewrite Hfe in H. simpl in H.
            rewrite Hib1 in H. simpl in H. rewrite Hwp1 in H. simpl in H.
            apply IHn' in H.
            rewrite (comb_walk_step (S n') p), (comb_walk_step n' p).
            assert (Hnext : comb_next p = Some fp).
            { unfold comb_next. rewrite Hfe. cbn.
              rewrite Hib1. cbn. rewrite Hwp1. cbn. reflexivity. }
            rewrite Hnext.
            change (match Some fp with Some e' => p :: comb_walk (S n') e'
                     | None => p :: nil end)
              with (p :: comb_walk (S n') fp).
            change (match Some fp with Some e' => p :: comb_walk n' e'
                     | None => p :: nil end)
              with (p :: comb_walk n' fp).
            rewrite H. reflexivity. }
          { (* no partner: [comb_resolve (S n') p = None] *)
            simpl in H. rewrite Hfe in H. simpl in H.
            rewrite Hib1 in H. simpl in H. rewrite Hwp1 in H. simpl in H.
            inversion H. }
        * (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* partner [fp]: both walks jump to [fp] *)
              simpl in H. rewrite Hfe in H. simpl in H.
              rewrite Hib1 in H. simpl in H. rewrite Hib2 in H. simpl in H.
              rewrite Hwp2 in H. simpl in H.
              apply IHn' in H.
              rewrite (comb_walk_step (S n') p), (comb_walk_step n' p).
              assert (Hnext : comb_next p = Some fp).
              { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
                rewrite Hib2. cbn. rewrite Hwp2. cbn. reflexivity. }
              rewrite Hnext.
              change (match Some fp with Some e' => p :: comb_walk (S n') e'
                       | None => p :: nil end)
                with (p :: comb_walk (S n') fp).
              change (match Some fp with Some e' => p :: comb_walk n' e'
                       | None => p :: nil end)
                with (p :: comb_walk n' fp).
              rewrite H. reflexivity. }
            { (* no partner: [comb_resolve (S n') p = None] *)
              simpl in H. rewrite Hfe in H. simpl in H.
              rewrite Hib1 in H. simpl in H. rewrite Hib2 in H. simpl in H.
              rewrite Hwp2 in H. simpl in H.
              inversion H. } }
          { (* [f] non-wire-bound: the walk stops at [p] *)
            simpl in H. rewrite Hfe in H. simpl in H.
            rewrite Hib1 in H. simpl in H. rewrite Hib2 in H. simpl in H.
            (* [H : Some f = Some e]; the goal does not depend on [e] *)
            rewrite (comb_walk_step (S n') p), (comb_walk_step n' p).
            assert (Hnext : comb_next p = None).
            { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
              rewrite Hib2. cbn. reflexivity. }
            rewrite Hnext.
            (* both sides reduce to [p :: nil]; the recursive call sits in the
               discarded [Some] branch, so no over-unfolding *)
            reflexivity. }
      + (* far endpoint absent: [comb_resolve (S n') p = None] *)
        simpl in H. rewrite Hfe in H. simpl in H. inversion H.
  Qed.

  (* A terminating combined walk is stable under any number of extra steps:
     once the walk reaches its terminal, further steps add nothing. Iterates
     [comb_walk_stable_one] along [comb_resolve_ext]. *)
  Local Lemma comb_walk_stable (n : nat) (p e : port_ref) :
    comb_resolve n p = Some e -> forall k, comb_walk (n + k) p = comb_walk n p.
  Proof.
    intros Hterm k.
    induction k as [|k' IHk'].
    - rewrite Nat.add_0_r. reflexivity.
    - (* [k = S k']: [comb_walk (n + S k') p = comb_walk n p] *)
      rewrite Nat.add_succ_r.
      assert (Hst : comb_walk (S (n + k')) p = comb_walk (n + k') p).
      { apply (comb_walk_stable_one (n + k') p e).
        apply (comb_resolve_ext n k' p e). exact Hterm. }
      rewrite Hst.
      apply IHk'.
  Qed.

  (* Successor characterization: in a terminating combined walk, the port
     immediately after [q] is [comb_next q]. Stated as: if the walk from [p]
     is [pre ++ q :: r :: rest], then [comb_next q = Some r]. Induct on the
     budget [B], peeling off the head port at each step. *)
  Local Lemma comb_walk_succ (B : nat) :
    forall (p t : port_ref),
      comb_resolve B p = Some t ->
      forall (pre : list port_ref) (q r : port_ref) (rest : list port_ref),
        comb_walk B p = pre ++ q :: r :: rest -> comb_next q = Some r.
  Proof.
    induction B as [|B' IH].
    - intros p t Hterm pre q r rest Hwalk. simpl in Hterm. inversion Hterm.
    - intros p t Hterm pre q r rest Hwalk.
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + (* far endpoint [f] present *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        * (* [f] r1-wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* partner [fp]: [comb_walk (S B') p = p :: comb_walk B' fp] *)
            simpl in Hwalk.
            rewrite Hfe in Hwalk. simpl in Hwalk.
            rewrite Hib1 in Hwalk. simpl in Hwalk.
            rewrite Hwp1 in Hwalk. simpl in Hwalk.
            destruct pre as [ | x pre'].
            { (* [pre = nil]: [q = p], [comb_walk B' fp = r :: rest] *)
              injection Hwalk as Hpq Htail. subst q.
              (* [Htail : comb_walk B' fp = r :: rest] *)
              assert (Hwalk2 : comb_walk (S B') p = p :: r :: rest).
              { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl.
                rewrite Hwp1. simpl. rewrite Htail. reflexivity. }
              assert (Hstep : comb_walk (S B') p =
                    match comb_next p with
                    | Some e' => p :: comb_walk B' e'
                    | None => p :: nil
                    end).
              { exact (comb_walk_step B' p). }
              rewrite Hstep in Hwalk2.
              destruct (comb_next p) as [e'|].
              { (* [comb_next p = Some e']: [comb_walk B' e' = r :: rest] *)
                simpl in Hwalk2. injection Hwalk2 as Hc.
                assert (Hnl : comb_walk B' e' <> nil).
                { intro Hnil. rewrite Hc in Hnil. inversion Hnil. }
                pose proof (comb_walk_head B' e' (comb_walk B' e') eq_refl
                                 Hnl r rest Hc) as He.
                rewrite He. reflexivity. }
              { (* [comb_next p = None] *)
                simpl in Hwalk2. inversion Hwalk2. } }
            { (* [pre = x :: pre']: [p = x], [comb_walk B' fp = pre' ++ q :: r :: rest] *)
              injection Hwalk as Hpx Htail. subst x.
              simpl in Hterm. rewrite Hfe in Hterm. simpl in Hterm.
              rewrite Hib1 in Hterm. simpl in Hterm.
              rewrite Hwp1 in Hterm. simpl in Hterm.
              apply (IH fp t Hterm) in Htail.
              exact Htail. } }
          { (* no partner: [comb_walk (S B') p = p :: nil], too short *)
            simpl in Hwalk.
            rewrite Hfe in Hwalk. simpl in Hwalk.
            rewrite Hib1 in Hwalk. simpl in Hwalk.
            rewrite Hwp1 in Hwalk. simpl in Hwalk.
            assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
            rewrite (length_app pre (q :: r :: rest)) in Hlen.
            simpl in Hlen. lia. }
        * (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* partner [fp]: [comb_walk (S B') p = p :: comb_walk B' fp] *)
              simpl in Hwalk.
              rewrite Hfe in Hwalk. simpl in Hwalk.
              rewrite Hib1 in Hwalk. simpl in Hwalk.
              rewrite Hib2 in Hwalk. simpl in Hwalk.
              rewrite Hwp2 in Hwalk. simpl in Hwalk.
              destruct pre as [ | x pre'].
              { (* [pre = nil]: [q = p], [comb_walk B' fp = r :: rest] *)
                injection Hwalk as Hpq Htail. subst q.
                (* [Htail : comb_walk B' fp = r :: rest] *)
                assert (Hwalk2 : comb_walk (S B') p = p :: r :: rest).
                { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl.
                  rewrite Hib2. simpl. rewrite Hwp2. simpl.
                  rewrite Htail. reflexivity. }
                assert (Hstep : comb_walk (S B') p =
                      match comb_next p with
                      | Some e' => p :: comb_walk B' e'
                      | None => p :: nil
                      end).
                { exact (comb_walk_step B' p). }
                rewrite Hstep in Hwalk2.
                destruct (comb_next p) as [e'|].
                { (* [comb_next p = Some e'] *)
                  simpl in Hwalk2. injection Hwalk2 as Hc.
                  assert (Hnl : comb_walk B' e' <> nil).
                  { intro Hnil. rewrite Hc in Hnil. inversion Hnil. }
                  pose proof (comb_walk_head B' e' (comb_walk B' e') eq_refl
                                   Hnl r rest Hc) as He.
                  rewrite He. reflexivity. }
                { (* [comb_next p = None] *)
                  simpl in Hwalk2. inversion Hwalk2. } }
              { (* [pre = x :: pre'] *)
                injection Hwalk as Hpx Htail. subst x.
                simpl in Hterm. rewrite Hfe in Hterm. simpl in Hterm.
                rewrite Hib1 in Hterm. simpl in Hterm.
                rewrite Hib2 in Hterm. simpl in Hterm.
                rewrite Hwp2 in Hterm. simpl in Hterm.
                apply (IH fp t Hterm) in Htail.
                exact Htail. } }
            { (* no partner: [comb_walk (S B') p = p :: nil] *)
              simpl in Hwalk.
              rewrite Hfe in Hwalk. simpl in Hwalk.
              rewrite Hib1 in Hwalk. simpl in Hwalk.
              rewrite Hib2 in Hwalk. simpl in Hwalk.
              rewrite Hwp2 in Hwalk. simpl in Hwalk.
              assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
              rewrite (length_app pre (q :: r :: rest)) in Hlen.
              simpl in Hlen. lia. } }
          { (* [f] non-wire-bound: [comb_walk (S B') p = p :: nil] *)
            simpl in Hwalk.
            rewrite Hfe in Hwalk. simpl in Hwalk.
            rewrite Hib1 in Hwalk. simpl in Hwalk.
            rewrite Hib2 in Hwalk. simpl in Hwalk.
            assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
            rewrite (length_app pre (q :: r :: rest)) in Hlen.
            simpl in Hlen. lia. }
      + (* no far endpoint: [comb_walk (S B') p = p :: nil], too short *)
        simpl in Hwalk. rewrite Hfe in Hwalk. simpl in Hwalk.
        (* [Hwalk : p :: nil = pre ++ q :: r :: rest]; lengths disagree *)
        assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
        rewrite (length_app pre (q :: r :: rest)) in Hlen. simpl in Hlen. lia.
  Qed.

  (* [In x (l ++ a :: nil)] means [x] is in [l] or [x = a]. Used to peel the
     trailing element off an [In] hypothesis. *)
  Local Lemma in_app_singleton (T : Type) (x : T) (l : list T) (z : T) :
    In x (l ++ z :: nil) -> In x l \/ x = z.
  Proof.
    intro H. induction l as [ | y l' IH].
    - cbn in H. destruct H as [Hheq | H1].
      { right. symmetry. exact Hheq. }
      { exfalso. cbn in H1. inversion H1. }
    - cbn in H. destruct H as [Hheq | H1].
      { left. cbn. left. exact Hheq. }
      { destruct (IH H1) as [Hl | Heq].
        { left. cbn. right. exact Hl. }
        { right. exact Heq. } }
  Qed.

  (* [NoDup (x :: x :: l)] is impossible: [x] appears twice. *)
  Local Lemma nodup_no_double_head (T : Type) (x : T) (l : list T) :
    NoDup (x :: x :: l) -> False.
  Proof.
    intros Hnodup.
    inversion Hnodup.
    apply H1.
    simpl. left. reflexivity.
  Qed.

  (* [NoDup (x :: l)] and [In x l] are contradictory. *)
  Local Lemma nodup_cons_contra (T : Type) (x : T) (l : list T) :
    NoDup (x :: l) -> In x l -> False.
  Proof.
    intros Hnodup Hin.
    inversion Hnodup.
    exact (H1 Hin).
  Qed.

  (* [In p l] decomposes [l] as [pre_a ++ p :: pre_b]. *)
  Local Lemma in_split_at' (T : Type) (p : T) (l : list T) :
    In p l -> exists pre_a pre_b, l = pre_a ++ p :: pre_b.
  Proof.
    induction l as [ | z l0 IHl].
    - intros H. inversion H.
    - intros H. cbn in H. destruct H as [Hheq | H2].
      { subst z. exists nil, l0. simpl. reflexivity. }
      { destruct (IHl H2) as [pre_a [pre_b Heq]].
        exists (z :: pre_a), pre_b.
        rewrite Heq. simpl. reflexivity. }
  Qed.

  (* Left-associated append associativity: [(l ++ l1) ++ l2 = l ++ (l1 ++ l2)]. *)
  Local Lemma app_assoc' (T : Type) (l l1 l2 : list T) :
    (l ++ l1) ++ l2 = l ++ (l1 ++ l2).
  Proof.
    induction l as [ | x l0 IHl].
    - simpl. reflexivity.
    - simpl. f_equal. apply IHl.
  Qed.

  (* [In x l'] implies [In x (l ++ l')]. *)
  Local Lemma in_app_r' (T : Type) (x : T) (l l' : list T) :
    In x l' -> In x (l ++ l').
  Proof.
    intros H.
    induction l as [ | y l0 IHl].
    - simpl. exact H.
    - simpl. right. exact IHl.
  Qed.

  (* If [p] is in [pre''], the walk from [fp] is [fp :: pre'' ++ bl :: nil],
     and [comb_next p = Some fp], then [fp] appears in the tail
     [pre'' ++ bl :: nil]: the deterministic walk steps from [p] back to [fp],
     so [fp] is visited twice. *)
  Local Lemma fp_in_tail (B' : nat) (fp p bl t : port_ref)
      (pre'' : list port_ref)
      (Hres_fp : comb_resolve B' fp = Some t)
      (Hc : comb_walk B' fp = fp :: pre'' ++ bl :: nil)
      (Hnext : comb_next p = Some fp)
      (Hhin : In p pre'') :
    In fp (pre'' ++ bl :: nil).
  Proof.
    destruct (in_split_at' _ p pre'' Hhin) as [pre_a [pre_b Heq_split]].
    rewrite Heq_split in Hc.
    rewrite Heq_split.
    (* Hc : comb_walk B' fp = fp :: (pre_a ++ p :: pre_b) ++ bl :: nil *)
    (* Goal: In fp ((pre_a ++ p :: pre_b) ++ bl :: nil) *)
    destruct pre_b as [ | r0 rest0].
    { (* pre_b = nil: the element after [p] is [bl]; hence [bl = fp]. *)
      assert (Happ : (pre_a ++ p :: nil) ++ bl :: nil = pre_a ++ p :: bl :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ in Hc.
      assert (Hwalk : comb_walk B' fp = (fp :: pre_a) ++ p :: bl :: nil).
      { rewrite Hc. simpl. reflexivity. }
      pose proof (comb_walk_succ B' fp t Hres_fp (fp :: pre_a) p bl nil Hwalk)
        as Hsucc.
      assert (Heq : Some fp = Some bl).
      { rewrite <- Hsucc. symmetry. exact Hnext. }
      injection Heq as Hbl. subst bl.
      assert (Happ2 : (pre_a ++ p :: nil) ++ fp :: nil = pre_a ++ p :: fp :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ2.
      apply in_app_r'.
      simpl. right. simpl. left. reflexivity. }
    { (* pre_b = r0 :: rest0: the element after [p] is [r0]; hence [r0 = fp]. *)
      assert (Happ : (pre_a ++ p :: r0 :: rest0) ++ bl :: nil
                    = pre_a ++ p :: r0 :: rest0 ++ bl :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ in Hc.
      assert (Hwalk : comb_walk B' fp =
            (fp :: pre_a) ++ p :: r0 :: rest0 ++ bl :: nil).
      { rewrite Hc. simpl. reflexivity. }
      pose proof (comb_walk_succ B' fp t Hres_fp (fp :: pre_a) p r0
            (rest0 ++ bl :: nil) Hwalk) as Hsucc.
      assert (Heq : Some fp = Some r0).
      { rewrite <- Hsucc. symmetry. exact Hnext. }
      injection Heq as Hr0. subst r0.
      assert (Happ2 : (pre_a ++ p :: fp :: rest0) ++ bl :: nil
                    = pre_a ++ p :: fp :: rest0 ++ bl :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ2.
      apply in_app_r'.
      simpl. right. simpl. left. reflexivity. }
  Qed.

  (* A terminating combined walk is a simple path: no port repeats. The walk is
     deterministic (each step is [comb_next]) and reaches a natural stop; a
     revisit would loop and never reach the terminal. Induct on the budget. *)
  Local Lemma comb_walk_nodup_term (B : nat) :
    forall (p t : port_ref),
      comb_resolve B p = Some t -> NoDup (comb_walk B p).
  Proof.
    induction B as [|B' IH].
    - intros p t Hterm. simpl in Hterm. inversion Hterm.
    - intros p t Hterm.
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + (* far endpoint [f] present *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        * (* r1-wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* partner [fp]: [comb_walk (S B') p = p :: comb_walk B' fp] *)
            assert (Hstep : comb_walk (S B') p =
                  match comb_next p with
                  | Some e' => p :: comb_walk B' e'
                  | None => p :: nil
                  end).
            { exact (comb_walk_step B' p). }
            rewrite Hstep.
            assert (Hnext : comb_next p = Some fp).
            { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
              rewrite Hwp1. cbn. reflexivity. }
            rewrite Hnext.
            change (match Some fp with Some e' => p :: comb_walk B' e'
                          | None => p :: nil end) with (p :: comb_walk B' fp).
            apply NoDup_cons.
            { (* ~ In p (comb_walk B' fp): the acyclicity step.
                The walk from [p] terminates at a natural stop [bl]. If [p]
                appears in the continuation, the walk revisits [p]; by
                determinism the suffix from the second [p] equals the whole
                walk, a length impossibility. *)
              intro Hret.
              pose proof (comb_walk_reaches_last (S B') p t Hterm) as Hrl.
              destruct Hrl as [bl [pre [Hwalk_rl [Hfe_bl [Hnb1 Hnb2]]]]].
              assert (Hwalk2 : p :: comb_walk B' fp = pre ++ bl :: nil).
              { rewrite <- Hwalk_rl.
                rewrite Hstep. rewrite Hnext.
                change (match Some fp with Some e' => p :: comb_walk B' e'
                          | None => p :: nil end) with (p :: comb_walk B' fp).
                reflexivity. }
              destruct pre as [ | x pre'].
              { (* pre = nil: [p :: comb_walk B' fp = bl :: nil] *)
                injection Hwalk2 as Hpb Hc. subst bl.
                (* [comb_walk B' fp = nil], but [Hret : In p nil] *)
                rewrite Hc in Hret. inversion Hret. }
              { (* pre = x :: pre' *)
                injection Hwalk2 as Hpx Hc. subst x.
                (* [comb_walk B' fp = pre' ++ bl :: nil] *)
                rewrite Hc in Hret.
                (* [Hret : In p (pre' ++ bl :: nil)] *)
                (* [p <> bl]: [bl] is a natural stop, but [p] has a
                   wire-bound far endpoint. *)
                assert (Hneq : p <> bl).
                { intro Heq. subst p.
                  rewrite Hfe in Hfe_bl.
                  injection Hfe_bl as Htf. subst t.
                  rewrite Hnb1 in Hib1. discriminate. }
                (* [In p (pre' ++ bl :: nil)] and [p <> bl] imply
                   [In p pre']. *)
                assert (Hin : In p pre').
                { destruct (in_app_singleton _ p pre' bl Hret) as [Hinpre | Heq].
                  { exact Hinpre. }
                  { contradiction. } }
                (* [fp] appears twice in [comb_walk B' fp]: once as the start,
                   once after [p] (the walk jumps from [p] to [fp]). Contradicts
                   the IH (NoDup). *)
                assert (Hres_fp : comb_resolve B' fp = Some t).
                { apply (proj2 (comb_resolve_from_walk B' fp t)).
                  exists bl, pre'.
                  split; [exact Hc | split; [exact Hfe_bl | split; [exact Hnb1 | exact Hnb2]]]. }
                pose proof (IH fp t Hres_fp) as Hnodup.
                (* [pre'] is non-empty (contains [p]) *)
                assert (Hpre_ne : pre' <> nil).
                { intro Hnil. rewrite Hnil in Hin. inversion Hin. }
                (* The head of [comb_walk B' fp] is [fp] (by [comb_walk_head]);
                   since [comb_walk B' fp = pre' ++ bl :: nil] and [pre' <> nil],
                   the head of [pre'] is [fp]. *)
                destruct pre' as [ | y pre''].
                { apply Hpre_ne. reflexivity. }
                { (* pre' = y :: pre'' *)
                  assert (Hl : comb_walk B' fp = y :: pre'' ++ bl :: nil).
                  { rewrite Hc. simpl. reflexivity. }
                  assert (Hnl : y :: pre'' ++ bl :: nil <> nil).
                  { intro Hnil. simpl in Hnil. inversion Hnil. }
                  assert (Hy : y = fp).
                  { apply (comb_walk_head B' fp (y :: pre'' ++ bl :: nil)
                        Hl Hnl y (pre'' ++ bl :: nil)).
                    reflexivity. }
                  subst y.
                  (* pre' = fp :: pre''; walk = fp :: pre'' ++ bl :: nil *)
                  (* Hnodup : NoDup (comb_walk B' fp) = NoDup (fp :: pre'' ++ bl :: nil) *)
                  (* Hnotin : ~ In fp (pre'' ++ bl :: nil) *)
                  (* Hin : In p (fp :: pre'') *)
                  cbn in Hin. destruct Hin as [Hpeq | Hin1].
                  { (* p = fp: the walk from fp steps to fp; fp is in the tail *)
                    subst p.
                    (* Hnext : comb_next fp = Some fp *)
                    destruct pre'' as [ | z pre2b].
                    { (* pre'' = nil: walk = fp :: bl :: nil *)
                      assert (Hwalk : comb_walk B' fp =
                            nil ++ fp :: bl :: nil).
                      { rewrite Hc. simpl. reflexivity. }
                      pose proof (comb_walk_succ B' fp t Hres_fp
                            nil fp bl nil Hwalk) as Hsucc.
                      assert (Heq : Some fp = Some bl).
                      { rewrite <- Hsucc. symmetry. exact Hnext. }
                      injection Heq as Hbl. subst bl.
                      rewrite Hc in Hnodup. simpl in Hnodup.
                      exact (nodup_no_double_head _ fp nil Hnodup). }
                    { (* pre'' = z :: pre2b *)
                      assert (Hwalk : comb_walk B' fp =
                            nil ++ fp :: z :: pre2b ++ bl :: nil).
                      { rewrite Hc. simpl. reflexivity. }
                      pose proof (comb_walk_succ B' fp t Hres_fp
                            nil fp z (pre2b ++ bl :: nil) Hwalk) as Hsucc.
                      assert (Heq : Some fp = Some z).
                      { rewrite <- Hsucc. symmetry. exact Hnext. }
                      injection Heq as Hz. subst z.
                      rewrite Hc in Hnodup. simpl in Hnodup.
                      exact (nodup_no_double_head _ fp (pre2b ++ bl :: nil) Hnodup). } }
                  { (* In p pre'': the next step from p is fp; fp is in the tail.
                      p appears in pre''; the walk from fp visits p then steps
                      back to fp; so fp appears twice in the walk. Contradicts
                      NoDup. (Proof by induction on pre'' to locate p.) *)
                    pose proof (fp_in_tail B' fp p bl t pre'' Hres_fp Hc Hnext
                          Hin1) as Hfp_tail.
                    (* Hfp_tail : In fp (pre'' ++ bl :: nil) *)
                    rewrite Hc in Hnodup.
                    exact (nodup_cons_contra _ fp (pre'' ++ bl :: nil)
                          Hnodup Hfp_tail). } } } }
            { (* NoDup (comb_walk B' fp): the continuation resolves to [t] *)
              apply (IH fp t).
              { (* prove comb_resolve B' fp = Some t *)
                pose proof (comb_walk_reaches_last (S B') p t Hterm) as Hrl.
                destruct Hrl as [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
                assert (Hwalk2 : p :: comb_walk B' fp = pre ++ bl :: nil).
                { assert (Hs : comb_walk (S B') p = p :: comb_walk B' fp).
                  { pose proof (comb_walk_step B' p) as Hstep0.
                    rewrite Hstep0.
                    assert (Hn : comb_next p = Some fp).
                    { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
                      rewrite Hwp1. cbn. reflexivity. }
                    rewrite Hn.
                    change (match Some fp with Some e' => p :: comb_walk B' e'
                                  | None => p :: nil end) with (p :: comb_walk B' fp).
                    reflexivity. }
                  rewrite <- Hs. exact Hwalk. }
                destruct pre as [ | x pre'].
                { injection Hwalk2 as Hpb Hc. subst bl.
                  rewrite Hfe in Hfe_bl. injection Hfe_bl as Htf. subst t.
                  rewrite Hnb1 in Hib1. discriminate. }
                { injection Hwalk2 as Hpx Hc. subst x.
                  apply (proj2 (comb_resolve_from_walk B' fp t)).
                  exists bl, pre'.
                  split. { exact Hc. }
                  { exact (conj Hfe_bl (conj Hnb1 Hnb2)). } } }
              }
            }
          { (* no partner: [comb_walk (S B') p = p :: nil] *)
            assert (Hstep : comb_walk (S B') p =
                  match comb_next p with
                  | Some e' => p :: comb_walk B' e'
                  | None => p :: nil
                  end).
            { exact (comb_walk_step B' p). }
            rewrite Hstep.
            assert (Hnext : comb_next p = None).
            { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
              rewrite Hwp1. cbn. reflexivity. }
            rewrite Hnext.
            change (match None with Some e' => p :: comb_walk B' e'
                          | None => p :: nil end) with (p :: nil).
            apply NoDup_cons.
              { intro H. inversion H. }
              apply NoDup_nil. }
        * (* not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* partner [fp]: [comb_walk (S B') p = p :: comb_walk B' fp] *)
              assert (Hstep : comb_walk (S B') p =
                    match comb_next p with
                    | Some e' => p :: comb_walk B' e'
                    | None => p :: nil
                    end).
              { exact (comb_walk_step B' p). }
              rewrite Hstep.
              assert (Hnext : comb_next p = Some fp).
              { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
                rewrite Hib2. cbn. rewrite Hwp2. cbn. reflexivity. }
              rewrite Hnext.
              change (match Some fp with Some e' => p :: comb_walk B' e'
                            | None => p :: nil end) with (p :: comb_walk B' fp).
              apply NoDup_cons.
              { intro Hret.
                (* Acyclicity (r2 partner): same argument as the r1 branch.
                   The walk from [p] terminates at a natural stop [bl]; if [p]
                   appears in the continuation, the deterministic walk revisits
                   [fp], contradicting the IH (NoDup). *)
                pose proof (comb_walk_reaches_last (S B') p t Hterm) as Hrl.
                destruct Hrl as [bl [pre [Hwalk_rl [Hfe_bl [Hnb1 Hnb2]]]]].
                assert (Hwalk2 : p :: comb_walk B' fp = pre ++ bl :: nil).
                { rewrite <- Hwalk_rl.
                  rewrite Hstep. rewrite Hnext.
                  change (match Some fp with Some e' => p :: comb_walk B' e'
                            | None => p :: nil end) with (p :: comb_walk B' fp).
                  reflexivity. }
                destruct pre as [ | x pre'].
                { (* pre = nil: [p :: comb_walk B' fp = bl :: nil] *)
                  injection Hwalk2 as Hpb Hc. subst bl.
                  rewrite Hc in Hret. inversion Hret. }
                { (* pre = x :: pre' *)
                  injection Hwalk2 as Hpx Hc. subst x.
                  (* [comb_walk B' fp = pre' ++ bl :: nil] *)
                  rewrite Hc in Hret.
                  (* [p <> bl]: [bl] is a natural stop, but [p]'s far endpoint
                     [f] is r2-wire-bound. *)
                  assert (Hneq : p <> bl).
                  { intro Heq. subst p.
                    rewrite Hfe in Hfe_bl.
                    injection Hfe_bl as Htf. subst t.
                    rewrite Hnb2 in Hib2. discriminate. }
                  assert (Hin : In p pre').
                  { destruct (in_app_singleton _ p pre' bl Hret) as [Hinpre | Heq].
                    { exact Hinpre. }
                    { contradiction. } }
                  assert (Hres_fp : comb_resolve B' fp = Some t).
                  { apply (proj2 (comb_resolve_from_walk B' fp t)).
                    exists bl, pre'.
                    split; [exact Hc | split; [exact Hfe_bl | split; [exact Hnb1 | exact Hnb2]]]. }
                  pose proof (IH fp t Hres_fp) as Hnodup.
                  assert (Hpre_ne : pre' <> nil).
                  { intro Hnil. rewrite Hnil in Hin. inversion Hin. }
                  destruct pre' as [ | y pre''].
                  { apply Hpre_ne. reflexivity. }
                  { (* pre' = y :: pre'' *)
                    assert (Hl : comb_walk B' fp = y :: pre'' ++ bl :: nil).
                    { rewrite Hc. simpl. reflexivity. }
                    assert (Hnl : y :: pre'' ++ bl :: nil <> nil).
                    { intro Hnil. simpl in Hnil. inversion Hnil. }
                    assert (Hy : y = fp).
                    { apply (comb_walk_head B' fp (y :: pre'' ++ bl :: nil)
                          Hl Hnl y (pre'' ++ bl :: nil)).
                      reflexivity. }
                    subst y.
                    cbn in Hin. destruct Hin as [Hpeq | Hin1].
                    { (* p = fp: the walk from fp steps to fp; fp is in the tail *)
                      subst p.
                      destruct pre'' as [ | z pre2b].
                      { (* pre'' = nil: walk = fp :: bl :: nil *)
                        assert (Hwalk : comb_walk B' fp =
                              nil ++ fp :: bl :: nil).
                        { rewrite Hc. simpl. reflexivity. }
                        pose proof (comb_walk_succ B' fp t Hres_fp
                              nil fp bl nil Hwalk) as Hsucc.
                        assert (Heq : Some fp = Some bl).
                        { rewrite <- Hsucc. symmetry. exact Hnext. }
                        injection Heq as Hbl. subst bl.
                        rewrite Hc in Hnodup. simpl in Hnodup.
                        exact (nodup_no_double_head _ fp nil Hnodup). }
                      { (* pre'' = z :: pre2b *)
                        assert (Hwalk : comb_walk B' fp =
                              nil ++ fp :: z :: pre2b ++ bl :: nil).
                        { rewrite Hc. simpl. reflexivity. }
                        pose proof (comb_walk_succ B' fp t Hres_fp
                              nil fp z (pre2b ++ bl :: nil) Hwalk) as Hsucc.
                        assert (Heq : Some fp = Some z).
                        { rewrite <- Hsucc. symmetry. exact Hnext. }
                        injection Heq as Hz. subst z.
                        rewrite Hc in Hnodup. simpl in Hnodup.
                        exact (nodup_no_double_head _ fp (pre2b ++ bl :: nil) Hnodup). } }
                    { (* In p pre'': the next step from p is fp; fp is in the tail. *)
                      pose proof (fp_in_tail B' fp p bl t pre'' Hres_fp Hc Hnext
                            Hin1) as Hfp_tail.
                      rewrite Hc in Hnodup.
                      exact (nodup_cons_contra _ fp (pre'' ++ bl :: nil)
                            Hnodup Hfp_tail). } } } }
              { (* NoDup (comb_walk B' fp): the continuation resolves to [t] *)
                apply (IH fp t).
                { (* prove comb_resolve B' fp = Some t *)
                  pose proof (comb_walk_reaches_last (S B') p t Hterm) as Hrl.
                  destruct Hrl as [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
                  assert (Hwalk2 : p :: comb_walk B' fp = pre ++ bl :: nil).
                  { assert (Hs : comb_walk (S B') p = p :: comb_walk B' fp).
                    { pose proof (comb_walk_step B' p) as Hstep0.
                      rewrite Hstep0.
                      assert (Hn : comb_next p = Some fp).
                      { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
                        rewrite Hib2. cbn. rewrite Hwp2. cbn. reflexivity. }
                      rewrite Hn.
                      change (match Some fp with Some e' => p :: comb_walk B' e'
                                    | None => p :: nil end) with (p :: comb_walk B' fp).
                      reflexivity. }
                    rewrite <- Hs. exact Hwalk. }
                  destruct pre as [ | x pre'].
                  { injection Hwalk2 as Hpb Hc. subst bl.
                    rewrite Hfe in Hfe_bl. injection Hfe_bl as Htf. subst t.
                    rewrite Hnb2 in Hib2. discriminate. }
                  { injection Hwalk2 as Hpx Hc. subst x.
                    apply (proj2 (comb_resolve_from_walk B' fp t)).
                    exists bl, pre'.
                    split. { exact Hc. }
                    { exact (conj Hfe_bl (conj Hnb1 Hnb2)). } } }
                }
              }
            { (* no partner: [comb_walk (S B') p = p :: nil] *)
              assert (Hstep : comb_walk (S B') p =
                    match comb_next p with
                    | Some e' => p :: comb_walk B' e'
                    | None => p :: nil
                    end).
              { exact (comb_walk_step B' p). }
              rewrite Hstep.
              assert (Hnext : comb_next p = None).
              { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
                rewrite Hib2. cbn. rewrite Hwp2. cbn. reflexivity. }
              rewrite Hnext.
              change (match None with Some e' => p :: comb_walk B' e'
                            | None => p :: nil end) with (p :: nil).
              apply NoDup_cons.
                { intro H. inversion H. }
                apply NoDup_nil. }
          }
          { (* non-wire-bound: [comb_walk (S B') p = p :: nil] *)
            assert (Hstep : comb_walk (S B') p =
                  match comb_next p with
                  | Some e' => p :: comb_walk B' e'
                  | None => p :: nil
                  end).
            { exact (comb_walk_step B' p). }
            rewrite Hstep.
            assert (Hnext : comb_next p = None).
            { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
              rewrite Hib2. cbn. reflexivity. }
            rewrite Hnext.
            change (match None with Some e' => p :: comb_walk B' e'
                          | None => p :: nil end) with (p :: nil).
            apply NoDup_cons.
              { intro H. inversion H. }
              apply NoDup_nil. }
      + (* no far endpoint: [comb_walk (S B') p = p :: nil] *)
        assert (Hstep : comb_walk (S B') p =
              match comb_next p with
              | Some e' => p :: comb_walk B' e'
              | None => p :: nil
              end).
        { exact (comb_walk_step B' p). }
        rewrite Hstep.
        assert (Hnext : comb_next p = None).
        { unfold comb_next. rewrite Hfe. cbn. reflexivity. }
        rewrite Hnext.
        change (match None with Some e' => p :: comb_walk B' e'
                      | None => p :: nil end) with (p :: nil).
        apply NoDup_cons.
          { intro H. inversion H. }
          apply NoDup_nil.
    Qed.

  (* [comb_walk (S n) p] in the [Some]/[None] cases of [comb_next p]. *)
  Local Lemma comb_walk_step_Some (n : nat) (p e' : port_ref) :
    comb_next p = Some e' -> comb_walk (S n) p = p :: comb_walk n e'.
  Proof.
    intro H.
    rewrite (comb_walk_step n p).
    rewrite H.
    simpl. reflexivity.
  Qed.

  Local Lemma comb_walk_step_None (n : nat) (p : port_ref) :
    comb_next p = None -> comb_walk (S n) p = p :: nil.
  Proof.
    intro H.
    rewrite (comb_walk_step n p).
    rewrite H.
    simpl. reflexivity.
  Qed.

  (* A shorter combined walk from the same start port is a prefix of a longer
     one: increasing the budget only extends the walk (the first step is the
     same, so the induction hypothesis applies to the shared continuation). *)
  Local Lemma comb_walk_prefix_mono (n1 n2 : nat) (p : port_ref) (Hle : n1 <= n2) :
    exists K, comb_walk n2 p = comb_walk n1 p ++ K.
  Proof.
    generalize dependent p.
    generalize dependent n1.
    induction n2 as [|n2' IHN2']; intros n1 Hle p.
    - (* [n2 = 0]: [n1 = 0] *)
      assert (Hn1 : n1 = 0). { lia. }
      subst n1.
      exists nil. simpl. reflexivity.
    - (* [n2 = S n2'] *)
      destruct n1 as [|n1'].
      + (* [n1 = 0]: [comb_walk 0 p = nil] is a prefix of anything *)
        exists (comb_walk (S n2') p). simpl. reflexivity.
      + (* [n1 = S n1']: both walks take the same first step *)
        assert (Hle' : n1' <= n2'). { lia. }
        destruct (comb_next p) eqn:Hnext.
        * (* [comb_next p = Some p0]: both continue to [p0] *)
          rewrite (comb_walk_step_Some n2' p p0 Hnext),
                  (comb_walk_step_Some n1' p p0 Hnext).
          pose proof (IHN2' n1' Hle' p0) as HK.
          destruct HK as [K Hk].
          exists K.
          rewrite Hk.
          simpl. reflexivity.
        * (* [comb_next p = None]: both stop at [p] *)
          rewrite (comb_walk_step_None n2' p Hnext),
                  (comb_walk_step_None n1' p Hnext).
          exists nil. simpl. reflexivity.
  Qed.

  (* [pre' ++ q :: rest] is never empty (it contains [q]). *)
  Local Lemma app_cons_ne_nil (pre' rest : list port_ref) (q : port_ref) :
    pre' ++ q :: rest <> nil.
  Proof.
    induction pre' as [|y pre'' _]; intro H.
    - simpl in H. inversion H.
    - simpl in H. inversion H.
  Qed.

  (* The suffix of a combined walk starting at [q] is the walk from [q] with the
     remaining budget: if [q] occurs at position [length pre] in [comb_walk N esc],
     then the continuation of the walk from [q] is exactly [comb_walk (N - length pre) q].
     This holds because the walk is deterministic (each step is fixed by
     [comb_next]), so the continuation from [q] does not depend on how [q] was reached. *)
  Local Lemma comb_walk_suffix (B : nat) (esc q : port_ref) (pre rest : list port_ref) :
    comb_walk B esc = pre ++ q :: rest ->
    comb_walk (B - length pre) q = q :: rest.
  Proof.
    revert esc q pre rest.
    induction B as [|n' IHB]; intros esc q pre rest H.
    - (* [B = 0]: [comb_walk 0 esc = nil] but [pre ++ q :: rest] is a cons *)
      simpl in H.
      exfalso.
      apply (app_cons_ne_nil pre rest q).
      exact (eq_sym H).
    - (* [B = S n'] *)
      assert (Hstep : comb_walk (S n') esc =
            match comb_next esc with
            | Some e' => esc :: comb_walk n' e'
            | None => esc :: nil
            end).
      { exact (comb_walk_step n' esc). }
      rewrite Hstep in H.
      destruct pre as [|x pre'].
      + (* [pre = nil]: [comb_walk (S n') esc = q :: rest], so [q = esc] *)
        destruct (comb_next esc) eqn:Hnext.
        * (* [Some p]: [esc :: comb_walk n' p = q :: rest] *)
          injection H as Heq Hq. subst q.
          assert (Hsub : S n' - length (@nil port_ref) = S n'). { simpl. reflexivity. }
          rewrite Hsub.
          rewrite (comb_walk_step_Some n' esc p Hnext).
          rewrite Hq. reflexivity.
        * (* [None]: [esc :: nil = q :: rest] *)
          injection H as Heq Hq. subst q.
          assert (Hsub : S n' - length (@nil port_ref) = S n'). { simpl. reflexivity. }
          rewrite Hsub.
          rewrite (comb_walk_step_None n' esc Hnext).
          rewrite Hq. reflexivity.
      + (* [pre = x :: pre']: [comb_walk (S n') esc = x :: (pre' ++ q :: rest)] *)
        destruct (comb_next esc) eqn:Hnext.
        * (* [Some p]: [esc :: comb_walk n' p = x :: (pre' ++ q :: rest)] *)
          injection H as Hx Hpre. subst x.
          simpl.
          exact (IHB p q pre' rest Hpre).
        * (* [None]: [esc :: nil = x :: (pre' ++ q :: rest)] -- impossible *)
          injection H as Hx Hnil. subst x.
          exfalso.
          apply (app_cons_ne_nil pre' rest q).
          exact (eq_sym Hnil).
  Qed.

  (* Membership is preserved when appending to the right. *)
  Local Lemma In_app_left (x : port_ref) (l K : list port_ref) :
    In x l -> In x (l ++ K).
  Proof.
    induction l as [|y l' IHL]; intro H.
    - simpl in H. exfalso. exact H.
    - cbn.
      cbn in H.
      destruct H as [Hy | Hl'].
      + left. exact Hy.
      + right. apply IHL. exact Hl'.
  Qed.

  (* Membership is preserved when appending to the left. *)
  Local Lemma In_app_right (x : port_ref) (l K : list port_ref) :
    In x K -> In x (l ++ K).
  Proof.
    induction l as [|y l' IHL]; intro H.
    - simpl. exact H.
    - cbn.
      right.
      apply IHL. exact H.
  Qed.

  (* If [la ++ lb] ends at [bl] and [lb] is non-empty, then [lb] itself ends at [bl]. *)
  Local Lemma suffix_ends_at (la lb lc : list port_ref) (bl : port_ref) :
    la ++ lb = lc ++ bl :: nil ->
    lb <> nil ->
    exists lb', lb = lb' ++ bl :: nil.
  Proof.
    revert bl lc lb.
    induction la as [|y la' IHla]; intros bl lc lb H Hne.
    - (* [la = nil]: [lb = lc ++ bl :: nil] *)
      simpl in H.
      exists lc. exact H.
    - (* [la = y :: la'] *)
      simpl in H.
      destruct lc as [|z lc'].
      + (* [lc = nil]: [y :: (la' ++ lb) = bl :: nil] *)
        simpl in H.
        injection H as Hy Hrest. subst y.
        destruct la' as [|y' la''].
        * simpl in Hrest. exfalso. apply Hne. exact Hrest.
        * simpl in Hrest. inversion Hrest.
      + (* [lc = z :: lc'] *)
        simpl in H.
        injection H as Hy Hrest. subst y.
        apply (IHla bl lc' lb Hrest Hne).
  Qed.

  (* Increasing the budget by one does not extend a walk that already ends at a
     stopping point (a port whose [comb_next] is [None]). *)
  Local Lemma comb_walk_stable_step (B : nat) (q bl : port_ref) (pre : list port_ref) :
    comb_walk B q = pre ++ bl :: nil ->
    comb_next bl = None ->
    comb_walk (S B) q = pre ++ bl :: nil.
  Proof.
    generalize dependent pre.
    generalize dependent bl.
    generalize dependent q.
    induction B as [|B' IHB]; intros q bl pre H Hstop.
    - (* [B = 0]: [comb_walk 0 q = nil] but [pre ++ bl :: nil] is a cons *)
      simpl in H.
      exfalso.
      apply (app_cons_ne_nil pre nil bl).
      exact (eq_sym H).
    - (* [B = S B'] *)
      destruct (comb_next q) eqn:Hnext.
      + (* [comb_next q = Some p] *)
        assert (Hstep : comb_walk (S B') q = q :: comb_walk B' p).
        { exact (comb_walk_step_Some B' q p Hnext). }
        rewrite Hstep in H.
        destruct pre as [|p0 pre'].
        * (* [pre = nil]: [q :: comb_walk B' p = bl :: nil], so [q = bl]; but
             [comb_next q = Some p] and [comb_next bl = None] -- contradiction *)
          simpl in H.
          injection H as Hq Hrest. subst q.
          rewrite Hnext in Hstop.
          inversion Hstop.
        * (* [pre = p0 :: pre']: [q :: comb_walk B' p = p0 :: (pre' ++ bl :: nil)] *)
          simpl in H.
          injection H as Hp0 Hrest. subst p0.
          assert (Hstep2 : comb_walk (S (S B')) q = q :: comb_walk (S B') p).
          { exact (comb_walk_step_Some (S B') q p Hnext). }
          rewrite Hstep2.
          assert (HIH : comb_walk (S B') p = pre' ++ bl :: nil).
          { exact (IHB p bl pre' Hrest Hstop). }
          rewrite HIH.
          simpl.
          reflexivity.
      + (* [comb_next q = None]: both [comb_walk (S B') q] and [comb_walk (S (S B')) q] are [q :: nil] *)
        assert (Hstep : comb_walk (S B') q = q :: nil).
        { exact (comb_walk_step_None B' q Hnext). }
        rewrite Hstep in H.
        assert (Hstep2 : comb_walk (S (S B')) q = q :: nil).
        { exact (comb_walk_step_None (S B') q Hnext). }
        rewrite Hstep2.
        exact H.
  Qed.

  (* A walk that ends at a stopping point is unchanged by any budget increase. *)
  Local Lemma comb_walk_stable_at_stop (B m : nat) (q bl : port_ref) (pre : list port_ref) :
    comb_walk B q = pre ++ bl :: nil ->
    comb_next bl = None ->
    comb_walk (B + m) q = pre ++ bl :: nil.
  Proof.
    generalize dependent pre.
    generalize dependent bl.
    generalize dependent q.
    generalize dependent B.
    induction m as [|m' IHM]; intros B q bl pre H Hstop.
    - (* [m = 0] *)
      rewrite Nat.add_0_r. exact H.
    - (* [m = S m'] *)
      assert (HH : comb_walk (B + m') q = pre ++ bl :: nil).
      { exact (IHM B q bl pre H Hstop). }
      assert (Hstep : comb_walk (S (B + m')) q = pre ++ bl :: nil).
      { exact (comb_walk_stable_step (B + m') q bl pre HH Hstop). }
      rewrite Nat.add_succ_r.
      exact Hstep.
  Qed.

  (* [n <=? m = true] implies [n <= m]. *)
  Local Lemma leb_true_le (n m : nat) :
    (n <=? m) = true -> n <= m.
  Proof.
    generalize dependent m.
    induction n as [|n' IHN]; intros m H.
    - lia.
    - destruct m as [|m'].
      + simpl in H. discriminate H.
      + simpl in H.
        assert (Hnm : n' <= m'). { apply IHN. exact H. }
        lia.
  Qed.

  (* [n <=? m = false] implies [m <= n]. *)
  Local Lemma leb_false_ge (n m : nat) :
    (n <=? m) = false -> m <= n.
  Proof.
    generalize dependent m.
    induction n as [|n' IHN]; intros m H.
    - simpl in H. discriminate H.
    - destruct m as [|m'].
      + simpl in H. lia.
      + simpl in H.
        assert (Hnm : m' <= n'). { apply IHN. exact H. }
        lia.
  Qed.

  (* A walk that ends at a stopping point is a prefix of the walk from the same
     start with any other budget: the shorter walk is a prefix of the longer, and
     the longer cannot extend past the stopping point. *)
  Local Lemma comb_walk_prefix_of_terminated (B B' : nat) (q bl : port_ref) (pre : list port_ref) :
    comb_walk B q = pre ++ bl :: nil ->
    comb_next bl = None ->
    exists K, (pre ++ bl :: nil) = comb_walk B' q ++ K.
  Proof.
    intros H Hstop.
    destruct (Nat.leb B' B) eqn:Hle.
    - (* [B' <= B]: the shorter walk is a prefix of the longer *)
      pose proof (comb_walk_prefix_mono B' B q (leb_true_le B' B Hle)) as HK.
      destruct HK as [K Hk].
      exists K.
      rewrite <- H.
      exact Hk.
    - (* [B < B']: the longer walk cannot extend past the stopping point *)
      exists nil.
      assert (Hle_nat : B <= B'). { apply leb_false_ge. exact Hle. }
      assert (Hdiff : B' = B + (B' - B)). { lia. }
      rewrite Hdiff.
      simpl.
      assert (Hstable : comb_walk (B + (B' - B)) q = pre ++ bl :: nil).
      { exact (comb_walk_stable_at_stop B (B' - B) q bl pre H Hstop). }
      rewrite Hstable.
      now rewrite app_nil_r.
  Qed.

  (* A port in a [t_chain] that is not the last element has a [t_step]: every
     non-terminal element of the chain is the source of a step. *)
  Local Lemma t_chain_not_last_step (b0 blast : port_ref) (l : list port_ref) (bl : port_ref)
      (Hchain : t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) b0 l)
      (Hlast : t_last l = Some blast)
      (Hbl_in : In bl l) (Hbl_ne : bl <> blast) :
    exists b', t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bl = Some b'.
  Proof.
    revert bl Hlast Hbl_in Hbl_ne.
    induction Hchain as [| hd nxt rest Hstep Htail]; intros bl Hlast Hbl_in Hbl_ne.
    - (* tc_base: l = hd :: nil, so blast = hd and bl = hd, contradicting bl <> blast *)
      simpl in Hlast.
      injection Hlast as Hblast. subst blast.
      destruct Hbl_in as [Hbl | HBl].
      + subst bl. exfalso. apply Hbl_ne. reflexivity.
      + inversion HBl.
    - (* tc_cons: l = hd :: nxt :: rest *)
      assert (Hlast_tail : t_last (nxt :: rest) = Some blast).
      { rewrite (t_last_cons hd (nxt :: rest) (cons_ne_nil nxt rest)) in Hlast.
        exact Hlast. }
      destruct Hbl_in as [Hbl | HBl].
      + (* bl = hd: the step from hd is Hstep *)
        subst bl.
        exists nxt. exact Hstep.
      + (* bl in (nxt :: rest): apply IH to the tail chain *)
        apply (IHHtail bl Hlast_tail HBl Hbl_ne).
  Qed.

  Local Lemma sc_wl_char (n : nat) (p : port_ref) (t : port_ref)
        (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d) :
    resolve_wire_endpoint A Ar sc_N2 a b r1 n p = Some t ->
    exists t', comb_resolve (n + sc_bb2) p = Some t' /\ t = rw2'e t'.
  Proof.
    revert p t Hp Hpc Hpd.
    induction n as [|n' IHn']; intros p t Hp Hpc Hpd H.
    { (* [n = 0]: [resolve ... 0 p = None], contradicts [H] *)
      simpl in H. discriminate H. }
    { (* [n = S n']: one r1-step in [sc_N2] corresponds to a combined step in [N] *)
      unfold resolve_wire_endpoint in H.
      destruct (far_endpoint A sc_N2 p) as [e|] eqn:Hfe_sc.
      { (* [far_endpoint sc_N2 p = Some e] *)
        cbn in H.
        pose proof (sc_far_endpoint p Hp Hpc Hpd) as HfeN_eq.
        rewrite Hfe_sc in HfeN_eq.
        destruct (far_endpoint A N p) as [f|] eqn:HfeN_destr.
        { (* [far_endpoint N p = Some f] *)
          cbn in HfeN_eq.
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb2.
          { (* [f] r2-wire-bound: [Some e = r2_jump f] (r2 wire absorbed) — HARD *)
            cbn in HfeN_eq.
            symmetry in HfeN_eq.
            pose proof (r2_jump_Some_char f e HfeN_eq) as Hchar.
            destruct Hchar as [f' [Hwpf Hresf']].
            (* [Hwpf : wire_partner_of r2 f = Some f']; [Hresf' : r2res f' = Some e].
               The combined walk from [p] takes one step [p -> f -> f'], then
               follows the r2 chain [f' -> ... -> e] (bounded by [sc_bb2] steps),
               then the r1 walk from [e]. The sc_N2 walk from [p] takes one step
               [p -> e], then the r1 walk from [e]. The r2 chain is absorbed by
               the [sc_bb2] budget. Case-split on whether [e] is r1-bound. *)
            destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hib_e.
            { (* [e] r1-bound in sc_N2 *)
              cbn in H.
              destruct (wire_partner_of A Ar a b r1 e) as [esc|] eqn:Hwp_e.
              { (* [wire_partner = Some esc]: [H = resolve ... n' esc = Some t] *)
                cbn in H.
                (* [esc] is the r1 partner of [e]; it is an [a b] port. *)
                assert (Hwbe : is_wire_bound_pos A Ar a b r1 esc = true).
                { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1
                           e esc
                           (wire_partner_Some_is_wire_bound A Ar a b r1 e esc Hwp_e) Hwp_e). }
                assert (Hibe : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b esc = true).
                { exact (wire_bound_implies_bound A Ar a b r1 esc Hwbe). }
                assert (Heab : fst esc = a \/ fst esc = b). { exact (r1bound_ab_port esc Hibe). }
                assert (Hage : has_agent A N (fst esc)).
                { unfold has_agent.
                  destruct Heab as [Hea|Heb].
                  { rewrite Hea. rewrite Hol1. intro Hc. discriminate Hc. }
                  { rewrite Heb. rewrite Hol2. intro Hc. discriminate Hc. } }
                assert (Hec : fst esc <> c).
                { destruct Heab as [Hea|Heb].
                  { rewrite Hea. exact (proj1 Hdisj). }
                  { rewrite Heb. exact (proj1 (proj2 (proj2 Hdisj))). } }
                assert (Hed : fst esc <> d).
                { destruct Heab as [Hea|Heb].
                  { rewrite Hea. exact (proj1 (proj2 Hdisj)). }
                  { rewrite Heb. exact (proj2 (proj2 (proj2 Hdisj))). } }
                pose proof (IHn' esc t Hage Hec Hed H) as HIH.
                destruct HIH as [t'' [Hcomb Ht]].
                exists t''. split.
                { (* [comb_resolve (S n' + sc_bb2) p = Some t'']: the combined
                     walk from [p] jumps to [f'] (r2 partner), follows the r2
                     chain to [e], then to [esc] (r1 partner), and continues. *)
                  (* Step 1: one step [p -> f -> f'] (f r2-wire-bound, not r1) *)
                  unfold comb_resolve. cbn. rewrite HfeN_destr. cbn.
                  destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb1f.
                  { (* f r1-wire-bound: contradicts [Hwb2] *)
                    pose proof (sc_f_not_r1wb f Hwb2) as Hcontra.
                    change (is_wire_bound_pos A Ar a b r1 f = false) in Hcontra.
                    rewrite Hcontra in Hwb1f. discriminate Hwb1f. }
                   { (* f not r1-wire-bound; f is r2-wire-bound (Hwb2): jump to [f'] *)
                     rewrite Hwb2. cbn.
                     rewrite Hwpf. cbn.
                     change (comb_resolve (n' + sc_bb2) f' = Some t'').
                     (* Step 2: the r2 chain from [f'] to [e] *)
                     pose proof (resolve_gives_t_chain A Ar N c d r2 sc_bb2 f' e Hresf') as Hchain_data.
                     destruct Hchain_data as [tl [bterm [Hchain [Hlast [Hfe_t Hnb]]]]].
                     assert (Hstep : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bterm = None).
                     { unfold t_step. rewrite Hfe_t. simpl. rewrite Hnb. reflexivity. }
                     assert (Hwbe_e : is_wire_bound_pos A Ar a b r1 e = true).
                     { exact (wire_partner_Some_is_wire_bound A Ar a b r1 e esc Hwp_e). }
                     assert (Hwb_f' : is_wire_bound_pos A Ar c d r2 f' = true).
                     { exact (wire_partner_preserves_wire_bound A Ar c d r2 Hcd Hc2 f f' Hwb2 Hwpf). }
                     assert (Hlen : length (f' :: tl) <= sc_bb2).
                     { exact (t_chain_terminating_len_bound A Ar N c d r2
                                (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2)))
                                Hcd Hc2 f' (f' :: tl) bterm Hchain Hlast Hstep Hwb_f'). }
                     (* Step 3: comb_resolve_r2chain_step *)
                     pose proof (comb_resolve_r2chain_step (n' + sc_bb2 - length (f' :: tl)) f' (f' :: tl)
                                bterm e esc Hchain Hlast Hstep Hfe_t Hwbe_e Hwp_e) as Hr2c.
                     assert (Hbudget : (n' + sc_bb2 - length (f' :: tl)) + length (f' :: tl) = n' + sc_bb2).
                     { apply Nat.sub_add. lia. }
                     rewrite <- Hbudget.
                     rewrite Hr2c.
                     (* Refined budget: the walk from [esc] with the remaining budget *)
                     admit. }
                 }
                { exact Ht. } }
              { (* [wire_partner None]: contradicts [H] ([H : None = Some t]) *)
                discriminate H. } }
            { (* [e] not r1-bound in sc_N2: [t = e] *)
              change (Some e = Some t) in H. injection H as Ht. subst t.
              exists e. split.
              { (* [comb_resolve (S n' + sc_bb2) p = Some e]: the combined
                   walk from [p] jumps to [f'] (the r2 partner of [f]), then
                   follows the r2 chain [f' -> ... -> e], which the [sc_bb2]
                   budget absorbs. [e] is not r1-wire-bound, so the walk
                   terminates at [e]. *)
                assert (Hnb1e : is_wire_bound_pos A Ar a b r1 e = false).
                { destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1e.
                  { apply (wire_bound_implies_bound A Ar a b r1 e) in Hwb1e.
                    rewrite Hib_e in Hwb1e. discriminate Hwb1e. }
                  { reflexivity. } }
                assert (Hcomb_f' : comb_resolve sc_bb2 f' = Some e).
                { exact (comb_resolve_sim_r2 sc_bb2 f' e Hresf' Hnb1e). }
                assert (Hcomb_f'2 : comb_resolve (sc_bb2 + n') f' = Some e).
                { exact (comb_resolve_ext sc_bb2 n' f' e Hcomb_f'). }
                unfold comb_resolve. cbn. rewrite HfeN_destr. cbn.
                destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb1f.
                { rewrite (sc_f_not_r1wb f Hwb2) in Hwb1f. discriminate Hwb1f. }
                destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb2f.
                { rewrite Hwpf. change (comb_resolve (n' + sc_bb2) f' = Some e).
                  rewrite <- Nat.add_comm. exact Hcomb_f'2. }
                { discriminate Hwb2. } }
              { (* [e = rw2'e e]: a [Some] result of [resolve_wire_endpoint]
                   is never a boundary port, so the rewire is the identity on
                   [e]. *)
                assert (Hnb2e : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
                { exact (resolve_wire_endpoint_Some_not_bound A Ar N c d r2 sc_bb2 f' e Hresf'). }
                symmetry.
                exact (rewire_endpoint_not_bound e Hnb2e). } } }
          { (* [f] not r2-wire-bound: [Some e = Some (rw2'e f)] (link kept, rewired) *)
            cbn in HfeN_eq.
            injection HfeN_eq as He. subst e.
            destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e f)) eqn:Hib.
            { (* [e] r1-bound: [e'] is the r1 partner; apply the IH to [e'].
                 [e = rw2'e f] (substituted above); [H]'s [if] is already reduced
                 to the [wire_partner_of r1 (rw2'e f)] match. [Some e'] first. *)
              destruct (wire_partner_of A Ar a b r1 (rw2'e f)) as [e'|] eqn:Hwp.
              { (* [wire_partner = Some e']: [e'] is the r1 partner; apply the IH *)
                assert (Hwbe : is_wire_bound_pos A Ar a b r1 e' = true).
                { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1
                           (rw2'e f) e'
                           (wire_partner_Some_is_wire_bound A Ar a b r1 (rw2'e f) e' Hwp) Hwp). }
                assert (Hibe' : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e' = true).
                { exact (wire_bound_implies_bound A Ar a b r1 e' Hwbe). }
                assert (Heab : fst e' = a \/ fst e' = b). { exact (r1bound_ab_port e' Hibe'). }
                assert (Hage : has_agent A N (fst e')).
                { unfold has_agent.
                  destruct Heab as [Hea|Heb].
                  { rewrite Hea. rewrite Hol1. intro Hc. discriminate Hc. }
                  { rewrite Heb. rewrite Hol2. intro Hc. discriminate Hc. } }
                assert (Hec : fst e' <> c).
                { destruct Heab as [Hea|Heb].
                  { rewrite Hea. exact (proj1 Hdisj). }
                  { rewrite Heb. exact (proj1 (proj2 (proj2 Hdisj))). } }
                assert (Hed : fst e' <> d).
                { destruct Heab as [Hea|Heb].
                  { rewrite Hea. exact (proj1 (proj2 Hdisj)). }
                  { rewrite Heb. exact (proj2 (proj2 (proj2 Hdisj))). } }
                pose proof (IHn' e' t Hage Hec Hed H) as HIH.
                destruct HIH as [t'' [Hcomb Ht]].
                exists t''. split.
                { (* [comb_resolve ((S n') + sc_bb2) p = Some t'']: [f = rw2'e f]
                     ([rw2e_r1bound_fixed]) and [f] is r1-wire-bound, so the combined
                     walk jumps to [e'] and continues *)
                  assert (Hff : f = rw2'e f). { exact (rw2e_r1bound_fixed f Hib). }
                  assert (Hwbf : is_wire_bound_pos A Ar a b r1 f = true).
                  { rewrite Hff. exact (wire_partner_Some_is_wire_bound A Ar a b r1 (rw2'e f) e' Hwp). }
                  assert (Hwpf : wire_partner_of A Ar a b r1 f = Some e').
                  { rewrite Hff. exact Hwp. }
                  unfold comb_resolve. cbn. rewrite HfeN_destr. cbn.
                  destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb1.
                  { (* [f] r1-wire-bound: the walk jumps to [e'] and continues *)
                    rewrite Hwpf.
                    change (comb_resolve (n' + sc_bb2) e' = Some t'').
                    rewrite Hcomb. reflexivity. }
                  { (* [f] not r1-wire-bound: [Hwbf] is now [false = true] *)
                    discriminate Hwbf. } }
                { exact Ht. } }
              { (* [wire_partner None]: contradicts [H] ([H : None = Some t]) *)
                discriminate H. } }
            { (* [e] not r1-bound: [t = rw2'e f]; the combined walk terminates at [f] *)
              change (Some (rw2'e f) = Some t) in H. injection H as Ht. subst t.
              exists f. split.
              { unfold comb_resolve. cbn. rewrite HfeN_destr. cbn.
                destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb1.
                { (* [f] r1-wire-bound: contradicts [Hib] ([f] is an [a b] port,
                     so [rw2'e f = f] and [is_bound_port r1 f = true]) *)
                  destruct f as [fx fp].
                  assert (Hagent : fx = a \/ fx = b).
                  { destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (fx, fp)) as [i|] eqn:Hbp.
                    { destruct (Nat.eqb fx a) eqn:Hfa.
                      { apply (proj1 (Nat.eqb_eq fx a)) in Hfa. left. exact Hfa. }
                      destruct (Nat.eqb fx b) eqn:Hfb.
                      { apply (proj1 (Nat.eqb_eq fx b)) in Hfb. right. exact Hfb. }
                      { exfalso.
                        unfold bound_pos_of in Hbp.
                        rewrite Hfa, Hfb in Hbp.
                        simpl in Hbp.
                        discriminate Hbp. } }
                    { exfalso.
                      assert (Hfalse : is_wire_bound_pos A Ar a b r1 (fx, fp) = false).
                      { change (match bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (fx, fp) with None => false | Some i => match conn_of_bound A (ru_conn r1) i with None => false | Some c => is_wire_conn A c end end = false).
                        rewrite Hbp.
                        simpl.
                        reflexivity. }
                      rewrite Hfalse in Hwb1.
                      discriminate Hwb1. } }
                  destruct Hagent as [Hfa|Hfb].
                  { subst fx.
                    assert (Hac : Nat.eqb a c = false). { exact (proj2 (Nat.eqb_neq a c) (proj1 Hdisj)). }
                    assert (Had : Nat.eqb a d = false). { exact (proj2 (Nat.eqb_neq a d) (proj1 (proj2 Hdisj))). }
                    assert (Hrw : rw2'e (a, fp) = (a, fp)).
                    { unfold rw2'e. apply (rewire_endpoint_kept A Ar N c d r2 a fp Hac Had). }
                    rewrite Hrw in Hib.
                    apply (wire_bound_implies_bound A Ar a b r1 (a, fp)) in Hwb1.
                    rewrite Hwb1 in Hib.
                    discriminate Hib. }
                  { subst fx.
                    assert (Hbc : Nat.eqb b c = false). { exact (proj2 (Nat.eqb_neq b c) (proj1 (proj2 (proj2 Hdisj)))). }
                    assert (Hbd : Nat.eqb b d = false). { exact (proj2 (Nat.eqb_neq b d) (proj2 (proj2 (proj2 Hdisj)))). }
                    assert (Hrw : rw2'e (b, fp) = (b, fp)).
                    { unfold rw2'e. apply (rewire_endpoint_kept A Ar N c d r2 b fp Hbc Hbd). }
                    rewrite Hrw in Hib.
                    apply (wire_bound_implies_bound A Ar a b r1 (b, fp)) in Hwb1.
                    rewrite Hwb1 in Hib.
                    discriminate Hib. } }
                { (* [f] not r1-wire-bound: the walk terminates at [f] *)
                  rewrite Hwb2. cbn. reflexivity. } }
              { reflexivity. } } } }
        { (* [far_endpoint N p = None]: contradicts [HfeN_eq] *)
          cbn in HfeN_eq. discriminate HfeN_eq. } }
      { (* [far_endpoint sc_N2 p = None]: contradicts [H] *)
        simpl in H. discriminate H. } }
  Admitted.

  (* [canon_rename] commutes with [mk_link]: renaming both endpoints and
     re-canonicalizing is the same as canonicalizing the renamed endpoints. *)
  Local Lemma canon_rename_mk_link (e1 e2 : port_ref) :
    canon_rename (mk_link e1 e2)
      = mk_link (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1)
                (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2).
  Proof.
    unfold canon_rename, cm_pair_link.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - assert (Hml : mk_link e1 e2 = (e1, e2)).
      { unfold mk_link. rewrite Hleb. simpl. reflexivity. }
      rewrite Hml.
      simpl.
      reflexivity.
    - assert (Hml : mk_link e1 e2 = (e2, e1)).
      { unfold mk_link. rewrite Hleb. simpl. reflexivity. }
      rewrite Hml.
      simpl.
      rewrite (mk_link_comm (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2)
                            (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1)).
      reflexivity.
  Qed.

  (* The kept-links block: a kept link, rewired by [r1] then [r2] and renamed
     (canonicalized), equals the same kept link rewired by [r2] then [r1]. This
     is [sc_crux] plus the [mk_link]-commutation of [canon_rename]. *)
  Local Lemma canon_kept (l : port_ref * port_ref) (Hl : In l Lk12) :
    canon_rename (crw2 (rw1 l)) = crw1' (rw2' l).
  Proof.
    unfold crw2, crw1'.
    set (e1 := fst (rw2 (rw1 l))).
    set (e2 := snd (rw2 (rw1 l))).
    change (canon_rename (mk_link e1 e2) = mk_link (fst (rw1' (rw2' l))) (snd (rw1' (rw2' l)))).
    rewrite (canon_rename_mk_link e1 e2).
    assert (H1 : (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1) = fst (cm_pair_link (rw2 (rw1 l)))).
    { unfold cm_pair_link, e1. simpl. reflexivity. }
    assert (H2 : (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2) = snd (cm_pair_link (rw2 (rw1 l)))).
    { unfold cm_pair_link, e2. simpl. reflexivity. }
    rewrite H1, H2.
    assert (Hcrux : cm_pair_link (rw2 (rw1 l)) = rw1' (rw2' l)).
    { exact (sc_crux l Hl). }
    rewrite Hcrux.
    reflexivity.
  Qed.

  (* The [r1] fresh-links block: [canon_rename] carries the [r1] fresh links
     (freshened rel. [N]) to the [r1] fresh links freshened rel. [sc_N2]. This
     is [map_cm_fl1] lifted through [mk_link]. *)
  Local Lemma canon_cfl1 : map canon_rename cfl1 = cfl1p.
  Proof.
    unfold cfl1, cfl1p.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    set (e1 := freshen_pr A N (x, u)).
    set (e2 := freshen_pr A N (y, v)).
    change (canon_rename (mk_link e1 e2)
           = mk_link (freshen_pr A sc_N2 (x, u)) (freshen_pr A sc_N2 (y, v))).
    rewrite (canon_rename_mk_link e1 e2).
    assert (H1 : comm_map sc_M sc_M1 sc_M2 (fst e1) = fst (freshen_pr A sc_N2 (x, u))).
    { unfold e1, freshen_pr.
      simpl.
      assert (Hx : In x (map fst (nt_agents (ru_rhs r1)))).
      { apply (proj1 (has_agent_In A (ru_rhs r1) x)).
        exact (proj1 (wf_links Hr1 x y u v Hl)). }
      exact (cm_fresh1 x Hx). }
    assert (H2 : comm_map sc_M sc_M1 sc_M2 (fst e2) = fst (freshen_pr A sc_N2 (y, v))).
    { unfold e2, freshen_pr.
      simpl.
      assert (Hy : In y (map fst (nt_agents (ru_rhs r1)))).
      { apply (proj1 (has_agent_In A (ru_rhs r1) y)).
        exact (proj1 (proj2 (wf_links Hr1 x y u v Hl))). }
      exact (cm_fresh1 y Hy). }
    rewrite H1, H2.
    unfold e1, e2, freshen_pr.
    simpl.
    reflexivity.
  Qed.

  (* The [r2] fresh-links block: [canon_rename] carries the [r2] fresh links
     (freshened rel. [sc_N1]) back to the [r2] fresh links freshened rel. [N].
     This is [map_cm_fl2p] lifted through [mk_link]. *)
  Local Lemma canon_cfl2p : map canon_rename cfl2p = cfl2.
  Proof.
    unfold cfl2p, cfl2.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    set (e1 := freshen_pr A sc_N1 (x, u)).
    set (e2 := freshen_pr A sc_N1 (y, v)).
    change (canon_rename (mk_link e1 e2)
           = mk_link (freshen_pr A N (x, u)) (freshen_pr A N (y, v))).
    rewrite (canon_rename_mk_link e1 e2).
    assert (H1 : comm_map sc_M sc_M1 sc_M2 (fst e1) = fst (freshen_pr A N (x, u))).
    { unfold e1, freshen_pr.
      simpl.
      exact (cm_fresh2p x). }
    assert (H2 : comm_map sc_M sc_M1 sc_M2 (fst e2) = fst (freshen_pr A N (y, v))).
    { unfold e2, freshen_pr.
      simpl.
      exact (cm_fresh2p y). }
    rewrite H1, H2.
    unfold e1, e2, freshen_pr.
    simpl.
    reflexivity.
  Qed.

  (* --- Well-formedness of the single splices --- *)

  (* [sc_N1] (= splice [r1] over [N]) is well-formed. *)
  Local Lemma sc_wf1 : well_formed A Ar sc_N1.
  Proof.
    unfold sc_N1.
    apply (raw_splice_wf A Ar N a b r1 (fst (ru_lhs r1)) (snd (ru_lhs r1))).
    - exact Hol1.
    - exact Hol2.
    - destruct (ru_lhs r1) as [α β]; reflexivity.
    - exact Hwf.
    - exact Hap_ab.
    - exact Hr1.
    - exact Hc1.
  Qed.

  (* [comm_map] fixes a [c d] port id: such ids are [<= sc_M] and survive the
     [r1] splice (hence [<= sc_M1]), so they fall in the identity block. *)
  Local Lemma cm_fixes_cd (x : nat) (Hx : x = c \/ x = d) :
    comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    destruct Hx as [Hx|Hx]; subst x.
    - assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
      assert (HcM1 : c <= sc_M1).
      { apply surv_scN1.
        - exact Hc.
        - intro H. apply Hac. symmetry. exact H.
        - intro H. apply Hbc. symmetry. exact H. }
      apply cm_id. apply nat_le_min. exact HcM. exact HcM1.
    - assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
      assert (HdM1 : d <= sc_M1).
      { apply surv_scN1.
        - exact Hd.
        - intro H. apply Had. symmetry. exact H.
        - intro H. apply Hbd. symmetry. exact H. }
      apply cm_id. apply nat_le_min. exact HdM. exact HdM1.
  Qed.

  (* [comm_map] fixes the id of any agent of [N] outside the four fired agents:
     it is [<= sc_M] and survives the [r1] splice (hence [<= sc_M1] by
     [surv_scN1]), so it falls in the identity block. (The [c d] case is
     [cm_fixes_cd].) *)
  Local Lemma cm_fixes_agent (x : nat) (Hx : has_agent A N x)
        (Hxa : x <> a) (Hxb : x <> b) (Hxc : x <> c) (Hxd : x <> d) :
    comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    apply cm_id. apply nat_le_min.
    - exact (agent_id_le_max_agent_id A N x Hx).
    - exact (surv_scN1 x Hx Hxa Hxb).
  Qed.

  (* The endpoint bridge: renaming by [comm_map] commutes with the [r2] rewire,
     comparing the rewire relative to [sc_N1] ([rw2e]) against the rewire
     relative to [N] ([rw2'e]). The two rewires agree everywhere except the
     hand-off case, where they differ only in the freshening base
     ([fresh_id A sc_N1] vs [fresh_id A N]); [comm_map] exactly undoes that
     shift ([cm_fresh2p]). Off [c d] both rewires are the identity and
     [comm_map] fixes the id ([cm_fixes_cd] / [cm_fixes_agent]). The premises
     pin [e] to a port of [N] outside [a b] (the case the correspondence
     needs: a resolution terminal). *)
  Local Lemma bridge_ep (e : port_ref) (He : has_agent A N (fst e))
        (Hea : fst e <> a) (Heb : fst e <> b) :
    (comm_map sc_M sc_M1 sc_M2 (fst (rw2e e)), snd (rw2e e)) = rw2'e e.
  Proof.
    destruct e as [x p].
    unfold rw2e, rw2'e, rewire_endpoint.
    destruct (Nat.eqb x c) eqn:Hxc.
    - (* e is a [c] port *)
      apply (proj1 (Nat.eqb_eq x c)) in Hxc. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r2)))) eqn:Hr.
      + (* in range *)
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r2) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { (* hand-off: freshening bases differ, [cm] undoes the shift *)
            destruct pr as [ia pa].
            unfold freshen_pr.
            change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 ia), pa)
                   = (fresh_id A N ia, pa)).
            f_equal.
            exact (cm_fresh2p ia). }
          { (* wire / no hand-off: kept unchanged *)
            simpl.
            change ((comm_map sc_M sc_M1 sc_M2 c, p) = (c, p)).
            f_equal.
            exact (cm_fixes_cd c (or_introl eq_refl)). } }
        { (* no connection: kept unchanged *)
          simpl.
          change ((comm_map sc_M sc_M1 sc_M2 c, p) = (c, p)).
          f_equal.
          exact (cm_fixes_cd c (or_introl eq_refl)). }
      + (* out of range: kept unchanged *)
        simpl.
        change ((comm_map sc_M sc_M1 sc_M2 c, p) = (c, p)).
        f_equal.
        exact (cm_fixes_cd c (or_introl eq_refl)).
    - (* e is not a [c] port *)
      destruct (Nat.eqb x d) eqn:Hxd.
      + (* e is a [d] port *)
        apply (proj1 (Nat.eqb_eq x d)) in Hxd. subst x.
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r2)))) eqn:Hr.
        * (* in range *)
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (Ar (fst (ru_lhs r2)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { (* hand-off *)
              destruct pr as [ia pa].
              unfold freshen_pr.
              change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 ia), pa)
                     = (fresh_id A N ia, pa)).
              f_equal.
              exact (cm_fresh2p ia). }
            { (* wire / no hand-off *)
              simpl.
              change ((comm_map sc_M sc_M1 sc_M2 d, p) = (d, p)).
              f_equal.
              exact (cm_fixes_cd d (or_intror eq_refl)). } }
          { (* no connection *)
            simpl.
            change ((comm_map sc_M sc_M1 sc_M2 d, p) = (d, p)).
            f_equal.
            exact (cm_fixes_cd d (or_intror eq_refl)). }
        * (* out of range *)
          simpl.
          change ((comm_map sc_M sc_M1 sc_M2 d, p) = (d, p)).
          f_equal.
          exact (cm_fixes_cd d (or_intror eq_refl)).
      + (* e is neither [c] nor [d]: both rewires fix it, [cm] fixes the id *)
        assert (Hxcn : x <> c).
        { intro Heq. apply (proj2 (Nat.eqb_eq x c)) in Heq.
          rewrite Hxc in Heq. discriminate Heq. }
        assert (Hxdn : x <> d).
        { intro Heq. apply (proj2 (Nat.eqb_eq x d)) in Heq.
          rewrite Hxd in Heq. discriminate Heq. }
        simpl.
        change ((comm_map sc_M sc_M1 sc_M2 x, p) = (x, p)).
        f_equal.
        exact (cm_fixes_agent x He Hea Heb Hxcn Hxdn).
  Qed.

  (* --- The wire block: the materialized wire links commute --- *)

  (* The **combined** wire link of [N] for a wire connection [cc] of rule [r]
     (agents [a1 a2]): it joins the **combined-resolved** external endpoints of
     the two boundary positions (each resolved through the wire graphs of
     **both** [r1] and [r2] by [comb_resolve]). This is the order-independent
     wire link: it does not depend on which rule is spliced first. [None] when
     either side is dangling. *)
  Local Definition comb_wire_link (a1 a2 : nat) (r : Rule A) (cc : connection A) : option (port_ref * port_ref) :=
    match wire_positions A cc with
    | None => None
    | Some (i, j) =>
        let aa := Ar (fst (ru_lhs r)) in
        let ab := Ar (snd (ru_lhs r)) in
        let bi := bound_port_of_pos aa ab a1 a2 i in
        let bj := bound_port_of_pos aa ab a1 a2 j in
        match comb_resolve sc_cb bi, comb_resolve sc_cb bj with
        | Some qi, Some qj => Some (mk_link qi qj)
        | _, _ => None
        end
    end.

  (* The combined wire links of [N], one per wire connection of [r1] (resp.
     [r2]), deduplicated within each rule. [cwl_comb] is their concatenation:
     the order-independent wire-link multiset that both [sc_N12] and [sc_N21]
     carry (up to the [canon_rename] renaming). *)
  Local Definition cwl1_comb :=
    remove_dup_links (flat_map (fun cc : connection A =>
      match comb_wire_link a b r1 cc with
      | None => nil
      | Some l => l :: nil
      end) (ru_conn r1)).
  Local Definition cwl2_comb :=
    remove_dup_links (flat_map (fun cc : connection A =>
      match comb_wire_link c d r2 cc with
      | None => nil
      | Some l => l :: nil
      end) (ru_conn r2)).
  Local Definition cwl_comb := cwl1_comb ++ cwl2_comb.

  (* The wire-link block: [canon_rename] carries the [r1] wire links that survive
     the [c d] splice (plus the [r2] wire links materialized in [sc_N1]) to the
     [r2] wire links that survive the [a b] splice (plus the [r1] wire links
     materialized in [sc_N2]). *)
  (* [PROOF PLAN for [sc_wl_block] — the live gap of #59 S4.]
     Both sides permute to [cwl_comb] (the order-independent combined wire links
     of [N], banked above):
       (1) map canon_rename (cwl1s ++ wl2p) ~ cwl_comb
       (2) cwl2s ++ wl1p                 ~ cwl_comb
     and [sc_wl_block] follows by [Permutation_trans].
     The tool is the single-splice <-> combined-resolution bridge: the [r1]
     resolution in [sc_N2] (where [r2]'s wires are materialized as links) equals
     the combined resolution in [N] with the [r2] wire sub-chains collapsed, the
     terminal related by [rw2'e]. The crux is the far-endpoint compatibility:
       far_endpoint A sc_N2 p = Some e /\ e r1-wire-bound
       -> exists f, far_endpoint A N p = Some f /\ e = rw2'e f.
     Decomposing the link of [sc_N2] joining [p] and [e] against
     [sc_links_N2 : nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2]:
       - [map crw2' Lk2] (kept link rewired): PROVABLE. [p] is an [r1]-bound
         port (a/b, not c/d by [Hdisj]), so [rw2'e] is the identity on [p]'s
         preimage [p0]; hence [p = p0], [far_endpoint A N p = Some e0], and
         [e = rw2'e e0] with [f := e0].
       - [cfl2] (r2 fresh): [e] would be a fresh port (id > sc_M), contradicting
         [e] r1-wire-bound (id a or b < sc_M). DISCHARGE by id-range.
       - [wl2] (r2 wire link): the "crossing" case — [e] is the far endpoint of
         an [r2]-wire-bound port; [f] is that [r2]-wire-bound port and the [r2]
         wire partner chain must be walked. This is the remaining work. *)
  Local Lemma sc_wl_block :
    Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
  Admitted.

  (* --- The [ni_links] field --- *)

  (* If [l1 ~ l1'] and [l2 ~ l2'], then [(x ++ l1 ++ y ++ l2) ~ (y ++ l1' ++ x ++ l2')]:
     the two "passenger" blocks [x] and [y] swap places while the two "active"
     blocks [l1] and [l2] permute to [l1'] and [l2']. *)
  Local Lemma perm_interleave (x y l1 l2 l1' l2' : list (port_ref * port_ref)) :
    Permutation (l1 ++ l2) (l1' ++ l2') ->
    Permutation (x ++ l1 ++ y ++ l2) (y ++ l1' ++ x ++ l2').
  Proof.
    intros H.
    induction x as [| z x' IH].
    - apply (Permutation_trans (Permutation_app_comm l1 (y ++ l2))).
      rewrite <- app_assoc.
      apply (Permutation_app_head y).
      rewrite (app_nil_l l2').
      apply (Permutation_trans (Permutation_app_comm l2 l1)).
      exact H.
    - assert (IH' : Permutation (x' ++ l1 ++ y ++ l2) ((y ++ l1') ++ (x' ++ l2'))).
      { rewrite <- (app_assoc y l1' (x' ++ l2')). exact IH. }
      apply (Permutation_trans (Permutation_cons_app (y ++ l1') (x' ++ l2') z IH')).
      rewrite <- (app_assoc y l1' (z :: (x' ++ l2'))).
      apply Permutation_refl.
  Qed.

  Local Lemma sc_ni_links :
    Permutation (map canon_rename (nt_links sc_N12)) (nt_links sc_N21).
  Proof.
    rewrite sc_links_N12, sc_links_N21.
    rewrite map_app, map_app, map_app, map_app.
    assert (Hkept : map canon_rename (map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12)
                   = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12).
    { rewrite map_map.
      apply map_ptw_link. intros l Hl. exact (canon_kept l Hl). }
    rewrite Hkept.
    rewrite canon_cfl1.
    rewrite canon_cfl2p.
    assert (Hwl : Permutation (map canon_rename cwl1s ++ map canon_rename wl2p) (cwl2s ++ wl1p)).
    { rewrite <- map_app. exact sc_wl_block. }
    apply (Permutation_trans (Permutation_app_head
           (map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12)
           (perm_interleave cfl1p cfl2 (map canon_rename cwl1s) (map canon_rename wl2p) cwl2s wl1p Hwl))).
    apply Permutation_refl.
  Qed.

  (* --- The one-step commutation isomorphism --- *)

  (* Splicing [r1] then [r2] is isomorphic to splicing [r2] then [r1]: the
     witnessing renaming is [comm_map] on the surviving ids, and the link
     correspondence is [canon_rename] (the [ni_links] field). Note: this is
     currently established modulo the admitted [sc_wl_block] (the wire-link
     permutation), whose admit is being discharged in S4 (see
     tasks/detailed_plan.md). *)
  Definition step_commuting : net_iso A Ar sc_N12 sc_N21 :=
    mkNetIso (comm_map sc_M sc_M1 sc_M2) sc_ni_agents sc_ni_inj sc_ni_links.

  End Commutation.


(**************************************************************************)
(** ** Raw splice commutes with isomorphism *)

(** Splicing a rule at a pair of [Y] and at the corresponding pair of an
    isomorphic net [X] yield isomorphic nets. This is the single-splice
    counterpart of [step_commuting] and is what lets a [step] be lifted across
    an isomorphism of its source (the "left" iso-compatibility of [step]).
    The witnessing renaming is [ni_map H] on the surviving agents and a
    [shift] on the freshened RHS block (which sits strictly above
    [max_agent_id Y]). *)
Section RawSpliceIso.
  Variables (A : Type) (Ar : A -> nat) (Y X : Net A) (H : net_iso A Ar Y X)
            (a b : nat) (r : Rule A)
            (Ha : has_agent A Y a) (Hb : has_agent A Y b)
            (HwfY : well_formed A Ar Y).

  (* The base maxima range over the agent ids: the [ni_map H] branch of
     [rs_map] must cover every agent id of [Y], and the freshened RHS block
     sits strictly above [max_agent_id Y]. *)
  Local Definition M  := max_agent_id A Y.
  Local Definition Mx := max_agent_id A X.

  (* The witnessing renaming: [ni_map H] on ids at or below [M] (the surviving
     agents of [Y]) and the [shift] from base [M] to base [Mx] above it (the
     freshened RHS block). *)
  Local Definition rs_map (x : nat) : nat :=
    if M <? x then shift Mx M x else ni_map H x.

  Local Definition rsY : Net A := raw_splice A Ar Y a b r.
  Local Definition rsX : Net A := raw_splice A Ar X (@ni_map A Ar Y X H a) (@ni_map A Ar Y X H b) r.

  (* The freshened block of [rsY] is carried positionally to that of [rsX]:
     [rs_map (fresh_id A Y i) = fresh_id A X i]. *)
  Local Lemma rs_map_fresh (i : nat) :
    rs_map (fresh_id A Y i) = fresh_id A X i.
  Proof.
    unfold rs_map, fresh_id, M, Mx.
    assert (Ht : (max_agent_id A Y <? max_agent_id A Y + 1 + i) = true).
    { apply (proj2 (Nat.ltb_lt (max_agent_id A Y) (max_agent_id A Y + 1 + i))). lia. }
    rewrite Ht.
    unfold shift.
    destruct (Nat.leb (max_agent_id A Y) (max_agent_id A X)) eqn:Hlm.
    - apply (proj1 (Nat.leb_le (max_agent_id A Y) (max_agent_id A X))) in Hlm. lia.
    - assert (Hnot : ~ (max_agent_id A Y <= max_agent_id A X)).
      { intro Hle.
        assert (Ht2 : (max_agent_id A Y <=? max_agent_id A X) = true).
        { apply (proj2 (Nat.leb_le (max_agent_id A Y) (max_agent_id A X))). exact Hle. }
        rewrite Ht2 in Hlm. discriminate Hlm. }
      assert (Hmx : max_agent_id A X < max_agent_id A Y). { lia. }
      lia.
  Qed.

  (* Filtering both sides of a permutation by the same boolean predicate
     preserves the permutation. This is the workhorse for stripping the
     images of [a] and [b] from the [ni_agents] permutation when passing to
     the surviving-agent blocks. *)
  Local Lemma perm_filter {T} (P : T -> bool) (L1 L2 : list T)
        (Hperm : Permutation L1 L2) :
    Permutation (filter P L1) (filter P L2).
  Proof.
    induction Hperm as [|x0 l l' Hpl IH | x0 y0 l | l0 l1 l2 Hpre1 IHpre1 Hpre2 IHpre2].
    - simpl. apply Permutation_refl.
    - simpl. destruct (P x0) eqn:Hpx.
      + simpl. apply perm_skip. exact IH.
      + simpl. exact IH.
    - simpl. destruct (P x0) eqn:Hpx; destruct (P y0) eqn:HpY; simpl.
      + exact (perm_swap x0 y0 (filter P l)).
      + reflexivity.
      + reflexivity.
      + reflexivity.
    - apply (Permutation_trans IHpre1 IHpre2).
  Qed.

  (* [map F] and [filter] commute when the source predicate [Q] and the
     target predicate [P] agree on the image: [Q p = P (F p)] for every
     [p] in [L]. No injectivity of [F] is needed. *)
  Local Lemma map_filter_commute {T U} (F : T -> U) (Q : T -> bool) (P : U -> bool)
        (L : list T) (Hqp : forall p, In p L -> Q p = P (F p)) :
    map F (filter Q L) = filter P (map F L).
  Proof.
    induction L as [|h l IH].
    - simpl. reflexivity.
    - assert (IHl : map F (filter Q l) = filter P (map F l)).
      { apply IH. intros p Hpin. exact (Hqp p (in_cons h p l Hpin)). }
      simpl. destruct (Q h) eqn:Hqh.
      + assert (Hpf : P (F h) = true).
        { rewrite <- (Hqp h (in_eq h l)). exact Hqh. }
        rewrite Hpf. simpl. rewrite IHl. reflexivity.
      + assert (Hpf : P (F h) = false).
        { rewrite <- (Hqp h (in_eq h l)). exact Hqh. }
        rewrite Hpf. simpl. rewrite IHl. reflexivity.
  Qed.

  (* Pointwise-equal functions induce equal maps. *)
  Local Lemma rs_map_ptw (f g : nat * A -> nat * A) (l : list (nat * A)) :
    (forall x, In x l -> f x = g x) -> map f l = map g l.
  Proof.
    induction l as [|h t IH]; intros Hpt; simpl.
    - reflexivity.
    - assert (Hh : f h = g h). { exact (Hpt h (in_eq h t)). }
      rewrite Hh.
      assert (Ht : forall x, In x t -> f x = g x).
      { intros x Hx. exact (Hpt x (in_cons h x t Hx)). }
      rewrite (IH Ht). reflexivity.
  Qed.

  (* The iso map [F] on agents of [Y]; the "surviving in [X]" predicate [P]
     (an agent of [X] survives the splice at [ma, mb] iff its id is neither
     [ma] nor [mb]); the surviving-agent blocks [surv_Y]/[surv_X] and the
     freshened RHS blocks [rhs_Y]/[rhs_X] of [rsY]/[rsX]; and [G], the
     witnessing renaming applied to the agents of [rsY]. *)
  Local Definition F (p : nat * A) : nat * A := (ni_map H (fst p), snd p).
  Local Definition P (q : nat * A) : bool :=
    negb (Nat.eqb (fst q) (ni_map H a)) && negb (Nat.eqb (fst q) (ni_map H b)).
  Local Definition surv_Y : list (nat * A) :=
    filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents Y).
  Local Definition surv_X : list (nat * A) := filter P (nt_agents X).
  Local Definition rhs_Y : list (nat * A) :=
    map (fun p => (fresh_id A Y (fst p), snd p)) (nt_agents (ru_rhs r)).
  Local Definition rhs_X : list (nat * A) :=
    map (fun p => (fresh_id A X (fst p), snd p)) (nt_agents (ru_rhs r)).
  Local Definition G (p : nat * A) : nat * A := (rs_map (fst p), snd p).

  (* [ni_map H] preserves the equality test against a fixed agent [c] of [Y]:
     for an agent [p] of [Y], [fst p = c] iff [ni_map H (fst p) = ni_map H c]
     (by injectivity of [ni_map H] on agents of [Y]). *)
  Local Lemma ni_map_eqb (p : nat * A) (Hpin : In p (nt_agents Y)) (c : nat)
        (Hc : has_agent A Y c) :
    Nat.eqb (fst p) c = Nat.eqb (ni_map H (fst p)) (ni_map H c).
  Proof.
    destruct (Nat.eqb (fst p) c) eqn:H1;
    destruct (Nat.eqb (ni_map H (fst p)) (ni_map H c)) eqn:H2;
    [ (* H1=true, H2=true *)
      reflexivity
    | (* H1=true, H2=false: fst p = c but ni_map H (fst p) <> ni_map H c. *)
      exfalso;
      apply (proj1 (Nat.eqb_eq (fst p) c)) in H1;
      rewrite H1 in H2;
      assert (Ht : (ni_map H c =? ni_map H c) = true) by
        (apply (proj2 (Nat.eqb_eq (ni_map H c) (ni_map H c))); reflexivity);
      rewrite Ht in H2; discriminate H2
    | (* H1=false, H2=true: ni_map H (fst p) = ni_map H c forces fst p = c. *)
      exfalso;
      assert (H2eq : ni_map H (fst p) = ni_map H c) by
        (apply (proj1 (Nat.eqb_eq (ni_map H (fst p)) (ni_map H c))); exact H2);
      assert (Hha : has_agent A Y (fst p)) by
        (apply (proj2 (has_agent_In A Y (fst p)));
         apply (In_map fst (nt_agents Y) p); exact Hpin);
      assert (Hpa : fst p = c) by
        (exact (ni_inj H (fst p) c Hha Hc H2eq));
      assert (Ht : (fst p =? c) = true) by
        (apply (proj2 (Nat.eqb_eq (fst p) c)); exact Hpa);
      rewrite Ht in H1; discriminate H1
    | (* H1=false, H2=false *)
      reflexivity ].
  Qed.

  (* On the surviving agents of [Y], the witnessing map [G] coincides with the
     iso map [F]: a survivor has id [<= M], so [rs_map] takes the [ni_map H]
     branch. *)
  Local Lemma G_eq_F_on_surv (p : nat * A) (Hpin : In p surv_Y) : G p = F p.
  Proof.
    unfold G, F, rs_map, M.
    assert (Hle : fst p <= max_agent_id A Y).
    { apply (agent_id_le_max_agent_id A Y (fst p)).
      apply (proj2 (has_agent_In A Y (fst p))).
      apply (In_map fst (nt_agents Y) p).
      exact (proj1 (proj1 (filter_In
              (fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b))
              p (nt_agents Y)) Hpin)). }
    destruct (max_agent_id A Y <? fst p) eqn:Hltb.
    - exfalso.
      apply (proj1 (Nat.ltb_lt (max_agent_id A Y) (fst p))) in Hltb.
      lia.
    - simpl. reflexivity.
  Qed.

  (* [map F] over the surviving block of [Y] equals filtering the full image
     [map F (nt_agents Y)] by [P]: the source predicate (id not a/b) and the
     target predicate [P] (id not ma/mb) agree on the image by [ni_map_eqb]. *)
  Local Lemma mapF_surv_eq : map F surv_Y = filter P (map F (nt_agents Y)).
  Proof.
    unfold surv_Y.
    apply (map_filter_commute F
           (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b))
           P (nt_agents Y)).
    intros p Hpin.
    unfold P, F.
    assert (Hqa : Nat.eqb (fst p) a = Nat.eqb (ni_map H (fst p)) (ni_map H a)).
    { exact (ni_map_eqb p Hpin a Ha). }
    assert (Hqb : Nat.eqb (fst p) b = Nat.eqb (ni_map H (fst p)) (ni_map H b)).
    { exact (ni_map_eqb p Hpin b Hb). }
    rewrite Hqa, Hqb.
    reflexivity.
  Qed.

  (* The surviving block of [rsX] is exactly [filter P (nt_agents X)]. *)
  Local Lemma survX_eq : surv_X = filter P (nt_agents X).
  Proof.
    unfold surv_X. reflexivity.
  Qed.

  (* The freshened RHS block of [rsY], under [G], is carried positionally to
     that of [rsX] (by [rs_map_fresh]). *)
  Local Lemma mapG_rhs_eq : map G rhs_Y = rhs_X.
  Proof.
    unfold rhs_Y, rhs_X, G.
    rewrite map_map.
    simpl.
    apply rs_map_ptw. intros p Hpin.
    f_equal.
    exact (rs_map_fresh (fst p)).
  Qed.

  (* The surviving block of [rsY], under [G], is [map F surv_Y] (by
     [G_eq_F_on_surv]). *)
  Local Lemma mapG_surv_eq : map G surv_Y = map F surv_Y.
  Proof.
    apply (rs_map_ptw G F surv_Y). intros p Hpin. exact (G_eq_F_on_surv p Hpin).
  Qed.

  (* The [ni_agents] field: the agents of [rsY] under [G] are a permutation of
     the agents of [rsX]. Both split into a surviving block (related by
     [perm_filter] applied to [ni_agents H]) and a shared freshened RHS block. *)
  Local Lemma rs_ni_agents :
    Permutation (map G (nt_agents rsY)) (nt_agents rsX).
  Proof.
    change (Permutation (map G (surv_Y ++ rhs_Y)) (surv_X ++ rhs_X)).
    rewrite map_app.
    rewrite mapG_surv_eq.
    rewrite mapG_rhs_eq.
    apply Permutation_app.
    - rewrite mapF_surv_eq.
      rewrite survX_eq.
      apply (perm_filter P _ _ (ni_agents H)).
    - apply Permutation_refl.
  Qed.

  (* --- Facts about the agents of [rsY] and the action of [rs_map] --- *)

  (* [rs_map] on an id [<= M] is [ni_map H]. *)
  Local Lemma rs_map_surv (x : nat) (Hle : x <= M) : rs_map x = ni_map H x.
  Proof.
    unfold rs_map, M.
    unfold M in Hle.
    destruct (max_agent_id A Y <? x) eqn:Hltb.
    - exfalso. apply (proj1 (Nat.ltb_lt (max_agent_id A Y) x)) in Hltb.
      lia.
    - simpl. reflexivity.
  Qed.

  (* [rs_map] on an id [> M] is the [shift] to base [Mx]. *)
  Local Lemma rs_map_shift (x : nat) (Hgt : M < x) : rs_map x = shift Mx M x.
  Proof.
    unfold rs_map, M.
    assert (Ht : (max_agent_id A Y <? x) = true).
    { apply (proj2 (Nat.ltb_lt (max_agent_id A Y) x)).
      unfold M in Hgt. exact Hgt. }
    rewrite Ht. simpl. reflexivity.
  Qed.

  (* A surviving agent of [rsY] (id [<= M]) is an agent of [Y]. *)
  Local Lemma rsY_surv_is_Y_agent (x : nat) (Hx : has_agent A rsY x) (Hle : x <= M) :
    has_agent A Y x.
  Proof.
    apply (proj1 (has_agent_In A rsY x)) in Hx.
    change (In x (map fst (surv_Y ++ rhs_Y))) in Hx.
    rewrite map_app in Hx.
    apply in_app_or in Hx as [Hs|Hr].
    - apply (proj2 (has_agent_In A Y x)).
      apply (proj1 (in_map_iff fst surv_Y x)) in Hs as [p [Hfp Hpin]].
      rewrite <- Hfp.
      apply (In_map fst (nt_agents Y) p).
      apply (proj1 (filter_In
               (fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b))
               p (nt_agents Y))).
      exact Hpin.
    - exfalso.
      change (In x (map fst rhs_Y)) in Hr.
      unfold rhs_Y in Hr.
      rewrite map_map in Hr. simpl in Hr.
      apply (proj1 (in_map_iff (fun p : nat * A => fresh_id A Y (fst p))
                                (nt_agents (ru_rhs r)) x)) in Hr as [p0 [Hfp Hpin]].
      rewrite <- Hfp in Hle.
      unfold fresh_id, M in Hle.
      lia.
  Qed.


  (* An agent of [rsY] with id [> M] is a freshened RHS id. *)
  Local Lemma rsY_rhs_form (x : nat) (Hx : has_agent A rsY x) (Hgt : M < x) :
    exists i, x = fresh_id A Y i.
  Proof.
    apply (proj1 (has_agent_In A rsY x)) in Hx.
    change (In x (map fst (surv_Y ++ rhs_Y))) in Hx.
    rewrite map_app in Hx.
    apply in_app_or in Hx as [Hs|Hr].
    - exfalso.
      apply (proj1 (in_map_iff fst surv_Y x)) in Hs as [p [Hfp Hpin]].
      assert (Hle : fst p <= M).
      { apply (agent_id_le_max_agent_id A Y (fst p)).
        apply (proj2 (has_agent_In A Y (fst p))).
        apply (In_map fst (nt_agents Y) p).
        apply (proj1 (filter_In
               (fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b))
               p (nt_agents Y))).
        exact Hpin. }
      rewrite Hfp in Hle. lia.
    - change (In x (map fst rhs_Y)) in Hr.
      unfold rhs_Y in Hr.
      rewrite map_map in Hr. simpl in Hr.
      apply (proj1 (in_map_iff (fun p : nat * A => fresh_id A Y (fst p))
                                (nt_agents (ru_rhs r)) x)) in Hr as [p0 [Hfp Hpin]].
      exists (fst p0). symmetry. exact Hfp.
  Qed.


  (* [ni_map H] of an agent of [Y] is an agent of [X], hence [<= Mx]. *)
  Local Lemma ni_map_bound (x : nat) (Hx : has_agent A Y x) : ni_map H x <= Mx.
  Proof.
    apply (net_iso_agent_fwd A Ar Y X H x) in Hx.
    apply (agent_id_le_max_agent_id A X (ni_map H x)).
    apply (proj2 (has_agent_In A X (ni_map H x))).
    apply (proj1 (has_agent_In A X (ni_map H x))) in Hx.
    exact Hx.
  Qed.


  (* [(n <=? m) = false] means [m < n]. *)
  Local Lemma leb_false_to_lt (n m : nat) (Hf : (n <=? m) = false) : m < n.
  Proof.
    assert (Hnot : ~ (n <= m)).
    { intro Hle.
      assert (Ht : (n <=? m) = true). { apply (proj2 (Nat.leb_le n m)). exact Hle. }
      rewrite Ht in Hf. discriminate Hf. }
    lia.
  Qed.

  (* The [shift] carries a freshened RHS id of [Y] to the corresponding one of
     [X]: [shift Mx M (fresh_id A Y i) = fresh_id A X i]. *)
  Local Lemma shift_fresh (i : nat) : shift Mx M (fresh_id A Y i) = fresh_id A X i.
  Proof.
    assert (Hgt : M < fresh_id A Y i). { unfold fresh_id, M. lia. }
    rewrite <- (rs_map_shift (fresh_id A Y i) Hgt).
    exact (rs_map_fresh i).
  Qed.

  (* [rs_map] is injective on the agents of [rsY]. The agents split into
     survivors (ids [<= M], carried by [ni_map H], injective by [ni_inj H])
     and the freshened RHS block (ids [> M], carried by the [shift], a
     translation and hence injective); the two image ranges are disjoint
     (survivors land [<= Mx], the RHS block lands [> Mx]). *)
  Local Lemma rs_ni_inj :
    forall a1 a2, has_agent A rsY a1 -> has_agent A rsY a2
      -> rs_map a1 = rs_map a2 -> a1 = a2.
  Proof.
    intros a1 a2 Ha1 Ha2 Heq.
    destruct (Nat.leb a1 M) eqn:H1; destruct (Nat.leb a2 M) eqn:H2.
    - (* a1 <= M, a2 <= M: both survivors. *)
      apply (proj1 (Nat.leb_le a1 M)) in H1.
      apply (proj1 (Nat.leb_le a2 M)) in H2.
      assert (Hy1 : has_agent A Y a1). { exact (rsY_surv_is_Y_agent a1 Ha1 H1). }
      assert (Hy2 : has_agent A Y a2). { exact (rsY_surv_is_Y_agent a2 Ha2 H2). }
      rewrite (rs_map_surv a1 H1), (rs_map_surv a2 H2) in Heq.
      exact (ni_inj H a1 a2 Hy1 Hy2 Heq).
    - (* a1 <= M, a2 > M: a1 survivor, a2 RHS. *)
      apply (proj1 (Nat.leb_le a1 M)) in H1.
      apply (leb_false_to_lt a2 M) in H2.
      exfalso.
      rewrite (rs_map_surv a1 H1) in Heq.
      rewrite (rs_map_shift a2 H2) in Heq.
      assert (Hb1 : ni_map H a1 <= Mx). { exact (ni_map_bound a1 (rsY_surv_is_Y_agent a1 Ha1 H1)). }
      assert (Hs2 : Mx < shift Mx M a2).
      { destruct (rsY_rhs_form a2 Ha2 H2) as [i Hfi].
        rewrite Hfi.
        rewrite shift_fresh.
        unfold fresh_id, Mx. lia. }
      lia.
    - (* a1 > M, a2 <= M: a1 RHS, a2 survivor. *)
      apply (leb_false_to_lt a1 M) in H1.
      apply (proj1 (Nat.leb_le a2 M)) in H2.
      exfalso.
      rewrite (rs_map_shift a1 H1) in Heq.
      rewrite (rs_map_surv a2 H2) in Heq.
      assert (Hb2 : ni_map H a2 <= Mx). { exact (ni_map_bound a2 (rsY_surv_is_Y_agent a2 Ha2 H2)). }
      assert (Hs1 : Mx < shift Mx M a1).
      { destruct (rsY_rhs_form a1 Ha1 H1) as [i Hfi].
        rewrite Hfi.
        rewrite shift_fresh.
        unfold fresh_id, Mx. lia. }
      lia.
    - (* a1 > M, a2 > M: both RHS. *)
      apply (leb_false_to_lt a1 M) in H1.
      apply (leb_false_to_lt a2 M) in H2.
      destruct (rsY_rhs_form a1 Ha1 H1) as [i1 Hf1].
      destruct (rsY_rhs_form a2 Ha2 H2) as [i2 Hf2].
      rewrite Hf1, Hf2 in Heq.
      rewrite (rs_map_fresh i1), (rs_map_fresh i2) in Heq.
      unfold fresh_id, Mx in Heq.
      assert (Hii : i1 = i2). { lia. }
      rewrite Hf1, Hf2.
      rewrite Hii.
      reflexivity.
  Qed.

  (* ========================================================================== *)
  (* Link-level machinery for the [ni_links] field.                             *)
  (* ========================================================================== *)

  (* Rewiring one endpoint of a kept link of [Y] (resp. [X]) by the splice at
     [a, b] (resp. at the images [ma, mb]). *)
  Local Definition ma := ni_map H a.
  Local Definition mb := ni_map H b.
  Local Definition rwYe (e : port_ref) : port_ref := rewire_endpoint A Ar Y a b r e.
  Local Definition rwXe (e : port_ref) : port_ref := rewire_endpoint A Ar X ma mb r e.

  (* The iso renaming applied to one endpoint (agent renamed, port kept). *)
  Local Definition H_ep (e : port_ref) : port_ref := (ni_map H (fst e), snd e).

  (* The witnessing renaming applied to a whole link (both endpoints). *)
  Local Definition G_link (l : port_ref * port_ref) : port_ref * port_ref :=
    ((rs_map (fst (fst l)), snd (fst l)), (rs_map (fst (snd l)), snd (snd l))).

  (* The iso renaming applied to a whole link, in its canonical orientation
     (matching the [ni_links] field, which stores the renamed links canonicalized). *)
  Local Definition H_link (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (ni_map H (fst (fst l)), snd (fst l)) (ni_map H (fst (snd l)), snd (snd l)).

  (* [H_link l] is the canonical link joining the two renamed ends. *)
  Local Lemma H_link_def (l : port_ref * port_ref) :
    H_link l = mk_link (H_ep (fst l)) (H_ep (snd l)).
  Proof.
    unfold H_link, H_ep.
    destruct l as [[a1 p1] [a2 p2]].
    reflexivity.
  Qed.

  (* The ends of [H_link l] are exactly the two renamed ends of [l] (the
     canonical orientation does not change the set of ends). *)
  Local Lemma H_link_ends (l : port_ref * port_ref) (x : port_ref) :
    link_end (H_link l) x <-> (H_ep (fst l) = x \/ H_ep (snd l) = x).
  Proof.
    rewrite (H_link_def l).
    split.
    - intro Hend.
      apply (mk_link_end_cases (H_ep (fst l)) (H_ep (snd l)) x) in Hend.
      destruct Hend as [Hend|Hend].
      + left. symmetry. exact Hend.
      + right. symmetry. exact Hend.
    - intro Hend.
      destruct Hend as [Hend|Hend].
      + subst x. exact (proj1 (mk_link_ends (H_ep (fst l)) (H_ep (snd l)))).
      + subst x. exact (proj2 (mk_link_ends (H_ep (fst l)) (H_ep (snd l)))).
  Qed.

  (* Scanning a two-ended link [mk_link x y] (with [x <> y]) for [x] returns
     the other end [y], regardless of the canonical orientation. *)
  Local Lemma scan_two_ends (x y : port_ref) (t : list (port_ref * port_ref)) (Hxy : x <> y) :
    far_endpoint_in A (mk_link x y :: t) x = Some y.
  Proof.
    unfold far_endpoint_in.
    assert (Hinc : link_end_b (mk_link x y) x = true).
    { apply (proj2 (link_end_b_spec (mk_link x y) x)).
      exact (proj1 (mk_link_ends x y)). }
    rewrite Hinc. simpl.
    destruct (PortRefOrder.leb x y) eqn:Hleb.
    - rewrite (mk_link_leb_true x y Hleb). simpl.
      assert (Hpx : port_ref_eqb x x = true).
      { apply (proj2 (port_ref_eqb_spec x x)). reflexivity. }
      rewrite Hpx. simpl. reflexivity.
    - rewrite (mk_link_leb_false x y Hleb). simpl.
      assert (Hpy : port_ref_eqb y x = false).
      { destruct (port_ref_eqb y x) eqn:Hpe.
        - exfalso.
          apply (proj1 (port_ref_eqb_spec y x)) in Hpe.
          apply Hxy. symmetry. exact Hpe.
        - reflexivity. }
      rewrite Hpy. simpl. reflexivity.
  Qed.

  (* Symmetric variant: scanning for the second end [y] of [mk_link x y]
     returns the first end [x]. *)
  Local Lemma scan_two_ends' (x y : port_ref) (t : list (port_ref * port_ref)) (Hxy : x <> y) :
    far_endpoint_in A (mk_link x y :: t) y = Some x.
  Proof.
    rewrite (mk_link_comm x y).
    exact (scan_two_ends y x t (fun H => Hxy (eq_sym H))).
  Qed.

  (* ========================================================================== *)
  (* Wire-block machinery: the materialized wire links of [rsY], under the      *)
  (* iso renaming, are the materialized wire links of [rsX]. The wire endpoints *)
  (* are existing (non-fresh) ports, so [G_link] agrees with [H_link] on them;  *)
  (* it suffices to show [far_endpoint] (hence [resolve_wire_endpoint]) is      *)
  (* natural with respect to the iso.                                           *)
  (* ========================================================================== *)

  (* [X] is well-formed: the iso preserves well-formedness. *)
  Local Definition HwfX := net_iso_pres_wf A Ar Y X H HwfY.

  (* Membership is invariant under permutation: [l1] and [l2] are the same
     multiset, so an element is in one iff it is in the other. *)
  Local Lemma in_Permutation_iff (l1 l2 : list (port_ref * port_ref)) (x : port_ref * port_ref) :
    Permutation l1 l2 -> In x l1 <-> In x l2.
  Proof.
    intro Hperm.
    induction Hperm.
    - (* perm_nil *)
      split; auto.
    - (* perm_skip: x0 :: l <-> x0 :: l' *)
      split.
      { intros Hskip.
        destruct Hskip as [Hxx | Hrest].
        { subst x. left. reflexivity. }
        { right. apply (proj1 IHHperm). exact Hrest. } }
      { intros Hskip.
        destruct Hskip as [Hxx | Hrest].
        { subst x. left. reflexivity. }
        { right. apply (proj2 IHHperm). exact Hrest. } }
    - (* perm_swap: y :: x0 :: l <-> x0 :: y :: l *)
      split.
      { intros Hskip.
        destruct Hskip as [Hxy | Hrest].
        { subst x. right. left. reflexivity. }
        { destruct Hrest as [Hxx0 | Hxl].
          { subst x. left. reflexivity. }
          { right. right. exact Hxl. } } }
      { intros Hskip.
        destruct Hskip as [Hxx0 | Hrest].
        { subst x. right. left. reflexivity. }
        { destruct Hrest as [Hxy | Hxl].
          { subst x. left. reflexivity. }
          { right. right. exact Hxl. } } }
    - (* perm_trans *)
      split.
      { intros Hl.
        apply (proj1 IHHperm2). apply (proj1 IHHperm1). exact Hl. }
      { intros Hl2.
        apply (proj2 IHHperm1). apply (proj2 IHHperm2). exact Hl2. }
  Qed.

  (* [H_ep] is injective on ports whose agents are agents of [Y]: the iso
     renaming [ni_map H] is injective on agents of [Y] (by [ni_inj]), and the
     port number is kept. *)
  Local Lemma H_ep_inj (e1 e2 : port_ref)
        (He1 : has_agent A Y (fst e1)) (He2 : has_agent A Y (fst e2)) :
    H_ep e1 = H_ep e2 -> e1 = e2.
  Proof.
    unfold H_ep.
    intros Heff.
    destruct e1 as [a1 p1]; destruct e2 as [a2 p2].
    injection Heff as Hab Hp. subst p2.
    apply (ni_inj H a1 a2 He1 He2) in Hab.
    subst a2.
    reflexivity.
  Qed.

  (* [H_ep] lifted to options. *)
  Local Definition H_ep_opt (o : option port_ref) : option port_ref :=
    match o with None => None | Some p => Some (H_ep p) end.

  (* [far_endpoint] is natural with respect to the iso: the far endpoint of [e]
     in [Y], renamed, is the far endpoint of the renamed port in [X]. Well-
     formedness makes the incident link unique, so the scan agrees. [e]'s agent
     must be an agent of [Y] (so that [H_ep] is injective at [e]). *)
  Local Lemma far_endpoint_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    H_ep_opt (far_endpoint A Y e) = far_endpoint A X (H_ep e).
  Proof.
    set (linksY := nt_links Y).
    set (linksX := nt_links X).
    unfold far_endpoint in *.
    destruct (far_endpoint_in A linksY e) as [f|] eqn:Hfe.
    { (* Some f: e is an end of a unique link of [Y] *)
      assert (Hbf : e <> f).
      { apply (far_endpoint_in_Some_distinct A linksY e f
             (fun l0 Hl0 => wf_ends HwfY l0 Hl0)). exact Hfe. }
            assert (HfeS : exists l, In l linksY /\ link_end l e /\ link_end l f).
      { apply (far_endpoint_in_Some A linksY e f). exact Hfe. }
      destruct HfeS as [l [Hl [Hle Hlf]]].
      (* [l] is the unique link of [Y] containing [e] (well-formedness). *)
      assert (HuniqY : forall l', In l' linksY -> link_end l' e -> l' = l).
      { intros l' Hl' Hl'e.
        destruct (classic (l' = l)) as [Hcl|Hcl].
        - exact Hcl.
        - exfalso.
          apply (wf_ports HwfY e l l' Hl Hl').
          { intro Hneq. apply Hcl. symmetry. exact Hneq. }
          { split; assumption. } }
      (* [H_link l] is a link of [X], incident to [H_ep e] and [H_ep f]. *)
      assert (HlX : In (H_link l) linksX).
      { apply (proj1 (in_Permutation_iff _ _ _ (ni_links H))).
        apply (In_map H_link linksY l). exact Hl. }
      (* [H_link l] is the unique link of [X] containing [H_ep e]. *)
      assert (HuniqX : forall l', In l' linksX -> link_end l' (H_ep e) -> l' = H_link l).
      { intros l' Hl' Hl'e.
        apply (proj2 (in_Permutation_iff _ _ _ (ni_links H))) in Hl'.
        apply (In_map_inv H_link linksY l') in Hl' as [l'' [Hl'' Hrw]].
        subst l'.
        (* [H_ep] is injective at [e] and at the ends of [l''] (all agents of
           [Y]), so [l''] is incident to [e]. *)
        assert (Hl''e : link_end l'' e).
        { apply (proj1 (H_link_ends l'' (H_ep e))) in Hl'e.
          destruct l'' as [[a1 p1] [a2 p2]].
          destruct Hl'e as [Hl'e1 | Hl'e2].
          - left.
            assert (Hha1 : has_agent A Y a1).
            { exact (proj1 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl'')). }
            exact (H_ep_inj (a1, p1) e Hha1 He Hl'e1).
          - right.
            assert (Hha2 : has_agent A Y a2).
            { exact (proj2 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl'')). }
            exact (H_ep_inj (a2, p2) e Hha2 He Hl'e2). }
        assert (Hl''l : l'' = l). { exact (HuniqY l'' Hl'' Hl''e). }
        subst l''.
        reflexivity. }
      (* The scan for [H_ep e]'s far endpoint in [X] returns [H_ep f]. *)
      assert (Hscan : far_endpoint_in A linksX (H_ep e) = Some (H_ep f)).
      { induction linksX as [|h t IH].
        - inversion HlX.
        - destruct (link_end_b h (H_ep e)) eqn:Hheb.
          + (* h incident to H_ep e: by uniqueness h = H_link l; return other end *)
            assert (Hhe : link_end h (H_ep e)).
            { apply (proj1 (link_end_b_spec h (H_ep e))). exact Hheb. }
            assert (Hhin : In h (h :: t)). { left. reflexivity. }
            assert (Hhl : h = H_link l). { exact (HuniqX h Hhin Hhe). }
            subst h.
            destruct l as [le1 le2].
            destruct le1 as [a1 p1].
            destruct le2 as [a2 p2].
            assert (Hha1 : has_agent A Y a1).
            { exact (proj1 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            assert (Hha2 : has_agent A Y a2).
            { exact (proj2 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            (* [H_ep e] is one of the two renamed ends ([Hhe]); the ends are
               distinct; [f] is the other end of [l] ([Hlf], [Hbf]). *)
            assert (Hxy : H_ep (a1, p1) <> H_ep (a2, p2)).
            { intro Heq.
              apply (wf_ends HwfY ((a1, p1), (a2, p2)) Hl).
              exact (H_ep_inj (a1, p1) (a2, p2) Hha1 Hha2 Heq). }
            assert (Hhe2 : H_ep (a1, p1) = H_ep e \/ H_ep (a2, p2) = H_ep e).
            { apply (proj1 (H_link_ends ((a1, p1), (a2, p2)) (H_ep e))) in Hhe.
              exact Hhe. }
            destruct Hhe2 as [Heq1 | Heq2].
            * (* [H_ep e = H_ep (a1,p1)]: then [e = (a1,p1)] and [f = (a2,p2)] *)
              assert (Heqe : (a1, p1) = e).
              { exact (H_ep_inj (a1, p1) e Hha1 He Heq1). }
              subst e.
              assert (Hfq : f = (a2, p2)).
              { destruct Hlf as [Hlf1 | Hlf2].
                - exfalso. apply Hbf. exact Hlf1.
                - exact (eq_sym Hlf2). }
              subst f.
              change (far_endpoint_in A (mk_link (H_ep (a1, p1)) (H_ep (a2, p2)) :: t)
                     (H_ep (a1, p1)) = Some (H_ep (a2, p2))).
              exact (scan_two_ends (H_ep (a1, p1)) (H_ep (a2, p2)) t Hxy).
            * (* [H_ep e = H_ep (a2,p2)]: then [e = (a2,p2)] and [f = (a1,p1)] *)
              assert (Heqe : (a2, p2) = e).
              { exact (H_ep_inj (a2, p2) e Hha2 He Heq2). }
              subst e.
              assert (Hfq : f = (a1, p1)).
              { destruct Hlf as [Hlf1 | Hlf2].
                - exact (eq_sym Hlf1).
                - exfalso. apply Hbf. exact Hlf2. }
              subst f.
              change (far_endpoint_in A (mk_link (H_ep (a1, p1)) (H_ep (a2, p2)) :: t)
                     (H_ep (a2, p2)) = Some (H_ep (a1, p1))).
              exact (scan_two_ends' (H_ep (a1, p1)) (H_ep (a2, p2)) t Hxy).
          + (* h not incident to H_ep e: the scan continues on t *)
            assert (Hhe : link_end (H_link l) (H_ep e)).
            { apply (proj2 (H_link_ends l (H_ep e))).
              change (fst l = e \/ snd l = e) in Hle.
              destruct Hle as [Hle1 | Hle2].
              - left. rewrite <- Hle1. reflexivity.
              - right. rewrite <- Hle2. reflexivity. }
            (* [h] is not [H_link l]: that link is incident to [H_ep e]. *)
            assert (Hhneq : h <> H_link l).
            { intro Heq_h.
              rewrite Heq_h in Hheb.
              assert (Ht : link_end_b (H_link l) (H_ep e) = true).
              { apply (proj2 (link_end_b_spec (H_link l) (H_ep e))). exact Hhe. }
              rewrite Ht in Hheb.
              discriminate Hheb. }
            assert (HlXt : In (H_link l) t).
            { destruct HlX as [HlXh | HlXt'].
              - exfalso. apply Hhneq. exact HlXh.
              - exact HlXt'. }
            assert (Heq : far_endpoint_in A (h :: t) (H_ep e) = far_endpoint_in A t (H_ep e)).
            { unfold far_endpoint_in. simpl. rewrite Hheb. simpl. reflexivity. }
            rewrite Heq.
            apply (IH HlXt).
            intros l' Hl' Hl'e.
            exact (HuniqX l' (in_cons h l' t Hl') Hl'e). }
      (* Goal: [H_ep_opt (Some f) = far_endpoint_in linksX (H_ep e)]. *)
      unfold H_ep_opt. simpl.
      unfold linksY in Hfe.
      rewrite Hfe. simpl.
      exact (eq_sym Hscan). }
    { (* None: e is not an end of any link of [Y] *)
      unfold H_ep_opt. simpl.
      unfold linksY in Hfe.
      assert (HfeNone : far_endpoint_in A (nt_links Y) e = None).
      { exact Hfe. }
      rewrite Hfe. simpl.
      (* Goal: None = far_endpoint_in A linksX (H_ep e) *)
      destruct (far_endpoint_in A linksX (H_ep e)) as [g|] eqn:HfeX.
      { (* Some g: contradiction *)
        apply (far_endpoint_in_Some A linksX (H_ep e) g) in HfeX.
        destruct HfeX as [l' [Hl' Hl'e]].
        (* [l'] is the image under [H_link] of a link [l] of [Y]. *)
        apply (proj2 (in_Permutation_iff _ _ _ (ni_links H))) in Hl'.
        apply (In_map_inv H_link linksY l') in Hl' as [l [Hl Hrw]].
        subst l'.
        (* [l] is incident to [e]: [H_ep] is injective at [e] and at the ends
           of [l] (both agents of [Y]). *)
        assert (Hl_e : link_end l e).
        { assert (Hl'e1 : link_end (H_link l) (H_ep e)).
          { exact (proj1 Hl'e). }
          apply (proj1 (H_link_ends l (H_ep e))) in Hl'e1.
          destruct l as [[a1 p1] [a2 p2]].
          destruct Hl'e1 as [Hl'e1 | Hl'e2].
          - left.
            assert (Hha1 : has_agent A Y a1).
            { exact (proj1 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            exact (H_ep_inj (a1, p1) e Hha1 He Hl'e1).
          - right.
            assert (Hha2 : has_agent A Y a2).
            { exact (proj2 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            exact (H_ep_inj (a2, p2) e Hha2 He Hl'e2). }
        apply (far_endpoint_in_not_None A linksY l e Hl Hl_e) in HfeNone.
        exfalso.
        exact HfeNone. }
      { (* None *)
        exact (eq_sym HfeX). } }
  Qed.

  (* ========================================================================== *)
  (* Wire-block naturality: the materialized wire links of [rsY], renamed by    *)
  (* [H_link], are a permutation of the materialized wire links of [rsX]. The   *)
  (* wire endpoints are existing (non-fresh) ports of [Y], so [G_link] agrees   *)
  (* with [H_link] on them; it suffices to show [resolve_wire_endpoint] is      *)
  (* natural w.r.t. the iso, which follows from [far_endpoint_iso] and the      *)
  (* naturality of the boundary tests.                                          *)
  (* ========================================================================== *)

  (* [ni_map H x = ma] iff [x = a] (injectivity of [ni_map H] on agents of [Y]). *)
  Local Lemma ni_map_eq_ma (x : nat) (Hx : has_agent A Y x) :
    Nat.eqb (ni_map H x) ma = true <-> x = a.
  Proof.
    unfold ma.
    split.
    - intros Heqb.
      apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Heqb.
      apply (ni_inj H x a Hx Ha) in Heqb.
      exact Heqb.
    - intros Hxa. subst x.
      apply (proj2 (Nat.eqb_eq (ni_map H a) (ni_map H a))).
      reflexivity.
  Qed.

  Local Lemma ni_map_eq_mb (x : nat) (Hx : has_agent A Y x) :
    Nat.eqb (ni_map H x) mb = true <-> x = b.
  Proof.
    unfold mb.
    split.
    - intros Heqb.
      apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Heqb.
      apply (ni_inj H x b Hx Hb) in Heqb.
      exact Heqb.
    - intros Hxb. subst x.
      apply (proj2 (Nat.eqb_eq (ni_map H b) (ni_map H b))).
      reflexivity.
  Qed.

  (* [bound_port_of_pos] is natural w.r.t. the iso: the boundary port at
     position [i] of [a, b], renamed, is the boundary port at position [i] of
     [ma, mb]. *)
  Local Lemma bound_port_iso (i : nat) :
    H_ep (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b i)
    = bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb i.
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold H_ep, bound_port_of_pos.
    destruct (Nat.ltb i aa) eqn:Hi.
    - (* i < aa: [(a, i + 1)] vs [(ma, i + 1)] *)
      simpl.
      change ((ni_map H a, i + 1) = (ma, i + 1)).
      unfold ma.
      split; reflexivity.
    - (* i >= aa: [(b, i - aa + 1)] vs [(mb, i - aa + 1)] *)
      simpl.
      change ((ni_map H b, i - aa + 1) = (mb, i - aa + 1)).
      unfold mb.
      split; reflexivity.
  Qed.

  (* [bound_pos_of] is natural w.r.t. the iso: the boundary position of [e] in
     [a, b] is the boundary position of [H_ep e] in [ma, mb]. [ni_map H] is
     injective on agents of [Y], so it maps [a] to [ma], [b] to [mb], and every
     other agent of [Y] off both [ma] and [mb]. *)
  Local Lemma bound_pos_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e
    = bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold H_ep.
    destruct e as [x p].
    change (bound_pos_of aa ab a b (x, p) = bound_pos_of aa ab ma mb (ni_map H x, p)).
    unfold bound_pos_of, ma, mb in *.
    simpl.
    (* Goal: [if Nat.eqb x a then B1 else (if Nat.eqb x b then B2 else None)]
             = [if Nat.eqb (ni_map H x) (ni_map H a) then B1
                else (if Nat.eqb (ni_map H x) (ni_map H b) then B2 else None)],
       where [B1 = if R1 then Some (p - 1) else None] and
       [B2 = if R2 then Some (aa + (p - 1)) else None]. The [destruct] on the
       LHS booleans reduces the LHS [if]; only the RHS booleans need rewriting. *)
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a: LHS = B1 *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa. subst x.
      assert (Hmaa : Nat.eqb (ni_map H a) (ni_map H a) = true).
      { apply (proj2 (Nat.eqb_eq (ni_map H a) (ni_map H a))). reflexivity. }
      rewrite Hmaa.
      simpl.
      reflexivity.
    - (* x <> a *)
      destruct (Nat.eqb x b) eqn:Hxb.
      + (* x = b (hence b <> a): LHS = B2 *)
        apply (proj1 (Nat.eqb_eq x b)) in Hxb.
        assert (Hbna : b <> a).
        { intro Heq.
          assert (Hxna : x <> a).
          { intro Heq2.
            apply (proj2 (Nat.eqb_eq x a)) in Heq2.
            rewrite Heq2 in Hxa.
            discriminate Hxa. }
          apply Hxna. exact (eq_trans Hxb Heq). }
        subst x.
        assert (Hmba : Nat.eqb (ni_map H b) (ni_map H a) = false).
        { apply (not_true_is_false (Nat.eqb (ni_map H b) (ni_map H a))).
          intro Heq.
          apply (proj1 (Nat.eqb_eq (ni_map H b) (ni_map H a))) in Heq.
          apply (ni_inj H b a Hb Ha) in Heq.
          apply Hbna. exact Heq. }
        assert (Hmabb : Nat.eqb (ni_map H b) (ni_map H b) = true).
        { apply (proj2 (Nat.eqb_eq (ni_map H b) (ni_map H b))). reflexivity. }
        rewrite Hmba, Hmabb.
        simpl.
        reflexivity.
      + (* x <> a, x <> b: LHS = None *)
        assert (Hxna : x <> a).
        { intro Heq2.
          apply (proj2 (Nat.eqb_eq x a)) in Heq2.
          rewrite Heq2 in Hxa.
          discriminate Hxa. }
        assert (Hxnb : x <> b).
        { intro Heq2.
          apply (proj2 (Nat.eqb_eq x b)) in Heq2.
          rewrite Heq2 in Hxb.
          discriminate Hxb. }
        assert (Hnxma : Nat.eqb (ni_map H x) (ni_map H a) = false).
        { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H a))).
          intro Heq.
          apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Heq.
          apply (ni_inj H x a He Ha) in Heq.
          apply Hxna. exact Heq. }
        assert (Hnxmb : Nat.eqb (ni_map H x) (ni_map H b) = false).
        { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H b))).
          intro Heq.
          apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Heq.
          apply (ni_inj H x b He Hb) in Heq.
          apply Hxnb. exact Heq. }
        rewrite Hnxma, Hnxmb.
        simpl.
        reflexivity.
  Qed.

  (* [is_bound_port] is natural w.r.t. the iso (from [bound_pos_iso]). *)
  Local Lemma is_bound_port_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e
    = is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e).
  Proof.
    unfold is_bound_port.
    rewrite (bound_pos_iso e He).
    reflexivity.
  Qed.

  (* [wire_partner_of] is natural w.r.t. the iso: the wire partner of [e] in
     [a, b], renamed, is the wire partner of [H_ep e] in [ma, mb]. *)
  Local Lemma wire_partner_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    H_ep_opt (wire_partner_of A Ar a b r e)
    = wire_partner_of A Ar ma mb r (H_ep e).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold wire_partner_of.
    destruct e as [x p].
    change (H_ep_opt (match bound_pos_of aa ab a b (x, p) with
                       | None => None
                       | Some i =>
                           match conn_of_bound A (ru_conn r) i with
                           | None => None
                           | Some c =>
                               match wire_positions A c with
                               | None => None
                               | Some (j, k) =>
                                   let ej := bound_port_of_pos aa ab a b j in
                                   let ek := bound_port_of_pos aa ab a b k in
                                   if port_ref_eqb (x, p) ej then Some ek else Some ej
                               end
                           end
                     end)
           = match bound_pos_of aa ab ma mb (ni_map H x, p) with
             | None => None
             | Some i =>
                 match conn_of_bound A (ru_conn r) i with
                 | None => None
                 | Some c =>
                     match wire_positions A c with
                     | None => None
                     | Some (j, k) =>
                         let ej := bound_port_of_pos aa ab ma mb j in
                         let ek := bound_port_of_pos aa ab ma mb k in
                         if port_ref_eqb (ni_map H x, p) ej then Some ek else Some ej
                     end
                 end
             end).
    assert (Hbp : bound_pos_of aa ab a b (x, p) = bound_pos_of aa ab ma mb (ni_map H x, p)).
    { exact (bound_pos_iso (x, p) He). }
    destruct (bound_pos_of aa ab a b (x, p)) as [i|] eqn:Hbp0.
    - (* Some i: the connection and wire-position lookups are identical (same
         [r], same [i]); only the boundary ports differ, by [bound_port_iso]. *)
      (* [Hbp] was rewritten by the [destruct] to [Some i = bound_pos_of aa ab
         ma mb (ni_map H x, p)]. *)
      assert (Hbp1 : bound_pos_of aa ab ma mb (ni_map H x, p) = Some i).
      { exact (eq_sym Hbp). }
      rewrite Hbp1.
      simpl.
      destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
      + (* Some c *)
        destruct (wire_positions A c) as [p0|].
        * (* Some p0 *)
          destruct p0 as [j k].
          cbn.
          set (ej := bound_port_of_pos aa ab a b j).
          set (ek := bound_port_of_pos aa ab a b k).
          set (ej' := bound_port_of_pos aa ab ma mb j).
          set (ek' := bound_port_of_pos aa ab ma mb k).
          assert (Hej : H_ep ej = ej'). { exact (bound_port_iso j). }
          assert (Hek : H_ep ek = ek'). { exact (bound_port_iso k). }
          (* [ni_map H] is injective on agents of [Y], so the port tests agree:
             [(x, p) = ej] iff [(ni_map H x, p) = (H_ep ej) = ej']. Unfold the
             boundary ports and case-split on which side of the boundary [j] is. *)
          assert (Heq_test : port_ref_eqb (x, p) ej = port_ref_eqb (ni_map H x, p) ej').
          { unfold port_ref_eqb, ej, ej', bound_port_of_pos.
            destruct (Nat.ltb j aa) eqn:Hjj.
            - (* j < aa: ej = (a, j+1), ej' = (ma, j+1) *)
              simpl.
              change ((Nat.eqb x a && Nat.eqb p (j + 1))
                     = (Nat.eqb (ni_map H x) (ni_map H a) && Nat.eqb p (j + 1))).
              destruct (Nat.eqb x a) eqn:H1.
              + (* x = a: LHS already reduced to [true] by the [destruct] *)
                apply (proj1 (Nat.eqb_eq x a)) in H1. subst x.
                assert (Hr : Nat.eqb (ni_map H a) (ni_map H a) = true).
                { apply (proj2 (Nat.eqb_eq (ni_map H a) (ni_map H a))). reflexivity. }
                rewrite Hr. simpl. reflexivity.
              + (* x <> a *)
                assert (Hneq : x <> a).
                { intro Heq.
                  apply (proj2 (Nat.eqb_eq x a)) in Heq.
                  rewrite Heq in H1. discriminate H1. }
                assert (Hd : Nat.eqb (ni_map H x) (ni_map H a) = false).
                { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H a))).
                  intro Ht.
                  apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Ht.
                  apply (ni_inj H x a He Ha) in Ht.
                  apply Hneq. exact Ht. }
                rewrite Hd. simpl. reflexivity.
            - (* j >= aa: ej = (b, j-aa+1), ej' = (mb, j-aa+1) *)
              simpl.
              change ((Nat.eqb x b && Nat.eqb p (j - aa + 1))
                     = (Nat.eqb (ni_map H x) (ni_map H b) && Nat.eqb p (j - aa + 1))).
              destruct (Nat.eqb x b) eqn:H1.
              + (* x = b: LHS already reduced to [true] by the [destruct] *)
                apply (proj1 (Nat.eqb_eq x b)) in H1. subst x.
                assert (Hr : Nat.eqb (ni_map H b) (ni_map H b) = true).
                { apply (proj2 (Nat.eqb_eq (ni_map H b) (ni_map H b))). reflexivity. }
                rewrite Hr. simpl. reflexivity.
              + (* x <> b *)
                assert (Hneq : x <> b).
                { intro Heq.
                  apply (proj2 (Nat.eqb_eq x b)) in Heq.
                  rewrite Heq in H1. discriminate H1. }
                assert (Hd : Nat.eqb (ni_map H x) (ni_map H b) = false).
                { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H b))).
                  intro Ht.
                  apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Ht.
                  apply (ni_inj H x b He Hb) in Ht.
                  apply Hneq. exact Ht. }
                rewrite Hd. simpl. reflexivity. }
          (* [rewrite] cannot match [port_ref_eqb] against the delta-reduced
             match on the let-bound ports in the goal; [change] restores the
             definitional form so the rewrite matches. *)
          change (let (a2, q) := ej in (x =? a2) && (p =? q))
             with (port_ref_eqb (x, p) ej).
          change (let (a2, q) := ej' in (ni_map H x =? a2) && (p =? q))
             with (port_ref_eqb (ni_map H x, p) ej').
          rewrite <- Heq_test.
          destruct (port_ref_eqb (x, p) ej) eqn:Heq.
          { (* (x, p) = ej: LHS returns [H_ep ek], RHS returns [ek'] = [H_ep ek] *)
            simpl.
            unfold H_ep_opt. simpl.
            rewrite Hek.
            reflexivity. }
          { (* (x, p) <> ej: LHS returns [H_ep ej], RHS returns [ej'] = [H_ep ej] *)
            simpl.
            unfold H_ep_opt. simpl.
            rewrite Hej.
            reflexivity. }
        * (* None *)
          simpl. reflexivity.
      + (* None *)
        simpl. reflexivity.
    - (* None *)
      (* [Hbp] was rewritten by the [destruct] to [None = bound_pos_of aa ab
         ma mb (ni_map H x, p)]. *)
      assert (Hbp1 : bound_pos_of aa ab ma mb (ni_map H x, p) = None).
      { exact (eq_sym Hbp). }
      rewrite Hbp1.
      simpl.
      reflexivity.
  Qed.

  (* The agent of the boundary port at position [i] is [a] or [b]. *)
  Local Lemma bound_port_agent (i : nat) :
    has_agent A Y (fst (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b i)).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    change (has_agent A Y (fst (bound_port_of_pos aa ab a b i))).
    unfold bound_port_of_pos.
    destruct (Nat.ltb i aa) eqn:Hi.
    - simpl. exact Ha.
    - simpl. exact Hb.
  Qed.

  (* The agent of the wire partner of [e] is [a] or [b] (the partner is a
     boundary port of [a, b]). *)
  Local Lemma wire_partner_agent (e e3 : port_ref)
        (Hwp : wire_partner_of A Ar a b r e = Some e3) :
    has_agent A Y (fst e3).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold wire_partner_of in Hwp.
    destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e) as [i|].
    - (* [e] is at boundary position [i] *)
      simpl in Hwp.
      destruct (conn_of_bound A (ru_conn r) i) as [c|].
      + destruct (wire_positions A c) as [p0|].
        * destruct p0 as [j k].
          simpl in Hwp.
          destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b j)) eqn:Heqe.
          { (* [e3 = bound_port_of_pos ... k] *)
            simpl in Hwp.
            injection Hwp as He3. subst e3.
            unfold bound_port_of_pos.
            destruct (Nat.ltb k (Ar (fst (ru_lhs r)))) eqn:Hk.
            { simpl. exact Ha. }
            { simpl. exact Hb. } }
          { (* [e3 = bound_port_of_pos ... j] *)
            simpl in Hwp.
            injection Hwp as He3. subst e3.
            unfold bound_port_of_pos.
            destruct (Nat.ltb j (Ar (fst (ru_lhs r)))) eqn:Hj.
            { simpl. exact Ha. }
            { simpl. exact Hb. } }
        * simpl in Hwp.
          discriminate.
      + simpl in Hwp.
        discriminate.
    - (* [e] is not a boundary port: the partner is [None] *)
      simpl in Hwp.
      discriminate.
  Qed.

  (* [resolve_wire_endpoint] is natural w.r.t. the iso: resolving [e] in [Y]
     and renaming the result is the resolution of the renamed port in [X].
     Induction on the step budget; each step descends through [far_endpoint]
     ([far_endpoint_iso]), the boundary test ([is_bound_port_iso]) and the
     wire partner ([wire_partner_iso]). *)
  Local Lemma resolve_wire_endpoint_iso (n : nat) (e : port_ref) (He : has_agent A Y (fst e)) :
    H_ep_opt (resolve_wire_endpoint A Ar Y a b r n e)
    = resolve_wire_endpoint A Ar X ma mb r n (H_ep e).
  Proof.
    generalize dependent (e).
    induction n as [|n' IH].
    - (* [n = 0]: both sides are [None] *)
      intros e He.
      simpl.
      unfold H_ep_opt. simpl.
      reflexivity.
    - (* [n = S n']: descend one step *)
      intros e He.
      simpl.
      destruct (far_endpoint A Y e) as [e2|] eqn:Hfe.
      + (* [Some e2] *)
        rewrite <- (far_endpoint_iso e He).
        rewrite Hfe.
        simpl.
        (* [e2] is an agent of [Y] (far endpoint of a port of [Y]). *)
        assert (He2 : has_agent A Y (fst e2)).
        { apply (far_endpoint_in_Some A (nt_links Y) e e2) in Hfe.
          destruct Hfe as [l [Hl [Hle Hle2]]].
          destruct l as [[x1 u1] [x2 u2]].
          destruct Hle2 as [Hle21 | Hle22].
          - (* [e2 = (x1, u1)]: e2's agent is [x1] *)
            rewrite <- Hle21. simpl.
            exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)).
          - (* [e2 = (x2, u2)]: e2's agent is [x2] *)
            rewrite <- Hle22. simpl.
            exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
        rewrite <- (is_bound_port_iso e2 He2).
        destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e2) eqn:Hibp.
        * (* [e2] is a boundary port: descend into the wire partner *)
          destruct (wire_partner_of A Ar a b r e2) as [e3|] eqn:Hwp.
          { (* [Some e3] *)
            simpl.
            assert (HwpX : wire_partner_of A Ar ma mb r (H_ep e2) = Some (H_ep e3)).
            { rewrite <- (wire_partner_iso e2 He2).
              rewrite Hwp.
              simpl.
              reflexivity. }
            rewrite HwpX. simpl.
            assert (He3 : has_agent A Y (fst e3)).
            { exact (wire_partner_agent e2 e3 Hwp). }
            exact (IH e3 He3). }
          { (* [None] *)
            simpl.
            assert (HwpX : wire_partner_of A Ar ma mb r (H_ep e2) = None).
            { rewrite <- (wire_partner_iso e2 He2).
              rewrite Hwp.
              simpl.
              reflexivity. }
            rewrite HwpX. simpl.
            reflexivity. }
        * (* [e2] is not a boundary port: both sides return the far endpoint *)
          simpl.
          reflexivity.
      + (* [None] *)
        rewrite <- (far_endpoint_iso e He).
        rewrite Hfe.
        simpl.
        reflexivity.
  Qed.

  (* [H_ep_opt] applied to both endpoints of a link. *)
  Local Definition H_ep_opt_pair (o : option (port_ref * port_ref)) : option (port_ref * port_ref) :=
    match o with
    | None => None
    | Some (p, q) => Some (H_ep p, H_ep q)
    end.

  (* The kept-link and fresh-link blocks of [rsY] and [rsX]. *)
  Local Definition kept_Y : list (port_ref * port_ref) :=
    filter (fun k => negb (is_main_main_link a b k)
                     && negb (link_incident_wire_bound A Ar a b r k)) (nt_links Y).
  Local Definition kept_X : list (port_ref * port_ref) :=
    filter (fun k => negb (is_main_main_link ma mb k)
                     && negb (link_incident_wire_bound A Ar ma mb r k)) (nt_links X).
  Local Definition fresh_Y : list (port_ref * port_ref) :=
    map (fun l => mk_link (freshen_pr A Y (fst l)) (freshen_pr A Y (snd l))) (nt_links (ru_rhs r)).
  Local Definition fresh_X : list (port_ref * port_ref) :=
    map (fun l => mk_link (freshen_pr A X (fst l)) (freshen_pr A X (snd l))) (nt_links (ru_rhs r)).
  Local Definition rwYl (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar Y a b r l.
  Local Definition rwXl (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar X ma mb r l.
  (* Canonical orientations of the rewired kept links (matching [splice_links]). *)
  Local Definition crwYl (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (rewire_link A Ar Y a b r l)) (snd (rewire_link A Ar Y a b r l)).
  Local Definition crwXl (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (rewire_link A Ar X ma mb r l)) (snd (rewire_link A Ar X ma mb r l)).

  (* [nt_links rsY] and [nt_links rsX] decompose into kept, fresh and wire
     blocks (all in canonical orientation, as stored by [splice_links]). *)
  Local Lemma rsY_links_decomp :
    nt_links rsY = map crwYl kept_Y ++ fresh_Y ++ wire_links A Ar Y a b r.
  Proof.
    unfold rsY, raw_splice, splice_links, kept_Y, fresh_Y, crwYl, rwYl.
    reflexivity.
  Qed.

  Local Lemma rsX_links_decomp :
    nt_links rsX = map crwXl kept_X ++ fresh_X ++ wire_links A Ar X ma mb r.
  Proof.
    unfold rsX, raw_splice, splice_links, kept_X, fresh_X, crwXl, rwXl.
    reflexivity.
  Qed.

  (* Applying the same function to both sides of a permutation preserves the
     permutation (the image multiset is unchanged). *)
  Local Lemma Permutation_map {T U} (f : T -> U) (L1 L2 : list T)
        (Hperm : Permutation L1 L2) :
    Permutation (map f L1) (map f L2).
  Proof.
    induction Hperm as [|x0 l l' Hpl IH | x0 y0 l | l0 l1 l2 Hpre1 IHpre1 Hpre2 IHpre2].
    - simpl. apply Permutation_refl.
    - simpl. apply perm_skip. exact IH.
    - simpl. apply perm_swap.
    - apply (Permutation_trans IHpre1 IHpre2).
  Qed.

  (* [ni_map H] preserves the equality test against a fixed agent [c] of [Y],
     stated directly on agent ids (rather than agent pairs). *)
  Local Lemma ni_map_eqb_agent (x c : nat) (Hx : has_agent A Y x) (Hc : has_agent A Y c) :
    Nat.eqb x c = Nat.eqb (ni_map H x) (ni_map H c).
  Proof.
    apply (proj1 (has_agent_In A Y x)) in Hx.
    apply (proj1 (in_map_iff fst (nt_agents Y) x)) in Hx as [p [Hfp Hpin]].
    rewrite <- Hfp.
    exact (ni_map_eqb p Hpin c Hc).
  Qed.

  (* The main--main test is invariant under canonicalizing a link's orientation
     ([mk_link] only swaps the two endpoints). *)
  Local Lemma mm_mk_link_ep (a1 a2 : nat) (e1 e2 : port_ref) :
    is_main_main_link a1 a2 (mk_link e1 e2) = is_main_main_link a1 a2 (e1, e2).
  Proof.
    destruct e1 as [x u]; destruct e2 as [y v].
    destruct (PortRefOrder.leb (x, u) (y, v)) eqn:Hleb.
    - rewrite (mk_link_leb_true (x, u) (y, v) Hleb).
      reflexivity.
    - rewrite (mk_link_leb_false (x, u) (y, v) Hleb).
      unfold is_main_main_link.
      simpl.
      destruct (Nat.eqb x a1); destruct (Nat.eqb x a2);
      destruct (Nat.eqb y a1); destruct (Nat.eqb y a2);
      destruct (Nat.eqb u 0); destruct (Nat.eqb v 0);
      simpl; reflexivity.
  Qed.

  (* The main--main test is preserved by the iso renaming: for a link [l]
     of [Y], [l] is the [a b] main--main link iff its image [H_link l] is the
     [ma mb] main--main link. This lets [perm_filter] strip the fired link from
     both sides of [ni_links H]. *)
  Local Lemma mm_pres (l : port_ref * port_ref) (Hl : In l (nt_links Y)) :
    is_main_main_link a b l = is_main_main_link ma mb (H_link l).
  Proof.
    destruct l as [[x1 u1] [x2 u2]].
    unfold H_link, ma, mb.
    simpl.
    assert (Hx1 : has_agent A Y x1).
    { exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    assert (Hx2 : has_agent A Y x2).
    { exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    rewrite (mm_mk_link_ep (ni_map H a) (ni_map H b) (ni_map H x1, u1) (ni_map H x2, u2)).
    simpl.
    rewrite (ni_map_eqb_agent x1 a Hx1 Ha), (ni_map_eqb_agent x1 b Hx1 Hb),
            (ni_map_eqb_agent x2 a Hx2 Ha), (ni_map_eqb_agent x2 b Hx2 Hb).
    reflexivity.
  Qed.

  (* The rewire-at-bound synchronization: for a shared boundary position [i],
     the rewires on [Y] and [X] are in lock-step: either both keep their
     endpoints, or both redirect to the same freshened RHS port. *)
  Local Lemma rab_sync (i : nat) (e1 e2 : port_ref) :
    (rewire_at_bound A Ar Y r i e1 = e1 /\ rewire_at_bound A Ar X r i e2 = e2)
    \/ (exists pr, rewire_at_bound A Ar Y r i e1 = freshen_pr A Y pr
                 /\ rewire_at_bound A Ar X r i e2 = freshen_pr A X pr).
  Proof.
    unfold rewire_at_bound.
    destruct (conn_of_bound A (ru_conn r) i) as [ | c] eqn:Hc;
    [ (* Some c: split on hand-off vs wire *)
      destruct (handoff_port A c) as [pr | ] eqn:Hhp;
      [ (* hand-off: both redirect to [pr] *)
        right; exists pr; split; simpl; reflexivity
      | (* wire: both keep *)
        left; split; simpl; reflexivity ]
    | (* None: both keep *)
      left; split; simpl; reflexivity ].
  Qed.

  (* The endpoint crux: rewiring one endpoint [e] of a kept link of [Y] by the
     splice at [a, b], then renaming by [rs_map], equals renaming [e] by the iso
     and rewiring by the splice at [ma, mb]. This is the single-splice analogue
     of the commutation crux. *)
  Local Lemma rs_crux_ep (l : port_ref * port_ref) (Hl : In l kept_Y) (e : port_ref) (He : link_end l e) :
    (rs_map (fst (rwYe e)), snd (rwYe e)) = rwXe (H_ep e).
  Proof.
    destruct e as [x p].
    (* [l] is a kept link of [Y]: a link of [Y], not the [a b] main--main link
       and not incident to a wire-boundary port. *)
    apply (proj1 (filter_In (fun k : port_ref * port_ref =>
              negb (is_main_main_link a b k)
              && negb (link_incident_wire_bound A Ar a b r k)) l (nt_links Y))) in Hl.
    destruct Hl as [Hln _].
    destruct l as [[x1 u1] [x2 u2]].
    (* [x] is an agent of [Y] (endpoint of a link of a well-formed net). *)
    assert (Hx : has_agent A Y x).
    { simpl in He.
      destruct He as [He1 | He2].
      - injection He1 as Hx1 Hu1. subst x1. subst u1.
        exact (proj1 (wf_link_agents A Ar Y HwfY x x2 p u2 Hln)).
      - injection He2 as Hx2 Hu2. subst x2. subst u2.
        exact (proj2 (wf_link_agents A Ar Y HwfY x1 x u1 p Hln)). }
    (* [x <= M], since [x] is an agent of [Y]. *)
    assert (Hlx : x <= M).
    { exact (agent_id_le_max_agent_id A Y x Hx). }
    (* Case split on the agent of the endpoint. *)
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa. subst x.
      assert (Hlea : a <= M).
      { exact (agent_id_le_max_agent_id A Y a Ha). }
      assert (Hep : H_ep (a, p) = (ma, p)).
      { unfold H_ep, ma. simpl. reflexivity. }
      rewrite Hep.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hrange.
      + (* in range: the rewires on [Y] and [X] are in lock-step. *)
        unfold rwYe, rwXe, rewire_endpoint.
        assert (Heqa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
        assert (Hema : Nat.eqb ma ma = true). { apply (proj2 (Nat.eqb_eq ma ma)). reflexivity. }
        rewrite Heqa, Hema, Hrange. simpl.
        destruct (rab_sync (p - 1) (a, p) (ma, p)) as [Hkeep | [pr Hfresh]].
        * (* both keep the endpoint *)
          rewrite (proj1 Hkeep), (proj2 Hkeep).
          simpl.
          f_equal.
          rewrite (rs_map_surv a Hlea). unfold ma. reflexivity.
        * (* both freshen to [pr] *)
          rewrite (proj1 Hfresh), (proj2 Hfresh).
          destruct pr as [i q].
          unfold freshen_pr.
          simpl.
          f_equal.
          exact (rs_map_fresh i).
      + (* out of range: both sides keep the endpoint. *)
        assert (HrYe : rwYe (a, p) = (a, p)).
        { unfold rwYe, rewire_endpoint.
          assert (Heqa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          rewrite Heqa, Hrange. simpl. reflexivity. }
        assert (HrXe : rwXe (ma, p) = (ma, p)).
        { unfold rwXe, rewire_endpoint.
          assert (Hema : Nat.eqb ma ma = true). { apply (proj2 (Nat.eqb_eq ma ma)). reflexivity. }
          rewrite Hema, Hrange. simpl. reflexivity. }
        rewrite HrYe, HrXe.
        f_equal.
        exact (rs_map_surv a Hlea).
    - (* x <> a *)
      destruct (Nat.eqb x b) eqn:Hxb.
      + (* x = b *)
        apply (proj1 (Nat.eqb_eq x b)) in Hxb.
        (* b <> a, so the [a] branch of [rwYe] does not fire; and
           ni_map H b <> ni_map H a, so the [ma] branch of [rwXe] does not fire. *)
        assert (Hba_f : Nat.eqb b a = false).
        { destruct (Nat.eqb b a) eqn:Hbeq.
          - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hbeq.
            rewrite Hxb in Hxa.
            rewrite Hbeq in Hxa.
            assert (Ht : Nat.eqb a a = true).
            { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            rewrite Ht in Hxa. discriminate Hxa.
          - reflexivity. }
        subst x.
        assert (Hleb : b <= M).
        { exact (agent_id_le_max_agent_id A Y b Hb). }
        assert (Hep : H_ep (b, p) = (mb, p)).
        { unfold H_ep, mb. simpl. reflexivity. }
        rewrite Hep.
        assert (Hmb_ma_f : Nat.eqb mb ma = false).
        { unfold mb, ma.
          destruct (Nat.eqb (ni_map H b) (ni_map H a)) eqn:Hm.
          - exfalso.
            apply (proj1 (Nat.eqb_eq (ni_map H b) (ni_map H a))) in Hm.
            assert (Hba_eq : b = a). { exact (ni_inj H b a Hb Ha Hm). }
            assert (Hba_ne : b <> a).
            { intro Heq. rewrite Heq in Hba_f.
              assert (Ht : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
              rewrite Ht in Hba_f. discriminate Hba_f. }
            exfalso. apply Hba_ne. exact Hba_eq.
          - reflexivity. }
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hrange.
        * (* in range: the rewires on [Y] and [X] are in lock-step. *)
          unfold rwYe, rwXe, rewire_endpoint.
          assert (Hba_b : Nat.eqb b a = false). exact Hba_f.
          assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          assert (Hmb_ma_b : Nat.eqb mb ma = false). exact Hmb_ma_f.
          assert (Hmbmb : Nat.eqb mb mb = true). { apply (proj2 (Nat.eqb_eq mb mb)). reflexivity. }
          rewrite Hba_b, Hbb, Hmb_ma_b, Hmbmb, Hrange. simpl.
          destruct (rab_sync (Ar (fst (ru_lhs r)) + (p - 1)) (b, p) (mb, p)) as [Hkeep | [pr Hfresh]];
          [ (* both keep the endpoint *)
            rewrite (proj1 Hkeep), (proj2 Hkeep);
            simpl; f_equal;
            rewrite (rs_map_surv b Hleb); unfold mb; reflexivity
          | (* both freshen to [pr] *)
            rewrite (proj1 Hfresh), (proj2 Hfresh);
            destruct pr as [i q];
            unfold freshen_pr; simpl; f_equal; exact (rs_map_fresh i) ].
        * (* out of range: both sides keep the endpoint. *)
          assert (HrYe : rwYe (b, p) = (b, p)).
          { unfold rwYe, rewire_endpoint.
            assert (Hba_b : Nat.eqb b a = false). exact Hba_f.
            assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
            rewrite Hba_b, Hbb, Hrange. simpl. reflexivity. }
          assert (HrXe : rwXe (mb, p) = (mb, p)).
          { unfold rwXe, rewire_endpoint.
            assert (Hmb_ma_b : Nat.eqb mb ma = false). exact Hmb_ma_f.
            assert (Hmbmb : Nat.eqb mb mb = true). { apply (proj2 (Nat.eqb_eq mb mb)). reflexivity. }
            rewrite Hmb_ma_b, Hmbmb, Hrange. simpl. reflexivity. }
          rewrite HrYe, HrXe.
          f_equal.
          exact (rs_map_surv b Hleb).
      + (* x <> a, x <> b: both sides keep the endpoint. *)
        assert (Hxa_f : x <> a).
        { intro Heq. rewrite Heq in Hxa.
          assert (Ht : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          rewrite Ht in Hxa. discriminate Hxa. }
        assert (Hxb_f : x <> b).
        { intro Heq. rewrite Heq in Hxb.
          assert (Ht : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          rewrite Ht in Hxb. discriminate Hxb. }
        assert (HrYe : rwYe (x, p) = (x, p)).
        { unfold rwYe, rewire_endpoint.
          rewrite Hxa, Hxb. simpl. reflexivity. }
        assert (Hnx_ma : Nat.eqb (ni_map H x) ma = false).
        { unfold ma.
          destruct (Nat.eqb (ni_map H x) (ni_map H a)) eqn:Hm.
          - exfalso.
            apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Hm.
            assert (Hxa_eq : x = a). { exact (ni_inj H x a Hx Ha Hm). }
            exfalso. apply Hxa_f. exact Hxa_eq.
          - reflexivity. }
        assert (Hnx_mb : Nat.eqb (ni_map H x) mb = false).
        { unfold mb.
          destruct (Nat.eqb (ni_map H x) (ni_map H b)) eqn:Hm.
          - exfalso.
            apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Hm.
            assert (Hxb_eq : x = b). { exact (ni_inj H x b Hx Hb Hm). }
            exfalso. apply Hxb_f. exact Hxb_eq.
          - reflexivity. }
        assert (HrXe : rwXe (ni_map H x, p) = (ni_map H x, p)).
        { unfold rwXe, rewire_endpoint.
          rewrite Hnx_ma, Hnx_mb. simpl. reflexivity. }
        assert (Hep : H_ep (x, p) = (ni_map H x, p)).
        { unfold H_ep. simpl. reflexivity. }
        rewrite Hep, HrYe, HrXe.
        f_equal.
        exact (rs_map_surv x Hlx).
  Qed.

  (* An endpoint map commutes with [mk_link]: applying [img] to the two ends
     of a canonical link and re-canonicalizing is the same as canonicalizing
     the image of the two ends. *)
  Local Lemma mk_link_img (img : port_ref -> port_ref) (p q : port_ref) :
    mk_link (img (fst (mk_link p q))) (img (snd (mk_link p q))) = mk_link (img p) (img q).
  Proof.
    destruct (PortRefOrder.leb p q) eqn:Hleb.
    - rewrite (mk_link_leb_true p q Hleb). simpl. reflexivity.
    - rewrite (mk_link_leb_false p q Hleb). simpl.
      rewrite (mk_link_comm (img p) (img q)). reflexivity.
  Qed.

  (* The link-level crux: a kept link of [Y], rewired by the splice at [a, b],
     canonicalized, and renamed by [rs_map], equals the same link renamed by
     the iso, canonicalized, and rewired by the splice at [ma, mb]. Both sides
     are canonical links, so the statement is orientation-insensitive. Follows
     from the endpoint crux on both ends and [mk_link_img]. *)
  Local Lemma rs_crux_link (l : port_ref * port_ref) (Hl : In l kept_Y) :
    mk_link (fst (G_link (crwYl l))) (snd (G_link (crwYl l))) = crwXl (H_link l).
  Proof.
    set (e1 := fst l).
    set (e2 := snd l).
    unfold G_link, crwYl, crwXl, rwYl, rwXl, H_link, rewire_link, rwYe, rwXe, H_ep.
    change (mk_link ((rs_map (fst (fst (mk_link (rwYe e1) (rwYe e2)))),
                      snd (fst (mk_link (rwYe e1) (rwYe e2)))))
         ((rs_map (fst (snd (mk_link (rwYe e1) (rwYe e2)))),
           snd (snd (mk_link (rwYe e1) (rwYe e2)))))
         = mk_link (rwXe (fst (mk_link (H_ep e1) (H_ep e2))))
                  (rwXe (snd (mk_link (H_ep e1) (H_ep e2))))).
    (* LHS: [rs_map] on the agent parts of the two rewired ends. *)
    assert (HL : mk_link ((rs_map (fst (fst (mk_link (rwYe e1) (rwYe e2)))),
                           snd (fst (mk_link (rwYe e1) (rwYe e2)))))
                 ((rs_map (fst (snd (mk_link (rwYe e1) (rwYe e2)))),
                   snd (snd (mk_link (rwYe e1) (rwYe e2)))))
            = mk_link (rs_map (fst (rwYe e1)), snd (rwYe e1))
                     (rs_map (fst (rwYe e2)), snd (rwYe e2))).
    { exact (mk_link_img (fun e : port_ref => (rs_map (fst e), snd e))
               (rwYe e1) (rwYe e2)). }
    rewrite HL.
    assert (He1 : link_end l e1). { left. reflexivity. }
    assert (He2 : link_end l e2). { right. reflexivity. }
    rewrite (rs_crux_ep l Hl e1 He1), (rs_crux_ep l Hl e2 He2).
    (* RHS: [rwXe] on the two iso-renamed ends. *)
    assert (HR : mk_link (rwXe (fst (mk_link (H_ep e1) (H_ep e2))))
                 (rwXe (snd (mk_link (H_ep e1) (H_ep e2))))
            = mk_link (rwXe (H_ep e1)) (rwXe (H_ep e2))).
    { exact (mk_link_img rwXe (H_ep e1) (H_ep e2)). }
    rewrite HR.
    reflexivity.
  Qed.

  (* Pointwise-equal functions induce equal maps (link version). *)
  Local Lemma rs_map_ptw_link (f g : port_ref * port_ref -> port_ref * port_ref) (l : list (port_ref * port_ref)) :
    (forall x, In x l -> f x = g x) -> map f l = map g l.
  Proof.
    induction l as [|h t IH]; intros Hpt; simpl.
    - reflexivity.
    - assert (Hh : f h = g h). { exact (Hpt h (in_eq h t)). }
      rewrite Hh.
      assert (Ht : forall x, In x t -> f x = g x).
      { intros x Hx. exact (Hpt x (in_cons h x t Hx)). }
      rewrite (IH Ht). reflexivity.
  Qed.

  (* The freshened link block of [rsY], under [G_link] re-canonicalized, is
     carried positionally to that of [rsX] (by [rs_map_fresh] on each
     endpoint; [mk_link_comm] absorbs the canonical orientation). *)
  Local Lemma mapG_link_fresh_eq :
    map (fun l => mk_link (fst (G_link l)) (snd (G_link l))) fresh_Y = fresh_X.
  Proof.
    unfold fresh_Y, fresh_X, G_link, freshen_pr.
    rewrite map_map.
    apply (rs_map_ptw_link
           (fun l : port_ref * port_ref =>
              mk_link (fst (G_link (mk_link (freshen_pr A Y (fst l)) (freshen_pr A Y (snd l)))))
                      (snd (G_link (mk_link (freshen_pr A Y (fst l)) (freshen_pr A Y (snd l))))))
           (fun l : port_ref * port_ref =>
              mk_link (freshen_pr A X (fst l)) (freshen_pr A X (snd l)))
           (nt_links (ru_rhs r))).
    intros l Hl.
    destruct l as [[x1 u1] [x2 u2]].
    change (mk_link (fst (G_link (mk_link (fresh_id A Y x1, u1) (fresh_id A Y x2, u2))))
                (snd (G_link (mk_link (fresh_id A Y x1, u1) (fresh_id A Y x2, u2))))
       = mk_link (fresh_id A X x1, u1) (fresh_id A X x2, u2)).
    unfold G_link.
    destruct (PortRefOrder.leb (fresh_id A Y x1, u1) (fresh_id A Y x2, u2)) eqn:Hleb.
    - rewrite (mk_link_leb_true (fresh_id A Y x1, u1) (fresh_id A Y x2, u2) Hleb). simpl.
      rewrite (rs_map_fresh x1), (rs_map_fresh x2).
      simpl.
      reflexivity.
    - rewrite (mk_link_leb_false (fresh_id A Y x1, u1) (fresh_id A Y x2, u2) Hleb). simpl.
      rewrite (rs_map_fresh x1), (rs_map_fresh x2).
      simpl.
      rewrite (mk_link_comm (fresh_id A X x1, u1) (fresh_id A X x2, u2)).
      reflexivity.
  Qed.

  (* [Gcl] is [G_link] re-canonicalized: the [ni_links] map function of the
     witnessing iso (the [rs_map]-renamed link, in canonical orientation). *)
  Local Definition Gcl (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (G_link l)) (snd (G_link l)).

  (* The agent-renaming part of [G_link], on endpoints. *)
  Local Definition img_rs (e : port_ref) : port_ref := (rs_map (fst e), snd e).

  Local Lemma Gcl_def (l : port_ref * port_ref) :
    Gcl l = mk_link (img_rs (fst l)) (img_rs (snd l)).
  Proof.
    unfold Gcl, G_link, img_rs.
    simpl.
    reflexivity.
  Qed.

  (* [existsb = true] (resp. [false]) is characterized by the existence
     (resp. absence) of a witness; the [true] direction is the global
     [existsb_true]. *)
  Local Lemma existsb_true_conv (P : port_ref * port_ref -> bool) (l : list (port_ref * port_ref)) :
    (exists x, In x l /\ P x = true) -> existsb P l = true.
  Proof.
    induction l as [|h t IH]; intros He.
    - destruct He as [x [Hx Hpx]]. inversion Hx.
    - simpl.
      destruct He as [x [Hx Hpx]].
      destruct Hx as [Hx | Hx]; [subst x | ].
      + destruct (P h) eqn:Hp.
        * reflexivity.
        * discriminate Hpx.
      + destruct (P h) eqn:Hp.
        * simpl. reflexivity.
        * simpl. apply IH. exists x. split; [exact Hx | exact Hpx].
  Qed.

  Local Lemma existsb_false (P : port_ref * port_ref -> bool) (l : list (port_ref * port_ref)) :
    existsb P l = false -> forall x, In x l -> P x = false.
  Proof.
    induction l as [|h t IH]; simpl; intros Hf.
    - intros x Hx. inversion Hx.
    - destruct (P h) eqn:Hp.
      + simpl in Hf. discriminate Hf.
      + intros x Hx.
        destruct Hx as [Hx | Hx]; [subst h | ].
        * exact Hp.
        * exact (IH Hf x Hx).
  Qed.

  (* [port_ref_pair_eqb] reflects equality. *)
  Local Lemma port_ref_pair_eqb_true (x y : port_ref * port_ref) :
    port_ref_pair_eqb x y = true -> x = y.
  Proof.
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
  Qed.

  Local Lemma port_ref_pair_eqb_refl (x : port_ref * port_ref) :
    port_ref_pair_eqb x x = true.
  Proof.
    unfold port_ref_pair_eqb, port_ref_eqb.
    destruct x as [[x1 u1] [x2 u2]].
    simpl.
    assert (H1 : Nat.eqb x1 x1 = true). { apply (proj2 (Nat.eqb_eq x1 x1)). reflexivity. }
    assert (H2 : Nat.eqb u1 u1 = true). { apply (proj2 (Nat.eqb_eq u1 u1)). reflexivity. }
    assert (H3 : Nat.eqb x2 x2 = true). { apply (proj2 (Nat.eqb_eq x2 x2)). reflexivity. }
    assert (H4 : Nat.eqb u2 u2 = true). { apply (proj2 (Nat.eqb_eq u2 u2)). reflexivity. }
    rewrite H1, H2, H3, H4.
    simpl.
    reflexivity.
  Qed.

  (* Deduplication keeps a representative of every element present. *)
  Local Lemma remove_dup_links_In (x : port_ref * port_ref) (L : list (port_ref * port_ref)) :
    In x L -> exists y, In y (remove_dup_links L) /\ port_ref_pair_eqb x y = true.
  Proof.
    induction L as [|h t IH]; intros HIn.
    - inversion HIn.
    - set (E := existsb (fun y => port_ref_pair_eqb h y) (remove_dup_links t)).
      change (exists y, In y (if E then remove_dup_links t else h :: remove_dup_links t)
                   /\ port_ref_pair_eqb x y = true).
      destruct E eqn:HE.
      + (* [h] is a duplicate in [remove_dup_links t] *)
        change (exists y, In y (remove_dup_links t) /\ port_ref_pair_eqb x y = true).
        destruct HIn as [Hx | Hx].
        * subst x.
          apply (existsb_true (fun y => port_ref_pair_eqb h y) (remove_dup_links t)) in HE.
          exact HE.
        * apply IH in Hx.
          exact Hx.
      + (* [h] is kept *)
        change (exists y, In y (h :: remove_dup_links t) /\ port_ref_pair_eqb x y = true).
        destruct HIn as [Hx | Hx].
        * subst h.
          exists x.
          split; [exact (or_introl eq_refl) | exact (port_ref_pair_eqb_refl x)].
        * apply IH in Hx.
          destruct Hx as [y [Hy Hyeq]].
          exists y.
          split; [right; exact Hy | exact Hyeq].
  Qed.

  (* [is_wire_bound_pos] is natural w.r.t. the iso. *)
  Local Lemma is_wire_bound_pos_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    is_wire_bound_pos A Ar a b r e = is_wire_bound_pos A Ar ma mb r (H_ep e).
  Proof.
    unfold is_wire_bound_pos.
    rewrite (bound_pos_iso e He).
    reflexivity.
  Qed.

  (* The wire-boundary test on a link is invariant under canonical orientation. *)
  Local Lemma iwbp_mk_link (a1 a2 : nat) (e1 e2 : port_ref) :
    is_wire_bound_pos A Ar a1 a2 r (fst (mk_link e1 e2)) || is_wire_bound_pos A Ar a1 a2 r (snd (mk_link e1 e2))
    = is_wire_bound_pos A Ar a1 a2 r e1 || is_wire_bound_pos A Ar a1 a2 r e2.
  Proof.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - rewrite (mk_link_leb_true e1 e2 Hleb). simpl. reflexivity.
    - rewrite (mk_link_leb_false e1 e2 Hleb). simpl.
      rewrite orb_comm. reflexivity.
  Qed.

  (* The wire-boundary incidence test is preserved by the iso renaming. *)
  Local Lemma link_incident_wire_bound_iso (l : port_ref * port_ref) (Hl : In l (nt_links Y)) :
    link_incident_wire_bound A Ar a b r l = link_incident_wire_bound A Ar ma mb r (H_link l).
  Proof.
    destruct l as [[x1 u1] [x2 u2]].
    unfold link_incident_wire_bound, H_link, ma, mb.
    simpl.
    rewrite (iwbp_mk_link (ni_map H a) (ni_map H b) (ni_map H x1, u1) (ni_map H x2, u2)).
    assert (Hx1 : has_agent A Y x1).
    { exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    assert (Hx2 : has_agent A Y x2).
    { exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    rewrite (is_wire_bound_pos_iso (x1, u1) Hx1), (is_wire_bound_pos_iso (x2, u2) Hx2).
    reflexivity.
  Qed.

  (* A resolved endpoint of [Y] is an agent of [Y] at or below [M]. *)
  Local Lemma resolve_Some_has_agent (n : nat) (bd e : port_ref)
            (Hres : resolve_wire_endpoint A Ar Y a b r n bd = Some e) :
    has_agent A Y (fst e).
  Proof.
    apply (resolve_wire_endpoint_Some_in_N A Ar Y a b r n bd e) in Hres.
    destruct Hres as [li [Hli Hle]].
    destruct li as [[x1 u1] [x2 u2]].
    destruct Hle as [Hle1 | Hle2].
    - rewrite <- Hle1. simpl.
      exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hli)).
    - rewrite <- Hle2. simpl.
      exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hli)).
  Qed.

  Local Lemma resolve_Some_le_M (n : nat) (bd e : port_ref)
            (Hres : resolve_wire_endpoint A Ar Y a b r n bd = Some e) :
    fst e <= M.
  Proof.
    exact (agent_id_le_max_agent_id A Y (fst e) (resolve_Some_has_agent n bd e Hres)).
  Qed.

  (* [In x (match o with None => nil | Some l => l :: nil end)] pins [o] to
     [Some l] with [x = l]. *)
  Local Lemma In_single (o : option (port_ref * port_ref)) (x : port_ref * port_ref) :
    In x (match o with None => nil | Some l => l :: nil end) -> exists l, o = Some l /\ x = l.
  Proof.
    destruct o as [l|].
    - intros HIn.
      exists l.
      split; [reflexivity | ].
      apply in_inv in HIn.
      destruct HIn as [Hx | Hx].
      + exact (eq_sym Hx).
      + inversion Hx.
    - intros HIn. inversion HIn.
  Qed.

  (* The per-connection wire block is carried by [Gcl]: the materialized link
     of [c] in [Y], renamed and re-canonicalized, is the materialized link of
     [c] in [X] (resolution is natural w.r.t. the iso, and the resolved
     endpoints sit at or below [M], where [rs_map] agrees with [ni_map H]). *)
  Local Lemma wire_phi_map (c : connection A) :
    map Gcl (match wire_link A Ar Y a b r c with
             | None => nil
             | Some l => l :: nil end)
    = match wire_link A Ar X ma mb r c with
      | None => nil
      | Some l => l :: nil end.
  Proof.
    destruct (wire_positions A c) as [ij|] eqn:Hwp.
    - destruct ij as [i j].
      set (aa := Ar (fst (ru_lhs r))).
      set (ab := Ar (snd (ru_lhs r))).
      set (bi := bound_port_of_pos aa ab a b i).
      set (bj := bound_port_of_pos aa ab a b j).
      set (max_steps := aa + ab).
      destruct (resolve_wire_endpoint A Ar Y a b r max_steps bi) as [qi|] eqn:Hqi.
      + destruct (resolve_wire_endpoint A Ar Y a b r max_steps bj) as [qj|] eqn:Hqj.
        ++ (* Both resolved: [wire_link Y c = Some (mk_link qi qj)] and
              [wire_link X c = Some (mk_link (H_ep qi) (H_ep qj))] *)
           assert (HwlY : wire_link A Ar Y a b r c = Some (mk_link qi qj)).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint A Ar Y a b r max_steps bi,
                      resolve_wire_endpoint A Ar Y a b r max_steps bj with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = Some (mk_link qi qj)).
             rewrite Hqi, Hqj.
             simpl.
             reflexivity. }
           assert (Hbi : H_ep bi = bound_port_of_pos aa ab ma mb i).
           { exact (bound_port_iso i). }
           assert (Hbj : H_ep bj = bound_port_of_pos aa ab ma mb j).
           { exact (bound_port_iso j). }
           assert (HqiX : resolve_wire_endpoint A Ar X ma mb r max_steps (H_ep bi) = Some (H_ep qi)).
           { rewrite <- (resolve_wire_endpoint_iso max_steps bi (bound_port_agent i)).
             rewrite Hqi.
             unfold H_ep_opt. simpl.
             reflexivity. }
           assert (HqjX : resolve_wire_endpoint A Ar X ma mb r max_steps (H_ep bj) = Some (H_ep qj)).
           { rewrite <- (resolve_wire_endpoint_iso max_steps bj (bound_port_agent j)).
             rewrite Hqj.
             unfold H_ep_opt. simpl.
             reflexivity. }
           assert (HwlX : wire_link A Ar X ma mb r c = Some (mk_link (H_ep qi) (H_ep qj))).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                      resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = Some (mk_link (H_ep qi) (H_ep qj))).
             rewrite <- Hbi, <- Hbj.
             rewrite HqiX, HqjX.
             simpl.
             reflexivity. }
           rewrite HwlY, HwlX.
           simpl.
           f_equal.
           rewrite Gcl_def.
           rewrite (mk_link_img img_rs qi qj).
           assert (HqiM : fst qi <= M).
           { exact (resolve_Some_le_M max_steps bi qi Hqi). }
           assert (HqjM : fst qj <= M).
           { exact (resolve_Some_le_M max_steps bj qj Hqj). }
           unfold img_rs, H_ep.
           rewrite (rs_map_surv (fst qi) HqiM), (rs_map_surv (fst qj) HqjM).
           reflexivity.
        ++ (* [qj] is [None]: both sides are [nil] *)
           assert (HwlY : wire_link A Ar Y a b r c = None).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint A Ar Y a b r max_steps bi,
                      resolve_wire_endpoint A Ar Y a b r max_steps bj with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = None).
             rewrite Hqi, Hqj.
             simpl.
             reflexivity. }
           assert (Hbi : H_ep bi = bound_port_of_pos aa ab ma mb i).
           { exact (bound_port_iso i). }
           assert (Hbj : H_ep bj = bound_port_of_pos aa ab ma mb j).
           { exact (bound_port_iso j). }
           assert (HqiX : resolve_wire_endpoint A Ar X ma mb r max_steps (H_ep bi) = Some (H_ep qi)).
           { rewrite <- (resolve_wire_endpoint_iso max_steps bi (bound_port_agent i)).
             rewrite Hqi.
             unfold H_ep_opt. simpl.
             reflexivity. }
           assert (HqjX : resolve_wire_endpoint A Ar X ma mb r max_steps (H_ep bj) = None).
           { rewrite <- (resolve_wire_endpoint_iso max_steps bj (bound_port_agent j)).
             rewrite Hqj.
             unfold H_ep_opt. simpl.
             reflexivity. }
           assert (HwlX : wire_link A Ar X ma mb r c = None).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                      resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = None).
             rewrite <- Hbi, <- Hbj.
             rewrite HqiX, HqjX.
             simpl.
             reflexivity. }
           rewrite HwlY, HwlX.
           simpl.
           reflexivity.
      + (* [qi] is [None]: both sides are [nil] *)
        assert (HwlY : wire_link A Ar Y a b r c = None).
        { unfold wire_link.
          rewrite Hwp.
          simpl.
          change (match resolve_wire_endpoint A Ar Y a b r max_steps bi,
                   resolve_wire_endpoint A Ar Y a b r max_steps bj with
                  | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                  | _, _ => None
                  end = None).
          rewrite Hqi.
          simpl.
          reflexivity. }
        assert (Hbi : H_ep bi = bound_port_of_pos aa ab ma mb i).
        { exact (bound_port_iso i). }
        assert (HqiX : resolve_wire_endpoint A Ar X ma mb r max_steps (H_ep bi) = None).
        { rewrite <- (resolve_wire_endpoint_iso max_steps bi (bound_port_agent i)).
          rewrite Hqi.
          unfold H_ep_opt. simpl.
          reflexivity. }
        assert (HwlX : wire_link A Ar X ma mb r c = None).
        { unfold wire_link.
          rewrite Hwp.
          simpl.
          change (match resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                   resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                  | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                  | _, _ => None
                  end = None).
          rewrite <- Hbi.
          rewrite HqiX.
          simpl.
          reflexivity. }
        rewrite HwlY, HwlX.
        simpl.
        reflexivity.
    - (* [wire_positions c = None]: both sides are [nil] *)
      assert (HwlY : wire_link A Ar Y a b r c = None).
      { unfold wire_link.
        rewrite Hwp.
        simpl.
        reflexivity. }
      assert (HwlX : wire_link A Ar X ma mb r c = None).
      { unfold wire_link.
        rewrite Hwp.
        simpl.
        reflexivity. }
      rewrite HwlY, HwlX.
      simpl.
      reflexivity.
  Qed.

  (* Deduplication commutes with an injective map, up to permutation: the
     deduplicated image is a permutation of the image of the deduplicated
     list. *)
  Local Lemma remove_dup_links_map_perm (F : port_ref * port_ref -> port_ref * port_ref)
            (L : list (port_ref * port_ref))
            (Hinje : forall x y, In x L -> In y L -> F x = F y -> x = y) :
    Permutation (map F (remove_dup_links L)) (remove_dup_links (map F L)).
  Proof.
    induction L as [|h t IH]; simpl.
    - apply Permutation_refl.
    - set (E := existsb (fun y => port_ref_pair_eqb h y) (remove_dup_links t)).
      change (Permutation (map F (if E then remove_dup_links t else h :: remove_dup_links t))
                     (remove_dup_links (map F (h :: t)))).
      destruct E eqn:HE.
      + (* [h] is a duplicate in [remove_dup_links t]: so is [F h] in
            [remove_dup_links (map F t)]. *)
        simpl.
        assert (Hdup : existsb (fun y => port_ref_pair_eqb (F h) y) (remove_dup_links (map F t)) = true).
        { apply (existsb_true (fun y => port_ref_pair_eqb h y) (remove_dup_links t)) in HE.
          destruct HE as [y [Hy Hyh]].
          apply (port_ref_pair_eqb_true h y) in Hyh. subst y.
          apply (In_remove_dup_links h t) in Hy.
          assert (HIn : In (F h) (map F t)).
          { apply (In_map F t h). exact Hy. }
          apply (remove_dup_links_In (F h) (map F t)) in HIn.
          destruct HIn as [y' [Hy' Hy'eq]].
          apply (existsb_true_conv (fun y => port_ref_pair_eqb (F h) y) (remove_dup_links (map F t))).
          exists y'.
          split; [exact Hy' | exact Hy'eq]. }
        rewrite Hdup.
        simpl.
        exact (IH (fun x y Hx Hy HF => Hinje x y (or_intror Hx) (or_intror Hy) HF)).
      + (* [h] is kept: [F h] is not a duplicate in [remove_dup_links (map F t)]
            (any collision would, by injectivity, put [h] in [t], contradicting
            [HE]). *)
        simpl.
        assert (Hnodup : existsb (fun y => port_ref_pair_eqb (F h) y) (remove_dup_links (map F t)) = false).
        { destruct (existsb (fun y => port_ref_pair_eqb (F h) y) (remove_dup_links (map F t))) eqn:Hsb.
          + (* [F h] is a duplicate in [remove_dup_links (map F t)]: any such
                collision would, by injectivity, put [h] in [t], contradicting
                [HE]. *)
            rename Hsb into Ht.
            apply (existsb_true (fun y => port_ref_pair_eqb (F h) y) (remove_dup_links (map F t))) in Ht.
            destruct Ht as [y [Hy Hy'eq]].
            apply (port_ref_pair_eqb_true (F h) y) in Hy'eq. subst y.
            apply (In_remove_dup_links (F h) (map F t)) in Hy.
            apply (In_map_inv F t (F h)) in Hy.
            destruct Hy as [z [Hz HzF]].
            apply (Hinje z h (or_intror Hz) (or_introl eq_refl)) in HzF.
            subst z.
            apply (remove_dup_links_In h t) in Hz.
            destruct Hz as [yd [Hyd Hydeq]].
            apply (port_ref_pair_eqb_true h yd) in Hydeq. subst yd.
            pose proof (existsb_false (fun y => port_ref_pair_eqb h y) (remove_dup_links t) HE h Hyd) as Hf.
            simpl in Hf.
            rewrite (port_ref_pair_eqb_refl h) in Hf.
            discriminate Hf.
          + (* [F h] is not a duplicate. *)
            reflexivity. }
        rewrite Hnodup.
        simpl.
        apply Permutation_cons.
        * reflexivity.
        * exact (IH (fun x y Hx Hy HF => Hinje x y (or_intror Hx) (or_intror Hy) HF)).
  Qed.

  (* The wire block of [rsY], under [Gcl], is a permutation of the wire block
     of [rsX]: the per-connection blocks correspond positionally
     ([wire_phi_map]), and [Gcl] is injective on the wire links of [Y] (their
     endpoints are agents of [Y] at or below [M], where [rs_map] agrees with
     the injective [ni_map H]). *)
  Local Lemma wire_block_iso :
    Permutation (map Gcl (wire_links A Ar Y a b r)) (wire_links A Ar X ma mb r).
  Proof.
    unfold wire_links.
    set (phiY := fun c : connection A =>
      match wire_link A Ar Y a b r c with
      | None => nil
      | Some l => l :: nil end).
    set (phiX := fun c : connection A =>
      match wire_link A Ar X ma mb r c with
      | None => nil
      | Some l => l :: nil end).
    change (Permutation (map Gcl (remove_dup_links (flat_map phiY (ru_conn r))))
                   (remove_dup_links (flat_map phiX (ru_conn r)))).
    assert (Hfm : map Gcl (flat_map phiY (ru_conn r)) = flat_map phiX (ru_conn r)).
    { induction (ru_conn r) as [|c cs IH].
      - reflexivity.
      - simpl.
        rewrite (map_app Gcl (phiY c) (flat_map phiY cs)).
        change (map Gcl (phiY c) ++ map Gcl (flat_map phiY cs) = phiX c ++ flat_map phiX cs)
               with (map Gcl (match wire_link A Ar Y a b r c with
                             | None => nil
                             | Some l => l :: nil end)
                    ++ map Gcl (flat_map phiY cs)
                    = phiX c ++ flat_map phiX cs).
        rewrite (wire_phi_map c).
        rewrite IH.
        reflexivity. }
    assert (Hinje : forall x y, In x (flat_map phiY (ru_conn r)) -> In y (flat_map phiY (ru_conn r)) -> Gcl x = Gcl y -> x = y).
    { intros x y Hx Hy HG.
      apply (proj1 (in_flat_map phiY (ru_conn r) x)) in Hx.
      destruct Hx as [cx [Hcx Hx']].
      apply (proj1 (in_flat_map phiY (ru_conn r) y)) in Hy.
      destruct Hy as [cy [Hcy Hy']].
      (* [x] and [y] are materialized wire links of [Y]. *)
      apply (In_single (wire_link A Ar Y a b r cx) x) in Hx'.
      destruct Hx' as [lx [Hlxc Hxl]].
      subst x.
      apply (In_single (wire_link A Ar Y a b r cy) y) in Hy'.
      destruct Hy' as [ly [Hlyc Hyl]].
      subst y.
      set (aa := Ar (fst (ru_lhs r))).
      set (ab := Ar (snd (ru_lhs r))).
      set (ms := aa + ab).
      pose proof (wire_link_Some_char A Ar Y a b r cx lx Hlxc) as Hwcx.
      destruct Hwcx as [i1 [j1 [qi1 [qj1 [Hwp1 [Hfe1a [Hfe1b [Hlmk1 [Hnbqi1 Hnbqj1]]]]]]]]].
      subst lx.
      pose proof (wire_link_Some_char A Ar Y a b r cy ly Hlyc) as Hwcy.
      destruct Hwcy as [i2 [j2 [qi2 [qj2 [Hwp2 [Hfe2a [Hfe2b [Hlmk2 [Hnbqi2 Hnbqj2]]]]]]]]].
      subst ly.
      (* [Gcl (mk_link qi1 qj1) = Gcl (mk_link qi2 qj2)]. *)
      assert (H1 : Gcl (mk_link qi1 qj1) = mk_link (img_rs qi1) (img_rs qj1)).
      { rewrite Gcl_def. exact (mk_link_img img_rs qi1 qj1). }
      assert (H2 : Gcl (mk_link qi2 qj2) = mk_link (img_rs qi2) (img_rs qj2)).
      { rewrite Gcl_def. exact (mk_link_img img_rs qi2 qj2). }
      rewrite H1, H2 in HG.
      apply (mk_link_eq_cases (img_rs qi1) (img_rs qj1) (img_rs qi2) (img_rs qj2)) in HG.
      destruct HG as [HG1 | HG1].
      - (* [img_rs qi1 = img_rs qi2 /\ img_rs qj1 = img_rs qj2] *)
        destruct HG1 as [Hq1 Hq2].
        assert (Hqi1M : fst qi1 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i1) qi1 Hfe1a). }
        assert (Hqj1M : fst qj1 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j1) qj1 Hfe1b). }
        assert (Hqi2M : fst qi2 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i2) qi2 Hfe2a). }
        assert (Hqj2M : fst qj2 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j2) qj2 Hfe2b). }
        unfold img_rs in Hq1, Hq2.
        injection Hq1 as Hq1a Hq1p.
        injection Hq2 as Hq2a Hq2p.
        assert (Hq1a' : ni_map H (fst qi1) = ni_map H (fst qi2)).
        { rewrite (rs_map_surv (fst qi1) Hqi1M), (rs_map_surv (fst qi2) Hqi2M) in Hq1a.
          exact Hq1a. }
        assert (Hq2a' : ni_map H (fst qj1) = ni_map H (fst qj2)).
        { rewrite (rs_map_surv (fst qj1) Hqj1M), (rs_map_surv (fst qj2) Hqj2M) in Hq2a.
          exact Hq2a. }
        assert (Hq12 : qi1 = qi2).
        { destruct qi1 as [a1 b1]. destruct qi2 as [a2 b2].
          f_equal.
          - exact (ni_inj H a1 a2
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b i1) (a1, b1) Hfe1a)
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b i2) (a2, b2) Hfe2a)
                    Hq1a').
          - exact Hq1p. }
        assert (Hj12 : qj1 = qj2).
        { destruct qj1 as [c1 d1]. destruct qj2 as [c2 d2].
          f_equal.
          - exact (ni_inj H c1 c2
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b j1) (c1, d1) Hfe1b)
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b j2) (c2, d2) Hfe2b)
                    Hq2a').
          - exact Hq2p. }
        rewrite Hq12, Hj12.
        reflexivity.
      - (* Swapped: [img_rs qi1 = img_rs qj2 /\ img_rs qj1 = img_rs qi2] *)
        destruct HG1 as [Hq1 Hq2].
        assert (Hqi1M : fst qi1 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i1) qi1 Hfe1a). }
        assert (Hqj2M : fst qj2 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j2) qj2 Hfe2b). }
        assert (Hqj1M : fst qj1 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j1) qj1 Hfe1b). }
        assert (Hqi2M : fst qi2 <= M).
        { exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i2) qi2 Hfe2a). }
        unfold img_rs in Hq1, Hq2.
        injection Hq1 as Hq1a Hq1p.
        injection Hq2 as Hq2a Hq2p.
        assert (Hq1a' : ni_map H (fst qi1) = ni_map H (fst qj2)).
        { rewrite (rs_map_surv (fst qi1) Hqi1M), (rs_map_surv (fst qj2) Hqj2M) in Hq1a.
          exact Hq1a. }
        assert (Hq2a' : ni_map H (fst qj1) = ni_map H (fst qi2)).
        { rewrite (rs_map_surv (fst qj1) Hqj1M), (rs_map_surv (fst qi2) Hqi2M) in Hq2a.
          exact Hq2a. }
        assert (Hq12 : qi1 = qj2).
        { destruct qi1 as [a1 b1]. destruct qj2 as [a2 b2].
          f_equal.
          - exact (ni_inj H a1 a2
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b i1) (a1, b1) Hfe1a)
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b j2) (a2, b2) Hfe2b)
                    Hq1a').
          - exact Hq1p. }
        assert (Hj12 : qj1 = qi2).
        { destruct qj1 as [c1 d1]. destruct qi2 as [c2 d2].
          f_equal.
          - exact (ni_inj H c1 c2
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b j1) (c1, d1) Hfe1b)
                    (resolve_Some_has_agent ms (bound_port_of_pos aa ab a b i2) (c2, d2) Hfe2a)
                    Hq2a').
          - exact Hq2p. }
        rewrite Hq12, Hj12.
        exact (eq_sym (mk_link_comm qi2 qj2)). }
    rewrite <- (f_equal remove_dup_links Hfm).
    apply (remove_dup_links_map_perm Gcl (flat_map phiY (ru_conn r)) Hinje).
  Qed.

  (* The [ni_links] field: the links of [rsY], renamed by [rs_map] and
     re-canonicalized ([Gcl]), are a permutation of the links of [rsX]. Both
     split into a kept block (transporting [ni_links H] through the rewiring),
     a shared freshened block ([mapG_link_fresh_eq]) and a wire block
     ([wire_block_iso]). *)
  Local Lemma rs_ni_links :
    Permutation (map Gcl (nt_links rsY)) (nt_links rsX).
  Proof.
    rewrite rsY_links_decomp, rsX_links_decomp.
    rewrite !map_app.
    rewrite map_map.
    assert (Hfresh : map Gcl fresh_Y = fresh_X).
    { exact mapG_link_fresh_eq. }
    rewrite Hfresh.
    (* Goal: Permutation (map (Gcl ∘ crwYl) kept_Y ++ fresh_X ++ map Gcl (wire_links Y))
                  (map crwXl kept_X ++ fresh_X ++ wire_links X). *)
    apply Permutation_app.
    - (* Kept block: [Gcl ∘ crwYl = crwXl ∘ H_link] on kept links. *)
      assert (Hpt : map (fun l => Gcl (crwYl l)) kept_Y = map (fun l => crwXl (H_link l)) kept_Y).
      { apply (rs_map_ptw_link (fun l => Gcl (crwYl l)) (fun l => crwXl (H_link l)) kept_Y).
        intros l Hl.
        exact (rs_crux_link l Hl). }
      rewrite Hpt.
      rewrite <- map_map.
      (* The kept block of [X] is the image, under [H_link], of the kept block
         of [Y] (the main--main and wire-boundary tests are preserved). *)
      assert (Hmf : map H_link kept_Y = filter (fun l : port_ref * port_ref =>
                negb (is_main_main_link ma mb l)
                && negb (link_incident_wire_bound A Ar ma mb r l)) (map H_link (nt_links Y))).
      { unfold kept_Y.
        apply (map_filter_commute H_link
               (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
                        && negb (link_incident_wire_bound A Ar a b r l))
               (fun l : port_ref * port_ref => negb (is_main_main_link ma mb l)
                        && negb (link_incident_wire_bound A Ar ma mb r l))
               (nt_links Y)).
        intros l Hl.
        f_equal.
        + rewrite (mm_pres l Hl).
          reflexivity.
        + rewrite (link_incident_wire_bound_iso l Hl).
          reflexivity. }
      assert (Hperm_kept : Permutation (map H_link kept_Y) kept_X).
      { rewrite Hmf.
        apply (perm_filter (fun l : port_ref * port_ref =>
                 negb (is_main_main_link ma mb l)
                 && negb (link_incident_wire_bound A Ar ma mb r l))
                (map H_link (nt_links Y)) (nt_links X) (ni_links H)). }
      exact (Permutation_map crwXl (map H_link kept_Y) kept_X Hperm_kept).
    - (* Fresh + wire blocks. *)
      apply Permutation_app.
      + apply Permutation_refl.
      + exact wire_block_iso.
  Qed.

  (**************************************************************************)
  (** ** The main result: splicing commutes with the iso renaming. *)

  (** Splicing [Y] at [a, b] is isomorphic to splicing [X] at the images of
      [a, b] under the iso [H : net_iso Y X]. The witnessing renaming is
      [rs_map]: the iso map on the surviving agents (ids [<= M]) and the
      [shift] to the freshened RHS block (ids [> M]). This is the
      single-splice analogue of the two-splice commutation
      ([step_commuting]). *)
  Theorem raw_splice_iso_compat :
    net_iso A Ar rsY rsX.
  Proof.
    refine (@mkNetIso A Ar rsY rsX rs_map rs_ni_agents rs_ni_inj rs_ni_links).
  Qed.

  End RawSpliceIso.

(**************************************************************************)
(** ** Step/iso compatibility and star-iso transitivity *)

(** The remaining confluence support lemmas that build on
    [raw_splice_iso_compat]: the source-iso compatibility of [step] and the
    transitivity of [step_star_iso]. *)

(** [step] is compatible with isomorphism of the source: if [N1] steps to
    [M] and [N2] is isomorphic to [N1], then [N2] steps to the same [M]
    (the fired pair is carried across the iso, and the two raw splices are
    isomorphic, so the step on [N2] lands on [M] itself). Source-iso analogue
    of [step_iso_compat_r]. *)
Lemma step_iso_compat_l (A : Type) (S : System A) (N1 N2 M : Net A)
      (Hiso : net_iso A (sys_arity S) N1 N2)
      (H : step A S N1 M) :
  step A S N2 M.
Proof.
  set (Ar := sys_arity S).
  destruct H as [N1 M a1 b1 α β r Hwf Hap Hla Hlb Hr Hlhs Hiso0].
  set (a2 := ni_map Hiso a1).
  set (b2 := ni_map Hiso b1).
  assert (Haa : has_agent A N1 a1).
  { exact (proj1 (proj2 Hap)). }
  assert (Hba : has_agent A N1 b1).
  { exact (proj1 (proj2 (proj2 Hap))). }
  assert (Hhelper : net_iso A Ar (raw_splice A Ar N1 a1 b1 r)
                            (raw_splice A Ar N2 a2 b2 r)).
  { exact (raw_splice_iso_compat A Ar N1 N2 Hiso a1 b1 r Haa Hba Hwf). }
  assert (Hrhs : well_formed A Ar (ru_rhs r)).
  { exact (sys_valid_wf A S α β r Hr). }
  assert (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn A S α β r Hr). }
  assert (Hsp : well_formed A Ar (raw_splice A Ar N1 a1 b1 r)).
  { exact (raw_splice_wf A Ar N1 a1 b1 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn). }
  refine (step_intro A S N2 M a2 b2 α β r _ _ _ _ Hr Hlhs _).
  - (* well_formed N2: carried from N1 across the iso. *)
    exact (net_iso_pres_wf A Ar N1 N2 Hiso Hwf).
  - (* the fired pair is carried across the iso. *)
    exact (net_iso_pres_active_pair A Ar N1 N2 Hiso a1 b1 Hap).
  - (* label of a2 in N2 equals label of a1 in N1 = Some α. *)
    rewrite <- Hla.
    exact (net_iso_label A Ar N1 N2 Hiso Hwf a1 Haa).
  - (* label of b2 in N2 equals label of b1 in N1 = Some β. *)
    rewrite <- Hlb.
    exact (net_iso_label A Ar N1 N2 Hiso Hwf b1 Hba).
  - (* raw_splice N2 a2 b2 r ~ M: reverse the splice iso, then the step iso. *)
    exact (net_iso_transitive A Ar (raw_splice A Ar N2 a2 b2 r)
                             (raw_splice A Ar N1 a1 b1 r) M
           (net_iso_symmetric A Ar (raw_splice A Ar N1 a1 b1 r)
                               (raw_splice A Ar N2 a2 b2 r) Hhelper Hsp)
           Hiso0).
Qed.

(* Auxiliary: a star sequence starting from [N2], viewed from an
   isomorphic source [M1] (~ [N2]), reaches [M2] up to renaming.
   The base case (empty star) witnesses [M1] itself with the iso;
   the cons case transfers the first step to [M1] via
   [step_iso_compat_l] and witnesses [M2] with a reflexive iso.
   [well_formed M1] is needed to flip the source iso in the cons case. *)
Lemma step_star_iso_tail (A : Type) (S : System A) (M1 N2 M2 : Net A)
      (HwfM1 : well_formed A (sys_arity S) M1)
      (Hiso : net_iso A (sys_arity S) M1 N2)
      (Hstar : step_star A S N2 M2) :
  step_star_iso A S M1 M2.
Proof.
  set (Ar := sys_arity S).
  destruct Hstar as [N2 | N2 N' M2 Hstep Hstar'].
  - (* base: M2 = N2; witness M1 with the reflexive star and the iso. *)
    refine (existT _ M1 _).
    constructor.
    + exact (step_star_refl A S M1).
    + exact Hiso.
  - (* cons: M1 ~ N2, N2 -> N', N' ->* M2. Transfer the step to M1. *)
    assert (Hsym : net_iso A Ar N2 M1).
    { exact (net_iso_symmetric A Ar M1 N2 Hiso HwfM1). }
    assert (Hstep' : step A S M1 N').
    { exact (step_iso_compat_l A S N2 M1 N' Hsym Hstep). }
    assert (HwfN' : well_formed A Ar N').
    { exact (step_pres_wf A S M1 N' Hstep'). }
    refine (existT _ M2 _).
    constructor.
    + exact (step_star_cons A S M1 N' M2 Hstep' Hstar').
    + exact (net_iso_reflexive A Ar M2 (step_star_pres_wf A S N' M2 Hstar' HwfN')).
Qed.

(** [step_star_iso] is transitive: if [N2] is reachable from [N1] up to
    renaming and [N3] is reachable from [N2] up to renaming, then [N3] is
    reachable from [N1] up to renaming. The source must be well-formed so the
    intermediate witness is, for flipping the source iso in the cons case. *)
Lemma step_star_iso_trans (A : Type) (S : System A) (N1 N2 N3 : Net A)
      (Hwf : well_formed A (sys_arity S) N1)
      (H1 : step_star_iso A S N1 N2)
      (H2 : step_star_iso A S N2 N3) :
  step_star_iso A S N1 N3.
Proof.
  set (Ar := sys_arity S).
  destruct H1 as [M1 [Hstar1 Hiso1]].
  destruct H2 as [M2 [Hstar2 Hiso2]].
  assert (HwfM1 : well_formed A Ar M1).
  { exact (step_star_pres_wf A S N1 M1 Hstar1 Hwf). }
  destruct (step_star_iso_tail A S M1 N2 M2 HwfM1 Hiso1 Hstar2) as [M' [Hstar' Hiso']].
  refine (existT _ M' _).
  constructor.
  - exact (step_star_trans A S N1 M1 M' Hstar1 Hstar').
  - exact (net_iso_transitive A Ar M' M2 N3 Hiso' Hiso2).
Qed.

(**************************************************************************)
(** ** Confluence (in progress — S4) *)

(** The confluence development — the one-step diamond ([step_commuting]) and
    its consequences ([diamond], [confluence], [nf_unique]) together with their
    support lemmas ([step_iso_compat_l], [raw_splice_pres_label],
    [raw_splice_pres_agent], [active_pairs_trichotomy], [step_star_pres_wf],
    [star_iso_source], [step_star_iso_trans], [atmost1_to_star_iso],
    [star_to_star_iso], [iso_to_star_iso], [step_star_peak],
    [star_from_nf_is_refl]) — is being re-established in S4 on the fixed
    model. The model defect that previously made the one-step commutation
    FALSE — per-connection wire materialization did not resolve the wire graph
    transitively, so the two double-splices could have different link counts
    and were not isomorphic — was fixed in S3: wire materialization now
    resolves the wire graph transitively (connected components across both
    rules' connections) via [resolve_wire_endpoint] in [wire_link], so the
    one-step commutation now holds. See the "S3 block" in
    tasks/detailed_plan.md for the verified counterexample and the resolved
    decision (option (a): fix the model, implemented in S3). *)
