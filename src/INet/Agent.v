(**
 * Agent — interaction systems: arities and rule tables.
 *
 * Defines the [Rule] and [System] records. An interaction system is an arity
 * function on agent labels together with a validated rule table: at most one
 * rule per unordered agent pair, each rule well-formed and carrying the
 * correct interface. The [sys_valid_*] lemmas expose the individual
 * validation conjuncts for use in [Rewrite].
 *
 * This module sits in the middle of the [INet] stack in the
 * {@ docs/design.md} layout: it depends on [Net] and is depended on by
 * [Rewrite].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Net.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arity-sum condition in [sys_valid] below. Opening [nat_scope] afterwards
   restores [+] to [Nat.add] (later-opened scopes win), while [/\] remains
   available from [type_scope]. The product type [*] in [ru_lhs] is
   unaffected: it appears in a type position, where it is interpreted as
   [prod] regardless of the open scopes. *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Endpoints and connections — the unified RHS interface *)

(** An [endpoint] is one side of a rule-interface connection. It is either a
    **boundary position** — a position in the ordered boundary of the LHS
    active pair (see the boundary convention in [Rewrite]) — or a **RHS-agent
    port** — a free port of the rule's RHS net.

    A rule's interface is a list of [connection]s, each pairing two
    [endpoint]s. The two endpoint kinds give the two ways a boundary position
    is discharged when the rule fires:
    * [EpBound i, EpAgent p] — a **hand-off**: boundary position [i] is handed
      to RHS-agent port [p] (the classic interface edge);
    * [EpBound i, EpBound j] — a **wire**: boundary positions [i] and [j] are
      joined (a RHS wire, realized as an ordinary link in the result net).

    An [EpAgent]–[EpAgent] connection is forbidden: a connection always has at
    least one boundary endpoint (see [conn_valid]). *)
Inductive endpoint (A : Type) :=
| EpBound : nat -> endpoint A
| EpAgent : port_ref -> endpoint A.

(** A [connection] pairs two [endpoint]s: one edge of the rule's interface.
    The explicit [: Type] annotation forces the infix [*] to parse as the
    product type [prod] (an open [nat_scope] would otherwise resolve it to
    [Nat.mul] in this term position). *)
Definition connection (A : Type) : Type := endpoint A * endpoint A.

(* [A] is recoverable from an [endpoint] (through the [EpAgent] case) and a
   [connection], so make it implicit in the constructors and the type. *)
Arguments EpBound {A} _.
Arguments EpAgent {A} _.

(**************************************************************************)
(** ** Rules *)

(** A rule of an interaction system: the raw data of one rewrite.
    * [ru_lhs] — the two agent labels that interact;
    * [ru_rhs] — the replacement net fragment;
    * [ru_conn] — the rule's **unified interface**: the list of [connection]s
      pairing the boundary positions of the LHS pair with the free ports of
      [ru_rhs] (hand-offs) or with each other (wires).

    The record carries no proofs: the invariants that make a rule meaningful
    (well-formedness of the RHS, validity of the interface, the rule being for
    its pair) are validated by the enclosing [System]. *)
Record Rule (A : Type) := mkRule {
  ru_lhs  : A * A;
  ru_rhs  : Net A;
  ru_conn : list (connection A)
}.

(* [A] is recoverable from a [Rule] (through [ru_rhs]), so make it implicit
   in the projections and the constructor: [ru_lhs r], [ru_rhs r],
   [ru_conn r], and [mkRule lhs rhs conn] read naturally. *)
Arguments ru_lhs {A} _.
Arguments ru_rhs {A} _.
Arguments ru_conn {A} _.
Arguments mkRule {A} _ _ _.

(**************************************************************************)
(** ** Interface validity: [conn_valid] *)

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

(** The flattened list of all [EpBound] endpoints in [conn], in connection
    order (a wire contributes its two boundary positions, a hand-off its one). *)
Definition bound_flat (A : Type) (conn : list (connection A)) : list nat :=
  flat_map (bound_seg A) conn.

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

(** The flattened list of all [EpAgent] endpoints in [conn], in connection
    order (a hand-off contributes its one RHS port). *)
Definition agent_flat (A : Type) (conn : list (connection A)) : list port_ref :=
  flat_map (agent_ports_of A) conn.

(** [conn_valid A Ar lhs rhs conn] holds when the connection list [conn] is a
    valid **unified interface** for the rule with LHS [lhs] and RHS [rhs]:
    1. **Boundary coverage** — the flattened [EpBound] endpoints are a
       permutation of [seq 0 (Ar (fst lhs) + Ar (snd lhs))]: every boundary
       position exactly once;
    2. **Agent coverage** — the flattened [EpAgent] endpoints are a
       permutation of [interface A Ar rhs]: every RHS free port exactly once;
    3. **Irreflexive** — no connection pairs an endpoint with itself
       ([e1 <> e2]);
    4. **Has a boundary** — every connection has at least one [EpBound]
       endpoint (forbidding an [EpAgent]–[EpAgent] connection).

    Conditions (1) and (2) already force each endpoint (of either kind) to
    occur in exactly one connection; (3) and (4) are the per-connection local
    properties, stated separately so the splice can use them directly. A
    connection is a **wire** iff both endpoints are [EpBound]; a **hand-off**
    iff one is [EpBound] and the other [EpAgent]. *)
Definition conn_valid (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
       (conn : list (connection A)) : Prop :=
  Permutation (bound_flat A conn) (seq 0 (Ar (fst lhs) + Ar (snd lhs)))
  /\ Permutation (agent_flat A conn) (interface A Ar rhs)
  /\ (forall c, In c conn -> match c with (e1, e2) => e1 <> e2 end)
  /\ (forall c, In c conn ->
        match c with
        | (EpBound _, _) => True
        | (_, EpBound _) => True
        | _ => False
        end).

(**************************************************************************)
(** ** The [conn_valid] projections *)

(** Boundary coverage: the flattened [EpBound] endpoints are a permutation of
    the boundary positions [0 .. Ar (fst lhs) + Ar (snd lhs) - 1]. *)
Lemma conn_valid_bound (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn) :
  Permutation (bound_flat A conn) (seq 0 (Ar (fst lhs) + Ar (snd lhs))).
Proof.
  destruct H as [Hb _]. exact Hb.
Qed.

(** Agent coverage: the flattened [EpAgent] endpoints are a permutation of the
    RHS free ports. *)
Lemma conn_valid_agent (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn) :
  Permutation (agent_flat A conn) (interface A Ar rhs).
Proof.
  destruct H as [_ [Ha _]]. exact Ha.
Qed.

(** Irreflexive: no connection pairs an endpoint with itself. *)
Lemma conn_valid_irreflexive (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn) :
  forall c, In c conn -> match c with (e1, e2) => e1 <> e2 end.
Proof.
  destruct H as [_ [_ [Hi _]]]. exact Hi.
Qed.

(** Has a boundary: every connection has at least one [EpBound] endpoint. *)
Lemma conn_valid_has_bound (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn) :
  forall c, In c conn ->
    match c with
    | (EpBound _, _) => True
    | (_, EpBound _) => True
    | _ => False
    end.
Proof.
  destruct H as [_ [_ [_ Hhb]]]. exact Hhb.
Qed.

(** The flattened [EpBound] endpoints have no duplicates: each boundary
    position occurs in exactly one connection. *)
Lemma conn_valid_bound_nodup (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn) :
  NoDup (bound_flat A conn).
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  exact (Permutation_NoDup (Permutation_sym (conn_valid_bound A Ar lhs rhs conn H))
         (seq_NoDup n 0)).
Qed.

(** The flattened [EpAgent] endpoints have no duplicates: each RHS free port
    occurs in exactly one connection. *)
Lemma conn_valid_agent_nodup (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn)
      (Hwf : well_formed A Ar rhs) :
  NoDup (agent_flat A conn).
Proof.
  exact (Permutation_NoDup (Permutation_sym (conn_valid_agent A Ar lhs rhs conn H))
         (interface_nodup A Ar rhs Hwf)).
Qed.

(**************************************************************************)
(** ** Orientation symmetry of the interface (half-swap invariance) *)

(** The boundary half-swap: for a rule whose two LHS agents share arity [K],
    swapping the orientation ([a,b] -> [b,a]) exchanges the two halves of the
    boundary, sending position [i] to [half_swap K i]. An involution on
    [0 .. 2*K-1]. *)
Definition half_swap (K i : nat) : nat :=
  if Nat.ltb i K then K + i else i - K.

(** Reindex one endpoint's boundary position by the half-swap, leaving
    [EpAgent] ports untouched (port numbers are preserved). *)
Definition sigma_endpoint (A : Type) (K : nat) (e : endpoint A) : endpoint A :=
  match e with
  | EpBound i => EpBound (half_swap K i)
  | EpAgent p => EpAgent p
  end.

(** Reindex a connection's boundary positions by the half-swap. *)
Definition sigma_conn (A : Type) (K : nat) (c : connection A) : connection A :=
  let (e1, e2) := c in (sigma_endpoint A K e1, sigma_endpoint A K e2).

(** Canonical form of a connection: a wire's two boundary positions are
    ordered, and a hand-off is written [EpBound]-first. This quotients out the
    irrelevant endpoint order so that the half-swap symmetry below compares
    wirings, not their presentation. *)
Definition canon_conn (A : Type) (c : connection A) : connection A :=
  match c with
  | (EpBound i, EpBound j) =>
      if Nat.leb i j then (EpBound i, EpBound j) else (EpBound j, EpBound i)
  | (EpAgent p, EpBound i) => (EpBound i, EpAgent p)
  | _ => c
  end.

(** A rule's interface is [half-swap symmetric] when reindexing every
    connection's boundary positions by the half-swap (with [K] the common
    arity of the two LHS agents) leaves the interface unchanged up to
    permutation (modulo endpoint order). This is exactly the condition under
    which splicing the rule at ([a],[b]) and at ([b],[a]) yield isomorphic
    nets: the two wirings are the same interface viewed through half-swap-
    related indexings. *)
Definition conn_half_sym (A : Type) (Ar : A -> nat) (r : Rule A) : Prop :=
  let K := Ar (fst (ru_lhs r)) in
  Permutation (map (fun c => canon_conn A (sigma_conn A K c)) (ru_conn r))
              (map (canon_conn A) (ru_conn r)).

(**************************************************************************)
(** ** Systems *)

(** An interaction system: an arity function on agent labels
    together with a validated rule table.
    * [sys_arity] — the arity of each label (the number of its auxiliary
      ports);
    * [sys_rules] — the rule table: for each ordered pair of labels, the
      rule for that pair, or [None];
    * [sys_sym] — the table is symmetric in its arguments: at most one rule
      per unordered agent pair;
    * [sys_valid] — every rule in the table is valid for the pair it is
      looked up under: the RHS is well-formed under [sys_arity]; the
      declared interface ([ru_conn]) is a valid unified interface
      ([conn_valid] — it covers every boundary position and every RHS free
      port exactly once); and the rule's LHS is that pair, in either order;
     * [sys_half_sym] — every rule whose two LHS labels coincide has a
       half-swap-symmetric interface ([conn_half_sym]): its wiring of the RHS
       into the net is the same in either orientation, so firing it at
       ([a],[b]) and at ([b],[a]) yields isomorphic nets. This is the
       meta-level law that makes the swapped-orientation subcase of the
       diamond sound. *)
Record System (A : Type) := mkSystem {
  sys_arity : A -> nat;
  sys_rules : A -> A -> option (Rule A);
  sys_sym   : forall α β, sys_rules α β = sys_rules β α;
  sys_valid : forall α β (r : Rule A),
              sys_rules α β = Some r ->
                well_formed A sys_arity (ru_rhs r)
                /\ conn_valid A sys_arity (ru_lhs r) (ru_rhs r) (ru_conn r)
                /\ (ru_lhs r = (α, β) \/ ru_lhs r = (β, α));
  sys_half_sym : forall α β (r : Rule A),
                 sys_rules α β = Some r ->
                 fst (ru_lhs r) = snd (ru_lhs r) ->
                 conn_half_sym A sys_arity r
}.

(* [A] is recoverable from a [System], so make it implicit in the projections
   and the constructor: [sys_arity S], [sys_rules S α β], [sys_sym S α β],
   [sys_valid S α β r H], and [mkSystem arity rules sym valid] read
   naturally. *)
Arguments sys_arity {A} _.
Arguments sys_rules {A} _.
Arguments sys_sym {A} _.
Arguments sys_valid {A} _.
Arguments sys_half_sym {A} _.
Arguments mkSystem {A} _ _ _ _ _.

(**************************************************************************)
(** ** The validation conjuncts *)

(** The RHS of a rule in the table is well-formed under the system's arity. *)
Lemma sys_valid_wf (A : Type) (S : System A) (α β : A) (r : Rule A)
      (H : sys_rules S α β = Some r) :
  well_formed A (sys_arity S) (ru_rhs r).
Proof.
  destruct (sys_valid S α β r H) as [Hwf _].
  exact Hwf.
Qed.

(** The declared interface of a rule in the table is a valid unified
    interface: it covers every boundary position and every RHS free port
    exactly once. *)
Lemma sys_valid_conn (A : Type) (S : System A) (α β : A) (r : Rule A)
      (H : sys_rules S α β = Some r) :
  conn_valid A (sys_arity S) (ru_lhs r) (ru_rhs r) (ru_conn r).
Proof.
  destruct (sys_valid S α β r H) as [_ [Hconn _]].
  exact Hconn.
Qed.

(** A rule in the table is for the pair it is looked up under: its LHS is
    that pair, in either order. *)
Lemma sys_valid_lhs (A : Type) (S : System A) (α β : A) (r : Rule A)
      (H : sys_rules S α β = Some r) :
  ru_lhs r = (α, β) \/ ru_lhs r = (β, α).
Proof.
  destruct (sys_valid S α β r H) as [_ [_ Hlhs]].
  exact Hlhs.
Qed.
