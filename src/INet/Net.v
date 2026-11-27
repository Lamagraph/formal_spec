(**
 * Net — the interaction-net data model.
 *
 * Defines nets as graphs of agents joined by links: the [Net] record, the
 * [well_formed] predicate, free ports and the net interface, active pairs,
 * and [net_iso], the up-to-renaming isomorphism under which every reduction
 * result in this theory is stated.
 *
 * This module is the bottom of the [INet] stack in the {@ docs/design.md}
 * layout: it depends on nothing inside [INet] and is depended on by
 * [Agent] and [Rewrite].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Logic.Description.
Require Import Stdlib.Logic.ClassicalDescription.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Sorting.Mergesort.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.Sorting.Sorted.
Require Import Stdlib.Structures.Orders.

(* [Stdlib.Lists.List] transitively opens [nat_scope] (via [PeanoNat]), which
   would read the infix [*] as natural-number multiplication. Reopen
   [type_scope] so that [*] denotes the product type throughout this module. *)
Open Scope type_scope.

(**************************************************************************)
(** ** Port references *)

(** A port reference identifies one port of one agent: the pair of the
    agent's id and the port number. Port [0] is the agent's main port; ports
    [1..n] are its auxiliary ports, where [n] is the agent's arity. *)
Definition port_ref := nat * nat.

(** The agent id of a port reference. *)
Definition agent_of (pr : port_ref) : nat := fst pr.

(** The port number of a port reference. *)
Definition port_of (pr : port_ref) : nat := snd pr.

(**************************************************************************)
(** ** Nets *)

(** A net over the label type [A] (the signature [Σ]) is a graph of labelled
    agents joined by undirected links, together with a set of wires.
    * [nt_agents] stores the agents as a list of (id, label) pairs;
    * [nt_links] stores the links as a list of pairs of port references;
    * [nt_wires] stores the wires as a list of pairs of ids.

    A wire is a standalone edge whose two ends are not agent ports — a
    separate object, not a connection between agents. A wire's two ends are
    unordered and are stored canonically ([a < b]). A wire is a legal part of
    any net, not only a rule's right-hand side. The wire-matching and
    canonicality invariants, and the transitive reduction of wire-chains, are
    added in later increments.

    Agents and links are kept as separate data, faithful to the graph
    definition: no symmetry invariant is imposed on [nt_links] (a link may be
    stored in either orientation), and the invariants that make a net
    meaningful are captured by the [well_formed] predicate below. *)
Record Net (A : Type) := mkNet {
  nt_agents : list (nat * A);
  nt_links  : list (port_ref * port_ref);
  nt_wires  : list (nat * nat)
}.

(* The label type [A] is recoverable from the net, so make it implicit in the
   projections: [nt_agents N], [nt_links N] and [nt_wires N] read naturally. *)
Arguments nt_agents {A} _.
Arguments nt_links {A} _.
Arguments nt_wires {A} _.

(**************************************************************************)
(** ** Lookup helpers *)

(** [agent_label_lookup A a l] scans the agent list [l] for an entry whose id
    is [a] and returns its label, or [None] if no such entry exists. This is
    the list-level routine that [agent_label] delegates to. *)
Fixpoint agent_label_lookup (A : Type) (a : nat) (l : list (nat * A)) : option A :=
  match l with
  | nil => None
  | (id, lbl) :: rest => if Nat.eqb id a then Some lbl else agent_label_lookup A a rest
  end.

(** [agent_label A N a] is the label of agent [a] in [N], or [None] if [a] is
    not an agent of [N]. When [N] is well-formed ([wf_ids]), the label is
    well-defined: agent ids are unique, so [a] occurs at most once in
    [nt_agents N] and the result does not depend on which occurrence is found. *)
Definition agent_label (A : Type) (N : Net A) (a : nat) : option A :=
  agent_label_lookup A a (nt_agents N).

(** [has_agent A N a] holds when [a] is the id of an agent of [N]. *)
Definition has_agent (A : Type) (N : Net A) (a : nat) : Prop :=
  agent_label A N a <> None.

(** [is_wire_end A N a] holds when [a] is one of the two ends of some wire of
    [N]: there is an id [b] such that the wire [(a, b)] (in either orientation)
    is in [nt_wires N]. Wire-ends live in the same [nat] id-space as agent ids,
    so this is the wire-side counterpart of [has_agent]. *)
Definition is_wire_end (A : Type) (N : Net A) (a : nat) : Prop :=
  exists b, In (a, b) (nt_wires N) \/ In (b, a) (nt_wires N).

(** [is_id A N a] holds when [a] is an id of [N] — either an agent id
    ([has_agent]) or a wire-end ([is_wire_end]). A renaming of a net is a
    bijection on ALL of the net's ids (agents and wire-ends), not just the
    agent ids: wire-ends occupy the same [nat] id-space as agent ids, so the
    isomorphism map must be injective on, and invertible on, their union. This
    is why the [net_iso] machinery ([ni_inj], [net_iso_inv_map],
    [net_iso_inv_map_spec]) is stated for [is_id] rather than [has_agent]
    alone. *)
Definition is_id (A : Type) (N : Net A) (a : nat) : Prop :=
  has_agent A N a \/ is_wire_end A N a.

(** If [N] is wire-free, then [is_id] coincides with [has_agent]: there are no
    wire-ends, so an id of [N] is an id exactly when it is an agent. This is
    what lets the wire-free nets of [Rewrite] discharge the wire-end cases of
    [is_id] vacuously. *)
Lemma wire_free_is_id (A : Type) (N : Net A) (a : nat) (Hnil : nt_wires N = nil) :
  is_id A N a -> has_agent A N a.
Proof.
  intros H.
  unfold is_id in H.
  destruct H as [Ha|Hwe].
  - exact Ha.
  - unfold is_wire_end in Hwe.
    destruct Hwe as [b Hwe].
    destruct Hwe as [Hwe|Hwe].
    + rewrite Hnil in Hwe. simpl in Hwe. inversion Hwe.
    + rewrite Hnil in Hwe. simpl in Hwe. inversion Hwe.
Qed.

(** [has_link A N pr1 pr2] holds when the port references [pr1] and [pr2] are
    joined by a link of [N]. Links are undirected: the pair may appear in
    either orientation in [nt_links N]. *)
Definition has_link (A : Type) (N : Net A) (pr1 pr2 : port_ref) : Prop :=
  In (pr1, pr2) (nt_links N) \/ In (pr2, pr1) (nt_links N).

(** [link_end l pr] holds when [pr] is one of the two ends of the link [l]. *)
Definition link_end (l : port_ref * port_ref) (pr : port_ref) : Prop :=
  fst l = pr \/ snd l = pr.

(** [port_used A N pr] holds when [pr] is an end of some link of [N]. *)
Definition port_used (A : Type) (N : Net A) (pr : port_ref) : Prop :=
  exists l, In l (nt_links N) /\ link_end l pr.

(**************************************************************************)
(** ** Well-formedness *)

(** The flattened list of wire-ends of [N]: each wire [p] contributes its two
    ends [fst p] and [snd p]. Used by [wf_wires] (the wire-matching invariant). *)
Definition wire_ends (A : Type) (N : Net A) : list nat :=
  concat (map (fun p : nat * nat => fst p :: snd p :: nil) (nt_wires N)).

(** [well_formed A Ar N] is the well-formedness predicate for a net [N] of
    label type [A] under the arity function [Ar : A -> nat] (the arity of a
    label is the number of its auxiliary ports; the port-range check needs it,
    which is why [Ar] is a parameter).

    It is a record whose five fields are the five well-formedness conditions,
    each exposed as a named projection so that later modules can address them
    individually (this is the "projection lemma" for each condition — no
    separate lemma is needed, [wf_ids H], [wf_links H], [wf_ports H],
    [wf_ends H] and [wf_wires H] extract the corresponding conjunct from a
    proof [H]):
    * [wf_ids] — unique agent ids: no agent id appears more than once in the
      agent list. This makes the label of a present agent well-defined (the
      consequence [wf_ids_functional]: no id carries two labels) and is what
      lets [interface] enumerate the agents' ports without duplicates;
    * [wf_links] — valid links: every link joins two present agents, and each
      end's port number is in range for that agent's arity;
    * [wf_ports] — port-injectivity: no port is an end of two distinct links;
    * [wf_ends] — distinct link ends: the two ends of each link differ;
    * [wf_wires] — wire-matching: the wire-ends form a matching, i.e. no two
      wires share an end and no wire is a self-loop. Formally, the flattened
      list of wire-ends is [NoDup]. This is the wire analogue of [wf_ports]
      (port-injectivity) and [wf_ends] (distinct ends), applied to the
      standalone wire edges rather than to agent-port links. *)
Record well_formed (A : Type) (Ar : A -> nat) (N : Net A) : Prop := mkWellFormed {
  wf_ids : NoDup (map fst (nt_agents N));
  wf_links : forall a b p q,
    In ((a, p), (b, q)) (nt_links N)
    -> has_agent A N a
    /\ has_agent A N b
    /\ forall la lb,
         agent_label A N a = Some la -> agent_label A N b = Some lb
         -> p <= Ar la /\ q <= Ar lb;
  wf_ports : forall pr l1 l2,
    In l1 (nt_links N) -> In l2 (nt_links N) -> l1 <> l2
    -> ~(link_end l1 pr /\ link_end l2 pr);
  wf_ends : forall l, In l (nt_links N) -> fst l <> snd l;
  wf_wires : NoDup (wire_ends A N)
}.

(* The parameters [A], [Ar], [N] are recoverable from a [well_formed] proof,
   so make them implicit in the projections: [wf_ids H], [wf_links H],
   [wf_ports H], [wf_ends H] and [wf_wires H] read naturally. *)
Arguments wf_ids {A Ar N} _.
Arguments wf_links {A Ar N} _.
Arguments wf_ports {A Ar N} _.
Arguments wf_ends {A Ar N} _.
Arguments wf_wires {A Ar N} _.

(**************************************************************************)
(** ** Wires: canonical form *)

(** [wires_canonical A N] holds when every wire of [N] is stored in canonical
    order, i.e. its first end is strictly less than its second. This is a
    SEPARATE predicate from [well_formed] (which carries the wire-matching
    invariant [wf_wires]): canonicality is a representation choice, not a
    well-formedness condition. Keeping it separate is deliberate — baking it
    into [well_formed] would force [net_iso_pres_wf] to assume the isomorphism
    map is order-preserving on wire-ends (a fragile, non-general assumption).
    Kept apart, [ni_wires] can mirror [ni_links] (apply [ni_map] to both ends,
    no re-canonicalization). Every constructed net stores canonical wires by
    construction, so [wires_canonical] holds for all of them (trivially for a
    wire-free net). *)
Definition wires_canonical (A : Type) (N : Net A) : Prop :=
  forall a b, In (a, b) (nt_wires N) -> a < b.

(** [canon p] is the canonical ordering of the pair [p]: the smaller end first.
    [canon (a, b)] is [(a, b)] if [a < b] and [(b, a)] otherwise. It is the
    normalization used when constructing wires and by the transitive reduction
    (S3). *)
Definition canon (p : nat * nat) : nat * nat :=
  let (a, b) := p in (Nat.min a b, Nat.max a b).

(** [canon] is idempotent: canonicalizing an already-canonical pair is a no-op. *)
Lemma canon_idem (p : nat * nat) : canon (canon p) = canon p.
Proof.
  destruct p as [a b]. unfold canon. simpl.
  f_equal.
  - (* min (min a b) (max a b) = min a b, since min a b <= max a b. *)
    assert (H : Nat.min a b <= Nat.max a b). { lia. }
    apply Nat.min_l. exact H.
  - (* max (min a b) (max a b) = max a b, since min a b <= max a b. *)
    assert (H : Nat.min a b <= Nat.max a b). { lia. }
    apply Nat.max_r. exact H.
Qed.

(** [canon] is symmetric: swapping the pair before canonicalizing is a no-op. *)
Lemma canon_swap (a b : nat) : canon (a, b) = canon (b, a).
Proof.
  unfold canon. simpl.
  f_equal.
  - (* Nat.min a b = Nat.min b a *)
    destruct (Nat.leb a b) eqn:Hle.
    + (* a <= b: min a b = a = min b a. *)
      assert (H1 : a <= b). { apply Nat.leb_le. exact Hle. }
      rewrite (Nat.min_l a b H1), (Nat.min_r b a H1). reflexivity.
    + (* a > b: min a b = b = min b a. *)
      assert (H1 : b <= a).
      { assert (Hn : ~(a <= b)).
        { intro Ha. rewrite <- Nat.leb_le in Ha. rewrite Hle in Ha. discriminate Ha. }
        lia. }
      rewrite (Nat.min_r a b H1), (Nat.min_l b a H1). reflexivity.
  - (* Nat.max a b = Nat.max b a *)
    destruct (Nat.leb a b) eqn:Hle.
    + (* a <= b: max a b = b = max b a. *)
      assert (H1 : a <= b). { apply Nat.leb_le. exact Hle. }
      rewrite (Nat.max_r a b H1), (Nat.max_l b a H1). reflexivity.
    + (* a > b: max a b = a = max b a. *)
      assert (H1 : b <= a).
      { assert (Hn : ~(a <= b)).
        { intro Ha. rewrite <- Nat.leb_le in Ha. rewrite Hle in Ha. discriminate Ha. }
        lia. }
      rewrite (Nat.max_l a b H1), (Nat.max_r b a H1). reflexivity.
Qed.

(** The first end of [canon p] is at most the second: [canon] orders the pair
    so that the first component is the minimum. *)
Lemma canon_canonical (p : nat * nat) :
  let (a, b) := canon p in a <= b.
Proof.
  destruct p as [a b]. unfold canon. simpl. lia.
Qed.

(**************************************************************************)
(** ** Wires: transitive reduction *)

(** The reflexive-transitive closure of a binary relation [R]: [rtc R x y]
    holds when [y] is reachable from [x] by zero or more [R]-steps. This is the
    standard [rtc]; the [Coq.Logic.Rtc] module is not available in this build,
    so the inductive is defined here. *)
Inductive rtc {A : Type} (R : A -> A -> Prop) : A -> A -> Prop :=
| rtc_refl : forall x, rtc R x x
| rtc_step : forall x y, R x y -> rtc R x y
| rtc_trans : forall x y z, rtc R x y -> rtc R y z -> rtc R x z.

(** [nodup_nat l] is the standard-library [nodup] specialized to [nat]: a
    [NoDup] list of the distinct elements of [l] (each element appears once, in
    the order of its last occurrence). Used to enumerate the distinct wire-ends
    without duplicates. The standard [nodup_In] and [NoDup_nodup] lemmas apply
    to it (with [decA := Nat.eq_dec]). *)
Definition nodup_nat (l : list nat) : list nat :=
  nodup Nat.eq_dec l.

(** [classic_bool P] is the [bool] mirror of the proposition [P] (decided by
    classical logic). It exists so that the propositional connectivity test
    [wire_connected] can be used inside the [filter] of [wire_tr_reduct]. *)
Definition classic_bool (P : Prop) : bool :=
  match excluded_middle_informative P with
  | left _ => true
  | right _ => false
  end.

(** [classic_bool P = true] iff [P]. *)
Lemma classic_bool_spec (P : Prop) : classic_bool P = true <-> P.
Proof.
  unfold classic_bool.
  destruct (excluded_middle_informative P) as [Hp|Hnp].
  - (* left case: classic_bool P computes to true. *)
    simpl.
    split.
    + intro H. exact Hp.
    + intro Hpp. reflexivity.
  - (* right case: classic_bool P computes to false. *)
    simpl.
    split.
    + intro H. exfalso. discriminate H.
    + intro Hp. exfalso. apply Hnp. exact Hp.
Qed.

(** [wire_degree ws x] is the number of wires of [ws] that have [x] as an end:
    the degree of the vertex [x] in the wire graph. *)
Definition wire_degree (ws : list (nat * nat)) (x : nat) : nat :=
  length (filter (fun w => Nat.eqb (fst w) x || Nat.eqb (snd w) x) ws).

(** [wire_adjacent ws u v] holds when [u] and [v] are joined by a wire of [ws]
    (in either orientation): they are adjacent vertices of the wire graph. *)
Definition wire_adjacent (ws : list (nat * nat)) (u v : nat) : Prop :=
  exists w, In w ws /\ ((fst w = u /\ snd w = v) \/ (fst w = v /\ snd w = u)).

(** [wire_connected ws u v] holds when [u] and [v] are in the same wire-chain:
    the reflexive-transitive closure of [wire_adjacent ws]. Two vertices are
    [wire_connected] exactly when they lie in the same connected component of
    the wire graph. *)
Definition wire_connected (ws : list (nat * nat)) (u v : nat) : Prop :=
  rtc (wire_adjacent ws) u v.

(** [wire_tr_reduct ws] is the transitive reduction of the wire graph [ws]: it
    collapses each wire-chain (a connected component that is a path) into the
    single wire joining its two degree-1 endpoints. Concretely, over the set of
    distinct wire-ends, it emits the canonical pair [(u, v)] for each [u < v]
    such that both [u] and [v] have degree 1 and are [wire_connected]. Cycles
    and branches (components with no two degree-1 endpoints, or with more than
    two) contribute nothing.

    The result is a total function (defined for every [ws]). Its output is a
    matching — no shared end, no self-loop — whenever the input graph has
    maximum degree at most 2 ([wire_tr_reduct_wf]), and it is the identity, up
    to permutation and canonicalization, on an already-normalized matching
    ([wire_tr_reduct_idem]). This is the operation the B4 encoder will apply to
    the wires region. *)
Definition wire_tr_reduct (ws : list (nat * nat)) : list (nat * nat) :=
  let ends := concat (map (fun p => fst p :: snd p :: nil) ws) in
  let distinct_ends := nodup_nat ends in
  flat_map (fun u =>
    map (fun v => (u, v))
      (filter (fun v =>
        (Nat.ltb u v)
        && (Nat.eqb (wire_degree ws u) 1)
        && (Nat.eqb (wire_degree ws v) 1)
        && (classic_bool (wire_connected ws u v)))
        distinct_ends))
    distinct_ends.

(** Every wire emitted by [wire_tr_reduct] is canonical: its first end is
    strictly less than its second. This holds by construction, since a pair
    [(u, v)] is emitted only when [u < v]. *)
Lemma wire_tr_reduct_canonical (ws : list (nat * nat)) (a b : nat) :
  In (a, b) (wire_tr_reduct ws) -> a < b.
Proof.
  intros H.
  unfold wire_tr_reduct in H.
  simpl in H.
  apply in_flat_map in H as [u [Hu Hv]].
  apply in_map_iff in Hv as [v [Hvpe Hvf]].
  injection Hvpe as Ha Hb. subst a b.
  apply filter_In in Hvf as [Hvend Hpred].
  destruct (Nat.ltb u v) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. exact Hlt.
  - exfalso.
    cbn in Hpred.
    discriminate Hpred.
Qed.

(** [path_steps ws ps] holds when consecutive vertices of [ps] are joined by a
    wire of [ws]: [ps] is a walk in the wire graph. *)
Fixpoint path_steps (ws : list (nat * nat)) (ps : list nat) {struct ps} : Prop :=
  match ps with
  | nil => True
  | x :: l =>
    match l with
    | nil => True
    | y :: _ => wire_adjacent ws x y /\ path_steps ws l
    end
  end.

(** [find_first l P] is the first element of [l] satisfying [P], if any. *)
Fixpoint find_first (l : list nat) (P : nat -> bool) : option nat :=
  match l with
  | nil => None
  | x :: rest => if P x then Some x else find_first rest P
  end.

(** If [find_first l P = Some x], then [x] is in [l] and satisfies [P]. *)
Lemma find_first_Some (l : list nat) (P : nat -> bool) (x : nat) :
  find_first l P = Some x -> In x l /\ P x = true.
Proof.
  induction l as [|y rest IH]; simpl.
  - intro H. inversion H.
  - destruct (P y) eqn:Hy.
    + intro H.
      assert (Hyx : y = x) by (injection H as Heq; exact Heq).
      split.
      * rewrite <- Hyx. left. reflexivity.
      * rewrite <- Hyx. exact Hy.
    + intro H. apply IH in H. destruct H as [Hin Hpp].
      split; [ right | exact Hpp ]. exact Hin.
Qed.

(** [next_ws ws prev cur] is the neighbour of [cur] (joined by a wire of [ws])
    that is neither [prev] nor [cur] itself, if there is one: the next vertex
    when walking away from [prev] through [cur]. Excluding [cur] means the walk
    never steps onto itself (even across a self-loop), so it is a genuine path.
    Under a maximum degree of 2 there is at most one such neighbour, so the
    value is independent of the search order. *)
Definition next_ws (ws : list (nat * nat)) (prev cur : nat) : option nat :=
  let ends := nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws)) in
  find_first ends (fun x =>
    classic_bool (wire_adjacent ws cur x)
    && negb (Nat.eqb x prev)
    && negb (Nat.eqb x cur)).

(** If [next_ws ws prev cur = Some nxt], then [nxt] is a neighbour of [cur]
    distinct from both [prev] and [cur]. *)
Lemma next_ws_adjacent (ws : list (nat * nat)) (prev cur nxt : nat) :
  next_ws ws prev cur = Some nxt ->
    wire_adjacent ws cur nxt /\ nxt <> prev /\ nxt <> cur.
Proof.
  intros H.
  unfold next_ws in H.
  simpl in H.
  apply find_first_Some in H as [Hn Hpred].
  cbn in Hpred.
  apply andb_true_iff in Hpred as [Hfirst Hneqcur].
  apply andb_true_iff in Hfirst as [Hconn Hneqprev].
  split; [ | split ].
  - apply (proj1 (classic_bool_spec (wire_adjacent ws cur nxt))) in Hconn. exact Hconn.
  - intro Hx. subst nxt.
    assert (Ht : Nat.eqb prev prev = true). { apply (Nat.eqb_eq prev prev). reflexivity. }
    rewrite Ht in Hneqprev. simpl in Hneqprev. discriminate Hneqprev.
  - intro Hx. subst nxt.
    assert (Ht : Nat.eqb cur cur = true). { apply (Nat.eqb_eq cur cur). reflexivity. }
    rewrite Ht in Hneqcur. simpl in Hneqcur. discriminate Hneqcur.
Qed.

(** If [next_ws ws prev cur = Some nxt], then [nxt] is one of the wire-ends:
    the search is over the (distinct) wire-ends, so whatever it returns lies
    among them. *)
Lemma next_ws_in_ends (ws : list (nat * nat)) (prev cur nxt : nat) :
  next_ws ws prev cur = Some nxt ->
  In nxt (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
Proof.
  intros H.
  unfold next_ws in H.
  simpl in H.
  apply find_first_Some in H as [Hn _].
  exact Hn.
Qed.

(** [walk ws budget prev cur] is the list of vertices visited by walking away
    from [prev] through [cur], taking at most [budget] steps: at each step the
    walk moves to the forward neighbour (if any) and stops when there is none
    (a leaf) or the budget is exhausted. The walk always begins at [cur]. *)
Fixpoint walk (ws : list (nat * nat)) (budget : nat) (prev cur : nat) : list nat :=
  match budget with
  | 0 => cur :: nil
  | S b =>
    match (next_ws ws prev cur) with
    | None => cur :: nil
    | Some nxt => cur :: walk ws b cur nxt
    end
  end.

(** The walk always begins at [cur]: [walk ws budget prev cur = cur :: tl ...]. *)
Lemma walk_hd (ws : list (nat * nat)) (budget : nat) (prev cur : nat) :
  walk ws budget prev cur = cur :: tl (walk ws budget prev cur).
Proof.
  induction budget as [|b]; simpl.
  - reflexivity.
  - destruct (next_ws ws prev cur) as [nxt|]; simpl; reflexivity.
Qed.

(** The walk is a valid walk: consecutive vertices are joined by a wire. *)
Lemma walk_steps (ws : list (nat * nat)) (budget : nat) :
  forall prev cur, path_steps ws (walk ws budget prev cur).
Proof.
  induction budget as [|b IH]; intros prev cur.
  - apply I.
  - destruct (next_ws ws prev cur) as [nxt|] eqn:Hnxt.
    + simpl.
      rewrite Hnxt.
      simpl.
      rewrite (walk_hd ws b cur nxt).
      change (wire_adjacent ws cur nxt /\ path_steps ws (nxt :: tl (walk ws b cur nxt))).
      split.
      * exact (proj1 (next_ws_adjacent ws prev cur nxt Hnxt)).
      * rewrite <- (walk_hd ws b cur nxt). exact (IH cur nxt).
    + simpl.
      rewrite Hnxt.
      simpl.
      apply I.
Qed.

(** The number of distinct wire-ends of [ws]: an upper bound on the number of
    vertices the walk can visit, used as the walk's budget. *)
Definition num_distinct_ends (ws : list (nat * nat)) : nat :=
  length (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).

(** A list that contains three distinct elements has length at least 3. *)
Lemma three_In_length3 {A} (L : list A) (a b c : A) :
  In a L -> In b L -> In c L ->
  a <> b -> a <> c -> b <> c ->
  length L >= 3.
Proof.
  intros Ha Hb Hc Hab Hac Hbc.
  assert (Hnd : NoDup (a :: b :: c :: nil)).
  { constructor.
    - intro H.
      destruct H as [Heq | Hrest].
      + apply Hab. symmetry. exact Heq.
      + destruct Hrest as [Heq | Hnil].
        * apply Hac. symmetry. exact Heq.
        * inversion Hnil.
    - constructor.
      + intro H.
        destruct H as [Heq | Hnil].
        * apply Hbc. symmetry. exact Heq.
        * inversion Hnil.
      + constructor.
        * intro H. inversion H.
        * apply NoDup_nil. }
  assert (Hin : incl (a :: b :: c :: nil) L).
  { intros x Hx.
    destruct Hx as [Hx | Hx].
    - subst x. exact Ha.
    - destruct Hx as [Hx | Hx].
      + subst x. exact Hb.
      + destruct Hx as [Hx | Hx].
        * subst x. exact Hc.
        * inversion Hx. }
  assert (Hle : length (a :: b :: c :: nil) <= length L).
  { apply (NoDup_incl_length Hnd Hin). }
  simpl in Hle. exact Hle.
Qed.

(** A list that contains two distinct elements has length at least 2. *)
Lemma two_In_length2 {A} (L : list A) (a b : A) :
  In a L -> In b L -> a <> b -> length L >= 2.
Proof.
  intros Ha Hb Hab.
  assert (Hnd : NoDup (a :: b :: nil)).
  { constructor.
    - intro H.
      destruct H as [Heq | Hnil].
      + apply Hab. symmetry. exact Heq.
      + inversion Hnil.
    - constructor.
      + intro H. inversion H.
      + apply NoDup_nil. }
  assert (Hin : incl (a :: b :: nil) L).
  { intros x Hx.
    destruct Hx as [Hx | Hx].
    - subst x. exact Ha.
    - destruct Hx as [Hx | Hx].
      + subst x. exact Hb.
      + inversion Hx. }
  assert (Hle : length (a :: b :: nil) <= length L).
  { apply (NoDup_incl_length Hnd Hin). }
  simpl in Hle. exact Hle.
Qed.

(** Two wires that are both incident to [cur] and are equal have the same
    other endpoint. Used to show that distinct neighbours force distinct
    wires. *)
Lemma same_wire_same_other (w1 w2 : nat * nat) (cur y1 y2 : nat) :
  (fst w1 = cur /\ snd w1 = y1) \/ (fst w1 = y1 /\ snd w1 = cur) ->
  (fst w2 = cur /\ snd w2 = y2) \/ (fst w2 = y2 /\ snd w2 = cur) ->
  w1 = w2 -> y1 = y2.
Proof.
  intros H1 H2 Heq.
  pose proof (f_equal fst Heq) as Hf.
  pose proof (f_equal snd Heq) as Hs.
  (* Hf : fst w1 = fst w2; Hs : snd w1 = snd w2. *)
  destruct H1 as [H1ab | H1cd].
  - (* H1ab : fst w1 = cur /\ snd w1 = y1 *)
    destruct H1ab as [H1a H1b].
    destruct H2 as [H2ab | H2cd].
    + (* fst w2 = cur, snd w2 = y2: y1 = snd w1 = snd w2 = y2. *)
      destruct H2ab as [H2a H2b].
      exact (eq_trans (eq_sym H1b) (eq_trans Hs H2b)).
    + (* fst w2 = y2, snd w2 = cur: y1 = snd w1 = snd w2 = cur = fst w1 = fst w2 = y2. *)
      destruct H2cd as [H2c H2d].
      exact (eq_trans (eq_trans (eq_sym H1b) (eq_trans Hs H2d))
                     (eq_trans (eq_trans (eq_sym H1a) Hf) H2c)).
  - (* H1cd : fst w1 = y1 /\ snd w1 = cur *)
    destruct H1cd as [H1c H1d].
    destruct H2 as [H2ab | H2cd].
    + (* fst w2 = cur, snd w2 = y2: y1 = fst w1 = fst w2 = cur = snd w1 = snd w2 = y2. *)
      destruct H2ab as [H2a H2b].
      exact (eq_trans (eq_trans (eq_sym H1c) (eq_trans Hf H2a))
                     (eq_trans (eq_sym H1d) (eq_trans Hs H2b))).
    + (* fst w2 = y2, snd w2 = cur: y1 = fst w1 = fst w2 = y2. *)
      destruct H2cd as [H2c H2d].
      exact (eq_trans (eq_sym H1c) (eq_trans Hf H2c)).
Qed.

(** If [cur] is adjacent to three pairwise-distinct vertices, then at least
    three distinct wires are incident to [cur], so its degree is at least 3.
    (A self-loop among the three still counts as its own wire.) *)
Lemma three_adjacent_degree3 (ws : list (nat * nat)) (cur y1 y2 y3 : nat) :
  wire_adjacent ws cur y1 ->
  wire_adjacent ws cur y2 ->
  wire_adjacent ws cur y3 ->
  y1 <> y2 -> y1 <> y3 -> y2 <> y3 ->
  wire_degree ws cur >= 3.
Proof.
  intros H1 H2 H3 H12 H13 H23.
  destruct H1 as [w1 [Hw1in Hw1eq]].
  destruct H2 as [w2 [Hw2in Hw2eq]].
  destruct H3 as [w3 [Hw3in Hw3eq]].
  assert (Hw12 : w1 <> w2).
  { intro Heq. apply H12. apply (same_wire_same_other w1 w2 cur y1 y2 Hw1eq Hw2eq Heq). }
  assert (Hw13 : w1 <> w3).
  { intro Heq. apply H13. apply (same_wire_same_other w1 w3 cur y1 y3 Hw1eq Hw3eq Heq). }
  assert (Hw23 : w2 <> w3).
  { intro Heq. apply H23. apply (same_wire_same_other w2 w3 cur y2 y3 Hw2eq Hw3eq Heq). }
  set (P := fun w => Nat.eqb (fst w) cur || Nat.eqb (snd w) cur).
  change (length (filter P ws) >= 3).
  pose proof (three_In_length3 (filter P ws) w1 w2 w3) as Hlen.
  apply Hlen.
  - apply (proj2 (filter_In P w1 ws)). split; [exact Hw1in | ].
    apply (proj2 (orb_true_iff (Nat.eqb (fst w1) cur) (Nat.eqb (snd w1) cur))).
    destruct Hw1eq as [Hw1eq1 | Hw1eq2].
    + left. apply (Nat.eqb_eq (fst w1) cur).
      destruct Hw1eq1 as [H1a H1b]. exact H1a.
    + right. apply (Nat.eqb_eq (snd w1) cur).
      destruct Hw1eq2 as [H1c H1d]. exact H1d.
  - apply (proj2 (filter_In P w2 ws)). split; [exact Hw2in | ].
    apply (proj2 (orb_true_iff (Nat.eqb (fst w2) cur) (Nat.eqb (snd w2) cur))).
    destruct Hw2eq as [Hw2eq1 | Hw2eq2].
    + left. apply (Nat.eqb_eq (fst w2) cur).
      destruct Hw2eq1 as [H2a H2b]. exact H2a.
    + right. apply (Nat.eqb_eq (snd w2) cur).
      destruct Hw2eq2 as [H2c H2d]. exact H2d.
  - apply (proj2 (filter_In P w3 ws)). split; [exact Hw3in | ].
    apply (proj2 (orb_true_iff (Nat.eqb (fst w3) cur) (Nat.eqb (snd w3) cur))).
    destruct Hw3eq as [Hw3eq1 | Hw3eq2].
    + left. apply (Nat.eqb_eq (fst w3) cur).
      destruct Hw3eq1 as [H3a H3b]. exact H3a.
    + right. apply (Nat.eqb_eq (snd w3) cur).
      destruct Hw3eq2 as [H3c H3d]. exact H3d.
  - exact Hw12.
  - exact Hw13.
  - exact Hw23.
Qed.

(** If [cur] is adjacent to two distinct vertices, then at least two distinct
    wires are incident to [cur], so its degree is at least 2. (A self-loop
    among the two still counts as its own wire.) *)
Lemma two_adjacent_degree2 (ws : list (nat * nat)) (cur y1 y2 : nat) :
  wire_adjacent ws cur y1 ->
  wire_adjacent ws cur y2 ->
  y1 <> y2 ->
  wire_degree ws cur >= 2.
Proof.
  intros H1 H2 H12.
  destruct H1 as [w1 [Hw1in Hw1eq]].
  destruct H2 as [w2 [Hw2in Hw2eq]].
  assert (Hw12 : w1 <> w2).
  { intro Heq. apply H12. apply (same_wire_same_other w1 w2 cur y1 y2 Hw1eq Hw2eq Heq). }
  set (P := fun w => Nat.eqb (fst w) cur || Nat.eqb (snd w) cur).
  change (length (filter P ws) >= 2).
  pose proof (two_In_length2 (filter P ws) w1 w2) as Hlen.
  apply Hlen.
  - apply (proj2 (filter_In P w1 ws)). split; [exact Hw1in | ].
    apply (proj2 (orb_true_iff (Nat.eqb (fst w1) cur) (Nat.eqb (snd w1) cur))).
    destruct Hw1eq as [Hw1eq1 | Hw1eq2].
    + left. apply (Nat.eqb_eq (fst w1) cur).
      destruct Hw1eq1 as [H1a H1b]. exact H1a.
    + right. apply (Nat.eqb_eq (snd w1) cur).
      destruct Hw1eq2 as [H1c H1d]. exact H1d.
  - apply (proj2 (filter_In P w2 ws)). split; [exact Hw2in | ].
    apply (proj2 (orb_true_iff (Nat.eqb (fst w2) cur) (Nat.eqb (snd w2) cur))).
    destruct Hw2eq as [Hw2eq1 | Hw2eq2].
    + left. apply (Nat.eqb_eq (fst w2) cur).
      destruct Hw2eq1 as [H2a H2b]. exact H2a.
    + right. apply (Nat.eqb_eq (snd w2) cur).
      destruct Hw2eq2 as [H2c H2d]. exact H2d.
  - exact Hw12.
Qed.

(** Adjacency is symmetric: a wire joining [u] and [v] joins [v] and [u]. *)
Lemma wire_adjacent_sym (ws : list (nat * nat)) (u v : nat) :
  wire_adjacent ws u v -> wire_adjacent ws v u.
Proof.
  intros H.
  destruct H as [w [Hwin Hwo]].
  exists w. split; [exact Hwin | ].
  (* The two disjuncts are the same clauses in swapped order. *)
  destruct Hwo as [Ho1 | Ho2].
  - right. exact Ho1.
  - left. exact Ho2.
Qed.

(** Under a maximum degree of 2, once the walk has moved from [prev] to [cur]
    (with [prev <> cur]) and is about to move on to [nxt], the vertex [cur]
    has no neighbour other than [prev] and [nxt]. Indeed [cur] is incident to
    the wire to [prev] and the wire to [nxt] (two distinct wires, since
    [nxt <> prev]); a maximum degree of 2 leaves no room for any further wire,
    so no other neighbour. *)
Lemma next_ws_only_neighbours (ws : list (nat * nat))
    (Hdeg : forall x, wire_degree ws x <= 2) (prev cur nxt : nat) :
  next_ws ws prev cur = Some nxt ->
  wire_adjacent ws prev cur ->
  prev <> cur ->
  forall x, wire_adjacent ws cur x -> x = prev \/ x = nxt.
Proof.
  intros Hnxt Hprev Hpc x Hx.
  pose proof (next_ws_adjacent ws prev cur nxt Hnxt) as Hna.
  destruct Hna as [Hadj Hnprevcur].
  destruct Hnprevcur as [Hnprev _].
  (* Hadj : cur ~ nxt; Hnprev : nxt <> prev. *)
  destruct (classic (x = prev)) as [Hxp | Hxp].
  - left. exact Hxp.
  - (* Hxp : x <> prev *)
    destruct (classic (x = nxt)) as [Hxn | Hxn].
    + right. exact Hxn.
    + (* Hxn : x <> nxt *)
      exfalso.
      (* x <> prev and x <> nxt. Whether or not x = cur, cur is adjacent to
         three pairwise-distinct vertices (prev, nxt, x), so degree >= 3,
         contradicting the maximum degree of 2. *)
      assert (H3 : wire_degree ws cur >= 3).
      { apply (three_adjacent_degree3 ws cur prev nxt x).
        - exact (wire_adjacent_sym ws prev cur Hprev).
        - exact Hadj.
        - exact Hx.
        - intro H. apply Hnprev. symmetry. exact H.
        - intro H. apply Hxp. symmetry. exact H.
        - intro H. apply Hxn. symmetry. exact H. }
      pose proof (Hdeg cur) as Hdegcur.
      lia.
Qed.

(** If some element of [l] satisfies [P], then [find_first l P] is [Some]. *)
Lemma find_first_exists_notNone (l : list nat) (P : nat -> bool) :
  (exists x, In x l /\ P x = true) -> find_first l P <> None.
Proof.
  induction l as [|y rest IH].
  - intro H. destruct H as [x [Hxin _]]. inversion Hxin.
  - destruct (P y) eqn:Hy.
    + (* P y = true: find_first (y::rest) P = Some y, not None. *)
      intro Hexists.
      intro Hnone.
      assert (Hsf : find_first (y :: rest) P = Some y).
      { unfold find_first. simpl. rewrite Hy. simpl. reflexivity. }
      pose proof (eq_trans (eq_sym Hnone) Hsf) as Hcontra.
      discriminate Hcontra.
    + (* P y = false: find_first (y::rest) P = find_first rest P, and the
         witness lies in rest. *)
      intro Hexists.
      intro Hnone.
      assert (Hxrest : exists x, In x rest /\ P x = true).
      { destruct Hexists as [x [Hxin Hpx]].
        destruct Hxin as [Hyeq | Hxin'].
        - subst y. exfalso. rewrite Hy in Hpx. discriminate Hpx.
        - exists x. split; [exact Hxin' | exact Hpx]. }
      apply IH in Hxrest.
      assert (Hft : find_first (y :: rest) P = find_first rest P).
      { unfold find_first. simpl. rewrite Hy. simpl. reflexivity. }
      pose proof (eq_trans (eq_sym Hnone) Hft) as Hrest.
      symmetry in Hrest.
      apply Hxrest in Hrest.
      exact Hrest.
Qed.

(** Membership in a flattened [map]: [x] is in [concat (map f ws)] iff it is in
    the image of some element of [ws]. *)
Lemma In_concat_map {A B} (f : A -> list B) (ws : list A) (w : A) (x : B) :
  In w ws -> In x (f w) -> In x (concat (map f ws)).
Proof.
  intros Hwin Hxin.
  apply (proj2 (in_concat _ x)).
  exists (f w).
  split.
  - apply (proj2 (@in_map_iff _ _ f _ _)).
    exists w. split; [reflexivity | exact Hwin].
  - exact Hxin.
Qed.

(** When [next_ws ws prev cur = None] (with [prev <> cur] and [prev ~ cur]),
    [cur] has no neighbour other than [prev] (and itself): the walk has reached
    a dead end. This is the complement of [next_ws_only_neighbours] for the
    terminating step. *)
Lemma next_ws_none_neighbours (ws : list (nat * nat))
    (Hdeg : forall x, wire_degree ws x <= 2) (prev cur : nat) :
  next_ws ws prev cur = None ->
  wire_adjacent ws prev cur ->
  prev <> cur ->
  forall x, wire_adjacent ws cur x -> x = prev \/ x = cur.
Proof.
  intros Hnone Hprev Hpc x Hx.
  destruct (classic (x = prev)) as [Hxp | Hxp].
  - left. exact Hxp.
  - (* Hxp : x <> prev *)
    destruct (classic (x = cur)) as [Hxc | Hxc].
    + right. exact Hxc.
    + (* Hxc : x <> cur. x is a neighbour of cur distinct from prev and cur, so
       it satisfies the [next_ws] predicate; hence [next_ws] is [Some], not
       [None]. Contradiction. *)
      unfold next_ws in Hnone.
      simpl in Hnone.
      set (ends := nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
      set (P := fun x =>
        classic_bool (wire_adjacent ws cur x)
        && negb (Nat.eqb x prev)
        && negb (Nat.eqb x cur)).
      change (find_first ends P = None) in Hnone.
      assert (Hxends : In x ends).
      { (* x is an end of the wire joining it to cur, hence in the flattened
           ends, and [nodup] preserves membership. *)
        destruct Hx as [w [Hwin Hwo]].
        destruct Hwo as [Hwo1 | Hwo2].
        - destruct Hwo1 as [Hf Hs].
          assert (Hin : In x (concat (map (fun p => fst p :: snd p :: nil) ws))).
          { apply (In_concat_map (fun p => fst p :: snd p :: nil) ws w x).
            - exact Hwin.
            - right. left. exact Hs. }
          apply (nodup_In Nat.eq_dec) in Hin. exact Hin.
        - destruct Hwo2 as [Hf Hs].
          assert (Hin : In x (concat (map (fun p => fst p :: snd p :: nil) ws))).
          { apply (In_concat_map (fun p => fst p :: snd p :: nil) ws w x).
            - exact Hwin.
            - left. exact Hf. }
          apply (nodup_In Nat.eq_dec) in Hin. exact Hin. }
      assert (Hpx : P x = true).
      { unfold P.
        assert (Hconn : classic_bool (wire_adjacent ws cur x) = true).
        { apply (proj2 (classic_bool_spec (wire_adjacent ws cur x))). exact Hx. }
        assert (Hnp : negb (Nat.eqb x prev) = true).
        { apply (proj2 (negb_true_iff (Nat.eqb x prev))).
          destruct (Nat.eqb x prev) eqn:Hqb.
          - exfalso. apply Hxp. apply (proj1 (Nat.eqb_eq x prev)) in Hqb. exact Hqb.
          - reflexivity. }
        assert (Hnc : negb (Nat.eqb x cur) = true).
        { apply (proj2 (negb_true_iff (Nat.eqb x cur))).
          destruct (Nat.eqb x cur) eqn:Hqb.
          - exfalso. apply Hxc. apply (proj1 (Nat.eqb_eq x cur)) in Hqb. exact Hqb.
          - reflexivity. }
        rewrite Hconn, Hnp, Hnc. simpl. reflexivity. }
      assert (Hsome : find_first ends P <> None).
      { apply (find_first_exists_notNone ends P).
        exists x. split; [exact Hxends | exact Hpx]. }
      exfalso. apply Hsome. exact Hnone.
Qed.

(** Splitting a list around an element: if [x] is in [l], then [l] is [pre]
    followed by [x] followed by [post]. *)
Lemma in_split {A} (l : list A) (x : A) :
  In x l -> exists pre post, l = pre ++ x :: post.
Proof.
  induction l as [|y rest IH]; intro H.
  - inversion H.
  - destruct H as [Hyeq | Hrest].
    + subst y. exists nil, rest. reflexivity.
    + destruct (IH Hrest) as [pre [post Heq]].
      exists (y :: pre), post.
      rewrite Heq. reflexivity.
Qed.

(** [three_consec l a b c] holds when [a, b, c] occur as three consecutive
    elements of [l]. *)
Definition three_consec (l : list nat) (a b c : nat) : Prop :=
  exists pre post, l = pre ++ a :: b :: c :: post.

(** [consec_pair l a b] holds when [a, b] occur as two consecutive elements of
    [l]. *)
Definition consec_pair (l : list nat) (a b : nat) : Prop :=
  exists pre post, l = pre ++ a :: b :: post.

(** First-occurrence split: if [x] is in [l], then [l] is [pre] followed by the
    first [x] followed by [post], with [x] not in [pre]. *)
Lemma in_first_occ {A} (l : list A) (x : A) :
  In x l -> exists pre post, l = pre ++ x :: post /\ ~ In x pre.
Proof.
  induction l as [|y rest IH]; intro H.
  - inversion H.
  - destruct (classic (x = y)) as [Hxy | Hxy].
    + (* x = y: the first occurrence is at the front. *)
      subst x. exists nil, rest. split; [reflexivity | intro Hx; inversion Hx].
    + (* x <> y: the first occurrence lies in [rest]. *)
      apply in_inv in H as [Hxy' | Hrest].
      * exfalso. apply Hxy. symmetry. exact Hxy'.
      * destruct (IH Hrest) as [pre [post [Heq Hnpre]]].
        exists (y :: pre), post.
        split; [rewrite Heq; reflexivity | ].
        intro Hy.
        destruct Hy as [Hxy2 | Hyrest];
        [ exfalso; apply Hxy; symmetry; exact Hxy2
        | exact (Hnpre Hyrest) ].
Qed.

(** If [x] is in both halves of a [NoDup] concatenation, contradiction: a
    [NoDup] list contains no value twice, even across the join. *)
Lemma NoDup_app_disjoint (l1 l2 : list nat) (x : nat) :
  NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1' IH]; intros H Hx1 Hx2.
  - inversion Hx1.
  - apply NoDup_cons_iff in H as [Hny Hnd].
    apply in_inv in Hx1 as [Hx1y | Hx1rest].
    + (* x = y: then x is in l2, hence in l1' ++ l2, contradicting ~ In y (l1' ++ l2). *)
      subst y.
      exfalso. apply Hny. apply in_or_app. right. exact Hx2.
    + (* x in l1' ++ l2 and in l2: descend. *)
      exfalso. apply IH. exact Hnd. exact Hx1rest. exact Hx2.
Qed.

(** A list that is not [NoDup] has a first repeat: it is [a] followed by [b]
    followed by [c], where [b] already occurs in [a] and [a] is [NoDup]. *)
Lemma notNoDup_first_repeat (L : list nat) :
  ~ NoDup L -> exists a b c, L = a ++ b :: c /\ In b a /\ NoDup a.
Proof.
  induction L as [|x rest IH].
  - intro H. exfalso. apply H. apply NoDup_nil.
  - intro Hnn.
    destruct (classic (NoDup rest)) as [Hnr | Hnr].
    + (* rest NoDup. *)
      destruct (classic (In x rest)) as [Hxr | Hxr].
      * (* x in rest: split rest at the first x. *)
        apply in_first_occ in Hxr as [ap [cp (Heq & Hnxa)]].
        (* Heq : rest = ap ++ x :: cp; Hnxa : ~ In x ap. *)
        assert (H1 : x :: rest = (x :: ap) ++ x :: cp). { rewrite Heq. reflexivity. }
        assert (H2 : In x (x :: ap)). { left. reflexivity. }
        assert (H3 : NoDup (x :: ap)).
        { apply (proj2 (NoDup_cons_iff x ap)).
          split.
          - exact Hnxa.
          - rewrite Heq in Hnr.
            apply (NoDup_app_remove_r ap (x :: cp)) in Hnr. exact Hnr. }
        exists (x :: ap), x, cp. exact (conj H1 (conj H2 H3)).
      * (* x not in rest: x :: rest is NoDup, contradiction. *)
        exfalso. apply Hnn. apply (proj2 (NoDup_cons_iff x rest)).
        split; [exact Hxr | exact Hnr].
    + (* rest not NoDup: descend into rest. *)
      apply IH in Hnr as [a [b [c (Heq & Hba & Hna)]]].
      (* Heq : rest = a ++ b :: c; Hba : In b a; Hna : NoDup a. *)
      destruct (classic (In x a)) as [Hxa | Hxa].
      * (* x in a: split a at the first x. *)
        apply in_first_occ in Hxa as [a2 [a3 (Heqa & Hnxa2)]].
        (* Heqa : a = a2 ++ x :: a3; Hnxa2 : ~ In x a2. *)
        assert (H1 : x :: rest = (x :: a2) ++ x :: (a3 ++ b :: c)).
        { rewrite Heq. rewrite Heqa. rewrite <- app_assoc. reflexivity. }
        assert (H2 : In x (x :: a2)). { left. reflexivity. }
        assert (H3 : NoDup (x :: a2)).
        { apply (proj2 (NoDup_cons_iff x a2)).
          split.
          - exact Hnxa2.
          - rewrite Heqa in Hna.
            apply (NoDup_app_remove_r a2 (x :: a3)) in Hna. exact Hna. }
        exists (x :: a2), x, (a3 ++ b :: c). exact (conj H1 (conj H2 H3)).
      * (* x not in a: prepend x to a. *)
        assert (H1 : x :: rest = (x :: a) ++ b :: c). { rewrite Heq. reflexivity. }
        assert (H2 : In b (x :: a)). { right. exact Hba. }
        assert (H3 : NoDup (x :: a)).
        { apply (proj2 (NoDup_cons_iff x a)).
          split.
          - exact Hxa.
          - exact Hna. }
        exists (x :: a), b, c. exact (conj H1 (conj H2 H3)).
Qed.

(** A one-element list [x :: nil] cannot equal [pre ++ a :: b :: post], which
    has at least two elements. Used to close impossible walk shapes. *)
Lemma cons_nil_neq_app_cons2 (x a b : nat) (pre post : list nat) :
  ~ (x :: nil = pre ++ a :: b :: post).
Proof.
  intro Heq.
  pose proof (f_equal (fun l : list nat => length l) Heq) as Hl.
  rewrite length_app in Hl.
  simpl in Hl.
  lia.
Qed.

(** A one-element list [x :: nil] cannot equal [pre ++ a :: b :: c :: post],
    which has at least three elements. *)
Lemma cons_nil_neq_app_cons3 (x a b c : nat) (pre post : list nat) :
  ~ (x :: nil = pre ++ a :: b :: c :: post).
Proof.
  intro Heq.
  pose proof (f_equal (fun l : list nat => length l) Heq) as Hl.
  rewrite length_app in Hl.
  simpl in Hl.
  lia.
Qed.

(** Consecutive vertices of the walk are distinct: [next_ws] excludes [cur], so
    the walk never steps onto the vertex it is leaving. *)
Lemma walk_consec_distinct (ws : list (nat * nat)) (budget : nat) :
  forall prev cur a b, consec_pair (walk ws budget prev cur) a b -> a <> b.
Proof.
  induction budget as [|bp IH].
  - intros prev cur a b H2. destruct H2 as [pre [post Heq]].
    exfalso. apply (cons_nil_neq_app_cons2 cur a b pre post) in Heq. exact Heq.
  - intros prev cur a b H2.
    destruct (next_ws ws prev cur) as [nxt | ] eqn:Hnxt.
    + (* Some nxt: the walk continues as [cur :: walk ws bp cur nxt]. *)
      destruct H2 as [pre [post Heq]]. simpl in Heq. rewrite Hnxt in Heq. simpl in Heq.
      destruct pre as [|p pre'].
      * (* pre = nil: a = cur, and b is the head of the tail walk, hence b = nxt. *)
        injection Heq as Ha Hb. subst a.
        rewrite (walk_hd ws bp cur nxt) in Hb.
        injection Hb as Hb1 Hb2. subst b.
        intro H.
        apply (proj2 (proj2 (next_ws_adjacent ws prev cur nxt Hnxt))).
        symmetry. exact H.
      * (* pre = p :: pre': the pair lies in the tail walk. *)
        injection Heq as Hp Hrest'. subst p.
        apply (IH cur nxt). exists pre', post. exact Hrest'.
    + (* None: the walk stops at [cur :: nil], which has no consecutive pair. *)
      destruct H2 as [pre [post Heq]]. simpl in Heq. rewrite Hnxt in Heq. simpl in Heq.
      exfalso. apply (cons_nil_neq_app_cons2 cur a b pre post) in Heq. exact Heq.
Qed.

(** The walk never immediately backtracks: no three consecutive vertices [x, y,
    z] satisfy [x = z]. Indeed [next_ws] excludes [prev], so the step after
    [y] (which came from [x]) cannot return to [x]. *)
Lemma walk_no_backtrack (ws : list (nat * nat)) (budget : nat) :
  forall prev cur x y z, three_consec (walk ws budget prev cur) x y z -> x <> y /\ y <> z /\ x <> z.
Proof.
  induction budget as [|b IH].
  - intros prev cur x y z H3. destruct H3 as [pre [post Heq]].
    exfalso. apply (cons_nil_neq_app_cons3 cur x y z pre post) in Heq. exact Heq.
  - intros prev cur x y z H3.
    destruct (next_ws ws prev cur) as [nxt | ] eqn:Hnxt.
    + (* Some nxt: the walk continues as [cur :: walk ws b cur nxt]. *)
      destruct H3 as [pre [post Heq]]. simpl in Heq. rewrite Hnxt in Heq. simpl in Heq.
      destruct pre as [|p pre'].
      * (* pre = nil: the triple is [cur, y, z], straddling the join. *)
        injection Heq as Hx Hy. subst x.
        (* Hy : walk ws b cur nxt = y :: z :: post. *)
        rewrite (walk_hd ws b cur nxt) in Hy.
        (* Hy : nxt :: tl (walk ws b cur nxt) = y :: z :: post. *)
        injection Hy as Hy1 Hy2. subst y.
        (* Hy2 : tl (walk ws b cur nxt) = z :: post. *)
        (* The tail of the walk is non-empty, so the walk took at least two
            steps: [z] is the forward neighbour of [nxt]. *)
        assert (Hznxt : exists nxt2, next_ws ws cur nxt = Some nxt2 /\ z = nxt2).
        { destruct b as [|b'].
          - (* b = 0: the tail walk is [nxt :: nil], whose tail is empty. *)
            simpl in Hy2. discriminate Hy2.
          - (* b = S b': analyse the step after [nxt]. *)
            destruct (next_ws ws cur nxt) as [nxt2 | ] eqn:Hnxt2.
            + (* Some nxt2: z is the head of the next tail walk, hence z = nxt2. *)
              exists nxt2. split.
              * reflexivity.
              * assert (Hwalk : walk ws (S b') cur nxt = nxt :: walk ws b' nxt nxt2).
                { simpl.
                  change (let o := next_ws ws cur nxt in
                          match o with
                          | None => nxt :: nil
                          | Some nx => nxt :: walk ws b' nxt nx
                          end = nxt :: walk ws b' nxt nxt2).
                  rewrite Hnxt2. simpl. reflexivity. }
                rewrite Hwalk in Hy2. simpl in Hy2.
                (* Hy2 : walk ws b' nxt nxt2 = z :: post. *)
                rewrite (walk_hd ws b' nxt nxt2) in Hy2.
                (* Hy2 : nxt2 :: tl (walk ws b' nxt nxt2) = z :: post. *)
                injection Hy2 as Hz Hzz. exact (eq_sym Hz).
            + (* None: the walk stops at [nxt], so its tail is empty. *)
              assert (Hwalk : walk ws (S b') cur nxt = nxt :: nil).
              { simpl.
                change (let o := next_ws ws cur nxt in
                        match o with
                        | None => nxt :: nil
                        | Some nx => nxt :: walk ws b' nxt nx
                        end = nxt :: nil).
                rewrite Hnxt2. simpl. reflexivity. }
              rewrite Hwalk in Hy2. simpl in Hy2. discriminate Hy2.
        }
        destruct Hznxt as [nxt2 [Hnxt2 Hz]]. subst z.
        split; [ | split ].
        -- intro H.
           apply (proj2 (proj2 (next_ws_adjacent ws prev cur nxt Hnxt))).
           symmetry. exact H.
        -- intro H.
           apply (proj2 (proj2 (next_ws_adjacent ws cur nxt nxt2 Hnxt2))).
           symmetry. exact H.
        -- intro H.
           apply (proj1 (proj2 (next_ws_adjacent ws cur nxt nxt2 Hnxt2))).
           symmetry. exact H.
      * (* pre = p :: pre': the triple lies in the tail walk. *)
        injection Heq as Hp Hrest'. subst p.
        apply (IH cur nxt). exists pre', post. exact Hrest'.
    + (* None: the walk stops at [cur :: nil], which has no three consecutive vertices. *)
      destruct H3 as [pre [post Heq]]. simpl in Heq. rewrite Hnxt in Heq. simpl in Heq.
      exfalso. apply (cons_nil_neq_app_cons3 cur x y z pre post) in Heq. exact Heq.
Qed.

(** A consecutive pair of a valid walk is joined by a wire. *)
Lemma path_steps_consec (ws : list (nat * nat)) (l : list nat) (x y : nat) :
  path_steps ws l -> consec_pair l x y -> wire_adjacent ws x y.
Proof.
  induction l as [|z rest IH]; intros Hps H2.
  - destruct H2 as [pre [post Heq]].
    exfalso.
    pose proof (f_equal (fun l : list nat => length l) Heq) as Hl.
    rewrite length_app in Hl. simpl in Hl. lia.
  - destruct rest as [|w rest'].
    + destruct H2 as [pre [post Heq]].
      exfalso. apply (cons_nil_neq_app_cons2 z x y pre post) in Heq. exact Heq.
    + destruct Hps as [Hpszw Hpsrest].
      destruct H2 as [pre [post Heq]].
      destruct pre as [|p pre'].
      * pose proof (f_equal (fun l : list nat => hd 0 l) Heq) as Hx.
        pose proof (f_equal (fun l : list nat => hd 0 (tl l)) Heq) as Hy.
        simpl in Hx. simpl in Hy. subst x. subst y. exact Hpszw.
      * injection Heq as Hp Hrest'. subst p.
        apply IH. exact Hpsrest. exists pre', post. exact Hrest'.
Qed.

(** [last l 0] is an element of [l] when [l] is non-empty. *)
Lemma last_In (l : list nat) : l <> nil -> In (last l 0) l.
Proof.
  intro Hne.
  destruct (exists_last Hne) as [l' [a Heq]].
  (* Heq : l = l' ++ a :: nil, so last l 0 = a. *)
  assert (Hla : last l 0 = a).
  { rewrite Heq. apply last_last. }
  rewrite Hla.
  rewrite Heq.
  apply in_or_app. right. apply in_eq.
Qed.

(** In a [NoDup] list of at least two elements, the first and the last are
    distinct. *)
Lemma first_last_distinct (l : list nat) :
  NoDup l -> length l >= 2 -> hd 0 l <> last l 0.
Proof.
  intros Hnd Hlen.
  destruct l as [|x rest].
  - exfalso. simpl in Hlen. lia.
  - (* l = x :: rest, with rest non-empty (length l >= 2). *)
    assert (Hrestne : rest <> nil).
    { intro H. subst rest. simpl in Hlen. lia. }
    intro Heq.
    (* Heq : x = last (x :: rest) 0. Since rest is non-empty, this is last rest 0. *)
    assert (Hlr : last (x :: rest) 0 = last rest 0).
    { destruct rest as [|r0 r1].
      - exfalso. apply Hrestne. reflexivity.
      - simpl. reflexivity. }
    rewrite Hlr in Heq.
    simpl in Heq.
    (* Heq : x = last rest 0, hence x is in rest. *)
    assert (Hinx : In x rest).
    { rewrite Heq. apply (last_In rest). exact Hrestne. }
    apply NoDup_cons_iff in Hnd as [Hnrx _].
    exfalso. apply Hnrx. exact Hinx.
Qed.

(** The walk from a degree-1 vertex is a simple path: no vertex is visited
    twice. A repeat would force the walk to re-enter a vertex [b] it already
    visited; the segment between the two visits is a closed sub-walk through
    [b], so [b] is incident to the two distinct ends of that segment (and, if
    [b] is not the starting leaf, also to the vertex the walk came from). That
    gives [b] at least two distinct neighbours (or three), contradicting the
    degree of 1 of the start (respectively the maximum degree of 2). *)
Lemma walk_NoDup (ws : list (nat * nat)) (budget : nat) (u : nat) :
  (forall x, wire_degree ws x <= 2) ->
  wire_degree ws u = 1 ->
  NoDup (walk ws budget u u).
Proof.
  intros Hdeg Hdu.
  set (W := walk ws budget u u).
  (* A repeat in the walk is impossible. *)
  assert (Hcontra : ~ NoDup W -> False).
  {
    intro Hnn.
    apply notNoDup_first_repeat in Hnn as [a [b [c (Heq & Hba & Hna)]]].
    (* Heq : W = a ++ b :: c; Hba : In b a; Hna : NoDup a. *)
    apply in_split in Hba as [a1 [a2 Heqa]].
    (* Heqa : a = a1 ++ b :: a2 *)
    assert (HeqW : W = a1 ++ b :: a2 ++ b :: c).
    {
      rewrite Heqa in Heq. rewrite Heq.
      rewrite <- app_assoc.
      rewrite <- (app_comm_cons a2 (b :: c) b).
      reflexivity.
    }
    assert (Hna12 : NoDup (a1 ++ b :: a2)).
    { rewrite Heqa in Hna. exact Hna. }
    assert (Hps : path_steps ws W).
    { change (path_steps ws (walk ws budget u u)).
      apply (walk_steps ws budget u u). }
    destruct a2 as [|x a2rest].
    - (* a2 = nil: W = a1 ++ b :: b :: c, so b, b are consecutive. *)
      assert (Hconsec : consec_pair W b b).
      { exists a1, c. rewrite HeqW. simpl. reflexivity. }
      exfalso.
      pose proof (walk_consec_distinct ws budget u u b b Hconsec) as Hbb.
      apply Hbb. reflexivity.
    - (* a2 = x :: a2rest. *)
      destruct a2rest as [|y a2mid].
      + (* a2 = x :: nil: W = a1 ++ b :: x :: b :: c, so b, x, b three consecutive. *)
        assert (Hthree : three_consec W b x b).
        { exists a1, c. rewrite HeqW. simpl. reflexivity. }
        exfalso.
        pose proof (walk_no_backtrack ws budget u u b x b Hthree) as Hnb.
        destruct Hnb as [_ [_ Hbb]].
        apply Hbb. reflexivity.
      + (* a2 = x :: y :: a2mid: a2 has at least two elements. *)
        set (a2l := x :: y :: a2mid).
        change (W = a1 ++ b :: a2l ++ b :: c) in HeqW.
        assert (Ha2ne : a2l <> nil). { intro H. inversion H. }
        destruct (exists_last Ha2ne) as [a2pre [ylast Heqa2l]].
        (* Heqa2l : a2l = a2pre ++ ylast :: nil *)
        assert (Hnda2 : NoDup a2l).
        {
          pose proof (NoDup_app_remove_l a1 (b :: a2l) Hna12) as Hnb2.
          exact (NoDup_app_remove_l (b :: nil) a2l Hnb2).
        }
        assert (Hlena2 : length a2l >= 2).
        { simpl. lia. }
        (* ylast (from exists_last) is the last element of a2l. *)
        assert (Hyl : last a2l 0 = ylast).
        { rewrite Heqa2l. apply last_last. }
        (* x (first of a2l) and ylast (last of a2l) are distinct. *)
        assert (Hxyl : x <> ylast).
        {
          pose proof (first_last_distinct a2l Hnda2 Hlena2) as Hfxl.
          (* Hfxl : hd 0 a2l <> last a2l 0 *)
          rewrite Hyl in Hfxl.
          simpl in Hfxl.
          exact Hfxl.
        }
        (* x is adjacent to the first b; ylast to the second b. *)
        assert (Hbx : consec_pair W b x).
        { exists a1, (y :: a2mid ++ b :: c).
          rewrite HeqW. simpl. reflexivity. }
        assert (Hyb : consec_pair W ylast b).
        {
          exists (a1 ++ b :: a2pre), c.
          rewrite HeqW. rewrite Heqa2l.
          rewrite <- app_assoc.
          simpl.
          rewrite (app_comm_cons a2pre (ylast :: b :: c) b).
          rewrite app_assoc.
          reflexivity.
        }
        pose proof (path_steps_consec ws W b x Hps Hbx) as Hadjbx.
        (* Hadjbx : wire_adjacent ws b x *)
        pose proof (path_steps_consec ws W ylast b Hps Hyb) as Hadyb.
        (* Hadyb : wire_adjacent ws ylast b *)
        pose proof (wire_adjacent_sym ws ylast b Hadyb) as Hadyb'.
        (* Hadyb' : wire_adjacent ws b ylast *)
        destruct a1 as [|z a1mid].
        * (* a1 = nil: b is the head of the walk, hence b = u. *)
          pose proof (walk_hd ws budget u u) as Hhd.
          change (W = u :: tl W) in Hhd.
          (* Hhd : W = u :: tl W *)
          rewrite HeqW in Hhd. simpl in Hhd.
          (* Hhd : b :: a2l ++ b :: c = u :: tl W *)
          pose proof (f_equal (fun l : list nat => hd 0 l) Hhd) as Hbu.
          simpl in Hbu.
          (* Hbu : b = u *)
          subst b.
          (* u has two distinct neighbours x and ylast. *)
          pose proof (two_adjacent_degree2 ws u x ylast Hadjbx Hadyb' Hxyl) as Hdeg2.
          (* Hdeg2 : wire_degree ws u >= 2, contradicting Hdu : wire_degree ws u = 1. *)
          exfalso.
          rewrite Hdu in Hdeg2.
          lia.
        * (* a1 = z :: a1mid: b has a third neighbour, the last of a1. *)
          set (a1l := z :: a1mid).
          change (W = a1l ++ b :: a2l ++ b :: c) in HeqW.
          assert (Ha1ne : a1l <> nil). { intro H. inversion H. }
          destruct (exists_last Ha1ne) as [a1pre [zlast Heqa1l]].
          (* Heqa1l : a1l = a1pre ++ zlast :: nil *)
          assert (Hzb : consec_pair W zlast b).
          {
            exists a1pre, (a2l ++ b :: c).
            rewrite HeqW. rewrite Heqa1l.
            rewrite <- app_assoc.
            simpl.
            reflexivity.
          }
          pose proof (path_steps_consec ws W zlast b Hps Hzb) as Hadjzb.
          (* Hadjzb : wire_adjacent ws zlast b *)
          pose proof (wire_adjacent_sym ws zlast b Hadjzb) as Hadjzb'.
          (* Hadjzb' : wire_adjacent ws b zlast *)
          (* zlast (in a1l) is distinct from x and ylast (in a2l). *)
          assert (Hzx : zlast <> x).
          {
            intro Hzxheq.
            assert (Hzina1 : In zlast a1l).
            { rewrite Heqa1l. apply in_or_app. right. apply in_eq. }
            assert (Hzina2 : In zlast (b :: a2l)).
            { rewrite Hzxheq. apply (in_cons b x a2l). apply in_eq. }
            exfalso.
            apply (NoDup_app_disjoint a1l (b :: a2l) zlast Hna12 Hzina1 Hzina2).
          }
          assert (Hzyl : zlast <> ylast).
          {
            intro Hzylheq.
            assert (Hzina1 : In zlast a1l).
            { rewrite Heqa1l. apply in_or_app. right. apply in_eq. }
            assert (Hzina2 : In zlast (b :: a2l)).
            { rewrite Hzylheq. apply (in_cons b ylast a2l).
              rewrite Heqa2l. apply in_or_app. right. apply in_eq. }
            exfalso.
            apply (NoDup_app_disjoint a1l (b :: a2l) zlast Hna12 Hzina1 Hzina2).
          }
          (* b has three distinct neighbours zlast, x, ylast. *)
          pose proof (three_adjacent_degree3 ws b zlast x ylast
                       Hadjzb' Hadjbx Hadyb' Hzx Hzyl Hxyl) as Hdeg3.
          (* Hdeg3 : wire_degree ws b >= 3, contradicting Hdeg b <= 2. *)
          exfalso.
          pose proof (Hdeg b) as HdegB.
          lia.
  }
  (* NoDup W by classical logic. *)
  destruct (classic (NoDup W)) as [Hnd | Hnn].
  - exact Hnd.
  - exfalso. apply Hcontra. exact Hnn.
Qed.

(** The reflexive-transitive closure of a symmetric relation is symmetric. *)
Lemma rtc_sym {A : Type} (R : A -> A -> Prop) (Hsym : forall x y, R x y -> R y x) :
  forall x y, rtc R x y -> rtc R y x.
Proof.
  intros x y Hrtc.
  induction Hrtc as [ | x y Hy | x y0 z Hyz1 Hyz2 IH1 IH2].
  - apply rtc_refl.
  - apply rtc_step. apply Hsym. exact Hy.
  - apply (rtc_trans R z y0 x). exact IH2. exact Hyz2.
Qed.

(** [wire_connected] is symmetric, since [wire_adjacent] is. *)
Lemma wire_connected_sym (ws : list (nat * nat)) (u v : nat) :
  wire_connected ws u v -> wire_connected ws v u.
Proof.
  intros H.
  apply (rtc_sym (wire_adjacent ws) (fun x y Hxy => wire_adjacent_sym ws x y Hxy)).
  exact H.
Qed.

(** Concatenating two walks that meet at a joint yields a walk: if [p1] and
    [p2] are walks, [p1] ends where [p2] begins, then [p1 ++ tl p2] is a walk. *)
Lemma path_steps_app (ws : list (nat * nat)) (p1 p2 : list nat) :
  path_steps ws p1 -> path_steps ws p2 ->
  p1 <> nil -> p2 <> nil ->
  last p1 0 = hd 0 p2 ->
  path_steps ws (p1 ++ tl p2).
Proof.
  revert p2.
  induction p1 as [|z p1' IH]; intros p2 Hps1 Hps2 Hp1ne Hp2ne Hjl.
  - exfalso. apply Hp1ne. reflexivity.
  - destruct p1' as [|w p1''].
    + (* p1 = z :: nil: p1 ++ tl p2 = z :: tl p2 = p2 (since hd 0 p2 = z). *)
      assert (Heq : (z :: nil) ++ tl p2 = p2).
      {
        simpl.
        destruct p2 as [|b p2'].
        - exfalso. apply Hp2ne. reflexivity.
        - assert (Hzb : z = b).
          { simpl in Hjl. exact Hjl. }
          subst b. reflexivity.
      }
      rewrite Heq. exact Hps2.
    + (* p1 = z :: w :: p1'': p1 ++ tl p2 = z :: (w :: p1'' ++ tl p2). *)
      destruct Hps1 as [Hzw Hps1rest].
      split.
      * exact Hzw.
      * apply (IH p2).
        -- exact Hps1rest.
        -- exact Hps2.
        -- intro Hx. inversion Hx.
        -- exact Hp2ne.
        -- exact Hjl.
Qed.

(** The last element of an append whose second part is a singleton-cons is the
    last of that second part: [last (l1 ++ c :: l2) 0 = last (c :: l2) 0].
    Used when splicing two walks at a joint. *)
Lemma last_app_cons (l1 : list nat) (c : nat) (l2 : list nat) (Hl1 : l1 <> nil) :
  last (l1 ++ c :: l2) 0 = last (c :: l2) 0.
Proof.
  induction l1 as [|x l1' IH].
  - exfalso. apply Hl1. reflexivity.
  - simpl.
    destruct l1' as [|w l1''].
    + simpl. reflexivity.
    + simpl.
      apply IH.
      intro H. inversion H.
Qed.

(** The head of an append is the head of its first part (when that part is
    nonempty): [hd d (l1 ++ l2) = hd d l1]. *)
Lemma hd_app (l1 l2 : list nat) (d : nat) (Hl1 : l1 <> nil) :
  hd d (l1 ++ l2) = hd d l1.
Proof.
  induction l1 as [|x l1' IH].
  - exfalso. apply Hl1. reflexivity.
  - simpl. reflexivity.
Qed.

(** A [wire_connected] pair [u, v] is joined by a walk from [u] to [v]: there
    is a nonempty list [ps] of vertices, a valid walk, beginning at [u] and
    ending at [v]. This extracts a concrete path from the relational
    connectivity. *)
Lemma rtc_path (ws : list (nat * nat)) (u v : nat) :
  wire_connected ws u v ->
  exists ps, ps <> nil /\ path_steps ws ps /\ hd 0 ps = u /\ last ps 0 = v.
Proof.
  intros Hrtc.
  change (rtc (wire_adjacent ws) u v) in Hrtc.
  induction Hrtc as [xu | x y Hy | x y0 z Hyz1 IH1 Hyz2 IH2].
  - (* rtc_refl: u = v = xu; the one-vertex walk [xu] suffices. *)
    exists (xu :: nil).
    split.
    + intro H. inversion H.
    + split.
      * apply I.
      * split.
        -- simpl. reflexivity.
        -- simpl. reflexivity.
  - (* rtc_step: u = x, v = y; the two-vertex walk [x, y] suffices. *)
    exists (x :: y :: nil).
    split.
    + intro H. inversion H.
    + split.
      * simpl. split; [exact Hy | apply I].
      * split.
        -- simpl. reflexivity.
        -- simpl. reflexivity.
  - (* rtc_trans: u = x, v = z, middle y0; concatenate the two walks at y0. *)
    destruct IH1 as [ps1 Hps1c].
    destruct Hps1c as [Hps1ne Hps1c].
    destruct Hps1c as [Hps1 Hps1c].
    destruct Hps1c as [Hhd1 Hlast1].
    destruct IH2 as [ps2 Hps2c].
    destruct Hps2c as [Hps2ne Hps2c].
    destruct Hps2c as [Hps2 Hps2c].
    destruct Hps2c as [Hhd2 Hlast2].
    exists (ps1 ++ tl ps2).
    split.
    + (* ps1 ++ tl ps2 <> nil. *)
      intro H.
      pose proof (f_equal (fun l : list nat => length l) H) as Hl.
      rewrite length_app in Hl. simpl in Hl.
      apply Hps1ne.
      rewrite <- (length_zero_iff_nil ps1).
      lia.
    + (* path_steps /\ hd /\ last. *)
      split.
      * (* path_steps of the concatenation. *)
        apply (path_steps_app ws ps1 ps2 Hps1 Hps2 Hps1ne Hps2ne).
        change (last ps1 0 = hd 0 ps2).
        rewrite Hlast1. rewrite <- Hhd2. reflexivity.
      * (* hd /\ last. *)
        split.
        -- (* hd of the concatenation is x (hd_app, since ps1 <> nil). *)
           rewrite (hd_app ps1 (tl ps2) 0 Hps1ne).
           exact Hhd1.
        -- (* last of the concatenation is z. *)
           destruct ps2 as [|b ps2'];
           [ exfalso; apply Hps2ne; reflexivity
           | simpl;
             destruct ps2' as [|c ps2''];
             [ (* ps2' = nil: ps1 ++ nil = ps1; last ps1 0 = y0 = z. *)
               rewrite app_nil_r;
               simpl in Hhd2; simpl in Hlast2;
               rewrite <- Hhd2 in Hlast1; rewrite Hlast2 in Hlast1; exact Hlast1
             | (* ps2' = c :: ps2'': last (ps1 ++ c :: ps2'') 0 = last (c :: ps2'') 0 = z. *)
               rewrite (last_app_cons ps1 c ps2'' Hps1ne); exact Hlast2 ] ].
Qed.

(** Every vertex of a walk that starts at a wire-end is itself a wire-end: the
    walk only moves along wires, so it never leaves the set of wire-ends. *)
Lemma walk_ends_in (ws : list (nat * nat)) :
  forall budget prev cur,
  In cur (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))) ->
  forall x, In x (walk ws budget prev cur) ->
  In x (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
Proof.
  induction budget as [|b IH]; intros prev cur Hcur x Hx.
  - simpl in Hx.
    destruct Hx as [Heq | Hnil].
    + subst x. exact Hcur.
    + inversion Hnil.
  - destruct (next_ws ws prev cur) as [nxt | ] eqn:Hnxt.
    + simpl in Hx. rewrite Hnxt in Hx. simpl in Hx.
      destruct Hx as [Heq | Hrest].
      * subst x. exact Hcur.
      * exact (IH cur nxt (next_ws_in_ends ws prev cur nxt Hnxt) x Hrest).
    + simpl in Hx. rewrite Hnxt in Hx. simpl in Hx.
      destruct Hx as [Heq | Hnil].
      * subst x. exact Hcur.
      * inversion Hnil.
Qed.

(** A vertex of degree 1 is an end of one of its wires, hence one of the
    (distinct) wire-ends. *)
Lemma wire_degree1_in_ends (ws : list (nat * nat)) (u : nat) :
  wire_degree ws u = 1 ->
  In u (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
Proof.
  intros Hdu.
  set (P := fun w => Nat.eqb (fst w) u || Nat.eqb (snd w) u).
  unfold wire_degree in Hdu.
  change (length (filter P ws) = 1) in Hdu.
  assert (Hne : filter P ws <> nil).
  { intro H.
    pose proof (f_equal (fun l : list (nat * nat) => length l) H) as Hl.
    simpl in Hl. lia. }
  destruct (exists_last Hne) as [w' [w Heqw]].
  assert (Hwin : In w (filter P ws)).
  { rewrite Heqw. apply in_or_app. right. apply in_eq. }
  apply (proj1 (filter_In P w ws)) in Hwin as [Hw Hpw].
  apply (proj1 (orb_true_iff (Nat.eqb (fst w) u) (Nat.eqb (snd w) u))) in Hpw as [Hfu | Hsu].
  - apply (proj1 (Nat.eqb_eq (fst w) u)) in Hfu.
    assert (Hin : In u (concat (map (fun p => fst p :: snd p :: nil) ws))).
    { apply (In_concat_map (fun p => fst p :: snd p :: nil) ws w u).
      - exact Hw.
      - subst u. left. reflexivity. }
    apply (nodup_In Nat.eq_dec) in Hin. exact Hin.
  - apply (proj1 (Nat.eqb_eq (snd w) u)) in Hsu.
    assert (Hin : In u (concat (map (fun p => fst p :: snd p :: nil) ws))).
    { apply (In_concat_map (fun p => fst p :: snd p :: nil) ws w u).
      - exact Hw.
      - subst u. right. left. reflexivity. }
    apply (nodup_In Nat.eq_dec) in Hin. exact Hin.
Qed.

(** Under a maximum degree of 2, a vertex with two distinct neighbours has no
    other neighbour: a third would raise its degree to 3. *)
Lemma maxdeg2_two_neighbours (ws : list (nat * nat))
    (Hdeg : forall x, wire_degree ws x <= 2) (x y1 y2 : nat) :
  wire_adjacent ws x y1 ->
  wire_adjacent ws x y2 ->
  y1 <> y2 ->
  forall z, wire_adjacent ws x z -> z = y1 \/ z = y2.
Proof.
  intros H1 H2 H12 z Hz.
  destruct (classic (z = y1)) as [Hz1 | Hz1].
  - left. exact Hz1.
  - destruct (classic (z = y2)) as [Hz2 | Hz2].
    + right. exact Hz2.
    + exfalso.
      assert (H3 : wire_degree ws x >= 3).
      { apply (three_adjacent_degree3 ws x y1 y2 z).
        - exact H1.
        - exact H2.
        - exact Hz.
        - exact H12.
        - intro H. apply Hz1. symmetry. exact H.
        - intro H. apply Hz2. symmetry. exact H. }
      pose proof (Hdeg x) as Hdegx.
      lia.
Qed.

(** The walk from a degree-1 vertex visits only distinct wire-ends, so it has
    at most as many vertices as there are distinct wire-ends. In particular,
    with budget [num_distinct_ends ws] it never stops from exhausting the
    budget: it always stops at a dead end. *)
Lemma walk_len_le_ends (ws : list (nat * nat)) (N : nat) (u : nat)
    (Hdeg : forall x, wire_degree ws x <= 2) (Hdu : wire_degree ws u = 1) :
  length (walk ws N u u) <= num_distinct_ends ws.
Proof.
  set (W := walk ws N u u).
  set (ends := nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
  assert (Hnd : NoDup W). { apply (walk_NoDup ws N u). exact Hdeg. exact Hdu. }
  assert (Hin : incl W ends).
  { intros x Hx.
    apply (walk_ends_in ws N u u).
    - exact (wire_degree1_in_ends ws u Hdu).
    - exact Hx. }
  assert (Hle : length W <= length ends).
  { apply (NoDup_incl_length Hnd Hin). }
  unfold num_distinct_ends.
  exact Hle.
Qed.

(** Boundary crossing: if a list begins in [W] and ends outside [W], then some
    two consecutive elements of the list straddle the boundary — the first in
    [W], the next outside. *)
Lemma list_boundary_crossing (p : list nat) (W : list nat) :
  p <> nil ->
  In (hd 0 p) W ->
  ~ In (last p 0) W ->
  exists a b pre post, p = pre ++ a :: b :: post /\ In a W /\ ~ In b W.
Proof.
  induction p as [|x rest IH]; intros Hne Hhd Hlast.
  - exfalso. apply Hne. reflexivity.
  - destruct rest as [|y rest'].
    + (* x :: rest = [x]: hd 0 = last 0 = x, in W and not in W. *)
      exfalso.
      simpl in Hlast.
      apply Hlast. exact Hhd.
    + (* x :: rest = x :: y :: rest'. *)
      destruct (classic (In y W)) as [HyW | HyW].
      * (* y in W: the crossing (if any) lies in the tail. *)
        assert (Hlastrest : last (y :: rest') 0 = last (x :: y :: rest') 0).
        { simpl. reflexivity. }
        assert (Hlastnotin : ~ In (last (y :: rest') 0) W).
        { intro H. apply Hlast. rewrite <- Hlastrest. exact H. }
        assert (Hrestne : y :: rest' <> nil). { intro H. inversion H. }
        destruct (IH Hrestne HyW Hlastnotin) as [a [b [pre [post (Heq & HaW & HbW)]]]].
        exists a, b, (x :: pre), post.
        split; [rewrite Heq; simpl; reflexivity | split; [exact HaW | exact HbW]].
      * (* y not in W: the crossing is x (in W) to y (not in W). *)
        exists x, y, nil, rest'.
        split; [simpl; reflexivity | split; [exact Hhd | exact HyW]].
Qed.

(** If [x] is in [W] but is not its head, then [x] has a predecessor in [W]. *)
Lemma in_nothead_has_pred (W : list nat) (x : nat) :
  In x W -> x <> hd 0 W -> exists pre a post, W = pre ++ a :: x :: post.
Proof.
  intros Hx Hxne.
  apply in_split in Hx as [pre [post Heq]].
  (* Heq : W = pre ++ x :: post *)
  destruct (classic (pre = nil)) as [Hprenil | Hprene].
  - (* pre = nil: W = x :: post, so hd 0 W = x, contradicting x <> hd 0 W. *)
    exfalso.
    subst pre.
    rewrite Heq in Hxne. simpl in Hxne.
    apply Hxne. reflexivity.
  - (* pre <> nil: pre = pre2 ++ a' :: nil for some a' (its last element). *)
    destruct (exists_last Hprene) as [pre2 [a' Heqpre]].
    exists pre2, a', post.
    rewrite Heq. rewrite Heqpre. rewrite <- app_assoc. simpl. reflexivity.
Qed.

(** If [x] is in [W] but is not its last element, then [x] has a successor in
    [W]. *)
Lemma in_notlast_has_succ (W : list nat) (x : nat) :
  In x W -> x <> last W 0 -> exists pre post, W = pre ++ x :: post /\ post <> nil.
Proof.
  intros Hx Hxne.
  apply in_split in Hx as [pre [post Heq]].
  (* Heq : W = pre ++ x :: post *)
  destruct (classic (post = nil)) as [Hpostnil | Hpostne].
  - (* post = nil: W = pre ++ x :: nil, so last W 0 = x, contradicting x <> last W 0. *)
    exfalso.
    subst post.
    assert (Hlast : last W 0 = x). { rewrite Heq. simpl. apply last_last. }
    apply Hxne. symmetry. exact Hlast.
  - exists pre, post. split; [rewrite Heq; reflexivity | exact Hpostne].
Qed.

(** A degree-1 vertex of the walk that is not the starting leaf must be the
    walk's last element: if it were internal it would have two distinct
    neighbours (its predecessor and successor), raising its degree to 2. *)
Lemma walk_deg1_is_last (ws : list (nat * nat)) (N : nat) (u : nat)
    (Hdeg : forall x, wire_degree ws x <= 2) (Hdu : wire_degree ws u = 1)
    (x : nat) (Hx : In x (walk ws N u u)) (Hxne : x <> u) (Hdx : wire_degree ws x = 1) :
  x = last (walk ws N u u) 0.
Proof.
  set (W := walk ws N u u).
  change (x = last W 0).
  destruct (classic (x = last W 0)) as [Hxlast | Hxne_last].
  - exact Hxlast.
  - (* Hxne_last : x <> last W 0; show x is internal, hence degree >= 2. *)
    assert (Hhd : hd 0 W = u).
    { change (hd 0 (walk ws N u u) = u).
      rewrite (walk_hd ws N u u). simpl. reflexivity. }
    assert (Hps : path_steps ws W). { apply (walk_steps ws N u u). }
    change (In x (walk ws N u u)) in Hx.
    apply in_split in Hx as [pre [post Heq]].
    (* Heq : walk ws N u u = pre ++ x :: post *)
    assert (Hprene : pre <> nil).
    { intro H. subst pre.
      assert (Hhd_x : hd 0 (walk ws N u u) = x).
      { rewrite Heq. simpl. reflexivity. }
      change (hd 0 (walk ws N u u) = u) in Hhd.
      apply Hxne. exact (eq_trans (eq_sym Hhd_x) Hhd). }
    assert (Hpostne : post <> nil).
    { intro H. subst post.
      assert (Hlast : last (walk ws N u u) 0 = x).
      { rewrite Heq. apply last_last. }
      change (x <> last (walk ws N u u) 0) in Hxne_last.
      apply Hxne_last. symmetry. exact Hlast. }
    (* pre is nonempty: x is not the head. *)
    destruct (exists_last Hprene) as [pre2 [apred Heqpre]].
    (* Heqpre : pre = pre2 ++ apred :: nil; apred is x's predecessor. *)
    destruct post as [|asucc post2].
    + (* post = nil: x is the last element, contradicting Hxne_last. *)
      exfalso. apply Hpostne. reflexivity.
    + (* post = asucc :: post2: asucc is x's successor. *)
      assert (Hthree : three_consec (walk ws N u u) apred x asucc).
      { exists pre2, post2.
        rewrite Heq. rewrite Heqpre. rewrite <- app_assoc. simpl. reflexivity. }
      pose proof (walk_no_backtrack ws N u u apred x asucc Hthree) as Hnb.
      destruct Hnb as [_ [_ Hapred_asucc]].
      assert (Hapred_adj : wire_adjacent ws apred x).
      { apply (path_steps_consec ws (walk ws N u u) apred x).
        - exact Hps.
        - exists pre2, (asucc :: post2).
          rewrite Heq. rewrite Heqpre. rewrite <- app_assoc. simpl. reflexivity. }
      assert (Hasucc_adj : wire_adjacent ws x asucc).
      { apply (path_steps_consec ws (walk ws N u u) x asucc).
        - exact Hps.
        - exists pre, post2. rewrite Heq. simpl. reflexivity. }
      pose proof (wire_adjacent_sym ws apred x Hapred_adj) as Hx_apred_adj.
      pose proof (two_adjacent_degree2 ws x apred asucc Hx_apred_adj Hasucc_adj Hapred_asucc) as Hdeg2.
      exfalso.
      lia.
Qed.

(** An endpoint of a wire is one of the (distinct) wire-ends: the search space
    of [next_ws] contains every vertex a wire touches. *)
Lemma wire_adjacent_in_ends (ws : list (nat * nat)) (u v : nat) :
  wire_adjacent ws u v ->
  In v (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
Proof.
  intros H.
  destruct H as [w [Hwin Hwo]].
  assert (Hin : In v (concat (map (fun p => fst p :: snd p :: nil) ws))).
  { apply (In_concat_map (fun p => fst p :: snd p :: nil) ws w v).
    - exact Hwin.
    - destruct Hwo as [Hwo1 | Hwo2].
      + destruct Hwo1 as [Hf Hs].
        subst v. right. left. reflexivity.
      + destruct Hwo2 as [Hf Hs].
        subst v. left. reflexivity. }
  apply (nodup_In Nat.eq_dec) in Hin. exact Hin.
Qed.

(** A degree-1 vertex has at most one neighbour: two distinct neighbours would
    be incident to two distinct wires, raising its degree to 2. *)
Lemma deg1_unique_neighbour (ws : list (nat * nat)) (u : nat)
    (Hdu : wire_degree ws u = 1) (x y : nat) :
  wire_adjacent ws u x ->
  wire_adjacent ws u y ->
  x = y.
Proof.
  intros Hux Huy.
  destruct (classic (x = y)) as [Hxy | Hxy].
  - exact Hxy.
  - exfalso.
    assert (H2 : wire_degree ws u >= 2).
    { apply (two_adjacent_degree2 ws u x y Hux Huy Hxy). }
    lia.
Qed.

(** Removing the head of an append whose second part has at least two elements
    removes it from the first part:
    [tl (pre ++ p :: a :: nil) = tl pre ++ p :: a :: nil]. *)
Lemma tl_app_cons2 (pre : list nat) (p a : nat) :
  pre <> nil ->
  tl (pre ++ p :: a :: nil) = tl pre ++ p :: a :: nil.
Proof.
  induction pre as [|x rest IH]; intros Hpre.
  - exfalso. apply Hpre. reflexivity.
  - simpl. reflexivity.
Qed.

(** The walk stops at its last vertex either because there is no forward
    neighbour (a dead end) or because the budget is exhausted (the walk then
    has [S N] vertices: one per step, plus the start). *)
Lemma walk_last_stop (ws : list (nat * nat)) (N : nat) (prev cur : nat)
    (p a : nat) (pre : list nat)
    (Heq : walk ws N prev cur = pre ++ p :: a :: nil) :
  next_ws ws p a = None \/ length (walk ws N prev cur) = S N.
Proof.
  revert Heq.
  revert prev cur p a pre.
  induction N as [|b IH]; intros prev cur p a pre Heq.
  - (* N = 0: the walk is [cur], of length 1, but pre ++ p :: a :: nil has
       length at least 2. *)
    exfalso.
    simpl in Heq.
    pose proof (f_equal (fun l : list nat => length l) Heq) as Hl.
    simpl in Hl.
    rewrite length_app in Hl.
    simpl in Hl.
    lia.
  - (* N = S b. *)
    destruct (next_ws ws prev cur) as [nxt | ] eqn:Hnxt.
    + (* Some nxt: the walk continues as [cur :: walk ws b cur nxt]. *)
      simpl in Heq. rewrite Hnxt in Heq. simpl in Heq.
      destruct pre as [|q pre'].
      * (* pre = nil: cur = p, and the tail walk is [a :: nil]. *)
        injection Heq as Hcur Htail. subst p.
        (* Htail : walk ws b cur nxt = a :: nil *)
        destruct b as [|b'].
        -- (* b = 0: the walk took its only step; length W = 2 = S N. *)
           right.
           assert (Hl0 : walk ws (S 0) prev cur = cur :: nxt :: nil).
           { simpl. rewrite Hnxt. simpl. reflexivity. }
           rewrite Hl0. simpl. reflexivity.
        -- (* b = S b': the tail walk stopped immediately at [nxt]. *)
           destruct (next_ws ws cur nxt) as [nxt2 | ] eqn:Hnxt2.
           --- (* Some nxt2: the tail walk is [nxt :: _], not [a :: nil]. *)
               exfalso.
               simpl in Htail.
               rewrite Hnxt2 in Htail. simpl in Htail.
               injection Htail as Hnxta Hwalknil.
               assert (Hne : walk ws b' nxt nxt2 <> nil).
               { intro H.
                 rewrite (walk_hd ws b' nxt nxt2) in H.
                 simpl in H. inversion H. }
               apply Hne. exact Hwalknil.
           --- (* None: the tail walk is [nxt :: nil], so a = nxt and
                 next_ws ws p a = next_ws ws cur nxt = None. *)
               simpl in Htail.
               rewrite Hnxt2 in Htail. simpl in Htail.
               injection Htail as Ha. subst a.
               left. exact Hnxt2.
      * (* pre = q :: pre': cur = q, and the tail walk is [pre' ++ p :: a :: nil]. *)
        injection Heq as Hcur Htail. subst cur.
        (* Htail : walk ws b q nxt = pre' ++ p :: a :: nil *)
        apply (IH q nxt) in Htail as [Hnone | Hlen].
        -- left. exact Hnone.
        -- right.
          assert (Hl0 : walk ws (S b) prev q = q :: walk ws b q nxt).
          { simpl. rewrite Hnxt. simpl. reflexivity. }
          rewrite Hl0. simpl.
          rewrite Hlen.
          reflexivity.
    + (* None: the walk is [cur], of length 1, contradiction. *)
      exfalso.
      simpl in Heq. rewrite Hnxt in Heq. simpl in Heq.
      pose proof (f_equal (fun l : list nat => length l) Heq) as Hl.
      simpl in Hl.
      rewrite length_app in Hl.
      simpl in Hl.
      lia.
Qed.

(** When the walk's length does not exceed its budget, the walk cannot have
    stopped from exhausting the budget: it stopped at a dead end, so the last
    vertex (with its predecessor in the walk) has no forward neighbour. *)
Lemma walk_last_next_none (ws : list (nat * nat)) (N : nat) (prev cur : nat)
    (p a : nat) (pre : list nat)
    (Heq : walk ws N prev cur = pre ++ p :: a :: nil)
    (Hlen : length (walk ws N prev cur) <= N) :
  next_ws ws p a = None.
Proof.
  intros.
  pose proof (walk_last_stop ws N prev cur p a pre Heq) as Hstop.
  destruct Hstop as [Hnone | Hlen2].
  - exact Hnone.
  - exfalso.
    lia.
Qed.

(** The walk from a degree-1 vertex, given a budget of [num_distinct_ends ws],
    reaches every vertex connected to it. Under a maximum degree of 2 the walk
    follows the unique path out of [u] and cannot stop before the end of the
    component: a boundary crossing of the walk would put a neighbour of a walk
    vertex outside the walk, which no position (head, internal, last) allows. *)
Lemma walk_coverage (ws : list (nat * nat)) (u : nat)
    (Hdeg : forall x, wire_degree ws x <= 2) (Hdu : wire_degree ws u = 1)
    (v : nat) (Hv : wire_connected ws u v) :
  In v (walk ws (num_distinct_ends ws) u u).
Proof.
  set (N := num_distinct_ends ws).
  set (W := walk ws N u u).
  change (In v W).
  destruct (classic (In v W)) as [HvW | HvW].
  - exact HvW.
  - (* v not in W: the path from u to v crosses the boundary of W, but no
       vertex of W has a neighbour outside W. *)
    assert (Hps : exists ps, ps <> nil /\ path_steps ws ps /\ hd 0 ps = u /\ last ps 0 = v).
    { apply (rtc_path ws u v). exact Hv. }
    destruct Hps as [ps [Hpsne [Hpsps [Hhdps Hlastps]]]].
    assert (HhdW : hd 0 W = u).
    { change (hd 0 (walk ws N u u) = u).
      rewrite (walk_hd ws N u u). simpl. reflexivity. }
    assert (Huin : In u W).
    { change (In u (walk ws N u u)).
      rewrite (walk_hd ws N u u). left. reflexivity. }
    assert (Hcross : exists a b pre post, ps = pre ++ a :: b :: post /\ In a W /\ ~ In b W).
    { apply (list_boundary_crossing ps W).
      - exact Hpsne.
      - rewrite Hhdps. change (In u (walk ws N u u)).
        rewrite (walk_hd ws N u u). left. reflexivity.
      - intro H. apply HvW. rewrite Hlastps in H. exact H. }
    destruct Hcross as [a [b [pre [post (Hpsab & HaW & HbW)]]]].
    assert (Hab : wire_adjacent ws a b).
    { apply (path_steps_consec ws ps a b).
      - exact Hpsps.
      - exists pre, post. exact Hpsab. }
    assert (Hps : path_steps ws W).
    { change (path_steps ws (walk ws N u u)). apply (walk_steps ws N u u). }
    assert (Hnd : NoDup W).
    { apply (walk_NoDup ws N u). exact Hdeg. exact Hdu. }
    (* a is in W; case-split on its position in W. *)
    destruct (classic (a = hd 0 W)) as [Hahead | Hahead].
    + (* a = hd W = u: b is a neighbour of u, but u's only neighbour (other
         than itself) is the walk's first step, which lies in W. *)
      rewrite HhdW in Hahead.
      subst a.
      assert (Hub : u <> b).
      { intro H. subst b. apply HbW. exact Huin. }
      apply in_split in Huin as [preu [postu Hequ]].
      (* Hequ : W = preu ++ u :: postu; u = hd W, so preu = nil. *)
      assert (Hupreu : ~ In u preu).
      { intro H.
        assert (Hnd' : NoDup (preu ++ u :: postu)).
        { rewrite <- Hequ. exact Hnd. }
        apply (NoDup_remove_2 preu postu u Hnd').
        apply in_or_app. left. exact H. }
      assert (Hprenil : preu = nil).
      { destruct preu as [|p preu'].
        - reflexivity.
        - assert (Hhdpre : hd 0 W = p).
          { rewrite Hequ. simpl. reflexivity. }
          rewrite Hhdpre in HhdW.
          exfalso.
          apply Hupreu.
          rewrite HhdW. left. reflexivity. }
      subst preu.
      (* Hequ : W = u :: postu. *)
      destruct (classic (postu = nil)) as [Hpostnil | Hpostne].
      * (* W = [u]: the walk stopped at u immediately, so next_ws ws u u = None. *)
        assert (HNpos : N > 0).
        { unfold N. unfold num_distinct_ends.
          pose proof (wire_degree1_in_ends ws u Hdu) as Hin.
          destruct (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))) as [|x xs].
          - exfalso.
            inversion Hin.
          - simpl. lia. }
        assert (Hnone : next_ws ws u u = None).
        { destruct N as [|N'].
          - exfalso. lia.
          - assert (Hwalk : walk ws (S N') u u = u :: nil).
            { change (W = u :: nil).
              rewrite Hequ. subst postu. simpl. reflexivity. }
            destruct (next_ws ws u u) as [nxt | ] eqn:Hnxt.
            ++ exfalso.
               change (match (next_ws ws u u) with
                       | None => u :: nil
                       | Some nxt' => u :: walk ws N' u nxt'
                       end = u :: nil) in Hwalk.
               rewrite Hnxt in Hwalk. simpl in Hwalk.
               injection Hwalk as Hwalknil.
               assert (Hne : walk ws N' u nxt <> nil).
               { intro H.
                 rewrite (walk_hd ws N' u nxt) in H.
                 simpl in H. inversion H. }
               apply Hne. exact Hwalknil.
            ++ reflexivity. }
        (* b satisfies the next_ws predicate at (u, u), so next_ws <> None. *)
        set (ends := nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
        set (P := fun x =>
          classic_bool (wire_adjacent ws u x)
          && negb (Nat.eqb x u)
          && negb (Nat.eqb x u)).
        assert (Hbends : In b ends).
        { apply (wire_adjacent_in_ends ws u b). exact Hab. }
        assert (Hbp : P b = true).
        { unfold P.
          assert (Hconn : classic_bool (wire_adjacent ws u b) = true).
          { apply (proj2 (classic_bool_spec (wire_adjacent ws u b))). exact Hab. }
          assert (Hnu : negb (Nat.eqb b u) = true).
          { apply (proj2 (negb_true_iff (Nat.eqb b u))).
            destruct (Nat.eqb b u) eqn:Hqb.
            - exfalso. apply Hub. apply (proj1 (Nat.eqb_eq b u)) in Hqb.
              symmetry. exact Hqb.
            - reflexivity. }
          rewrite Hconn, Hnu. simpl. reflexivity. }
        assert (Hsome : next_ws ws u u <> None).
        { unfold next_ws. simpl.
          apply (find_first_exists_notNone ends P).
          exists b. split; [exact Hbends | exact Hbp]. }
        exfalso.
        apply Hsome. exact Hnone.
      * (* W = u :: s' :: rest': the walk moved to s', u's neighbour. *)
        destruct postu as [|s' rest'].
        -- (* postu = nil contradicts Hpostne. *)
           exfalso. apply Hpostne. reflexivity.
        -- (* postu = s' :: rest'. *)
           assert (Hus : wire_adjacent ws u s').
           { apply (path_steps_consec ws W u s').
             - exact Hps.
             - exists nil, rest'.
               rewrite Hequ. simpl. reflexivity. }
           (* b and s' are both neighbours of u; u has degree 1, so b = s'. *)
           assert (Hbs : b = s').
           { apply (deg1_unique_neighbour ws u Hdu b s').
             - exact Hab.
             - exact Hus. }
           subst b.
           exfalso. apply HbW.
           rewrite Hequ. simpl.
           simpl. right. simpl. left. reflexivity.
    + (* a <> hd W. *)
      destruct (classic (a = last W 0)) as [Halast | Halast].
      * (* a = last W: the walk's dead end. *)
        assert (HWnd : W <> nil).
        { intro H.
          rewrite H in HaW. simpl in HaW. exact HaW. }
        destruct (exists_last HWnd) as [l' [a' HeqW]].
        (* HeqW : W = l' ++ a' :: nil; a' is the last element of W. *)
        assert (Ha'a : a' = a).
        { assert (Hla : last W 0 = a').
          { rewrite HeqW. apply last_last. }
          exact (eq_trans (eq_sym Hla) (eq_sym Halast)). }
        subst a'.
        (* HeqW : W = l' ++ a :: nil *)
        assert (Hl'ne : l' <> nil).
        { intro H.
          subst l'.
          rewrite HeqW in Hahead.
          simpl in Hahead.
          apply Hahead. reflexivity. }
        destruct (exists_last Hl'ne) as [l'' [p Heql']].
        (* Heql' : l' = l'' ++ p :: nil; p is a's predecessor in W. *)
        assert (HeqW2 : W = l'' ++ p :: a :: nil).
        { rewrite HeqW. rewrite Heql'. rewrite <- app_assoc. simpl. reflexivity. }
        (* p ~ a: consecutive in W. *)
        assert (Hpa : wire_adjacent ws p a).
        { apply (path_steps_consec ws W p a).
          - exact Hps.
          - exists l'', nil.
            rewrite HeqW2. simpl. reflexivity. }
        (* b ~ a, b <> p (b not in W, p in W), b <> a (b not in W, a in W). *)
        assert (Hpb : p <> b).
        { intro H.
          subst b.
          apply HbW.
          rewrite HeqW2.
          apply in_or_app. right. apply in_eq. }
        assert (Hba : b <> a).
        { intro H.
          subst b.
          apply HbW.
          rewrite HeqW2.
          apply in_or_app. right. apply in_cons. left. reflexivity. }
        (* b satisfies the next_ws predicate at (p, a), so the walk could not
           have stopped at a from a dead end. *)
        set (ends := nodup_nat (concat (map (fun q => fst q :: snd q :: nil) ws))).
        set (P := fun x =>
          classic_bool (wire_adjacent ws a x)
          && negb (Nat.eqb x p)
          && negb (Nat.eqb x a)).
        assert (Hbends : In b ends).
        { apply (wire_adjacent_in_ends ws a b). exact Hab. }
        assert (Hbp : P b = true).
        { unfold P.
          assert (Hconn : classic_bool (wire_adjacent ws a b) = true).
          { apply (proj2 (classic_bool_spec (wire_adjacent ws a b))). exact Hab. }
          assert (Hnp : negb (Nat.eqb b p) = true).
          { apply (proj2 (negb_true_iff (Nat.eqb b p))).
            destruct (Nat.eqb b p) eqn:Hqb.
            - exfalso. apply Hpb. apply (proj1 (Nat.eqb_eq b p)) in Hqb. symmetry. exact Hqb.
            - reflexivity. }
          assert (Hna : negb (Nat.eqb b a) = true).
          { apply (proj2 (negb_true_iff (Nat.eqb b a))).
            destruct (Nat.eqb b a) eqn:Hqb.
            - exfalso. apply Hba. apply (proj1 (Nat.eqb_eq b a)) in Hqb. exact Hqb.
            - reflexivity. }
          rewrite Hconn, Hnp, Hna. simpl. reflexivity. }
        assert (Hsome : next_ws ws p a <> None).
        { unfold next_ws. simpl.
          apply (find_first_exists_notNone ends P).
          exists b. split; [exact Hbends | exact Hbp]. }
        (* But the walk stopped at a: with budget num_distinct_ends it cannot
           have exhausted the budget, so it stopped at a dead end. *)
        assert (Hlen : length W <= N).
        { change (length (walk ws N u u) <= num_distinct_ends ws).
          apply (walk_len_le_ends ws N u).
          - exact Hdeg.
          - exact Hdu. }
        assert (Hnone : next_ws ws p a = None).
        { change (walk ws N u u = l'' ++ p :: a :: nil) in HeqW2.
          apply (walk_last_next_none ws N u u p a l'').
          - exact HeqW2.
          - exact Hlen. }
        exfalso.
        apply Hsome. exact Hnone.
      * (* a is internal: a <> hd W and a <> last W. *)
        apply in_split in HaW as [prei [posti Heqi]].
        (* Heqi : W = prei ++ a :: posti *)
        assert (Hprene : prei <> nil).
        { intro H.
          subst prei.
          rewrite Heqi in Hahead. simpl in Hahead.
          apply Hahead. reflexivity. }
        assert (Hpostne : posti <> nil).
        { intro H.
          subst posti.
          rewrite Heqi in Halast.
          rewrite (last_app_cons prei a nil Hprene) in Halast.
          simpl in Halast.
          apply Halast. reflexivity. }
        (* a is internal: predecessor and successor. *)
        destruct (exists_last Hprene) as [pre2 [apred Heqpre]].
        (* Heqpre : prei = pre2 ++ apred :: nil *)
        destruct posti as [|asucc post2].
        -- (* posti = nil contradicts Hpostne. *)
           exfalso. apply Hpostne. reflexivity.
        -- (* posti = asucc :: post2: asucc is a's successor. *)
        assert (Hthree : three_consec W apred a asucc).
        { exists pre2, post2.
          rewrite Heqi. rewrite Heqpre. rewrite <- app_assoc. simpl. reflexivity. }
        pose proof (walk_no_backtrack ws N u u apred a asucc Hthree) as Hnb.
        destruct Hnb as [_ [_ Hapred_asucc]].
        assert (Hapred_a : wire_adjacent ws apred a).
        { apply (path_steps_consec ws W apred a).
          - exact Hps.
          - exists pre2, (asucc :: post2).
            rewrite Heqi. rewrite Heqpre. rewrite <- app_assoc. simpl. reflexivity. }
        assert (Hasucc_a : wire_adjacent ws a asucc).
        { apply (path_steps_consec ws W a asucc).
          - exact Hps.
          - exists prei, post2. rewrite Heqi. simpl. reflexivity. }
        pose proof (wire_adjacent_sym ws apred a Hapred_a) as Ha_apred.
        (* Under max degree 2, a's only neighbours are apred and asucc. *)
        pose proof (maxdeg2_two_neighbours ws Hdeg a apred asucc Ha_apred Hasucc_a Hapred_asucc) as Honly.
        destruct (Honly b Hab) as [Hbapred | Hbasucc].
        --- (* b = apred, in W. *)
           exfalso. apply HbW.
           rewrite Heqi. rewrite Heqpre. rewrite <- app_assoc. simpl.
           apply in_or_app. right. simpl. left. symmetry. exact Hbapred.
        --- (* b = asucc, in W. *)
           exfalso. apply HbW.
           rewrite Heqi.
           apply in_or_app. right. simpl. right. simpl. left. symmetry. exact Hbasucc.
Qed.

(** In the walk from a degree-1 vertex, there is at most one degree-1 vertex
    other than the start: any such vertex must be the walk's last element, and
    the last element is unique. *)
Lemma unique_leaf (ws : list (nat * nat)) (u : nat)
    (Hdeg : forall x, wire_degree ws x <= 2) (Hdu : wire_degree ws u = 1)
    (v w : nat)
    (Hv : In v (walk ws (num_distinct_ends ws) u u))
    (Hw : In w (walk ws (num_distinct_ends ws) u u))
    (Hvu : v <> u)
    (Hwu : w <> u)
    (Hdv : wire_degree ws v = 1)
    (Hdw : wire_degree ws w = 1) :
  v = w.
Proof.
  set (W := walk ws (num_distinct_ends ws) u u).
  change (In v W) in Hv.
  change (In w W) in Hw.
  assert (Hvl : v = last W 0).
  { apply (walk_deg1_is_last ws (num_distinct_ends ws) u Hdeg Hdu v).
    - exact Hv.
    - exact Hvu.
    - exact Hdv. }
  assert (Hwl : w = last W 0).
  { apply (walk_deg1_is_last ws (num_distinct_ends ws) u Hdeg Hdu w).
    - exact Hw.
    - exact Hwu.
    - exact Hdw. }
  subst v.
  symmetry. exact Hwl.
Qed.

(** Characterization of the wires emitted by [wire_tr_reduct] (the converse of
    [wire_tr_reduct_canonical]): an emitted pair [(a, b)] satisfies [a < b],
    both ends have degree 1, and the ends are [wire_connected]. Together with
    [wire_tr_reduct_canonical] this pins down the output exactly: it is the set
    of canonical pairs of connected degree-1 vertices. *)
Lemma wire_tr_reduct_char (ws : list (nat * nat)) (a b : nat) :
  In (a, b) (wire_tr_reduct ws) ->
  a < b /\ wire_degree ws a = 1 /\ wire_degree ws b = 1 /\ wire_connected ws a b.
Proof.
  intros H.
  unfold wire_tr_reduct in H.
  simpl in H.
  apply in_flat_map in H as [u [Hu Hv]].
  apply in_map_iff in Hv as [v [Hvpe Hvf]].
  injection Hvpe as Ha Hb. subst a b.
  apply filter_In in Hvf as [Hvend Hpred].
  (* Hpred : (Nat.ltb u v) && (Nat.eqb (wire_degree ws u) 1)
              && (Nat.eqb (wire_degree ws v) 1)
              && (classic_bool (wire_connected ws u v)) = true.
     [&&] is left-associative, so peel off the last operand first. *)
  apply (proj1 (andb_true_iff _ _)) in Hpred as [Hmid HD].
  apply (proj1 (andb_true_iff _ _)) in Hmid as [HAB HC].
  apply (proj1 (andb_true_iff _ _)) in HAB as [HA HB].
  (* HA : Nat.ltb u v = true. HB : Nat.eqb (wire_degree ws u) 1 = true.
     HC : Nat.eqb (wire_degree ws v) 1 = true.
     HD : classic_bool (wire_connected ws u v) = true. *)
  split.
  - apply Nat.ltb_lt in HA. exact HA.
  - split.
    + apply (proj1 (Nat.eqb_eq _ _)) in HB. exact HB.
    + split.
      * apply (proj1 (Nat.eqb_eq _ _)) in HC. exact HC.
      * apply (proj1 (classic_bool_spec _)) in HD. exact HD.
Qed.

(** Generalised [NoDup] fact behind [tr_reduct_nodup]. The block for a vertex
    [u] is [map (fun v => (u, v)) (filter (fun v => P u v) E)]: pairs [(u, v)]
    with [v] drawn from a fixed ambient list [E]. The [flat_map] ranges over a
    (possibly different) list [D] of first components. The block for [u] depends
    only on [E], not on [D], which is what makes the induction on [D] go
    through: the tail blocks are unchanged when the head is peeled off. The
    result is [NoDup] because (i) each block is an injective [map] over a
    [NoDup] filter, (ii) the tail is [NoDup] by the induction hypothesis, and
    (iii) the head block is disjoint from the tail: an element of the head block
    has first component [u], while an element of the tail has first component in
    [D'], and [u] is not in [D'] (by [NoDup D]). *)
Lemma tr_reduct_nodup_aux (P : nat -> nat -> bool) (E D : list nat)
      (HndE : NoDup E) (HndD : NoDup D)
      (Hsub : forall u, In u D -> In u E) :
  NoDup (flat_map (fun u => map (fun v => (u, v)) (filter (fun v => P u v) E)) D).
Proof.
  induction D as [|u D' IH]; simpl.
  - apply NoDup_nil.
  - apply NoDup_app.
    + (* The head block is [NoDup]: an injective [map] over a [NoDup] filter. *)
      apply (@NoDup_map_NoDup_ForallPairs nat (nat * nat) (fun v => (u, v)) (filter (fun v => P u v) E)).
      * intros v1 v2 _ _. intro Heq. injection Heq as H. exact H.
      * apply NoDup_filter. exact HndE.
    + (* The tail is [NoDup] by the induction hypothesis. *)
      apply IH.
      * exact (proj2 ((proj1 (NoDup_cons_iff u D')) HndD)).
      * intros u0 Hu0. apply Hsub. right. exact Hu0.
    + (* The head block is disjoint from the tail: an element of the head block
         has first component [u]; an element of the tail has first component in
         [D']; but [u] is not in [D']. *)
      intros x Hx Hx'.
      apply (proj1 (in_map_iff (fun v => (u, v)) (filter (fun v => P u v) E) x)) in Hx as [v [Hxv HvE]].
      apply (proj1 (in_flat_map (fun u => map (fun v => (u, v)) (filter (fun v => P u v) E)) D' x)) in Hx' as [u0 [Hu0D Hx'u0]].
      apply (proj1 (in_map_iff (fun v => (u0, v)) (filter (fun v => P u0 v) E) x)) in Hx'u0 as [v' [Hx'v' Hv'E]].
      subst x.
      injection Hx'v' as Hueq Hveq.
      subst u0.
      exfalso.
      apply (proj1 ((proj1 (NoDup_cons_iff u D')) HndD)).
      exact Hu0D.
Qed.

(** The output of [wire_tr_reduct] is [NoDup]: no pair is emitted twice. This is
    [tr_reduct_nodup_aux] with the ambient list [E] and the first-component list
    [D] both instantiated to the [NoDup] list of distinct wire-ends. *)
Lemma tr_reduct_nodup (ws : list (nat * nat)) : NoDup (wire_tr_reduct ws).
Proof.
  set (out := wire_tr_reduct ws).
  unfold out.
  set (D := nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))).
  set (P := fun (u v : nat) =>
    (Nat.ltb u v)
    && (Nat.eqb (wire_degree ws u) 1)
    && (Nat.eqb (wire_degree ws v) 1)
    && (classic_bool (wire_connected ws u v))).
  change (NoDup (flat_map (fun u => map (fun v => (u, v)) (filter (fun v => P u v) D)) D)).
  apply (tr_reduct_nodup_aux P D D).
  - apply NoDup_nodup.
  - apply NoDup_nodup.
  - intros u Hu. exact Hu.
Qed.

(** In a graph of maximum degree 2, two distinct degree-1 vertices that are both
    connected to a fixed degree-1 vertex [u] coincide: the connected component
    of [u] is a path, and a path has at most two degree-1 endpoints, so there is
    at most one degree-1 vertex (other than [u]) in [u]'s component. This is
    [unique_leaf] restated in terms of [wire_connected] (via [walk_coverage]). *)
Lemma deg1_same_component_unique (ws : list (nat * nat))
    (Hdeg : forall x, wire_degree ws x <= 2) (u v w : nat)
    (Hdu : wire_degree ws u = 1) (Hdv : wire_degree ws v = 1) (Hdw : wire_degree ws w = 1)
    (Huv : wire_connected ws u v) (Huw : wire_connected ws u w)
    (Hvu : v <> u) (Hwu : w <> u) :
  v = w.
Proof.
  apply (unique_leaf ws u Hdeg Hdu v w).
  - apply (walk_coverage ws u Hdeg Hdu v). exact Huv.
  - apply (walk_coverage ws u Hdeg Hdu w). exact Huw.
  - exact Hvu.
  - exact Hwu.
  - exact Hdv.
  - exact Hdw.
Qed.

(** Two distinct wires emitted by [wire_tr_reduct] (under a maximum degree of 2)
    share no end. If an end [a] of [(u1, v1)] were also an end of [(u2, v2)], the
    degree-1 / connectivity characterization ([wire_tr_reduct_char]) together with
    [deg1_same_component_unique] would force the two wires to coincide. The four
    cases are which end of the first wire equals which end of the second. *)
Lemma block_disjoint (ws : list (nat * nat))
    (Hdeg : forall x, wire_degree ws x <= 2)
    (p p' : nat * nat)
    (Hp : In p (wire_tr_reduct ws)) (Hp' : In p' (wire_tr_reduct ws)) (Hne : p <> p') :
  forall a, In a (fst p :: snd p :: nil) -> ~ In a (fst p' :: snd p' :: nil).
Proof.
  destruct p as [u1 v1]. destruct p' as [u2 v2].
  apply (wire_tr_reduct_char ws u1 v1) in Hp as [H11 [Hd11 [Hd12 Hc1]]].
  apply (wire_tr_reduct_char ws u2 v2) in Hp' as [H21 [Hd21 [Hd22 Hc2]]].
  intro a. intros Ha1 Ha2.
  simpl in Ha1, Ha2.
  destruct Ha1 as [Ha1u | Ha1v].
  - (* a = u1 *)
    subst a.
    destruct Ha2 as [Ha2u | Ha2v].
    + (* a = u1 = u2: v1 and v2 are both the unique other degree-1 end of
         u1's component, so v1 = v2 and the wires coincide. *)
      subst u2.
      assert (Hv1ne : v1 <> u1). { intro H. subst v1. lia. }
      assert (Hv2ne : v2 <> u1). { intro H. subst v2. lia. }
      assert (Hv12 : v1 = v2).
      { apply (deg1_same_component_unique ws Hdeg u1 v1 v2).
        - exact Hd11.
        - exact Hd12.
        - exact Hd22.
        - exact Hc1.
        - exact Hc2.
        - exact Hv1ne.
        - exact Hv2ne. }
      subst v2.
      exfalso. apply Hne. reflexivity.
    + (* a = u1 = v2: u2, u1, v1 are three degree-1 vertices in a chain
         u2 ~ u1 ~ v1, forcing u2 = v1 and hence u2 < u1 < v1 = u2. *)
      destruct Ha2v as [Ha2v_eq | Hnil2].
      * subst v2.
        assert (Hu2ne : u2 <> u1). { intro H. subst u2. lia. }
        assert (Hv1ne : v1 <> u1). { intro H. subst v1. lia. }
        assert (Hu2v1 : u2 = v1).
        { apply (deg1_same_component_unique ws Hdeg u1 u2 v1).
          - exact Hd11.
          - exact Hd21.
          - exact Hd12.
          - apply (wire_connected_sym ws u2 u1). exact Hc2.
          - exact Hc1.
          - exact Hu2ne.
          - exact Hv1ne. }
        subst u2.
        exfalso. lia.
      * inversion Hnil2.
  - (* a = v1 *)
    destruct Ha1v as [Ha1v_eq | Hnil1].
    + subst a.
      destruct Ha2 as [Ha2u | Ha2v].
      * (* a = v1 = u2: u1, u2, v2 are three degree-1 vertices in a chain
           u1 ~ u2 ~ v2, forcing u1 = v2 and hence u1 < u2 < v2 = u1. *)
        subst u2.
        assert (Hu1ne : u1 <> v1). { intro H. subst u1. lia. }
        assert (Hv2ne : v2 <> v1). { intro H. subst v2. lia. }
        assert (Hu1v2 : u1 = v2).
        { apply (deg1_same_component_unique ws Hdeg v1 u1 v2).
          - exact Hd12.
          - exact Hd11.
          - exact Hd22.
          - apply (wire_connected_sym ws u1 v1). exact Hc1.
          - exact Hc2.
          - exact Hu1ne.
          - exact Hv2ne. }
        subst u1.
        exfalso. lia.
      * (* a = v1 = v2: u1 and u2 are both the unique other degree-1 end of
           v1's component, so u1 = u2 and the wires coincide. *)
        destruct Ha2v as [Ha2v_eq | Hnil2].
        -- subst v2.
           assert (Hu1ne : u1 <> v1). { intro H. subst u1. lia. }
           assert (Hu2ne : u2 <> v1). { intro H. subst u2. lia. }
           assert (Hu12 : u1 = u2).
           { apply (deg1_same_component_unique ws Hdeg v1 u1 u2).
             - exact Hd12.
             - exact Hd11.
             - exact Hd21.
             - apply (wire_connected_sym ws u1 v1). exact Hc1.
             - apply (wire_connected_sym ws u2 v1). exact Hc2.
             - exact Hu1ne.
             - exact Hu2ne. }
           subst u2.
           exfalso. apply Hne. reflexivity.
        -- inversion Hnil2.
    + inversion Hnil1.
Qed.

(** Ordered pairwise disjointness of a mapped list (a general list fact used by
    [wire_tr_reduct_wf]): if [l] has no duplicates and the blocks [f a] of
    distinct elements of [l] are disjoint, then the blocks of [map f l] are
    pairwise disjoint in the ordered sense ([ForallOrdPairs]). *)
Lemma ForallOrdPairs_map_disjoint [A B] (f : A -> list B) (l : list A)
    (Hnd : NoDup l)
    (Hdisj : forall a b, In a l -> In b l -> a <> b -> forall x, In x (f a) -> ~ In x (f b)) :
  ForallOrdPairs (fun l1 l2 => forall a, In a l1 -> ~ In a l2) (map f l).
Proof.
  set (R := fun (l1 l2 : list B) => forall a, In a l1 -> ~ In a l2).
  change (ForallOrdPairs R (map f l)).
  induction l as [|a l IH]; simpl.
  - apply FOP_nil.
  - apply FOP_cons.
    + (* Forall (R (f a)) (map f l) *)
      apply (proj2 (@Forall_forall (list B) (R (f a)) (map f l))).
      intro b. intro Hb.
      apply (proj1 (in_map_iff f l b)) in Hb as [b' [Hbfb Hbin]].
      rewrite <- Hbfb.
      intro x. intro Hx. intro Hxb.
      assert (Hne : a <> b').
      { intro H. subst b'.
        apply (proj1 ((proj1 (NoDup_cons_iff a l)) Hnd)).
        exact Hbin. }
      exact ((Hdisj a b' (or_introl eq_refl) (or_intror Hbin) Hne x Hx) Hxb).
    + (* ForallOrdPairs R (map f l) *)
      apply IH.
      * exact (proj2 ((proj1 (NoDup_cons_iff a l)) Hnd)).
      * intros a0 b Ha0 Hb Hne x Hx.
        exact (Hdisj a0 b (or_intror Ha0) (or_intror Hb) Hne x Hx).
Qed.

(** Well-definedness of the transitive reduction: under a maximum degree of 2,
    the flattened ends of the emitted wires are [NoDup] — no end is shared by two
    emitted wires and no emitted wire is a self-loop. Each emitted block
    [(u, v)] has [u < v] (so [u <> v]), and distinct emitted blocks are disjoint
    ([block_disjoint]). *)
Lemma wire_tr_reduct_wf (ws : list (nat * nat))
    (Hdeg : forall x, wire_degree ws x <= 2) :
  NoDup (concat (map (fun p => fst p :: snd p :: nil) (wire_tr_reduct ws))).
Proof.
  set (out := wire_tr_reduct ws).
  set (block := fun p => fst p :: snd p :: nil).
  change (NoDup (concat (map block out))).
  apply NoDup_concat.
  - (* Each block is [NoDup]: [u < v] so [u <> v]. *)
    apply (proj2 (@Forall_forall (list nat) (@NoDup nat) (map block out))).
    intro b'. intro Hb'.
    apply (proj1 (in_map_iff block out b')) in Hb' as [p [Hb'p' Hp'in]].
    rewrite <- Hb'p'.
    destruct p as [u v].
    apply (wire_tr_reduct_char ws u v) in Hp'in as [Huv [Hdu [Hdv Hconn]]].
    simpl.
    apply (proj2 (NoDup_cons_iff u (v :: nil))).
    split.
    + intro H. destruct H as [Huv_eq | Hnil].
      * subst u. lia.
      * inversion Hnil.
    + apply NoDup_cons.
      * intro H. inversion H.
      * apply NoDup_nil.
  - (* Distinct blocks are disjoint. *)
    apply (ForallOrdPairs_map_disjoint block out).
    + apply tr_reduct_nodup.
    + intros p q Hp Hq Hne x Hx.
      pose proof (block_disjoint ws Hdeg p q) Hp Hq Hne x Hx as Hc.
      exact Hc.
Qed.

(** A [NoDup] list contains any given element at most once (counted with
    [count_occ]). A general list fact used by the matching lemmas below. *)
Lemma NoDup_count_occ_le1 (l : list nat) (x : nat) :
  NoDup l -> count_occ Nat.eq_dec l x <= 1.
Proof.
  induction l as [|a l IH]; simpl; intro Hnd.
  - lia.
  - destruct (Nat.eq_dec a x) as [Ha | Ha].
    + subst a.
      apply Nat.succ_le_mono.
      assert (H : ~ In x l).
      { intro Hx.
        apply (proj1 ((proj1 (NoDup_cons_iff x l)) Hnd)).
        exact Hx. }
      rewrite (proj1 (count_occ_not_In Nat.eq_dec l x) H).
      lia.
    + apply IH.
      exact (proj2 ((proj1 (NoDup_cons_iff a l)) Hnd)).
Qed.

(** The occurrence count of [x] in a [concat] is at least its count in any one
    sublist. A general list fact used by the matching lemmas. *)
Lemma count_occ_concat_ge (L : list (list nat)) (x : nat) (b : list nat)
    (Hb : In b L) :
  count_occ Nat.eq_dec (concat L) x >= count_occ Nat.eq_dec b x.
Proof.
  induction L as [|a L IH].
  - inversion Hb.
  - simpl.
    destruct Hb as [Hba | HbL].
    + (* b = a *)
      subst b.
      rewrite (count_occ_app Nat.eq_dec a (concat L) x).
      lia.
    + (* b in L *)
      rewrite (count_occ_app Nat.eq_dec a (concat L) x).
      pose proof (IH HbL) as HIH.
      lia.
Qed.

(** The occurrence count of [x] in a [concat] is at least the sum of its counts
    in two distinct sublists. A general list fact used by the matching lemmas. *)
Lemma count_occ_concat_two (L : list (list nat)) (x : nat) (b1 b2 : list nat)
    (Hb1 : In b1 L) (Hb2 : In b2 L) (Hne : b1 <> b2) :
  count_occ Nat.eq_dec (concat L) x >= count_occ Nat.eq_dec b1 x + count_occ Nat.eq_dec b2 x.
Proof.
  induction L as [|a L IH].
  - inversion Hb1.
  - simpl.
    destruct Hb1 as [Hb1a | Hb1L].
    + (* b1 = a *)
      subst b1.
      destruct Hb2 as [Hb2a | Hb2L].
      * (* b2 = a *)
        exfalso. exact (Hne Hb2a).
      * (* b2 in L *)
        rewrite (count_occ_app Nat.eq_dec a (concat L) x).
        assert (Hge : count_occ Nat.eq_dec (concat L) x >= count_occ Nat.eq_dec b2 x).
        { apply count_occ_concat_ge. exact Hb2L. }
        lia.
    + (* b1 in L *)
      destruct Hb2 as [Hb2a | Hb2L].
      * (* b2 = a *)
        subst b2.
        rewrite (count_occ_app Nat.eq_dec a (concat L) x).
        assert (Hge : count_occ Nat.eq_dec (concat L) x >= count_occ Nat.eq_dec b1 x).
        { apply count_occ_concat_ge. exact Hb1L. }
        lia.
      * (* b2 in L *)
        rewrite (count_occ_app Nat.eq_dec a (concat L) x).
        pose proof (IH Hb1L Hb2L) as HIH.
        lia.
Qed.

(** In a wire-list whose flattened ends are [NoDup] (a matching), a vertex
    cannot be an end of two distinct wires: doing so would place it twice among
    the flattened ends. This is the core "matching" fact behind the idempotence
    lemmas. *)
Lemma matching_endpoint_once (ws : list (nat * nat)) (x : nat)
    (Hnd : NoDup (concat (map (fun p => fst p :: snd p :: nil) ws)))
    (w1 w2 : nat * nat) (Hw1 : In w1 ws) (Hw2 : In w2 ws) (Hne : w1 <> w2)
    (Hx1 : x = fst w1 \/ x = snd w1) (Hx2 : x = fst w2 \/ x = snd w2) :
  False.
Proof.
  set (ends := concat (map (fun p => fst p :: snd p :: nil) ws)).
  change (NoDup ends) in Hnd.
  assert (Hx1b : In x (fst w1 :: snd w1 :: nil)).
  { destruct Hx1 as [Hx1f | Hx1s].
    - subst x. left. reflexivity.
    - subst x. right. left. reflexivity. }
  assert (Hx2b : In x (fst w2 :: snd w2 :: nil)).
  { destruct Hx2 as [Hx2f | Hx2s].
    - subst x. left. reflexivity.
    - subst x. right. left. reflexivity. }
  assert (Hnb : fst w1 :: snd w1 :: nil <> fst w2 :: snd w2 :: nil).
  { intro H.
    injection H as Hf Hs.
    exfalso. apply Hne.
    destruct w1 as [a1 b1]. destruct w2 as [a2 b2].
    simpl in Hf, Hs.
    subst a1. subst b1.
    reflexivity. }
  (* x lies in two distinct sublists of map block ws, hence at least twice in
     ends, contradicting NoDup ends. *)
  assert (Hc1 : count_occ Nat.eq_dec ends x >= 2).
  { (* ends = concat (map block ws); both block w1 and block w2 contribute x. *)
    change (count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ws)) x >= 2).
    assert (Hs1 : In (fst w1 :: snd w1 :: nil) (map (fun p => fst p :: snd p :: nil) ws)).
    { apply (proj2 (in_map_iff (fun p => fst p :: snd p :: nil) ws (fst w1 :: snd w1 :: nil))).
      exists w1. split; [ reflexivity | exact Hw1 ]. }
    assert (Hs2 : In (fst w2 :: snd w2 :: nil) (map (fun p => fst p :: snd p :: nil) ws)).
    { apply (proj2 (in_map_iff (fun p => fst p :: snd p :: nil) ws (fst w2 :: snd w2 :: nil))).
      exists w2. split; [ reflexivity | exact Hw2 ]. }
    (* count_occ over a concat is at least the sum over two distinct sublists. *)
    assert (Hsum : count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ws)) x
                 >= count_occ Nat.eq_dec (fst w1 :: snd w1 :: nil) x
                  + count_occ Nat.eq_dec (fst w2 :: snd w2 :: nil) x).
    { apply (count_occ_concat_two (map (fun p => fst p :: snd p :: nil) ws) x
                     (fst w1 :: snd w1 :: nil) (fst w2 :: snd w2 :: nil)).
      - exact Hs1.
      - exact Hs2.
      - exact Hnb. }
    assert (Hb1 : count_occ Nat.eq_dec (fst w1 :: snd w1 :: nil) x >= 1).
    { apply (proj1 (count_occ_In Nat.eq_dec (fst w1 :: snd w1 :: nil) x)). exact Hx1b. }
    assert (Hb2 : count_occ Nat.eq_dec (fst w2 :: snd w2 :: nil) x >= 1).
    { apply (proj1 (count_occ_In Nat.eq_dec (fst w2 :: snd w2 :: nil) x)). exact Hx2b. }
    lia. }
  assert (Hc2 : count_occ Nat.eq_dec ends x <= 1).
  { apply NoDup_count_occ_le1. exact Hnd. }
  lia.
Qed.

(** A [NoDup] list all of whose elements equal [w] and which contains [w] has
    exactly one element. A general list fact used by the matching lemmas. *)
Lemma NoDup_all_same_len1 {A : Type} (l : list A) (w : A) :
  NoDup l -> In w l -> (forall z, In z l -> z = w) -> length l = 1.
Proof.
  induction l as [|c l' IH]; intros Hnd Hin Hall.
  - inversion Hin.
  - destruct Hin as [Hcw | Hin'].
    + (* c = w; the tail must be empty, else it holds another w, breaking NoDup. *)
      assert (Hcw' : c = w). { apply Hall. left. reflexivity. }
      subst c.
      destruct l' as [|c' l''].
      * (* l' = nil *)
        simpl. lia.
      * (* l' = c' :: l'': c' = w (Hall) and In w l', contradicting NoDup (w :: l'). *)
        assert (Hc'w : c' = w). { apply Hall. right. left. reflexivity. }
        subst c'.
        exfalso.
        apply (proj1 ((proj1 (NoDup_cons_iff w (w :: l''))) Hnd)).
        left. reflexivity.
    + (* c = w and the tail already holds w: contradicts NoDup (w :: l'). *)
      assert (Hcw' : c = w). { apply Hall. left. reflexivity. }
      subst c.
      exfalso.
      apply (proj1 ((proj1 (NoDup_cons_iff w l')) Hnd)).
      exact Hin'.
Qed.

(** In a matching, no wire is a self-loop: a wire [(a, a)] would place [a] twice
    among the flattened ends, contradicting [NoDup]. *)
Lemma matching_no_selfloop (ws : list (nat * nat)) (w : nat * nat)
    (Hnd : NoDup (concat (map (fun p => fst p :: snd p :: nil) ws)))
    (Hw : In w ws) :
  fst w <> snd w.
Proof.
  intro Heq.
  destruct w as [a b].
  simpl in Heq.
  subst b.
  (* w = (a, a); its block [a; a] places a at least twice in the flattened ends. *)
  assert (Hb : count_occ Nat.eq_dec (a :: a :: nil) a >= 2).
  { rewrite (@count_occ_cons_eq nat Nat.eq_dec (a :: nil) a a eq_refl),
            (@count_occ_cons_eq nat Nat.eq_dec nil a a eq_refl),
            (@count_occ_nil nat Nat.eq_dec a).
    lia. }
  assert (Hc : count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ws)) a
               >= count_occ Nat.eq_dec (a :: a :: nil) a).
  { apply count_occ_concat_ge.
    apply (proj2 (in_map_iff (fun p => fst p :: snd p :: nil) ws (a :: a :: nil))).
    exists (a, a). split; [ reflexivity | exact Hw ]. }
  assert (Hc2 : count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ws)) a >= 2).
  { lia. }
  assert (Hnd1 : count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ws)) a <= 1).
  { apply NoDup_count_occ_le1. exact Hnd. }
  lia.
Qed.

(** In a matching, no wire appears twice: a duplicate wire would place its ends
    twice among the flattened ends, contradicting [NoDup]. *)
Lemma matching_no_dup_wires (ws : list (nat * nat))
    (Hnd : NoDup (concat (map (fun p => fst p :: snd p :: nil) ws))) :
  NoDup ws.
Proof.
  induction ws as [|w ws IH].
  - apply NoDup_nil.
  - destruct w as [a b].
    apply (proj2 (NoDup_cons_iff (a, b) ws)).
    split.
    + (* ~ In (a, b) ws: if the wire were also in ws, its end a would occur twice. *)
      intro Hw.
      assert (Hh : count_occ Nat.eq_dec (a :: b :: nil) a >= 1).
      { apply (proj1 (count_occ_In Nat.eq_dec (a :: b :: nil) a)).
        left. reflexivity. }
      assert (Hmem : In (a :: b :: nil) (map (fun p => fst p :: snd p :: nil) ws)).
      { apply (proj2 (in_map_iff (fun p => fst p :: snd p :: nil) ws (a :: b :: nil))).
        exists (a, b). split; [ reflexivity | exact Hw ]. }
      assert (Ht : count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ws)) a >= 1).
      { pose proof (count_occ_concat_ge (map (fun p => fst p :: snd p :: nil) ws) a (a :: b :: nil) Hmem) as Hge.
        lia. }
      assert (Hc : count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ((a, b) :: ws))) a >= 2).
      { change (count_occ Nat.eq_dec ((a :: b :: nil) ++ concat (map (fun p => fst p :: snd p :: nil) ws)) a >= 2).
        rewrite (count_occ_app Nat.eq_dec (a :: b :: nil) (concat (map (fun p => fst p :: snd p :: nil) ws)) a).
        lia. }
      assert (Hnd1 : count_occ Nat.eq_dec (concat (map (fun p => fst p :: snd p :: nil) ((a, b) :: ws))) a <= 1).
      { apply NoDup_count_occ_le1. exact Hnd. }
      lia.
    + (* NoDup ws: the flattened ends of (w :: ws) are [block w] ++ [ends ws], so
         NoDup of the whole yields NoDup of the tail. *)
      apply IH.
      simpl in Hnd.
      apply (NoDup_app_remove_l (a :: b :: nil) (concat (map (fun p => fst p :: snd p :: nil) ws))).
      exact Hnd.
Qed.

(** In a matching, an end [x] of a wire [w] has degree exactly 1: the only wire
    containing [x] is [w] itself (any other would share [x] with [w], which the
    [NoDup] ends forbid). *)
Lemma matching_endpoint_degree1 (ws : list (nat * nat)) (x : nat)
    (Hnd : NoDup (concat (map (fun p => fst p :: snd p :: nil) ws)))
    (w : nat * nat) (Hw : In w ws) (Hx : x = fst w \/ x = snd w) :
  wire_degree ws x = 1.
Proof.
  unfold wire_degree.
  set (P := fun w' : nat * nat => Nat.eqb (fst w') x || Nat.eqb (snd w') x).
  change (length (filter P ws) = 1).
  (* (1) w is kept by P. *)
  assert (Hkeep : In w (filter P ws)).
  { apply (proj2 (filter_In P w ws)).
    split.
    - exact Hw.
    - destruct Hx as [Hxf | Hxs].
      + (* x = fst w: the first disjunct of P w is true. *)
        subst x.
        change (Nat.eqb (fst w) (fst w) || Nat.eqb (snd w) (fst w) = true).
        assert (H1 : Nat.eqb (fst w) (fst w) = true).
        { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
        rewrite H1. simpl. reflexivity.
      + (* x = snd w: the second disjunct of P w is true. *)
        subst x.
        change (Nat.eqb (fst w) (snd w) || Nat.eqb (snd w) (snd w) = true).
        assert (H1 : Nat.eqb (snd w) (snd w) = true).
        { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
        rewrite H1, (orb_true_r (Nat.eqb (fst w) (snd w))).
        reflexivity. }
  (* (2) any wire kept by P is w. *)
  assert (Honly : forall z, In z (filter P ws) -> z = w).
  { intros z Hz.
    apply filter_In in Hz as [Hzws Hpz].
    assert (Hzend : x = fst z \/ x = snd z).
    { apply orb_prop in Hpz as [Hpf | Hsf].
      - apply (proj1 (Nat.eqb_eq _ _)) in Hpf. left. symmetry. exact Hpf.
      - apply (proj1 (Nat.eqb_eq _ _)) in Hsf. right. symmetry. exact Hsf. }
    destruct (classic (z = w)) as [Hzw | Hnz].
    + subst z. reflexivity.
    + exfalso.
      apply (matching_endpoint_once ws x Hnd z w Hzws Hw Hnz).
      - exact Hzend.
      - exact Hx. }
  (* (3) NoDup (filter P ws). *)
  assert (Hndws : NoDup ws). { apply matching_no_dup_wires. exact Hnd. }
  assert (Hndf : NoDup (filter P ws)). { apply NoDup_filter. exact Hndws. }
  (* (4) length (filter P ws) = 1. *)
  apply (NoDup_all_same_len1 (filter P ws) w).
  - exact Hndf.
  - exact Hkeep.
  - exact Honly.
Qed.

(** The two ends of a wire are determined up to order: if [y], [x] and [z] are
    all ends of the same wire [w], and [x] and [z] are both distinct from [y],
    then [x = z] (they are both "the other end" of [w] besides [y]). *)
Lemma wire_other_endpoint (w : nat * nat) (y x z : nat)
    (Hy : y = fst w \/ y = snd w)
    (Hx : x = fst w \/ x = snd w)
    (Hz : z = fst w \/ z = snd w)
    (Hxy : x <> y) (Hzy : z <> y) :
  x = z.
Proof.
  destruct w as [a b].
  destruct Hy as [Hya | Hyb].
  + (* y = fst (a, b) *)
    subst y.
    destruct Hx as [Hxa | Hxb].
    * (* x = fst (a, b) = y: contradicts x <> y. *)
      exfalso. apply Hxy. exact Hxa.
    * (* x = snd (a, b) *)
      subst x.
      destruct Hz as [Hza | Hzb].
      - (* z = fst (a, b) = y: contradicts z <> y. *)
        exfalso. apply Hzy. exact Hza.
      - (* z = snd (a, b) = x. *)
        subst z. reflexivity.
  + (* y = snd (a, b) *)
    subst y.
    destruct Hx as [Hxa | Hxb].
    * (* x = fst (a, b) *)
      subst x.
      destruct Hz as [Hza | Hzb].
      - (* z = fst (a, b) = x. *)
        subst z. reflexivity.
      - (* z = snd (a, b) = y: contradicts z <> y. *)
        exfalso. apply Hzy. exact Hzb.
    * (* x = snd (a, b) = y: contradicts x <> y. *)
      exfalso. apply Hxy. exact Hxb.
Qed.

(** In a matching, two distinct connected vertices are joined by a single wire,
    so their canonical pair is among [map canon ws]. Connectivity between
    distinct vertices in a matching is just adjacency: a path of length >= 2
    would force an intermediate vertex to lie in two wires. *)
Lemma matching_conn_in_map (ws : list (nat * nat))
    (Hnd : NoDup (concat (map (fun p => fst p :: snd p :: nil) ws)))
    (u v : nat) (Hne : u <> v)
    (Hconn : wire_connected ws u v) :
  In (canon (u, v)) (map canon ws).
Proof.
  assert (Hadj : wire_adjacent ws u v).
  { (* In a matching, connectivity between distinct vertices implies adjacency. *)
    revert Hne.
    induction Hconn as [ | x y Hxy | x y0 z H1 IH1 H2 IH2]; intros Hne.
    - exfalso. apply Hne. reflexivity.
    - exact Hxy.
    - destruct (classic (x = y0)) as [Hxy0 | Hnxy0].
      + (* x = y0: then H2 : rtc x z, and IH2 gives adjacency x z. *)
        subst y0.
        exact (IH2 Hne).
      + destruct (classic (y0 = z)) as [Hy0z | Hny0z].
        * (* y0 = z: then H1 : rtc x z, and IH1 gives adjacency x z. *)
          subst y0.
          exact (IH1 Hne).
        * (* x <> y0 and y0 <> z: y0 lies in two wires, forcing x = z. *)
          pose proof (IH1 Hnxy0) as Hw1.
          pose proof (IH2 Hny0z) as Hw2.
          destruct Hw1 as [w1 [Hw1in Hor1]].
          destruct Hw2 as [w2 [Hw2in Hor2]].
          assert (Hy0e1 : y0 = fst w1 \/ y0 = snd w1).
          { destruct Hor1 as [H1a | H1b].
            --- destruct H1a as [_ H1s]. right. symmetry. exact H1s.
            --- destruct H1b as [H1f _]. left. symmetry. exact H1f. }
          assert (Hy0e2 : y0 = fst w2 \/ y0 = snd w2).
          { destruct Hor2 as [H2a | H2b].
            --- destruct H2a as [H2f _]. left. symmetry. exact H2f.
            --- destruct H2b as [_ H2s]. right. symmetry. exact H2s. }
          destruct (classic (w1 = w2)) as [Hw12 | Hnw12].
          -- (* w1 = w2: x, y0, z are all ends of the same wire, x <> y0, z <> y0. *)
            subst w2.
            assert (Hxe : x = fst w1 \/ x = snd w1).
            { destruct Hor1 as [H1a | H1b].
              --- destruct H1a as [H1f _]. left. symmetry. exact H1f.
              --- destruct H1b as [_ H1s]. right. symmetry. exact H1s. }
            assert (Hze : z = fst w1 \/ z = snd w1).
            { destruct Hor2 as [H2a | H2b].
              --- destruct H2a as [_ H2s]. right. symmetry. exact H2s.
              --- destruct H2b as [H2f _]. left. symmetry. exact H2f. }
            assert (Hxz : x = z).
            { apply (wire_other_endpoint w1 y0 x z).
              --- exact Hy0e1.
              --- exact Hxe.
              --- exact Hze.
              --- exact Hnxy0.
              --- exact (fun Hz => Hny0z (eq_sym Hz)). }
            exfalso. apply Hne. exact Hxz.
          -- (* w1 <> w2: y0 is an end of two distinct wires, impossible. *)
            exfalso.
            apply (matching_endpoint_once ws y0 Hnd w1 w2 Hw1in Hw2in Hnw12).
            --- exact Hy0e1.
            --- exact Hy0e2.
  }
  (* Hadj : wire_adjacent ws u v: a wire joins u and v, so canon (u, v) is in
     map canon ws. *)
  destruct Hadj as [w [Hw Hor]].
  destruct Hor as [Hor1 | Hor2].
  + (* fst w = u /\ snd w = v: canon w = canon (u, v). *)
    destruct Hor1 as [Hfu Hsv].
    apply (proj2 (in_map_iff canon ws (canon (u, v)))).
    exists w.
    split.
    - destruct w as [a b]. simpl.
      simpl in Hfu, Hsv.
      rewrite Hfu, Hsv.
      reflexivity.
    - exact Hw.
  + (* fst w = v /\ snd w = u: canon w = canon (v, u) = canon (u, v). *)
    destruct Hor2 as [Hfv Hus].
    apply (proj2 (in_map_iff canon ws (canon (u, v)))).
    exists w.
    split.
    - assert (H1 : canon w = canon (v, u)).
      { destruct w as [a b]. simpl.
        simpl in Hfv, Hus.
        rewrite Hfv, Hus.
        reflexivity. }
      rewrite H1.
      exact (canon_swap v u).
    - exact Hw.
Qed.

(** In a matching, [canon] is injective on the wires: two wires with the same
    canonical form are the same wire. Their common minimum end is an end of both
    wires, which the matching forbids for distinct wires. *)
Lemma matching_canon_inj (ws : list (nat * nat))
    (Hnd : NoDup (concat (map (fun p => fst p :: snd p :: nil) ws)))
    (w1 w2 : nat * nat) (Hw1 : In w1 ws) (Hw2 : In w2 ws) :
  canon w1 = canon w2 -> w1 = w2.
Proof.
  intros Hc.
  destruct w1 as [a1 b1]. destruct w2 as [a2 b2].
  set (m := Nat.min a1 b1).
  unfold canon in Hc.
  simpl in Hc.
  injection Hc as Hmin Hmax.
  (* Hmin : m = min a2 b2, so m is an end of w1 and of w2. *)
  assert (Hm1 : m = a1 \/ m = b1).
  { destruct (Nat.leb a1 b1) eqn:Hle.
    - left. apply Nat.min_l. apply Nat.leb_le. exact Hle.
    - right.
      apply Nat.min_r.
      assert (Hn : ~(a1 <= b1)).
      { intro Ha. rewrite <- Nat.leb_le in Ha. rewrite Hle in Ha. discriminate Ha. }
      lia. }
  assert (Hm2 : m = a2 \/ m = b2).
  { unfold m.
    rewrite Hmin.
    destruct (Nat.leb a2 b2) eqn:Hle.
    - left. apply Nat.min_l. apply Nat.leb_le. exact Hle.
    - right.
      apply Nat.min_r.
      assert (Hn : ~(a2 <= b2)).
      { intro Ha. rewrite <- Nat.leb_le in Ha. rewrite Hle in Ha. discriminate Ha. }
      lia. }
  destruct (classic ((a1, b1) = (a2, b2))) as [Hw12 | Hnw12].
  + exact Hw12.
  + exfalso.
    apply (matching_endpoint_once ws m Hnd (a1, b1) (a2, b2) Hw1 Hw2 Hnw12).
    - exact Hm1.
    - exact Hm2.
Qed.

(** Soundness of the emission test: if [u] and [v] are distinct wire-ends,
    [u < v], both have degree 1, and they are connected, then [(u, v)] is
    emitted by [wire_tr_reduct ws]. This is the converse of
    [wire_tr_reduct_char]: together they pin down the output exactly. *)
Lemma wire_tr_reduct_emit (ws : list (nat * nat)) (u v : nat)
    (Hue : In u (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))))
    (Hve : In v (nodup_nat (concat (map (fun p => fst p :: snd p :: nil) ws))))
    (Hlt : u < v)
    (Hdu : wire_degree ws u = 1)
    (Hdv : wire_degree ws v = 1)
    (Hconn : wire_connected ws u v) :
  In (u, v) (wire_tr_reduct ws).
Proof.
  set (ends := concat (map (fun p => fst p :: snd p :: nil) ws)).
  set (D := nodup_nat ends).
  set (P := fun u0 v0 : nat =>
         (Nat.ltb u0 v0)
         && (Nat.eqb (wire_degree ws u0) 1)
         && (Nat.eqb (wire_degree ws v0) 1)
         && (classic_bool (wire_connected ws u0 v0))).
  set (F := fun u0 : nat => map (fun v0 => (u0, v0)) (filter (P u0) D)).
  change (In (u, v) (flat_map F D)).
  apply (proj2 (in_flat_map F D (u, v))).
  exists u.
  split.
  - exact Hue.
  - apply (proj2 (in_map_iff (fun v0 => (u, v0)) (filter (P u) D) (u, v))).
    exists v.
    split.
    + reflexivity.
    + apply (proj2 (filter_In (P u) v D)).
      split.
      * exact Hve.
      * (* P u v = true: all four conjuncts hold by hypothesis. *)
        exact (proj2 (andb_true_iff
                        (((Nat.ltb u v) && (Nat.eqb (wire_degree ws u) 1))
                         && (Nat.eqb (wire_degree ws v) 1))
                        (classic_bool (wire_connected ws u v)))
                 (conj (proj2 (andb_true_iff
                                ((Nat.ltb u v) && (Nat.eqb (wire_degree ws u) 1))
                                (Nat.eqb (wire_degree ws v) 1))
                           (conj (proj2 (andb_true_iff (Nat.ltb u v)
                                                       (Nat.eqb (wire_degree ws u) 1))
                                   (conj (proj2 (Nat.ltb_lt u v) Hlt)
                                         (proj2 (Nat.eqb_eq (wire_degree ws u) 1) Hdu)))
                                 (proj2 (Nat.eqb_eq (wire_degree ws v) 1) Hdv)))
                       (proj2 (classic_bool_spec (wire_connected ws u v)) Hconn))).
Qed.

(** Idempotence: on an already-normalized matching (NoDup ends), the
    transitive reduction is the identity up to permutation and canonicalization:
    [wire_tr_reduct ws] is a permutation of [map canon ws].

    Note on the statement: under the matching assumption alone,
    [Permutation (wire_tr_reduct ws) ws] is FALSE in general — a wire
    [(3, 1)] is emitted as [(1, 3)] — so the right-hand side is [map canon ws],
    the canonical form of the input wires. *)
Lemma wire_tr_reduct_idem (ws : list (nat * nat)) :
  NoDup (concat (map (fun p => fst p :: snd p :: nil) ws)) ->
  Permutation (wire_tr_reduct ws) (map canon ws).
Proof.
  intro Hnd.
  apply NoDup_Permutation.
  - (* Left NoDup: the output has no duplicate pairs. *)
    apply tr_reduct_nodup.
  - (* Right NoDup: canon is injective on the wires of a matching. *)
    apply NoDup_map_NoDup_ForallPairs.
    + intros w1 w2 Hw1 Hw2 Heq.
      apply (matching_canon_inj ws Hnd w1 w2 Hw1 Hw2).
      exact Heq.
    + apply matching_no_dup_wires. exact Hnd.
  - (* In-equivalence. *)
    intros p.
    split.
    + (* Forward: an emitted pair (a, b) satisfies a < b and its endpoints are
         connected; (a, b) is already canonical, so it is among map canon ws. *)
      intro H.
      destruct p as [a b].
      pose proof (wire_tr_reduct_char ws a b H) as Hchar.
      destruct Hchar as [Hlt [Hda [Hdb Hconn]]].
      assert (Hne : a <> b).
      { intro He. subst a. lia. }
      pose proof (matching_conn_in_map ws Hnd a b Hne Hconn) as Hmem.
      (* Hmem : In (canon (a, b)) (map canon ws); since a < b, canon (a, b) = (a, b). *)
      assert (Hcanon : canon (a, b) = (a, b)).
      { unfold canon. simpl.
        f_equal.
        - apply Nat.min_l. lia.
        - apply Nat.max_r. lia. }
      rewrite Hcanon in Hmem.
      exact Hmem.
    + (* Backward: canon (a, b) of a wire (a, b) of the matching is emitted:
         a and b are degree-1 connected ends. *)
      intro H.
      apply (proj1 (in_map_iff canon ws p)) in H as [w [Hpw Hw]].
      destruct w as [a b].
      destruct (Nat.leb a b) eqn:Hle.
      * (* a <= b: canon (a, b) = (a, b) (a <> b by no-selfloop), so p = (a, b). *)
        assert (Hne : a <> b).
        { exact (matching_no_selfloop ws (a, b) Hnd Hw). }
        assert (Hlt : a < b).
        { apply Nat.leb_le in Hle. lia. }
        assert (Hcanon : canon (a, b) = (a, b)).
        { unfold canon. simpl.
          f_equal.
          - apply Nat.min_l. apply Nat.leb_le. exact Hle.
          - apply Nat.max_r. apply Nat.leb_le. exact Hle. }
        rewrite Hcanon in Hpw.
        subst p.
        apply (wire_tr_reduct_emit ws a b).
        -- (* a is a distinct end. *)
          apply (proj2 (nodup_In Nat.eq_dec (concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws)) a)).
          apply (proj2 (in_concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws) a)).
          exists (a :: b :: nil).
          split.
          --- apply (proj2 (in_map_iff (fun p0 => fst p0 :: snd p0 :: nil) ws (a :: b :: nil))).
            exists (a, b). split; [ reflexivity | exact Hw ].
          --- left. reflexivity.
        -- (* b is a distinct end. *)
          apply (proj2 (nodup_In Nat.eq_dec (concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws)) b)).
          apply (proj2 (in_concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws) b)).
          exists (a :: b :: nil).
          split.
          --- apply (proj2 (in_map_iff (fun p0 => fst p0 :: snd p0 :: nil) ws (a :: b :: nil))).
            exists (a, b). split; [ reflexivity | exact Hw ].
          --- right. left. reflexivity.
        -- exact Hlt.
        -- (* a has degree 1. *)
          apply (matching_endpoint_degree1 ws a Hnd (a, b) Hw).
          left. reflexivity.
        -- (* b has degree 1. *)
          apply (matching_endpoint_degree1 ws b Hnd (a, b) Hw).
          right. reflexivity.
        -- (* a and b are connected: the wire (a, b) joins them. *)
          apply rtc_step.
          exists (a, b).
          split.
          --- exact Hw.
          --- left. split; [ reflexivity | reflexivity ].
      * (* a > b: canon (a, b) = (b, a), so p = (b, a). *)
        assert (Hne : a <> b).
        { exact (matching_no_selfloop ws (a, b) Hnd Hw). }
        assert (Hnle : ~(a <= b)).
        { intro Ha. rewrite <- Nat.leb_le in Ha. rewrite Hle in Ha. discriminate Ha. }
        assert (Hlt : b < a).
        { lia. }
        assert (Hcanon : canon (a, b) = (b, a)).
        { unfold canon. simpl.
          f_equal.
          - apply Nat.min_r. lia.
          - apply Nat.max_l. lia. }
        rewrite Hcanon in Hpw.
        subst p.
        apply (wire_tr_reduct_emit ws b a).
        -- (* b is a distinct end. *)
          apply (proj2 (nodup_In Nat.eq_dec (concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws)) b)).
          apply (proj2 (in_concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws) b)).
          exists (a :: b :: nil).
          split.
          --- apply (proj2 (in_map_iff (fun p0 => fst p0 :: snd p0 :: nil) ws (a :: b :: nil))).
            exists (a, b). split; [ reflexivity | exact Hw ].
          --- right. left. reflexivity.
        -- (* a is a distinct end. *)
          apply (proj2 (nodup_In Nat.eq_dec (concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws)) a)).
          apply (proj2 (in_concat (map (fun p0 => fst p0 :: snd p0 :: nil) ws) a)).
          exists (a :: b :: nil).
          split.
          --- apply (proj2 (in_map_iff (fun p0 => fst p0 :: snd p0 :: nil) ws (a :: b :: nil))).
            exists (a, b). split; [ reflexivity | exact Hw ].
          --- left. reflexivity.
        -- exact Hlt.
        -- (* b has degree 1. *)
          apply (matching_endpoint_degree1 ws b Hnd (a, b) Hw).
          right. reflexivity.
        -- (* a has degree 1. *)
          apply (matching_endpoint_degree1 ws a Hnd (a, b) Hw).
          left. reflexivity.
        -- (* b and a are connected: the wire (a, b) joins them. *)
          apply rtc_step.
          exists (a, b).
          split.
          --- exact Hw.
          --- right. split; [ reflexivity | reflexivity ].
Qed.

(**************************************************************************)
(** ** Basic facts *)

(** [has_link] is symmetric: a link between [pr1] and [pr2] is the same as a
    link between [pr2] and [pr1]. *)
Lemma has_link_sym (A : Type) (N : Net A) (pr1 pr2 : port_ref) :
  has_link A N pr1 pr2 <-> has_link A N pr2 pr1.
Proof.
  split.
  - intros H; destruct H as [H|H]; [ right; exact H | left; exact H ].
  - intros H; destruct H as [H|H]; [ right; exact H | left; exact H ].
Qed.

(** The two endpoint agents of a link in a well-formed net are present. This
    is the existence part of [wf_links], isolated for use in later modules
    (active pairs, splice). *)
Lemma wf_link_agents (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a b : nat) (p q : nat) (Hl : In ((a, p), (b, q)) (nt_links N)) :
  has_agent A N a /\ has_agent A N b.
Proof.
  destruct (wf_links H a b p q Hl) as [Ha [Hb _]]; exact (conj Ha Hb).
Qed.

(**************************************************************************)
(** ** List facts used by the well-formedness consequences *)

(** If [x] occurs in [L], then [f x] occurs in [map f L]. The stdlib has no
    named [In_map], so we state it here for reuse. *)
Lemma In_map {A B : Type} (f : A -> B) (L : list A) (x : A) :
  In x L -> In (f x) (map f L).
Proof.
  induction L as [|z rest IH]; intros H.
  - simpl in H. inversion H.
  - simpl in H. destruct H as [H|H].
    + subst z. simpl. left. reflexivity.
    + right. apply IH. exact H.
Qed.

(** A [NoDup] list built by cons-ing [x] does not already contain [x]. This is
    the [NoDup_cons] constructor's premise, isolated for reuse. *)
Lemma NoDup_cons_notin (A : Type) (x : A) (l : list A) :
  NoDup (x :: l) -> ~ In x l.
Proof.
  intros H. inversion H. assumption.
Qed.

(** A [NoDup] list built by cons-ing [x] over [l] has [l] itself [NoDup]. This
    is the [NoDup_cons] constructor's tail premise, isolated for reuse. *)
Lemma NoDup_cons_nodup (A : Type) (x : A) (l : list A) :
  NoDup (x :: l) -> NoDup l.
Proof.
  intros H. inversion H. assumption.
Qed.

(** If [map f L] has no duplicates, then [f] is injective on the elements of
    [L]: two elements of [L] with the same image under [f] are equal. This is
    the multiplicity-free form of "NoDup of the image implies injectivity on
    the preimage elements". *)
Lemma nodup_map_inj (A B : Type) (f : A -> B) (L : list A) (Hn : NoDup (map f L))
      (x y : A) (Hx : In x L) (Hy : In y L) (Hf : f x = f y) : x = y.
Proof.
  revert Hx Hy Hf.
  induction L as [|z rest IH]; intros Hx Hy Hf.
  - simpl in Hx. inversion Hx.
  - simpl in Hx. destruct Hx as [Hx|Hx].
    + (* Hx : z = x *)
      simpl in Hy. destruct Hy as [Hy|Hy].
      * (* Hy : z = y *)
        subst z. exact Hy.
      * (* Hy : In y rest *)
        subst z.
        exfalso.
        assert (Hnotin : ~ In (f x) (map f rest)).
        { exact (NoDup_cons_notin _ _ _ Hn). }
        assert (Hin : In (f x) (map f rest)).
        { rewrite Hf. apply In_map. exact Hy. }
        contradiction.
    + (* Hx : In x rest *)
      simpl in Hy. destruct Hy as [Hy|Hy].
      * (* Hy : z = y *)
        subst z.
        exfalso.
        assert (Hnotin : ~ In (f y) (map f rest)).
        { exact (NoDup_cons_notin _ _ _ Hn). }
        assert (Hin : In (f y) (map f rest)).
        { rewrite <- Hf. apply In_map. exact Hx. }
        contradiction.
      * (* Hy : In y rest *)
        eapply IH; [exact (NoDup_cons_nodup _ _ _ Hn) | exact Hx | exact Hy | exact Hf].
Qed.

(** [map f (concat l) = concat (map (map f) l)]: [map] commutes with [concat]
    (a [map] over a flattened list is the same as flattening after mapping each
    sublist). Used to relate the flattened wire-ends of an isomorphic net to the
    image, under the isomorphism map, of the source's flattened wire-ends. *)
Lemma map_concat {A B : Type} (f : A -> B) (l : list (list A)) :
  map f (concat l) = concat (map (map f) l).
Proof.
  induction l as [|x rest IH]; simpl.
  - reflexivity.
  - rewrite map_app, IH.
    reflexivity.
Qed.

(** [Permutation] is preserved by [concat]: if two lists of lists are
    permutations of each other, so are their flattenings. This is what lets the
    wire-list permutation [ni_wires] lift to a permutation of the flattened
    wire-end lists. *)
Lemma Permutation_concat {A : Type} (l1 l2 : list (list A)) :
  Permutation l1 l2 -> Permutation (concat l1) (concat l2).
Proof.
  induction 1 as [|x l l' Hskip|x y l|l l' l'' Ht1 Ht2];
    simpl.
  - (* perm_nil *)
    apply perm_nil.
  - (* perm_skip: concat (x::l) = x ++ concat l; lift the IH past the common head. *)
    exact (@Permutation_app_head A x (concat l) (concat l') IHHskip).
  - (* perm_swap: concat (y::x::l) = y ++ x ++ concat l swaps to x ++ y ++ concat l. *)
    exact (@Permutation_app_swap_app A y x (concat l)).
  - (* perm_trans *)
    refine (@Permutation_trans A (concat l) (concat l') (concat l'') _ _).
    + eassumption.
    + eassumption.
Qed.

(** If [x] occurs among the flattened ends of a wire list [ws], then [x] is an
    end of some wire of [ws]: there is a [b] with the wire [(x, b)] (in either
    orientation) in [ws]. This is the bridge from "x is in the flattened
    wire-end list" to "x is a wire-end" ([is_wire_end]). *)
Lemma wire_end_In_list (x : nat) (ws : list (nat * nat)) :
  In x (concat (map (fun p : nat * nat => fst p :: snd p :: nil) ws))
  -> exists b, In (x, b) ws \/ In (b, x) ws.
Proof.
  induction ws as [|p rest IH]; intros H.
  - simpl in H. inversion H.
  - destruct p as [a b].
    simpl in H.
    (* H : a = x \/ In x (b :: concat (map ... rest)). *)
    destruct H as [H|H].
    + (* H : a = x. Take b; the wire (a, b) = p is in ws. *)
      exists b. left. left.
      rewrite <- H.
      reflexivity.
    + (* H : In x (b :: concat (map ... rest)). *)
      simpl in H.
      (* H : b = x \/ In x (concat (map ... rest)). *)
      destruct H as [H|H].
      * (* H : b = x. Take a; the wire (a, b) = p is in ws. *)
        exists a. right. left.
        rewrite <- H.
        reflexivity.
      * (* H : In x (concat (map ... rest)). By IH, x is an end of some wire of rest. *)
        destruct (IH H) as [c Hc].
        exists c.
        destruct Hc as [Hc|Hc].
        -- left. apply in_cons. exact Hc.
        -- right. apply in_cons. exact Hc.
Qed.

(**************************************************************************)
(** ** Free ports and the net interface *)

(** [is_free A Ar N pr] holds when the port reference [pr] is a free port of
    the net [N]: the agent it refers to is present in [N], the port number is
    in range for that agent's arity, and the port is not an end of any link.
    The agent's presence is witnessed by the existence of its label [la],
    which simultaneously supplies the arity bound [Ar la]. *)
Definition is_free (A : Type) (Ar : A -> nat) (N : Net A) (pr : port_ref) : Prop :=
  exists la, agent_label A N (agent_of pr) = Some la
             /\ port_of pr <= Ar la
             /\ ~ port_used A N pr.

(**************************************************************************)
(** ** Boolean mirrors for filtering *)

(** [filter] takes a [bool] predicate, but [link_end] and [port_used] are
    propositions. These boolean mirrors compute the same facts decidablely:
    each is [true] exactly when the corresponding proposition holds (see the
    [_spec] lemmas). They exist solely to build [free_ports_of] below. *)

(** Boolean mirror of [link_end]. *)
Definition link_end_b (l : port_ref * port_ref) (pr : port_ref) : bool :=
  match l, pr with
  | ((a1, p1), (a2, p2)), (a3, p3) =>
      (Nat.eqb a1 a3 && Nat.eqb p1 p3) || (Nat.eqb a2 a3 && Nat.eqb p2 p3)
  end.

(** Boolean mirror of [port_used]. *)
Definition port_used_b (A : Type) (N : Net A) (pr : port_ref) : bool :=
  existsb (fun l => link_end_b l pr) (nt_links N).

(** Boolean mirror of [link_end]: [link_end_b l pr = true] iff [link_end l pr]. *)
Lemma link_end_b_spec (l : port_ref * port_ref) (pr : port_ref) :
  link_end_b l pr = true <-> link_end l pr.
Proof.
  destruct l as [[a1 p1] [a2 p2]]; destruct pr as [a3 p3]; simpl.
  rewrite orb_true_iff, andb_true_iff, andb_true_iff.
  repeat rewrite Nat.eqb_eq.
  split.
  - intro H. destruct H as [H | H].
    + left. destruct H as [H1 H2]. subst. reflexivity.
    + right. destruct H as [H1 H2]. subst. reflexivity.
  - intro H. destruct H as [H | H].
    + left. injection H as -> ->. split; reflexivity.
    + right. injection H as -> ->. split; reflexivity.
Qed.

(** Boolean mirror of [port_used]: [port_used_b A N pr = true] iff
    [port_used A N pr]. *)
Lemma port_used_b_spec (A : Type) (N : Net A) (pr : port_ref) :
  port_used_b A N pr = true <-> port_used A N pr.
Proof.
  unfold port_used_b.
  rewrite existsb_exists.
  split.
  - intro H. destruct H as [l [Hl Hle]].
    exists l. split; [exact Hl | ].
    simpl in Hle.
    rewrite link_end_b_spec in Hle.
    exact Hle.
  - intro H. destruct H as [l [Hl Hle]].
    exists l. split; [exact Hl | ].
    simpl.
    rewrite link_end_b_spec.
    exact Hle.
Qed.

(**************************************************************************)
(** ** Free ports of one agent, and the net interface *)

(** [free_ports_of A Ar N a alpha] is the list of the free ports of agent [a]
    (whose label is [alpha]), in increasing port-number order: the ports
    [0 .. Ar alpha] that are not an end of any link of [N]. *)
Definition free_ports_of (A : Type) (Ar : A -> nat) (N : Net A) (a : nat) (alpha : A) : list port_ref :=
  map (fun p => (a, p))
      (filter (fun p => negb (port_used_b A N (a, p))) (seq 0 (S (Ar alpha)))).

(**************************************************************************)
(** ** Lexicographic order on port references *)

(** [PortRefOrder] is the lexicographic order on port references — agent id
    first, then port number — as a total boolean order, the interface required
    by the stdlib sorting functor. *)
Module PortRefOrder <: TotalLeBool'.
  Definition t := port_ref.
  Definition leb (x y : port_ref) : bool :=
    match x, y with
    | (a1, p1), (a2, p2) =>
        if Nat.eqb a1 a2 then Nat.leb p1 p2 else Nat.ltb a1 a2
    end.
  Infix "<=?" := leb (at level 70, no associativity).

  (** [leb] computes the lexicographic order: [leb x y = true] exactly when
      [x] precedes [y] (agent id first, then port number). *)
  Lemma leb_rel (a1 p1 a2 p2 : nat) :
    leb (a1, p1) (a2, p2) = true <-> a1 < a2 \/ (a1 = a2 /\ p1 <= p2).
  Proof.
    simpl.
    case_eq (Nat.eqb a1 a2); intros Hb.
    - apply (Nat.eqb_eq a1 a2) in Hb.
      subst a2.
      split.
      + intro H. rewrite Nat.leb_le in H. right. split; [reflexivity | exact H].
      + intro H. destruct H as [Hlt | [Heq Hle]].
        * exfalso. apply Nat.lt_irrefl in Hlt. contradiction.
        * rewrite Nat.leb_le. exact Hle.
    - assert (Hne : a1 <> a2).
      { intro Ha. subst a2.
        assert (Htrue : Nat.eqb a1 a1 = true) by (apply (Nat.eqb_eq a1 a1); reflexivity).
        rewrite Htrue in Hb.
        discriminate Hb. }
      split.
      + intro H. rewrite Nat.ltb_lt in H. left. exact H.
      + intro H. destruct H as [Hlt | [Heq Hle]].
        * rewrite Nat.ltb_lt. exact Hlt.
        * exfalso. apply Hne. exact Heq.
  Qed.

  Theorem leb_total : forall x y, (x <=? y) = true \/ (y <=? x) = true.
  Proof.
    intros x y. destruct x as [a1 p1]; destruct y as [a2 p2].
    rewrite (leb_rel a1 p1 a2 p2), (leb_rel a2 p2 a1 p1).
    lia.
  Qed.
End PortRefOrder.

(** [PortRefSort] is the stdlib mergesort instantiated with [PortRefOrder]:
    [PortRefSort.sort l] is a permutation of [l] that is sorted in
    lexicographic (agent id, port number) order. *)
Module PortRefSort := Mergesort.Sort PortRefOrder.

(** The lexicographic order on port references, as a [Prop]: [port_ref_le x y]
    holds when [x] precedes [y] or equals it (agent id first, then port
    number). This is the relation in which [interface] is sorted. *)
Definition port_ref_le (x y : port_ref) : Prop :=
  match x, y with
  | (a1, p1), (a2, p2) => a1 < a2 \/ (a1 = a2 /\ p1 <= p2)
  end.

(** [PortRefOrder.leb] computes [port_ref_le]. *)
Lemma port_ref_leb_spec (x y : port_ref) :
  PortRefOrder.leb x y = true <-> port_ref_le x y.
Proof.
  destruct x as [a1 p1]; destruct y as [a2 p2]; simpl.
  exact (PortRefOrder.leb_rel a1 p1 a2 p2).
Qed.

(** Changing the relation of a [Sorted.HdRel] / [Sorted.Sorted] proof: if [R]
    and [R'] agree pointwise, a list that is [R]-sorted is also [R']-sorted.
    This moves the sortedness certificate from the boolean order
    [PortRefOrder.leb] (what the sort functor certifies) to the propositional
    [port_ref_le]. *)
Lemma HdRel_rel_change (A : Type) (R R' : A -> A -> Prop) (x : A) (l : list A)
      (H : forall x y, R x y <-> R' x y) :
  Sorted.HdRel R x l -> Sorted.HdRel R' x l.
Proof.
  intros Hh. induction Hh as [|y l Hy]; constructor.
  - rewrite (H x y) in Hy. exact Hy.
Qed.

(** Sortedness is preserved when the ordering relation is replaced by an
    equivalent one. *)
Lemma Sorted_rel_change (A : Type) (R R' : A -> A -> Prop) (l : list A)
      (H : forall x y, R x y <-> R' x y) :
  Sorted.Sorted R l -> Sorted.Sorted R' l.
Proof.
  intros Hs.
  revert Hs.
  induction l as [|a tail IHl]; intros Hs.
  - constructor.
  - inversion Hs.
    constructor.
    + apply IHl. assumption.
    + eapply HdRel_rel_change; eassumption.
Qed.

(** [interface A Ar N] is the list of all free ports of [N], in canonical
    order: sorted by (agent id, port number). It is total and deterministic —
    a pure function of [N] — the stable enumeration of free ports that the
    architecture layer schedules over. *)
Definition interface (A : Type) (Ar : A -> nat) (N : Net A) : list port_ref :=
  PortRefSort.sort
    (flat_map (fun p => free_ports_of A Ar N (fst p) (snd p)) (nt_agents N)).

(**************************************************************************)
(** ** Facts about the lookup and the free-port lists *)

(** If [a] occurs in the agent list [l] with label [alpha], and [l] is
    functional on [a] (every occurrence of [a] carries the same label), then
    the lookup returns [Some alpha]. *)
Lemma agent_label_lookup_In (A : Type) (a : nat) (l : list (nat * A)) (alpha : A)
      (Ha : In (a, alpha) l)
      (Hfun : forall l1 l2, In (a, l1) l -> In (a, l2) l -> l1 = l2) :
  agent_label_lookup A a l = Some alpha.
Proof.
  revert Ha Hfun.
  induction l as [|(id, lbl) rest IH]; intros Ha Hfun.
  - inversion Ha.
  - destruct (Nat.eqb id a) eqn:Hb.
    + apply (Nat.eqb_eq id a) in Hb. subst id.
      simpl.
      assert (Heq : Nat.eqb a a = true) by (apply (Nat.eqb_eq a a); reflexivity).
      rewrite Heq. simpl.
      apply f_equal.
      apply Hfun.
      * apply in_eq.
      * exact Ha.
    + simpl. rewrite Hb. simpl.
      destruct Ha as [H | H].
      * exfalso.
        injection H as -> ->.
        assert (Htrue : Nat.eqb a a = true) by (apply (Nat.eqb_eq a a); reflexivity).
        rewrite Htrue in Hb.
        discriminate Hb.
      * apply (IH H).
        intros l1 l2 H1 H2.
        apply Hfun; [apply in_cons; exact H1 | apply in_cons; exact H2].
Qed.

(** In a well-formed net, an agent id carries at most one label: two entries
    of the agent list with the same id have the same label. This is the
    functional-labels consequence of the unique-ids condition [wf_ids] (NoDup
    of the ids), isolated for use where a label's uniqueness is needed. *)
Lemma wf_ids_functional (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a : nat) (l1 l2 : A) :
  In (a, l1) (nt_agents N) -> In (a, l2) (nt_agents N) -> l1 = l2.
Proof.
  intros H1 H2.
  exact (f_equal snd
           (nodup_map_inj _ _ (fun p => fst p) (nt_agents N) (wf_ids H)
             (a, l1) (a, l2) H1 H2 (reflexivity _))).
Qed.

(* [A], [Ar], [N] are recoverable, so make them implicit: [wf_ids_functional
   H a] reads naturally. *)
Arguments wf_ids_functional {A Ar N} _ _ _ _.

(** In a well-formed net, the label of a present agent is the label stored in
    the agent list. *)
Lemma agent_label_In (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a : nat) (alpha : A) (Ha : In (a, alpha) (nt_agents N)) :
  agent_label A N a = Some alpha.
Proof.
  unfold agent_label.
  exact (agent_label_lookup_In A a (nt_agents N) alpha Ha (wf_ids_functional H a)).
Qed.

(** If the lookup of [a] in [l] returns [Some la], then [(a, la)] occurs in
    [l]. No well-formedness is needed: the lookup only returns labels that are
    actually stored in the list. *)
Lemma agent_label_lookup_Some_In (A : Type) (a : nat) (l : list (nat * A)) (la : A)
      (Hal : agent_label_lookup A a l = Some la) :
  In (a, la) l.
Proof.
  revert Hal.
  induction l as [|(id, lbl) rest IH]; intros Hal.
  - simpl in Hal. inversion Hal.
  - destruct (Nat.eqb id a) eqn:Hb.
    + apply (Nat.eqb_eq id a) in Hb. subst id.
      simpl in Hal.
      assert (Heq : Nat.eqb a a = true) by (apply (Nat.eqb_eq a a); reflexivity).
      rewrite Heq in Hal. simpl in Hal.
      injection Hal as ->.
      apply in_eq.
    + simpl in Hal. rewrite Hb in Hal. simpl in Hal.
      apply in_cons.
      exact (IH Hal).
Qed.

(** If [a]'s label is found in [N], then [(a, la)] is in the agent list. *)
Lemma agent_label_Some_In (A : Type) (N : Net A) (a : nat) (la : A)
      (Hal : agent_label A N a = Some la) :
  In (a, la) (nt_agents N).
Proof.
  unfold agent_label.
  exact (agent_label_lookup_Some_In A a (nt_agents N) la Hal).
Qed.

(** The free ports of one agent are distinct: the port numbers
    [0 .. Ar alpha] are distinct, filtering preserves that, and pairing with
    [a] is injective. *)
Lemma free_ports_of_NoDup (A : Type) (Ar : A -> nat) (N : Net A) (a : nat) (alpha : A) :
  NoDup (free_ports_of A Ar N a alpha).
Proof.
  unfold free_ports_of.
  apply Injective_map_NoDup.
  - intros p1 p2 H. injection H as ->. reflexivity.
  - apply NoDup_filter.
    apply seq_NoDup.
Qed.

(** The free-port lists of two distinct agents are disjoint: a port reference
    in the list of agent [a] has agent id [a]. *)
Lemma free_ports_of_disjoint (A : Type) (Ar : A -> nat) (N : Net A)
      (a a' : nat) (alpha alpha' : A) (Hne : a <> a') (pr : port_ref) :
  In pr (free_ports_of A Ar N a alpha) -> ~ In pr (free_ports_of A Ar N a' alpha').
Proof.
  unfold free_ports_of.
  intros Hin Hin'.
  destruct pr as [a3 p3].
  apply in_map_iff in Hin as [p [Hpe Hp]].
  apply in_map_iff in Hin' as [p' [Hpe' Hp']].
  injection Hpe as ->.
  injection Hpe' as ->.
  exact (Hne eq_refl).
Qed.

(** If the agent ids of [agents] are unique, then the concatenation of their
    free-port lists (as computed by [flat_map]) has no duplicates. This is the
    NoDup core of [interface_nodup], stated over an explicit list so that the
    induction does not fight the [nt_agents] projection. *)
Lemma fpo_flat_NoDup (A : Type) (Ar : A -> nat) (N : Net A)
      (agents : list (nat * A)) (Huid : NoDup (map fst agents)) :
  NoDup (flat_map (fun p => free_ports_of A Ar N (fst p) (snd p)) agents).
Proof.
  induction agents as [|(a, alpha) rest IH]; simpl.
  - apply NoDup_nil.
  - apply NoDup_cons_iff in Huid.
    destruct Huid as [Hnotin Huid'].
    apply NoDup_app.
    + apply free_ports_of_NoDup.
    + apply IH. exact Huid'.
    + intros pr Hin Hflat.
      apply in_flat_map in Hflat as [pair [Hagent Hfree']].
      destruct pair as [a' alpha'].
      assert (Hne : a <> a').
      { intro Heq. subst a'.
        apply Hnotin.
        apply in_map_iff.
        exists (a, alpha').
        split; [reflexivity | exact Hagent]. }
      apply (free_ports_of_disjoint A Ar N a a' alpha alpha' Hne pr) in Hin as Hcontra.
      exact (Hcontra Hfree').
Qed.

(**************************************************************************)
(** ** The interface lemmas *)

(** Every port reference listed in [interface] is free. *)
Lemma interface_free (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (pr : port_ref) (Hin : In pr (interface A Ar N)) :
  is_free A Ar N pr.
Proof.
  unfold interface, is_free.
  apply (Permutation_in pr (Permutation_sym (PortRefSort.Permuted_sort _))) in Hin.
  destruct pr as [a p].
  apply in_flat_map in Hin as [pair [Hagent Hfree]].
  destruct pair as [a' alpha].
  apply in_map_iff in Hfree as [p' [Hpe Hp]].
  injection Hpe as ->.
  subst p'.
  apply filter_In in Hp as [Hpseq Hpu].
  apply in_seq in Hpseq as [Hlo Hhi].
  change (p < S (Ar alpha)) in Hhi.
  exists alpha.
  split; [ | split; [ | ]].
  + exact (agent_label_In A Ar N H a alpha Hagent).
  + simpl.
    apply (proj1 (Nat.lt_succ_r p (Ar alpha))) in Hhi.
    exact Hhi.
  + assert (Hnot : ~ port_used A N (a, p)).
    { intro Hused.
      simpl in Hpu.
      apply port_used_b_spec in Hused.
      rewrite negb_true_iff in Hpu.
      rewrite Hused in Hpu.
      discriminate Hpu. }
    exact Hnot.
Qed.

(** Every free port appears in [interface]. *)
Lemma free_in_interface (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (pr : port_ref) (Hf : is_free A Ar N pr) :
  In pr (interface A Ar N).
Proof.
  unfold interface, is_free in Hf.
  destruct Hf as [la [Hal [Hrange Hpu]]].
  destruct pr as [a p].
  simpl in Hal.
  assert (Hagent : In (a, la) (nt_agents N)).
  { exact (agent_label_Some_In A N a la Hal). }
  assert (Hfree : In (a, p) (free_ports_of A Ar N a la)).
  { unfold free_ports_of.
    apply in_map_iff.
    exists p.
    split.
    - reflexivity.
    - apply filter_In.
      split.
      + apply in_seq.
        split; [lia | (simpl in Hrange; apply (proj2 (Nat.lt_succ_r p (Ar la))); exact Hrange)].
      + assert (Hnotb : port_used_b A N (a, p) = false).
        { destruct (port_used_b A N (a, p)) eqn:Hb.
          - apply port_used_b_spec in Hb.
            exfalso.
            exact (Hpu Hb).
          - reflexivity. }
        rewrite negb_true_iff.
        exact Hnotb. }
  apply (Permutation_in (a, p) (PortRefSort.Permuted_sort _)).
  apply in_flat_map.
  exists (a, la).
  split; [exact Hagent | exact Hfree].
Qed.

(** [interface] has no duplicates (in a well-formed net, whose agent ids are
    unique). *)
Lemma interface_nodup (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N) :
  NoDup (interface A Ar N).
Proof.
  unfold interface.
  apply (Permutation_NoDup (PortRefSort.Permuted_sort _)).
  apply fpo_flat_NoDup.
  exact (wf_ids H).
Qed.

(** [interface] is sorted by (agent id, port number) — for any net, no
    well-formedness needed. *)
Lemma interface_sorted (A : Type) (Ar : A -> nat) (N : Net A) :
  Sorted.Sorted port_ref_le (interface A Ar N).
Proof.
  unfold interface.
  apply (Sorted_rel_change _ (fun x y => PortRefOrder.leb x y = true) port_ref_le _ port_ref_leb_spec).
  apply PortRefSort.Sorted_sort.
Qed.

(**************************************************************************)
(** ** Active pairs *)

(** An [active pair] is a pair of distinct agents joined by a link between
    their main ports (port [0]). It is the reducible unit of an interaction
    net: a reduction step fires on exactly one active pair. [Ar] is carried
    for signature uniformity with the other net predicates ([well_formed],
    [is_free], [interface]); [is_active_pair] itself does not consult it. *)
Definition is_active_pair (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) : Prop :=
  a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0).

(** In a well-formed net, a port is the end of at most one link: if [pr1] is
    linked to [pr2] and to [pr3], then [pr2 = pr3]. This restates the
    port-injectivity condition [wf_ports] for linked ports and is the key fact
    behind the disjointness of active pairs. *)
Lemma link_unique (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (pr1 pr2 pr3 : port_ref) :
  has_link A N pr1 pr2 -> has_link A N pr1 pr3 -> pr2 = pr3.
Proof.
  intros H12 H13.
  (* H12 : In (pr1,pr2) \/ In (pr2,pr1); H13 : In (pr1,pr3) \/ In (pr3,pr1).
     In each case pr1 is an end of two links, l1 and l2. Either l1 = l2, in
     which case the equality of the pairs yields the result, or l1 <> l2, in
     which case wf_ports (port-injectivity) contradicts both ending at pr1. *)
  destruct H12 as [H12|H12]; destruct H13 as [H13|H13].
  - (* l1 = (pr1,pr2) [pr1 = fst], l2 = (pr1,pr3) [pr1 = fst] *)
    destruct (classic ((pr1, pr2) = (pr1, pr3))) as [Heq|Hneq].
    + injection Heq as H23. exact H23.
    + exfalso.
      apply (wf_ports H pr1 (pr1, pr2) (pr1, pr3) H12 H13 Hneq).
      split; [left; reflexivity | left; reflexivity].
  - (* l1 = (pr1,pr2) [pr1 = fst], l2 = (pr3,pr1) [pr1 = snd] *)
    destruct (classic ((pr1, pr2) = (pr3, pr1))) as [Heq|Hneq].
    + injection Heq as Hf Hs. subst pr3. exact Hs.
    + exfalso.
      apply (wf_ports H pr1 (pr1, pr2) (pr3, pr1) H12 H13 Hneq).
      split; [left; reflexivity | right; reflexivity].
  - (* l1 = (pr2,pr1) [pr1 = snd], l2 = (pr1,pr3) [pr1 = fst] *)
    destruct (classic ((pr2, pr1) = (pr1, pr3))) as [Heq|Hneq].
    + injection Heq as Hf Hs. subst pr2. exact Hs.
    + exfalso.
      apply (wf_ports H pr1 (pr2, pr1) (pr1, pr3) H12 H13 Hneq).
      split; [right; reflexivity | left; reflexivity].
  - (* l1 = (pr2,pr1) [pr1 = snd], l2 = (pr3,pr1) [pr1 = snd] *)
    destruct (classic ((pr2, pr1) = (pr3, pr1))) as [Heq|Hneq].
    + injection Heq as H23. exact H23.
    + exfalso.
      apply (wf_ports H pr1 (pr2, pr1) (pr3, pr1) H12 H13 Hneq).
      split; [right; reflexivity | right; reflexivity].
Qed.

(** Two active pairs in a well-formed net that share an agent are the same
    pair: if [a = c] then [b = d]. Consequently, DISTINCT active pairs share
    no agents at all — they are disjoint. This disjointness is the key
    ingredient of the strong-confluence proof: reducing one active pair leaves
    every other active pair intact, so two reductions at disjoint pairs
    commute. *)
Lemma pair_disjoint (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a b c d : nat)
      (Hab : is_active_pair A Ar N a b)
      (Hcd : is_active_pair A Ar N c d) :
  a = c -> b = d.
Proof.
  intros Hac.
  unfold is_active_pair in Hab, Hcd.
  destruct Hab as [Haneq Hrest]. destruct Hrest as [Haa Hrest2].
  destruct Hrest2 as [Hba Hablink].
  destruct Hcd as [Hcneq Hcrest]. destruct Hcrest as [Hca Hcrest2].
  destruct Hcrest2 as [Hda Hcdlink].
  subst c.
  (* Hablink : has_link (a,0) (b,0); Hcdlink : has_link (a,0) (d,0). *)
  exact (f_equal fst (link_unique A Ar N H (a, 0) (b, 0) (d, 0) Hablink Hcdlink)).
Qed.

(**************************************************************************)
(** ** Net isomorphism (equality up to renaming) *)

(** Two nets are [net_iso] when one can be obtained from the other by
    renaming ids: a function [ni_map] that bijects the id sets (distinct ids of
    [N1] get distinct names in [N2], and every id of [N2] is the image of a
    unique id of [N1]) while carrying the links and the wires along. An "id"
    here is an [is_id]: an agent id or a wire-end. [Ar] is carried for
    signature uniformity with the other net predicates; [net_iso] itself does
    not consult it.

    The clauses are [Permutation]s of the agent, link, and wire lists, not
    pointwise statements: the multiset of (id, label) pairs of [N2] is exactly
    the image, under [ni_map], of that of [N1], and likewise for links and
    wires. This pins down multiplicities and forbids extra or missing links or
    wires, which is what makes [net_iso] a genuine equivalence on well-formed
    nets (see [net_iso_reflexive], [net_iso_symmetric], [net_iso_transitive])
    and what lets a well-formed source yield a well-formed target
    ([net_iso_pres_wf]).

    [ni_inj] requires [ni_map] to be injective on the ids of [N1] — agent ids
    AND wire-ends ([is_id]), not just agent ids. This is essential: wire-ends
    live in the same [nat] id-space as agent ids, so a map that is injective on
    agent ids alone could still identify a wire-end with an agent id (or two
    wire-ends with each other), which would break symmetry and
    well-formedness-preservation. Stating injectivity on [is_id] rules out both
    counterexamples.

    [ni_wires] mirrors [ni_links]: it applies [ni_map] to both ends of each
    wire. There is no re-canonicalization — the wire-ends are renamed by the
    same map that renames agent-ids, which is what lets [raw_splice] (A3) be a
    [net_iso]-congruence (N's wires kept, the RHS's wires freshened). *)
Record net_iso (A : Type) (Ar : A -> nat) (N1 N2 : Net A) := mkNetIso {
  ni_map : nat -> nat;
  ni_agents : Permutation
                (map (fun p => (ni_map (fst p), snd p)) (nt_agents N1))
                (nt_agents N2);
  ni_inj : forall a1 a2,
    is_id A N1 a1 -> is_id A N1 a2
    -> ni_map a1 = ni_map a2 -> a1 = a2;
  ni_links : Permutation
               (map (fun l => ((ni_map (fst (fst l)), snd (fst l)),
                               (ni_map (fst (snd l)), snd (snd l))))
                   (nt_links N1))
               (nt_links N2);
  ni_wires : Permutation
               (map (fun p : nat * nat => (ni_map (fst p), ni_map (snd p))) (nt_wires N1))
               (nt_wires N2)
}.

(* The parameters [A], [Ar], [N1], [N2] are recoverable from a [net_iso]
   proof, so make them implicit in the projections: [ni_map H], [ni_agents H],
   [ni_inj H], [ni_links H] and [ni_wires H] read naturally. *)
Arguments ni_map {A Ar N1 N2} _.
Arguments ni_agents {A Ar N1 N2} _.
Arguments ni_inj {A Ar N1 N2} _.
Arguments ni_links {A Ar N1 N2} _.
Arguments ni_wires {A Ar N1 N2} _.
Arguments mkNetIso {A Ar N1 N2} _ _ _ _ _.

(**************************************************************************)
(** ** List and lookup facts used by the isomorphism *)

(** [map f (map g l) = map (fun x => f (g x)) l]. The stdlib has no named
    [map_comp]. *)
Lemma map_comp {A B C : Type} (f : B -> C) (g : A -> B) (l : list A) :
  map f (map g l) = map (fun x => f (g x)) l.
Proof.
  induction l as [|x rest IH]; simpl; [ reflexivity | f_equal; assumption ].
Qed.

(** If [f] acts as the identity on every element of [l], then [map f l = l]. *)
Lemma map_id_on_elements {A : Type} (f : A -> A) (l : list A)
      (Hid : forall x, In x l -> f x = x) : map f l = l.
Proof.
  induction l as [|x rest IH]; simpl.
  - reflexivity.
  - assert (Hx : f x = x).
    { apply Hid. left. reflexivity. }
    rewrite Hx.
    f_equal.
    apply IH.
    intros y Hy. apply Hid. right. exact Hy.
Qed.

(** If [b] occurs in [map f l], then it is the image of an element of [l]. *)
Lemma In_map_inv {A B : Type} (f : A -> B) (l : list A) (b : B) :
  In b (map f l) -> exists a, In a l /\ f a = b.
Proof.
  induction l as [|x rest IH]; intros H.
  - simpl in H. inversion H.
  - simpl in H. destruct H as [H|H].
    + exists x. split; [ left; reflexivity | exact H ].
    + destruct (IH H) as [a [Ha Hfa]]. exists a. split; [ right; exact Ha | exact Hfa ].
Qed.

(** If [a] occurs among the ids of [l], the lookup finds some label for it. *)
Lemma agent_label_In_map (A : Type) (a : nat) (l : list (nat * A)) :
  In a (map fst l) -> agent_label_lookup A a l <> None.
Proof.
  induction l as [| (id, lbl) rest IH]; intros H.
  - simpl in H. inversion H.
  - simpl in H. destruct H as [H|H].
    + subst a.
      unfold agent_label_lookup.
      assert (Hb : Nat.eqb id id = true) by (apply (proj2 (Nat.eqb_eq id id)); reflexivity).
      rewrite Hb. simpl. intro Heq. discriminate Heq.
    + destruct (Nat.eqb id a) eqn:Hb.
      * unfold agent_label_lookup.
        rewrite Hb. simpl. intro Heq. discriminate Heq.
      * unfold agent_label_lookup.
        rewrite Hb. simpl. apply IH. exact H.
Qed.

(** [has_agent] is membership of the id in the agent list. *)
Lemma has_agent_In (A : Type) (N : Net A) (a : nat) :
  has_agent A N a <-> In a (map fst (nt_agents N)).
Proof.
  unfold has_agent, agent_label.
  split.
  - intros H.
    assert (Hpos : exists la, agent_label_lookup A a (nt_agents N) = Some la).
    { destruct (agent_label_lookup A a (nt_agents N)) as [la|].
      + exists la. reflexivity.
      + exfalso. apply H. reflexivity. }
    destruct Hpos as [la Hal].
    apply (In_map fst (nt_agents N) (a, la)).
    exact (agent_label_Some_In A N a la Hal).
  - intros H.
    apply agent_label_In_map.
    exact H.
Qed.

(** Agents of [N1] are carried to agents of [N2] by [ni_map]. *)
Lemma net_iso_agent_fwd (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (a : nat) :
  has_agent A N1 a -> has_agent A N2 (ni_map H a).
Proof.
  intros Ha.
  apply (proj1 (has_agent_In A N1 a)) in Ha.
  apply In_map_inv in Ha as [p [Hp Hpa]].
  destruct p as [x lx].
  simpl in Hpa.
  subst x.
  apply (In_map (fun p => (ni_map H (fst p), snd p)) (nt_agents N1) (a, lx)) in Hp.
  apply (Permutation_in _ (ni_agents H)) in Hp.
  apply (proj2 (has_agent_In A N2 (ni_map H a))).
  apply (In_map fst (nt_agents N2) (ni_map H a, lx)).
  exact Hp.
Qed.

(** Ids of [N1] are carried to ids of [N2] by [ni_map]: an agent goes to an
    agent ([net_iso_agent_fwd]) and a wire-end goes to a wire-end (its wire is
    carried along by [ni_wires]). This is the [is_id]-level forward direction
    that the inverse-map machinery ([net_iso_inv_map]) needs. *)
Lemma net_iso_id_fwd (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (a : nat) :
  is_id A N1 a -> is_id A N2 (ni_map H a).
Proof.
  intros Hid.
  set (f := ni_map H).
  set (wiresf := fun p : nat * nat => (f (fst p), f (snd p))).
  unfold is_id in Hid.
  destruct Hid as [Ha|Hwe].
  - (* a is an agent of N1. *)
    left.
    exact (net_iso_agent_fwd A Ar N1 N2 H a Ha).
  - (* a is a wire-end of N1: its wire is carried to a wire of N2 by ni_wires. *)
    right.
    unfold is_wire_end in Hwe.
    destruct Hwe as [b Hwe].
    destruct Hwe as [Hwe|Hwe].
    + (* In (a, b) (nt_wires N1): (f a, f b) is a wire of N2. *)
      exists (f b).
      left.
      apply (Permutation_in _ (ni_wires H)).
      apply (In_map wiresf (nt_wires N1) (a, b)).
      exact Hwe.
    + (* In (b, a) (nt_wires N1): (f b, f a) is a wire of N2. *)
      exists (f b).
      right.
      apply (Permutation_in _ (ni_wires H)).
      apply (In_map wiresf (nt_wires N1) (b, a)).
      exact Hwe.
Qed.

(** Every agent of [N2] is the image, under [ni_map], of an agent of [N1]
    (unique, by [ni_inj]). Together with [net_iso_agent_fwd], [ni_map] is a
    bijection between the agent sets. *)
Lemma net_iso_surj (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (b : nat) :
  has_agent A N2 b -> exists a, has_agent A N1 a /\ ni_map H a = b.
Proof.
  intros Hb.
  apply (proj1 (has_agent_In A N2 b)) in Hb.
  apply In_map_inv in Hb as [p [Hp Hpb]].
  destruct p as [x lx].
  simpl in Hpb.
  subst x.
  apply (Permutation_in _ (Permutation_sym (ni_agents H))) in Hp.
  apply (In_map_inv (fun p : nat * A => (ni_map H (fst p), snd p)) (nt_agents N1) (b, lx))
         in Hp as [q [Hq Hfq]].
  destruct q as [a la].
  injection Hfq as Hf _.
  exists a.
  split.
  - apply (proj2 (has_agent_In A N1 a)).
    apply (In_map fst (nt_agents N1) (a, la)).
    exact Hq.
  - exact Hf.
Qed.

(** Every id of [N2] is the image, under [ni_map], of an id of [N1]: an agent
    is pulled back by [net_iso_surj] and a wire-end is pulled back by reversing
    [ni_wires] (the wire of [N2] is the image of a wire of [N1]). This is the
    [is_id]-level surjectivity that the inverse-map machinery
    ([net_iso_inv_map]) needs. *)
Lemma net_iso_id_surj (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (b : nat) :
  is_id A N2 b -> exists a, is_id A N1 a /\ ni_map H a = b.
Proof.
  intros Hid.
  set (f := ni_map H).
  set (wiresf := fun p : nat * nat => (f (fst p), f (snd p))).
  unfold is_id in Hid.
  destruct Hid as [Hb|Hwe].
  - (* b is an agent of N2: pull back by the agent surjectivity. *)
    destruct (net_iso_surj A Ar N1 N2 H b Hb) as [a [Ha Hfa]].
    exists a.
    split.
    + left. exact Ha.
    + exact Hfa.
  - (* b is a wire-end of N2: pull its wire back to a wire of N1. *)
    unfold is_wire_end in Hwe.
    destruct Hwe as [c Hwe].
    destruct Hwe as [Hwe|Hwe].
    + (* In (b, c) (nt_wires N2): (b, c) is the image of a wire (a, a') of N1
         with f a = b. *)
      apply (Permutation_in _ (Permutation_sym (ni_wires H))) in Hwe.
      apply In_map_inv in Hwe as [w [Hw Hwe']].
      destruct w as [a a'].
      assert (Hfa : f a = b). { exact (f_equal fst Hwe'). }
      exists a.
      split.
      * right.
        exists a'.
        left.
        exact Hw.
      * exact Hfa.
    + (* In (c, b) (nt_wires N2): (c, b) is the image of a wire (a, a') of N1
         with f a' = b. *)
      apply (Permutation_in _ (Permutation_sym (ni_wires H))) in Hwe.
      apply In_map_inv in Hwe as [w [Hw Hwe']].
      destruct w as [a a'].
      assert (Hfa' : f a' = b). { exact (f_equal snd Hwe'). }
      exists a'.
      split.
      * right.
        exists a.
        right.
        exact Hw.
      * exact Hfa'.
Qed.

(**************************************************************************)
(** ** The inverse of an isomorphism map *)

(** The largest agent id occurring in [N]'s agent list; [max_agent_id N + 1]
    is therefore an id that is not an agent of [N]. Used to define the
    inverse of an isomorphism map outside the agent sets. *)
Definition max_agent_id (A : Type) (N : Net A) : nat :=
  list_max (map fst (nt_agents N)).

(** Transitivity of [<=] on [nat]. *)
Lemma nat_le_trans (a b c : nat) : a <= b -> b <= c -> a <= c.
Proof.
  intros H1 H2. induction H2 as [|c' Hc' IH].
  - exact H1.
  - apply (le_S a c'). exact IH.
Qed.

(** An element of a list is at most its [list_max]. *)
Lemma list_max_upper_bound (l : list nat) (x : nat) :
  In x l -> x <= list_max l.
Proof.
  induction l as [|h t IH]; intros Hx.
  - simpl in Hx. inversion Hx.
  - simpl in Hx. destruct Hx as [Hx|Hx].
    + subst x. simpl. apply Nat.le_max_l.
    + apply (nat_le_trans x (list_max t) (list_max (h :: t))).
      * apply IH. exact Hx.
      * simpl. apply Nat.le_max_r.
Qed.

(** [max_agent_id A N + 1] is not an agent id of [N]. *)
Lemma max_agent_id_notin (A : Type) (N : Net A) :
  ~ has_agent A N (max_agent_id A N + 1).
Proof.
  intros H.
  apply (proj1 (has_agent_In A N (max_agent_id A N + 1))) in H.
  specialize (list_max_upper_bound (map fst (nt_agents N)) (max_agent_id A N + 1) H) as Hle.
  unfold max_agent_id in Hle.
  exfalso. lia.
Qed.

(** For [b] an id of [N2], the preimage of [b] under [f] in [N1]'s id set
    exists and is unique. The statement is for [is_id] (agent ids and
    wire-ends), not [has_agent] alone: the inverse of an isomorphism map must
    invert on the whole id set, and wire-ends live in the same [nat] id-space
    as agent ids. *)
Lemma net_iso_preimage_unique (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (f : nat -> nat)
      (Hfwd : forall a, is_id A N1 a -> is_id A N2 (f a))
      (Hinje : forall a1 a2,
                 is_id A N1 a1 -> is_id A N1 a2
                 -> f a1 = f a2 -> a1 = a2)
      (Hsurj : forall b,
                 is_id A N2 b -> exists a, is_id A N1 a /\ f a = b)
      (b : nat) (Hb : is_id A N2 b) :
  exists! a, is_id A N1 a /\ f a = b.
Proof.
  destruct (Hsurj b Hb) as [a0 [Ha0 Hf0]].
  refine (ex_intro _ a0 _).
  split.
  - exact (conj Ha0 Hf0).
  - intros a1 H1.
    destruct H1 as [Ha1 Hf1].
    symmetry.
    exact (Hinje a1 a0 Ha1 Ha0 (eq_trans Hf1 (eq_sym Hf0))).
Qed.

(** The inverse of an isomorphism map [f] between the id sets of [N1] and
    [N2]: for [b] an id of [N2], the unique id [a] of [N1] with [f a = b]; for
    [b] outside [N2]'s id set, an id outside [N1]'s id set (so the result still
    respects the id sets). The statement is for [is_id] (agent ids and
    wire-ends), not [has_agent] alone — a renaming is a bijection on all of the
    net's ids, and the definite description is keyed on [is_id A N2 b]. The
    case split uses [excluded_middle_informative] (a [Type]-valued sum) rather
    than [classic] ([Prop]-valued), because the result is a [nat] and [Prop]
    cannot be eliminated to build one. *)
Definition net_iso_inv_map (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (f : nat -> nat)
      (Hfwd : forall a, is_id A N1 a -> is_id A N2 (f a))
      (Hinje : forall a1 a2,
                 is_id A N1 a1 -> is_id A N1 a2
                 -> f a1 = f a2 -> a1 = a2)
      (Hsurj : forall b,
                 is_id A N2 b -> exists a, is_id A N1 a /\ f a = b)
      (b : nat) : nat :=
  match excluded_middle_informative (is_id A N2 b) with
  | left Hb =>
    proj1_sig (constructive_definite_description
               (fun a => is_id A N1 a /\ f a = b)
               (net_iso_preimage_unique A Ar N1 N2 f Hfwd Hinje Hsurj b Hb))
  | right _ =>
    max_agent_id A N1 + 1
  end.

(** On ids of [N2], the inverse map lands in [N1]'s id set and [f] restores
    [b]. Stated for [is_id] (agent ids and wire-ends), not [has_agent] alone. *)
Lemma net_iso_inv_map_spec (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (f : nat -> nat)
      (Hfwd : forall a, is_id A N1 a -> is_id A N2 (f a))
      (Hinje : forall a1 a2,
                 is_id A N1 a1 -> is_id A N1 a2
                 -> f a1 = f a2 -> a1 = a2)
      (Hsurj : forall b,
                 is_id A N2 b -> exists a, is_id A N1 a /\ f a = b)
      (b : nat) (Hb : is_id A N2 b) :
  is_id A N1 (net_iso_inv_map A Ar N1 N2 f Hfwd Hinje Hsurj b)
  /\ f (net_iso_inv_map A Ar N1 N2 f Hfwd Hinje Hsurj b) = b.
Proof.
  unfold net_iso_inv_map.
  destruct (excluded_middle_informative (is_id A N2 b)) as [Hb'|Hb'].
  - exact (proj2_sig (constructive_definite_description _
         (net_iso_preimage_unique A Ar N1 N2 f Hfwd Hinje Hsurj b Hb'))).
  - exfalso. apply Hb'. exact Hb.
Qed.

(**************************************************************************)
(** ** net_iso is an equivalence (on well-formed nets) *)

(** [net_iso] is reflexive. *)
Lemma net_iso_reflexive (A : Type) (Ar : A -> nat) (N : Net A) :
  net_iso A Ar N N.
Proof.
  refine (mkNetIso (fun a : nat => a) _ _ _ _).
  - simpl.
    assert (Heq : map (fun p : nat * A => (fst p, snd p)) (nt_agents N)
                   = nt_agents N).
    { apply map_id_on_elements.
      intros p _. destruct p as [a la]. reflexivity. }
    rewrite Heq. apply Permutation_refl.
  - intros a1 a2 _ _ Heq. simpl in Heq. exact Heq.
  - change (Permutation (map (fun l : port_ref * port_ref =>
                              ((fst (fst l), snd (fst l)),
                               (fst (snd l), snd (snd l))))
                             (nt_links N)) (nt_links N)).
    assert (Heq : map (fun l : port_ref * port_ref =>
                        ((fst (fst l), snd (fst l)),
                         (fst (snd l), snd (snd l))))
                   (nt_links N) = nt_links N).
    { apply map_id_on_elements.
      intros l _. destruct l as [[a p] [b q]]. reflexivity. }
    rewrite Heq. apply Permutation_refl.
  - (* ni_wires: the identity map on pairs, so the wire list is unchanged. *)
    simpl.
    assert (Heq : map (fun p : nat * nat => (fst p, snd p)) (nt_wires N)
                   = nt_wires N).
    { apply map_id_on_elements.
      intros w _. destruct w as [a b]. reflexivity. }
    rewrite Heq. apply Permutation_refl.
Qed.

(** [net_iso] is transitive. *)
Lemma net_iso_transitive (A : Type) (Ar : A -> nat) (N1 N2 N3 : Net A)
      (H12 : net_iso A Ar N1 N2) (H23 : net_iso A Ar N2 N3) :
  net_iso A Ar N1 N3.
Proof.
  set (f := ni_map H12).
  set (g := ni_map H23).
  set (mapf := fun p : nat * A => (f (fst p), snd p)).
  set (mapg := fun p : nat * A => (g (fst p), snd p)).
  set (mapfg := fun p : nat * A => (g (f (fst p)), snd p)).
  set (imgf := fun l : (nat * nat) * (nat * nat) =>
                 ((f (fst (fst l)), snd (fst l)), (f (fst (snd l)), snd (snd l)))).
  set (imgg := fun l : (nat * nat) * (nat * nat) =>
                 ((g (fst (fst l)), snd (fst l)), (g (fst (snd l)), snd (snd l)))).
  set (imgfg := fun l : (nat * nat) * (nat * nat) =>
                  ((g (f (fst (fst l))), snd (fst l)),
                   (g (f (fst (snd l))), snd (snd l)))).
  set (wiresf := fun p : nat * nat => (f (fst p), f (snd p))).
  set (wiresg := fun p : nat * nat => (g (fst p), g (snd p))).
  set (wiresfg := fun p : nat * nat => (g (f (fst p)), g (f (snd p)))).
  refine (mkNetIso (fun a => g (f a)) _ _ _ _).
  - (* ni_agents *)
    change (Permutation (map mapfg (nt_agents N1)) (nt_agents N3)).
    assert (Heq : map mapfg (nt_agents N1) = map mapg (map mapf (nt_agents N1))).
    { rewrite (map_comp mapg mapf (nt_agents N1)).
      f_equal. }
    rewrite Heq.
    apply (Permutation_trans (Permutation_map mapg (ni_agents H12))
                             (ni_agents H23)).
  - (* ni_inj: on ids (agents and wire-ends). [f] is injective on N1's ids by
        [ni_inj H12]; [g] is injective on N2's ids by [ni_inj H23], and [f]
        carries N1's ids to N2's ids by [net_iso_id_fwd]. *)
    intros a1 a2 Ha1 Ha2 Heq.
    apply (ni_inj H12 a1 a2 Ha1 Ha2).
    apply (ni_inj H23 (f a1) (f a2)
           (net_iso_id_fwd A Ar N1 N2 H12 a1 Ha1)
           (net_iso_id_fwd A Ar N1 N2 H12 a2 Ha2)) in Heq.
    exact Heq.
  - (* ni_links *)
    change (Permutation (map imgfg (nt_links N1)) (nt_links N3)).
    assert (Heq : map imgfg (nt_links N1) = map imgg (map imgf (nt_links N1))).
    { rewrite (map_comp imgg imgf (nt_links N1)).
      f_equal. }
    rewrite Heq.
    apply (Permutation_trans (Permutation_map imgg (ni_links H12))
                             (ni_links H23)).
  - (* ni_wires: compose the two wire permutations, mirroring ni_links. *)
    change (Permutation (map wiresfg (nt_wires N1)) (nt_wires N3)).
    assert (Heq : map wiresfg (nt_wires N1) = map wiresg (map wiresf (nt_wires N1))).
    { rewrite (map_comp wiresg wiresf (nt_wires N1)).
      f_equal. }
    rewrite Heq.
    apply (Permutation_trans (Permutation_map wiresg (ni_wires H12))
                             (ni_wires H23)).
Qed.

(** [net_iso] is symmetric on well-formed sources: the inverse of the
    renaming (constructed by [net_iso_inv_map]) witnesses the isomorphism in
    the other direction. The well-formedness of [N1] is used to ensure the
    link endpoints are agents, so that the inverse map acts as a true inverse
    on them. *)
Lemma net_iso_symmetric (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (Hwf : well_formed A Ar N1) :
  net_iso A Ar N2 N1.
Proof.
  set (f := ni_map H).
  (* The inverse map [g] inverts [f] on the whole id set (agents and wire-ends):
     the forward/surjectivity premises are the [is_id]-level ones, and the
     injectivity premise is the strengthened [ni_inj H]. *)
  set (Hfwd := fun a : nat => net_iso_id_fwd A Ar N1 N2 H a).
  set (Hsurj := fun b : nat => net_iso_id_surj A Ar N1 N2 H b).
  set (g := net_iso_inv_map A Ar N1 N2 f Hfwd (ni_inj H) Hsurj).
  set (agf := fun p : nat * A => (f (fst p), snd p)).
  set (agg := fun p : nat * A => (g (fst p), snd p)).
  set (imgf := fun l : (nat * nat) * (nat * nat) =>
                 ((f (fst (fst l)), snd (fst l)), (f (fst (snd l)), snd (snd l)))).
  set (imgg := fun l : (nat * nat) * (nat * nat) =>
                 ((g (fst (fst l)), snd (fst l)), (g (fst (snd l)), snd (snd l)))).
  set (wiresf := fun p : nat * nat => (f (fst p), f (snd p))).
  set (wiresg := fun p : nat * nat => (g (fst p), g (snd p))).
  refine (mkNetIso g _ _ _ _).
  - (* ni_agents: Permutation (map agg (nt_agents N2)) (nt_agents N1) *)
    assert (Hcomp : forall p, In p (nt_agents N1) -> (g (f (fst p)), snd p) = p).
    { intros p Hp.
      destruct p as [a la].
      change ((g (f a), la) = (a, la)).
      assert (Ha : has_agent A N1 a).
      { apply (proj2 (has_agent_In A N1 a)).
        apply (In_map fst (nt_agents N1) (a, la)).
        exact Hp. }
      assert (Hfa : has_agent A N2 (f a)).
      { exact (net_iso_agent_fwd A Ar N1 N2 H a Ha). }
      pose proof (net_iso_inv_map_spec A Ar N1 N2 f Hfwd (ni_inj H) Hsurj (f a) (or_introl Hfa)) as Hspec.
      assert (Hga : g (f a) = a).
      { apply (ni_inj H (g (f a)) a).
        - exact (proj1 Hspec).
        - left. exact Ha.
        - exact (proj2 Hspec). }
      f_equal. exact Hga. }
    change (Permutation (map agg (nt_agents N2)) (nt_agents N1)).
    assert (Hmc : map agg (map agf (nt_agents N1)) = nt_agents N1).
    { rewrite (map_comp agg agf (nt_agents N1)).
      apply map_id_on_elements.
      intros p Hp. exact (Hcomp p Hp). }
    rewrite <- Hmc.
    exact (Permutation_sym (Permutation_map agg (ni_agents H))).
  - (* ni_inj *)
    intros b1 b2 Hb1 Hb2 Heq.
    pose proof (net_iso_inv_map_spec A Ar N1 N2 f Hfwd (ni_inj H) Hsurj b1 Hb1) as Hs1.
    pose proof (net_iso_inv_map_spec A Ar N1 N2 f Hfwd (ni_inj H) Hsurj b2 Hb2) as Hs2.
    rewrite <- (proj2 Hs1).
    rewrite <- (proj2 Hs2).
    f_equal. exact Heq.
  - (* ni_links: Permutation (map imgg (nt_links N2)) (nt_links N1) *)
    assert (Hcomp : forall l, In l (nt_links N1) -> imgg (imgf l) = l).
    { intros l Hl.
      destruct l as [[a p] [b q]].
      destruct (wf_links Hwf a b p q Hl) as [Ha [Hb _]].
      assert (Hfa : has_agent A N2 (f a)).
      { exact (net_iso_agent_fwd A Ar N1 N2 H a Ha). }
      assert (Hfb : has_agent A N2 (f b)).
      { exact (net_iso_agent_fwd A Ar N1 N2 H b Hb). }
      pose proof (net_iso_inv_map_spec A Ar N1 N2 f Hfwd (ni_inj H) Hsurj (f a) (or_introl Hfa)) as Hsa.
      pose proof (net_iso_inv_map_spec A Ar N1 N2 f Hfwd (ni_inj H) Hsurj (f b) (or_introl Hfb)) as Hsb.
      assert (Hga : g (f a) = a).
      { apply (ni_inj H (g (f a)) a).
        - exact (proj1 Hsa).
        - left. exact Ha.
        - exact (proj2 Hsa). }
      assert (Hgb : g (f b) = b).
      { apply (ni_inj H (g (f b)) b).
        - exact (proj1 Hsb).
        - left. exact Hb.
        - exact (proj2 Hsb). }
      assert (H1 : (g (f a), p) = (a, p)).
      { f_equal. exact Hga. }
      assert (H2 : (g (f b), q) = (b, q)).
      { f_equal. exact Hgb. }
      change (((g (f a), p), (g (f b), q)) = ((a, p), (b, q))).
      f_equal.
      + exact H1.
      + exact H2. }
    change (Permutation (map imgg (nt_links N2)) (nt_links N1)).
    assert (Hmc : map imgg (map imgf (nt_links N1)) = nt_links N1).
    { rewrite (map_comp imgg imgf (nt_links N1)).
      apply map_id_on_elements.
      intros l Hl. exact (Hcomp l Hl). }
    rewrite <- Hmc.
    exact (Permutation_sym (Permutation_map imgg (ni_links H))).
  - (* ni_wires: Permutation (map wiresg (nt_wires N2)) (nt_wires N1).
       Mirror the ni_links argument: show wiresg (wiresf w) = w for each wire
       w of N1, i.e. g (f a) = a and g (f b) = b for the wire-ends a, b. This
       goes through by the same g o f = id argument as links/agents, now on
       [is_id]: for a wire-end a of N1, g (f a) = a by [net_iso_inv_map_spec]
       (stated for [is_id]) and the strengthened [ni_inj H]. *)
    change (Permutation (map wiresg (nt_wires N2)) (nt_wires N1)).
    assert (Hcomp : forall w, In w (nt_wires N1) -> wiresg (wiresf w) = w).
    { intros w Hw.
      destruct w as [a b].
      change ((g (f a), g (f b)) = (a, b)).
      f_equal.
      + (* g (f a) = a: a is a wire-end of N1. *)
        assert (Hwe_a : is_wire_end A N1 a).
        { exists b. left. exact Hw. }
        assert (Hid_fa : is_id A N2 (f a)).
        { exact (net_iso_id_fwd A Ar N1 N2 H a (or_intror Hwe_a)). }
        pose proof (net_iso_inv_map_spec A Ar N1 N2 f Hfwd (ni_inj H) Hsurj (f a) Hid_fa) as Hspec.
        assert (Hga : g (f a) = a).
        { apply (ni_inj H (g (f a)) a).
          - exact (proj1 Hspec).
          - right. exact Hwe_a.
          - exact (proj2 Hspec). }
        exact Hga.
      + (* g (f b) = b: b is a wire-end of N1. *)
        assert (Hwe_b : is_wire_end A N1 b).
        { exists a. right. exact Hw. }
        assert (Hid_fb : is_id A N2 (f b)).
        { exact (net_iso_id_fwd A Ar N1 N2 H b (or_intror Hwe_b)). }
        pose proof (net_iso_inv_map_spec A Ar N1 N2 f Hfwd (ni_inj H) Hsurj (f b) Hid_fb) as Hspec.
        assert (Hgb : g (f b) = b).
        { apply (ni_inj H (g (f b)) b).
          - exact (proj1 Hspec).
          - right. exact Hwe_b.
          - exact (proj2 Hspec). }
        exact Hgb. }
    assert (Hmc : map wiresg (map wiresf (nt_wires N1)) = nt_wires N1).
    { rewrite (map_comp wiresg wiresf (nt_wires N1)).
      apply map_id_on_elements.
      intros w Hw. exact (Hcomp w Hw). }
    rewrite <- Hmc.
    exact (Permutation_sym (Permutation_map wiresg (ni_wires H))).
Qed.

(**************************************************************************)
(** ** Well-formed nets *)

(** A well-formed net: a [Net] bundled with its [well_formed] proof. This is
    the domain on which [net_iso] is an equivalence relation (see
    [net_iso_equivalence]): symmetry of [net_iso] requires the source to be
    well-formed ([net_iso_symmetric]), so the equivalence is registered over
    well-formed nets rather than over all nets. *)
Record WfNet (A : Type) (Ar : A -> nat) := mkWfNet {
  wfn_net : Net A;
  wfn_well_formed : well_formed A Ar wfn_net
}.

(* The parameters [A], [Ar] are recoverable from a [WfNet], so make them
   implicit in the projections: [wfn_net N], [wfn_well_formed N] read
   naturally. *)
Arguments wfn_net {A Ar} _.
Arguments wfn_well_formed {A Ar} _.
Arguments mkWfNet {A Ar} _ _.

(**************************************************************************)
(** ** net_iso is an equivalence (on well-formed nets) *)

(** [net_iso] is an equivalence relation on well-formed nets: it is reflexive
    and transitive on all nets, and symmetric when the source is well-formed
    ([net_iso_symmetric]). The [Equivalence] class carries all three
    properties, so the instance is registered over [WfNet] (the subtype of
    well-formed nets), where symmetry is available. *)

(** The [Prop]-valued form of [net_iso] on well-formed nets. The [net_iso]
    record itself lives in [Set] (it carries the map [ni_map : nat -> nat]),
    while [Equivalence] requires a [Prop]-valued relation; this definition
    states the same three clauses with the map existentially quantified.
    [net_iso_to_on_wfnet] translates the record form to this one. The reverse
    direction is not a standalone lemma (the witness map cannot be extracted
    from a [Prop] existential into a [Set] record), but it is used internally
    in [net_iso_equivalence], where the goal is [Prop] and the destructed
    witness map can be rebuilt into a record. *)
Definition net_iso_on_wfnet (A : Type) (Ar : A -> nat) (N1 N2 : WfNet A Ar) : Prop :=
  exists (f : nat -> nat),
    Permutation (map (fun p => (f (fst p), snd p)) (nt_agents (wfn_net N1)))
                (nt_agents (wfn_net N2))
    /\ (forall a1 a2,
         is_id A (wfn_net N1) a1 -> is_id A (wfn_net N1) a2
         -> f a1 = f a2 -> a1 = a2)
    /\ Permutation (map (fun l => ((f (fst (fst l)), snd (fst l)),
                                   (f (fst (snd l)), snd (snd l))))
                      (nt_links (wfn_net N1)))
                  (nt_links (wfn_net N2))
    /\ Permutation (map (fun p : nat * nat => (f (fst p), f (snd p))) (nt_wires (wfn_net N1)))
                  (nt_wires (wfn_net N2)).

(** The record form implies the [Prop] form: the witness map is [ni_map]. *)
Lemma net_iso_to_on_wfnet (A : Type) (Ar : A -> nat) (N1 N2 : WfNet A Ar)
      (H : net_iso A Ar (wfn_net N1) (wfn_net N2)) :
  net_iso_on_wfnet A Ar N1 N2.
Proof.
  exists (ni_map H).
  split.
  - exact (ni_agents H).
  - split.
    + exact (ni_inj H).
    + split.
      * exact (ni_links H).
      * exact (ni_wires H).
Qed.

(** The [Equivalence] instance for [net_iso_on_wfnet]: [net_iso] is
    reflexive, symmetric, and transitive on well-formed nets. *)
Instance net_iso_equivalence (A : Type) (Ar : A -> nat) :
  Equivalence (net_iso_on_wfnet A Ar).
Proof.
  split.
  - (* reflexive: the identity map. *)
    intros N.
    apply (net_iso_to_on_wfnet A Ar N N).
    apply (net_iso_reflexive A Ar (wfn_net N)).
  - (* symmetric: unpack the witness map, rebuild the record, and apply
       [net_iso_symmetric] (which needs the source well-formed). The goal is
       [Prop], so destructing the existential is a legal elimination. *)
    intros N1 N2 H.
    destruct H as [f [Ha [Hi [Hl Hw]]]].
    assert (Hrec : net_iso A Ar (wfn_net N1) (wfn_net N2)).
    { refine (mkNetIso f _ _ _ _).
      - exact Ha.
      - exact Hi.
      - exact Hl.
      - exact Hw. }
    apply (net_iso_to_on_wfnet A Ar N2 N1).
    apply (net_iso_symmetric A Ar (wfn_net N1) (wfn_net N2) Hrec).
    exact (wfn_well_formed N1).
  - (* transitive: unpack both witness maps and rebuild both records. *)
    intros N1 N2 N3 H12 H23.
    destruct H12 as [f12 [Ha12 [Hi12 [Hl12 Hw12]]]].
    destruct H23 as [f23 [Ha23 [Hi23 [Hl23 Hw23]]]].
    assert (Hrec12 : net_iso A Ar (wfn_net N1) (wfn_net N2)).
    { refine (mkNetIso f12 _ _ _ _).
      - exact Ha12.
      - exact Hi12.
      - exact Hl12.
      - exact Hw12. }
    assert (Hrec23 : net_iso A Ar (wfn_net N2) (wfn_net N3)).
    { refine (mkNetIso f23 _ _ _ _).
      - exact Ha23.
      - exact Hi23.
      - exact Hl23.
      - exact Hw23. }
    apply (net_iso_to_on_wfnet A Ar N1 N3).
    apply (net_iso_transitive A Ar (wfn_net N1) (wfn_net N2) (wfn_net N3)
           Hrec12 Hrec23).
Qed.

(**************************************************************************)
(** ** Label and port preservation under an isomorphism *)

(** [net_iso] preserves agent labels: for an agent [a] of [N1], the label of
    [ni_map H a] in [N2] is the label of [a] in [N1]. The well-formedness of
    [N1] (unique agent ids) is what makes the label well-defined and lets the
    argument go through: any occurrence of the id [ni_map H a] in [N2]'s
    agent list is the image of the unique occurrence of [a] in [N1]'s. *)
Lemma net_iso_label (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (Hwf : well_formed A Ar N1)
      (a : nat) (Ha : has_agent A N1 a) :
  agent_label A N2 (ni_map H a) = agent_label A N1 a.
Proof.
  set (f := ni_map H).
  set (agentmap := fun p : nat * A => (f (fst p), snd p)).
  destruct (agent_label A N1 a) as [la|] eqn:Hlook.
  - (* Hlook : agent_label N1 a = Some la; the goal is already
       [agent_label N2 (f a) = Some la] (the destructed term was rewritten). *)
    assert (Hagent : In (a, la) (nt_agents N1)).
    { exact (agent_label_Some_In A N1 a la Hlook). }
    assert (Himg : In (f a, la) (map agentmap (nt_agents N1))).
    { apply (In_map agentmap (nt_agents N1) (a, la)). exact Hagent. }
    assert (Hn2 : In (f a, la) (nt_agents N2)).
    { apply (Permutation_in _ (ni_agents H)) in Himg. exact Himg. }
    apply (agent_label_lookup_In A (f a) (nt_agents N2) la Hn2).
    intros l1 l2 H1 H2.
    apply (Permutation_in _ (Permutation_sym (ni_agents H))) in H1.
    apply (Permutation_in _ (Permutation_sym (ni_agents H))) in H2.
    apply In_map_inv in H1 as [p1 [Hp1 Hf1]].
    apply In_map_inv in H2 as [p2 [Hp2 Hf2]].
    destruct p1 as [a1 la1].
    destruct p2 as [a2 la2].
    injection Hf1 as Hf1a Hf1l.
    injection Hf2 as Hf2a Hf2l.
    subst l1 l2.
    assert (Ha1 : has_agent A N1 a1).
    { apply (proj2 (has_agent_In A N1 a1)).
      apply (In_map fst (nt_agents N1) (a1, la1)).
      exact Hp1. }
    assert (Ha2 : has_agent A N1 a2).
    { apply (proj2 (has_agent_In A N1 a2)).
      apply (In_map fst (nt_agents N1) (a2, la2)).
      exact Hp2. }
    assert (Heq1 : a1 = a).
    { exact (ni_inj H a1 a (or_introl Ha1) (or_introl Ha) Hf1a). }
    assert (Heq2 : a2 = a).
    { exact (ni_inj H a2 a (or_introl Ha2) (or_introl Ha) Hf2a). }
    subst a1 a2.
    exact (wf_ids_functional Hwf a la1 la2 Hp1 Hp2).
  - (* Hlook : agent_label N1 a = None: impossible, [a] is an agent of [N1]. *)
    exfalso.
    apply Ha.
    exact Hlook.
Qed.

(** [net_iso] preserves port usage: for an agent [a] of [N1], the port [p] is
    an end of some link of [N1] iff it is an end of some link of [N2] at agent
    [ni_map H a]. The forward direction follows a link of [N1] to its image in
    [N2]; the backward direction pulls a link of [N2] back to its unique
    preimage in [N1] (the link map is injective on the links of a well-formed
    [N1], by [ni_inj] on the link endpoints, which [wf_links] guarantees are
    agents). *)
Lemma net_iso_port_used (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (Hwf : well_formed A Ar N1)
      (a : nat) (Ha : has_agent A N1 a) (p : nat) :
  port_used A N1 (a, p) <-> port_used A N2 (ni_map H a, p).
Proof.
  set (f := ni_map H).
  set (imgf := fun l : (nat * nat) * (nat * nat) =>
                 ((f (fst (fst l)), snd (fst l)),
                  (f (fst (snd l)), snd (snd l)))).
  split.
  - (* forward: a link of [N1] ending at (a,p) maps to a link of [N2]
       ending at (f a, p). *)
    intro Hpu1.
    destruct Hpu1 as [l1 [Hl1 Hle1]].
    exists (imgf l1).
    split.
    + apply (Permutation_in _ (ni_links H)).
      apply (In_map imgf (nt_links N1) l1).
      exact Hl1.
    + destruct l1 as [[a1 p1] [b1 q1]].
      destruct Hle1 as [Hle1|Hle1].
      * (* fst l1 = (a, p) *)
        injection Hle1 as Hap Hpp.
        subst a1 p1.
        left.
        reflexivity.
      * (* snd l1 = (a, p) *)
        injection Hle1 as Hap Hpp.
        subst b1 q1.
        right.
        reflexivity.
  - (* backward: a link of [N2] ending at (f a, p) has a unique preimage link
       of [N1] ending at (a, p). *)
    intro Hpu2.
    destruct Hpu2 as [l2 [Hl2 Hle2]].
    apply (Permutation_in _ (Permutation_sym (ni_links H))) in Hl2.
    apply In_map_inv in Hl2 as [l1 [Hl1 Hle1]].
    subst l2.
    destruct l1 as [[a1 p1] [b1 q1]].
    destruct Hle2 as [Hle2|Hle2].
    * (* (f a, p) = (f a1, p1) *)
      injection Hle2 as Hfa Hpa.
      subst p.
      assert (Ha1 : has_agent A N1 a1).
      { destruct (wf_links Hwf a1 b1 p1 q1 Hl1) as [Ha1 _]. exact Ha1. }
      assert (Heq : a = a1).
      { exact (ni_inj H a a1 (or_introl Ha) (or_introl Ha1) (eq_sym Hfa)). }
      exists ((a1, p1), (b1, q1)).
      split.
      + exact Hl1.
      + subst a1.
        left.
        reflexivity.
    * (* (f a, p) = (f b1, q1) *)
      injection Hle2 as Hfa Hpa.
      subst p.
      assert (Hb1 : has_agent A N1 b1).
      { destruct (wf_links Hwf a1 b1 p1 q1 Hl1) as [_ [Hb1 _]]. exact Hb1. }
      assert (Heq : a = b1).
      { exact (ni_inj H a b1 (or_introl Ha) (or_introl Hb1) (eq_sym Hfa)). }
      exists ((a1, p1), (b1, q1)).
      split.
      + exact Hl1.
      + subst b1.
        right.
        reflexivity.
Qed.

(** [net_iso] preserves freeness of ports: for an agent [a] of [N1] and any
    port [p], [p] is a free port of [a] in [N1] iff it is a free port of
    [ni_map H a] in [N2]. The three ingredients of [is_free] are each carried
    over: the label ([net_iso_label]), the arity bound (the same label), and
    port usage ([net_iso_port_used]). This is the core fact behind
    [net_iso_pres_interface]. *)
Lemma net_iso_is_free (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (Hwf : well_formed A Ar N1)
      (a : nat) (Ha : has_agent A N1 a) (p : nat) :
  is_free A Ar N1 (a, p) <-> is_free A Ar N2 (ni_map H a, p).
Proof.
  set (f := ni_map H).
  split.
  - (* forward *)
    intro Hf1.
    destruct Hf1 as [la [Hal [Hrange Hpu]]].
    exists la.
    split.
    + rewrite <- Hal.
      exact (net_iso_label A Ar N1 N2 H Hwf a Ha).
    + split.
      * exact Hrange.
      * intro Hpu2.
        apply Hpu.
        exact (proj2 (net_iso_port_used A Ar N1 N2 H Hwf a Ha p) Hpu2).
  - (* backward *)
    intro Hf2.
    destruct Hf2 as [la [Hal [Hrange Hpu]]].
    exists la.
    split.
    + change (agent_label A N1 a = Some la).
      rewrite <- (net_iso_label A Ar N1 N2 H Hwf a Ha).
      exact Hal.
    + split.
      * exact Hrange.
      * intro Hpu1.
        apply Hpu.
        exact (proj1 (net_iso_port_used A Ar N1 N2 H Hwf a Ha p) Hpu1).
Qed.

(**************************************************************************)
(** ** Preservation of well-formedness, active pairs, and the interface *)

(** A well-formed net is mapped to a well-formed net by an isomorphism: each
    of the four well-formedness conditions is carried along by the agent and
    link permutations. Unique ids survive because [ni_map] is injective on the
    source agent set ([ni_inj]); valid links survive because a link of [N2]
    pulls back to a valid link of [N1]; port-injectivity and distinct ends
    survive because the link map is a bijection on the links of a well-formed
    net. (§4.2: the net invariants are invariant under renaming.) *)
Lemma net_iso_pres_wf (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (Hwf : well_formed A Ar N1) :
  well_formed A Ar N2.
Proof.
  set (f := ni_map H).
  set (agentmap := fun p : nat * A => (f (fst p), snd p)).
  set (imgf := fun l : (nat * nat) * (nat * nat) =>
                 ((f (fst (fst l)), snd (fst l)),
                  (f (fst (snd l)), snd (snd l)))).
  refine (mkWellFormed A Ar N2 _ _ _ _ _).
  - (* wf_ids: NoDup (map fst (nt_agents N2)) *)
    assert (Hperm : Permutation (map (fun p : nat * A => f (fst p)) (nt_agents N1))
                                 (map fst (nt_agents N2))).
    { assert (Heq : map (fun p : nat * A => fst p) (map agentmap (nt_agents N1))
                       = map (fun p : nat * A => f (fst p)) (nt_agents N1)).
      { now rewrite (map_comp (fun p : nat * A => fst p) agentmap (nt_agents N1)). }
      rewrite <- Heq.
      apply (Permutation_map (fun p : nat * A => fst p) (ni_agents H)). }
    apply (Permutation_NoDup Hperm).
    rewrite <- (map_comp f fst (nt_agents N1)).
    apply Injective_map_NoDup_in.
    + intros x y Hx Hy Hf.
      assert (Hax : has_agent A N1 x).
      { apply (proj2 (has_agent_In A N1 x)). exact Hx. }
      assert (Hay : has_agent A N1 y).
      { apply (proj2 (has_agent_In A N1 y)). exact Hy. }
      exact (ni_inj H x y (or_introl Hax) (or_introl Hay) Hf).
    + exact (wf_ids Hwf).
  - (* wf_links *)
    intros a b p q Hl.
    apply (Permutation_in _ (Permutation_sym (ni_links H))) in Hl.
    apply In_map_inv in Hl as [l [Hl1 Hle]].
    destruct l as [[a1 p1] [b1 q1]].
    change (((f a1, p1), (f b1, q1)) = (a, p, (b, q))) in Hle.
    inversion Hle.
    destruct (wf_links Hwf a1 b1 p1 q1 Hl1) as [Ha1 [Hb1 Hbounds]].
    split.
    + exact (net_iso_agent_fwd A Ar N1 N2 H a1 Ha1).
    + split.
      * exact (net_iso_agent_fwd A Ar N1 N2 H b1 Hb1).
      * intros la lb Hal Halb.
        change (agent_label A N2 (ni_map H a1) = Some la) in Hal.
        change (agent_label A N2 (ni_map H b1) = Some lb) in Halb.
        assert (Hla : agent_label A N1 a1 = Some la).
        { rewrite (net_iso_label A Ar N1 N2 H Hwf a1 Ha1) in Hal.
          exact Hal. }
        assert (Hlb : agent_label A N1 b1 = Some lb).
        { rewrite (net_iso_label A Ar N1 N2 H Hwf b1 Hb1) in Halb.
          exact Halb. }
        rewrite <- H2, <- H4.
        exact (Hbounds la lb Hla Hlb).
  - (* wf_ports *)
    intros pr l1 l2 Hl1 Hl2 Hneq.
    intro Hcontra.
    destruct Hcontra as [Hl1pr Hl2pr].
    apply (Permutation_in _ (Permutation_sym (ni_links H))) in Hl1.
    apply (Permutation_in _ (Permutation_sym (ni_links H))) in Hl2.
    apply In_map_inv in Hl1 as [l1' [Hl1' Hle1]].
    apply In_map_inv in Hl2 as [l2' [Hl2' Hle2]].
    destruct l1' as [[a1 p1] [b1 q1]].
    destruct l2' as [[a2 p2] [b2 q2]].
    subst l1 l2.
    assert (Ha1 : has_agent A N1 a1).
    { exact (proj1 (wf_link_agents A Ar N1 Hwf a1 b1 p1 q1 Hl1')). }
    assert (Hb1 : has_agent A N1 b1).
    { exact (proj2 (wf_link_agents A Ar N1 Hwf a1 b1 p1 q1 Hl1')). }
    assert (Ha2 : has_agent A N1 a2).
    { exact (proj1 (wf_link_agents A Ar N1 Hwf a2 b2 p2 q2 Hl2')). }
    assert (Hb2 : has_agent A N1 b2).
    { exact (proj2 (wf_link_agents A Ar N1 Hwf a2 b2 p2 q2 Hl2')). }
    assert (Hneq' : ((a1, p1), (b1, q1)) <> ((a2, p2), (b2, q2))).
    { intro Heq.
      exfalso.
      apply Hneq.
      change (imgf ((a1, p1), (b1, q1)) = imgf ((a2, p2), (b2, q2))).
      f_equal.
      exact Heq. }
    destruct Hl1pr as [Hl1pr|Hl1pr]; destruct Hl2pr as [Hl2pr|Hl2pr].
    + (* pr = (f a1, p1) = (f a2, p2) *)
      change ((f a1, p1) = pr) in Hl1pr.
      change ((f a2, p2) = pr) in Hl2pr.
      assert (Heq : (f a1, p1) = (f a2, p2)).
      { rewrite Hl1pr, <- Hl2pr. reflexivity. }
      injection Heq as Hfa Hpa.
      subst p2.
      assert (Heq' : a1 = a2).
      { exact (ni_inj H a1 a2 (or_introl Ha1) (or_introl Ha2) Hfa). }
      subst a2.
      exfalso.
      apply (wf_ports Hwf (a1, p1) ((a1, p1), (b1, q1)) ((a1, p1), (b2, q2))
                      Hl1' Hl2' Hneq').
      split; [left; reflexivity | left; reflexivity].
    + (* pr = (f a1, p1) = (f b2, q2) *)
      change ((f a1, p1) = pr) in Hl1pr.
      change ((f b2, q2) = pr) in Hl2pr.
      assert (Heq : (f a1, p1) = (f b2, q2)).
      { rewrite Hl1pr, <- Hl2pr. reflexivity. }
      injection Heq as Hfa Hpa.
      subst q2.
      assert (Heq' : a1 = b2).
      { exact (ni_inj H a1 b2 (or_introl Ha1) (or_introl Hb2) Hfa). }
      subst b2.
      exfalso.
      apply (wf_ports Hwf (a1, p1) ((a1, p1), (b1, q1)) ((a2, p2), (a1, p1))
                      Hl1' Hl2' Hneq').
      split; [left; reflexivity | right; reflexivity].
    + (* pr = (f b1, q1) = (f a2, p2) *)
      change ((f b1, q1) = pr) in Hl1pr.
      change ((f a2, p2) = pr) in Hl2pr.
      assert (Heq : (f b1, q1) = (f a2, p2)).
      { rewrite Hl1pr, <- Hl2pr. reflexivity. }
      injection Heq as Hfa Hqa.
      subst p2.
      assert (Heq' : b1 = a2).
      { exact (ni_inj H b1 a2 (or_introl Hb1) (or_introl Ha2) Hfa). }
      subst a2.
      exfalso.
      apply (wf_ports Hwf (b1, q1) ((a1, p1), (b1, q1)) ((b1, q1), (b2, q2))
                      Hl1' Hl2' Hneq').
      split; [right; reflexivity | left; reflexivity].
    + (* pr = (f b1, q1) = (f b2, q2) *)
      change ((f b1, q1) = pr) in Hl1pr.
      change ((f b2, q2) = pr) in Hl2pr.
      assert (Heq : (f b1, q1) = (f b2, q2)).
      { rewrite Hl1pr, <- Hl2pr. reflexivity. }
      injection Heq as Hfa Hqa.
      subst q2.
      assert (Heq' : b1 = b2).
      { exact (ni_inj H b1 b2 (or_introl Hb1) (or_introl Hb2) Hfa). }
      subst b2.
      exfalso.
      apply (wf_ports Hwf (b1, q1) ((a1, p1), (b1, q1)) ((a2, p2), (b1, q1))
                      Hl1' Hl2' Hneq').
      split; [right; reflexivity | right; reflexivity].
  - (* wf_ends *)
    intros l Hl.
    intro Heq.
    apply (Permutation_in _ (Permutation_sym (ni_links H))) in Hl.
    apply In_map_inv in Hl as [l1 [Hl1 Hle]].
    destruct l1 as [[a1 p1] [b1 q1]].
    subst l.
    injection Heq as Hfa Hpa.
    assert (Ha1 : has_agent A N1 a1).
    { exact (proj1 (wf_link_agents A Ar N1 Hwf a1 b1 p1 q1 Hl1)). }
    assert (Hb1 : has_agent A N1 b1).
    { exact (proj2 (wf_link_agents A Ar N1 Hwf a1 b1 p1 q1 Hl1)). }
    assert (Heq1 : a1 = b1).
    { exact (ni_inj H a1 b1 (or_introl Ha1) (or_introl Hb1) Hfa). }
    assert (Hends : (a1, p1) = (b1, q1)).
    { f_equal.
      + exact Heq1.
      + exact Hpa. }
    exfalso.
    apply (wf_ends Hwf ((a1, p1), (b1, q1)) Hl1).
    exact Hends.
  - (* wf_wires: NoDup (wire_ends A N2). The wires of N2 are the f-images of
        the wires of N1 (ni_wires H), so the flattened wire-ends of N2 are a
        permutation of map f (wire_ends A N1). Since f is injective on N1's
        wire-ends (the strengthened ni_inj H, which covers wire-ends) and
        wire_ends A N1 is NoDup (wf_wires Hwf), map f (wire_ends A N1) is NoDup,
        and NoDup is preserved under permutation. *)
    set (wiresf := fun p : nat * nat => (f (fst p), f (snd p))).
    set (ends := fun p : nat * nat => fst p :: snd p :: nil).
    (* wire_ends A N2 is a permutation of map f (wire_ends A N1). *)
    assert (Hperm : Permutation (map f (wire_ends A N1)) (wire_ends A N2)).
    { change (Permutation (map f (concat (map ends (nt_wires N1))))
                        (concat (map ends (nt_wires N2)))).
      rewrite (map_concat f (map ends (nt_wires N1))).
      (* Now: Permutation (concat (map (map f) (map ends (nt_wires N1))))
                    (concat (map ends (nt_wires N2))). *)
      assert (Hmap : map (map f) (map ends (nt_wires N1))
                     = map (fun p : nat * nat => f (fst p) :: f (snd p) :: nil) (nt_wires N1)).
      { rewrite (map_map ends (map f) (nt_wires N1)).
        apply map_ext.
        intros p. destruct p as [a b]. simpl. reflexivity. }
      rewrite Hmap.
      (* Now: Permutation (concat (map (fun p => f (fst p) :: f (snd p) :: nil) (nt_wires N1)))
                    (concat (map ends (nt_wires N2))). *)
      assert (Hwperm : Permutation (map ends (nt_wires N2))
                                 (map (fun p : nat * nat => f (fst p) :: f (snd p) :: nil) (nt_wires N1))).
      { assert (Hrev : map (fun p : nat * nat => f (fst p) :: f (snd p) :: nil) (nt_wires N1)
                       = map ends (map wiresf (nt_wires N1))).
        { symmetry.
          rewrite (map_map wiresf ends (nt_wires N1)).
          apply map_ext.
          intros p. destruct p as [a b]. simpl. reflexivity. }
        rewrite Hrev.
        apply (Permutation_map ends (Permutation_sym (ni_wires H))). }
      apply (Permutation_sym (Permutation_concat _ _ Hwperm)). }
    apply (Permutation_NoDup Hperm).
    (* NoDup (map f (wire_ends A N1)): f is injective on N1's wire-ends. *)
    apply Injective_map_NoDup_in.
    + intros x y Hx Hy Hf.
      assert (Hxw : is_wire_end A N1 x).
      { unfold wire_ends in Hx. apply wire_end_In_list in Hx. exact Hx. }
      assert (Hyw : is_wire_end A N1 y).
      { unfold wire_ends in Hy. apply wire_end_In_list in Hy. exact Hy. }
      exact (ni_inj H x y (or_intror Hxw) (or_intror Hyw) Hf).
    + exact (wf_wires Hwf).
Qed.

(** [net_iso] preserves active pairs: if [a] and [b] form an active pair in
    [N1], then their images form an active pair in [N2]. Distinctness survives
    by [ni_inj] (the images of two distinct agents of [N1] differ); the agent
    conditions survive by [net_iso_agent_fwd]; and the link between port 0 of
    [a] and port 0 of [b] is carried to the corresponding link of [N2] by the
    link permutation [ni_links]. (§4.3: reduction steps are preserved.) *)
Lemma net_iso_pres_active_pair (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (a b : nat) :
  is_active_pair A Ar N1 a b -> is_active_pair A Ar N2 (ni_map H a) (ni_map H b).
Proof.
  set (f := ni_map H).
  set (imgf := fun l : (nat * nat) * (nat * nat) =>
                 ((f (fst (fst l)), snd (fst l)),
                  (f (fst (snd l)), snd (snd l)))).
  intro Hap.
  destruct Hap as [Hneq [Haa [Hba Hablink]]].
  unfold is_active_pair.
  refine (conj _ (conj _ (conj _ _))).
  - (* f a <> f b: the images of two distinct agents of [N1] differ. *)
    intro Heq.
    apply Hneq.
    exact (ni_inj H a b (or_introl Haa) (or_introl Hba) Heq).
  - exact (net_iso_agent_fwd A Ar N1 N2 H a Haa).
  - exact (net_iso_agent_fwd A Ar N1 N2 H b Hba).
  - (* the link (a,0)-(b,0) of [N1] maps to the link (f a,0)-(f b,0) of [N2]. *)
    destruct Hablink as [Hl|Hl].
    + left.
      apply (Permutation_in _ (ni_links H)).
      apply (In_map imgf (nt_links N1) ((a, 0), (b, 0))).
      exact Hl.
    + right.
      apply (Permutation_in _ (ni_links H)).
      apply (In_map imgf (nt_links N1) ((b, 0), (a, 0))).
      exact Hl.
Qed.

(** [net_iso] preserves the interface: the free ports of [N1], with their agent
    ids renamed by [ni_map], are exactly the free ports of [N2] (as a
    [Permutation]). The forward direction sends a free port of [N1] to its
    image, which is free in [N2] by [net_iso_is_free]; the backward direction
    pulls a free port of [N2] back to the unique free port of [N1] mapping to
    it (surjectivity of [ni_map] on agents, [net_iso_surj]). Both interfaces
    are duplicate-free, so the elementwise inclusion yields a [Permutation].
    (§4.3: the observable boundary of the net is invariant under renaming.) *)
Lemma net_iso_pres_interface (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H : net_iso A Ar N1 N2) (Hwf : well_formed A Ar N1) :
  Permutation (map (fun pr : port_ref => (ni_map H (fst pr), snd pr))
                  (interface A Ar N1))
              (interface A Ar N2).
Proof.
  set (f := ni_map H).
  set (mapf := fun pr : port_ref => (f (fst pr), snd pr)).
  assert (Hwf2 : well_formed A Ar N2).
  { exact (net_iso_pres_wf A Ar N1 N2 H Hwf). }
  (* forward: a free port of [N1] maps to a free port of [N2]. *)
  assert (Hfwd : forall pr, In pr (interface A Ar N1) -> In (mapf pr) (interface A Ar N2)).
  { intros pr Hin.
    destruct pr as [a p].
    assert (Hfree : is_free A Ar N1 (a, p)).
    { exact (interface_free A Ar N1 Hwf (a, p) Hin). }
    destruct Hfree as [la [Hal Hrest]].
    destruct Hrest as [Hrange Hpu].
    assert (Ha : has_agent A N1 a).
    { unfold has_agent.
      intro Hnone.
      change (agent_label A N1 a = Some la) in Hal.
      rewrite Hal in Hnone.
      discriminate Hnone. }
    apply (free_in_interface A Ar N2 Hwf2 (f a, p)).
    apply (proj1 (net_iso_is_free A Ar N1 N2 H Hwf a Ha p)).
    exists la.
    split.
    + exact Hal.
    + split.
      * exact Hrange.
      * exact Hpu. }
  (* backward: a free port of [N2] is the image of a free port of [N1]. *)
  assert (Hbwd : forall pr, In pr (interface A Ar N2) ->
                         exists pr', In pr' (interface A Ar N1) /\ mapf pr' = pr).
  { intros pr Hin.
    assert (Hfree : is_free A Ar N2 pr).
    { exact (interface_free A Ar N2 Hwf2 pr Hin). }
    destruct Hfree as [la [Hal Hrest]].
    destruct Hrest as [Hrange Hpu].
    destruct pr as [b q].
    assert (Ha2 : has_agent A N2 b).
    { unfold has_agent.
      intro Hnone.
      change (agent_label A N2 b = Some la) in Hal.
      rewrite Hal in Hnone.
      discriminate Hnone. }
    destruct (net_iso_surj A Ar N1 N2 H b Ha2) as [a [Ha1 Heq]].
    change (f a = b) in Heq.
    exists (a, q).
    split.
    - (* (a, q) is a free port of [N1]. *)
      apply (free_in_interface A Ar N1 Hwf (a, q)).
      apply (proj2 (net_iso_is_free A Ar N1 N2 H Hwf a Ha1 q)).
      exists la.
      split.
      + change (agent_label A N2 (f a) = Some la).
        rewrite Heq.
        exact Hal.
      + split.
        * exact Hrange.
        * change (~ port_used A N2 (f a, q)).
          rewrite Heq.
          exact Hpu.
    - (* mapf (a, q) = (b, q). *)
      change ((f a, q) = (b, q)).
      rewrite Heq.
      reflexivity. }
  (* [mapf] is injective on the interface of [N1] (its agent ids are unique). *)
  assert (Hinj : forall x y, In x (interface A Ar N1) -> In y (interface A Ar N1) ->
                         mapf x = mapf y -> x = y).
  { intros x y Hx Hy Hmfeq.
    destruct x as [a1 p1].
    destruct y as [a2 p2].
    assert (Hfree1 : is_free A Ar N1 (a1, p1)).
    { exact (interface_free A Ar N1 Hwf (a1, p1) Hx). }
    assert (Hfree2 : is_free A Ar N1 (a2, p2)).
    { exact (interface_free A Ar N1 Hwf (a2, p2) Hy). }
    destruct Hfree1 as [la1 [Hal1 _]].
    destruct Hfree2 as [la2 [Hal2 _]].
    assert (Ha1 : has_agent A N1 a1).
    { unfold has_agent. intro Hn.
      change (agent_label A N1 a1 = Some la1) in Hal1.
      rewrite Hal1 in Hn. discriminate Hn. }
    assert (Ha2 : has_agent A N1 a2).
    { unfold has_agent. intro Hn.
      change (agent_label A N1 a2 = Some la2) in Hal2.
      rewrite Hal2 in Hn. discriminate Hn. }
    change ((f a1, p1) = (f a2, p2)) in Hmfeq.
    injection Hmfeq as Hfa Hpa.
    subst p2.
    assert (Heq : a1 = a2).
    { exact (ni_inj H a1 a2 (or_introl Ha1) (or_introl Ha2) Hfa). }
    subst a2.
    reflexivity. }
  (* the image list is duplicate-free. *)
  assert (Hnodupm : NoDup (map mapf (interface A Ar N1))).
  { apply Injective_map_NoDup_in.
    + exact Hinj.
    + exact (interface_nodup A Ar N1 Hwf). }
  (* both lists are duplicate-free and elementwise equivalent: a [Permutation]. *)
  apply NoDup_Permutation.
  - exact Hnodupm.
  - exact (interface_nodup A Ar N2 Hwf2).
  - intros y.
    split.
    + (* In y (map mapf (interface N1)) -> In y (interface N2) *)
      intro Hy.
      apply In_map_inv in Hy as [pr [Hpr Hye]].
      subst y.
      exact (Hfwd pr Hpr).
    + (* In y (interface N2) -> In y (map mapf (interface N1)) *)
      intro Hy.
      destruct (Hbwd y Hy) as [pr [Hpr Hye]].
      subst y.
      apply (In_map mapf (interface A Ar N1) pr).
      exact Hpr.
Qed.

(**************************************************************************)
(** ** Wires are inert to the agent-port interface *)

(** Wires are standalone edges whose two ends are not agent ports. The
    agent-port interface — [is_free], [free_ports_of] and [interface] — is
    built purely from [nt_agents] and [nt_links] (via [agent_label] and
    [port_used]/[port_used_b]); none of these definitions consult
    [nt_wires]. Hence two nets that agree on their agents and links have the
    same free ports and the same interface, whatever their wires. These three
    lemmas make that invariance explicit: the wire field is inert to the
    agent-port interface. *)

(** [is_free] is unaffected by the wires: two nets with the same agents and
    links have the same free port references. The witness label [la] and the
    arity bound are carried over unchanged (they depend only on [nt_agents]);
    the "not an end of any link" clause is carried over because [port_used]
    depends only on [nt_links]. *)
Lemma wires_inert_is_free (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (Hags : nt_agents N1 = nt_agents N2)
      (Hlnk : nt_links N1 = nt_links N2)
      (pr : port_ref) :
  is_free A Ar N1 pr <-> is_free A Ar N2 pr.
Proof.
  unfold is_free.
  assert (Hal : agent_label A N1 (agent_of pr) = agent_label A N2 (agent_of pr)).
  { unfold agent_label. rewrite Hags. reflexivity. }
  assert (Hpu : port_used A N1 pr <-> port_used A N2 pr).
  { unfold port_used.
    split.
    - intro H. destruct H as [l [Hl Hle]]. exists l. split.
      + rewrite Hlnk in Hl. exact Hl.
      + exact Hle.
    - intro H. destruct H as [l [Hl Hle]]. exists l. split.
      + rewrite <- Hlnk in Hl. exact Hl.
      + exact Hle. }
  split.
  - (* N1 -> N2 *)
    intro H. destruct H as [la [Hal' [Hrange Hpu']]].
    exists la.
    split.
    + rewrite Hal in Hal'. exact Hal'.
    + split.
      * exact Hrange.
      * intro Hpu''.
        apply (proj2 Hpu) in Hpu''.
        exact (Hpu' Hpu'').
  - (* N2 -> N1 *)
    intro H. destruct H as [la [Hal' [Hrange Hpu']]].
    exists la.
    split.
    + rewrite <- Hal in Hal'. exact Hal'.
    + split.
      * exact Hrange.
      * intro Hpu''.
        apply (proj1 Hpu) in Hpu''.
        exact (Hpu' Hpu'').
Qed.

(** [free_ports_of] is unaffected by the wires: two nets with the same agents
    and links compute the same free-port list for a given agent. Only
    [nt_links] is consulted (via [port_used_b]); [Hags] is carried for
    uniformity with the other invariance lemmas. *)
Lemma wires_inert_free_ports (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (Hags : nt_agents N1 = nt_agents N2)
      (Hlnk : nt_links N1 = nt_links N2)
      (a : nat) (alpha : A) :
  free_ports_of A Ar N1 a alpha = free_ports_of A Ar N2 a alpha.
Proof.
  unfold free_ports_of, port_used_b.
  rewrite Hlnk.
  reflexivity.
Qed.

(** [interface] is unaffected by the wires: two nets with the same agents and
    links have the same interface. This follows by pushing the agent and link
    equalities through [free_ports_of] (and hence through the [flat_map] and
    the sort). *)
Lemma wires_inert_interface (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (Hags : nt_agents N1 = nt_agents N2)
      (Hlnk : nt_links N1 = nt_links N2) :
  interface A Ar N1 = interface A Ar N2.
Proof.
  unfold interface, free_ports_of, port_used_b.
  rewrite Hlnk, Hags.
  reflexivity.
Qed.

(**************************************************************************)
(** ** Wire-free carry-over *)

(** The wire extension is conservative: for a wire-free net ([nt_wires = nil])
    the new fields and conjuncts are trivial, so the pre-wire theorems hold
    unchanged. The three lemmas below are representative — the
    well-formedness and isomorphism reductions, and the wire-independence of
    the interface — and the rest of the pre-wire theorems carry over by the
    same argument. *)

(** For a wire-free net, [well_formed] reduces exactly to the four pre-wire
    conditions: the fifth conjunct [wf_wires] is [NoDup nil], which is
    trivially true. This is the carry-over that lets every pre-wire
    well-formedness argument apply unchanged to wire-free nets. *)
Lemma well_formed_wirefree (A : Type) (Ar : A -> nat)
      (ags : list (nat * A)) (lks : list (port_ref * port_ref)) :
  well_formed A Ar (mkNet A ags lks nil) <->
    NoDup (map fst ags)
    /\ (forall a b p q, In ((a, p), (b, q)) lks
        -> has_agent A (mkNet A ags lks nil) a
        /\ has_agent A (mkNet A ags lks nil) b
        /\ forall la lb,
             agent_label A (mkNet A ags lks nil) a = Some la
             -> agent_label A (mkNet A ags lks nil) b = Some lb
             -> p <= Ar la /\ q <= Ar lb)
    /\ (forall pr l1 l2, In l1 lks -> In l2 lks -> l1 <> l2
        -> ~(link_end l1 pr /\ link_end l2 pr))
    /\ (forall l, In l lks -> fst l <> snd l).
Proof.
  split.
  - intro H.
    exact (conj (wf_ids H) (conj (wf_links H) (conj (wf_ports H) (wf_ends H)))).
  - intro H.
    destruct H as [Hids [Hlinks [Hports Hends]]].
    refine (mkWellFormed A Ar (mkNet A ags lks nil) _ _ _ _ _).
    + exact Hids.
    + exact Hlinks.
    + exact Hports.
    + exact Hends.
    + unfold wire_ends.
      simpl.
      apply NoDup_nil.
Qed.

(** For wire-free [N1] and [N2], [net_iso] reduces to the four pre-wire
    conjuncts: the [ni_wires] conjunct is [Permutation nil nil] (trivial), and
    [ni_inj] — stated for [is_id] — reduces to the agent-based injectivity via
    [wire_free_is_id] (a wire-free net has no wire-ends, so [is_id] coincides
    with [has_agent]). Because [net_iso] lives in [Set] (not [Prop]), the
    reduction is stated as two implications rather than an [iff]: the
    projection and the introduction. *)

(** Projection: a [net_iso] between wire-free nets yields the four pre-wire
    conjuncts, with [ni_inj] specialized from [is_id] to [has_agent]. *)
Lemma net_iso_wirefree_proj (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H1 : nt_wires N1 = nil) (H2 : nt_wires N2 = nil)
      (H : net_iso A Ar N1 N2) :
  exists f : nat -> nat,
    Permutation (map (fun p => (f (fst p), snd p)) (nt_agents N1)) (nt_agents N2)
    /\ (forall a1 a2, has_agent A N1 a1 -> has_agent A N1 a2 -> f a1 = f a2 -> a1 = a2)
    /\ Permutation (map (fun l : port_ref * port_ref =>
                          ((f (fst (fst l)), snd (fst l)),
                           (f (fst (snd l)), snd (snd l))))
                      (nt_links N1)) (nt_links N2).
Proof.
  exists (ni_map H).
  split.
  - exact (ni_agents H).
  - split.
    + intros a1 a2 Haa1 Haa2 Hf.
      exact (ni_inj H a1 a2 (or_introl Haa1) (or_introl Haa2) Hf).
    + exact (ni_links H).
Qed.

(** Introduction: the four pre-wire conjuncts yield a [net_iso] between
    wire-free nets. The [ni_wires] conjunct is discharged as
    [Permutation nil nil], and [ni_inj] is lifted from [has_agent] to [is_id]
    using [wire_free_is_id]. *)
Lemma net_iso_wirefree_intro (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
      (H1 : nt_wires N1 = nil) (H2 : nt_wires N2 = nil)
      (f : nat -> nat)
      (Hagents : Permutation (map (fun p => (f (fst p), snd p)) (nt_agents N1)) (nt_agents N2))
      (Hin : forall a1 a2, has_agent A N1 a1 -> has_agent A N1 a2 -> f a1 = f a2 -> a1 = a2)
      (Hlinks : Permutation (map (fun l : port_ref * port_ref =>
                                   ((f (fst (fst l)), snd (fst l)),
                                    (f (fst (snd l)), snd (snd l))))
                              (nt_links N1)) (nt_links N2)) :
  net_iso A Ar N1 N2.
Proof.
  refine (mkNetIso f _ _ _ _).
  - exact Hagents.
  - intros a1 a2 Hid1 Hid2 Hf.
    assert (Haa1 : has_agent A N1 a1).
    { exact (wire_free_is_id A N1 a1 H1 Hid1). }
    assert (Haa2 : has_agent A N1 a2).
    { exact (wire_free_is_id A N1 a2 H1 Hid2). }
    exact (Hin a1 a2 Haa1 Haa2 Hf).
  - exact Hlinks.
  - rewrite H1, H2.
    simpl.
    apply Permutation_refl.
Qed.

(** The interface of a net is independent of its wires: adding or removing
    wires does not change the agent-port interface. This is the concrete
    instance of [wires_inert_interface] where the two nets differ only in
    [nt_wires]. *)
Lemma interface_wirefree_invariant (A : Type) (Ar : A -> nat)
      (ags : list (nat * A)) (lks : list (port_ref * port_ref)) (ws : list (nat * nat)) :
  interface A Ar (mkNet A ags lks nil) = interface A Ar (mkNet A ags lks ws).
Proof.
  apply wires_inert_interface.
  - reflexivity.
  - reflexivity.
Qed.
