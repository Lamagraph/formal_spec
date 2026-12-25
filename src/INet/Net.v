(**
 * Net — the interaction-net data model.
 *
 * Defines nets as graphs of agents joined by links: the [Net] record, the
 * [well_formed] predicate, free ports and the net interface, active pairs,
 * the agent-id bound [max_agent_id] and its lemmas, and [WfNet], the subtype
 * of well-formed nets. The up-to-renaming isomorphism [net_iso] under which
 * every reduction result in this theory is stated lives in [NetIso].
 *
 * This module is the bottom of the [INet] stack in the {@ docs/design.md}
 * layout: it depends on nothing inside [INet] and is depended on by
 * [Agent], [NetIso], and [Rewrite].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Logic.Classical.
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
    agents joined by undirected links.
    * [nt_agents] stores the agents as a list of (id, label) pairs;
    * [nt_links] stores the links as a list of pairs of port references.

    Agents and links are kept as separate data, faithful to the graph
    definition: no symmetry invariant is imposed on [nt_links] (a link may be
    stored in either orientation), and the invariants that make a net
    meaningful are captured by the [well_formed] predicate below. *)
Record Net (A : Type) := mkNet {
  nt_agents : list (nat * A);
  nt_links  : list (port_ref * port_ref)
}.

(* The label type [A] is recoverable from the net, so make it implicit in the
   projections: [nt_agents N] and [nt_links N] read naturally. *)
Arguments nt_agents {A} _.
Arguments nt_links {A} _.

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
(** ** Lexicographic order on port references *)

(** [PortRefOrder] is the lexicographic order on port references — agent id
    first, then port number — as a total boolean order, the interface required
    by the stdlib sorting functor. It is defined before [well_formed] because
    the [wf_canonical] condition references [mk_link], which needs this order. *)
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

(** [mk_link e1 e2] is the canonical orientation of the (unordered) link
    joining [e1] and [e2]: the pair sorted in [PortRefOrder.leb] order. Giving
    wire links this canonical orientation identifies the two splice orders that
    materialize the same physical wire in opposite directions. Defined before
    [well_formed] because the [wf_canonical] condition references it. *)
Definition mk_link (e1 e2 : port_ref) : port_ref * port_ref :=
  if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1).

(**************************************************************************)
(** ** Well-formedness *)

(** [well_formed A Ar N] is the well-formedness predicate for a net [N] of
    label type [A] under the arity function [Ar : A -> nat] (the arity of a
    label is the number of its auxiliary ports; the port-range check needs it,
    which is why [Ar] is a parameter).

    It is a record whose five fields are the five well-formedness conditions,
    each exposed as a named projection so that later modules can address them
    individually (this is the "projection lemma" for each condition — no
    separate lemma is needed, [wf_ids H], [wf_links H], [wf_ports H],
    [wf_canonical H] and [wf_ends H] extract the corresponding conjunct from a
    proof [H]):
    * [wf_ids] — unique agent ids: no agent id appears more than once in the
      agent list. This makes the label of a present agent well-defined (the
      consequence [wf_ids_functional]: no id carries two labels) and is what
      lets [interface] enumerate the agents' ports without duplicates;
    * [wf_links] — valid links: every link joins two present agents, and each
      end's port number is in range for that agent's arity;
    * [wf_ports] — port-injectivity: no port is an end of two distinct links;
    * [wf_canonical] — canonical link orientation: every link is stored in its
      canonical orientation ([mk_link] form). A net has at most one link between
      any two ports, and its orientation is fixed to the canonical one; this
      makes [mk_link] the identity on the net's links, which is what keeps the
      canonicalized link comparison ([net_iso.ni_links]) injective;
    * [wf_ends] — distinct link ends: the two ends of each link differ. *)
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
  wf_canonical : forall l, In l (nt_links N) -> l = mk_link (fst l) (snd l);
  wf_ends : forall l, In l (nt_links N) -> fst l <> snd l
}.

(* The parameters [A], [Ar], [N] are recoverable from a [well_formed] proof,
   so make them implicit in the projections: [wf_ids H], [wf_links H],
   [wf_ports H], [wf_canonical H] and [wf_ends H] read naturally. *)
Arguments wf_ids {A Ar N} _.
Arguments wf_links {A Ar N} _.
Arguments wf_ports {A Ar N} _.
Arguments wf_canonical {A Ar N} _.
Arguments wf_ends {A Ar N} _.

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

(** [mk_link e1 e2] is sorted: its first end precedes its second. *)
Lemma mk_link_sorted (e1 e2 : port_ref) :
  port_ref_le (fst (mk_link e1 e2)) (snd (mk_link e1 e2)).
Proof.
  unfold mk_link.
  destruct (PortRefOrder.leb e1 e2) eqn:H.
  - change (port_ref_le e1 e2).
    apply (proj1 (port_ref_leb_spec e1 e2)). exact H.
  - change (port_ref_le e2 e1).
    apply (proj1 (port_ref_leb_spec e2 e1)).
    destruct (PortRefOrder.leb_total e1 e2) as [Ht|Ht].
    + exfalso. rewrite Ht in H. discriminate H.
    + exact Ht.
Qed.

(** [mk_link e1 e2] is a link whose two ends are exactly [e1] and [e2]. *)
Lemma mk_link_ends (e1 e2 : port_ref) :
  link_end (mk_link e1 e2) e1 /\ link_end (mk_link e1 e2) e2.
Proof.
  unfold mk_link, link_end.
  destruct (PortRefOrder.leb e1 e2) eqn:H.
  - split.
    + left. reflexivity.
    + right. reflexivity.
  - split.
    + right. reflexivity.
    + left. reflexivity.
Qed.

(** An endpoint of [mk_link e1 e2] is one of [e1] or [e2] (the canonical
    orientation does not change the set of ends). *)
Lemma mk_link_end_cases (e1 e2 e : port_ref) :
  link_end (mk_link e1 e2) e -> e = e1 \/ e = e2.
Proof.
  unfold mk_link, link_end.
  destruct (PortRefOrder.leb e1 e2) eqn:H.
  - intros He. destruct He as [He|He].
    + left. symmetry. exact He.
    + right. symmetry. exact He.
  - intros He. destruct He as [He|He].
    + right. symmetry. exact He.
    + left. symmetry. exact He.
Qed.

(** [mk_link] is symmetric: the canonical orientation does not depend on the
    order in which the two ends are given. *)
Lemma mk_link_comm (e1 e2 : port_ref) : mk_link e1 e2 = mk_link e2 e1.
Proof.
  unfold mk_link.
  destruct e1 as [a1 p1]. destruct e2 as [a2 p2].
  destruct (PortRefOrder.leb (a1, p1) (a2, p2)) eqn:H1.
  { destruct (PortRefOrder.leb (a2, p2) (a1, p1)) eqn:H2.
    { (* both directions hold: the ends coincide *)
      assert (Hle1 : a1 < a2 \/ (a1 = a2 /\ p1 <= p2)).
      { apply (proj1 (port_ref_leb_spec (a1, p1) (a2, p2))). exact H1. }
      assert (Hle2 : a2 < a1 \/ (a2 = a1 /\ p2 <= p1)).
      { apply (proj1 (port_ref_leb_spec (a2, p2) (a1, p1))). exact H2. }
      destruct Hle1 as [Hlt1|[Heq1 Hle1']].
      { destruct Hle2 as [Hlt2|[Heq2 Hle2']].
        { lia. }
        { subst a2. lia. } }
      { subst a2.
        destruct Hle2 as [Hlt2|[Heq2 Hle2']].
        { lia. }
        { assert (Hpeq : p1 = p2). { lia. }
          subst p2. simpl. reflexivity. } } }
    { simpl. reflexivity. } }
  { destruct (PortRefOrder.leb (a2, p2) (a1, p1)) eqn:H2.
    { simpl. reflexivity. }
    { (* neither direction holds: contradicts totality *)
      exfalso.
      destruct (PortRefOrder.leb_total (a1, p1) (a2, p2)) as [Ht|Ht].
      { rewrite H1 in Ht. discriminate Ht. }
      { rewrite H2 in Ht. discriminate Ht. } } }
Qed.

(** [mk_link] is idempotent: canonicalizing an already-canonical link is a
    no-op. Together with [mk_link_comm] this makes canonicalizing *both* sides
    of a link comparison orientation-insensitive (used by [net_iso.ni_links]). *)
Lemma mk_link_idempotent (a b : port_ref) :
  mk_link (fst (mk_link a b)) (snd (mk_link a b)) = mk_link a b.
Proof.
  pose proof (mk_link_sorted a b) as Hsorted.
  destruct (mk_link a b) as [x y].
  assert (Hxy : PortRefOrder.leb x y = true).
  { apply (proj2 (port_ref_leb_spec x y)). exact Hsorted. }
  change ((if PortRefOrder.leb x y then (x, y) else (y, x)) = (x, y)).
  rewrite Hxy.
  simpl.
  reflexivity.
Qed.

(** [mk_link] is the identity on an already-canonical link: if [l] is stored in
    its canonical orientation ([wf_canonical]), re-canonicalizing it is a no-op.
    This is what makes [mk_link] injective on the links of a well-formed net. *)
Lemma mk_link_id_on_canonical (l : port_ref * port_ref)
      (H : l = mk_link (fst l) (snd l)) :
  mk_link (fst l) (snd l) = l.
Proof.
  symmetry. exact H.
Qed.

(** [mk_link e1 e2] computes to [(e1, e2)] when [e1] precedes [e2]. *)
Lemma mk_link_leb_true (e1 e2 : port_ref) (H : PortRefOrder.leb e1 e2 = true) :
  mk_link e1 e2 = (e1, e2).
Proof.
  change ((if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = (e1, e2)).
  rewrite H. simpl. reflexivity.
Qed.

(** [mk_link e1 e2] computes to [(e2, e1)] when [e2] precedes [e1]. *)
Lemma mk_link_leb_false (e1 e2 : port_ref) (H : PortRefOrder.leb e1 e2 = false) :
  mk_link e1 e2 = (e2, e1).
Proof.
  change ((if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = (e2, e1)).
  rewrite H. simpl. reflexivity.
Qed.

(** Canonicalization is invariant under endpoint-renaming: for a renaming
    [img] that acts independently on each endpoint (as agent-id renaming does),
    [mk_link (fst (img l)) (snd (img l))] = [mk_link (fst (img (mk_link (fst l)
    (snd l)))) (snd (img (mk_link (fst l) (snd l))))]. In words: renaming a link
    and canonicalizing gives the same result whether the link was canonicalized
    before renaming or not. This is what makes [net_iso.ni_links] (which
    canonicalizes both sides) well-behaved under composition and inversion. *)
Lemma mk_link_can_rename (h : nat -> nat) (l : port_ref * port_ref) :
  let img := fun l : port_ref * port_ref =>
              ((h (fst (fst l)), snd (fst l)), (h (fst (snd l)), snd (snd l))) in
  mk_link (fst (img l)) (snd (img l))
  = mk_link (fst (img (mk_link (fst l) (snd l))))
            (snd (img (mk_link (fst l) (snd l)))).
Proof.
  simpl.
  destruct l as [e1 e2].
  simpl.
  destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
  - (* [mk_link e1 e2 = (e1, e2)]: the renaming sees the same link *)
    rewrite (mk_link_leb_true e1 e2 Hleb).
    simpl. reflexivity.
  - (* [mk_link e1 e2 = (e2, e1)]: the renaming commutes with the swap, and
         canonicalization is swap-invariant ([mk_link_comm]) *)
    rewrite (mk_link_leb_false e1 e2 Hleb).
    simpl.
    rewrite mk_link_comm.
    reflexivity.
Qed.

(** Canonicalization ([mk_link]) preserves [link_end]: a port [x] is an end of
    a link [l] iff it is an end of [l]'s canonical form. Canonicalization only
    reorders the two endpoints, and [link_end] is symmetric in them. *)
Lemma link_end_mk_link (l : port_ref * port_ref) (x : port_ref) :
  link_end (mk_link (fst l) (snd l)) x <-> link_end l x.
Proof.
  split.
  - (* [link_end (mk_link ...) x -> link_end l x] *)
    intros H. destruct l as [e1 e2].
    change (e1 = x \/ e2 = x).
    simpl in H.
    change (fst (mk_link e1 e2) = x \/ snd (mk_link e1 e2) = x) in H.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    + rewrite (mk_link_leb_true e1 e2 Hleb) in H.
      simpl in H.
      exact H.
    + rewrite (mk_link_leb_false e1 e2 Hleb) in H.
      simpl in H.
      destruct H as [H|H].
      * right. exact H.
      * left. exact H.
  - (* [link_end l x -> link_end (mk_link ...) x] *)
    intros H. destruct l as [e1 e2].
    simpl in H. simpl.
    change (e1 = x \/ e2 = x) in H.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    + rewrite (mk_link_leb_true e1 e2 Hleb).
      change (e1 = x \/ e2 = x).
      destruct H as [H|H].
      * left. exact H.
      * right. exact H.
    + rewrite (mk_link_leb_false e1 e2 Hleb).
      change (e2 = x \/ e1 = x).
      destruct H as [H|H].
      * right. exact H.
      * left. exact H.
Qed.

(** [In y (map f l)] yields a witness [x] in [l] with [f x = y] (no
    injectivity of [f] required). *)
Lemma In_map_witness (A B : Type) (f : A -> B) (l : list A) (y : B) :
  In y (map f l) -> exists x, In x l /\ f x = y.
Proof.
  induction l as [|x xl IH].
  - intros H. exfalso. exact H.
  - intros H.
    destruct H as [Hh|Ht].
    + exists x. split.
      * exact (or_introl eq_refl).
      * exact Hh.
    + destruct (IH Ht) as [x0 [Hx0 Hfx0]].
      exists x0. split.
      * right. exact Hx0.
      * exact Hfx0.
Qed.

(** Equality of two canonicalized links determines the endpoint
    correspondence: the ends either match in order or are swapped. Canonical
    orientation sorts the two ends, so [mk_link X Y = mk_link X' Y'] means the
    (multi)set of ends {[X, Y]} equals {[X', Y']}. This case analysis is what
    lets the well-formedness transfer ([net_iso_pres_wf]) recover the endpoint
    correspondence under the canonicalized link comparison. *)
Lemma mk_link_eq_cases (X Y X' Y' : port_ref)
    (H : mk_link X Y = mk_link X' Y') :
  (X = X' /\ Y = Y') \/ (X = Y' /\ Y = X').
Proof.
  destruct (PortRefOrder.leb X Y) eqn:Hxy.
  - (* Hxy = true: mk_link X Y = (X, Y) *)
    destruct (PortRefOrder.leb X' Y') eqn:Hxy'.
    + (* Hxy' = true: (X, Y) = (X', Y') *)
      rewrite (mk_link_leb_true X Y Hxy), (mk_link_leb_true X' Y' Hxy') in H.
      injection H as HXX' HYY'.
      left. split; assumption.
    + (* Hxy' = false: (X, Y) = (Y', X') *)
      rewrite (mk_link_leb_true X Y Hxy), (mk_link_leb_false X' Y' Hxy') in H.
      injection H as HXY' HYY'.
      right. split; assumption.
  - (* Hxy = false: mk_link X Y = (Y, X) *)
    destruct (PortRefOrder.leb X' Y') eqn:Hxy'.
    + (* Hxy' = true: (Y, X) = (X', Y') *)
      rewrite (mk_link_leb_false X Y Hxy), (mk_link_leb_true X' Y' Hxy') in H.
      injection H as HYX' HXY'.
      right. split; assumption.
    + (* Hxy' = false: (Y, X) = (Y', X') *)
      rewrite (mk_link_leb_false X Y Hxy), (mk_link_leb_false X' Y' Hxy') in H.
      injection H as HYY' HXX'.
      left. split; assumption.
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
(** ** Agent id bounds *)

(** The largest agent id occurring in [N]'s agent list; [max_agent_id A N + 1]
    is therefore an id that is not an agent of [N]. Used, e.g., to define the
    inverse of an isomorphism map outside the agent sets ([NetIso]). *)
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

(** Every agent id of [N] is [<= max_agent_id A N]: agent ids are elements of
    the agent-id list, and [list_max] bounds every element of its list. This is
    the bound that freshening ([fresh_id] in [Rewrite]) and the
    join-isomorphism boundaries use: a freshened id must avoid every agent id
    of [N], and the identity range of a join isomorphism must cover every agent
    id of [N]. *)
Lemma agent_id_le_max_agent_id (A : Type) (N : Net A) (a : nat) :
  has_agent A N a -> a <= max_agent_id A N.
Proof.
  intros Ha.
  apply (proj1 (has_agent_In A N a)) in Ha.
  unfold max_agent_id.
  apply (list_max_upper_bound (map fst (nt_agents N)) a Ha).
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

(** Boolean test for [has_agent]: the id occurs among the agent ids. *)
Definition has_agent_b (A : Type) (N : Net A) (a : nat) : bool :=
  existsb (fun id => Nat.eqb id a) (map fst (nt_agents N)).

(** Boolean equality on port references, componentwise. *)
Definition port_ref_eqb (p q : port_ref) : bool :=
  Nat.eqb (fst p) (fst q) && Nat.eqb (snd p) (snd q).

(** Boolean test for [has_link] between the main ports of [a] and [b],
    accepting either stored orientation of the link. *)
Definition has_link_b (A : Type) (N : Net A) (a b : nat) : bool :=
  existsb (fun l =>
    (port_ref_eqb (fst l) (a, 0) && port_ref_eqb (snd l) (b, 0)) ||
    (port_ref_eqb (fst l) (b, 0) && port_ref_eqb (snd l) (a, 0)))
    (nt_links N).

(** Boolean test for an active pair in canonical orientation [a < b]:
    [is_active_pair_b A N a b = true] iff [a < b] and the two agents
    are joined by a main-port link. [Ar] is unused, as in
    [is_active_pair]. *)
Definition is_active_pair_b (A : Type) (N : Net A) (a b : nat) : bool :=
  Nat.ltb a b && has_agent_b A N a && has_agent_b A N b && has_link_b A N a b.

Lemma has_agent_b_spec (A : Type) (N : Net A) (a : nat) :
  has_agent_b A N a = true <-> has_agent A N a.
Proof.
  unfold has_agent_b. rewrite existsb_exists.
  split.
  - intros [id [Hin Heq]]. apply Nat.eqb_eq in Heq. subst id.
    apply (proj2 (has_agent_In A N a)). exact Hin.
  - intros H. apply (proj1 (has_agent_In A N a)) in H.
    exists a. split; [exact H | apply Nat.eqb_refl].
Qed.

Lemma port_ref_eqb_spec (p q : port_ref) :
  port_ref_eqb p q = true <-> p = q.
Proof.
  destruct p as [p1 p2]; destruct q as [q1 q2]. simpl.
  unfold port_ref_eqb. simpl. rewrite !andb_true_iff, !Nat.eqb_eq.
  split.
  - intros [H1 H2]. subst q1 q2. reflexivity.
  - intros H. injection H as H2 H1. subst q1 q2. split; reflexivity.
Qed.

Lemma has_link_b_spec (A : Type) (N : Net A) (a b : nat) :
  has_link_b A N a b = true <-> has_link A N (a, 0) (b, 0).
Proof.
  unfold has_link_b, has_link. rewrite existsb_exists.
  split.
  - intros [l [Hin Hl]]. destruct l as [[x p] [y q]]. simpl in Hl.
    destruct (proj1 (orb_true_iff _ _) Hl) as [H|H];
      apply andb_true_iff in H; destruct H as [H1 H2];
      apply port_ref_eqb_spec in H1; apply port_ref_eqb_spec in H2;
      injection H1 as Hx Hp; injection H2 as Hy Hq; subst x; subst p; subst y; subst q.
    + left. exact Hin.
    + right. exact Hin.
  - intros [Hin|Hin].
    + exists ((a, 0), (b, 0)). split; [exact Hin|]. simpl.
      assert (H1 : port_ref_eqb (a, 0) (a, 0) = true)
        by (apply port_ref_eqb_spec; reflexivity).
      assert (H2 : port_ref_eqb (b, 0) (b, 0) = true)
        by (apply port_ref_eqb_spec; reflexivity).
      rewrite H1, H2. simpl. reflexivity.
    + exists ((b, 0), (a, 0)). split; [exact Hin|]. simpl.
      assert (H1 : port_ref_eqb (b, 0) (b, 0) = true)
        by (apply port_ref_eqb_spec; reflexivity).
      assert (H2 : port_ref_eqb (a, 0) (a, 0) = true)
        by (apply port_ref_eqb_spec; reflexivity).
      rewrite H1, H2. simpl. apply orb_true_r.
Qed.

Lemma is_active_pair_b_spec (A : Type) (N : Net A) (a b : nat) :
  is_active_pair_b A N a b = true <->
  a < b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0).
Proof.
  unfold is_active_pair_b. repeat rewrite andb_true_iff.
  rewrite Nat.ltb_lt, has_agent_b_spec, has_agent_b_spec, has_link_b_spec.
  tauto.
Qed.

(** The canonical list of active pairs of [N]: every pair of agent ids
    in the range [0 .. max_agent_id A N] (both orientations are
    enumerated, then the filter keeps exactly the canonical [a < b]
    orientation), filtered by [is_active_pair_b]. [Ar] is carried for
    signature uniformity with [is_active_pair]; the test does not
    consult it. *)
Definition active_pairs_list (A : Type) (Ar : A -> nat) (N : Net A) : list (nat * nat) :=
  filter (fun p => is_active_pair_b A N (fst p) (snd p))
         (list_prod (seq 0 (S (max_agent_id A N))) (seq 0 (S (max_agent_id A N)))).

Lemma NoDup_list_prod (l l' : list nat) :
  NoDup l -> NoDup l' -> NoDup (list_prod l l').
Proof.
  induction l as [|x t IH]; intros Hnd Hnd'.
  - simpl. apply NoDup_nil.
  - simpl. apply NoDup_cons_iff in Hnd. destruct Hnd as [Hx Hnd].
    apply NoDup_app.
    + apply Injective_map_NoDup.
      * intros y1 y2 H. injection H as ->. reflexivity.
      * exact Hnd'.
    + apply IH; assumption.
    + intros p Hp Hp2. apply in_map_iff in Hp.
      destruct Hp as [y [Hpe _]]. subst p.
      apply in_prod_iff in Hp2. destruct Hp2 as [Hx' _].
      contradiction.
Qed.

Lemma active_pairs_list_sound (A : Type) (Ar : A -> nat) (N : Net A) (p : nat * nat) :
  In p (active_pairs_list A Ar N) ->
  fst p < snd p /\ is_active_pair A Ar N (fst p) (snd p).
Proof.
  intros Hin. unfold active_pairs_list in Hin.
  apply filter_In in Hin. destruct Hin as [_ Hf].
  apply (proj1 (is_active_pair_b_spec A N (fst p) (snd p))) in Hf.
  destruct Hf as [Hlt [Ha [Hb Hl]]].
  split; [exact Hlt|].
  unfold is_active_pair. repeat split.
  - lia.
  - exact Ha.
  - exact Hb.
  - exact Hl.
Qed.

Lemma active_pairs_list_complete (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) :
  is_active_pair A Ar N a b ->
  In (Nat.min a b, Nat.max a b) (active_pairs_list A Ar N).
Proof.
  intros Hap. unfold is_active_pair in Hap.
  destruct Hap as [Hne [Ha [Hb Hl]]].
  assert (Ha_le : a <= max_agent_id A N) by (apply (agent_id_le_max_agent_id A N a Ha)).
  assert (Hb_le : b <= max_agent_id A N) by (apply (agent_id_le_max_agent_id A N b Hb)).
  assert (Hagent_min : has_agent A N (Nat.min a b)).
  { assert (Nat.min a b = a \/ Nat.min a b = b) by lia.
    destruct H as [Hmin|Hmin]; rewrite Hmin; assumption. }
  assert (Hagent_max : has_agent A N (Nat.max a b)).
  { assert (Nat.max a b = a \/ Nat.max a b = b) by lia.
    destruct H as [Hmax|Hmax]; rewrite Hmax; assumption. }
  assert (Hlink : has_link A N (Nat.min a b, 0) (Nat.max a b, 0)).
  { assert (Nat.min a b = a /\ Nat.max a b = b \/
            Nat.min a b = b /\ Nat.max a b = a) by lia.
    destruct H as [[H1 H2]|[H1 H2]]; rewrite H1, H2.
    - exact Hl.
    - exact (proj1 (has_link_sym A N (a, 0) (b, 0)) Hl). }
  unfold active_pairs_list.
  apply filter_In. split.
  - apply in_prod;
      apply (proj2 (in_seq _ _ _)); lia.
  - simpl. apply (proj2 (is_active_pair_b_spec A N (Nat.min a b) (Nat.max a b))).
    repeat split.
    + lia.
    + exact Hagent_min.
    + exact Hagent_max.
    + exact Hlink.
Qed.

Lemma active_pairs_list_nodup (A : Type) (Ar : A -> nat) (N : Net A) :
  NoDup (active_pairs_list A Ar N).
Proof.
  unfold active_pairs_list. apply NoDup_filter.
  apply NoDup_list_prod; apply seq_NoDup.
Qed.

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
