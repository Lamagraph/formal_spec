(**
 * Agents — the (a, d, e) interaction system for the untyped lambda calculus.
 *
 * Instantiates the abstract interaction-net model ([LamaGraph.INet]) with the
 * three-agent system that encodes the untyped lambda calculus (closed terms
 * only — no free variables). The encoding follows the standard
 * lambda-calculus / interaction-net correspondence:
 *
 *   * [A] — the **constructor** agent: it carries abstraction and application.
 *     Its two auxiliary ports hold the body (abstraction) / result
 *     (application) on one side and the argument on the other.
 *   * [D] — the **duplicator** agent: it copies a sub-term so that a variable
 *     used twice in a body is available at both use sites.
 *   * [E] — the **eraser** agent: it discards a sub-term that is no longer
 *     needed (garbage collection of obsolete subnets).
 *
 * **Arity convention.** In [LamaGraph.INet.Net] the arity of a label is the
 * number of its *auxiliary* ports: port [0] is the main port and ports
 * [1..n] are auxiliary, where [n] is the arity (see
 * [LamaGraph.INet.Net.free_ports_of], which enumerates ports [0..n]). Hence
 * [lam_arity A = 2], [lam_arity D = 2] (one main + two auxiliary ports each)
 * and [lam_arity E = 0] (one main port only).
 *
 * **The six interaction rules.** Each rule is a [Rule lam_agent] value: an
 * LHS pair of agent labels, an RHS net fragment, and a unified interface
 * ([ru_conn]) pairing the LHS boundary positions with the RHS free ports
 * (hand-offs) or with each other (wires). The boundary of an LHS pair
 * ([α, β]) is the ordered list of the auxiliary ports of [α] (positions
 * [0..Ar α - 1]) followed by those of [β] (positions [Ar α..Ar α + Ar β - 1]);
 * see [LamaGraph.INet.Rewrite.bound_pos_of]. The rules, and their
 * lambda-calculus meaning:
 *
 *   1. [rule_a_d] — [A |><| D]: β-reduction / contraction. An application
 *      meets a duplicated variable; the result is two duplicators and two
 *      constructors, cross-wired.
 *   2. [rule_a_a] — [A |><| A]: abstraction meets application (the β-redex
 *      proper); the two auxiliary ports are wired pairwise, eliminating both
 *      constructors.
 *   3. [rule_d_d] — [D |><| D]: two duplicators meet; the copies are wired
 *      pairwise, eliminating both duplicators.
 *   4. [rule_e_e] — [E |><| E]: two erasers annihilate to the empty net.
 *   5. [rule_e_d] — [E |><| D]: an eraser meets a duplicator; the result is
 *      two erasers, one per duplicated branch.
 *   6. [rule_e_a] — [E |><| A]: an eraser meets a constructor; the result is
 *      two erasers, one per constructor branch.
 *
 * [lam_system] packages the six rules into a [System lam_agent], and
 * [lam_system_valid] proves that system is valid: every rule in the table is
 * well-formed, carries a valid unified interface, and is for the pair it is
 * looked up under. This is the correctness anchor for the lambda/IN round
 * trip: the (a, d, e) system is a legitimate interaction system of the
 * abstract model.
 *
 * This module sits in the [LambdaCalculus] layer of the
 * {@ docs/design.md} layout: it depends on [LamaGraph.INet] and is the
 * concrete instantiation the round-trip development builds on.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.

(* [Net] opens [type_scope] (for [/\] and [\/]); [nat_scope] is opened last so
   that [+] resolves to [Nat.add] in term positions (later-opened scopes win).
   The product type [*] in type positions is always [prod], unaffected by the
   open scopes. *)
Open Scope type_scope.
Open Scope nat_scope.

(* [mkNet] declares its label-type parameter [A] explicit in [Net]; make it
   implicit here so [mkNet agents links] reads naturally (the same idiom the
   codebase uses for [mkNetIso], [mkRule], and [mkSystem]). *)
Arguments mkNet {A} _ _.

(**************************************************************************)
(** ** The agent labels *)

(** The three agent labels of the (a, d, e) system. *)
Inductive lam_agent : Type :=
| A  (* constructor: abstraction / application *)
| D  (* duplicator *)
| E. (* eraser *)

(**************************************************************************)
(** ** Arities *)

(** The arity of a label: the number of its auxiliary ports (port [0] is the
    main port, ports [1..n] are auxiliary). [A] and [D] each have two
    auxiliary ports; [E] has none. *)
Definition lam_arity (a : lam_agent) : nat :=
  match a with
  | A => 2
  | D => 2
  | E => 0
  end.

(**************************************************************************)
(** ** The six interaction rules *)

(* The RHS agent ids are local to each rule fragment and need only be distinct
   within the fragment (freshening to the host net happens at splice time in
   [LamaGraph.INet.Rewrite]). The ids below are chosen small for readability. *)

(*** Rule 1: [A |><| D] — β-reduction / contraction. ***)

(* RHS: two duplicators (ids 0, 1) and two constructors (ids 2, 3), cross-wired:
   d0.1-a0.1, d0.2-a1.1, d1.1-a0.2, d1.2-a1.2. The four main ports (d0.0, d1.0,
   a0.0, a1.0) are the free ports handed off to the boundary. *)
Definition rule_a_d_rhs : Net lam_agent :=
  mkNet
    ((0, D) :: (1, D) :: (2, A) :: (3, A) :: nil)
    (((0, 1), (2, 1)) :: ((0, 2), (3, 1)) :: ((1, 1), (2, 2)) :: ((1, 2), (3, 2)) :: nil).

(* Boundary (A, D): positions 0,1 = A's aux ports 1,2; positions 2,3 = D's aux
   ports 1,2. Hand-offs: pos 0 (A.1) -> d0.0, pos 1 (A.2) -> d1.0,
   pos 2 (D.1) -> a0.0, pos 3 (D.2) -> a1.0. *)
Definition rule_a_d_conn : list (connection lam_agent) :=
  (EpBound 0, EpAgent (0, 0)) ::
  (EpBound 1, EpAgent (1, 0)) ::
  (EpBound 2, EpAgent (2, 0)) ::
  (EpBound 3, EpAgent (3, 0)) :: nil.

Definition rule_a_d : Rule lam_agent :=
  mkRule (A, D) rule_a_d_rhs rule_a_d_conn.

(*** Rule 2: [A |><| A] — abstraction meets application. ***)

(* RHS: empty net. The two auxiliary ports of each constructor are wired
   pairwise: A0.1-A1.1 (boundary positions 0 and 2) and A0.2-A1.2 (positions
   1 and 3). *)
Definition rule_a_a_rhs : Net lam_agent := mkNet nil nil.

Definition rule_a_a_conn : list (connection lam_agent) :=
  (EpBound 0, EpBound 2) :: (EpBound 1, EpBound 3) :: nil.

Definition rule_a_a : Rule lam_agent :=
  mkRule (A, A) rule_a_a_rhs rule_a_a_conn.

(*** Rule 3: [D |><| D] — two duplicators meet. ***)

(* RHS: empty net. The two auxiliary ports of each duplicator are wired
   pairwise: D0.1-D1.1 (positions 0 and 2) and D0.2-D1.2 (positions 1 and 3). *)
Definition rule_d_d_rhs : Net lam_agent := mkNet nil nil.

Definition rule_d_d_conn : list (connection lam_agent) :=
  (EpBound 0, EpBound 2) :: (EpBound 1, EpBound 3) :: nil.

Definition rule_d_d : Rule lam_agent :=
  mkRule (D, D) rule_d_d_rhs rule_d_d_conn.

(*** Rule 4: [E |><| E] — two erasers annihilate. ***)

(* RHS: empty net. Neither eraser has an auxiliary port, so the boundary is
   empty and there are no connections. *)
Definition rule_e_e_rhs : Net lam_agent := mkNet nil nil.

Definition rule_e_e_conn : list (connection lam_agent) := nil.

Definition rule_e_e : Rule lam_agent :=
  mkRule (E, E) rule_e_e_rhs rule_e_e_conn.

(*** Rule 5: [E |><| D] — eraser meets duplicator. ***)

(* RHS: two erasers (ids 0, 1), not linked. Boundary (E, D): E has no aux
   ports, so positions 0,1 = D's aux ports 1,2. Hand-offs: pos 0 (D.1) -> e0.0,
   pos 1 (D.2) -> e1.0. *)
Definition rule_e_d_rhs : Net lam_agent :=
  mkNet ((0, E) :: (1, E) :: nil) nil.

Definition rule_e_d_conn : list (connection lam_agent) :=
  (EpBound 0, EpAgent (0, 0)) :: (EpBound 1, EpAgent (1, 0)) :: nil.

Definition rule_e_d : Rule lam_agent :=
  mkRule (E, D) rule_e_d_rhs rule_e_d_conn.

(*** Rule 6: [E |><| A] — eraser meets constructor. ***)

(* RHS: two erasers (ids 0, 1), not linked. Boundary (E, A): E has no aux
   ports, so positions 0,1 = A's aux ports 1,2. Hand-offs: pos 0 (A.1) -> e0.0,
   pos 1 (A.2) -> e1.0. *)
Definition rule_e_a_rhs : Net lam_agent :=
  mkNet ((0, E) :: (1, E) :: nil) nil.

Definition rule_e_a_conn : list (connection lam_agent) :=
  (EpBound 0, EpAgent (0, 0)) :: (EpBound 1, EpAgent (1, 0)) :: nil.

Definition rule_e_a : Rule lam_agent :=
  mkRule (E, A) rule_e_a_rhs rule_e_a_conn.

(**************************************************************************)
(** ** The rule table and the system *)

(** The rule table: every ordered pair of labels has a rule (the table is
    symmetric, so each unordered pair appears under both orders). *)
Definition lam_rules (α β : lam_agent) : option (Rule lam_agent) :=
  match α, β with
  | A, A => Some rule_a_a
  | A, D => Some rule_a_d
  | A, E => Some rule_e_a
  | D, A => Some rule_a_d
  | D, D => Some rule_d_d
  | D, E => Some rule_e_d
  | E, A => Some rule_e_a
  | E, D => Some rule_e_d
  | E, E => Some rule_e_e
  end.

(** The rule table is symmetric in its arguments. *)
Lemma lam_rules_sym : forall α β, lam_rules α β = lam_rules β α.
Proof.
  intros α β.
  destruct α; destruct β; simpl; reflexivity.
Qed.

(**************************************************************************)
(** ** Validity of the system *)

(** The lemmas below establish that every rule in the table is well-formed
    ([well_formed]) and carries a valid unified interface ([conn_valid]);
    [lam_system_valid] assembles them into the [sys_valid] obligation that
    [mkSystem] requires, and [lam_system] is the resulting system.

    The three rules with an empty RHS net ([rule_a_a], [rule_d_d],
    [rule_e_e]) share a single well-formedness lemma, [wf_rule_empty], since
    their RHS fragments are all the empty net. *)

Lemma wf_rule_a_d : well_formed lam_agent lam_arity rule_a_d_rhs.
Proof.
  constructor.
  - simpl. exact (seq_NoDup 4 0).
  - intros a b p q Hl.
    repeat (try match goal with
    | H : In _ _ |- _ => inversion H; subst; clear H
    | H : _ = _ |- _ => injection H; intros Ha Hp Hb Hq; subst; clear H
    end).
    + unfold has_agent; split;
      [ intro H; discriminate
      | split; [ intro H; discriminate
                | intros la lb Hal Halb; injection Hal; intro Hla; injection Halb; intro Hlb; subst; simpl; split; lia; lia ]
      ].
    + unfold has_agent; split;
      [ intro H; discriminate
      | split; [ intro H; discriminate
                | intros la lb Hal Halb; injection Hal; intro Hla; injection Halb; intro Hlb; subst; simpl; split; lia; lia ]
      ].
    + unfold has_agent; split;
      [ intro H; discriminate
      | split; [ intro H; discriminate
                | intros la lb Hal Halb; injection Hal; intro Hla; injection Halb; intro Hlb; subst; simpl; split; lia; lia ]
      ].
    + unfold has_agent; split;
      [ intro H; discriminate
      | split; [ intro H; discriminate
                | intros la lb Hal Halb; injection Hal; intro Hla; injection Halb; intro Hlb; subst; simpl; split; lia; lia ]
      ].
  - intros pr l1 l2 Hl1 Hl2 Hneq.
    repeat (try match goal with
    | H : In _ _ |- _ => inversion H; subst; clear H
    end).
    + intro H. apply Hneq. reflexivity.
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H. apply Hneq. reflexivity.
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H. apply Hneq. reflexivity.
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H; destruct H as [H1 H2]; destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
      simpl in *; subst; first [injection H2a; lia | injection H2b; lia | injection H1a; lia | injection H1b; lia].
    + intro H. apply Hneq. reflexivity.
  - intros l Hl.
    repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + cbn; reflexivity.
    + cbn; reflexivity.
    + cbn; reflexivity.
    + cbn; reflexivity.
  - intros l Hl.
    repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + cbn. intro Heq. injection Heq. subst. lia.
    + cbn. intro Heq. injection Heq. subst. lia.
    + cbn. intro Heq. injection Heq. subst. lia.
    + cbn. intro Heq. injection Heq. subst. lia.
Qed.

Lemma wf_rule_e_d : well_formed lam_agent lam_arity rule_e_d_rhs.
Proof.
  constructor.
  - simpl. exact (seq_NoDup 2 0).
  - intros a b p q Hl. inversion Hl.
  - intros pr l1 l2 Hl1 Hl2 Hneq. inversion Hl1.
  - intros l Hl. inversion Hl.
  - intros l Hl. inversion Hl.
Qed.

Lemma wf_rule_e_a : well_formed lam_agent lam_arity rule_e_a_rhs.
Proof.
  constructor.
  - simpl. exact (seq_NoDup 2 0).
  - intros a b p q Hl. inversion Hl.
  - intros pr l1 l2 Hl1 Hl2 Hneq. inversion Hl1.
  - intros l Hl. inversion Hl.
  - intros l Hl. inversion Hl.
Qed.

Lemma wf_rule_empty : well_formed lam_agent lam_arity (mkNet nil nil).
Proof.
  constructor.
  - constructor.
  - intros a b p q Hl. inversion Hl.
  - intros pr l1 l2 Hl1 Hl2 Hneq. inversion Hl1.
  - intros l Hl. inversion Hl.
  - intros l Hl. inversion Hl.
Qed.

Lemma cv_rule_a_d : conn_valid lam_agent lam_arity (A, D) rule_a_d_rhs rule_a_d_conn.
Proof.
  repeat split.
  - simpl. cbn. exact (Permutation_refl _).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + intro Heq; discriminate.
    + intro Heq; discriminate.
    + intro Heq; discriminate.
    + intro Heq; discriminate.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + trivial.
    + trivial.
    + trivial.
    + trivial.
Qed.

Lemma cv_rule_a_a : conn_valid lam_agent lam_arity (A, A) rule_a_a_rhs rule_a_a_conn.
Proof.
  repeat split.
  - simpl. cbn. exact (perm_skip 0 (perm_swap 1 2 _)).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + intro Heq; injection Heq; lia.
    + intro Heq; injection Heq; lia.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + trivial.
    + trivial.
Qed.

Lemma cv_rule_d_d : conn_valid lam_agent lam_arity (D, D) rule_d_d_rhs rule_d_d_conn.
Proof.
  repeat split.
  - simpl. cbn. exact (perm_skip 0 (perm_swap 1 2 _)).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + intro Heq; injection Heq; lia.
    + intro Heq; injection Heq; lia.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + trivial.
    + trivial.
Qed.

Lemma cv_rule_e_e : conn_valid lam_agent lam_arity (E, E) rule_e_e_rhs rule_e_e_conn.
Proof.
  repeat split.
  - simpl. cbn. exact (Permutation_refl _).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. inversion Hc.
  - intros c Hc. inversion Hc.
Qed.

Lemma cv_rule_e_d : conn_valid lam_agent lam_arity (E, D) rule_e_d_rhs rule_e_d_conn.
Proof.
  repeat split.
  - simpl. cbn. exact (Permutation_refl _).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + intro Heq; discriminate.
    + intro Heq; discriminate.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + trivial.
    + trivial.
Qed.

Lemma cv_rule_e_a : conn_valid lam_agent lam_arity (E, A) rule_e_a_rhs rule_e_a_conn.
Proof.
  repeat split.
  - simpl. cbn. exact (Permutation_refl _).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + intro Heq; discriminate.
    + intro Heq; discriminate.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    + trivial.
    + trivial.
Qed.

Lemma lam_system_valid :
  forall α β (r : Rule lam_agent),
    lam_rules α β = Some r ->
      well_formed lam_agent lam_arity (ru_rhs r)
      /\ conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)
      /\ (ru_lhs r = (α, β) \/ ru_lhs r = (β, α)).
Proof.
  intros α β r H.
  destruct α; destruct β; simpl in H; inversion H; subst.
  - split.
    + exact wf_rule_empty.
    + split.
      * exact cv_rule_a_a.
      * left. reflexivity.
  - split.
    + exact wf_rule_a_d.
    + split.
      * exact cv_rule_a_d.
      * left. reflexivity.
  - split.
    + exact wf_rule_e_a.
    + split.
      * exact cv_rule_e_a.
      * right. reflexivity.
  - split.
    + exact wf_rule_a_d.
    + split.
      * exact cv_rule_a_d.
      * right. reflexivity.
  - split.
    + exact wf_rule_empty.
    + split.
      * exact cv_rule_d_d.
      * left. reflexivity.
  - split.
    + exact wf_rule_e_d.
    + split.
      * exact cv_rule_e_d.
      * right. reflexivity.
  - split.
    + exact wf_rule_e_a.
    + split.
      * exact cv_rule_e_a.
      * left. reflexivity.
  - split.
    + exact wf_rule_e_d.
    + split.
      * exact cv_rule_e_d.
      * left. reflexivity.
  - split.
    + exact wf_rule_empty.
    + split.
      * exact cv_rule_e_e.
      * left. reflexivity.
Qed.

(** Every symmetric-LHS rule of [lam_system] has a half-swap-symmetric
    interface. The three symmetric-LHS rules are [rule_a_a] / [rule_d_d]
    (K=2, interface [(0,2),(1,3)], invariant under the half-swap
    0<->2, 1<->3 up to endpoint order) and [rule_e_e] (K=0, empty interface).
    The non-symmetric-LHS cases are vacuous (the [fst = snd] premise is
    contradictory). *)
Lemma lam_system_half_sym :
  forall α β (r : Rule lam_agent),
    lam_rules α β = Some r ->
    fst (ru_lhs r) = snd (ru_lhs r) ->
    conn_half_sym lam_agent lam_arity r.
Proof.
  intros α β r H Hs.
  destruct α; destruct β; simpl in H; inversion H; subst.
  - (* (A,A): rule_a_a — symmetric, K=2, conn [(0,2),(1,3)] σ-invariant. *)
    simpl. cbn. exact (Permutation_refl _).
  - (* (A,D): rule_a_d — non-symmetric LHS. *)
    simpl in Hs. discriminate Hs.
  - (* (A,E): rule_e_a — non-symmetric LHS. *)
    simpl in Hs. discriminate Hs.
  - (* (D,A): rule_a_d — non-symmetric LHS. *)
    simpl in Hs. discriminate Hs.
  - (* (D,D): rule_d_d — symmetric, K=2, conn [(0,2),(1,3)] σ-invariant. *)
    simpl. cbn. exact (Permutation_refl _).
  - (* (D,E): rule_e_d — non-symmetric LHS. *)
    simpl in Hs. discriminate Hs.
  - (* (E,A): rule_e_a — non-symmetric LHS. *)
    simpl in Hs. discriminate Hs.
  - (* (E,D): rule_e_d — non-symmetric LHS. *)
    simpl in Hs. discriminate Hs.
  - (* (E,E): rule_e_e — symmetric, K=0, empty interface. *)
    simpl. cbn. exact (Permutation_refl _).
Qed.

Definition lam_system : System lam_agent :=
  mkSystem lam_arity lam_rules lam_rules_sym lam_system_valid lam_system_half_sym.
