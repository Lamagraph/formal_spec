(**
 * IndexedAgents — the indexed (IA, IE, ID) interaction system.
 *
 * A parallel indexed-replicator variant of the (a, d, e) system of
 * [LamaGraph.LambdaCalculus.Agents]. The fan agent [IA] carries
 * abstraction / application and the eraser [IE] discards a sub-term, as
 * before; the duplicator is replaced by the indexed replicator
 * [ID l d1 d2], which carries a *tag* recording where its copies go.
 *
 * **Tags.** A tag is a triple [l d1 d2] of integers [Z]:
 *   * [l] — the level of the abstraction the replicator belongs to;
 *   * [d1], [d2] — the deltas of its two branches: the level of the
 *     occurrence copied into branch [i] is [l + d_i] (the occurrence
 *     level minus the replicator's own level). When two replicators
 *     meet, the copies of the higher one are re-tagged at level
 *     [l_high + d_i] of the lower one, with the higher one's deltas.
 *
 * Levels are [Z], not [nat]: for arbitrary tags the replica level
 * [l_high + d_i] of the lower one can be negative (deltas are
 * signed differences of levels). No [Z.to_nat] clamping is used
 * anywhere; non-negativity of levels is an invariant of reachable
 * nets, proved later for the encoding, not a type-level fact.
 *
 * **Arity convention.** As in [LamaGraph.INet.Net], arity is the number
 * of auxiliary ports: port [0] is the main port and ports [1..n] are
 * auxiliary. Hence [idx_arity IA = 2], [idx_arity IE = 0] and
 * [idx_arity (ID _ _ _) = 2]: the indexed replicator has the same
 * binary arity as the plain duplicator.
 *
 * **Canonical order.** Two distinct tags are ordered lexicographically
 * on [(l, d1, d2)] ([idx_tag_lt]); the smaller tag is the *lower*
 * replicator and the larger the *higher* one. This is a total order
 * on tags, so [rule_id_id] — the sextuple dispatcher — returns the
 * same rule for [(t, t')] and [(t', t)]: equal tags annihilate
 * (auxiliary ports wired 1--1 and 2--2, as [IA |><| IA]), distinct
 * tags replicate (a four-agent grid: two re-tagged copies of the
 * higher replicator, ids 0 and 1, and two exact copies of the
 * lower one, ids 2 and 3, cross-wired; the lower replicator's
 * auxiliary ports hand off to the replica main ports, the higher
 * one's to the lower copies' main ports).
 *
 * The remaining rules mirror the (a, d, e) system: [IA |><| IA]
 * annihilates, [IE |><| IE] annihilates, [IE |><| IA] yields two
 * erasers, [IA |><| ID] yields two copies of the replicator and two
 * [IA]s on the same grid, and [IE |><| ID] yields two erasers.
 *
 * [idx_system] packages the nine ordered pairs into a
 * [System idx_agent], with [idx_system_valid] and
 * [idx_system_half_sym] proving that every rule is well-formed,
 * carries a valid unified interface, and is half-swap symmetric
 * whenever its two LHS labels coincide.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.

(* [Net] opens [type_scope] (for [/\] and [\/]); [nat_scope] is opened last so
   that [+] resolves to [Nat.add] in term positions (later-opened scopes win).
   The product type [*] in type positions is always [prod], unaffected by the
   open scopes. [Z] arithmetic is annotated with [%Z] explicitly. *)
Open Scope type_scope.
Open Scope nat_scope.

(* [mkNet] declares its label-type parameter [A] explicit in [Net]; make it
   implicit here so [mkNet agents links] reads naturally (the same idiom the
   codebase uses for [mkNetIso], [mkRule], and [mkSystem]). *)
Arguments mkNet {A} _ _.

(**************************************************************************)
(** ** The agent labels *)

(** The three agent labels of the indexed system. *)
Inductive idx_agent : Type :=
| IA  (* fan: abstraction / application *)
| IE  (* eraser *)
| ID (l d1 d2 : Z). (* indexed replicator: level [l], branch deltas [d1], [d2] *)

(**************************************************************************)
(** ** Arities *)

(** The arity of a label: the number of its auxiliary ports (port [0] is the
    main port, ports [1..n] are auxiliary). [IA] and every [ID] have two
    auxiliary ports; [IE] has none. *)
Definition idx_arity (a : idx_agent) : nat :=
  match a with
  | IA => 2
  | IE => 0
  | ID _ _ _ => 2
  end.

(**************************************************************************)
(** ** Tag order *)

(** Boolean equality of tags: all three components equal. *)
Definition idx_tag_eqb (l d1 d2 l' d1' d2' : Z) : bool :=
  Z.eqb l l' && Z.eqb d1 d1' && Z.eqb d2 d2'.

(** Boolean lexicographic order on tags: the first component where the
    tags differ decides. *)
Definition idx_tag_lt (l d1 d2 l' d1' d2' : Z) : bool :=
  Z.ltb l l' ||
  (Z.eqb l l' && (Z.ltb d1 d1' || (Z.eqb d1 d1' && Z.ltb d2 d2'))).

(**************************************************************************)
(** ** RHS shapes (generic, parameterized by labels) *)

(** The four-agent grid RHS: agents 0--3 with the cross-wiring
    (0,1)-(2,1), (0,2)-(3,1), (1,1)-(2,2), (1,2)-(3,2). The main ports
    (0,0), (1,0), (2,0), (3,0) are free. *)
Definition grid_rhs (a0 a1 a2 a3 : idx_agent) : Net idx_agent :=
  mkNet
    ((0, a0) :: (1, a1) :: (2, a2) :: (3, a3) :: nil)
    (((0, 1), (2, 1)) :: ((0, 2), (3, 1)) :: ((1, 1), (2, 2)) :: ((1, 2), (3, 2)) :: nil).

(** The grid interface: boundary positions 0, 1, 2, 3 hand off to the
    main ports of agents 0, 1, 2, 3 respectively. *)
Definition grid_conn : list (connection idx_agent) :=
  (EpBound 0, EpAgent (0, 0)) ::
  (EpBound 1, EpAgent (1, 0)) ::
  (EpBound 2, EpAgent (2, 0)) ::
  (EpBound 3, EpAgent (3, 0)) :: nil.

(** The two-agent, unlinked RHS (for eraser rules). *)
Definition pair0_rhs (a0 a1 : idx_agent) : Net idx_agent :=
  mkNet ((0, a0) :: (1, a1) :: nil) nil.

(** The pair0 interface: boundary positions 0, 1 hand off to the main
    ports of agents 0 and 1. *)
Definition pair0_conn : list (connection idx_agent) :=
  (EpBound 0, EpAgent (0, 0)) ::
  (EpBound 1, EpAgent (1, 0)) :: nil.

(** The wire interface for the empty RHS: boundary positions 0 and 2
    (first agent's auxiliary ports) are wired to positions 1 and 3
    (second agent's auxiliary ports), pairwise. *)
Definition wire_conn : list (connection idx_agent) :=
  (EpBound 0, EpBound 2) :: (EpBound 1, EpBound 3) :: nil.

(**************************************************************************)
(** ** The interaction rules *)

(** [IA |><| IA]: two fans annihilate; auxiliary ports wired pairwise. *)
Definition rule_ia_ia : Rule idx_agent :=
  mkRule (IA, IA) (mkNet nil nil) wire_conn.

(** [IE |><| IE]: two erasers annihilate to the empty net. *)
Definition rule_ie_ie : Rule idx_agent :=
  mkRule (IE, IE) (mkNet nil nil) nil.

(** [IE |><| IA]: an eraser meets a fan; the result is two erasers. *)
Definition rule_ie_ia : Rule idx_agent :=
  mkRule (IE, IA) (pair0_rhs IE IE) pair0_conn.

(** [IA |><| ID l d1 d2]: a fan meets an indexed replicator; the result
    is two exact copies of the replicator (ids 0, 1) and two fans
    (ids 2, 3) on the grid. *)
Definition rule_ia_id (l d1 d2 : Z) : Rule idx_agent :=
  mkRule (IA, ID l d1 d2) (grid_rhs (ID l d1 d2) (ID l d1 d2) IA IA) grid_conn.

(** [IE |><| ID l d1 d2]: an eraser meets an indexed replicator; the
    result is two erasers. *)
Definition rule_ie_id (l d1 d2 : Z) : Rule idx_agent :=
  mkRule (IE, ID l d1 d2) (pair0_rhs IE IE) pair0_conn.

(** [ID t |><| ID t] with equal tags: annihilation, auxiliary ports
    wired pairwise. *)
Definition rule_id_id_ann (l d1 d2 : Z) : Rule idx_agent :=
  mkRule (ID l d1 d2, ID l d1 d2) (mkNet nil nil) wire_conn.

(** [ID lo |><| ID hi] with distinct tags, [lo] lexicographically
    smaller than [hi]: replication. Ids 0 and 1 are replicas of the
    higher replicator, re-tagged at levels [hi_l + lo_d1] and
    [hi_l + lo_d2] (with the higher one's deltas); ids 2 and 3 are
    exact copies of the lower replicator. The boundary hand-offs are
    the lower one's auxiliary ports to the replicas' main ports and
    the higher one's to the lower copies' main ports. *)
Definition rule_id_id_rep (lo_l lo_d1 lo_d2 hi_l hi_d1 hi_d2 : Z) : Rule idx_agent :=
  mkRule (ID lo_l lo_d1 lo_d2, ID hi_l hi_d1 hi_d2)
    (grid_rhs (ID (hi_l + lo_d1)%Z hi_d1 hi_d2)
              (ID (hi_l + lo_d2)%Z hi_d1 hi_d2)
              (ID lo_l lo_d1 lo_d2)
              (ID lo_l lo_d1 lo_d2))
    grid_conn.

(** The [ID |><| ID] dispatcher: equal tags annihilate; otherwise the
    lexicographically smaller tag is the lower replicator. *)
Definition rule_id_id (l d1 d2 l' d1' d2' : Z) : Rule idx_agent :=
  if idx_tag_eqb l d1 d2 l' d1' d2' then
    rule_id_id_ann l d1 d2
  else if idx_tag_lt l d1 d2 l' d1' d2' then
    rule_id_id_rep l d1 d2 l' d1' d2'
  else
    rule_id_id_rep l' d1' d2' l d1 d2.

(**************************************************************************)
(** ** The rule table *)

(** The rule table: every ordered pair of labels has a rule (the table is
    symmetric, so each unordered pair appears under both orders). *)
Definition idx_rules (α β : idx_agent) : option (Rule idx_agent) :=
  match α, β with
  | IA, IA => Some rule_ia_ia
  | IA, IE => Some rule_ie_ia
  | IA, ID l d1 d2 => Some (rule_ia_id l d1 d2)
  | IE, IA => Some rule_ie_ia
  | IE, IE => Some rule_ie_ie
  | IE, ID l d1 d2 => Some (rule_ie_id l d1 d2)
  | ID l d1 d2, IA => Some (rule_ia_id l d1 d2)
  | ID l d1 d2, IE => Some (rule_ie_id l d1 d2)
  | ID l d1 d2, ID l' d1' d2' => Some (rule_id_id l d1 d2 l' d1' d2')
  end.

(**************************************************************************)
(** ** Tag order *)

Lemma idx_tag_eqb_true_iff : forall l d1 d2 l' d1' d2' : Z,
  idx_tag_eqb l d1 d2 l' d1' d2' = true <-> (l = l' /\ d1 = d1' /\ d2 = d2').
Proof.
  intros l d1 d2 l' d1' d2'.
  unfold idx_tag_eqb.
  rewrite !Bool.andb_true_iff, !Z.eqb_eq.
  tauto.
Qed.

Lemma idx_tag_lt_true_iff : forall l d1 d2 l' d1' d2' : Z,
  idx_tag_lt l d1 d2 l' d1' d2' = true <->
  ((l < l')%Z \/ (l = l' /\ ((d1 < d1')%Z \/ (d1 = d1' /\ (d2 < d2')%Z)))).
Proof.
  intros l d1 d2 l' d1' d2'.
  unfold idx_tag_lt.
  repeat (rewrite Bool.orb_true_iff || rewrite Bool.andb_true_iff ||
          rewrite Z.ltb_lt || rewrite Z.eqb_eq).
  tauto.
Qed.

Lemma idx_tag_trichotomy : forall l d1 d2 l' d1' d2' : Z,
  idx_tag_lt l d1 d2 l' d1' d2' = true \/
  idx_tag_eqb l d1 d2 l' d1' d2' = true \/
  idx_tag_lt l' d1' d2' l d1 d2 = true.
Proof.
  intros l d1 d2 l' d1' d2'.
  destruct (Z.compare_spec l l') as [Hl|Hl|Hl].
  - subst l'.
    destruct (Z.compare_spec d1 d1') as [Hd1|Hd1|Hd1].
    + subst d1'.
      destruct (Z.compare_spec d2 d2') as [Hd2|Hd2|Hd2].
      * subst d2'. right. left. unfold idx_tag_eqb.
        rewrite (proj2 (Z.eqb_eq l l) eq_refl).
        rewrite (proj2 (Z.eqb_eq d1 d1) eq_refl).
        rewrite (proj2 (Z.eqb_eq d2 d2) eq_refl).
        reflexivity.
      * left. unfold idx_tag_lt.
        rewrite Z.ltb_irrefl.
        rewrite (proj2 (Z.eqb_eq l l) eq_refl).
        rewrite Z.ltb_irrefl.
        rewrite (proj2 (Z.eqb_eq d1 d1) eq_refl).
        rewrite (proj2 (Z.ltb_lt d2 d2') Hd2).
        reflexivity.
      * right. right. unfold idx_tag_lt.
        rewrite Z.ltb_irrefl.
        rewrite (proj2 (Z.eqb_eq l l) eq_refl).
        rewrite Z.ltb_irrefl.
        rewrite (proj2 (Z.eqb_eq d1 d1) eq_refl).
        rewrite (proj2 (Z.ltb_lt d2' d2) Hd2).
        reflexivity.
    + left. unfold idx_tag_lt.
      rewrite Z.ltb_irrefl.
      rewrite (proj2 (Z.eqb_eq l l) eq_refl).
      rewrite (proj2 (Z.ltb_lt d1 d1') Hd1).
      reflexivity.
    + right. right. unfold idx_tag_lt.
      rewrite Z.ltb_irrefl.
      rewrite (proj2 (Z.eqb_eq l l) eq_refl).
      rewrite (proj2 (Z.ltb_lt d1' d1) Hd1).
      reflexivity.
  - left. unfold idx_tag_lt.
    rewrite (proj2 (Z.ltb_lt l l') Hl).
    reflexivity.
  - right. right. unfold idx_tag_lt.
    rewrite (proj2 (Z.ltb_lt l' l) Hl).
    reflexivity.
Qed.

Lemma idx_tag_lt_antisym : forall l d1 d2 l' d1' d2' : Z,
  idx_tag_lt l d1 d2 l' d1' d2' = true ->
  idx_tag_lt l' d1' d2' l d1 d2 = true -> False.
Proof.
  intros l d1 d2 l' d1' d2' H H0.
  apply (proj1 (idx_tag_lt_true_iff l d1 d2 l' d1' d2')) in H.
  apply (proj1 (idx_tag_lt_true_iff l' d1' d2' l d1 d2)) in H0.
  destruct H as [H|[H [H1|[H1 H2]]]]; destruct H0 as [H0|[H0 [H01|[H01 H02]]]]; lia.
Qed.

Lemma idx_tag_lt_not_eq : forall l d1 d2 l' d1' d2' : Z,
  idx_tag_lt l d1 d2 l' d1' d2' = true ->
  ~ (l = l' /\ d1 = d1' /\ d2 = d2').
Proof.
  intros l d1 d2 l' d1' d2' H [Heq [Hd1 Hd2]].
  apply (proj1 (idx_tag_lt_true_iff l d1 d2 l' d1' d2')) in H.
  destruct H as [H|[H [H1|[H1 H2]]]]; lia.
Qed.

(**************************************************************************)
(** ** Well-formedness of the shapes *)

Lemma wf_grid4 : forall a0 a1 a2 a3 : idx_agent,
  idx_arity a0 = 2 -> idx_arity a1 = 2 ->
  idx_arity a2 = 2 -> idx_arity a3 = 2 ->
  well_formed idx_agent idx_arity (grid_rhs a0 a1 a2 a3).
Proof.
  intros a0 a1 a2 a3 Ha0 Ha1 Ha2 Ha3.
  constructor.
  - simpl. exact (seq_NoDup 4 0).
  - intros a b p q Hl.
    repeat (try match goal with
    | H : In _ _ |- _ => inversion H; subst; clear H
    | H : _ = _ |- _ => injection H; intros Ha Hp Hb Hq; subst; clear H
    end).
    all: unfold has_agent; split;
      [ intro H; discriminate
      | split; [ intro H; discriminate
                | intros la lb Hal Halb; injection Hal; intro Hla;
                  injection Halb; intro Hlb; subst;
                  try rewrite Ha0; try rewrite Ha1;
                  try rewrite Ha2; try rewrite Ha3;
                  split; lia ] ].
  - intros pr l1 l2 Hl1 Hl2 Hneq.
    repeat (try match goal with
    | H : In _ _ |- _ => inversion H; subst; clear H
    end).
    all: first
      [ intro H; apply Hneq; reflexivity
      | intro H; destruct H as [H1 H2];
        destruct H1 as [H1a|H1b]; destruct H2 as [H2a|H2b];
        simpl in *; subst;
        first [injection H2a; lia | injection H2b; lia |
               injection H1a; lia | injection H1b; lia] ].
  - intros l Hl.
    repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: cbn; reflexivity.
  - intros l Hl.
    repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: cbn; intro Heq; injection Heq; subst; lia.
Qed.

Lemma wf_empty : well_formed idx_agent idx_arity (mkNet nil nil).
Proof.
  constructor.
  - constructor.
  - intros a b p q Hl. inversion Hl.
  - intros pr l1 l2 Hl1 Hl2 Hneq. inversion Hl1.
  - intros l Hl. inversion Hl.
  - intros l Hl. inversion Hl.
Qed.

Lemma wf_pair0 : forall a0 a1 : idx_agent,
  idx_arity a0 = 0 -> idx_arity a1 = 0 ->
  well_formed idx_agent idx_arity (pair0_rhs a0 a1).
Proof.
  intros a0 a1 Ha0 Ha1.
  constructor.
  - simpl. exact (seq_NoDup 2 0).
  - intros a b p q Hl. inversion Hl.
  - intros pr l1 l2 Hl1 Hl2 Hneq. inversion Hl1.
  - intros l Hl. inversion Hl.
  - intros l Hl. inversion Hl.
Qed.

(**************************************************************************)
(** ** Validity of the interfaces *)

Lemma cv_wire : forall a b : idx_agent,
  idx_arity a = 2 -> idx_arity b = 2 ->
  conn_valid idx_agent idx_arity (a, b) (mkNet nil nil) wire_conn.
Proof.
  intros a b Ha Hb.
  repeat split.
  - simpl. rewrite Ha, Hb. cbn. exact (perm_skip 0 (perm_swap 1 2 _)).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: intro Heq; discriminate Heq.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: trivial.
Qed.

Lemma cv_nil : forall a b : idx_agent,
  idx_arity a = 0 -> idx_arity b = 0 ->
  conn_valid idx_agent idx_arity (a, b) (mkNet nil nil) nil.
Proof.
  intros a b Ha Hb.
  repeat split.
  - simpl. rewrite Ha, Hb. cbn. exact (Permutation_refl _).
  - simpl. cbn. exact (Permutation_refl _).
  - intros c Hc. inversion Hc.
  - intros c Hc. inversion Hc.
Qed.

Lemma cv_pair0 : forall a b a0 a1 : idx_agent,
  idx_arity a = 0 -> idx_arity b = 2 ->
  idx_arity a0 = 0 -> idx_arity a1 = 0 ->
  conn_valid idx_agent idx_arity (a, b) (pair0_rhs a0 a1) pair0_conn.
Proof.
  intros a b a0 a1 Ha Hb Ha0 Ha1.
  repeat split.
  - simpl. rewrite Ha, Hb. cbn. exact (Permutation_refl _).
  - unfold interface, pair0_rhs. simpl. rewrite Ha0, Ha1. cbn.
    exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: intro Heq; discriminate Heq.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: trivial.
Qed.

Lemma cv_grid4 : forall a b a0 a1 a2 a3 : idx_agent,
  idx_arity a = 2 -> idx_arity b = 2 ->
  idx_arity a0 = 2 -> idx_arity a1 = 2 ->
  idx_arity a2 = 2 -> idx_arity a3 = 2 ->
  conn_valid idx_agent idx_arity (a, b) (grid_rhs a0 a1 a2 a3) grid_conn.
Proof.
  intros a b a0 a1 a2 a3 Ha Hb Ha0 Ha1 Ha2 Ha3.
  repeat split.
  - simpl. rewrite Ha, Hb. cbn. exact (Permutation_refl _).
  - unfold interface, grid_rhs. simpl. rewrite Ha0, Ha1, Ha2, Ha3. cbn.
    exact (Permutation_refl _).
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: intro Heq; discriminate Heq.
  - intros c Hc. repeat (try match goal with | H : In _ _ |- _ => inversion H; subst; clear H end).
    all: trivial.
Qed.

(**************************************************************************)
(** ** Half-symmetry of the symmetric shapes *)

Lemma hs_wire : forall a : idx_agent,
  idx_arity a = 2 ->
  conn_half_sym idx_agent idx_arity (mkRule (a, a) (mkNet nil nil) wire_conn).
Proof.
  intros a Ha.
  unfold conn_half_sym.
  simpl. rewrite Ha. cbn. exact (Permutation_refl _).
Qed.

Lemma hs_nil : forall a : idx_agent,
  idx_arity a = 0 ->
  conn_half_sym idx_agent idx_arity (mkRule (a, a) (mkNet nil nil) nil).
Proof.
  intros a Ha.
  unfold conn_half_sym.
  simpl. cbn. exact (Permutation_refl _).
Qed.

(**************************************************************************)
(** ** The ID--ID dispatcher *)

Lemma rule_id_id_lhs : forall l d1 d2 l' d1' d2' : Z,
  ru_lhs (rule_id_id l d1 d2 l' d1' d2') = (ID l d1 d2, ID l' d1' d2') \/
  ru_lhs (rule_id_id l d1 d2 l' d1' d2') = (ID l' d1' d2', ID l d1 d2).
Proof.
  intros l d1 d2 l' d1' d2'.
  unfold rule_id_id.
  destruct (idx_tag_eqb l d1 d2 l' d1' d2') eqn:Heq.
  - apply idx_tag_eqb_true_iff in Heq.
    destruct Heq as [Hl [Hd1 Hd2]]. subst.
    left. reflexivity.
  - destruct (idx_tag_lt l d1 d2 l' d1' d2') eqn:Hlt.
    + left. reflexivity.
    + right. reflexivity.
Qed.

Lemma idx_rules_id_id_spec : forall l d1 d2 l' d1' d2' : Z,
  idx_rules (ID l d1 d2) (ID l' d1' d2') =
  Some (rule_id_id l d1 d2 l' d1' d2').
Proof.
  intros. reflexivity.
Qed.

Lemma rule_id_id_distinct_rhs_agents : forall l d1 d2 l' d1' d2' : Z,
  idx_tag_eqb l d1 d2 l' d1' d2' = false ->
  ru_rhs (rule_id_id l d1 d2 l' d1' d2') =
    grid_rhs (ID (l' + d1)%Z d1' d2') (ID (l' + d2)%Z d1' d2')
             (ID l d1 d2) (ID l d1 d2) \/
  ru_rhs (rule_id_id l d1 d2 l' d1' d2') =
    grid_rhs (ID (l + d1')%Z d1 d2) (ID (l + d2')%Z d1 d2)
             (ID l' d1' d2') (ID l' d1' d2').
Proof.
  intros l d1 d2 l' d1' d2' Hne.
  unfold rule_id_id.
  destruct (idx_tag_eqb l d1 d2 l' d1' d2') eqn:Heq.
  - congruence.
  - destruct (idx_tag_lt l d1 d2 l' d1' d2') eqn:Hlt.
    + left. reflexivity.
    + right. reflexivity.
Qed.

Lemma rule_id_id_sym : forall l d1 d2 l' d1' d2' : Z,
  rule_id_id l d1 d2 l' d1' d2' = rule_id_id l' d1' d2' l d1 d2.
Proof.
  intros l d1 d2 l' d1' d2'.
  unfold rule_id_id.
  destruct (idx_tag_eqb l d1 d2 l' d1' d2') eqn:Heq.
  - apply idx_tag_eqb_true_iff in Heq.
    destruct Heq as [Hl [Hd1 Hd2]]. subst.
    assert (Heq' : idx_tag_eqb l' d1' d2' l' d1' d2' = true).
    { apply idx_tag_eqb_true_iff. repeat split; reflexivity. }
    rewrite Heq'. reflexivity.
  - destruct (idx_tag_lt l d1 d2 l' d1' d2') eqn:Hlt.
    + assert (Heq' : idx_tag_eqb l' d1' d2' l d1 d2 = false).
      { destruct (idx_tag_eqb l' d1' d2' l d1 d2) eqn:Heqsw.
        - exfalso. apply idx_tag_eqb_true_iff in Heqsw.
          destruct Heqsw as [Hl [Hd1 Hd2]].
          apply (idx_tag_lt_not_eq l d1 d2 l' d1' d2' Hlt).
          repeat split; symmetry; assumption.
        - reflexivity. }
      rewrite Heq'.
      assert (Hlt' : idx_tag_lt l' d1' d2' l d1 d2 = false).
      { destruct (idx_tag_lt l' d1' d2' l d1 d2) eqn:Hltsw.
        - exfalso. exact (idx_tag_lt_antisym l d1 d2 l' d1' d2' Hlt Hltsw).
        - reflexivity. }
      rewrite Hlt'. reflexivity.
    + assert (Heq' : idx_tag_eqb l' d1' d2' l d1 d2 = false).
      { destruct (idx_tag_eqb l' d1' d2' l d1 d2) eqn:Heqsw.
        - exfalso. apply idx_tag_eqb_true_iff in Heqsw.
          destruct Heqsw as [Hl [Hd1 Hd2]].
          assert (Htrue : idx_tag_eqb l d1 d2 l' d1' d2' = true).
          { apply idx_tag_eqb_true_iff. repeat split; symmetry; assumption. }
          congruence.
        - reflexivity. }
      rewrite Heq'.
      assert (Hlt' : idx_tag_lt l' d1' d2' l d1 d2 = true).
      { destruct (idx_tag_trichotomy l d1 d2 l' d1' d2') as [H| [H|H]].
        - congruence.
        - congruence.
        - exact H. }
      rewrite Hlt'. reflexivity.
Qed.

Lemma rule_id_id_half_sym : forall l d1 d2 l' d1' d2' : Z,
  fst (ru_lhs (rule_id_id l d1 d2 l' d1' d2')) =
  snd (ru_lhs (rule_id_id l d1 d2 l' d1' d2')) ->
  conn_half_sym idx_agent idx_arity (rule_id_id l d1 d2 l' d1' d2').
Proof.
  intros l d1 d2 l' d1' d2' Hs.
  unfold rule_id_id in Hs |- *.
  destruct (idx_tag_eqb l d1 d2 l' d1' d2') eqn:Heq.
  - exact (hs_wire (ID l d1 d2) eq_refl).
  - destruct (idx_tag_lt l d1 d2 l' d1' d2') eqn:Hlt.
    + simpl in Hs. injection Hs as Hl Hd1 Hd2.
      exfalso. apply (idx_tag_lt_not_eq l d1 d2 l' d1' d2' Hlt).
      repeat split; assumption.
    + assert (Hlt' : idx_tag_lt l' d1' d2' l d1 d2 = true).
      { destruct (idx_tag_trichotomy l d1 d2 l' d1' d2') as [H| [H|H]].
        - congruence.
        - congruence.
        - exact H. }
      simpl in Hs. injection Hs as Hl Hd1 Hd2.
      exfalso. apply (idx_tag_lt_not_eq l' d1' d2' l d1 d2 Hlt').
      repeat split; assumption.
Qed.

(**************************************************************************)
(** ** The system *)

Lemma idx_rules_sym : forall α β, idx_rules α β = idx_rules β α.
Proof.
  intros α β.
  destruct α; destruct β; simpl; try reflexivity.
  f_equal. apply rule_id_id_sym.
Qed.

Lemma idx_system_valid :
  forall α β (r : Rule idx_agent),
    idx_rules α β = Some r ->
      well_formed idx_agent idx_arity (ru_rhs r)
      /\ conn_valid idx_agent idx_arity (ru_lhs r) (ru_rhs r) (ru_conn r)
      /\ (ru_lhs r = (α, β) \/ ru_lhs r = (β, α)).
Proof.
  intros α β r H.
  destruct α; destruct β; simpl in H; inversion H; subst.
  - split.
    + exact wf_empty.
    + split.
      * exact (cv_wire IA IA eq_refl eq_refl).
      * left. reflexivity.
  - split.
    + exact (wf_pair0 IE IE eq_refl eq_refl).
    + split.
      * exact (cv_pair0 IE IA IE IE eq_refl eq_refl eq_refl eq_refl).
      * right. reflexivity.
  - split.
    + exact (wf_grid4 (ID l d1 d2) (ID l d1 d2) IA IA
                eq_refl eq_refl eq_refl eq_refl).
    + split.
      * exact (cv_grid4 IA (ID l d1 d2) (ID l d1 d2) (ID l d1 d2) IA IA
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      * left. reflexivity.
  - split.
    + exact (wf_pair0 IE IE eq_refl eq_refl).
    + split.
      * exact (cv_pair0 IE IA IE IE eq_refl eq_refl eq_refl eq_refl).
      * left. reflexivity.
  - split.
    + exact wf_empty.
    + split.
      * exact (cv_nil IE IE eq_refl eq_refl).
      * left. reflexivity.
  - split.
    + exact (wf_pair0 IE IE eq_refl eq_refl).
    + split.
      * exact (cv_pair0 IE (ID l d1 d2) IE IE
                eq_refl eq_refl eq_refl eq_refl).
      * left. reflexivity.
  - split.
    + exact (wf_grid4 (ID l d1 d2) (ID l d1 d2) IA IA
                eq_refl eq_refl eq_refl eq_refl).
    + split.
      * exact (cv_grid4 IA (ID l d1 d2) (ID l d1 d2) (ID l d1 d2) IA IA
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      * right. reflexivity.
  - split.
    + exact (wf_pair0 IE IE eq_refl eq_refl).
    + split.
      * exact (cv_pair0 IE (ID l d1 d2) IE IE
                eq_refl eq_refl eq_refl eq_refl).
      * right. reflexivity.
  - split.
    + unfold rule_id_id.
      destruct (idx_tag_eqb l d1 d2 l0 d0 d3) eqn:Heq.
      * exact wf_empty.
      * destruct (idx_tag_lt l d1 d2 l0 d0 d3) eqn:Hlt.
        -- exact (wf_grid4 (ID (l0 + d1)%Z d0 d3) (ID (l0 + d2)%Z d0 d3)
                     (ID l d1 d2) (ID l d1 d2)
                     eq_refl eq_refl eq_refl eq_refl).
        -- exact (wf_grid4 (ID (l + d0)%Z d1 d2) (ID (l + d3)%Z d1 d2)
                     (ID l0 d0 d3) (ID l0 d0 d3)
                     eq_refl eq_refl eq_refl eq_refl).
    + split.
      * unfold rule_id_id.
        destruct (idx_tag_eqb l d1 d2 l0 d0 d3) eqn:Heq.
        -- exact (cv_wire (ID l d1 d2) (ID l d1 d2) eq_refl eq_refl).
        -- destruct (idx_tag_lt l d1 d2 l0 d0 d3) eqn:Hlt.
           ++ exact (cv_grid4 (ID l d1 d2) (ID l0 d0 d3)
                        (ID (l0 + d1)%Z d0 d3) (ID (l0 + d2)%Z d0 d3)
                        (ID l d1 d2) (ID l d1 d2)
                        eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
           ++ exact (cv_grid4 (ID l0 d0 d3) (ID l d1 d2)
                        (ID (l + d0)%Z d1 d2) (ID (l + d3)%Z d1 d2)
                        (ID l0 d0 d3) (ID l0 d0 d3)
                        eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      * exact (rule_id_id_lhs l d1 d2 l0 d0 d3).
Qed.

Lemma idx_system_half_sym :
  forall α β (r : Rule idx_agent),
    idx_rules α β = Some r ->
    fst (ru_lhs r) = snd (ru_lhs r) ->
    conn_half_sym idx_agent idx_arity r.
Proof.
  intros α β r H Hs.
  destruct α; destruct β; simpl in H; inversion H; subst.
  - exact (hs_wire IA eq_refl).
  - simpl in Hs. discriminate Hs.
  - simpl in Hs. discriminate Hs.
  - simpl in Hs. discriminate Hs.
  - exact (hs_nil IE eq_refl).
  - simpl in Hs. discriminate Hs.
  - simpl in Hs. discriminate Hs.
  - simpl in Hs. discriminate Hs.
  - exact (rule_id_id_half_sym l d1 d2 l0 d0 d3 Hs).
Qed.

Definition idx_system : System idx_agent :=
  mkSystem idx_arity idx_rules idx_rules_sym idx_system_valid idx_system_half_sym.
