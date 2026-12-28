(**
 * IndexedEncode — the indexed (IA, IE, ID) encoding of lambda terms.
 *
 * The forward half of the lambda/IN round trip for the indexed agent
 * system of [LamaGraph.LambdaCalculus.IndexedAgents], in the style of
 * [LamaGraph.LambdaCalculus.Encode] but with a *remaining-context*
 * threading discipline and a balanced replicator tree per binder.
 *
 * **Levels and deltas.** An occurrence of the bound variable of an
 * [Abs] occurring in a sub-term of level [lvl] (the argument of an
 * [App] is encoded at level [S lvl], the function at level [lvl], and
 * an [Abs] body at the same level) is recorded by [occ_levels] as
 * that level. A tree node for the binder is an [ID] agent at level
 * [lvl + 1] (the replicator's own level, one above the occurrences
 * it fans out); a leaf occurrence of level [o] contributes the delta
 * [o - (lvl + 1)] to its parent node's branch delta, and a subtree
 * contributes delta [0] (its root carries its own tag).
 *
 * **Balanced-tree convention.** For a binder used at least twice,
 * [build_tree] splits its occurrence list in half ([split_half],
 * [firstn (length l / 2) l] / [skipn (length l / 2) l]) and builds a
 * full binary tree of [ID] agents: the root takes the first free id
 * [start], the left subtree starts at [S start], the right subtree
 * starts at the left subtree's next free id, and the tree's next
 * free id is [start + length occs - 1]. A leaf occurrence needs no
 * agent of its own: its port is the parent node's auxiliary port
 * [1] (left) or [2] (right), and no internal link is added for it
 * (a link from that port to itself would violate [wf_ends]).
 * [build_tree_aux] is fuelled by [length occs] so the recursion is
 * structurally decreasing; the [LeafRes 0] results for fuel [0] or
 * empty input are degenerate defaults, never reached by
 * [build_tree] for valid input.
 *
 * **Remaining-context invariant.** [encode_aux] threads a context
 * indexed by de Bruijn index, where each entry is the list of ports
 * still available for that variable. [Ref n] consumes the head of
 * entry [n] and leaves [tl] of that entry; [App] encodes the
 * function, then the argument in the function's remaining context;
 * [Abs] pushes one fresh entry (empty for a dead binder, a single
 * port for a single use, or the tree's ports for several uses) and
 * pops it ([tl]) after encoding the body. The consumption law
 * [idx_encode_aux_consume] states the invariant exactly: after
 * encoding [t], entry [i] is [skipn (idx_use_count t i)] of the
 * initial entry [i]. In particular [idx_encode_ctx_nil] gives an
 * empty remaining context for a closed term.
 *
 * This module deliberately does **not** import
 * [LamaGraph.LambdaCalculus.Encode]: its [EncResult], [encode_aux],
 * [join], [add_agent] and [add_link] are specific to the
 * [lam_agent] system, so the bookkeeping helpers here ([idx_use_count],
 * [idx_in_range], [idx_add_agent], [idx_add_link], [idx_join]) are
 * local duplicates with the [idx_] prefix.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.IndexedAgents.

(* [Net] opens [type_scope] (for [/\] and [\/]); [nat_scope] is opened last
   so that [+] resolves to [Nat.add] in term positions (later-opened scopes
   win). [Z] arithmetic is annotated with [%Z] explicitly. *)
Open Scope type_scope.
Open Scope nat_scope.

(* [mkNet] declares its label-type parameter [A] explicit in [Net]; make it
   implicit here so [mkNet agents links] reads naturally (the same idiom
   the codebase uses for [mkNetIso], [mkRule], and [mkSystem]). *)
Arguments mkNet {A} _ _.

(**************************************************************************)
(** ** Bookkeeping: use counts and scoping *)

(** [idx_use_count t n] is the number of times the variable at de Bruijn
    index [n] (in [t]'s context) is used by [t]. Under an [Abs] the
    index shifts up by one; under an [App] the counts of the two
    sub-terms add. Mirrors [Encode.use_count]. *)
Fixpoint idx_use_count (t : lambda) (n : nat) : nat :=
  match t with
  | Ref i => if Nat.eqb i n then 1 else 0
  | Abs body => idx_use_count body (S n)
  | App f a => idx_use_count f n + idx_use_count a n
  end.

(** [idx_in_range t n] holds when every de Bruijn index used by [t] is
    [< n] (i.e. [t] is well-scoped in a context of length [n]).
    Mirrors [Encode.in_range]. *)
Fixpoint idx_in_range (t : lambda) (n : nat) : Prop :=
  match t with
  | Ref i => i < n
  | Abs body => idx_in_range body (S n)
  | App f a => idx_in_range f n /\ idx_in_range a n
  end.

(**************************************************************************)
(** ** Occurrence levels *)

(** [occ_levels t n lvl] lists, in traversal order, the level of every
    use of the variable at de Bruijn index [n] in [t]. Under an [Abs]
    the index shifts up by one but the level is unchanged; the
    argument of an [App] is traversed at level [S lvl], the function
    at level [lvl]. *)
Fixpoint occ_levels (t : lambda) (n lvl : nat) : list nat :=
  match t with
  | Ref i => if Nat.eqb i n then lvl :: nil else nil
  | Abs body => occ_levels body (S n) lvl
  | App f a => occ_levels f n lvl ++ occ_levels a n (S lvl)
  end.

(** [occ_levels] has exactly one entry per use. *)
Lemma occ_levels_length : forall t n lvl,
  length (occ_levels t n lvl) = idx_use_count t n.
Proof.
  induction t as [i | body IH | f IHf a IHa]; intros n lvl; simpl.
  - destruct (Nat.eqb i n); reflexivity.
  - apply IH.
  - rewrite length_app, (IHf n lvl), (IHa n (S lvl)). reflexivity.
Qed.

(** Every recorded level is at least the traversal level. *)
Lemma occ_levels_levels_ge : forall t n lvl o,
  In o (occ_levels t n lvl) -> lvl <= o.
Proof.
  induction t as [i | body IH | f IHf a IHa]; intros n lvl o Hin; simpl in *.
  - destruct (Nat.eqb i n) as [|].
    + simpl in Hin. destruct Hin as [Heq|Hin]; [ subst; lia | contradiction ].
    + contradiction.
  - exact (IH (S n) lvl o Hin).
  - apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + pose proof (IHf n lvl o Hin) as H. lia.
    + pose proof (IHa n (S lvl) o Hin) as H. lia.
Qed.

(**************************************************************************)
(** ** Splitting a list in half *)

Lemma div2_le : forall n : nat, n / 2 <= n.
Proof.
  intros n. pose proof (Nat.div_mod_eq n 2) as H.
  pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)) as Hb. lia.
Qed.

Lemma div2_ge_1 : forall n : nat, 2 <= n -> 1 <= n / 2.
Proof.
  intros n Hn. pose proof (Nat.div_mod_eq n 2) as H.
  pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)) as Hb.
  destruct (n / 2) eqn:E; lia.
Qed.

(** [split_half l] is ([firstn (length l / 2) l], [skipn (length l / 2) l]). *)
Definition split_half (A : Type) (l : list A) : prod (list A) (list A) :=
  (firstn (length l / 2) l, skipn (length l / 2) l).

Lemma split_half_fst_length : forall (A : Type) (l : list A),
  length (fst (split_half A l)) = length l / 2.
Proof.
  intros A l. unfold split_half. simpl. rewrite length_firstn.
  apply Nat.min_l. apply div2_le.
Qed.

Lemma split_half_snd_length : forall (A : Type) (l : list A),
  length (snd (split_half A l)) = length l - length l / 2.
Proof.
  intros A l. unfold split_half. simpl. apply length_skipn.
Qed.

Lemma split_half_lengths_sum : forall (A : Type) (l : list A),
  length (fst (split_half A l)) + length (snd (split_half A l)) = length l.
Proof.
  intros A l. rewrite split_half_fst_length, split_half_snd_length.
  pose proof (Nat.div_mod_eq (length l) 2) as Hdm.
  pose proof (Nat.mod_upper_bound (length l) 2 ltac:(discriminate)) as Hb.
  pose proof (div2_le (length l)) as Hle. lia.
Qed.

Lemma split_half_nonempty : forall (A : Type) (l : list A),
  2 <= length l -> fst (split_half A l) <> nil /\ snd (split_half A l) <> nil.
Proof.
  intros A l Hl.
  assert (Hf : 1 <= length (fst (split_half A l))).
  { rewrite split_half_fst_length. apply div2_ge_1. exact Hl. }
  assert (Hs : 1 <= length (snd (split_half A l))).
  { rewrite split_half_snd_length. pose proof (div2_ge_1 (length l) Hl) as Hg.
    pose proof (Nat.div_mod_eq (length l) 2) as Hdm.
    pose proof (Nat.mod_upper_bound (length l) 2 ltac:(discriminate)) as Hb. lia. }
  split.
  - destruct (fst (split_half A l)) eqn:E; [ simpl in Hf; lia | discriminate ].
  - destruct (snd (split_half A l)) eqn:E; [ simpl in Hs; lia | discriminate ].
Qed.

Lemma split_half_lt : forall (A : Type) (l : list A),
  2 <= length l -> length (fst (split_half A l)) < length l /\
                   length (snd (split_half A l)) < length l.
Proof.
  intros A l Hl. split.
  - rewrite split_half_fst_length. pose proof (div2_ge_1 (length l) Hl) as Hg.
    pose proof (Nat.div_mod_eq (length l) 2) as Hdm.
    pose proof (Nat.mod_upper_bound (length l) 2 ltac:(discriminate)) as Hb. lia.
  - rewrite split_half_snd_length. pose proof (div2_ge_1 (length l) Hl) as Hg. lia.
Qed.

Lemma split_half_app : forall (A : Type) (l : list A),
  fst (split_half A l) ++ snd (split_half A l) = l.
Proof.
  intros A l. unfold split_half. simpl. apply firstn_skipn.
Qed.

(**************************************************************************)
(** ** The balanced replicator tree *)

(** The result of building a replicator tree for a list of occurrence
    levels. [LeafRes o] is a single occurrence of level [o] (no agent
    of its own; its port is supplied by its parent node). [NodeRes
    net root ports k] is a subtree whose net is [net], whose root
    (main) port is [root], whose occurrence ports are [ports], and
    whose next free agent id is [k]. *)
Inductive TreeRes : Type :=
| LeafRes : nat -> TreeRes
| NodeRes : Net idx_agent -> port_ref -> list port_ref -> nat -> TreeRes.

(** The next free id after [r], defaulting to [default] for a leaf. *)
Definition tree_res_next (r : TreeRes) (default : nat) : nat :=
  match r with
  | LeafRes _ => default
  | NodeRes _ _ _ k => k
  end.

(** The net of [r] (empty for a leaf). *)
Definition tree_res_net (r : TreeRes) : Net idx_agent :=
  match r with
  | LeafRes _ => mkNet nil nil
  | NodeRes net _ _ _ => net
  end.

(** The link from a parent port to the root of a subtree node child
    (none for a leaf child, whose port is the parent port itself). *)
Definition tree_res_link (r : TreeRes) (parent_port : port_ref) :
  list (port_ref * port_ref) :=
  match r with
  | LeafRes _ => nil
  | NodeRes _ root _ _ => (mk_link parent_port root :: nil)
  end.

(** The occurrence ports contributed by [r], defaulting to [fallback]
    for a leaf child. *)
Definition tree_res_ports (r : TreeRes) (fallback : list port_ref) :
  list port_ref :=
  match r with
  | LeafRes _ => fallback
  | NodeRes _ _ ports _ => ports
  end.

(** The branch delta of a child at level [lvl]: a leaf occurrence
    [o] contributes [o - (lvl + 1)]; a subtree contributes [0]. *)
Definition tree_res_delta (r : TreeRes) (lvl : nat) : Z :=
  match r with
  | LeafRes o => (Z.of_nat o - Z.of_nat (lvl + 1))%Z
  | NodeRes _ _ _ _ => 0%Z
  end.

(** [build_tree_aux fuel occs start lvl] builds the replicator tree
    for occurrence levels [occs] rooted at agent id [start]. Fuel
    [0] or empty input yields the degenerate [LeafRes 0]; a single
    occurrence yields [LeafRes o]; otherwise the list is split in
    half and the two subtrees are built at [S start] and at the
    left subtree's next free id. *)
Fixpoint build_tree_aux (fuel : nat) (occs : list nat) (start lvl : nat) :
  TreeRes :=
  match fuel with
  | 0 => LeafRes 0
  | S fuel' =>
    match occs with
    | nil => LeafRes 0
    | o :: nil => LeafRes o
    | o1 :: o2 :: rest =>
      let (lo, hi) := split_half nat occs in
      let left := build_tree_aux fuel' lo (S start) lvl in
      let right := build_tree_aux fuel' hi (tree_res_next left (S start)) lvl in
      NodeRes
        (mkNet
           ((start, ID (Z.of_nat (lvl + 1))
                     (tree_res_delta left lvl) (tree_res_delta right lvl)) ::
            nt_agents (tree_res_net left) ++ nt_agents (tree_res_net right))
           (tree_res_link left (start, 1) ++
            tree_res_link right (start, 2) ++
            nt_links (tree_res_net left) ++ nt_links (tree_res_net right)))
        (start, 0)
        (tree_res_ports left ((start, 1) :: nil) ++
         tree_res_ports right ((start, 2) :: nil))
        (tree_res_next right (tree_res_next left (S start)))
    end
  end.

(** [build_tree occs start lvl] is [build_tree_aux] with fuel
    [length occs], which suffices for every valid input. *)
Definition build_tree (occs : list nat) (start lvl : nat) : TreeRes :=
  build_tree_aux (length occs) occs start lvl.

(** The specification of a left child of a node at [start]. *)
Definition left_child_ok (lo : list nat) (start : nat) (r : TreeRes) : Prop :=
  match r with
  | LeafRes _ => length lo = 1
  | NodeRes net root ports k =>
      length ports = length lo /\
      NoDup ports /\
      root = (S start, 0) /\
      k = S start + length lo - 1 /\
      (forall a lbl, In (a, lbl) (nt_agents net) -> S start <= a < k) /\
      (forall p, In p ports -> S start <= fst p < k)
  end.

(** The specification of a right child of a node at [start], whose
    subtree starts at the left child's next free id. *)
Definition right_child_ok (hi : list nat) (start : nat) (left r : TreeRes) :
  Prop :=
  match r with
  | LeafRes _ => length hi = 1
  | NodeRes net root ports k =>
      length ports = length hi /\
      NoDup ports /\
      root = (tree_res_next left (S start), 0) /\
      k = tree_res_next left (S start) + length hi - 1 /\
      (forall a lbl, In (a, lbl) (nt_agents net) ->
             tree_res_next left (S start) <= a < k) /\
      (forall p, In p ports -> tree_res_next left (S start) <= fst p < k)
  end.

(** The induction hypothesis of [build_tree_aux_spec] implies the
    child specifications: the Leaf branch of the hypothesis carries
    an extra occurrence witness, which the child specification does
    not need. *)
Lemma left_child_ok_of_spec : forall (lo : list nat) (start : nat) (r : TreeRes),
  match r with
  | LeafRes o => length lo = 1 /\ exists o0, lo = o0 :: nil /\ o = o0
  | NodeRes net root ports k =>
      length ports = length lo /\
      NoDup ports /\
      root = (S start, 0) /\
      k = S start + length lo - 1 /\
      (forall a lbl, In (a, lbl) (nt_agents net) -> S start <= a < k) /\
      (forall p, In p ports -> S start <= fst p < k)
  end -> left_child_ok lo start r.
Proof.
  intros lo start r H. destruct r as [o | net root ports k]; simpl in *.
  - destruct H as [Hlen _]. exact Hlen.
  - exact H.
Qed.

Lemma right_child_ok_of_spec : forall (hi : list nat) (start : nat)
  (left r : TreeRes),
  match r with
  | LeafRes o => length hi = 1 /\ exists o0, hi = o0 :: nil /\ o = o0
  | NodeRes net root ports k =>
      length ports = length hi /\
      NoDup ports /\
      root = (tree_res_next left (S start), 0) /\
      k = tree_res_next left (S start) + length hi - 1 /\
      (forall a lbl, In (a, lbl) (nt_agents net) ->
             tree_res_next left (S start) <= a < k) /\
      (forall p, In p ports -> tree_res_next left (S start) <= fst p < k)
  end -> right_child_ok hi start left r.
Proof.
  intros hi start left r H. destruct r as [o | net root ports k]; simpl in *.
  - destruct H as [Hlen _]. exact Hlen.
  - exact H.
Qed.


(** Combining two child trees at a node at [start] preserves the
    length, distinctness, id-range and port-range specifications.
    This is the induction step of [build_tree_aux_spec]. *)
Lemma tree_node_combine : forall (occs lo hi : list nat) (start lvl : nat)
  (left right : TreeRes),
  1 <= length lo -> 1 <= length hi ->
  length lo + length hi = length occs ->
  left_child_ok lo start left -> right_child_ok hi start left right ->
  length (tree_res_ports left ((start, 1) :: nil) ++
          tree_res_ports right ((start, 2) :: nil)) = length occs /\
  NoDup (tree_res_ports left ((start, 1) :: nil) ++
         tree_res_ports right ((start, 2) :: nil)) /\
  (start, 0) = (start, 0) /\
  tree_res_next right (tree_res_next left (S start)) =
    start + length occs - 1 /\
  (forall a lbl,
     In (a, lbl) ((start, ID (Z.of_nat (lvl + 1))
                          (tree_res_delta left lvl) (tree_res_delta right lvl)) ::
                  nt_agents (tree_res_net left) ++
                  nt_agents (tree_res_net right)) ->
     start <= a < tree_res_next right (tree_res_next left (S start))) /\
  (forall p,
     In p (tree_res_ports left ((start, 1) :: nil) ++
           tree_res_ports right ((start, 2) :: nil)) ->
     start <= fst p < tree_res_next right (tree_res_next left (S start))).
Proof.
  intros occs lo hi start lvl left right Hlo1 Hhi1 Hsum HL HR.
  destruct left as [lo_occ | netL rootL portsL kL];
  destruct right as [hi_occ | netR rootR portsR kR];
    unfold left_child_ok, right_child_ok in HL, HR; simpl in *.
  { split. { lia. }
    split. {
      constructor.
      - intro Hin. simpl in Hin. destruct Hin as [Heq|Hin].
        + pose proof (f_equal snd Heq) as Hs. simpl in Hs. discriminate Hs.
        + contradiction.
      - constructor.
        + intro Hin. simpl in Hin. contradiction.
        + constructor.
    }
    split. { reflexivity. }
    split. { lia. }
    split.
    - intros a lbl Hin. destruct Hin as [Heq|Hin].
      + pose proof (f_equal fst Heq) as Ha. simpl in Ha. subst a. lia.
      + contradiction.
    - intros p Hin. destruct Hin as [Heq|[Heq|Hin]].
      + rewrite <- Heq. simpl. lia.
      + rewrite <- Heq. simpl. lia.
      + contradiction.
  }
  { destruct HR as [HlenR [HndR [HrootR [HkR [HagR HportR]]]]].
    split. { lia. }
    split. {
      constructor.
      - intro Hin. pose proof (HportR (start, 1) Hin) as Hb. simpl in Hb. lia.
      - exact HndR.
    }
    split. { reflexivity. }
    split. { lia. }
    split.
    - intros a lbl Hin. destruct Hin as [Heq|Hin].
      + pose proof (f_equal fst Heq) as Ha. simpl in Ha. subst a. lia.
      + pose proof (HagR a lbl Hin) as Hb. lia.
    - intros p Hin. destruct Hin as [Heq|Hin].
      + rewrite <- Heq. simpl. lia.
      + pose proof (HportR p Hin) as Hb. lia.
  }
  { destruct HL as [HlenL [HndL [HrootL [HkL [HagL HportL]]]]].
    split. { rewrite length_app. simpl. lia. }
    split. {
      apply NoDup_app.
      - exact HndL.
      - constructor.
        + intro Hin. simpl in Hin. contradiction.
        + constructor.
      - intros p Hp Hpr. simpl in Hpr. destruct Hpr as [Heq|Hpr].
        + pose proof (HportL p Hp) as Hb. rewrite <- Heq in Hb. simpl in Hb. lia.
        + contradiction.
    }
    split. { reflexivity. }
    split. { lia. }
    split.
    - intros a lbl Hin. destruct Hin as [Heq|Hin].
      + pose proof (f_equal fst Heq) as Ha. simpl in Ha. subst a. lia.
      + apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        * pose proof (HagL a lbl Hin) as Hb. lia.
        * simpl in Hin. contradiction.
    - intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      + pose proof (HportL p Hin) as Hb. lia.
      + simpl in Hin. destruct Hin as [Heq|Hin].
        * rewrite <- Heq. simpl. lia.
        * contradiction.
  }
  { destruct HL as [HlenL [HndL [HrootL [HkL [HagL HportL]]]]].
    destruct HR as [HlenR [HndR [HrootR [HkR [HagR HportR]]]]].
    split. { rewrite length_app. lia. }
    split. {
      apply NoDup_app.
      - exact HndL.
      - exact HndR.
      - intros p Hp Hpr. pose proof (HportL p Hp) as HbL.
        pose proof (HportR p Hpr) as HbR. lia.
    }
    split. { reflexivity. }
    split. { lia. }
    split.
    - intros a lbl Hin. destruct Hin as [Heq|Hin].
      + pose proof (f_equal fst Heq) as Ha. simpl in Ha. subst a. lia.
      + apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        * pose proof (HagL a lbl Hin) as Hb. lia.
        * pose proof (HagR a lbl Hin) as Hb. lia.
    - intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      + pose proof (HportL p Hin) as Hb. lia.
      + pose proof (HportR p Hin) as Hb. lia.
  }
Qed.

(** Specification of [build_tree_aux] for [1 <= length occs <= fuel]:
    a singleton list yields its leaf; otherwise the result is a node
    whose ports number exactly [length occs], are distinct, have
    root [(start, 0)], occupy ids in [[start, k)) with
    [k = start + length occs - 1], and whose ports lie in the same
    id range. *)
Lemma build_tree_aux_spec : forall fuel occs start lvl,
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes o => length occs = 1 /\ exists o0, occs = o0 :: nil /\ o = o0
  | NodeRes net root ports k =>
      length ports = length occs /\
      NoDup ports /\
      root = (start, 0) /\
      k = start + length occs - 1 /\
      (forall a lbl, In (a, lbl) (nt_agents net) -> start <= a < k) /\
      (forall p, In p ports -> start <= fst p < k)
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl H1 Hle.
  - exfalso. lia.
  - destruct occs as [| o [| o2 rest]].
    + exfalso. simpl in H1. lia.
    + simpl. split; [ reflexivity | exists o; split; [ reflexivity | reflexivity ] ].
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux]. rewrite Hsplit. cbn.
      assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2).
      { pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hhi_len : length hi =
                        length (o :: o2 :: rest) - length (o :: o2 :: rest) / 2).
      { pose proof (split_half_snd_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hlo1 : 1 <= length lo).
      { rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
      assert (Hhi1 : 1 <= length hi).
      { rewrite Hhi_len. pose proof (div2_ge_1 (length (o :: o2 :: rest)) Hlen2) as Hg.
        pose proof (Nat.div_mod_eq (length (o :: o2 :: rest)) 2) as Hdm.
        pose proof (Nat.mod_upper_bound (length (o :: o2 :: rest)) 2
                      ltac:(discriminate)) as Hb. lia. }
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      apply (tree_node_combine (o :: o2 :: rest) lo hi start lvl
               (build_tree_aux fuel' lo (S start) lvl)
               (build_tree_aux fuel' hi
                 (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)).
      * exact Hlo1.
      * exact Hhi1.
      * pose proof (split_half_lengths_sum nat (o :: o2 :: rest)) as Hsum.
        rewrite Hsplit in Hsum. simpl in Hsum. exact Hsum.
      * apply left_child_ok_of_spec. exact (IH lo (S start) lvl Hlo1 Hlo_fuel).
      * apply right_child_ok_of_spec.
        exact (IH hi
                 (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                 lvl Hhi1 Hhi_fuel).
Qed.

(** For at least two occurrences, [build_tree] yields a node with
    the full specification of [build_tree_aux_spec]. *)
Lemma build_tree_node_spec : forall occs start lvl, 2 <= length occs ->
  exists net root ports k, build_tree occs start lvl = NodeRes net root ports k /\
    length ports = length occs /\ NoDup ports /\ root = (start, 0) /\
    k = start + length occs - 1 /\
    (forall a lbl, In (a, lbl) (nt_agents net) -> start <= a < k) /\
    (forall p, In p ports -> start <= fst p < k).
Proof.
  intros occs start lvl Hlen. unfold build_tree.
  pose proof (build_tree_aux_spec (length occs) occs start lvl ltac:(lia)
             (Nat.le_refl (length occs))) as H.
  remember (build_tree_aux (length occs) occs start lvl) as res eqn:E.
  destruct res as [o | net root ports k].
  - destruct H as [Hlen1 _]. lia.
  - destruct H as [Hlenp [Hnd [Hroot [Hk [Hag Hport]]]]].
    exists net, root, ports, k.
    split. { reflexivity. }
    split. { exact Hlenp. }
    split. { exact Hnd. }
    split. { exact Hroot. }
    split. { exact Hk. }
    split.
    { intros a lbl Hin. exact (Hag a lbl Hin). }
    { intros p Hin. exact (Hport p Hin). }
Qed.

Lemma build_tree_ports_length : forall occs start lvl net root ports k,
  2 <= length occs -> build_tree occs start lvl = NodeRes net root ports k ->
  length ports = length occs.
Proof.
  intros occs start lvl net root ports k Hlen Hnode.
  destruct (build_tree_node_spec occs start lvl Hlen) as
    [net' [root' [ports' [k' [Heq Hspec]]]]].
  rewrite Hnode in Heq. inversion Heq; subst.
  destruct Hspec as [Hlenp _]. exact Hlenp.
Qed.

Lemma build_tree_nodup_ports : forall occs start lvl net root ports k,
  2 <= length occs -> build_tree occs start lvl = NodeRes net root ports k ->
  NoDup ports.
Proof.
  intros occs start lvl net root ports k Hlen Hnode.
  destruct (build_tree_node_spec occs start lvl Hlen) as
    [net' [root' [ports' [k' [Heq Hspec]]]]].
  rewrite Hnode in Heq. inversion Heq; subst.
  destruct Hspec as [_ [Hnd _]]. exact Hnd.
Qed.

Lemma build_tree_root : forall occs start lvl net root ports k,
  2 <= length occs -> build_tree occs start lvl = NodeRes net root ports k ->
  root = (start, 0).
Proof.
  intros occs start lvl net root ports k Hlen Hnode.
  destruct (build_tree_node_spec occs start lvl Hlen) as
    [net' [root' [ports' [k' [Heq Hspec]]]]].
  rewrite Hnode in Heq. inversion Heq; subst.
  destruct Hspec as [_ [_ [Hroot _]]]. exact Hroot.
Qed.

(** The id-range specification of a node tree: agents and ports lie
    in [[start, k)), and [k = start + length occs - 1]. *)
Lemma build_tree_id_range : forall occs start lvl net root ports k,
  2 <= length occs -> build_tree occs start lvl = NodeRes net root ports k ->
  (forall a lbl, In (a, lbl) (nt_agents net) -> start <= a < k) /\
  k = start + length occs - 1 /\
  (forall p, In p ports -> start <= fst p < k).
Proof.
  intros occs start lvl net root ports k Hlen Hnode.
  destruct (build_tree_node_spec occs start lvl Hlen) as
    [net' [root' [ports' [k' [Heq Hspec]]]]].
  rewrite Hnode in Heq. inversion Heq; subst.
  destruct Hspec as [_ [_ [_ [Hk [Hag Hport]]]]].
  split.
  - intros a lbl Hin. exact (Hag a lbl Hin).
  - split.
    + exact Hk.
    + intros p Hin. exact (Hport p Hin).
Qed.

Lemma build_tree_leaf : forall occs start lvl, length occs = 1 ->
  exists o, build_tree occs start lvl = LeafRes o /\ occs = o :: nil.
Proof.
  intros occs start lvl Hlen.
  destruct occs as [| o [| o2 rest]]; simpl in Hlen.
  - discriminate.
  - exists o. split; reflexivity.
  - lia.
Qed.

(**************************************************************************)
(** ** The remaining-context encoding *)

(** The [i]-th entry of a context. *)
Definition nth_entry (ctx : list (list port_ref)) (i : nat) : list port_ref :=
  nth i ctx nil.

(** [idx_drop_head ctx n] replaces the [n]-th entry of [ctx] by its
    tail (consuming one use of variable [n]); other entries are
    unchanged. *)
Fixpoint idx_drop_head (ctx : list (list port_ref)) (n : nat) :
  list (list port_ref) :=
  match ctx with
  | nil => nil
  | l :: rest =>
    match n with
    | 0 => tl l :: rest
    | S n' => l :: idx_drop_head rest n'
    end
  end.

Lemma idx_drop_head_length : forall ctx n,
  length (idx_drop_head ctx n) = length ctx.
Proof.
  induction ctx as [| l rest IH]; intros n; destruct n; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite (IH n). reflexivity.
Qed.

Lemma nth_entry_tl : forall (ctx : list (list port_ref)) i,
  nth_entry (tl ctx) i = nth_entry ctx (S i).
Proof. destruct ctx as [| l rest]; destruct i as [| i']; reflexivity. Qed.

Lemma idx_drop_head_nth : forall ctx n i,
  nth_entry (idx_drop_head ctx n) i =
  skipn (idx_use_count (Ref n) i) (nth_entry ctx i).
Proof.
  induction ctx as [| l rest IH]; intros n i; destruct n as [| n']; destruct i as [| i']; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct (Nat.eqb n' i'); reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - unfold nth_entry. simpl.
    change (nth i' (idx_drop_head rest n') nil) with
      (nth_entry (idx_drop_head rest n') i').
    change (nth i' rest nil) with (nth_entry rest i').
    rewrite (IH n' i'). reflexivity.
Qed.

(** The result of encoding a sub-term: the net built so far, the
    output port of the sub-term, the remaining context, and the next
    free agent id. *)
Record EncResult : Set := mkEncResult
  { enc_net : Net idx_agent
  ; enc_out : port_ref
  ; enc_ctx : list (list port_ref)
  ; enc_k : nat }.

(** [idx_add_agent N a lbl] is [N] with agent [(a, lbl)] prepended. *)
Definition idx_add_agent (N : Net idx_agent) (a : nat) (lbl : idx_agent) :
  Net idx_agent :=
  mkNet ((a, lbl) :: nt_agents N) (nt_links N).

(** [idx_add_link N l] is [N] with link [l] prepended. *)
Definition idx_add_link (N : Net idx_agent) (l : port_ref * port_ref) :
  Net idx_agent :=
  mkNet (nt_agents N) (l :: nt_links N).

(** [idx_join N1 N2] concatenates the agents and links of [N1] and [N2]. *)
Definition idx_join (N1 N2 : Net idx_agent) : Net idx_agent :=
  mkNet (nt_agents N1 ++ nt_agents N2) (nt_links N1 ++ nt_links N2).

(** [encode_aux t ctx k lvl] encodes [t] with remaining context [ctx],
    next free id [k], and level [lvl]. A [Ref] consumes the head of
    its context entry; an [App] encodes the function then the
    argument (at level [S lvl]) in the remaining context, joining
    the results under a fresh [IA]; an [Abs] pushes the entry for
    its bound variable (empty, a single port, or the replicator
    tree's ports, according to [length (occ_levels body 0 lvl)]),
    encodes the body, and pops the entry. *)
Fixpoint encode_aux (t : lambda) (ctx : list (list port_ref)) (k lvl : nat) :
  EncResult :=
  match t with
  | Ref n =>
    mkEncResult (mkNet nil nil) (hd (k, 0) (nth_entry ctx n))
                (idx_drop_head ctx n) k
  | App f a =>
    let rf := encode_aux f ctx k lvl in
    let ra := encode_aux a (enc_ctx rf) (enc_k rf) (S lvl) in
    mkEncResult
      (idx_add_link
         (idx_add_link
            (idx_add_agent (idx_join (enc_net rf) (enc_net ra)) (enc_k ra) IA)
            (mk_link (enc_k ra, 0) (enc_out rf)))
         (mk_link (enc_k ra, 2) (enc_out ra)))
      (enc_k ra, 1) (enc_ctx ra) (S (enc_k ra))
  | Abs body =>
    let occs := occ_levels body 0 lvl in
    match length occs with
    | 0 =>
      let rb := encode_aux body (nil :: ctx) (S k) lvl in
      mkEncResult
        (idx_add_link
           (idx_add_link
              (idx_add_agent (idx_add_agent (enc_net rb) (enc_k rb) IE) k IA)
              (mk_link (k, 1) (enc_out rb)))
           (mk_link (k, 2) (enc_k rb, 0)))
        (k, 0) (tl (enc_ctx rb)) (S (enc_k rb))
    | 1 =>
      let rb := encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl in
      mkEncResult
        (idx_add_link (idx_add_agent (enc_net rb) k IA) (mk_link (k, 1) (enc_out rb)))
        (k, 0) (tl (enc_ctx rb)) (enc_k rb)
    | S (S _) =>
      let tree := build_tree occs (S k) lvl in
      match tree with
      | LeafRes _ =>
        let rb := encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl in
        mkEncResult
          (idx_add_link (idx_add_agent (enc_net rb) k IA) (mk_link (k, 1) (enc_out rb)))
          (k, 0) (tl (enc_ctx rb)) (enc_k rb)
      | NodeRes tnet troot tports tk =>
        let rb := encode_aux body (tports :: ctx) tk lvl in
        mkEncResult
          (idx_add_link
             (idx_add_link (idx_add_agent (idx_join tnet (enc_net rb)) k IA)
                           (mk_link (k, 1) (enc_out rb)))
             (mk_link (k, 2) troot))
          (k, 0) (tl (enc_ctx rb)) (enc_k rb)
      end
    end
  end.

(** [encode t] is the net of [encode_aux t] from the empty context,
    counter [0], and level [0]. *)
Definition encode (t : lambda) : Net idx_agent :=
  enc_net (encode_aux t nil 0 0).

(**************************************************************************)
(** ** The consumption invariant *)

(** Encoding consumes exactly the uses: after [t], entry [i] of the
    remaining context is the initial entry [i] advanced past
    [idx_use_count t i] ports. This holds unconditionally (for
    out-of-range indices both sides are the empty entry). *)
Lemma idx_encode_aux_consume : forall t ctx k lvl i,
  nth_entry (enc_ctx (encode_aux t ctx k lvl)) i =
  skipn (idx_use_count t i) (nth_entry ctx i).
Proof.
  induction t as [i0 | body IH | f IHf a IHa]; intros ctx k lvl i.
  - simpl. apply idx_drop_head_nth.
  - cbn [encode_aux].
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl.
    + pose proof (IH (nil :: ctx) (S k) lvl (S i)) as Hrb. simpl in Hrb.
      rewrite nth_entry_tl. rewrite Hrb. simpl. reflexivity.
    + pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl (S i)) as Hrb. simpl in Hrb.
      rewrite nth_entry_tl. rewrite Hrb. simpl. reflexivity.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [oo | tnet troot tports tk]; simpl.
      * pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl (S i)) as Hrb. simpl in Hrb.
        rewrite nth_entry_tl. rewrite Hrb. simpl. reflexivity.
      * pose proof (IH (tports :: ctx) tk lvl (S i)) as Hrb. simpl in Hrb.
        rewrite nth_entry_tl. rewrite Hrb. simpl. reflexivity.
  - cbn [encode_aux].
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl.
    pose proof (IHf ctx k lvl i) as Hf_cons. rewrite Hf in Hf_cons. simpl in Hf_cons.
    pose proof (IHa ctxf kf (S lvl) i) as Ha_cons. rewrite Ha in Ha_cons. simpl in Ha_cons.
    rewrite Ha. simpl. rewrite Ha_cons. rewrite Hf_cons.
    rewrite skipn_skipn. rewrite Nat.add_comm. reflexivity.
Qed.

(** Encoding never changes the length of the context. *)
Lemma idx_encode_aux_ctx_length : forall t ctx k lvl,
  length (enc_ctx (encode_aux t ctx k lvl)) = length ctx.
Proof.
  induction t as [i0 | body IH | f IHf a IHa]; intros ctx k lvl.
  - simpl. apply idx_drop_head_length.
  - cbn [encode_aux].
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl.
    + pose proof (IH (nil :: ctx) (S k) lvl) as H. rewrite length_tl. simpl. simpl in H. lia.
    + pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl) as H. rewrite length_tl. simpl in H. simpl. lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [oo | tnet troot tports tk]; simpl.
      * pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl) as H. rewrite length_tl. simpl in H. simpl. lia.
      * pose proof (IH (tports :: ctx) tk lvl) as H. rewrite length_tl. simpl in H. simpl. lia.
  - cbn [encode_aux].
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl. rewrite Ha. simpl.
    pose proof (IHa ctxf kf (S lvl)) as Ha_len. rewrite Ha in Ha_len. simpl in Ha_len.
    pose proof (IHf ctx k lvl) as Hf_len. rewrite Hf in Hf_len. simpl in Hf_len. lia.
Qed.

(** A closed term leaves an empty remaining context. *)
Lemma idx_encode_ctx_nil : forall t, idx_in_range t 0 ->
  enc_ctx (encode_aux t nil 0 0) = nil.
Proof.
  intros t Hr.
  pose proof (idx_encode_aux_ctx_length t nil 0 0) as Hlen. simpl in Hlen.
  destruct (enc_ctx (encode_aux t nil 0 0)) as [| h tl] eqn:E;
    [ reflexivity | simpl in Hlen; discriminate ].
Qed.

(** [ctx_adequate t ctx] says every entry of [ctx] holds at least as
    many ports as [t] uses of that variable. *)
Definition ctx_adequate (t : lambda) (ctx : list (list port_ref)) : Prop :=
  forall i, i < length ctx -> idx_use_count t i <= length (nth_entry ctx i).

(** Adequacy of an application in the initial context implies
    adequacy of the argument in the function's remaining context:
    the function has already consumed its uses. *)
Lemma ctx_adequate_app_arg : forall f a ctx k lvl,
  ctx_adequate (App f a) ctx ->
  ctx_adequate a (enc_ctx (encode_aux f ctx k lvl)).
Proof.
  intros f a ctx k lvl H i Hi.
  pose proof (idx_encode_aux_ctx_length f ctx k lvl) as Hlen. rewrite Hlen in Hi.
  pose proof (H i Hi) as Hadd. simpl in Hadd.
  rewrite (idx_encode_aux_consume f ctx k lvl i). rewrite length_skipn. lia.
Qed.

(**************************************************************************)
(** ** Well-formedness of the indexed encoding *)

(** [flat_ctx ctx] is the flat list of ports of a nested context, in
    entry order. *)
Definition flat_ctx (ctx : list (list port_ref)) : list port_ref := flat_map id ctx.

Definition idx_ctx_fresh (ctx : list (list port_ref)) (k : nat) : Prop :=
  forall pr, In pr (flat_ctx ctx) -> fst pr < k.

Definition idx_ctx_nodup (ctx : list (list port_ref)) : Prop := NoDup (flat_ctx ctx).

(** Validity of a single link [((a, p), (b, q))] relative to a net [N]
    and a flat context [ctx]: each end names a present-or-context agent,
    and each port is in range for its agent's arity. *)
Record idx_link_wf (A : Type) (Ar : A -> nat) (N : Net A) (ctx : list port_ref)
    (a b p q : nat) : Prop := mkIdxLinkWf
  { idx_lwf_a  : has_agent A N a \/ In (a, p) ctx
  ; idx_lwf_b  : has_agent A N b \/ In (b, q) ctx
  ; idx_lwf_pa : forall la, agent_label A N a = Some la -> p <= Ar la
  ; idx_lwf_pb : forall lb, agent_label A N b = Some lb -> q <= Ar lb }.

(** Relative well-formedness of a net fragment: unique agent ids, valid
    links, port-injectivity, canonical orientation and distinct ends. *)
Record idx_rel_wf (A : Type) (Ar : A -> nat) (N : Net A) (ctx : list port_ref) : Prop := mkIdxRelWf
  { idx_rwf_ids : NoDup (map fst (nt_agents N))
  ; idx_rwf_links : forall a b p q, In ((a, p), (b, q)) (nt_links N) -> idx_link_wf A Ar N ctx a b p q
  ; idx_rwf_ports : forall pr l1 l2, In l1 (nt_links N) -> In l2 (nt_links N) -> l1 <> l2 -> ~(link_end l1 pr /\ link_end l2 pr)
  ; idx_rwf_canonical : forall l, In l (nt_links N) -> l = mk_link (fst l) (snd l)
  ; idx_rwf_ends : forall l, In l (nt_links N) -> fst l <> snd l }.

(** The net-only bundle maintained by [encode_aux]: relative
    well-formedness, a free and valid output port, agent ids in the
    counter range, dangling-link ends accounted for by [ctx], and the
    remaining context [rem] free, fresh and duplicate-free. *)
Record idx_net_ok (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx rem : list port_ref) (out : port_ref) (k k' : nat) : Prop := mkIdxNetOk
  { nok_rel : idx_rel_wf A Ar N ctx
  ; nok_npu : ~ port_used A N out
  ; nok_ids : forall a, has_agent A N a -> k <= a < k'
  ; nok_kle : k <= k'
  ; nok_ctxport : forall a b p q, In ((a, p), (b, q)) (nt_links N) -> ~ has_agent A N a -> In (a, p) ctx
  ; nok_ctxport' : forall a b p q, In ((a, p), (b, q)) (nt_links N) -> ~ has_agent A N b -> In (b, q) ctx
  ; nok_out_valid : (has_agent A N (fst out) \/ In out ctx) /\ (forall la, agent_label A N (fst out) = Some la -> snd out <= Ar la)
  ; nok_rem_free : forall pr, In pr rem -> ~ port_used A N pr
  ; nok_rem_fresh : forall pr, In pr rem -> fst pr < k'
  ; nok_rem_nodup : NoDup rem
  ; nok_out_notin_rem : ~ In out rem }.

(** The induction invariant of the indexed encoding. *)
Definition idx_encode_ok (t : lambda) (ctx : list (list port_ref)) (k lvl : nat)
    (Hfresh : idx_ctx_fresh ctx k) (Hnodup : idx_ctx_nodup ctx)
    (Hadequate : ctx_adequate t ctx) (Hrange : idx_in_range t (length ctx)) : Prop :=
  let r := encode_aux t ctx k lvl in
  idx_net_ok idx_agent idx_arity (enc_net r) (flat_ctx ctx)
             (flat_ctx (enc_ctx r)) (enc_out r) k (enc_k r)
  /\ (forall i, nth_entry (enc_ctx r) i = skipn (idx_use_count t i) (nth_entry ctx i))
  /\ length (enc_ctx r) = length ctx.

(** Membership in the flattened context. *)
Lemma flat_ctx_in : forall (ctx : list (list port_ref)) (pr : port_ref),
  In pr (flat_ctx ctx) <-> exists l, In l ctx /\ In pr l.
Proof.
  intros ctx pr. unfold flat_ctx. rewrite in_flat_map.
  split.
  - intros [l [Hin Hpr]]. exists l. split; [exact Hin | exact Hpr].
  - intros [l [Hin Hpr]]. exists l. split; [exact Hin | exact Hpr].
Qed.

Lemma flat_ctx_cons : forall (l : list port_ref) (ctx : list (list port_ref)),
  flat_ctx (l :: ctx) = l ++ flat_ctx ctx.
Proof. intros. reflexivity. Qed.

Lemma flat_ctx_nil : flat_ctx nil = nil.
Proof. reflexivity. Qed.

Lemma in_flat_ctx_cons : forall (l : list port_ref) (ctx : list (list port_ref)) (pr : port_ref),
  In pr (flat_ctx (l :: ctx)) <-> In pr l \/ In pr (flat_ctx ctx).
Proof. intros. rewrite flat_ctx_cons. apply in_app_iff. Qed.

Lemma nth_entry_in_flat_ctx : forall (ctx : list (list port_ref)) (i : nat) (pr : port_ref),
  In pr (nth_entry ctx i) -> In pr (flat_ctx ctx).
Proof.
  induction ctx as [| l rest IH]; intros i pr Hin; destruct i as [| i']; simpl in *.
  - contradiction.
  - contradiction.
  - apply (proj2 (flat_ctx_in (l :: rest) pr)). exists l. split; [left; reflexivity | exact Hin].
  - apply (proj2 (in_flat_ctx_cons l rest pr)). right. exact (IH i' pr Hin).
Qed.

Lemma flat_ctx_entry_in : forall (ctx : list (list port_ref)) (pr : port_ref),
  In pr (flat_ctx ctx) -> exists i, In pr (nth_entry ctx i).
Proof.
  induction ctx as [| l rest IH]; intros pr Hin.
  - simpl in Hin. contradiction.
  - apply (proj1 (in_flat_ctx_cons l rest pr)) in Hin.
    destruct Hin as [Hin | Hin].
    + exists 0. exact Hin.
    + destruct (IH pr Hin) as [i Hi]. exists (S i). exact Hi.
Qed.

Lemma skipn_in : forall (A : Type) (n : nat) (l : list A) (x : A),
  In x (skipn n l) -> In x l.
Proof.
  intros A n l x. revert l. induction n as [| n IH]; intros l H.
  - simpl in H. exact H.
  - destruct l as [| h t]; simpl in H; [contradiction |].
    apply IH in H. right. exact H.
Qed.

Lemma flat_ctx_tl_in : forall (ctx : list (list port_ref)) (pr : port_ref),
  In pr (flat_ctx (tl ctx)) -> In pr (flat_ctx ctx).
Proof.
  intros ctx pr Hin. destruct ctx as [| l rest]; simpl in *; [contradiction |].
  apply (proj2 (in_flat_ctx_cons l rest pr)). right. exact Hin.
Qed.

Lemma NoDup_app_disjoint : forall (A : Type) (l1 l2 : list A) (a : A),
  NoDup (l1 ++ l2) -> In a l1 -> ~ In a l2.
Proof.
  intros A l1 l2 a. induction l1 as [| h t IH]; intros Hnd Hin H2.
  - contradiction.
  - simpl in Hnd. apply NoDup_cons_iff in Hnd. destruct Hnd as [Hnotin Hnd'].
    simpl in Hin. destruct Hin as [Heq | Hin].
    + subst a. apply Hnotin. apply in_or_app. right. exact H2.
    + exact (IH Hnd' Hin H2).
Qed.

Lemma NoDup_tl : forall (A : Type) (l : list A), NoDup (l) -> NoDup (tl l).
Proof.
  intros A l Hnd. destruct l as [| h t]; simpl in *; [constructor |].
  apply NoDup_cons_iff in Hnd. destruct Hnd as [_ Hnd]. exact Hnd.
Qed.

Lemma flat_ctx_tl_nodup : forall (ctx : list (list port_ref)),
  NoDup (flat_ctx ctx) -> NoDup (flat_ctx (tl ctx)).
Proof.
  intros ctx Hnd. destruct ctx as [| l rest]; simpl in *.
  - constructor.
  - apply NoDup_app_remove_l in Hnd. exact Hnd.
Qed.

Lemma flat_ctx_nodup_entry : forall (ctx : list (list port_ref)) (i : nat),
  NoDup (flat_ctx ctx) -> NoDup (nth_entry ctx i).
Proof.
  induction ctx as [| l rest IH]; intros i Hnd; destruct i as [| i'].
  - constructor.
  - constructor.
  - simpl in Hnd. apply NoDup_app_remove_r in Hnd. exact Hnd.
  - simpl in Hnd. apply NoDup_app_remove_l in Hnd. exact (IH i' Hnd).
Qed.

Lemma flat_ctx_nodup_entry_disjoint : forall (ctx : list (list port_ref)) (i j : nat)
    (pr : port_ref), NoDup (flat_ctx ctx) -> i <> j ->
    In pr (nth_entry ctx i) -> In pr (nth_entry ctx j) -> False.
Proof.
  induction ctx as [| l rest IH]; intros i j pr Hnd Hne Hi Hj; destruct i as [| i']; destruct j as [| j'].
  - simpl in Hi. contradiction.
  - simpl in Hi. contradiction.
  - simpl in Hi. contradiction.
  - simpl in Hi. contradiction.
  - contradiction.
  - rewrite flat_ctx_cons in Hnd.
    change (nth_entry (l :: rest) 0) with l in Hi.
    change (nth_entry (l :: rest) (S j')) with (nth_entry rest j') in Hj.
    exact (NoDup_app_disjoint _ _ _ _ Hnd Hi (nth_entry_in_flat_ctx rest j' pr Hj)).
  - rewrite flat_ctx_cons in Hnd.
    change (nth_entry (l :: rest) (S i')) with (nth_entry rest i') in Hi.
    change (nth_entry (l :: rest) 0) with l in Hj.
    exact (NoDup_app_disjoint _ _ _ _ Hnd Hj (nth_entry_in_flat_ctx rest i' pr Hi)).
  - simpl in Hnd. apply NoDup_app_remove_l in Hnd.
    exact (IH i' j' pr Hnd (fun Heq => Hne (f_equal S Heq)) Hi Hj).
Qed.

(** The counter only advances. *)
Lemma idx_enc_k_ge : forall t ctx k lvl, k <= enc_k (encode_aux t ctx k lvl).
Proof.
  induction t as [i0 | body IH | f IHf a IHa]; intros ctx k lvl; cbn [encode_aux].
  - change (enc_k (mkEncResult (mkNet nil nil) (hd (k, 0) (nth_entry ctx i0)) (idx_drop_head ctx i0) k)) with k. lia.
  - destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl.
    + specialize (IH (nil :: ctx) (S k) lvl). lia.
    + specialize (IH (((k, 2) :: nil) :: ctx) (S k) lvl). lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [oo | tnet troot tports tk] eqn:Htree; simpl.
      * specialize (IH (((k, 2) :: nil) :: ctx) (S k) lvl). lia.
      * specialize (IH (tports :: ctx) tk lvl).
        assert (Hlen2 : 2 <= length (occ_levels body 0 lvl)) by (rewrite Hlen; lia).
        destruct (build_tree_id_range (occ_levels body 0 lvl) (S k) lvl
                    tnet troot tports tk Hlen2 Htree) as [_ [Hk _]]. lia.
  - destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl. rewrite Ha. simpl.
    pose proof (IHa ctxf kf (S lvl)) as H2. rewrite Ha in H2. simpl in H2.
    pose proof (IHf ctx k lvl) as H1. rewrite Hf in H1. simpl in H1. lia.
Qed.

(** Remaining entries are sublists of the initial entries. *)
Lemma idx_enc_ctx_entry_subset : forall t ctx k lvl i pr,
  In pr (nth_entry (enc_ctx (encode_aux t ctx k lvl)) i) -> In pr (nth_entry ctx i).
Proof.
  intros t ctx k lvl i pr Hin.
  rewrite (idx_encode_aux_consume t ctx k lvl i) in Hin.
  exact (skipn_in _ _ _ _ Hin).
Qed.

(** Freshness propagates to the remaining context, at the advanced counter. *)
Lemma idx_ctx_fresh_enc : forall t ctx k lvl,
  idx_ctx_fresh ctx k ->
  idx_ctx_fresh (enc_ctx (encode_aux t ctx k lvl)) (enc_k (encode_aux t ctx k lvl)).
Proof.
  intros t ctx k lvl Hfresh pr Hin.
  destruct (flat_ctx_entry_in (enc_ctx (encode_aux t ctx k lvl)) pr Hin) as [i Hi].
  assert (Hin0 : In pr (nth_entry ctx i)).
  { exact (idx_enc_ctx_entry_subset t ctx k lvl i pr Hi). }
  assert (Hf : fst pr < k).
  { apply Hfresh. exact (nth_entry_in_flat_ctx ctx i pr Hin0). }
  pose proof (idx_enc_k_ge t ctx k lvl) as Hge. lia.
Qed.

(** NoDup of the flattened context is preserved by [idx_drop_head]. *)
Lemma idx_drop_head_flat_nodup : forall ctx n,
  NoDup (flat_ctx ctx) -> NoDup (flat_ctx (idx_drop_head ctx n)).
Proof.
  induction ctx as [| l rest IH]; intros n Hnd; destruct n as [| n'].
  - exact Hnd.
  - exact Hnd.
  - rewrite flat_ctx_cons in Hnd.
    assert (Hnl : NoDup l) by (apply (NoDup_app_remove_r _ _ Hnd)).
    assert (Hnr : NoDup (flat_ctx rest)) by (apply (NoDup_app_remove_l _ _ Hnd)).
    change (idx_drop_head (l :: rest) 0) with (tl l :: rest).
    rewrite flat_ctx_cons. apply NoDup_app.
    + apply NoDup_tl. exact Hnl.
    + exact Hnr.
    + intros pr Hpr Hpr2.
      destruct l as [| h t]; simpl in Hpr; [contradiction |].
      assert (Hprl : In pr (h :: t)) by (right; exact Hpr).
      exact (NoDup_app_disjoint _ _ _ _ Hnd Hprl Hpr2).
  - rewrite flat_ctx_cons in Hnd.
    assert (Hnl : NoDup l) by (apply (NoDup_app_remove_r _ _ Hnd)).
    assert (Hnr : NoDup (flat_ctx rest)) by (apply (NoDup_app_remove_l _ _ Hnd)).
    change (idx_drop_head (l :: rest) (S n')) with (l :: idx_drop_head rest n').
    rewrite flat_ctx_cons. apply NoDup_app.
    + exact Hnl.
    + exact (IH n' Hnr).
    + intros pr Hpr Hpr2.
      assert (Hpr2' : In pr (flat_ctx rest)).
      { destruct (flat_ctx_entry_in (idx_drop_head rest n') pr Hpr2) as [i Hi].
        rewrite (idx_drop_head_nth rest n' i) in Hi.
        apply (nth_entry_in_flat_ctx rest i pr). exact (skipn_in _ _ _ _ Hi). }
      exact (NoDup_app_disjoint _ _ _ _ Hnd Hpr Hpr2').
Qed.

(** NoDup of the flattened context is preserved by encoding. *)
Lemma idx_ctx_nodup_enc : forall t ctx k lvl,
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  idx_ctx_nodup (enc_ctx (encode_aux t ctx k lvl)).
Proof.
  induction t as [i0 | body IH | f IHf a IHa]; intros ctx k lvl Hfresh Hnodup; cbn [encode_aux].
  - simpl. unfold idx_ctx_nodup in *. exact (idx_drop_head_flat_nodup ctx i0 Hnodup).
  - destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl.
    + assert (Hnd' : idx_ctx_nodup (nil :: ctx)).
      { unfold idx_ctx_nodup in *. change (flat_ctx (nil :: ctx)) with (flat_ctx ctx).
        exact Hnodup. }
      assert (Hfr' : idx_ctx_fresh (nil :: ctx) (S k)).
      { intros pr Hin. apply (proj1 (in_flat_ctx_cons nil ctx pr)) in Hin.
        destruct Hin as [Hin | Hin]; [contradiction |].
        specialize (Hfresh pr Hin). lia. }
      specialize (IH (nil :: ctx) (S k) lvl Hfr' Hnd'). unfold idx_ctx_nodup in IH.
      exact (flat_ctx_tl_nodup _ IH).
    + assert (Hnd' : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
      { unfold idx_ctx_nodup in *. simpl. apply NoDup_cons.
        - intro Hin. specialize (Hfresh (k, 2) Hin). simpl in Hfresh. lia.
        - exact Hnodup. }
      assert (Hfr' : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
      { intros pr Hin. apply (proj1 (in_flat_ctx_cons ((k, 2) :: nil) ctx pr)) in Hin.
        destruct Hin as [Hin | Hin].
        - simpl in Hin. destruct Hin as [Heq | Hin]; [subst pr; simpl; lia | contradiction].
        - specialize (Hfresh pr Hin). lia. }
      specialize (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hfr' Hnd').
      unfold idx_ctx_nodup in IH. exact (flat_ctx_tl_nodup _ IH).
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [oo | tnet troot tports tk] eqn:Htree; simpl.
      * assert (Hnd' : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
        { unfold idx_ctx_nodup in *. simpl. apply NoDup_cons.
          - intro Hin. specialize (Hfresh (k, 2) Hin). simpl in Hfresh. lia.
          - exact Hnodup. }
        assert (Hfr' : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
        { intros pr Hin. apply (proj1 (in_flat_ctx_cons ((k, 2) :: nil) ctx pr)) in Hin.
          destruct Hin as [Hin | Hin].
          - simpl in Hin. destruct Hin as [Heq | Hin]; [subst pr; simpl; lia | contradiction].
          - specialize (Hfresh pr Hin). lia. }
        specialize (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hfr' Hnd').
        unfold idx_ctx_nodup in IH. exact (flat_ctx_tl_nodup _ IH).
      * assert (Hlen2 : 2 <= length (occ_levels body 0 lvl)) by (rewrite Hlen; lia).
        assert (Hndp : NoDup tports).
        { exact (build_tree_nodup_ports (occ_levels body 0 lvl) (S k) lvl tnet troot tports tk Hlen2 Htree). }
        assert (Hprange : forall p, In p tports -> S k <= fst p < tk).
        { destruct (build_tree_id_range (occ_levels body 0 lvl) (S k) lvl tnet troot tports tk Hlen2 Htree)
            as [_ [_ Hpr]]. exact Hpr. }
        assert (Hnd' : idx_ctx_nodup (tports :: ctx)).
        { unfold idx_ctx_nodup in *. simpl. apply NoDup_app.
          - exact Hndp.
          - exact Hnodup.
          - intros pr Hpr Hpr2. pose proof (Hprange pr Hpr) as Hb.
            specialize (Hfresh pr Hpr2). lia. }
        assert (Hfr' : idx_ctx_fresh (tports :: ctx) tk).
        { intros pr Hin. apply (proj1 (in_flat_ctx_cons tports ctx pr)) in Hin.
          destruct Hin as [Hin | Hin].
          - pose proof (Hprange pr Hin) as Hb. lia.
          - specialize (Hfresh pr Hin).
            assert (Htk : S k <= tk).
            { destruct (build_tree_id_range (occ_levels body 0 lvl) (S k) lvl tnet troot tports tk Hlen2 Htree)
                as [_ [Hk _]]. lia. }
            lia. }
        specialize (IH (tports :: ctx) tk lvl Hfr' Hnd').
        unfold idx_ctx_nodup in IH. exact (flat_ctx_tl_nodup _ IH).
  - destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl. rewrite Ha. simpl.
    specialize (IHf ctx k lvl Hfresh Hnodup). rewrite Hf in IHf. simpl in IHf.
    specialize (IHa ctxf kf (S lvl)).
    assert (Hfr' : idx_ctx_fresh ctxf kf).
    { pose proof (idx_ctx_fresh_enc f ctx k lvl Hfresh) as Hfr.
      rewrite Hf in Hfr. exact Hfr. }
    assert (Hnd' : idx_ctx_nodup ctxf).
    { exact IHf. }
    specialize (IHa Hfr' Hnd'). rewrite Ha in IHa. simpl in IHa. exact IHa.
Qed.

(** Adequacy of an application implies adequacy of both sides. *)
Lemma ctx_adequate_app_left : forall f a ctx,
  ctx_adequate (App f a) ctx -> ctx_adequate f ctx.
Proof. intros f a ctx H i Hi. specialize (H i Hi). simpl in H. lia. Qed.

Lemma ctx_adequate_app_right : forall f a ctx,
  ctx_adequate (App f a) ctx -> ctx_adequate a ctx.
Proof. intros f a ctx H i Hi. specialize (H i Hi). simpl in H. lia. Qed.

(** Adequacy of an [Abs] implies adequacy of its body under a pushed
    entry whose length equals the number of occurrences. *)
Lemma ctx_adequate_abs_push : forall body ctx lvl (entry : list port_ref),
  length entry = length (occ_levels body 0 lvl) ->
  ctx_adequate (Abs body) ctx -> ctx_adequate body (entry :: ctx).
Proof.
  intros body ctx lvl entry Hlen H i Hi.
  destruct i as [| i']; simpl in Hi.
  - change (nth_entry (entry :: ctx) 0) with entry.
    rewrite Hlen. rewrite (occ_levels_length body 0 lvl). lia.
  - simpl. assert (Hi' : i' < length ctx) by lia.
    specialize (H i' Hi'). simpl in H. exact H.
Qed.

(**************************************************************************)
(** ** Generic net assembly and lookup *)

(** Generic twins of [idx_add_agent], [idx_add_link] and [idx_join],
    parameterised by the label type [A]. *)
Definition add_agent_g (A : Type) (N : Net A) (a : nat) (lbl : A) : Net A :=
  mkNet ((a, lbl) :: nt_agents N) (nt_links N).

Definition add_link_g (A : Type) (N : Net A) (l : port_ref * port_ref) : Net A :=
  mkNet (nt_agents N) (l :: nt_links N).

Definition join_g (A : Type) (N1 N2 : Net A) : Net A :=
  mkNet (nt_agents N1 ++ nt_agents N2) (nt_links N1 ++ nt_links N2).

Lemma idx_add_agent_g_eq : forall N a lbl,
  idx_add_agent N a lbl = add_agent_g idx_agent N a lbl.
Proof. reflexivity. Qed.

Lemma idx_add_link_g_eq : forall N l,
  idx_add_link N l = add_link_g idx_agent N l.
Proof. reflexivity. Qed.

Lemma idx_join_g_eq : forall N1 N2,
  idx_join N1 N2 = join_g idx_agent N1 N2.
Proof. reflexivity. Qed.

Lemma agent_label_lookup_app_g : forall (A : Type) (a : nat)
    (l1 l2 : list (nat * A)),
  agent_label_lookup A a (l1 ++ l2) =
    match agent_label_lookup A a l1 with
    | None => agent_label_lookup A a l2
    | Some _ => agent_label_lookup A a l1
    end.
Proof.
  intros A a l1 l2. induction l1 as [| [id lbl] rest IH]; simpl.
  - reflexivity.
  - destruct (Nat.eqb id a) eqn:Heq.
    + simpl. reflexivity.
    + simpl. exact IH.
Qed.

Lemma agent_label_add_agent_g_self : forall (A : Type) (N : Net A)
    (a : nat) (lbl : A),
  agent_label A (add_agent_g A N a lbl) a = Some lbl.
Proof.
  intros A N a lbl. unfold add_agent_g, agent_label. simpl.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma agent_label_add_agent_g : forall (A : Type) (N : Net A)
    (a a' : nat) (lbl : A),
  Nat.eqb a a' = false ->
  agent_label A (add_agent_g A N a lbl) a' = agent_label A N a'.
Proof.
  intros A N a a' lbl Heq. unfold add_agent_g, agent_label. simpl.
  rewrite Heq. reflexivity.
Qed.

Lemma has_agent_add_agent_g_self : forall (A : Type) (N : Net A)
    (a : nat) (lbl : A), has_agent A (add_agent_g A N a lbl) a.
Proof.
  intros A N a lbl. unfold has_agent.
  rewrite agent_label_add_agent_g_self. discriminate.
Qed.

Lemma has_agent_add_agent_g : forall (A : Type) (N : Net A)
    (a a' : nat) (lbl : A),
  has_agent A N a' -> has_agent A (add_agent_g A N a lbl) a'.
Proof.
  intros A N a a' lbl H. unfold has_agent in *.
  destruct (Nat.eqb a a') eqn:Heq.
  - apply (proj1 (Nat.eqb_eq a a')) in Heq. subst a'.
    rewrite agent_label_add_agent_g_self. discriminate.
  - rewrite (agent_label_add_agent_g A N a a' lbl Heq). exact H.
Qed.

Lemma not_has_agent_add_agent_g : forall (A : Type) (N : Net A)
    (a a' : nat) (lbl : A),
  ~ has_agent A (add_agent_g A N a lbl) a' -> ~ has_agent A N a'.
Proof.
  intros A N a a' lbl H Hold. apply H. exact (has_agent_add_agent_g A N a a' lbl Hold).
Qed.

Lemma agent_label_add_link_g : forall (A : Type) (N : Net A)
    (l : port_ref * port_ref) (a : nat),
  agent_label A (add_link_g A N l) a = agent_label A N a.
Proof. intros. reflexivity. Qed.

Lemma has_agent_add_link_g : forall (A : Type) (N : Net A)
    (l : port_ref * port_ref) (a : nat),
  has_agent A N a <-> has_agent A (add_link_g A N l) a.
Proof.
  intros A N l a. unfold has_agent. rewrite agent_label_add_link_g. split; intro H; exact H.
Qed.

Lemma port_used_add_agent_g : forall (A : Type) (N : Net A)
    (a : nat) (lbl : A) (pr : port_ref),
  port_used A (add_agent_g A N a lbl) pr <-> port_used A N pr.
Proof. intros. unfold port_used, add_agent_g. simpl. split; intro H; exact H. Qed.

Lemma port_used_add_link_g : forall (A : Type) (N : Net A)
    (l : port_ref * port_ref) (pr : port_ref),
  port_used A (add_link_g A N l) pr <-> link_end l pr \/ port_used A N pr.
Proof.
  intros A N l pr. unfold port_used, add_link_g. simpl.
  split.
  - intros [l' [Hin Hle]]. destruct Hin as [Heq | Hin].
    + left. rewrite Heq. exact Hle.
    + right. exists l'. split; [exact Hin | exact Hle].
  - intros [Hle | [l' [Hin Hle]]].
    + exists l. split; [left; reflexivity | exact Hle].
    + exists l'. split; [right; exact Hin | exact Hle].
Qed.

Lemma has_agent_join_g_left : forall (A : Type) (N1 N2 : Net A) (a : nat),
  has_agent A N1 a -> has_agent A (join_g A N1 N2) a.
Proof.
  intros A N1 N2 a H. apply (proj2 (has_agent_In _ _ a)). simpl.
  rewrite map_app. apply (proj2 (in_app_iff _ _ _)). left.
  exact (proj1 (has_agent_In _ _ a) H).
Qed.

Lemma has_agent_join_g_right : forall (A : Type) (N1 N2 : Net A) (a : nat),
  has_agent A N2 a -> has_agent A (join_g A N1 N2) a.
Proof.
  intros A N1 N2 a H. apply (proj2 (has_agent_In _ _ a)). simpl.
  rewrite map_app. apply (proj2 (in_app_iff _ _ _)). right.
  exact (proj1 (has_agent_In _ _ a) H).
Qed.

Lemma agent_label_join_g_left : forall (A : Type) (N1 N2 : Net A)
    (a : nat) (la : A),
  agent_label A N1 a = Some la -> agent_label A (join_g A N1 N2) a = Some la.
Proof.
  intros A N1 N2 a la H. unfold agent_label in H.
  unfold agent_label, join_g. simpl.
  rewrite (agent_label_lookup_app_g A a (nt_agents N1) (nt_agents N2)).
  rewrite H. simpl. reflexivity.
Qed.

Lemma agent_label_join_g_right : forall (A : Type) (N1 N2 : Net A) (a : nat),
  agent_label A N1 a = None -> agent_label A (join_g A N1 N2) a = agent_label A N2 a.
Proof.
  intros A N1 N2 a H. unfold agent_label in H.
  unfold agent_label, join_g. simpl.
  rewrite (agent_label_lookup_app_g A a (nt_agents N1) (nt_agents N2)).
  rewrite H. simpl. reflexivity.
Qed.

Lemma port_used_join_g : forall (A : Type) (N1 N2 : Net A) (pr : port_ref),
  port_used A (join_g A N1 N2) pr <-> port_used A N1 pr \/ port_used A N2 pr.
Proof.
  intros A N1 N2 pr. unfold port_used, join_g. simpl.
  split.
  - intros [l [Hin Hle]]. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + left. exists l. split; [exact Hin | exact Hle].
    + right. exists l. split; [exact Hin | exact Hle].
  - intros [[l [Hin Hle]] | [l [Hin Hle]]].
    + exists l. split; [apply in_or_app; left; exact Hin | exact Hle].
    + exists l. split; [apply in_or_app; right; exact Hin | exact Hle].
Qed.

(** Decidable equality on ports and on links. *)
Lemma pr_eq_dec : forall x y : port_ref, {x = y} + {x <> y}.
Proof.
  destruct x as [a p]; destruct y as [b q].
  destruct (Nat.eq_dec a b) as [->|H1]; destruct (Nat.eq_dec p q) as [->|H2].
  - left. reflexivity.
  - right. intro Heq. pose proof (f_equal snd Heq) as Hq. simpl in Hq.
    apply H2. exact Hq.
  - right. intro Heq. pose proof (f_equal fst Heq) as Hp. simpl in Hp.
    apply H1. exact Hp.
  - right. intro Heq. pose proof (f_equal fst Heq) as Hp. simpl in Hp.
    apply H1. exact Hp.
Qed.

Lemma pr_pair_eq_dec : forall x y : port_ref * port_ref, {x = y} + {x <> y}.
Proof.
  destruct x as [x1 x2]; destruct y as [y1 y2].
  destruct (pr_eq_dec x1 y1) as [->|H1]; destruct (pr_eq_dec x2 y2) as [->|H2].
  - left. reflexivity.
  - right. intro Heq. pose proof (f_equal snd Heq) as Hq. simpl in Hq.
    apply H2. exact Hq.
  - right. intro Heq. pose proof (f_equal fst Heq) as Hp. simpl in Hp.
    apply H1. exact Hp.
  - right. intro Heq. pose proof (f_equal fst Heq) as Hp. simpl in Hp.
    apply H1. exact Hp.
Qed.

(** Link validity is preserved by adding a link (agents are unchanged). *)
Lemma idx_link_wf_add_link_g : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx : list port_ref) (l : port_ref * port_ref) (a b p q : nat),
  idx_link_wf A Ar N ctx a b p q -> idx_link_wf A Ar (add_link_g A N l) ctx a b p q.
Proof.
  intros A Ar N ctx l a b p q H. destruct H as [Ha Hb Hpa Hpb].
  apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
  - destruct Ha as [Ha | Ha].
    + left. apply (proj2 (has_agent_add_link_g A N l a)). exact Ha.
    + right. exact Ha.
  - destruct Hb as [Hb | Hb].
    + left. apply (proj2 (has_agent_add_link_g A N l b)). exact Hb.
    + right. exact Hb.
  - intros la Hla. rewrite agent_label_add_link_g in Hla. exact (Hpa la Hla).
  - intros lb Hlb. rewrite agent_label_add_link_g in Hlb. exact (Hpb lb Hlb).
Qed.

(** Link validity is preserved by adding an agent, with the context
    possibly dropping the new agent's ports (now internal). *)
Lemma idx_link_wf_add_agent_g : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx ctx' : list port_ref) (anew : nat) (lbl : A) (a b p q : nat),
  idx_link_wf A Ar N ctx a b p q -> ~ has_agent A N anew ->
  (forall p, In (anew, p) ctx -> p <= Ar lbl) ->
  (forall pr, In pr ctx -> fst pr <> anew -> ~ has_agent A N (fst pr) -> In pr ctx') ->
  idx_link_wf A Ar (add_agent_g A N anew lbl) ctx' a b p q.
Proof.
  intros A Ar N ctx ctx' anew lbl a b p q H Hfresh Hbound Hkeep.
  destruct H as [Ha Hb Hpa Hpb].
  apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
  - destruct Ha as [Ha | Ha].
    + left. exact (has_agent_add_agent_g A N anew a lbl Ha).
    + destruct (Nat.eqb anew a) eqn:E.
      * apply (proj1 (Nat.eqb_eq anew a)) in E. subst a. left.
        exact (has_agent_add_agent_g_self A N anew lbl).
      * destruct (agent_label A N a) as [la0 | ] eqn:Ea.
        -- left. assert (Hha : has_agent A N a).
           { unfold has_agent. rewrite Ea. discriminate. }
           exact (has_agent_add_agent_g A N anew a lbl Hha).
        -- right. apply (Hkeep (a, p) Ha).
           ++ assert (Ha_ne : a <> anew).
              { intro Heq. subst a. rewrite Nat.eqb_refl in E. discriminate. }
              exact Ha_ne.
           ++ change (fst (a, p)) with a. unfold has_agent.
              intro Hc. apply Hc. rewrite Ea. reflexivity.
  - destruct Hb as [Hb | Hb].
    + left. exact (has_agent_add_agent_g A N anew b lbl Hb).
    + destruct (Nat.eqb anew b) eqn:E.
      * apply (proj1 (Nat.eqb_eq anew b)) in E. subst b. left.
        exact (has_agent_add_agent_g_self A N anew lbl).
      * destruct (agent_label A N b) as [lb0 | ] eqn:Eb.
        -- left. assert (Hhb : has_agent A N b).
           { unfold has_agent. rewrite Eb. discriminate. }
           exact (has_agent_add_agent_g A N anew b lbl Hhb).
        -- right. apply (Hkeep (b, q) Hb).
           ++ assert (Hb_ne : b <> anew).
              { intro Heq. subst b. rewrite Nat.eqb_refl in E. discriminate. }
              exact Hb_ne.
           ++ change (fst (b, q)) with b. unfold has_agent.
              intro Hc. apply Hc. rewrite Eb. reflexivity.
  - intros la Hla. destruct (Nat.eqb anew a) eqn:E.
    + apply (proj1 (Nat.eqb_eq anew a)) in E. subst a.
      rewrite agent_label_add_agent_g_self in Hla.
      injection Hla as Heq. subst la.
      destruct Ha as [Ha | Ha].
      * exfalso. apply Hfresh. exact Ha.
      * apply Hbound. exact Ha.
    + rewrite (agent_label_add_agent_g A N anew a lbl E) in Hla.
      exact (Hpa la Hla).
  - intros lb Hlb. destruct (Nat.eqb anew b) eqn:E.
    + apply (proj1 (Nat.eqb_eq anew b)) in E. subst b.
      rewrite agent_label_add_agent_g_self in Hlb.
      injection Hlb as Heq. subst lb.
      destruct Hb as [Hb | Hb].
      * exfalso. apply Hfresh. exact Hb.
      * apply Hbound. exact Hb.
    + rewrite (agent_label_add_agent_g A N anew b lbl E) in Hlb.
      exact (Hpb lb Hlb).
Qed.

(** Adding an agent preserves relative well-formedness. *)
Lemma idx_add_agent_rel_wf : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx ctx' : list port_ref) (a : nat) (lbl : A),
  idx_rel_wf A Ar N ctx -> ~ has_agent A N a ->
  (forall p, In (a, p) ctx -> p <= Ar lbl) ->
  (forall pr, In pr ctx -> fst pr <> a -> ~ has_agent A N (fst pr) -> In pr ctx') ->
  idx_rel_wf A Ar (add_agent_g A N a lbl) ctx'.
Proof.
  intros A Ar N ctx ctx' a lbl Hrel Hfresh Hbound Hkeep.
  destruct Hrel as [Hids Hlinks Hports Hcanon Hends].
  apply (mkIdxRelWf _ _ _ _).
  - simpl. apply NoDup_cons.
    + intro Hin. apply Hfresh. apply (proj2 (has_agent_In _ _ a)). exact Hin.
    + exact Hids.
  - intros a' b' p q Hin.
    change (In ((a', p), (b', q)) (nt_links N)) in Hin.
    exact (idx_link_wf_add_agent_g A Ar N ctx ctx' a lbl a' b' p q
             (Hlinks a' b' p q Hin) Hfresh Hbound Hkeep).
  - exact Hports.
  - exact Hcanon.
  - exact Hends.
Qed.

(** Adding a valid, fresh, canonical link preserves relative
    well-formedness. *)
Lemma idx_add_link_rel_wf : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx : list port_ref) (a b p q : nat),
  idx_rel_wf A Ar N ctx -> idx_link_wf A Ar N ctx a b p q ->
  ~ port_used A N (a, p) -> ~ port_used A N (b, q) ->
  (a, p) <> (b, q) -> ((a, p), (b, q)) = mk_link (a, p) (b, q) ->
  idx_rel_wf A Ar (add_link_g A N ((a, p), (b, q))) ctx.
Proof.
  intros A Ar N ctx a b p q Hrel Hwf Hfree1 Hfree2 Hdiff Hcanon.
  destruct Hrel as [Hids Hlinks Hports Hcanon0 Hends0].
  apply (mkIdxRelWf _ _ _ _).
  - exact Hids.
  - intros a' b' p' q' Hin. simpl in Hin.
    destruct Hin as [Heq | Hin].
    + pose proof (f_equal fst Heq) as Ha. simpl in Ha.
      pose proof (f_equal snd Heq) as Hb. simpl in Hb.
      pose proof (f_equal fst Ha) as Ha1. simpl in Ha1.
      pose proof (f_equal snd Ha) as Hp1. simpl in Hp1.
      pose proof (f_equal fst Hb) as Hb1. simpl in Hb1.
      pose proof (f_equal snd Hb) as Hq1. simpl in Hq1.
      subst a' p' b' q'.
      exact (idx_link_wf_add_link_g A Ar N ctx ((a, p), (b, q)) a b p q Hwf).
    + exact (idx_link_wf_add_link_g A Ar N ctx ((a, p), (b, q)) a' b' p' q'
             (Hlinks a' b' p' q' Hin)).
  - intros pr l1 l2 Hl1 Hl2 Hne Hboth. simpl in Hl1, Hl2.
    destruct Hl1 as [Hl1eq | Hl1in]; destruct Hl2 as [Hl2eq | Hl2in].
    + exfalso. apply Hne. rewrite <- Hl1eq. exact Hl2eq.
    + destruct Hboth as [Hl1end Hl2end]. rewrite <- Hl1eq in Hl1end.
      simpl in Hl1end. destruct Hl1end as [Heq1 | Heq2].
      * exfalso. apply Hfree1. exists l2. split; [exact Hl2in |].
        rewrite <- Heq1 in Hl2end. exact Hl2end.
      * exfalso. apply Hfree2. exists l2. split; [exact Hl2in |].
        rewrite <- Heq2 in Hl2end. exact Hl2end.
    + destruct Hboth as [Hl1end Hl2end]. rewrite <- Hl2eq in Hl2end.
      simpl in Hl2end. destruct Hl2end as [Heq1 | Heq2].
      * exfalso. apply Hfree1. exists l1. split; [exact Hl1in |].
        rewrite <- Heq1 in Hl1end. exact Hl1end.
      * exfalso. apply Hfree2. exists l1. split; [exact Hl1in |].
        rewrite <- Heq2 in Hl1end. exact Hl1end.
    + exact (Hports pr l1 l2 Hl1in Hl2in Hne Hboth).
  - intros l Hl. simpl in Hl. destruct Hl as [Heq | Hin].
    + rewrite <- Heq. simpl. exact Hcanon.
    + exact (Hcanon0 l Hin).
  - intros l Hl. simpl in Hl. destruct Hl as [Heq | Hin].
    + rewrite <- Heq. simpl. intro Heq2. apply Hdiff. exact Heq2.
    + exact (Hends0 l Hin).
Qed.

(** Joining two relatively well-formed fragments, with disjoint agent
    ids and a covering second context, preserves relative
    well-formedness over the first context. *)
Lemma idx_join_rel_wf : forall (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
    (ctx1 ctx2 : list port_ref),
  idx_rel_wf A Ar N1 ctx1 -> idx_rel_wf A Ar N2 ctx2 ->
  (forall a, has_agent A N1 a -> ~ has_agent A N2 a) ->
  (forall pr, In pr ctx1 -> ~ has_agent A N2 (fst pr)) ->
  (forall pr, In pr ctx1 -> ~ has_agent A N1 (fst pr)) ->
  (forall pr, In pr ctx2 ->
     In pr ctx1 \/ (exists la, agent_label A N1 (fst pr) = Some la /\ snd pr <= Ar la)) ->
  (forall a b p q, In ((a, p), (b, q)) (nt_links N2) -> ~ has_agent A N2 a -> In (a, p) ctx2) ->
  (forall a b p q, In ((a, p), (b, q)) (nt_links N2) -> ~ has_agent A N2 b -> In (b, q) ctx2) ->
  (forall pr, port_used A N1 pr -> ~ port_used A N2 pr) ->
  idx_rel_wf A Ar (join_g A N1 N2) ctx1.
Proof.
  intros A Ar N1 N2 ctx1 ctx2 Hrel1 Hrel2 Hdisj Hctx1_not_N2 Hctx1_not_N1 Hcover
         Hctxport2 Hctxport2' Hports.
  destruct Hrel1 as [Hnodup1 Hlinks1 Hinject1 Hcanon1 Hends1].
  destruct Hrel2 as [Hnodup2 Hlinks2 Hinject2 Hcanon2 Hends2].
  apply (mkIdxRelWf _ _ _ _).
  - simpl. rewrite map_app. apply NoDup_app.
    + exact Hnodup1.
    + exact Hnodup2.
    + intros a Ha Hb.
      assert (Hha1 : has_agent A N1 a) by (apply (proj2 (has_agent_In _ _ a)); exact Ha).
      assert (Hha2 : has_agent A N2 a) by (apply (proj2 (has_agent_In _ _ a)); exact Hb).
      exact (Hdisj a Hha1 Hha2).
  - intros a b p q Hin.
    change (In ((a, p), (b, q)) (nt_links N1 ++ nt_links N2)) in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin1 | Hin2].
    + pose proof (Hlinks1 a b p q Hin1) as Hlw.
      apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
      * destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
        -- left. exact (has_agent_join_g_left A N1 N2 a Ha).
        -- right. exact Ha.
      * destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
        -- left. exact (has_agent_join_g_left A N1 N2 b Hb).
        -- right. exact Hb.
      * intros la Hla. destruct (agent_label A N1 a) as [l | ] eqn:Hlab.
        -- assert (Hjoin : agent_label A (join_g A N1 N2) a = Some l).
           { exact (agent_label_join_g_left A N1 N2 a l Hlab). }
           rewrite Hjoin in Hla. injection Hla as Heq. subst l.
           exact (idx_lwf_pa _ _ _ _ _ _ _ _ Hlw la Hlab).
        -- exfalso.
           assert (Hha2 : has_agent A N2 a).
           { unfold has_agent.
             rewrite (agent_label_join_g_right A N1 N2 a Hlab) in Hla.
             rewrite Hla. discriminate. }
           destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
           ++ unfold has_agent in Ha. apply Ha. exact Hlab.
           ++ apply (Hctx1_not_N2 (a, p) Ha). exact Hha2.
      * intros lb Hlb. destruct (agent_label A N1 b) as [l | ] eqn:Hlbb.
        -- assert (Hjoin : agent_label A (join_g A N1 N2) b = Some l).
           { exact (agent_label_join_g_left A N1 N2 b l Hlbb). }
           rewrite Hjoin in Hlb. injection Hlb as Heq. subst l.
           exact (idx_lwf_pb _ _ _ _ _ _ _ _ Hlw lb Hlbb).
        -- exfalso.
           assert (Hhb2 : has_agent A N2 b).
           { unfold has_agent.
             rewrite (agent_label_join_g_right A N1 N2 b Hlbb) in Hlb.
             rewrite Hlb. discriminate. }
           destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
           ++ unfold has_agent in Hb. apply Hb. exact Hlbb.
           ++ apply (Hctx1_not_N2 (b, q) Hb). exact Hhb2.
    + pose proof (Hlinks2 a b p q Hin2) as Hlw.
      apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
      * destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
        -- left. exact (has_agent_join_g_right A N1 N2 a Ha).
        -- destruct (Hcover (a, p) Ha) as [Ha1 | Ha1].
           ++ right. exact Ha1.
           ++ destruct Ha1 as [la [Hla Hle]]. left.
              change (fst (a, p)) with a in Hla.
              unfold has_agent.
              rewrite (agent_label_join_g_left A N1 N2 a la Hla). discriminate.
      * destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
        -- left. exact (has_agent_join_g_right A N1 N2 b Hb).
        -- destruct (Hcover (b, q) Hb) as [Hb1 | Hb1].
           ++ right. exact Hb1.
           ++ destruct Hb1 as [lb [Hlb Hle]]. left.
              change (fst (b, q)) with b in Hlb.
              unfold has_agent.
              rewrite (agent_label_join_g_left A N1 N2 b lb Hlb). discriminate.
      * intros la Hla. destruct (agent_label A N1 a) as [l | ] eqn:Hlab.
        -- assert (Hjoin : agent_label A (join_g A N1 N2) a = Some l).
           { exact (agent_label_join_g_left A N1 N2 a l Hlab). }
           rewrite Hjoin in Hla. injection Hla as Heq. subst l.
           assert (Hna2 : ~ has_agent A N2 a).
           { intro Hh.
             assert (Hha1 : has_agent A N1 a).
             { unfold has_agent. rewrite Hlab. discriminate. }
             exact (Hdisj a Hha1 Hh). }
           assert (Hctx2 : In (a, p) ctx2) by (apply (Hctxport2 a b p q Hin2 Hna2)).
           destruct (Hcover (a, p) Hctx2) as [Ha1 | Ha1].
           ++ exfalso. apply (Hctx1_not_N1 (a, p) Ha1).
               change (fst (a, p)) with a. unfold has_agent.
               rewrite Hlab. discriminate.
           ++ destruct Ha1 as [la' [Hla' Hle]].
               change (fst (a, p)) with a in Hla'. change (snd (a, p)) with p in Hle.
               assert (Heq2 : Some la = Some la') by (rewrite <- Hlab; exact Hla').
              injection Heq2 as Heq3. subst la'. exact Hle.
        -- rewrite (agent_label_join_g_right A N1 N2 a Hlab) in Hla.
           exact (idx_lwf_pa _ _ _ _ _ _ _ _ Hlw la Hla).
      * intros lb Hlb. destruct (agent_label A N1 b) as [l | ] eqn:Hlbb.
        -- assert (Hjoin : agent_label A (join_g A N1 N2) b = Some l).
           { exact (agent_label_join_g_left A N1 N2 b l Hlbb). }
           rewrite Hjoin in Hlb. injection Hlb as Heq. subst l.
           assert (Hnb2 : ~ has_agent A N2 b).
           { intro Hh.
             assert (Hhb1 : has_agent A N1 b).
             { unfold has_agent. rewrite Hlbb. discriminate. }
             exact (Hdisj b Hhb1 Hh). }
           assert (Hctx2 : In (b, q) ctx2) by (apply (Hctxport2' a b p q Hin2 Hnb2)).
           destruct (Hcover (b, q) Hctx2) as [Hb1 | Hb1].
           ++ exfalso. apply (Hctx1_not_N1 (b, q) Hb1).
               change (fst (b, q)) with b. unfold has_agent.
               rewrite Hlbb. discriminate.
           ++ destruct Hb1 as [lb' [Hlb' Hle]].
               change (fst (b, q)) with b in Hlb'. change (snd (b, q)) with q in Hle.
               assert (Heq2 : Some lb = Some lb') by (rewrite <- Hlbb; exact Hlb').
              injection Heq2 as Heq3. subst lb'. exact Hle.
        -- rewrite (agent_label_join_g_right A N1 N2 b Hlbb) in Hlb.
           exact (idx_lwf_pb _ _ _ _ _ _ _ _ Hlw lb Hlb).
  - intros pr l1 l2 Hl1 Hl2 Hne Hboth.
    change (In l1 (nt_links N1 ++ nt_links N2)) in Hl1.
    change (In l2 (nt_links N1 ++ nt_links N2)) in Hl2.
    apply in_app_or in Hl1. apply in_app_or in Hl2.
    destruct Hl1 as [Hl1a | Hl1b]; destruct Hl2 as [Hl2a | Hl2b].
    + exfalso. exact (Hinject1 pr l1 l2 Hl1a Hl2a Hne Hboth).
    + destruct Hboth as [Hl1end Hl2end]. exfalso.
      apply (Hports pr).
      * exists l1. split; [exact Hl1a | exact Hl1end].
      * exists l2. split; [exact Hl2b | exact Hl2end].
    + destruct Hboth as [Hl1end Hl2end]. exfalso.
      apply (Hports pr).
      * exists l2. split; [exact Hl2a | exact Hl2end].
      * exists l1. split; [exact Hl1b | exact Hl1end].
    + exfalso. exact (Hinject2 pr l1 l2 Hl1b Hl2b Hne Hboth).
  - intros l Hl. change (In l (nt_links N1 ++ nt_links N2)) in Hl.
    apply in_app_or in Hl. destruct Hl as [Hl | Hl].
    + exact (Hcanon1 l Hl).
    + exact (Hcanon2 l Hl).
  - intros l Hl. change (In l (nt_links N1 ++ nt_links N2)) in Hl.
    apply in_app_or in Hl. destruct Hl as [Hl | Hl].
    + exact (Hends1 l Hl).
    + exact (Hends2 l Hl).
Qed.

(** With an empty context, relative well-formedness is well-formedness. *)
Lemma idx_rel_wf_nil_well_formed : forall (A : Type) (Ar : A -> nat) (N : Net A),
  idx_rel_wf A Ar N nil -> well_formed A Ar N.
Proof.
  intros A Ar N H. destruct H as [Hids Hlinks Hports Hcanon Hends].
  apply (mkWellFormed _ _ _).
  - exact Hids.
  - intros a b p q Hin.
    pose proof (Hlinks a b p q Hin) as Hlw.
    destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
    + destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
      * split; [exact Ha | split; [exact Hb |]].
        intros la lb Hla Hlb. split.
        -- exact (idx_lwf_pa _ _ _ _ _ _ _ _ Hlw la Hla).
        -- exact (idx_lwf_pb _ _ _ _ _ _ _ _ Hlw lb Hlb).
      * simpl in Hb. contradiction.
    + simpl in Ha. contradiction.
  - exact Hports.
  - exact Hcanon.
  - exact Hends.
Qed.

Definition idx_port_used_at_most_once (A : Type) (N : Net A) (pr : port_ref) : Prop :=
  forall l1 l2, In l1 (nt_links N) -> In l2 (nt_links N) ->
    link_end l1 pr -> link_end l2 pr -> l1 = l2.

Lemma idx_rel_wf_ports_puamo : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx : list port_ref) (pr : port_ref),
  idx_rel_wf A Ar N ctx -> idx_port_used_at_most_once A N pr.
Proof.
  intros A Ar N ctx pr H l1 l2 Hl1 Hl2 He1 He2.
  destruct (pr_pair_eq_dec l1 l2) as [Heq | Hne].
  - exact Heq.
  - exfalso. apply (idx_rwf_ports _ _ _ _ H pr l1 l2 Hl1 Hl2 Hne).
    split; [exact He1 | exact He2].
Qed.

(**************************************************************************)
(** ** Preservation of [idx_net_ok] *)

Lemma idx_net_ok_out_fst_lt : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx rem : list port_ref) (out : port_ref) (k k' : nat),
  idx_net_ok A Ar N ctx rem out k k' ->
  (forall pr, In pr ctx -> fst pr < k) -> fst out < k'.
Proof.
  intros A Ar N ctx rem out k k' Hok Hfresh.
  destruct (nok_out_valid _ _ _ _ _ _ _ _ Hok) as [[Hh | Hin] _].
  - pose proof (nok_ids _ _ _ _ _ _ _ _ Hok (fst out) Hh) as Hr. lia.
  - specialize (Hfresh out Hin). pose proof (nok_kle _ _ _ _ _ _ _ _ Hok) as Hkle. lia.
Qed.

Lemma idx_net_ok_change_out : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx rem : list port_ref) (out out' : port_ref) (k k' : nat),
  idx_net_ok A Ar N ctx rem out k k' -> ~ port_used A N out' ->
  ((has_agent A N (fst out') \/ In out' ctx) /\
   (forall la, agent_label A N (fst out') = Some la -> snd out' <= Ar la)) ->
  ~ In out' rem ->
  idx_net_ok A Ar N ctx rem out' k k'.
Proof.
  intros A Ar N ctx rem out out' k k' Hok Hfree Hvalid Hnotin.
  destruct Hok as [Hrel _ Hids Hkle Hctxp Hctxp' _ Hremfree Hremfresh Hremnodup Houtnotin].
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - exact Hrel.
  - exact Hfree.
  - exact Hids.
  - exact Hkle.
  - exact Hctxp.
  - exact Hctxp'.
  - exact Hvalid.
  - exact Hremfree.
  - exact Hremfresh.
  - exact Hremnodup.
  - exact Hnotin.
Qed.

(** Adding an agent preserves [idx_net_ok], generalising over the new
    context [ctx'], the new remaining context [rem'] and the new id
    range [k_new, k'_new). *)
Lemma idx_net_ok_add_agent_gen : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx ctx' rem rem' : list port_ref) (out out' : port_ref) (k k' anew : nat)
    (lbl : A) (k_new k'_new : nat),
  idx_net_ok A Ar N ctx rem out k k' -> ~ has_agent A N anew ->
  (forall p, In (anew, p) ctx -> p <= Ar lbl) ->
  (forall pr, In pr ctx -> fst pr <> anew -> ~ has_agent A N (fst pr) -> In pr ctx') ->
  ~ port_used A N out' ->
  ((has_agent A (add_agent_g A N anew lbl) (fst out') \/ In out' ctx') /\
   (forall la, agent_label A (add_agent_g A N anew lbl) (fst out') = Some la ->
     snd out' <= Ar la)) ->
  (forall pr, In pr rem' -> ~ port_used A N pr) ->
  (forall pr, In pr rem' -> fst pr < k'_new) ->
  NoDup rem' -> ~ In out' rem' ->
  k_new <= anew /\ anew < k'_new ->
  (forall a, k <= a < k' -> k_new <= a < k'_new) ->
  k_new <= k'_new -> k' <= k'_new ->
  idx_net_ok A Ar (add_agent_g A N anew lbl) ctx' rem' out' k_new k'_new.
Proof.
  intros A Ar N ctx ctx' rem rem' out out' k k' anew lbl k_new k'_new
         Hok Hfresh Hbound Hkeep Hout_free Hout_valid'
         Hrem_free' Hrem_fresh' Hrem_nodup Hout_notin
         Hbounds Hrange Hkle Hk'k'.
  destruct Hok as [Hrel Hnpu Hids Hkle0 Hctxp Hctxp' Houtv Hremfree Hremfresh _ Houtnotin].
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - exact (idx_add_agent_rel_wf A Ar N ctx ctx' anew lbl Hrel Hfresh Hbound Hkeep).
  - intro Hpu. apply Hout_free.
    exact (proj1 (port_used_add_agent_g A N anew lbl out') Hpu).
  - intros a' Ha'. destruct (Nat.eqb a' anew) eqn:E.
    + apply (proj1 (Nat.eqb_eq a' anew)) in E. subst a'.
      destruct Hbounds as [H1 H2]. split; [exact H1 | exact H2].
    + assert (E' : Nat.eqb anew a' = false).
      { rewrite Nat.eqb_sym. exact E. }
      assert (Hha : has_agent A N a').
      { unfold has_agent in Ha'.
        rewrite (agent_label_add_agent_g A N anew a' lbl E') in Ha'. exact Ha'. }
      exact (Hrange a' (Hids a' Hha)).
  - exact Hkle.
  - intros a' b' p q Hin Hna'.
    change (In ((a', p), (b', q)) (nt_links N)) in Hin.
    assert (Hna : ~ has_agent A N a').
    { intro Hh. apply Hna'. exact (has_agent_add_agent_g A N anew a' lbl Hh). }
    assert (Ha_ne : a' <> anew).
    { intro Heq. subst a'. apply Hna'. exact (has_agent_add_agent_g_self A N anew lbl). }
    apply (Hkeep (a', p)).
    + exact (Hctxp a' b' p q Hin Hna).
    + exact Ha_ne.
    + change (fst (a', p)) with a'. exact Hna.
  - intros a' b' p q Hin Hnb'.
    change (In ((a', p), (b', q)) (nt_links N)) in Hin.
    assert (Hnb : ~ has_agent A N b').
    { intro Hh. apply Hnb'. exact (has_agent_add_agent_g A N anew b' lbl Hh). }
    assert (Hb_ne : b' <> anew).
    { intro Heq. subst b'. apply Hnb'. exact (has_agent_add_agent_g_self A N anew lbl). }
    apply (Hkeep (b', q)).
    + exact (Hctxp' a' b' p q Hin Hnb).
    + exact Hb_ne.
    + change (fst (b', q)) with b'. exact Hnb.
  - exact Hout_valid'.
  - intros pr Hpr Hpu. apply (Hrem_free' pr Hpr).
    exact (proj1 (port_used_add_agent_g A N anew lbl pr) Hpu).
  - intros pr Hpr. exact (Hrem_fresh' pr Hpr).
  - exact Hrem_nodup.
  - exact Hout_notin.
Qed.

Lemma idx_add_agent_net_ok_below : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx ctx' rem rem' : list port_ref) (out : port_ref) (k k' anew : nat)
    (lbl : A),
  idx_net_ok A Ar N ctx rem out k k' -> ~ has_agent A N anew ->
  (forall p, In (anew, p) ctx -> p <= Ar lbl) ->
  (forall pr, In pr ctx' -> In pr ctx) ->
  (forall pr, In pr ctx -> fst pr <> anew -> ~ has_agent A N (fst pr) -> In pr ctx') ->
  (fst out = anew -> snd out <= Ar lbl) ->
  (forall pr, In pr rem' -> In pr rem) -> NoDup rem' -> ~ In out rem' ->
  anew < k -> k <= k' ->
  idx_net_ok A Ar (add_agent_g A N anew lbl) ctx' rem' out anew k'.
Proof.
  intros A Ar N ctx ctx' rem rem' out k k' anew lbl
         Hok Hfresh Hbound Hsub Hkeep Hout_new Hrem_sub Hrem_nodup Hout_notin Hbelow Hkle.
  assert (Hout_free : ~ port_used A N out).
  { exact (nok_npu _ _ _ _ _ _ _ _ Hok). }
  assert (Hout_valid' :
    (has_agent A (add_agent_g A N anew lbl) (fst out) \/ In out ctx') /\
    (forall la, agent_label A (add_agent_g A N anew lbl) (fst out) = Some la ->
      snd out <= Ar la)).
  { destruct (nok_out_valid _ _ _ _ _ _ _ _ Hok) as [Hdisj Hbound0]. split.
    - destruct Hdisj as [Hh | Hin].
      + left. exact (has_agent_add_agent_g A N anew (fst out) lbl Hh).
      + destruct (Nat.eqb anew (fst out)) eqn:E.
        * apply (proj1 (Nat.eqb_eq anew (fst out))) in E. subst anew. left.
          exact (has_agent_add_agent_g_self A N (fst out) lbl).
        * destruct (agent_label A N (fst out)) as [la0 | ] eqn:Ea.
          -- left. assert (Hha : has_agent A N (fst out)).
             { unfold has_agent. rewrite Ea. discriminate. }
             exact (has_agent_add_agent_g A N anew (fst out) lbl Hha).
          -- right. apply (Hkeep out Hin).
             ++ assert (Hne : fst out <> anew).
                { intro Heq. subst anew. rewrite Nat.eqb_refl in E. discriminate. }
                exact Hne.
             ++ unfold has_agent. intro Hc. apply Hc. rewrite Ea. reflexivity.
    - intros la Hla. destruct (Nat.eqb anew (fst out)) eqn:E.
      + apply (proj1 (Nat.eqb_eq anew (fst out))) in E. subst anew.
        rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. apply Hout_new. reflexivity.
      + rewrite (agent_label_add_agent_g A N anew (fst out) lbl E) in Hla.
        exact (Hbound0 la Hla). }
  assert (Hrem_free' : forall pr, In pr rem' -> ~ port_used A N pr).
  { intros pr Hpr Hpu. exact (nok_rem_free _ _ _ _ _ _ _ _ Hok pr (Hrem_sub pr Hpr) Hpu). }
  assert (Hrem_fresh' : forall pr, In pr rem' -> fst pr < k').
  { intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hok pr (Hrem_sub pr Hpr)) as Hf. lia. }
  apply (idx_net_ok_add_agent_gen A Ar N ctx ctx' rem rem' out out k k' anew lbl anew k');
    try assumption.
  - split; lia.
  - intros a Ha. lia.
  - lia.
  - lia.
Qed.

Lemma idx_add_agent_net_ok_above : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx ctx' rem rem' : list port_ref) (out : port_ref) (k k' anew : nat)
    (lbl : A),
  idx_net_ok A Ar N ctx rem out k k' -> ~ has_agent A N anew ->
  (forall p, In (anew, p) ctx -> p <= Ar lbl) ->
  (forall pr, In pr ctx' -> In pr ctx) ->
  (forall pr, In pr ctx -> fst pr <> anew -> ~ has_agent A N (fst pr) -> In pr ctx') ->
  (fst out = anew -> snd out <= Ar lbl) ->
  (forall pr, In pr rem' -> In pr rem) -> NoDup rem' -> ~ In out rem' ->
  k' <= anew -> k <= k' ->
  idx_net_ok A Ar (add_agent_g A N anew lbl) ctx' rem' out k (S anew).
Proof.
  intros A Ar N ctx ctx' rem rem' out k k' anew lbl
         Hok Hfresh Hbound Hsub Hkeep Hout_new Hrem_sub Hrem_nodup Hout_notin Habove Hkle.
  assert (Hout_free : ~ port_used A N out).
  { exact (nok_npu _ _ _ _ _ _ _ _ Hok). }
  assert (Hout_valid' :
    (has_agent A (add_agent_g A N anew lbl) (fst out) \/ In out ctx') /\
    (forall la, agent_label A (add_agent_g A N anew lbl) (fst out) = Some la ->
      snd out <= Ar la)).
  { destruct (nok_out_valid _ _ _ _ _ _ _ _ Hok) as [Hdisj Hbound0]. split.
    - destruct Hdisj as [Hh | Hin].
      + left. exact (has_agent_add_agent_g A N anew (fst out) lbl Hh).
      + destruct (Nat.eqb anew (fst out)) eqn:E.
        * apply (proj1 (Nat.eqb_eq anew (fst out))) in E. subst anew. left.
          exact (has_agent_add_agent_g_self A N (fst out) lbl).
        * destruct (agent_label A N (fst out)) as [la0 | ] eqn:Ea.
          -- left. assert (Hha : has_agent A N (fst out)).
             { unfold has_agent. rewrite Ea. discriminate. }
             exact (has_agent_add_agent_g A N anew (fst out) lbl Hha).
          -- right. apply (Hkeep out Hin).
             ++ assert (Hne : fst out <> anew).
                { intro Heq. subst anew. rewrite Nat.eqb_refl in E. discriminate. }
                exact Hne.
             ++ unfold has_agent. intro Hc. apply Hc. rewrite Ea. reflexivity.
    - intros la Hla. destruct (Nat.eqb anew (fst out)) eqn:E.
      + apply (proj1 (Nat.eqb_eq anew (fst out))) in E. subst anew.
        rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. apply Hout_new. reflexivity.
      + rewrite (agent_label_add_agent_g A N anew (fst out) lbl E) in Hla.
        exact (Hbound0 la Hla). }
  assert (Hrem_free' : forall pr, In pr rem' -> ~ port_used A N pr).
  { intros pr Hpr Hpu. exact (nok_rem_free _ _ _ _ _ _ _ _ Hok pr (Hrem_sub pr Hpr) Hpu). }
  assert (Hrem_fresh' : forall pr, In pr rem' -> fst pr < S anew).
  { intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hok pr (Hrem_sub pr Hpr)) as Hf. lia. }
  apply (idx_net_ok_add_agent_gen A Ar N ctx ctx' rem rem' out out k k' anew lbl k (S anew));
    try assumption.
  - split; lia.
  - intros a Ha. lia.
  - lia.
  - lia.
Qed.

(** Adding a link preserves [idx_net_ok], with a possibly new output
    port (the new link may consume the old output). *)
Lemma idx_add_link_net_ok : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx rem : list port_ref) (out out' : port_ref) (k k' a b p q : nat),
  idx_net_ok A Ar N ctx rem out k k' -> idx_link_wf A Ar N ctx a b p q ->
  ~ port_used A N (a, p) -> ~ port_used A N (b, q) ->
  (a, p) <> (b, q) -> ((a, p), (b, q)) = mk_link (a, p) (b, q) ->
  (forall pr, In pr rem -> ~ link_end ((a, p), (b, q)) pr) ->
  ~ port_used A (add_link_g A N ((a, p), (b, q))) out' ->
  ((has_agent A (add_link_g A N ((a, p), (b, q))) (fst out') \/ In out' ctx) /\
   (forall la, agent_label A (add_link_g A N ((a, p), (b, q))) (fst out') = Some la ->
     snd out' <= Ar la)) ->
  ~ In out' rem ->
  idx_net_ok A Ar (add_link_g A N ((a, p), (b, q))) ctx rem out' k k'.
Proof.
  intros A Ar N ctx rem out out' k k' a b p q
         Hok Hwf Hfree1 Hfree2 Hdiff Hcanon Hrem_not_end Hout_free Hout_valid Hout_notin.
  destruct Hok as [Hrel Hnpu Hids Hkle Hctxp Hctxp' Houtv Hremfree Hremfresh Hremnodup Houtnotin].
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - exact (idx_add_link_rel_wf A Ar N ctx a b p q Hrel Hwf Hfree1 Hfree2 Hdiff Hcanon).
  - exact Hout_free.
  - intros a' Ha'. apply Hids.
    apply (proj1 (has_agent_add_link_g A N ((a, p), (b, q)) a')). exact Ha'.
  - exact Hkle.
  - intros a' b' p' q' Hin Hna'.
    simpl in Hin. destruct Hin as [Heq | Hin].
    + pose proof (f_equal fst Heq) as Ha. simpl in Ha.
      pose proof (f_equal snd Heq) as Hb. simpl in Hb.
      pose proof (f_equal fst Ha) as Ha1. simpl in Ha1.
      pose proof (f_equal snd Ha) as Hp1. simpl in Hp1.
      pose proof (f_equal fst Hb) as Hb1. simpl in Hb1.
      pose proof (f_equal snd Hb) as Hq1. simpl in Hq1.
      subst a' p' b' q'.
      destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hwf) as [Hh | Hin2].
      * exfalso. apply Hna'. apply (proj2 (has_agent_add_link_g A N ((a, p), (b, q)) a)).
        exact Hh.
      * exact Hin2.
    + exact (Hctxp a' b' p' q' Hin
             (fun Hh => Hna' (proj2 (has_agent_add_link_g A N ((a, p), (b, q)) a') Hh))).
  - intros a' b' p' q' Hin Hnb'.
    simpl in Hin. destruct Hin as [Heq | Hin].
    + pose proof (f_equal fst Heq) as Ha. simpl in Ha.
      pose proof (f_equal snd Heq) as Hb. simpl in Hb.
      pose proof (f_equal fst Ha) as Ha1. simpl in Ha1.
      pose proof (f_equal snd Ha) as Hp1. simpl in Hp1.
      pose proof (f_equal fst Hb) as Hb1. simpl in Hb1.
      pose proof (f_equal snd Hb) as Hq1. simpl in Hq1.
      subst a' p' b' q'.
      destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hwf) as [Hh | Hin2].
      * exfalso. apply Hnb'. apply (proj2 (has_agent_add_link_g A N ((a, p), (b, q)) b)).
        exact Hh.
      * exact Hin2.
    + exact (Hctxp' a' b' p' q' Hin
             (fun Hh => Hnb' (proj2 (has_agent_add_link_g A N ((a, p), (b, q)) b') Hh))).
  - exact Hout_valid.
  - intros pr Hpr Hpu. apply (Hremfree pr Hpr).
    destruct (proj1 (port_used_add_link_g A N ((a, p), (b, q)) pr) Hpu) as [Hle | Hpu0].
    + exfalso. apply (Hrem_not_end pr Hpr). exact Hle.
    + exact Hpu0.
  - exact Hremfresh.
  - exact Hremnodup.
  - exact Hout_notin.
Qed.

(** Joining two [idx_net_ok] fragments with contiguous id ranges
    preserves [idx_net_ok] over the first context and the second
    remaining context, with the first output. *)
Lemma idx_join_net_ok : forall (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
    (ctx1 ctx2 rem1 rem2 : list port_ref) (out1 out2 : port_ref)
    (k k' k'' : nat),
  idx_net_ok A Ar N1 ctx1 rem1 out1 k k' ->
  idx_net_ok A Ar N2 ctx2 rem2 out2 k' k'' ->
  k <= k' ->
  (forall pr, In pr ctx1 -> fst pr < k) ->
  (forall pr, In pr ctx2 ->
     In pr ctx1 \/ (exists la, agent_label A N1 (fst pr) = Some la /\ snd pr <= Ar la)) ->
  (forall pr, port_used A N1 pr -> ~ port_used A N2 pr) ->
  (forall pr, In pr rem2 -> ~ port_used A N1 pr) ->
  ~ port_used A N2 out1 ->
  ~ In out1 rem2 ->
  idx_net_ok A Ar (join_g A N1 N2) ctx1 rem2 out1 k k''.
Proof.
  intros A Ar N1 N2 ctx1 ctx2 rem1 rem2 out1 out2 k k' k''
         H1 H2 Hkk Hfresh1 Hcover Hports Hrem1_free Hnpu2 Hout_notin.
  assert (Hlt : fst out1 < k').
  { exact (idx_net_ok_out_fst_lt A Ar N1 ctx1 rem1 out1 k k' H1 Hfresh1). }
  destruct H1 as [Hrel1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1' Houtv1 Hremfree1 Hremfresh1 Hremnodup1 Houtnotin1].
  destruct H2 as [Hrel2 Hnpu2' Hids2 Hkle2 Hctxp2 Hctxp2' Houtv2 Hremfree2 Hremfresh2 Hremnodup2 Houtnotin2].
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - assert (Hdisj : forall a, has_agent A N1 a -> ~ has_agent A N2 a).
    { intros a Hha1 Hha2. pose proof (Hids1 a Hha1) as Hr1.
      pose proof (Hids2 a Hha2) as Hr2. lia. }
    assert (Hnot2 : forall pr, In pr ctx1 -> ~ has_agent A N2 (fst pr)).
    { intros pr Hin Hh. pose proof (Hfresh1 pr Hin) as Hf.
      pose proof (Hids2 (fst pr) Hh) as Hr. lia. }
    assert (Hnot1 : forall pr, In pr ctx1 -> ~ has_agent A N1 (fst pr)).
    { intros pr Hin Hh. pose proof (Hfresh1 pr Hin) as Hf.
      pose proof (Hids1 (fst pr) Hh) as Hr. lia. }
    exact (idx_join_rel_wf A Ar N1 N2 ctx1 ctx2 Hrel1 Hrel2 Hdisj Hnot2 Hnot1
             Hcover Hctxp2 Hctxp2' Hports).
  - intro Hpu. apply (proj1 (port_used_join_g A N1 N2 out1)) in Hpu.
    destruct Hpu as [Hpu | Hpu].
    + exact (Hnpu1 Hpu).
    + exact (Hnpu2 Hpu).
  - intros a' Ha'. apply (proj1 (has_agent_In _ _ a')) in Ha'.
    change (In a' (map fst (nt_agents N1 ++ nt_agents N2))) in Ha'.
    rewrite map_app in Ha'. apply in_app_or in Ha'.
    destruct Ha' as [Ha' | Ha'].
    + assert (Hha : has_agent A N1 a') by (apply (proj2 (has_agent_In _ _ a')); exact Ha').
      pose proof (Hids1 a' Hha) as Hr. lia.
    + assert (Hha : has_agent A N2 a') by (apply (proj2 (has_agent_In _ _ a')); exact Ha').
      pose proof (Hids2 a' Hha) as Hr. lia.
  - lia.
  - intros a b p q Hin Hna'.
    change (In ((a, p), (b, q)) (nt_links N1 ++ nt_links N2)) in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (Hna : ~ has_agent A N1 a).
      { intro Hh. apply Hna'. exact (has_agent_join_g_left A N1 N2 a Hh). }
      exact (Hctxp1 a b p q Hin Hna).
    + assert (Hna2 : ~ has_agent A N2 a).
      { intro Hh. apply Hna'. exact (has_agent_join_g_right A N1 N2 a Hh). }
      assert (Hna1 : ~ has_agent A N1 a).
      { intro Hh. apply Hna'. exact (has_agent_join_g_left A N1 N2 a Hh). }
      assert (Hin2 : In (a, p) ctx2) by (exact (Hctxp2 a b p q Hin Hna2)).
      destruct (Hcover (a, p) Hin2) as [Hc | Hc].
      * exact Hc.
      * destruct Hc as [la [Hla Hle]].
        change (fst (a, p)) with a in Hla.
        exfalso. apply Hna1. unfold has_agent. rewrite Hla. discriminate.
  - intros a b p q Hin Hnb'.
    change (In ((a, p), (b, q)) (nt_links N1 ++ nt_links N2)) in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (Hnb : ~ has_agent A N1 b).
      { intro Hh. apply Hnb'. exact (has_agent_join_g_left A N1 N2 b Hh). }
      exact (Hctxp1' a b p q Hin Hnb).
    + assert (Hnb2 : ~ has_agent A N2 b).
      { intro Hh. apply Hnb'. exact (has_agent_join_g_right A N1 N2 b Hh). }
      assert (Hnb1 : ~ has_agent A N1 b).
      { intro Hh. apply Hnb'. exact (has_agent_join_g_left A N1 N2 b Hh). }
      assert (Hin2 : In (b, q) ctx2) by (exact (Hctxp2' a b p q Hin Hnb2)).
      destruct (Hcover (b, q) Hin2) as [Hc | Hc].
      * exact Hc.
      * destruct Hc as [lb [Hlb Hle]].
        change (fst (b, q)) with b in Hlb.
        exfalso. apply Hnb1. unfold has_agent. rewrite Hlb. discriminate.
  - destruct Houtv1 as [Hdisj Hbound]. split.
    + destruct Hdisj as [Hh | Hin].
      * left. exact (has_agent_join_g_left A N1 N2 (fst out1) Hh).
      * right. exact Hin.
    + intros la Hla. destruct (agent_label A N1 (fst out1)) as [lb | ] eqn:Hlab.
      * assert (Hjoin : agent_label A (join_g A N1 N2) (fst out1) = Some lb).
        { exact (agent_label_join_g_left A N1 N2 (fst out1) lb Hlab). }
        rewrite Hjoin in Hla. injection Hla as Heq. subst lb.
        exact (Hbound la eq_refl).
      * exfalso.
        rewrite (agent_label_join_g_right A N1 N2 (fst out1) Hlab) in Hla.
        assert (Hh2 : has_agent A N2 (fst out1)).
        { unfold has_agent. rewrite Hla. discriminate. }
        pose proof (Hids2 (fst out1) Hh2) as Hr. lia.
  - intros pr Hpr Hpu. apply (proj1 (port_used_join_g A N1 N2 pr)) in Hpu.
    destruct Hpu as [Hpu | Hpu].
    + exact (Hrem1_free pr Hpr Hpu).
    + exact (Hremfree2 pr Hpr Hpu).
  - exact Hremfresh2.
  - exact Hremnodup2.
  - exact Hout_notin.
Qed.

(** The output of a fragment is free in a later fragment whose context
    is the first fragment's remaining context. *)
Lemma idx_net_ok_out_free_in_other : forall (A : Type) (Ar : A -> nat)
    (N1 N2 : Net A) (ctx1 ctx2 rem1 rem2 : list port_ref) (out1 out2 : port_ref)
    (k k' k'' : nat),
  idx_net_ok A Ar N1 ctx1 rem1 out1 k k' ->
  idx_net_ok A Ar N2 ctx2 rem2 out2 k' k'' ->
  ctx2 = rem1 ->
  (forall pr, In pr ctx1 -> fst pr < k) ->
  ~ port_used A N2 out1.
Proof.
  intros A Ar N1 N2 ctx1 ctx2 rem1 rem2 out1 out2 k k' k''
         H1 H2 Hctx_eq Hfresh1 [l [Hl Hlend]].
  destruct l as [[a p] [b q]]; simpl in Hlend.
  destruct Hlend as [Heq1 | Heq2].
  - assert (Hna2 : ~ has_agent A N2 a).
    { intro Hh. pose proof (nok_ids _ _ _ _ _ _ _ _ H2 a Hh) as Hr.
      assert (Hlt : fst out1 < k').
      { apply (idx_net_ok_out_fst_lt A Ar N1 ctx1 rem1 out1 k k'); [exact H1 | exact Hfresh1]. }
      change (fst (a, p)) with a in Heq1.
      assert (Ha_out : a = fst out1) by (change (fst (a, p)) with a; exact (f_equal fst Heq1)).
      lia. }
    assert (Hin2 : In (a, p) ctx2) by (exact (nok_ctxport _ _ _ _ _ _ _ _ H2 a b p q Hl Hna2)).
    change (fst (a, p, (b, q))) with (a, p) in Heq1.
    rewrite Heq1 in Hin2. rewrite Hctx_eq in Hin2.
    exact (nok_out_notin_rem _ _ _ _ _ _ _ _ H1 Hin2).
  - assert (Hnb2 : ~ has_agent A N2 b).
    { intro Hh. pose proof (nok_ids _ _ _ _ _ _ _ _ H2 b Hh) as Hr.
      assert (Hlt : fst out1 < k').
      { apply (idx_net_ok_out_fst_lt A Ar N1 ctx1 rem1 out1 k k'); [exact H1 | exact Hfresh1]. }
      change (fst (b, q)) with b in Heq2.
      assert (Hb_out : b = fst out1) by (change (fst (b, q)) with b; exact (f_equal fst Heq2)).
      lia. }
    assert (Hin2 : In (b, q) ctx2) by (exact (nok_ctxport' _ _ _ _ _ _ _ _ H2 a b p q Hl Hnb2)).
    change (snd (a, p, (b, q))) with (b, q) in Heq2.
    rewrite Heq2 in Hin2. rewrite Hctx_eq in Hin2.
    exact (nok_out_notin_rem _ _ _ _ _ _ _ _ H1 Hin2).
Qed.

(** Ports at or above the counter bound are free in a fragment. *)
Lemma idx_net_ok_port_free_ge_k' : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx rem : list port_ref) (out : port_ref) (k k' : nat) (pr : port_ref),
  idx_net_ok A Ar N ctx rem out k k' ->
  (forall pr, In pr ctx -> fst pr < k) ->
  k' <= fst pr -> ~ port_used A N pr.
Proof.
  intros A Ar N ctx rem out k k' pr Hok Hfresh Hge [l [Hl Hlend]].
  destruct l as [[a p] [b q]]; simpl in Hlend.
  destruct Hlend as [Heq1 | Heq2].
  - pose proof (idx_rwf_links _ _ _ _ (nok_rel _ _ _ _ _ _ _ _ Hok) a b p q Hl) as Hlw.
    change (fst (a, p)) with a in Heq1.
    assert (Ha : a = fst pr) by (exact (f_equal fst Heq1)).
    destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Hh | Hin].
    + pose proof (nok_ids _ _ _ _ _ _ _ _ Hok a Hh) as Hr. lia.
    + pose proof (Hfresh (a, p) Hin) as Hf. change (fst (a, p)) with a in Hf.
      pose proof (nok_kle _ _ _ _ _ _ _ _ Hok) as Hkle. lia.
  - pose proof (idx_rwf_links _ _ _ _ (nok_rel _ _ _ _ _ _ _ _ Hok) a b p q Hl) as Hlw.
    change (fst (b, q)) with b in Heq2.
    assert (Hb : b = fst pr) by (exact (f_equal fst Heq2)).
    destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hh | Hin].
    + pose proof (nok_ids _ _ _ _ _ _ _ _ Hok b Hh) as Hr. lia.
    + pose proof (Hfresh (b, q) Hin) as Hf. change (fst (b, q)) with b in Hf.
      pose proof (nok_kle _ _ _ _ _ _ _ _ Hok) as Hkle. lia.
Qed.

(** Joining two [idx_net_ok] fragments with contiguous id ranges,
    keeping both contexts: the result context is [ctx1 ++ ctx2] and
    the remaining context is [ctx1 ++ ctx2 ++ rem2], with the first
    output.  This is the join shape needed for replicator trees,
    whose two children both contribute dangling ports. *)
Lemma idx_join_net_ok_app : forall (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
    (ctx1 ctx2 rem1 rem2 : list port_ref) (out1 out2 : port_ref)
    (k k' k'' : nat),
  idx_net_ok A Ar N1 ctx1 rem1 out1 k k' ->
  idx_net_ok A Ar N2 ctx2 rem2 out2 k' k'' ->
  k <= k' -> ~ has_agent A N2 (fst out1) ->
  (forall pr, In pr ctx1 -> fst pr < k') ->
  (forall pr, In pr ctx2 -> fst pr < k'') ->
  (forall pr, In pr ctx1 -> ~ port_used A N1 pr) ->
  (forall pr, In pr ctx1 -> ~ port_used A N2 pr) ->
  (forall pr, In pr ctx2 -> ~ port_used A N1 pr) ->
  (forall pr, In pr ctx2 -> ~ port_used A N2 pr) ->
  (forall pr, port_used A N1 pr -> ~ port_used A N2 pr) ->
  (forall pr, In pr rem2 -> ~ port_used A N1 pr) ->
  (forall pr, In pr ctx2 -> ~ has_agent A N1 (fst pr)) ->
  NoDup ctx1 -> NoDup ctx2 -> NoDup rem2 ->
  (forall pr, In pr ctx1 -> ~ In pr (ctx2 ++ rem2)) ->
  (forall pr, In pr ctx2 -> ~ In pr rem2) ->
  ~ port_used A N2 out1 ->
  ~ In out1 (ctx1 ++ ctx2 ++ rem2) ->
  idx_net_ok A Ar (join_g A N1 N2) (ctx1 ++ ctx2) (ctx1 ++ ctx2 ++ rem2)
             out1 k k''.
Proof.
  intros A Ar N1 N2 ctx1 ctx2 rem1 rem2 out1 out2 k k' k''
         H1 H2 Hkk Hout1_not_N2 Hfresh1 Hfresh2 Hctx1_free1 Hctx1_free2 Hctx2_free1
         Hctx2_free2 Hports Hrem2_free1 Hctx2_not_N1 Hnd1 Hnd2 Hndrem
         Hdisj1 Hdisj2 Hnpu2 Hout_notin.
  destruct H1 as [Hrel1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1' Houtv1 Hremfree1 Hremfresh1 Hremnodup1 Houtnotin1].
  destruct H2 as [Hrel2 Hnpu2' Hids2 Hkle2 Hctxp2 Hctxp2' Houtv2 Hremfree2 Hremfresh2 Hremnodup2 Houtnotin2].
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - destruct Hrel1 as [Hnodup1 Hlinks1 Hinject1 Hcanon1 Hends1].
    destruct Hrel2 as [Hnodup2 Hlinks2 Hinject2 Hcanon2 Hends2].
    apply (mkIdxRelWf _ _ _ _).
    + simpl. rewrite map_app. apply NoDup_app.
      * exact Hnodup1.
      * exact Hnodup2.
      * intros a Ha Hb.
        assert (Hha1 : has_agent A N1 a)
          by (apply (proj2 (has_agent_In _ _ a)); exact Ha).
        assert (Hha2 : has_agent A N2 a)
          by (apply (proj2 (has_agent_In _ _ a)); exact Hb).
        pose proof (Hids1 a Hha1) as Hr1. pose proof (Hids2 a Hha2) as Hr2. lia.
    + intros a b p q Hin.
      change (In ((a, p), (b, q)) (nt_links N1 ++ nt_links N2)) in Hin.
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * pose proof (Hlinks1 a b p q Hin) as Hlw.
        apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
        -- destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
           ++ left. exact (has_agent_join_g_left A N1 N2 a Ha).
           ++ right. apply in_or_app. left. exact Ha.
        -- destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
           ++ left. exact (has_agent_join_g_left A N1 N2 b Hb).
           ++ right. apply in_or_app. left. exact Hb.
        -- intros la Hla. destruct (agent_label A N1 a) as [lb | ] eqn:Hlab.
           ++ assert (Hjoin : agent_label A (join_g A N1 N2) a = Some lb).
              { exact (agent_label_join_g_left A N1 N2 a lb Hlab). }
              rewrite Hjoin in Hla. injection Hla as Heq. subst lb.
              exact (idx_lwf_pa _ _ _ _ _ _ _ _ Hlw la Hlab).
           ++ exfalso.
              assert (Hha2 : has_agent A N2 a).
              { unfold has_agent.
                rewrite (agent_label_join_g_right A N1 N2 a Hlab) in Hla.
                rewrite Hla. discriminate. }
              pose proof (Hids2 a Hha2) as Hr.
              destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
              ** unfold has_agent in Ha. apply Ha. exact Hlab.
              ** pose proof (Hfresh1 (a, p) Ha) as Hf. change (fst (a, p)) with a in Hf. lia.
        -- intros lb Hlb. destruct (agent_label A N1 b) as [lb0 | ] eqn:Hlbb.
           ++ assert (Hjoin : agent_label A (join_g A N1 N2) b = Some lb0).
              { exact (agent_label_join_g_left A N1 N2 b lb0 Hlbb). }
              rewrite Hjoin in Hlb. injection Hlb as Heq. subst lb0.
              exact (idx_lwf_pb _ _ _ _ _ _ _ _ Hlw lb Hlbb).
           ++ exfalso.
              assert (Hhb2 : has_agent A N2 b).
              { unfold has_agent.
                rewrite (agent_label_join_g_right A N1 N2 b Hlbb) in Hlb.
                rewrite Hlb. discriminate. }
              pose proof (Hids2 b Hhb2) as Hr.
              destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
              ** unfold has_agent in Hb. apply Hb. exact Hlbb.
              ** pose proof (Hfresh1 (b, q) Hb) as Hf. change (fst (b, q)) with b in Hf. lia.
      * pose proof (Hlinks2 a b p q Hin) as Hlw.
        apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
        -- destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
           ++ left. exact (has_agent_join_g_right A N1 N2 a Ha).
           ++ right. apply in_or_app. right. exact Ha.
        -- destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
           ++ left. exact (has_agent_join_g_right A N1 N2 b Hb).
           ++ right. apply in_or_app. right. exact Hb.
        -- intros la Hla. destruct (agent_label A N1 a) as [lb | ] eqn:Hlab.
           ++ exfalso. apply (Hctx2_not_N1 (a, p)).
              ** destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Ha | Ha].
                 --- assert (Hha1 : has_agent A N1 a).
                     { unfold has_agent. rewrite Hlab. discriminate. }
                     pose proof (Hids1 a Hha1) as Hr1.
                     pose proof (Hids2 a Ha) as Hr2. lia.
                 --- exact Ha.
              ** change (fst (a, p)) with a. unfold has_agent.
                 intro Hc. rewrite Hlab in Hc. discriminate.
           ++ rewrite (agent_label_join_g_right A N1 N2 a Hlab) in Hla.
              exact (idx_lwf_pa _ _ _ _ _ _ _ _ Hlw la Hla).
        -- intros lb Hlb. destruct (agent_label A N1 b) as [lb0 | ] eqn:Hlbb.
           ++ exfalso. apply (Hctx2_not_N1 (b, q)).
              ** destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hb | Hb].
                 --- assert (Hhb1 : has_agent A N1 b).
                     { unfold has_agent. rewrite Hlbb. discriminate. }
                     pose proof (Hids1 b Hhb1) as Hr1.
                     pose proof (Hids2 b Hb) as Hr2. lia.
                 --- exact Hb.
              ** change (fst (b, q)) with b. unfold has_agent.
                 intro Hc. rewrite Hlbb in Hc. discriminate.
           ++ rewrite (agent_label_join_g_right A N1 N2 b Hlbb) in Hlb.
              exact (idx_lwf_pb _ _ _ _ _ _ _ _ Hlw lb Hlb).
    + intros pr l1 l2 Hl1 Hl2 Hne Hboth.
      change (In l1 (nt_links N1 ++ nt_links N2)) in Hl1.
      change (In l2 (nt_links N1 ++ nt_links N2)) in Hl2.
      apply in_app_or in Hl1. apply in_app_or in Hl2.
      destruct Hl1 as [Hl1a | Hl1b]; destruct Hl2 as [Hl2a | Hl2b].
      * exfalso. exact (Hinject1 pr l1 l2 Hl1a Hl2a Hne Hboth).
      * destruct Hboth as [Hl1end Hl2end]. exfalso.
        apply (Hports pr).
        -- exists l1. split; [exact Hl1a | exact Hl1end].
        -- exists l2. split; [exact Hl2b | exact Hl2end].
      * destruct Hboth as [Hl1end Hl2end]. exfalso.
        apply (Hports pr).
        -- exists l2. split; [exact Hl2a | exact Hl2end].
        -- exists l1. split; [exact Hl1b | exact Hl1end].
      * exfalso. exact (Hinject2 pr l1 l2 Hl1b Hl2b Hne Hboth).
    + intros l Hl. change (In l (nt_links N1 ++ nt_links N2)) in Hl.
      apply in_app_or in Hl. destruct Hl as [Hl | Hl].
      * exact (Hcanon1 l Hl).
      * exact (Hcanon2 l Hl).
    + intros l Hl. change (In l (nt_links N1 ++ nt_links N2)) in Hl.
      apply in_app_or in Hl. destruct Hl as [Hl | Hl].
      * exact (Hends1 l Hl).
      * exact (Hends2 l Hl).
  - intro Hpu. apply (proj1 (port_used_join_g A N1 N2 out1)) in Hpu.
    destruct Hpu as [Hpu | Hpu].
    + exact (Hnpu1 Hpu).
    + exact (Hnpu2 Hpu).
  - intros a' Ha'. apply (proj1 (has_agent_In _ _ a')) in Ha'.
    change (In a' (map fst (nt_agents N1 ++ nt_agents N2))) in Ha'.
    rewrite map_app in Ha'. apply in_app_or in Ha'.
    destruct Ha' as [Ha' | Ha'].
    + assert (Hha : has_agent A N1 a')
        by (apply (proj2 (has_agent_In _ _ a')); exact Ha').
      pose proof (Hids1 a' Hha) as Hr. lia.
    + assert (Hha : has_agent A N2 a')
        by (apply (proj2 (has_agent_In _ _ a')); exact Ha').
      pose proof (Hids2 a' Hha) as Hr. lia.
  - lia.
  - intros a b p q Hin Hna'.
    change (In ((a, p), (b, q)) (nt_links N1 ++ nt_links N2)) in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (Hna : ~ has_agent A N1 a).
      { intro Hh. apply Hna'. exact (has_agent_join_g_left A N1 N2 a Hh). }
      apply in_or_app. left. exact (Hctxp1 a b p q Hin Hna).
    + assert (Hna2 : ~ has_agent A N2 a).
      { intro Hh. apply Hna'. exact (has_agent_join_g_right A N1 N2 a Hh). }
      apply in_or_app. right. exact (Hctxp2 a b p q Hin Hna2).
  - intros a b p q Hin Hnb'.
    change (In ((a, p), (b, q)) (nt_links N1 ++ nt_links N2)) in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (Hnb : ~ has_agent A N1 b).
      { intro Hh. apply Hnb'. exact (has_agent_join_g_left A N1 N2 b Hh). }
      apply in_or_app. left. exact (Hctxp1' a b p q Hin Hnb).
    + assert (Hnb2 : ~ has_agent A N2 b).
      { intro Hh. apply Hnb'. exact (has_agent_join_g_right A N1 N2 b Hh). }
      apply in_or_app. right. exact (Hctxp2' a b p q Hin Hnb2).
  - destruct Houtv1 as [Hdisj Hbound]. split.
    + destruct Hdisj as [Hh | Hin].
      * left. exact (has_agent_join_g_left A N1 N2 (fst out1) Hh).
      * right. apply in_or_app. left. exact Hin.
    + intros la Hla. destruct (agent_label A N1 (fst out1)) as [lb | ] eqn:Hlab.
      * assert (Hjoin : agent_label A (join_g A N1 N2) (fst out1) = Some lb).
        { exact (agent_label_join_g_left A N1 N2 (fst out1) lb Hlab). }
        rewrite Hjoin in Hla. injection Hla as Heq. subst lb.
        exact (Hbound la eq_refl).
      * exfalso.
        rewrite (agent_label_join_g_right A N1 N2 (fst out1) Hlab) in Hla.
        assert (Hh2 : has_agent A N2 (fst out1)).
        { unfold has_agent. rewrite Hla. discriminate. }
        exact (Hout1_not_N2 Hh2).
  - intros pr Hpr Hpu.
    apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
    + apply (proj1 (port_used_join_g A N1 N2 pr)) in Hpu.
      destruct Hpu as [Hpu | Hpu].
      * exact (Hctx1_free1 pr Hpr Hpu).
      * exact (Hctx1_free2 pr Hpr Hpu).
    + apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
      * apply (proj1 (port_used_join_g A N1 N2 pr)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        -- exact (Hctx2_free1 pr Hpr Hpu).
        -- exact (Hctx2_free2 pr Hpr Hpu).
      * apply (proj1 (port_used_join_g A N1 N2 pr)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        -- exact (Hrem2_free1 pr Hpr Hpu).
        -- exact (Hremfree2 pr Hpr Hpu).
  - intros pr Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
    + pose proof (Hfresh1 pr Hpr) as Hf. lia.
    + apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
      * pose proof (Hfresh2 pr Hpr) as Hf. lia.
      * exact (Hremfresh2 pr Hpr).
  - apply NoDup_app.
    + exact Hnd1.
    + apply NoDup_app.
      * exact Hnd2.
      * exact Hndrem.
      * intros pr Hpr Hpr2. exact (Hdisj2 pr Hpr Hpr2).
    + intros pr Hpr Hpr2. exact (Hdisj1 pr Hpr Hpr2).
  - exact Hout_notin.
Qed.

Lemma mk_link_left_lt : forall x y : port_ref, fst x < fst y -> mk_link x y = (x, y).
Proof.
  intros [a p] [b q] H. simpl in H. unfold mk_link, PortRefOrder.leb. simpl.
  destruct (Nat.eqb a b) eqn:E; [apply Nat.eqb_eq in E; lia |].
  destruct (Nat.ltb a b) eqn:E2; [reflexivity | apply Nat.ltb_ge in E2; lia].
Qed.

(** A used port of a fragment is either in its id range or in its
    context. *)
Lemma idx_net_ok_port_used_cases : forall (A : Type) (Ar : A -> nat)
    (N : Net A) (ctx rem : list port_ref) (out : port_ref) (k k' : nat)
    (pr : port_ref),
  idx_net_ok A Ar N ctx rem out k k' -> port_used A N pr ->
  (k <= fst pr < k') \/ In pr ctx.
Proof.
  intros A Ar N ctx rem out k k' pr Hok [l [Hl Hlend]].
  destruct l as [[a p] [b q]]; simpl in Hlend.
  destruct Hlend as [Heq | Heq].
  - pose proof (idx_rwf_links _ _ _ _ (nok_rel _ _ _ _ _ _ _ _ Hok) a b p q Hl) as Hlw.
    change (fst (a, p, (b, q))) with (a, p) in Heq.
    destruct (idx_lwf_a _ _ _ _ _ _ _ _ Hlw) as [Hh | Hin].
    + left. pose proof (nok_ids _ _ _ _ _ _ _ _ Hok a Hh) as Hr.
      assert (Ha : a = fst pr) by (exact (f_equal fst Heq)). lia.
    + right. rewrite <- Heq. exact Hin.
  - pose proof (idx_rwf_links _ _ _ _ (nok_rel _ _ _ _ _ _ _ _ Hok) a b p q Hl) as Hlw.
    change (snd (a, p, (b, q))) with (b, q) in Heq.
    destruct (idx_lwf_b _ _ _ _ _ _ _ _ Hlw) as [Hh | Hin].
    + left. pose proof (nok_ids _ _ _ _ _ _ _ _ Hok b Hh) as Hr.
      assert (Hb : b = fst pr) by (exact (f_equal fst Heq)). lia.
    + right. rewrite <- Heq. exact Hin.
Qed.

Lemma idx_net_ok_port_free_below : forall (A : Type) (Ar : A -> nat)
    (N : Net A) (ctx rem : list port_ref) (out : port_ref) (k k' : nat)
    (pr : port_ref),
  idx_net_ok A Ar N ctx rem out k k' ->
  (forall p, In p ctx -> k <= fst p) -> fst pr < k -> ~ port_used A N pr.
Proof.
  intros A Ar N ctx rem out k k' pr Hok Hctx Hlt Hpu.
  destruct (idx_net_ok_port_used_cases A Ar N ctx rem out k k' pr Hok Hpu)
    as [Hr | Hin]; [lia | pose proof (Hctx pr Hin) as Hf; lia].
Qed.

Lemma idx_net_ok_port_free_above : forall (A : Type) (Ar : A -> nat)
    (N : Net A) (ctx rem : list port_ref) (out : port_ref) (k k' : nat)
    (pr : port_ref),
  idx_net_ok A Ar N ctx rem out k k' ->
  (forall p, In p ctx -> fst p < k') -> k' <= fst pr -> ~ port_used A N pr.
Proof.
  intros A Ar N ctx rem out k k' pr Hok Hctx Hge Hpu.
  destruct (idx_net_ok_port_used_cases A Ar N ctx rem out k k' pr Hok Hpu)
    as [Hr | Hin]; [lia | pose proof (Hctx pr Hin) as Hf; lia].
Qed.

Lemma link_end_mk_link : forall x y pr : port_ref,
  link_end (mk_link x y) pr -> pr = x \/ pr = y.
Proof.
  intros x y pr H. unfold mk_link in H. unfold link_end in H.
  destruct (PortRefOrder.leb x y); simpl in H; destruct H as [Heq | Heq];
    [left; symmetry; exact Heq | right; symmetry; exact Heq |
     right; symmetry; exact Heq | left; symmetry; exact Heq].
Qed.

(** Widening the upper id bound of [idx_net_ok]. *)
Lemma idx_net_ok_widen_upper : forall (A : Type) (Ar : A -> nat)
    (N : Net A) (ctx rem : list port_ref) (out : port_ref) (k k' k'' : nat),
  idx_net_ok A Ar N ctx rem out k k' -> k' <= k'' ->
  idx_net_ok A Ar N ctx rem out k k''.
Proof.
  intros A Ar N ctx rem out k k' k'' Hok Hle.
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - exact (nok_rel _ _ _ _ _ _ _ _ Hok).
  - exact (nok_npu _ _ _ _ _ _ _ _ Hok).
  - intros a Ha. pose proof (nok_ids _ _ _ _ _ _ _ _ Hok a Ha) as Hr. lia.
  - pose proof (nok_kle _ _ _ _ _ _ _ _ Hok). lia.
  - exact (nok_ctxport _ _ _ _ _ _ _ _ Hok).
  - exact (nok_ctxport' _ _ _ _ _ _ _ _ Hok).
  - exact (nok_out_valid _ _ _ _ _ _ _ _ Hok).
  - exact (nok_rem_free _ _ _ _ _ _ _ _ Hok).
  - intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hok pr Hpr) as Hf. lia.
  - exact (nok_rem_nodup _ _ _ _ _ _ _ _ Hok).
  - exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hok).
Qed.

(** Well-formedness of a [TreeRes] child at [start], with external
    context [ctx]: a leaf is the empty net with the fallback output;
    a node is a fragment whose dangling ports are exactly [ports],
    with its root free and absent from [ports]. *)
Definition tree_child_wf (r : TreeRes) (start : nat) (fallback : port_ref)
    (ctx : list (list port_ref)) : Prop :=
  match r with
  | LeafRes _ => idx_net_ok idx_agent idx_arity (mkNet nil nil)
                 (fallback :: nil) (flat_ctx ctx) fallback start start
  | NodeRes net root ports k =>
      idx_net_ok idx_agent idx_arity net ports (flat_ctx ctx) root start k /\
      (forall pr, In pr ports -> ~ port_used idx_agent net pr) /\
      ~ In root ports /\
      (forall p, In p ports -> snd p <= 2) /\
      (forall a lbl, In (a, lbl) (nt_agents net) -> idx_arity lbl = 2)
  end.

(** Combining two child trees at a node at [start] preserves
    [tree_child_wf]: the parent net is the join of the child nets
    with the parent [ID] agent on top, plus one connection link per
    node child. *)
(** The empty net is well-formed with a single fallback output. *)
Lemma idx_net_ok_empty : forall (ctx : list (list port_ref)) (fallback : port_ref)
    (start : nat),
  (forall pr, In pr (flat_ctx ctx) -> fst pr < start) ->
  NoDup (flat_ctx ctx) -> fst fallback < start -> ~ In fallback (flat_ctx ctx) ->
  idx_net_ok idx_agent idx_arity (mkNet nil nil) (fallback :: nil)
             (flat_ctx ctx) fallback start start.
Proof.
  intros ctx fallback start Hfresh Hnd Hfb Hnotin.
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - apply (mkIdxRelWf _ _ _ _).
    + constructor.
    + intros a b p q Hin. simpl in Hin. contradiction.
    + intros pr l1 l2 Hl1 Hl2 Hne Hboth. simpl in Hl1. contradiction.
    + intros l Hl. simpl in Hl. contradiction.
    + intros l Hl. simpl in Hl. contradiction.
  - intros [l [Hl _]]. simpl in Hl. contradiction.
  - intros a Ha. exfalso. unfold has_agent, agent_label in Ha. simpl in Ha.
    apply Ha. reflexivity.
  - lia.
  - intros a b p q Hin Hna. simpl in Hin. contradiction.
  - intros a b p q Hin Hnb. simpl in Hin. contradiction.
  - split.
    + right. left. reflexivity.
    + intros la Hla. unfold agent_label in Hla. simpl in Hla. discriminate.
  - intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
  - exact Hfresh.
  - exact Hnd.
  - exact Hnotin.
Qed.

(** Adding the connection link from a parent [IA] port [(start, p)]
    to a child root: the parent agent is already present with arity
    two, the root is a present agent at port [0]. *)
Lemma idx_add_tree_child_link : forall (M : Net idx_agent)
    (ctx rem : list port_ref) (start parent_k : nat) (p : nat)
    (root : port_ref),
  idx_net_ok idx_agent idx_arity M ctx rem (start, 0) start parent_k ->
  has_agent idx_agent M start ->
  (forall la, agent_label idx_agent M start = Some la -> idx_arity la = 2) ->
  has_agent idx_agent M (fst root) -> snd root = 0 ->
  p <= 2 -> p <> 0 -> start < fst root ->
  ~ port_used idx_agent M (start, p) -> ~ port_used idx_agent M root ->
  ~ In root rem -> ~ In (start, p) rem -> ~ In (start, 0) rem ->
  idx_net_ok idx_agent idx_arity
    (add_link_g idx_agent M (mk_link (start, p) root)) ctx rem (start, 0)
    start parent_k.
Proof.
  intros M ctx rem start parent_k p [rb qb] Hok Hha_start Harity Hha_root
         Hqb Hp_le Hp_ne Hlt Hfree_p Hfree_root Hnotin_root Hnotin_p
         Hnotin_out.
  simpl in Hqb.
  assert (Hcanon : ((start, p), (rb, qb)) = mk_link (start, p) (rb, qb)).
  { symmetry. apply mk_link_left_lt. simpl. exact Hlt. }
  assert (Hwf : idx_link_wf idx_agent idx_arity M ctx start rb p qb).
  { apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
    - left. exact Hha_start.
    - left. exact Hha_root.
    - intros la Hla. pose proof (Harity la Hla) as Ha2. lia.
    - intros lb Hlb. lia. }
  assert (Hout_free : ~ port_used idx_agent
             (add_link_g idx_agent M ((start, p), (rb, qb))) (start, 0)).
  { intros Hpu. destruct (proj1 (port_used_add_link_g idx_agent M
        ((start, p), (rb, qb)) (start, 0)) Hpu) as [Hle | Hpu0].
    - simpl in Hle. destruct Hle as [Heq | Heq]; simpl in Heq.
      + pose proof (f_equal snd Heq) as Hs. simpl in Hs. lia.
      + pose proof (f_equal fst Heq) as Hf. simpl in Hf. simpl in Hlt. lia.
    - exact (nok_npu _ _ _ _ _ _ _ _ Hok Hpu0). }
  assert (Hout_valid :
    (has_agent idx_agent (add_link_g idx_agent M ((start, p), (rb, qb)))
       (fst (start, 0)) \/ In (start, 0) ctx) /\
    (forall la, agent_label idx_agent
       (add_link_g idx_agent M ((start, p), (rb, qb))) (fst (start, 0))
       = Some la -> snd (start, 0) <= idx_arity la)).
  { split.
    - left. change (fst (start, 0)) with start.
      apply (proj2 (has_agent_add_link_g idx_agent M ((start, p), (rb, qb)) start)).
      exact Hha_start.
    - intros la Hla. change (fst (start, 0)) with start in Hla.
      change (snd (start, 0)) with 0.
      rewrite agent_label_add_link_g in Hla.
      pose proof (Harity la Hla) as Ha2. lia. }
  assert (Hrem_not_end : forall pr, In pr rem ->
             ~ link_end ((start, p), (rb, qb)) pr).
  { intros pr Hpr Hle. simpl in Hle. destruct Hle as [Heq | Heq].
    - apply Hnotin_p. change (fst (start, p, (rb, qb))) with (start, p) in Heq.
      rewrite Heq. exact Hpr.
    - apply Hnotin_root. change (snd (start, p, (rb, qb))) with (rb, qb) in Heq.
      rewrite Heq. exact Hpr. }
  rewrite <- Hcanon.
  apply (idx_add_link_net_ok idx_agent idx_arity M ctx rem (start, 0)
             (start, 0) start parent_k start rb p qb).
  - exact Hok.
  - exact Hwf.
  - exact Hfree_p.
  - exact Hfree_root.
  - intros Heq. pose proof (f_equal fst Heq) as Hf. simpl in Hf. simpl in Hlt. lia.
  - exact Hcanon.
  - exact Hrem_not_end.
  - exact Hout_free.
  - exact Hout_valid.
  - exact Hnotin_out.
Qed.

Lemma build_tree_node_wf : forall (lo hi : list nat) (start lvl : nat)
    (ctx : list (list port_ref)) (fallback : port_ref) (left right : TreeRes),
  (forall pr, In pr (flat_ctx ctx) -> fst pr < start) ->
  NoDup (flat_ctx ctx) ->
  1 <= length lo -> 1 <= length hi ->
  tree_child_wf left (S start) (start, 1) ctx ->
  tree_child_wf right (tree_res_next left (S start)) (start, 2) ctx ->
  (match left with
   | LeafRes _ => True
   | NodeRes net root ports k =>
       length ports = length lo /\ NoDup ports /\ root = (S start, 0) /\
       k = S start + length lo - 1 /\
       (forall a lbl, In (a, lbl) (nt_agents net) -> S start <= a < k) /\
       (forall p, In p ports -> S start <= fst p < k)
   end) ->
  (match right with
   | LeafRes _ => True
   | NodeRes net root ports k =>
       length ports = length hi /\ NoDup ports /\
       root = (tree_res_next left (S start), 0) /\
       k = tree_res_next left (S start) + length hi - 1 /\
       (forall a lbl, In (a, lbl) (nt_agents net) ->
          tree_res_next left (S start) <= a < k) /\
       (forall p, In p ports -> tree_res_next left (S start) <= fst p < k)
   end) ->
  tree_child_wf (NodeRes
    (mkNet ((start, ID (Z.of_nat (lvl + 1)) (tree_res_delta left lvl)
               (tree_res_delta right lvl)) ::
             nt_agents (tree_res_net left) ++ nt_agents (tree_res_net right))
           (tree_res_link left (start, 1) ++ tree_res_link right (start, 2) ++
            nt_links (tree_res_net left) ++ nt_links (tree_res_net right)))
    (start, 0)
    (tree_res_ports left ((start, 1) :: nil) ++
     tree_res_ports right ((start, 2) :: nil))
    (tree_res_next right (tree_res_next left (S start))))
    start fallback ctx.
Proof.
  intros lo hi start lvl ctx fallback left right Hfresh Hnd Hlo1 Hhi1
         HL HR HspecL HspecR.
  assert (Hnext_ge : S start <= tree_res_next left (S start)).
  { destruct left as [o | net root ports k].
    - simpl. lia.
    - destruct HspecL as [_ [_ [_ [Hk _]]]]. simpl. lia. }
  destruct left as [lo_occ | netL rootL portsL kL];
  destruct right as [hi_occ | netR rootR portsR kR];
    unfold tree_child_wf in *; simpl in *.
  - (* Leaf / Leaf *)
    split.
    + apply (idx_net_ok_add_agent_gen idx_agent idx_arity (mkNet nil nil)
        ((start, 1) :: nil) ((start, 1) :: (start, 2) :: nil)
        (flat_ctx ctx) (flat_ctx ctx)
        (start, 1) (start, 0) (S start) (S start) start
        (ID (Z.of_nat (lvl + 1))
          (Z.of_nat lo_occ - Z.of_nat (lvl + 1))%Z
          (Z.of_nat hi_occ - Z.of_nat (lvl + 1))%Z)
        start (S start)).
      * exact HL.
      * intro Hha. unfold has_agent, agent_label in Hha. simpl in Hha.
        exact (Hha eq_refl).
      * intros p Hin. simpl in Hin. destruct Hin as [Heq | Hin].
        -- apply pair_equal_spec in Heq. destruct Heq as [_ Hp].
           subst p. simpl. lia.
        -- contradiction.
      * intros pr Hpr Hne Hna. simpl in Hpr.
        destruct Hpr as [Heq | Hin]; [subst pr | contradiction].
        simpl in Hne. lia.
      * intros Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      * split.
        -- left. exact (has_agent_add_agent_g_self _ _ start _).
        -- intros la Hla. rewrite agent_label_add_agent_g_self in Hla.
           injection Hla as Heq. subst la. simpl. lia.
      * intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      * intros pr Hpr. pose proof (Hfresh pr Hpr) as Hf. lia.
      * exact Hnd.
      * intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia.
      * split; lia.
      * intros a Ha. lia.
      * lia.
      * lia.
    + split.
      * intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      * split.
        -- intros Hpr. simpl in Hpr. destruct Hpr as [Heq | [Heq | Hpr]].
          ++ injection Heq as Hs. discriminate.
          ++ injection Heq as Hs. discriminate.
          ++ contradiction.
        -- split.
           ++ intros p Hp. simpl in Hp. destruct Hp as [Heq | [Heq | Hp]].
          ** subst p. simpl. lia.
          ** subst p. simpl. lia.
          ** contradiction.
           ++ intros a lbl Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          ** inversion Heq; subst. simpl. reflexivity.
          ** contradiction.
  - (* Leaf / Node *)
    destruct HR as [HRnet [HRfree [HRnotin [HRsnd HRarity]]]].
    destruct HspecR as [HlenR [HndR [HrootR [HkR [HagR HportR]]]]].
    assert (Hjoin : idx_net_ok idx_agent idx_arity (join_g idx_agent netR (mkNet nil nil))
        (portsR ++ (start, 1) :: nil)
        (portsR ++ (start, 1) :: flat_ctx ctx) rootR (S start) kR).
    { apply (idx_join_net_ok_app idx_agent idx_arity netR (mkNet nil nil)
        portsR ((start, 1) :: nil) (flat_ctx ctx) (flat_ctx ctx)
        rootR (start, 1) (S start) kR kR).
      - exact HRnet.
      - assert (Hle : S start <= kR) by lia.
        exact (idx_net_ok_empty ctx (start, 1) kR
                 ltac:(intros pr Hpr; pose proof (Hfresh pr Hpr) as Hf; lia)
                 Hnd ltac:(simpl; lia)
                 ltac:(intros Hpr; pose proof (Hfresh (start, 1) Hpr) as Hf; simpl in Hf; lia)).
      - lia.
      - intros Hha. unfold has_agent, agent_label in Hha. simpl in Hha.
        exact (Hha eq_refl).
      - intros pr Hpr. exact (proj2 (HportR pr Hpr)).
      - intros pr Hpr. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr. simpl. lia.
        + contradiction.
      - exact HRfree.
      - intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpr Hpu. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr.
          exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR (S start) kR (start, 1) HRnet
            (fun p Hp => proj1 (HportR p Hp)) ltac:(simpl; lia) Hpu).
        + contradiction.
      - intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpu Hpu2. destruct Hpu2 as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpr Hpu.
        exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
          (flat_ctx ctx) rootR (S start) kR pr HRnet
          (fun p Hp => proj1 (HportR p Hp))
          ltac:(pose proof (Hfresh pr Hpr) as Hf; lia) Hpu).
      - intros pr Hpr Hha. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr. pose proof (nok_ids _ _ _ _ _ _ _ _ HRnet start Hha) as Hr.
          simpl in Hr. lia.
        + contradiction.
      - exact HndR.
      - apply NoDup_cons; [intros Hin; simpl in Hin; contradiction | constructor].
      - exact Hnd.
      - intros pr Hpr Hpr2. apply in_app_or in Hpr2.
        destruct Hpr2 as [Hpr2 | Hpr2].
        + simpl in Hpr2. destruct Hpr2 as [Heq | Hin].
          * pose proof (HportR pr Hpr) as Hb. rewrite <- Heq in Hb. simpl in Hb. lia.
          * contradiction.
        + pose proof (HportR pr Hpr) as Hb. pose proof (Hfresh pr Hpr2) as Hf. lia.
      - intros pr Hpr Hpr2. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr. pose proof (Hfresh (start, 1) Hpr2) as Hf. simpl in Hf. lia.
        + contradiction.
      - intros Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
        + apply HRnotin. exact Hpr.
        + simpl in Hpr. destruct Hpr as [Heq | Hin].
          * rewrite HrootR in Heq. injection Heq as Hs. discriminate.
          * pose proof (Hfresh rootR Hin) as Hf. rewrite HrootR in Hf. simpl in Hf. lia. }
    assert (Hadd : idx_net_ok idx_agent idx_arity
        (add_agent_g idx_agent (join_g idx_agent netR (mkNet nil nil)) start
           (ID (Z.of_nat (lvl + 1)) (tree_res_delta (LeafRes lo_occ) lvl)
              (tree_res_delta (NodeRes netR rootR portsR kR) lvl)))
        ((start, 1) :: portsR)
        (flat_ctx ctx) (start, 0) start kR).
    { apply (idx_net_ok_add_agent_gen idx_agent idx_arity
        (join_g idx_agent netR (mkNet nil nil))
        (portsR ++ (start, 1) :: nil) ((start, 1) :: portsR)
        (portsR ++ (start, 1) :: flat_ctx ctx) (flat_ctx ctx)
        rootR (start, 0) (S start) kR start
        (ID (Z.of_nat (lvl + 1)) (tree_res_delta (LeafRes lo_occ) lvl)
           (tree_res_delta (NodeRes netR rootR portsR kR) lvl))
        start kR).
      - exact Hjoin.
      - intros Hha. apply (proj1 (has_agent_In _ _ start)) in Hha.
        change (In start (map fst (nt_agents netR ++ nt_agents (mkNet nil nil)))) in Hha.
        rewrite map_app in Hha. apply in_app_or in Hha.
        destruct Hha as [Hha | Hha].
        + assert (Hh : has_agent idx_agent netR start)
            by (apply (proj2 (has_agent_In _ _ start)); exact Hha).
          pose proof (nok_ids _ _ _ _ _ _ _ _ HRnet start Hh) as Hr. lia.
        + simpl in Hha. contradiction.
      - intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        + pose proof (HportR (start, p) Hin) as Hb. simpl in Hb. lia.
        + simpl in Hin. destruct Hin as [Heq | Hc].
          * injection Heq as Hp. subst p. simpl. lia.
          * contradiction.
      - intros pr Hpr Hne Hna. apply in_app_or in Hpr.
        destruct Hpr as [Hpr | Hpr].
        + right. exact Hpr.
        + simpl in Hpr. destruct Hpr as [Heq | Hc].
          * subst pr. left. reflexivity.
          * contradiction.
      - intros Hpu. apply (proj1 (port_used_join_g idx_agent netR (mkNet nil nil) (start, 0))) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR (S start) kR (start, 0) HRnet
            (fun p Hp => proj1 (HportR p Hp)) ltac:(simpl; lia) Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - split.
        + left. exact (has_agent_add_agent_g_self _ _ start _).
        + intros la Hla. rewrite agent_label_add_agent_g_self in Hla.
          injection Hla as Heq. subst la. simpl. lia.
      - intros pr Hpr Hpu.
        apply (proj1 (port_used_join_g idx_agent netR (mkNet nil nil) pr)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR (S start) kR pr HRnet
            (fun p Hp => proj1 (HportR p Hp))
            ltac:(pose proof (Hfresh pr Hpr) as Hf; lia) Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpr. pose proof (Hfresh pr Hpr) as Hf. lia.
      - exact Hnd.
      - intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia.
      - split; lia.
      - intros a Ha. lia.
      - lia.
      - lia. }
    assert (Hlink : idx_net_ok idx_agent idx_arity
        (add_link_g idx_agent
           (add_agent_g idx_agent (join_g idx_agent netR (mkNet nil nil)) start
              (ID (Z.of_nat (lvl + 1)) (tree_res_delta (LeafRes lo_occ) lvl)
                 (tree_res_delta (NodeRes netR rootR portsR kR) lvl)))
           (mk_link (start, 2) rootR))
        ((start, 1) :: portsR)
        (flat_ctx ctx) (start, 0) start kR).
    { apply (idx_add_tree_child_link
        (add_agent_g idx_agent (join_g idx_agent netR (mkNet nil nil)) start
           (ID (Z.of_nat (lvl + 1)) (tree_res_delta (LeafRes lo_occ) lvl)
              (tree_res_delta (NodeRes netR rootR portsR kR) lvl)))
        ((start, 1) :: portsR)
        (flat_ctx ctx) start kR 2 rootR).
      - exact Hadd.
      - exact (has_agent_add_agent_g_self _ _ start _).
      - intros la Hla. rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. reflexivity.
      - assert (Hha : has_agent idx_agent netR (fst rootR)).
        { destruct (nok_out_valid _ _ _ _ _ _ _ _ HRnet) as [Hdisj _].
          destruct Hdisj as [Hh | Hin]; [exact Hh | exfalso; apply HRnotin; exact Hin]. }
        exact (has_agent_add_agent_g _ _ start (fst rootR) _
               (has_agent_join_g_left _ _ _ _ Hha)).
      - rewrite HrootR. reflexivity.
      - lia.
      - discriminate.
      - rewrite HrootR. simpl. lia.
      - intros Hpu. apply (proj1 (port_used_add_agent_g _ _ start _ (start, 2))) in Hpu.
        apply (proj1 (port_used_join_g idx_agent netR (mkNet nil nil) (start, 2))) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR (S start) kR (start, 2) HRnet
            (fun p Hp => proj1 (HportR p Hp)) ltac:(simpl; lia) Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros Hpu. apply (proj1 (port_used_add_agent_g _ _ start _ rootR)) in Hpu.
        apply (proj1 (port_used_join_g idx_agent netR (mkNet nil nil) rootR)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (nok_npu _ _ _ _ _ _ _ _ HRnet Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros Hpr. pose proof (Hfresh rootR Hpr) as Hf. rewrite HrootR in Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 2) Hpr) as Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia. }
    split.
    + unfold join_g, add_agent_g, add_link_g in Hlink. simpl in Hlink.
      rewrite app_nil_r, app_nil_r in Hlink. exact Hlink.
    + split.
      * intros pr Hpr Hpu. destruct Hpu as [l [Hl Hlend]]. simpl in Hl.
        destruct Hl as [Heq | Hl].
        -- subst l.
           destruct (link_end_mk_link (start, 2) rootR pr Hlend) as [Heq | Heq].
           ++ subst pr. simpl in Hpr. destruct Hpr as [Heq2 | Hpr].
              ** injection Heq2 as Hs. discriminate.
              ** pose proof (HportR (start, 2) Hpr) as Hb. simpl in Hb. lia.
           ++ subst pr. simpl in Hpr. destruct Hpr as [Heq2 | Hpr].
              ** rewrite HrootR in Heq2. injection Heq2 as Hs. discriminate.
              ** apply HRnotin. exact Hpr.
        -- assert (HpuR : port_used idx_agent netR pr)
             by (exists l; split; [exact Hl | exact Hlend]).
           simpl in Hpr. destruct Hpr as [Heq | Hpr].
           ++ subst pr.
              exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
                (flat_ctx ctx) rootR (S start) kR (start, 1) HRnet
                (fun p Hp => proj1 (HportR p Hp)) ltac:(simpl; lia) HpuR).
           ++ exact (HRfree pr Hpr HpuR).
      * split.
        -- intros Hpr. simpl in Hpr. destruct Hpr as [Heq | Hpr].
          ++ injection Heq as Hs. discriminate.
          ++ pose proof (HportR (start, 0) Hpr) as Hb. simpl in Hb. lia.
        -- split.
           ++ intros p Hp. simpl in Hp. destruct Hp as [Heq | Hp].
          ** subst p. simpl. lia.
          ** exact (HRsnd p Hp).
           ++ intros a lbl Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          ** inversion Heq; subst. simpl. reflexivity.
          ** exact (HRarity a lbl Hin).
  - (* Node / Leaf *)
    destruct HL as [HLnet [HLfree [HLnotin [HLsnd HLarity]]]].
    destruct HspecL as [HlenL [HndL [HrootL [HkL [HagL HportL]]]]].
    assert (Hjoin : idx_net_ok idx_agent idx_arity (join_g idx_agent netL (mkNet nil nil))
        (portsL ++ (start, 2) :: nil)
        (portsL ++ (start, 2) :: flat_ctx ctx) rootL (S start) kL).
    { apply (idx_join_net_ok_app idx_agent idx_arity netL (mkNet nil nil)
        portsL ((start, 2) :: nil) (flat_ctx ctx) (flat_ctx ctx)
        rootL (start, 2) (S start) kL kL).
      - exact HLnet.
      - exact (idx_net_ok_empty ctx (start, 2) kL
                 ltac:(intros pr Hpr; pose proof (Hfresh pr Hpr) as Hf; lia)
                 Hnd ltac:(simpl; rewrite HkL; lia)
                 ltac:(intros Hpr; pose proof (Hfresh (start, 2) Hpr) as Hf; simpl in Hf; lia)).
      - lia.
      - intros Hha. unfold has_agent, agent_label in Hha. simpl in Hha.
        exact (Hha eq_refl).
      - intros pr Hpr. exact (proj2 (HportL pr Hpr)).
      - intros pr Hpr. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr. simpl. lia.
        + contradiction.
      - exact HLfree.
      - intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpr Hpu. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr.
          exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL (start, 2) HLnet
            (fun p Hp => proj1 (HportL p Hp)) ltac:(simpl; lia) Hpu).
        + contradiction.
      - intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpu Hpu2. destruct Hpu2 as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpr Hpu.
        exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
          (flat_ctx ctx) rootL (S start) kL pr HLnet
          (fun p Hp => proj1 (HportL p Hp))
          ltac:(pose proof (Hfresh pr Hpr) as Hf; lia) Hpu).
      - intros pr Hpr Hha. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr. pose proof (nok_ids _ _ _ _ _ _ _ _ HLnet start Hha) as Hr.
          simpl in Hr. lia.
        + contradiction.
      - exact HndL.
      - apply NoDup_cons; [intros Hin; simpl in Hin; contradiction | constructor].
      - exact Hnd.
      - intros pr Hpr Hpr2. apply in_app_or in Hpr2.
        destruct Hpr2 as [Hpr2 | Hpr2].
        + simpl in Hpr2. destruct Hpr2 as [Heq | Hin].
          * pose proof (HportL pr Hpr) as Hb. rewrite <- Heq in Hb. simpl in Hb. lia.
          * contradiction.
        + pose proof (HportL pr Hpr) as Hb. pose proof (Hfresh pr Hpr2) as Hf. lia.
      - intros pr Hpr Hpr2. simpl in Hpr. destruct Hpr as [Heq | Hin].
        + subst pr. pose proof (Hfresh (start, 2) Hpr2) as Hf. simpl in Hf. lia.
        + contradiction.
      - intros Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
        + apply HLnotin. exact Hpr.
        + apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
          * simpl in Hpr. destruct Hpr as [Heq | Hin].
            -- rewrite HrootL in Heq. injection Heq as Hs. discriminate.
            -- contradiction.
          * pose proof (Hfresh rootL Hpr) as Hf. rewrite HrootL in Hf. simpl in Hf. lia. }
    assert (Hadd : idx_net_ok idx_agent idx_arity
        (add_agent_g idx_agent (join_g idx_agent netL (mkNet nil nil)) start
           (ID (Z.of_nat (lvl + 1)) (tree_res_delta (NodeRes netL rootL portsL kL) lvl)
              (tree_res_delta (LeafRes hi_occ) lvl)))
        (portsL ++ (start, 2) :: nil)
        (flat_ctx ctx) (start, 0) start kL).
    { apply (idx_net_ok_add_agent_gen idx_agent idx_arity
        (join_g idx_agent netL (mkNet nil nil))
        (portsL ++ (start, 2) :: nil) (portsL ++ (start, 2) :: nil)
        (portsL ++ (start, 2) :: flat_ctx ctx) (flat_ctx ctx)
        rootL (start, 0) (S start) kL start
        (ID (Z.of_nat (lvl + 1)) (tree_res_delta (NodeRes netL rootL portsL kL) lvl)
           (tree_res_delta (LeafRes hi_occ) lvl))
        start kL).
      - exact Hjoin.
      - intros Hha. apply (proj1 (has_agent_In _ _ start)) in Hha.
        change (In start (map fst (nt_agents netL ++ nt_agents (mkNet nil nil)))) in Hha.
        rewrite map_app in Hha. apply in_app_or in Hha.
        destruct Hha as [Hha | Hha].
        + assert (Hh : has_agent idx_agent netL start)
            by (apply (proj2 (has_agent_In _ _ start)); exact Hha).
          pose proof (nok_ids _ _ _ _ _ _ _ _ HLnet start Hh) as Hr. lia.
        + simpl in Hha. contradiction.
      - intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        + pose proof (HportL (start, p) Hin) as Hb. simpl in Hb. lia.
        + simpl in Hin. destruct Hin as [Heq | Hc].
          * injection Heq as Hp. subst p. simpl. lia.
          * contradiction.
      - intros pr Hpr Hne Hna. exact Hpr.
      - intros Hpu. apply (proj1 (port_used_join_g idx_agent netL (mkNet nil nil) (start, 0))) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL (start, 0) HLnet
            (fun p Hp => proj1 (HportL p Hp)) ltac:(simpl; lia) Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - split.
        + left. exact (has_agent_add_agent_g_self _ _ start _).
        + intros la Hla. rewrite agent_label_add_agent_g_self in Hla.
          injection Hla as Heq. subst la. simpl. lia.
      - intros pr Hpr Hpu.
        apply (proj1 (port_used_join_g idx_agent netL (mkNet nil nil) pr)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL pr HLnet
            (fun p Hp => proj1 (HportL p Hp))
            ltac:(pose proof (Hfresh pr Hpr) as Hf; lia) Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros pr Hpr. pose proof (Hfresh pr Hpr) as Hf. lia.
      - exact Hnd.
      - intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia.
      - split. lia. rewrite HkL. lia.
      - intros a Ha. lia.
      - lia.
      - lia. }
    assert (Hlink : idx_net_ok idx_agent idx_arity
        (add_link_g idx_agent
           (add_agent_g idx_agent (join_g idx_agent netL (mkNet nil nil)) start
              (ID (Z.of_nat (lvl + 1)) (tree_res_delta (NodeRes netL rootL portsL kL) lvl)
                 (tree_res_delta (LeafRes hi_occ) lvl)))
           (mk_link (start, 1) rootL))
        (portsL ++ (start, 2) :: nil)
        (flat_ctx ctx) (start, 0) start kL).
    { apply (idx_add_tree_child_link
        (add_agent_g idx_agent (join_g idx_agent netL (mkNet nil nil)) start
           (ID (Z.of_nat (lvl + 1)) (tree_res_delta (NodeRes netL rootL portsL kL) lvl)
              (tree_res_delta (LeafRes hi_occ) lvl)))
        (portsL ++ (start, 2) :: nil)
        (flat_ctx ctx) start kL 1 rootL).
      - exact Hadd.
      - exact (has_agent_add_agent_g_self _ _ start _).
      - intros la Hla. rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. reflexivity.
      - assert (Hha : has_agent idx_agent netL (fst rootL)).
        { destruct (nok_out_valid _ _ _ _ _ _ _ _ HLnet) as [Hdisj _].
          destruct Hdisj as [Hh | Hin]; [exact Hh | exfalso; apply HLnotin; exact Hin]. }
        exact (has_agent_add_agent_g _ _ start (fst rootL) _
               (has_agent_join_g_left _ _ _ _ Hha)).
      - rewrite HrootL. reflexivity.
      - lia.
      - discriminate.
      - rewrite HrootL. simpl. lia.
      - intros Hpu. apply (proj1 (port_used_add_agent_g _ _ start _ (start, 1))) in Hpu.
        apply (proj1 (port_used_join_g idx_agent netL (mkNet nil nil) (start, 1))) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL (start, 1) HLnet
            (fun p Hp => proj1 (HportL p Hp)) ltac:(simpl; lia) Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros Hpu. apply (proj1 (port_used_add_agent_g _ _ start _ rootL)) in Hpu.
        apply (proj1 (port_used_join_g idx_agent netL (mkNet nil nil) rootL)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (nok_npu _ _ _ _ _ _ _ _ HLnet Hpu).
        + destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
      - intros Hpr. pose proof (Hfresh rootL Hpr) as Hf. rewrite HrootL in Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 1) Hpr) as Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia. }
    split.
    + unfold join_g, add_agent_g, add_link_g in Hlink. simpl in Hlink.
      rewrite app_nil_r, app_nil_r in Hlink.
      rewrite app_nil_r, app_nil_r. exact Hlink.
    + split.
      * intros pr Hpr Hpu. destruct Hpu as [l [Hl Hlend]]. simpl in Hl.
        destruct Hl as [Heq | Hl].
        -- subst l.
           destruct (link_end_mk_link (start, 1) rootL pr Hlend) as [Heq | Heq].
           ++ subst pr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** pose proof (HportL (start, 1) Hpr) as Hb. simpl in Hb. lia.
              ** simpl in Hpr. destruct Hpr as [Heq2 | Hin].
                 --- injection Heq2 as Hs. discriminate.
                 --- contradiction.
           ++ subst pr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** apply HLnotin. exact Hpr.
              ** simpl in Hpr. destruct Hpr as [Heq2 | Hin].
                 --- rewrite HrootL in Heq2. injection Heq2 as Hs. discriminate.
                 --- contradiction.
        -- rewrite app_nil_r in Hl.
           assert (HpuR : port_used idx_agent netL pr)
             by (exists l; split; [exact Hl | exact Hlend]).
           apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
           ++ exact (HLfree pr Hpr HpuR).
           ++ simpl in Hpr. destruct Hpr as [Heq | Hin].
              ** subst pr.
                 exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
                   (flat_ctx ctx) rootL (S start) kL (start, 2) HLnet
                   (fun p Hp => proj1 (HportL p Hp)) ltac:(simpl; lia) HpuR).
              ** contradiction.
      * split.
        -- intros Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
          ++ pose proof (HportL (start, 0) Hpr) as Hb. simpl in Hb. lia.
          ++ simpl in Hpr. destruct Hpr as [Heq | Hin].
             ** injection Heq as Hs. discriminate.
             ** contradiction.
        -- split.
           ++ intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp | Hp].
          ** exact (HLsnd p Hp).
          ** simpl in Hp. destruct Hp as [Heq | Hin].
             *** subst p. simpl. lia.
             *** contradiction.
           ++ intros a lbl Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          ** inversion Heq; subst. simpl. reflexivity.
          ** apply in_app_or in Hin. destruct Hin as [Hin | Hin].
             *** exact (HLarity a lbl Hin).
             *** simpl in Hin. contradiction.
  - (* Node / Node *)
    destruct HL as [HLnet [HLfree [HLnotin [HLsnd HLarity]]]].
    destruct HR as [HRnet [HRfree [HRnotin [HRsnd HRarity]]]].
    destruct HspecL as [HlenL [HndL [HrootL [HkL [HagL HportL]]]]].
    destruct HspecR as [HlenR [HndR [HrootR [HkR [HagR HportR]]]]].
    assert (HhaL : has_agent idx_agent netL (fst rootL)).
    { destruct (nok_out_valid _ _ _ _ _ _ _ _ HLnet) as [Hdisj _].
      destruct Hdisj as [Hh | Hin]; [exact Hh | exfalso; apply HLnotin; exact Hin]. }
    assert (HhaR : has_agent idx_agent netR (fst rootR)).
    { destruct (nok_out_valid _ _ _ _ _ _ _ _ HRnet) as [Hdisj _].
      destruct Hdisj as [Hh | Hin]; [exact Hh | exfalso; apply HRnotin; exact Hin]. }
    assert (HrootL_lt : fst rootL < kL).
    { pose proof (nok_ids _ _ _ _ _ _ _ _ HLnet (fst rootL) HhaL) as Hr. lia. }
    assert (Hjoin : idx_net_ok idx_agent idx_arity (join_g idx_agent netL netR)
        (portsL ++ portsR)
        (portsL ++ portsR ++ flat_ctx ctx) rootL (S start) kR).
    { apply (idx_join_net_ok_app idx_agent idx_arity netL netR
        portsL portsR (flat_ctx ctx) (flat_ctx ctx)
        rootL rootR (S start) kL kR).
      - exact HLnet.
      - exact HRnet.
      - lia.
      - intros Hha. pose proof (nok_ids _ _ _ _ _ _ _ _ HRnet (fst rootL) Hha) as Hr.
        lia.
      - intros pr Hpr. exact (proj2 (HportL pr Hpr)).
      - intros pr Hpr. exact (proj2 (HportR pr Hpr)).
      - exact HLfree.
      - intros pr Hpr Hpu.
        exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
          (flat_ctx ctx) rootR kL kR pr HRnet
          (fun p Hp => proj1 (HportR p Hp))
          ltac:(pose proof (proj2 (HportL pr Hpr)); lia) Hpu).
      - intros pr Hpr Hpu.
        exact (idx_net_ok_port_free_above idx_agent idx_arity netL portsL
          (flat_ctx ctx) rootL (S start) kL pr HLnet
          (fun p Hp => proj2 (HportL p Hp))
          ltac:(pose proof (proj1 (HportR pr Hpr)); lia) Hpu).
      - exact HRfree.
      - intros pr Hpu Hpu2.
        destruct (idx_net_ok_port_used_cases idx_agent idx_arity netL portsL
                    (flat_ctx ctx) rootL (S start) kL pr HLnet Hpu) as [Hr | Hin].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR kL kR pr HRnet
            (fun p Hp => proj1 (HportR p Hp)) ltac:(lia) Hpu2).
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR kL kR pr HRnet
            (fun p Hp => proj1 (HportR p Hp))
            ltac:(pose proof (proj2 (HportL pr Hin)); lia) Hpu2).
      - intros pr Hpr Hpu.
        exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
          (flat_ctx ctx) rootL (S start) kL pr HLnet
          (fun p Hp => proj1 (HportL p Hp))
          ltac:(pose proof (Hfresh pr Hpr) as Hf; lia) Hpu).
      - intros pr Hpr Hha.
        pose proof (nok_ids _ _ _ _ _ _ _ _ HLnet (fst pr) Hha) as Hr.
        pose proof (proj1 (HportR pr Hpr)) as Hb. lia.
      - exact HndL.
      - exact HndR.
      - exact Hnd.
      - intros pr Hpr Hpr2. apply in_app_or in Hpr2.
        destruct Hpr2 as [Hpr2 | Hpr2].
        + pose proof (proj2 (HportL pr Hpr)) as Hb.
          pose proof (proj1 (HportR pr Hpr2)) as Hb2. lia.
        + pose proof (proj1 (HportL pr Hpr)) as Hb.
          pose proof (Hfresh pr Hpr2) as Hf. lia.
      - intros pr Hpr Hpr2. pose proof (proj1 (HportR pr Hpr)) as Hb.
        pose proof (Hfresh pr Hpr2) as Hf. lia.
      - exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
          (flat_ctx ctx) rootR kL kR rootL HRnet
          (fun p Hp => proj1 (HportR p Hp)) ltac:(lia)).
      - intros Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
        + apply HLnotin. exact Hpr.
        + apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
          * pose proof (proj1 (HportR rootL Hpr)) as Hb. lia.
          * pose proof (Hfresh rootL Hpr) as Hf. rewrite HrootL in Hf. simpl in Hf. lia. }
    assert (Hadd : idx_net_ok idx_agent idx_arity
        (add_agent_g idx_agent (join_g idx_agent netL netR) start
           (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z))
        (portsL ++ portsR)
        (flat_ctx ctx) (start, 0) start kR).
    { apply (idx_net_ok_add_agent_gen idx_agent idx_arity
        (join_g idx_agent netL netR)
        (portsL ++ portsR) (portsL ++ portsR)
        (portsL ++ portsR ++ flat_ctx ctx) (flat_ctx ctx)
        rootL (start, 0) (S start) kR start
        (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z)
        start kR).
      - exact Hjoin.
      - intros Hha. apply (proj1 (has_agent_In _ _ start)) in Hha.
        change (In start (map fst (nt_agents netL ++ nt_agents netR))) in Hha.
        rewrite map_app in Hha. apply in_app_or in Hha.
        destruct Hha as [Hha | Hha].
        + assert (Hh : has_agent idx_agent netL start)
            by (apply (proj2 (has_agent_In _ _ start)); exact Hha).
          pose proof (nok_ids _ _ _ _ _ _ _ _ HLnet start Hh) as Hr. lia.
        + assert (Hh : has_agent idx_agent netR start)
            by (apply (proj2 (has_agent_In _ _ start)); exact Hha).
          pose proof (nok_ids _ _ _ _ _ _ _ _ HRnet start Hh) as Hr. lia.
      - intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        + pose proof (HportL (start, p) Hin) as Hb. simpl in Hb. lia.
        + pose proof (HportR (start, p) Hin) as Hb. simpl in Hb. lia.
      - intros pr Hpr Hne Hna. exact Hpr.
      - intros Hpu. apply (proj1 (port_used_join_g idx_agent netL netR (start, 0))) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL (start, 0) HLnet
            (fun p Hp => proj1 (HportL p Hp)) ltac:(simpl; lia) Hpu).
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR kL kR (start, 0) HRnet
            (fun p Hp => proj1 (HportR p Hp)) ltac:(simpl; lia) Hpu).
      - split.
        + left. exact (has_agent_add_agent_g_self _ _ start _).
        + intros la Hla. rewrite agent_label_add_agent_g_self in Hla.
          injection Hla as Heq. subst la. simpl. lia.
      - intros pr Hpr Hpu.
        apply (proj1 (port_used_join_g idx_agent netL netR pr)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL pr HLnet
            (fun p Hp => proj1 (HportL p Hp))
            ltac:(pose proof (Hfresh pr Hpr) as Hf; lia) Hpu).
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR kL kR pr HRnet
            (fun p Hp => proj1 (HportR p Hp))
            ltac:(pose proof (Hfresh pr Hpr) as Hf; lia) Hpu).
      - intros pr Hpr. pose proof (Hfresh pr Hpr) as Hf. lia.
      - exact Hnd.
      - intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia.
      - split; lia.
      - intros a Ha. lia.
      - lia.
      - lia. }
    assert (HlinkR : idx_net_ok idx_agent idx_arity
        (add_link_g idx_agent
           (add_agent_g idx_agent (join_g idx_agent netL netR) start
              (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z))
           (mk_link (start, 2) rootR))
        (portsL ++ portsR)
        (flat_ctx ctx) (start, 0) start kR).
    { apply (idx_add_tree_child_link
        (add_agent_g idx_agent (join_g idx_agent netL netR) start
           (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z))
        (portsL ++ portsR)
        (flat_ctx ctx) start kR 2 rootR).
      - exact Hadd.
      - exact (has_agent_add_agent_g_self _ _ start _).
      - intros la Hla. rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. reflexivity.
      - exact (has_agent_add_agent_g _ _ start (fst rootR) _
               (has_agent_join_g_right _ _ _ _ HhaR)).
      - rewrite HrootR. reflexivity.
      - lia.
      - discriminate.
      - rewrite HrootR. simpl. lia.
      - intros Hpu. apply (proj1 (port_used_add_agent_g _ _ start _ (start, 2))) in Hpu.
        apply (proj1 (port_used_join_g idx_agent netL netR (start, 2))) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL (start, 2) HLnet
            (fun p Hp => proj1 (HportL p Hp)) ltac:(simpl; lia) Hpu).
        + exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
            (flat_ctx ctx) rootR kL kR (start, 2) HRnet
            (fun p Hp => proj1 (HportR p Hp)) ltac:(simpl; lia) Hpu).
      - intros Hpu. apply (proj1 (port_used_add_agent_g _ _ start _ rootR)) in Hpu.
        apply (proj1 (port_used_join_g idx_agent netL netR rootR)) in Hpu.
        destruct Hpu as [Hpu | Hpu].
        + exact (idx_net_ok_port_free_above idx_agent idx_arity netL portsL
            (flat_ctx ctx) rootL (S start) kL rootR HLnet
            (fun p Hp => proj2 (HportL p Hp)) ltac:(rewrite HrootR; simpl; lia) Hpu).
        + exact (nok_npu _ _ _ _ _ _ _ _ HRnet Hpu).
      - intros Hpr. pose proof (Hfresh rootR Hpr) as Hf. rewrite HrootR in Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 2) Hpr) as Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia. }
    assert (HlinkL : idx_net_ok idx_agent idx_arity
        (add_link_g idx_agent
           (add_link_g idx_agent
              (add_agent_g idx_agent (join_g idx_agent netL netR) start
                 (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z))
              (mk_link (start, 2) rootR))
           (mk_link (start, 1) rootL))
        (portsL ++ portsR)
        (flat_ctx ctx) (start, 0) start kR).
    { apply (idx_add_tree_child_link
        (add_link_g idx_agent
           (add_agent_g idx_agent (join_g idx_agent netL netR) start
              (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z))
           (mk_link (start, 2) rootR))
        (portsL ++ portsR)
        (flat_ctx ctx) start kR 1 rootL).
      - exact HlinkR.
      - apply (proj2 (has_agent_add_link_g _ _ (mk_link (start, 2) rootR) start)).
        exact (has_agent_add_agent_g_self _ _ start _).
      - intros la Hla. rewrite agent_label_add_link_g in Hla.
        rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. reflexivity.
      - apply (proj2 (has_agent_add_link_g _ _ (mk_link (start, 2) rootR) (fst rootL))).
        exact (has_agent_add_agent_g _ _ start (fst rootL) _
               (has_agent_join_g_left _ _ _ _ HhaL)).
      - rewrite HrootL. reflexivity.
      - lia.
      - discriminate.
      - rewrite HrootL. simpl. lia.
      - intros Hpu.
        destruct (proj1 (port_used_add_link_g idx_agent
            (add_agent_g idx_agent (join_g idx_agent netL netR) start
               (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z))
            (mk_link (start, 2) rootR) (start, 1)) Hpu) as [Hle | Hpu0].
        + destruct (link_end_mk_link (start, 2) rootR (start, 1) Hle) as [Heq | Heq].
          * injection Heq as Hs. discriminate.
          * pose proof (f_equal fst Heq) as Hf. rewrite HrootR in Hf. simpl in Hf. lia.
        + apply (proj1 (port_used_add_agent_g _ _ start _ (start, 1))) in Hpu0.
          apply (proj1 (port_used_join_g idx_agent netL netR (start, 1))) in Hpu0.
          destruct Hpu0 as [Hpu0 | Hpu0].
          ** exact (idx_net_ok_port_free_below idx_agent idx_arity netL portsL
              (flat_ctx ctx) rootL (S start) kL (start, 1) HLnet
              (fun p Hp => proj1 (HportL p Hp)) ltac:(simpl; lia) Hpu0).
          ** exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
              (flat_ctx ctx) rootR kL kR (start, 1) HRnet
              (fun p Hp => proj1 (HportR p Hp)) ltac:(simpl; lia) Hpu0).
      - intros Hpu.
        destruct (proj1 (port_used_add_link_g idx_agent
            (add_agent_g idx_agent (join_g idx_agent netL netR) start
               (ID (Z.of_nat (lvl + 1)) 0%Z 0%Z))
            (mk_link (start, 2) rootR) rootL) Hpu) as [Hle | Hpu0].
        + destruct (link_end_mk_link (start, 2) rootR rootL Hle) as [Heq | Heq].
          * pose proof (f_equal fst Heq) as Hf. rewrite HrootL in Hf. simpl in Hf. lia.
          * pose proof (f_equal fst Heq) as Hf. rewrite HrootL in Hf. rewrite HrootR in Hf.
            simpl in Hf. rewrite HrootL in HrootL_lt. simpl in HrootL_lt. lia.
        + apply (proj1 (port_used_add_agent_g _ _ start _ rootL)) in Hpu0.
          apply (proj1 (port_used_join_g idx_agent netL netR rootL)) in Hpu0.
          destruct Hpu0 as [Hpu0 | Hpu0].
          ** exact (nok_npu _ _ _ _ _ _ _ _ HLnet Hpu0).
          ** exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
              (flat_ctx ctx) rootR kL kR rootL HRnet
              (fun p Hp => proj1 (HportR p Hp)) ltac:(lia) Hpu0).
      - intros Hpr. pose proof (Hfresh rootL Hpr) as Hf. rewrite HrootL in Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 1) Hpr) as Hf. simpl in Hf. lia.
      - intros Hpr. pose proof (Hfresh (start, 0) Hpr) as Hf. simpl in Hf. lia. }
    split.
    + unfold join_g, add_agent_g, add_link_g in HlinkL. simpl in HlinkL.
      exact HlinkL.
    + split.
      * intros pr Hpr Hpu. destruct Hpu as [l [Hl Hlend]]. simpl in Hl.
        destruct Hl as [Heq | [Heq | Hl]].
        -- subst l.
           destruct (link_end_mk_link (start, 1) rootL pr Hlend) as [Heq | Heq].
           ++ subst pr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** pose proof (HportL (start, 1) Hpr) as Hb. simpl in Hb. lia.
              ** pose proof (HportR (start, 1) Hpr) as Hb. simpl in Hb. lia.
           ++ subst pr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** apply HLnotin. exact Hpr.
              ** pose proof (proj1 (HportR rootL Hpr)) as Hb.
                 rewrite HrootL in Hb. simpl in Hb.
                 rewrite HrootL in HrootL_lt. simpl in HrootL_lt. lia.
        -- subst l.
           destruct (link_end_mk_link (start, 2) rootR pr Hlend) as [Heq | Heq].
           ++ subst pr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** pose proof (HportL (start, 2) Hpr) as Hb. simpl in Hb. lia.
              ** pose proof (HportR (start, 2) Hpr) as Hb. simpl in Hb. lia.
           ++ subst pr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** pose proof (proj2 (HportL rootR Hpr)) as Hb.
                 rewrite HrootR in Hb. simpl in Hb. lia.
              ** apply HRnotin. exact Hpr.
        -- apply in_app_or in Hl. destruct Hl as [Hl | Hl].
           ++ assert (HpuL : port_used idx_agent netL pr)
                by (exists l; split; [exact Hl | exact Hlend]).
              apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** exact (HLfree pr Hpr HpuL).
              ** exact (idx_net_ok_port_free_above idx_agent idx_arity netL portsL
                  (flat_ctx ctx) rootL (S start) kL pr HLnet
                  (fun p Hp => proj2 (HportL p Hp))
                  ltac:(pose proof (proj1 (HportR pr Hpr)); lia) HpuL).
           ++ assert (HpuR : port_used idx_agent netR pr)
                by (exists l; split; [exact Hl | exact Hlend]).
              apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
              ** exact (idx_net_ok_port_free_below idx_agent idx_arity netR portsR
                  (flat_ctx ctx) rootR kL kR pr HRnet
                  (fun p Hp => proj1 (HportR p Hp))
                  ltac:(pose proof (proj2 (HportL pr Hpr)); lia) HpuR).
              ** exact (HRfree pr Hpr HpuR).
      * split.
        -- intros Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
          ++ pose proof (HportL (start, 0) Hpr) as Hb. simpl in Hb. lia.
          ++ pose proof (HportR (start, 0) Hpr) as Hb. simpl in Hb. lia.
        -- split.
           ++ intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp | Hp].
          ** exact (HLsnd p Hp).
          ** exact (HRsnd p Hp).
           ++ intros a lbl Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          ** inversion Heq; subst. simpl. reflexivity.
          ** apply in_app_or in Hin. destruct Hin as [Hin | Hin].
             *** exact (HLarity a lbl Hin).
             *** exact (HRarity a lbl Hin).
Qed.






(** Fuel induction: every tree built by [build_tree_aux] is
    [tree_child_wf] for its external context, provided the
    context is fresh below [start] and the fallback output is
    fresh below [start] and absent from the context. *)
Lemma build_tree_aux_wf : forall fuel occs start lvl
    (ctx : list (list port_ref)) (fallback : port_ref),
  (forall pr, In pr (flat_ctx ctx) -> fst pr < start) ->
  NoDup (flat_ctx ctx) ->
  1 <= length occs -> length occs <= fuel ->
  fst fallback < start -> ~ In fallback (flat_ctx ctx) ->
  tree_child_wf (build_tree_aux fuel occs start lvl) start fallback ctx.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl ctx fallback
    Hfresh Hnd H1 Hle Hfb Hnotin.
  - exfalso. lia.
  - destruct occs as [| o [| o2 rest]].
    + exfalso. simpl in H1. lia.
    + simpl. unfold tree_child_wf. simpl.
      exact (idx_net_ok_empty ctx fallback start Hfresh Hnd Hfb Hnotin).
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux]. rewrite Hsplit. cbn.
      assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2).
      { pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hhi_len : length hi =
                        length (o :: o2 :: rest) - length (o :: o2 :: rest) / 2).
      { pose proof (split_half_snd_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hlo1 : 1 <= length lo).
      { rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
      assert (Hhi1 : 1 <= length hi).
      { rewrite Hhi_len. pose proof (div2_ge_1 (length (o :: o2 :: rest)) Hlen2) as Hg.
        pose proof (Nat.div_mod_eq (length (o :: o2 :: rest)) 2) as Hdm.
        pose proof (Nat.mod_upper_bound (length (o :: o2 :: rest)) 2
                      ltac:(discriminate)) as Hb. lia. }
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hleft : tree_child_wf (build_tree_aux fuel' lo (S start) lvl)
                (S start) (start, 1) ctx).
      { apply (IH lo (S start) lvl ctx (start, 1)).
        - intros pr Hpr. pose proof (Hfresh pr Hpr) as Hf. lia.
        - exact Hnd.
        - exact Hlo1.
        - exact Hlo_fuel.
        - simpl. lia.
        - intros Hpr. pose proof (Hfresh (start, 1) Hpr) as Hf. simpl in Hf. lia. }
      assert (Hnext_ge : S start <=
                 tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)).
      { destruct (build_tree_aux fuel' lo (S start) lvl) as [o0 | net root ports k]
          eqn:Eleft.
        - simpl. lia.
        - pose proof (build_tree_aux_spec fuel' lo (S start) lvl Hlo1 Hlo_fuel)
            as Hspec. rewrite Eleft in Hspec. simpl in Hspec.
          destruct Hspec as [_ [_ [_ [Hk _]]]]. simpl. lia. }
      assert (Hright : tree_child_wf
                (build_tree_aux fuel' hi
                   (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)
                (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                (start, 2) ctx).
      { apply (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                lvl ctx (start, 2)).
        - intros pr Hpr. pose proof (Hfresh pr Hpr) as Hf. lia.
        - exact Hnd.
        - exact Hhi1.
        - exact Hhi_fuel.
        - simpl. lia.
        - intros Hpr. pose proof (Hfresh (start, 2) Hpr) as Hf. simpl in Hf. lia. }
      apply (build_tree_node_wf lo hi start lvl ctx fallback
               (build_tree_aux fuel' lo (S start) lvl)
               (build_tree_aux fuel' hi
                  (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)).
      * exact Hfresh.
      * exact Hnd.
      * exact Hlo1.
      * exact Hhi1.
      * exact Hleft.
      * exact Hright.
      * destruct (build_tree_aux fuel' lo (S start) lvl) as [o0 | net root ports k]
          eqn:Eleft.
        -- exact I.
        -- pose proof (build_tree_aux_spec fuel' lo (S start) lvl Hlo1 Hlo_fuel)
             as Hspec. rewrite Eleft in Hspec. exact Hspec.
      * destruct (build_tree_aux fuel' hi
                   (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)
          as [o0 | net root ports k] eqn:Eright.
        -- exact I.
        -- pose proof (build_tree_aux_spec fuel' hi
                 (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                 lvl Hhi1 Hhi_fuel) as Hspec.
           rewrite Eright in Hspec. exact Hspec.
Qed.

(** [idx_link_wf] is monotone in the context: enlarging the context
    can only help the dangling-end disjunctions. *)
Lemma idx_link_wf_ctx_sub : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx ctx' : list port_ref) (a b p q : nat),
  idx_link_wf A Ar N ctx a b p q ->
  (forall pr, In pr ctx -> In pr ctx') ->
  idx_link_wf A Ar N ctx' a b p q.
Proof.
  intros A Ar N ctx ctx' a b p q H Hsub.
  destruct H as [Ha Hb Hpa Hpb].
  apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
  - destruct Ha as [H | H]; [left; exact H | right; apply Hsub; exact H].
  - destruct Hb as [H | H]; [left; exact H | right; apply Hsub; exact H].
  - exact Hpa.
  - exact Hpb.
Qed.

(** Widening the context of [idx_net_ok] preserves it. *)
Lemma idx_net_ok_widen_ctx : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx ctx' rem : list port_ref) (out : port_ref) (k k' : nat),
  idx_net_ok A Ar N ctx rem out k k' ->
  (forall pr, In pr ctx -> In pr ctx') ->
  idx_net_ok A Ar N ctx' rem out k k'.
Proof.
  intros A Ar N ctx ctx' rem out k k' H Hsub.
  destruct H as [Hrel Hnpu Hids Hkle Hctxp Hctxp' Houtv Hremfree Hremfresh
                 Hremnodup Houtnotin].
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - destruct Hrel as [Hids0 Hlinks Hports Hcanon Hends].
    apply (mkIdxRelWf _ _ _ _).
    + exact Hids0.
    + intros a b p q Hin.
      exact (idx_link_wf_ctx_sub _ _ _ _ _ a b p q (Hlinks a b p q Hin) Hsub).
    + exact Hports.
    + exact Hcanon.
    + exact Hends.
  - exact Hnpu.
  - exact Hids.
  - exact Hkle.
  - intros a b p q Hin Hna. apply Hsub. exact (Hctxp a b p q Hin Hna).
  - intros a b p q Hin Hnb. apply Hsub. exact (Hctxp' a b p q Hin Hnb).
  - destruct Houtv as [Hdisj Hbound]. split.
    + destruct Hdisj as [H | H]; [left; exact H | right; apply Hsub; exact H].
    + exact Hbound.
  - exact Hremfree.
  - exact Hremfresh.
  - exact Hremnodup.
  - exact Houtnotin.
Qed.

(** Joining two fragments that share the same context [ctx]: the
    right fragment's dangling ends are accounted for by [ctx]
    directly, so no freshness/cover side conditions are needed
    beyond id-disjointness and port-disjointness. *)
Lemma idx_join_net_ok_same_ctx : forall (A : Type) (Ar : A -> nat) (N1 N2 : Net A)
    (ctx rem1 rem2 : list port_ref) (out1 out2 : port_ref)
    (k k' k'' : nat),
  idx_net_ok A Ar N1 ctx rem1 out1 k k' ->
  idx_net_ok A Ar N2 ctx rem2 out2 k' k'' ->
  k <= k' ->
  ~ has_agent A N2 (fst out1) ->
  (forall a, has_agent A N1 a -> ~ has_agent A N2 a) ->
  (forall pr, In pr ctx -> ~ has_agent A N2 (fst pr)) ->
  (forall pr la, In pr ctx -> agent_label A N1 (fst pr) = Some la ->
     snd pr <= Ar la) ->
  (forall pr, port_used A N1 pr -> ~ port_used A N2 pr) ->
  (forall pr, In pr rem2 -> ~ port_used A N1 pr) ->
  ~ port_used A N2 out1 ->
  ~ In out1 rem2 ->
  idx_net_ok A Ar (join_g A N1 N2) ctx rem2 out1 k k''.
Proof.
  intros A Ar N1 N2 ctx rem1 rem2 out1 out2 k k' k''
         H1 H2 Hkk Hout1_not_N2 Hdisj Hctx_not_N2 Hctx_bound_N1
         Hports Hrem2_free1 Hnpu2 Hout_notin.
  destruct H1 as [Hrel1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1' Houtv1 Hremfree1
                  Hremfresh1 Hremnodup1 Houtnotin1].
  destruct H2 as [Hrel2 Hnpu2' Hids2 Hkle2 Hctxp2 Hctxp2' Houtv2 Hremfree2
                  Hremfresh2 Hremnodup2 Houtnotin2].
  destruct Hrel1 as [HidsN1 Hlinks1 Hinject1 Hcanon1 Hends1].
  destruct Hrel2 as [HidsN2 Hlinks2 Hinject2 Hcanon2 Hends2].
  apply (mkIdxNetOk _ _ _ _ _ _ _ _).
  - apply (mkIdxRelWf _ _ _ _).
    + simpl. rewrite map_app. apply NoDup_app.
      * exact HidsN1.
      * exact HidsN2.
      * intros a Ha Hb.
        assert (Hha1 : has_agent A N1 a)
          by (apply (proj2 (has_agent_In _ _ a)); exact Ha).
        exact (Hdisj a Hha1 (proj2 (has_agent_In _ _ a) Hb)).
    + intros a b p q Hin. unfold join_g in Hin. simpl in Hin.
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * destruct (Hlinks1 a b p q Hin) as [Ha Hb Hpa Hpb].
        apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
        -- destruct Ha as [Hh | Hc].
           ++ left. exact (has_agent_join_g_left _ _ _ _ Hh).
           ++ right. exact Hc.
        -- destruct Hb as [Hh | Hc].
           ++ left. exact (has_agent_join_g_left _ _ _ _ Hh).
           ++ right. exact Hc.
        -- intros la Hla. destruct (agent_label A N1 a) as [la0 | ] eqn:E1.
           ++ rewrite (agent_label_join_g_left _ _ _ _ la0 E1) in Hla.
              exact (Hpa la Hla).
           ++ exfalso. rewrite (agent_label_join_g_right _ _ _ _ E1) in Hla.
              assert (Hha : has_agent A N2 a)
                by (unfold has_agent; rewrite Hla; discriminate).
              assert (Hna : ~ has_agent A N1 a)
                by (intro Hc; unfold has_agent in Hc; exact (Hc E1)).
              exact (Hctx_not_N2 (a, p) (Hctxp1 a b p q Hin Hna) Hha).
        -- intros la Hla. destruct (agent_label A N1 b) as [la0 | ] eqn:E1.
           ++ rewrite (agent_label_join_g_left _ _ _ _ la0 E1) in Hla.
              exact (Hpb la Hla).
           ++ exfalso. rewrite (agent_label_join_g_right _ _ _ _ E1) in Hla.
              assert (Hha : has_agent A N2 b)
                by (unfold has_agent; rewrite Hla; discriminate).
              assert (Hnb : ~ has_agent A N1 b)
                by (intro Hc; unfold has_agent in Hc; exact (Hc E1)).
              exact (Hctx_not_N2 (b, q) (Hctxp1' a b p q Hin Hnb) Hha).
      * destruct (Hlinks2 a b p q Hin) as [Ha Hb Hpa Hpb].
        apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
        -- destruct Ha as [Hh | Hc].
           ++ left. exact (has_agent_join_g_right _ _ _ _ Hh).
           ++ right. exact Hc.
        -- destruct Hb as [Hh | Hc].
           ++ left. exact (has_agent_join_g_right _ _ _ _ Hh).
           ++ right. exact Hc.
        -- intros la Hla. destruct (agent_label A N2 a) as [la0 | ] eqn:E2.
           ++ assert (Hna1 : agent_label A N1 a = None).
              { destruct (agent_label A N1 a) as [la1 | ] eqn:E1; [| reflexivity].
                exfalso. apply (Hdisj a).
                - unfold has_agent. rewrite E1. discriminate.
                - unfold has_agent. rewrite E2. discriminate. }
              rewrite (agent_label_join_g_right _ _ _ _ Hna1) in Hla.
              rewrite E2 in Hla. exact (Hpa la Hla).
           ++ destruct (agent_label A N1 a) as [la0 | ] eqn:E1.
              ** rewrite (agent_label_join_g_left _ _ _ _ la0 E1) in Hla.
                 injection Hla as Heq. subst la.
                 assert (Hna : ~ has_agent A N2 a)
                   by (intro Hc; unfold has_agent in Hc; exact (Hc E2)).
                 exact (Hctx_bound_N1 (a, p) la0
                          (Hctxp2 a b p q Hin Hna) E1).
              ** exfalso. rewrite (agent_label_join_g_right _ _ _ _ E1) in Hla.
                 rewrite E2 in Hla. discriminate Hla.
        -- intros la Hla. destruct (agent_label A N2 b) as [la0 | ] eqn:E2.
           ++ assert (Hnb1 : agent_label A N1 b = None).
              { destruct (agent_label A N1 b) as [la1 | ] eqn:E1; [| reflexivity].
                exfalso. apply (Hdisj b).
                - unfold has_agent. rewrite E1. discriminate.
                - unfold has_agent. rewrite E2. discriminate. }
              rewrite (agent_label_join_g_right _ _ _ _ Hnb1) in Hla.
              rewrite E2 in Hla. exact (Hpb la Hla).
           ++ destruct (agent_label A N1 b) as [la0 | ] eqn:E1.
              ** rewrite (agent_label_join_g_left _ _ _ _ la0 E1) in Hla.
                 injection Hla as Heq. subst la.
                 assert (Hnb : ~ has_agent A N2 b)
                   by (intro Hc; unfold has_agent in Hc; exact (Hc E2)).
                 exact (Hctx_bound_N1 (b, q) la0
                          (Hctxp2' a b p q Hin Hnb) E1).
              ** exfalso. rewrite (agent_label_join_g_right _ _ _ _ E1) in Hla.
                 rewrite E2 in Hla. discriminate Hla.
    + intros pr l1 l2 Hl1 Hl2 Hne Hboth. unfold join_g in Hl1, Hl2.
      simpl in Hl1, Hl2. apply in_app_or in Hl1. apply in_app_or in Hl2.
      destruct Hl1 as [Hl1 | Hl1]; destruct Hl2 as [Hl2 | Hl2].
      * exact (Hinject1 pr l1 l2 Hl1 Hl2 Hne Hboth).
      * assert (Hpu1 : port_used A N1 pr) by (exists l1; split; [exact Hl1 | tauto]).
        assert (Hpu2 : port_used A N2 pr) by (exists l2; split; [exact Hl2 | tauto]).
        exact (Hports pr Hpu1 Hpu2).
      * assert (Hpu1 : port_used A N1 pr) by (exists l2; split; [exact Hl2 | tauto]).
        assert (Hpu2 : port_used A N2 pr) by (exists l1; split; [exact Hl1 | tauto]).
        exact (Hports pr Hpu1 Hpu2).
      * exact (Hinject2 pr l1 l2 Hl1 Hl2 Hne Hboth).
    + intros l Hl. unfold join_g in Hl. simpl in Hl.
      apply in_app_or in Hl. destruct Hl as [Hl | Hl].
      * exact (Hcanon1 l Hl).
      * exact (Hcanon2 l Hl).
    + intros l Hl. unfold join_g in Hl. simpl in Hl.
      apply in_app_or in Hl. destruct Hl as [Hl | Hl].
      * exact (Hends1 l Hl).
      * exact (Hends2 l Hl).
  - intro Hpu. apply (proj1 (port_used_join_g A N1 N2 out1)) in Hpu.
    destruct Hpu as [Hpu | Hpu]; [exact (Hnpu1 Hpu) | exact (Hnpu2 Hpu)].
  - intros a Ha. apply (proj1 (has_agent_In _ _ a)) in Ha.
    unfold join_g in Ha. simpl in Ha. rewrite map_app in Ha.
    apply in_app_or in Ha. destruct Ha as [Ha | Ha].
    + assert (Hha : has_agent A N1 a) by (apply (proj2 (has_agent_In _ _ a)); exact Ha).
      pose proof (Hids1 a Hha) as Hr. lia.
    + assert (Hha : has_agent A N2 a) by (apply (proj2 (has_agent_In _ _ a)); exact Ha).
      pose proof (Hids2 a Hha) as Hr. lia.
  - lia.
  - intros a b p q Hin Hna. unfold join_g in Hin. simpl in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (Hna1 : ~ has_agent A N1 a).
      { intro Hh. apply Hna. exact (has_agent_join_g_left _ _ _ _ Hh). }
      exact (Hctxp1 a b p q Hin Hna1).
    + assert (Hna2 : ~ has_agent A N2 a).
      { intro Hh. apply Hna. exact (has_agent_join_g_right _ _ _ _ Hh). }
      exact (Hctxp2 a b p q Hin Hna2).
  - intros a b p q Hin Hnb. unfold join_g in Hin. simpl in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + assert (Hnb1 : ~ has_agent A N1 b).
      { intro Hh. apply Hnb. exact (has_agent_join_g_left _ _ _ _ Hh). }
      exact (Hctxp1' a b p q Hin Hnb1).
    + assert (Hnb2 : ~ has_agent A N2 b).
      { intro Hh. apply Hnb. exact (has_agent_join_g_right _ _ _ _ Hh). }
      exact (Hctxp2' a b p q Hin Hnb2).
  - destruct Houtv1 as [Hdisj0 Hbound]. split.
    + destruct Hdisj0 as [Hh | Hin].
      * left. exact (has_agent_join_g_left _ _ _ _ Hh).
      * right. exact Hin.
    + intros la Hla. destruct (agent_label A N1 (fst out1)) as [la0 | ] eqn:E1.
      * rewrite (agent_label_join_g_left _ _ _ _ la0 E1) in Hla.
        exact (Hbound la Hla).
      * exfalso. rewrite (agent_label_join_g_right _ _ _ _ E1) in Hla.
        assert (Hha : has_agent A N2 (fst out1))
          by (unfold has_agent; rewrite Hla; discriminate).
        exact (Hout1_not_N2 Hha).
  - intros pr Hpr Hpu. apply (proj1 (port_used_join_g A N1 N2 pr)) in Hpu.
    destruct Hpu as [Hpu | Hpu].
    + exact (Hrem2_free1 pr Hpr Hpu).
    + exact (Hremfree2 pr Hpr Hpu).
  - exact Hremfresh2.
  - exact Hremnodup2.
  - exact Hout_notin.
Qed.


Lemma idx_add_link_net_ok_mk : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx rem : list port_ref) (out out' p1 p2 : port_ref) (k k' : nat),
  idx_net_ok A Ar N ctx rem out k k' ->
  (has_agent A N (fst p1) \/ In p1 ctx) ->
  (has_agent A N (fst p2) \/ In p2 ctx) ->
  (forall la, agent_label A N (fst p1) = Some la -> snd p1 <= Ar la) ->
  (forall la, agent_label A N (fst p2) = Some la -> snd p2 <= Ar la) ->
  ~ port_used A N p1 -> ~ port_used A N p2 ->
  p1 <> p2 ->
  (forall pr, In pr rem -> ~ link_end (mk_link p1 p2) pr) ->
  ~ port_used A (add_link_g A N (mk_link p1 p2)) out' ->
  ((has_agent A (add_link_g A N (mk_link p1 p2)) (fst out') \/ In out' ctx) /\
   (forall la, agent_label A (add_link_g A N (mk_link p1 p2)) (fst out') = Some la ->
     snd out' <= Ar la)) ->
  ~ In out' rem ->
  idx_net_ok A Ar (add_link_g A N (mk_link p1 p2)) ctx rem out' k k'.
Proof.
  intros A Ar N ctx rem out out' p1 p2 k k'
         Hok Hp1v Hp2v Hp1b Hp2b Hpf1 Hpf2 Hdiff Hrem_not_end Hout_free Hout_valid Hout_notin.
  destruct p1 as [a1 p1']; destruct p2 as [a2 p2'].
  destruct (PortRefOrder.leb (a1, p1') (a2, p2')) eqn:E.
  - assert (Hcanon : ((a1, p1'), (a2, p2')) =
                     mk_link (a1, p1') (a2, p2'))
      by (unfold mk_link; rewrite E; reflexivity).
    assert (Hrem' : forall pr, In pr rem -> ~ link_end ((a1, p1'), (a2, p2')) pr).
    { intros pr Hpr Hle. apply (Hrem_not_end pr Hpr).
      unfold mk_link. rewrite E. exact Hle. }
    rewrite <- Hcanon in Hout_free, Hout_valid |- *.
    apply (idx_add_link_net_ok A Ar N ctx rem out out' k k' a1 a2 p1' p2' Hok).
    + apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
      * exact Hp1v.
      * exact Hp2v.
      * exact Hp1b.
      * exact Hp2b.
    + exact Hpf1.
    + exact Hpf2.
    + exact Hdiff.
    + exact Hcanon.
    + exact Hrem'.
    + exact Hout_free.
    + exact Hout_valid.
    + exact Hout_notin.
  - assert (Hcanon : ((a2, p2'), (a1, p1')) =
                     mk_link (a1, p1') (a2, p2'))
      by (unfold mk_link; rewrite E; reflexivity).
    assert (Hrem' : forall pr, In pr rem -> ~ link_end ((a2, p2'), (a1, p1')) pr).
    { intros pr Hpr Hle. apply (Hrem_not_end pr Hpr).
      unfold mk_link. rewrite E. exact Hle. }
    rewrite <- Hcanon in Hout_free, Hout_valid |- *.
    apply (idx_add_link_net_ok A Ar N ctx rem out out' k k' a2 a1 p2' p1' Hok).
    + apply (mkIdxLinkWf _ _ _ _ _ _ _ _).
      * exact Hp2v.
      * exact Hp1v.
      * exact Hp2b.
      * exact Hp1b.
    + exact Hpf2.
    + exact Hpf1.
    + intro Heq. apply Hdiff. symmetry. exact Heq.
    + rewrite (mk_link_comm _ _). exact Hcanon.
    + exact Hrem'.
    + exact Hout_free.
    + exact Hout_valid.
    + exact Hout_notin.
Qed.

(** The entry at the dropped index is the tail of the original entry. *)
Lemma idx_drop_head_nth_eq : forall (ctx : list (list port_ref)) (n : nat),
  nth_entry (idx_drop_head ctx n) n = tl (nth_entry ctx n).
Proof.
  induction ctx as [| l rest IH]; intros n; destruct n as [| n']; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (IH n').
Qed.

(** Entries other than the dropped index are unchanged. *)
Lemma idx_drop_head_nth_ne : forall (ctx : list (list port_ref)) (n i : nat),
  i <> n -> nth_entry (idx_drop_head ctx n) i = nth_entry ctx i.
Proof.
  induction ctx as [| l rest IH]; intros n i Hne;
  destruct n as [| n']; destruct i as [| i']; simpl; try lia; try reflexivity.
  exact (IH n' i' ltac:(intro Heq; apply Hne; f_equal; exact Heq)).
Qed.

(** A [Ref] consumes the head of one context entry: the empty net
    is well-formed with the head as output and the remaining
    context as [rem]. *)
Lemma idx_net_ok_ref : forall (n : nat) (ctx : list (list port_ref)) (k : nat),
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  1 <= length (nth_entry ctx n) ->
  idx_net_ok idx_agent idx_arity (mkNet nil nil) (flat_ctx ctx)
    (flat_ctx (idx_drop_head ctx n)) (hd (k, 0) (nth_entry ctx n)) k k.
Proof.
  intros n ctx k Hfresh Hnd Hlen.
  destruct (nth_entry ctx n) as [| h t] eqn:E.
  - simpl in Hlen. lia.
  - apply (mkIdxNetOk _ _ _ _ _ _ _ _).
    + apply (mkIdxRelWf _ _ _ _).
      * constructor.
      * intros a b p q Hin. simpl in Hin. contradiction.
      * intros pr l1 l2 Hl1 Hl2 Hne Hboth. simpl in Hl1. contradiction.
      * intros l Hl. simpl in Hl. contradiction.
      * intros l Hl. simpl in Hl. contradiction.
    + intros [l [Hl _]]. simpl in Hl. contradiction.
    + intros a Ha. exfalso. unfold has_agent, agent_label in Ha. simpl in Ha.
      apply Ha. reflexivity.
    + lia.
    + intros a b p q Hin Hna. simpl in Hin. contradiction.
    + intros a b p q Hin Hnb. simpl in Hin. contradiction.
    + split.
      * right. simpl. apply (nth_entry_in_flat_ctx ctx n h).
        rewrite E. left. reflexivity.
      * intros la Hla. simpl in Hla. discriminate.
    + intros pr Hpr Hpu. destruct Hpu as [l [Hl _]]. simpl in Hl. contradiction.
    + intros pr Hpr. destruct (flat_ctx_entry_in (idx_drop_head ctx n) pr Hpr)
        as [i Hi]. rewrite (idx_drop_head_nth ctx n i) in Hi.
        apply skipn_in in Hi. apply Hfresh.
        apply (nth_entry_in_flat_ctx ctx i pr). exact Hi.
    + exact (idx_drop_head_flat_nodup ctx n Hnd).
    + simpl. intros Hin.
      destruct (flat_ctx_entry_in (idx_drop_head ctx n) h Hin) as [i Hi].
      destruct (Nat.eq_dec i n) as [Heq | Hne].
      * subst i. rewrite idx_drop_head_nth_eq in Hi. rewrite E in Hi. simpl in Hi.
        pose proof (flat_ctx_nodup_entry ctx n Hnd) as Hndh.
        rewrite E in Hndh.
        apply NoDup_cons_iff in Hndh. destruct Hndh as [Hnotin _].
        exact (Hnotin Hi).
      * rewrite (idx_drop_head_nth_ne ctx n i Hne) in Hi.
        assert (Hhn : In h (nth_entry ctx n)) by (rewrite E; left; reflexivity).
        exact (flat_ctx_nodup_entry_disjoint ctx i n h Hnd Hne Hi Hhn).
Qed.

(** Every port of a node tree names an agent present in the tree
    net: a leaf child contributes the fallback port of its parent,
    and a node child contributes its own ports. *)
Lemma build_tree_aux_ports_has_agent : forall fuel occs start lvl,
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes net root ports k =>
      forall p, In p ports -> has_agent idx_agent net (fst p)
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl H1 Hle.
  - exfalso. lia.
  - destruct occs as [| o [| o2 rest]].
    + exfalso. simpl in H1. lia.
    + simpl. exact I.
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux]. rewrite Hsplit. cbn.
      assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2).
      { pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hhi_len : length hi =
                        length (o :: o2 :: rest) - length (o :: o2 :: rest) / 2).
      { pose proof (split_half_snd_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hlo1 : 1 <= length lo).
      { rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
      assert (Hhi1 : 1 <= length hi).
      { rewrite Hhi_len. pose proof (div2_ge_1 (length (o :: o2 :: rest)) Hlen2) as Hg.
        pose proof (Nat.div_mod_eq (length (o :: o2 :: rest)) 2) as Hdm.
        pose proof (Nat.mod_upper_bound (length (o :: o2 :: rest)) 2
                      ltac:(discriminate)) as Hb. lia. }
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      pose proof (IH lo (S start) lvl Hlo1 Hlo_fuel) as HL.
      pose proof (IH hi
                    (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                    lvl Hhi1 Hhi_fuel) as HR.
      destruct (build_tree_aux fuel' lo (S start) lvl) as
        [lo_occ | netL rootL portsL kL] eqn:Eleft.
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (LeafRes lo_occ) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- simpl. intros p Hp. simpl in Hp.
           destruct Hp as [Heq | [Heq | Hp]]; try contradiction; subst p.
           ++ apply (proj2 (has_agent_In _ _ (fst (start, 1)))). simpl. left. reflexivity.
           ++ apply (proj2 (has_agent_In _ _ (fst (start, 2)))). simpl. left. reflexivity.
        -- simpl. intros p Hp. simpl in Hp.
           destruct Hp as [Heq | Hp].
           ++ subst p. apply (proj2 (has_agent_In _ _ (fst (start, 1)))). simpl. left. reflexivity.
           ++ apply (proj2 (has_agent_In _ _ (fst p))). simpl.
              right. exact (proj1 (has_agent_In _ _ (fst p)) (HR p Hp)).
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (NodeRes netL rootL portsL kL) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- simpl. intros p Hp. apply in_app_or in Hp.
           destruct Hp as [Hp | Hp].
           ++ apply (proj2 (has_agent_In _ _ (fst p))). simpl.
              right. rewrite app_nil_r.
              exact (proj1 (has_agent_In _ _ (fst p)) (HL p Hp)).
           ++ simpl in Hp. destruct Hp as [Heq | Hp]; try contradiction; subst p.
              apply (proj2 (has_agent_In _ _ (fst (start, 2)))). simpl. left. reflexivity.
        -- simpl. intros p Hp. apply in_app_or in Hp.
           destruct Hp as [Hp | Hp].
           ++ apply (proj2 (has_agent_In _ _ (fst p))). simpl.
              right. rewrite map_app. apply in_or_app. left.
              exact (proj1 (has_agent_In _ _ (fst p)) (HL p Hp)).
           ++ apply (proj2 (has_agent_In _ _ (fst p))). simpl.
              right. rewrite map_app. apply in_or_app. right.
              exact (proj1 (has_agent_In _ _ (fst p)) (HR p Hp)).
Qed.

(** Wrapper of [build_tree_aux_ports_has_agent] for [build_tree]. *)
Lemma build_tree_ports_has_agent : forall occs start lvl,
  1 <= length occs ->
  match build_tree occs start lvl with
  | LeafRes _ => True
  | NodeRes net root ports k =>
      forall p, In p ports -> has_agent idx_agent net (fst p)
  end.
Proof.
  intros occs start lvl H1. unfold build_tree.
  exact (build_tree_aux_ports_has_agent (length occs) occs start lvl H1 (le_n _)).
Qed.

(** Conversion twins of the generic lookup lemmas for the [idx_*]
    assembly operations, whose bodies are definitionally the generic
    ones. *)
Lemma has_agent_idx_add_link : forall (N : Net idx_agent)
    (l : port_ref * port_ref) (a : nat),
  has_agent idx_agent N a -> has_agent idx_agent (idx_add_link N l) a.
Proof. intros N l a H. exact (proj2 (has_agent_add_link_g idx_agent N l a) H). Qed.

Lemma has_agent_idx_add_agent_self : forall (N : Net idx_agent)
    (a : nat) (lbl : idx_agent),
  has_agent idx_agent (idx_add_agent N a lbl) a.
Proof. intros N a lbl. exact (has_agent_add_agent_g_self idx_agent N a lbl). Qed.

Lemma has_agent_idx_add_agent : forall (N : Net idx_agent)
    (a a' : nat) (lbl : idx_agent),
  has_agent idx_agent N a' -> has_agent idx_agent (idx_add_agent N a lbl) a'.
Proof. intros N a a' lbl H. exact (has_agent_add_agent_g idx_agent N a a' lbl H). Qed.

(** The output of an encoding is always a valid port: either an
    agent present in the net, or a port of the initial context, and
    its port number is within the arity of the agent that owns it. *)
Lemma idx_enc_out_valid (t : lambda) (ctx : list (list port_ref)) (k lvl : nat)
    (Hadequate : ctx_adequate t ctx) (Hrange : idx_in_range t (length ctx)) :
  let r := encode_aux t ctx k lvl in
  (has_agent idx_agent (enc_net r) (fst (enc_out r))
   \/ In (enc_out r) (flat_ctx ctx))
  /\ (forall la, agent_label idx_agent (enc_net r) (fst (enc_out r)) = Some la
        -> snd (enc_out r) <= idx_arity la).
Proof.
  destruct t as [n | body | f a].
  - simpl. destruct (nth_entry ctx n) as [| h t] eqn:E.
    + exfalso. specialize (Hadequate n Hrange). rewrite E in Hadequate.
      simpl in Hadequate. rewrite Nat.eqb_refl in Hadequate. lia.
    + split.
      * right. simpl. apply (nth_entry_in_flat_ctx ctx n h). rewrite E. left. reflexivity.
      * intros la Hla. simpl in Hla. discriminate.
  - cbn [encode_aux].
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl.
    + split.
      * left. apply has_agent_idx_add_link. apply has_agent_idx_add_link.
        apply has_agent_idx_add_agent_self.
      * intros la Hla.
        rewrite agent_label_add_link_g in Hla.
        rewrite agent_label_add_link_g in Hla.
        rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. simpl. lia.
    + split.
      * left. apply has_agent_idx_add_link. apply has_agent_idx_add_agent_self.
      * intros la Hla.
        rewrite agent_label_add_link_g in Hla.
        rewrite agent_label_add_agent_g_self in Hla.
        injection Hla as Heq. subst la. simpl. lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl)
        as [lo_occ | tnet troot tports tk].
      * simpl. split.
        -- left. apply has_agent_idx_add_link. apply has_agent_idx_add_agent_self.
        -- intros la Hla.
           rewrite agent_label_add_link_g in Hla.
           rewrite agent_label_add_agent_g_self in Hla.
           injection Hla as Heq. subst la. simpl. lia.
      * simpl. split.
        -- left. apply has_agent_idx_add_link. apply has_agent_idx_add_link.
           apply has_agent_idx_add_agent_self.
        -- intros la Hla.
           rewrite agent_label_add_link_g in Hla.
           rewrite agent_label_add_link_g in Hla.
           rewrite agent_label_add_agent_g_self in Hla.
           injection Hla as Heq. subst la. simpl. lia.
  - simpl. split.
    + left. apply has_agent_idx_add_link. apply has_agent_idx_add_link.
      apply has_agent_idx_add_agent_self.
    + intros la Hla.
      rewrite agent_label_add_link_g in Hla.
      rewrite agent_label_add_link_g in Hla.
      rewrite agent_label_add_agent_g_self in Hla.
      injection Hla as Heq. subst la. simpl. lia.
Qed.

(** A used port is an end of a link, so its validity is accounted by
    the net's context or by the agent owning it. *)
Lemma idx_net_ok_port_used_end : forall (A : Type) (Ar : A -> nat) (N : Net A)
    (ctx rem : list port_ref) (out : port_ref) (k k' : nat) (pr : port_ref),
  idx_net_ok A Ar N ctx rem out k k' -> port_used A N pr ->
  (exists la, agent_label A N (fst pr) = Some la /\ snd pr <= Ar la) \/ In pr ctx.
Proof.
  intros A Ar N ctx rem out k k' pr Hok Hpu.
  destruct Hpu as [l [Hl Hle]]. destruct l as [[a p] [b q]].
  assert (Hlw : idx_link_wf A Ar N ctx a b p q).
  { exact (idx_rwf_links _ _ _ _ (nok_rel _ _ _ _ _ _ _ _ Hok) a b p q Hl). }
  unfold link_end in Hle. simpl in Hle. destruct Hlw as [Ha Hb Hpa Hpb].
  destruct Hle as [Heq | Heq]; subst pr.
  - destruct Ha as [Hh | Hin].
    + left. destruct (agent_label A N a) as [la | ] eqn:Ea.
      * exists la. split.
        -- change (fst (a, p)) with a. exact Ea.
        -- change (snd (a, p)) with p. exact (Hpa la eq_refl).
      * exfalso. unfold has_agent in Hh. exact (Hh Ea).
    + right. exact Hin.
  - destruct Hb as [Hh | Hin].
    + left. destruct (agent_label A N b) as [la | ] eqn:Ea.
      * exists la. split.
        -- change (fst (b, q)) with b. exact Ea.
        -- change (snd (b, q)) with q. exact (Hpb la eq_refl).
      * exfalso. unfold has_agent in Hh. exact (Hh Ea).
    + right. exact Hin.
Qed.

(** A port surviving in the remaining context came either from the
    pushed entry or from some original entry. *)
Lemma idx_enc_ctx_entry_fst : forall t ctx0 ctx k lvl pr,
  In pr (flat_ctx (enc_ctx (encode_aux t (ctx0 :: ctx) k lvl))) ->
  In pr ctx0 \/ exists i, In pr (nth_entry ctx i).
Proof.
  intros t ctx0 ctx k lvl pr Hin.
  destruct (flat_ctx_entry_in (enc_ctx (encode_aux t (ctx0 :: ctx) k lvl)) pr Hin)
    as [i Hi].
  rewrite (idx_encode_aux_consume t (ctx0 :: ctx) k lvl i) in Hi.
  apply skipn_in in Hi. destruct i as [| i']; simpl in Hi.
  - left. exact Hi.
  - right. exists i'. exact Hi.
Qed.

(** The net-only bundle of the encoding invariant: encoding preserves
    [idx_net_ok] with the flattened initial context as the dangling-end
    account and the flattened remaining context as the free remainder. *)
Lemma idx_encode_aux_net_ok : forall t ctx k lvl,
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate t ctx -> idx_in_range t (length ctx) ->
  let r := encode_aux t ctx k lvl in
  idx_net_ok idx_agent idx_arity (enc_net r) (flat_ctx ctx)
             (flat_ctx (enc_ctx r)) (enc_out r) k (enc_k r).
Proof.
  intros t. induction t as [n | body IH | f IHf a IHa]; intros ctx k lvl Hfresh Hnd Hadequate Hrange.
  - simpl. apply (idx_net_ok_ref n ctx k Hfresh Hnd).
    specialize (Hadequate n Hrange). simpl in Hadequate. rewrite Nat.eqb_refl in Hadequate. lia.
  - cbn [encode_aux].
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl.
    + assert (Hfr : idx_ctx_fresh (nil :: ctx) (S k)).
      { intros pr Hin. apply (proj1 (in_flat_ctx_cons nil ctx pr)) in Hin.
        destruct Hin as [Hin | Hin]; [contradiction |].
        specialize (Hfresh pr Hin). lia. }
      assert (Hnd' : idx_ctx_nodup (nil :: ctx)).
      { unfold idx_ctx_nodup in *. change (flat_ctx (nil :: ctx)) with (flat_ctx ctx). exact Hnd. }
      assert (Hadequate' : ctx_adequate body (nil :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl nil).
        - exact (eq_sym Hlen).
        - exact Hadequate. }
      assert (Hrange' : idx_in_range body (length (nil :: ctx))).
      { simpl. exact Hrange. }
      pose proof (IH (nil :: ctx) (S k) lvl Hfr Hnd' Hadequate' Hrange') as Hrb.
      destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hrb. simpl.
      change (flat_ctx (nil :: ctx)) with (flat_ctx ctx) in Hrb.
      assert (Hkb : S k <= kb).
      { pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as H. rewrite Hb in H. simpl in H. exact H. }
      assert (Hout_lt : fst outb < kb).
      { apply (idx_net_ok_out_fst_lt _ _ _ _ _ _ _ _ Hrb). exact Hfr. }
      assert (Hout_ne_k : fst outb <> k).
      { intro Heq. destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [[Hh | Hin] _].
        - pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb (fst outb) Hh) as Hr. lia.
        - specialize (Hfresh outb Hin). lia. }
      assert (Hout_ne_kb : fst outb <> kb).
      { intro Heq. destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [[Hh | Hin] _].
        - pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb (fst outb) Hh) as Hr. lia.
        - specialize (Hfresh outb Hin). lia. }
      assert (Hk0_notin : ~ In (k, 0) (flat_ctx ctxb)).
      { intro Hin. assert (Hin' : In (k, 0) (flat_ctx (enc_ctx (encode_aux body (nil :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body nil ctx (S k) lvl (k, 0) Hin') as [H1 | [i Hi]].
        - contradiction.
        - specialize (Hfresh (k, 0) (nth_entry_in_flat_ctx ctx i (k, 0) Hi)). simpl in Hfresh. lia. }
      assert (Hk1_notin : ~ In (k, 1) (flat_ctx ctxb)).
      { intro Hin. assert (Hin' : In (k, 1) (flat_ctx (enc_ctx (encode_aux body (nil :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body nil ctx (S k) lvl (k, 1) Hin') as [H1 | [i Hi]].
        - contradiction.
        - specialize (Hfresh (k, 1) (nth_entry_in_flat_ctx ctx i (k, 1) Hi)). simpl in Hfresh. lia. }
      assert (Hk2_notin : ~ In (k, 2) (flat_ctx ctxb)).
      { intro Hin. assert (Hin' : In (k, 2) (flat_ctx (enc_ctx (encode_aux body (nil :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body nil ctx (S k) lvl (k, 2) Hin') as [H1 | [i Hi]].
        - contradiction.
        - specialize (Hfresh (k, 2) (nth_entry_in_flat_ctx ctx i (k, 2) Hi)). simpl in Hfresh. lia. }
      assert (Hkb0_notin : ~ In (kb, 0) (flat_ctx ctxb)).
      { intro Hin. assert (Hin' : In (kb, 0) (flat_ctx (enc_ctx (encode_aux body (nil :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body nil ctx (S k) lvl (kb, 0) Hin') as [H1 | [i Hi]].
        - contradiction.
        - specialize (Hfresh (kb, 0) (nth_entry_in_flat_ctx ctx i (kb, 0) Hi)). simpl in Hfresh. lia. }
      assert (Hadd1 : idx_net_ok idx_agent idx_arity (add_agent_g idx_agent netb kb IE) (flat_ctx ctx) (flat_ctx (tl ctxb)) outb (S k) (S kb)).
      { apply (idx_net_ok_add_agent_gen idx_agent idx_arity netb (flat_ctx ctx) (flat_ctx ctx) (flat_ctx ctxb) (flat_ctx (tl ctxb)) outb outb (S k) kb kb IE (S k) (S kb) Hrb).
        - intro Hh. pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb kb Hh) as Hr. lia.
        - intros p Hin. specialize (Hfresh (kb, p) Hin). simpl in Hfresh. lia.
        - intros pr Hpr _ _. exact Hpr.
        - exact (nok_npu _ _ _ _ _ _ _ _ Hrb).
        - split.
          + destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [[Hh | Hin] _].
            * left. exact (has_agent_add_agent_g idx_agent netb kb (fst outb) IE Hh).
            * right. exact Hin.
          + intros la Hla. assert (Hne : Nat.eqb kb (fst outb) = false).
            { apply Nat.eqb_neq. intro Heq. apply Hout_ne_kb. symmetry. exact Heq. }
            rewrite (agent_label_add_agent_g idx_agent netb kb (fst outb) IE Hne) in Hla.
            destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [_ Hbd]. exact (Hbd la Hla).
        - intros pr Hpr Hpu. apply (nok_rem_free _ _ _ _ _ _ _ _ Hrb pr).
          + exact (flat_ctx_tl_in ctxb pr Hpr).
          + exact Hpu.
        - intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hrb pr (flat_ctx_tl_in ctxb pr Hpr)) as Hf. lia.
        - exact (flat_ctx_tl_nodup ctxb (nok_rem_nodup _ _ _ _ _ _ _ _ Hrb)).
        - intro Hin. apply (nok_out_notin_rem _ _ _ _ _ _ _ _ Hrb). exact (flat_ctx_tl_in ctxb outb Hin).
        - split; lia.
        - intros a Ha. lia.
        - lia.
        - lia. }
      assert (Hadd2 : idx_net_ok idx_agent idx_arity (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k (S kb)).
      { apply (idx_net_ok_add_agent_gen idx_agent idx_arity (add_agent_g idx_agent netb kb IE) (flat_ctx ctx) (flat_ctx ctx) (flat_ctx (tl ctxb)) (flat_ctx (tl ctxb)) outb (k, 0) (S k) (S kb) k IA k (S kb) Hadd1).
        - intro Hh. destruct (Nat.eqb k kb) eqn:E.
          + apply (proj1 (Nat.eqb_eq k kb)) in E. lia.
          + assert (Hne : Nat.eqb kb k = false) by (rewrite Nat.eqb_sym; exact E).
            assert (Hha : has_agent idx_agent netb k).
            { unfold has_agent in *. rewrite (agent_label_add_agent_g idx_agent netb kb k IE Hne) in Hh. exact Hh. }
            pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb k Hha) as Hr. lia.
        - intros p Hin. specialize (Hfresh (k, p) Hin). simpl in Hfresh. lia.
        - intros pr Hpr _ _. exact Hpr.
        - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent netb kb IE (k, 0))) in Hpu.
          destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 0) Hrb Hpu) as [[la [Hla _]] | Hin].
          + pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
          + specialize (Hfresh (k, 0) Hin). simpl in Hfresh. lia.
        - split.
          + left. apply has_agent_add_agent_g_self.
          + intros la Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros pr Hpr Hpu. apply (nok_rem_free _ _ _ _ _ _ _ _ Hadd1 pr Hpr Hpu).
        - intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hadd1 pr Hpr) as Hf. lia.
        - exact (nok_rem_nodup _ _ _ _ _ _ _ _ Hadd1).
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin).
        - split; lia.
        - intros a Ha. lia.
        - lia.
        - lia. }
      assert (Hl1 : idx_net_ok idx_agent idx_arity (add_link_g idx_agent (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (mk_link (k, 1) outb)) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k (S kb)).
      { apply (idx_add_link_net_ok_mk idx_agent idx_arity _ (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) (k, 0) (k, 1) outb k (S kb) Hadd2).
        - left. change (fst (k, 1)) with k. apply has_agent_add_agent_g_self.
        - destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [[Hh | Hin] _].
          + left. exact (has_agent_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k (fst outb) IA (has_agent_add_agent_g idx_agent netb kb (fst outb) IE Hh)).
          + right. exact Hin.
        - intros la Hla. change (fst (k, 1)) with k in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros la Hla.
          assert (Hne1 : Nat.eqb k (fst outb) = false).
          { apply Nat.eqb_neq. intro Heq. apply Hout_ne_k. symmetry. exact Heq. }
          rewrite (agent_label_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k (fst outb) IA Hne1) in Hla.
          assert (Hne2 : Nat.eqb kb (fst outb) = false).
          { apply Nat.eqb_neq. intro Heq. apply Hout_ne_kb. symmetry. exact Heq. }
          rewrite (agent_label_add_agent_g idx_agent netb kb (fst outb) IE Hne2) in Hla.
          destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [_ Hbd]. exact (Hbd la Hla).
        - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA (k, 1))) in Hpu.
          apply (proj1 (port_used_add_agent_g idx_agent netb kb IE (k, 1))) in Hpu.
          destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 1) Hrb Hpu) as [[la [Hla _]] | Hin].
          + pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
          + specialize (Hfresh (k, 1) Hin). simpl in Hfresh. lia.
        - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA outb)) in Hpu.
          apply (proj1 (port_used_add_agent_g idx_agent netb kb IE outb)) in Hpu.
          exact (nok_npu _ _ _ _ _ _ _ _ Hrb Hpu).
        - intro Heq. assert (Heq' : fst outb = k) by (rewrite <- Heq; reflexivity). lia.
        - intros pr Hpr Hle. unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
          + destruct Hle as [Heq | Heq].
            * subst pr. apply Hk1_notin. exact (flat_ctx_tl_in ctxb (k, 1) Hpr).
            * subst pr. apply (nok_out_notin_rem _ _ _ _ _ _ _ _ Hrb). exact (flat_ctx_tl_in ctxb outb Hpr).
          + destruct Hle as [Heq | Heq].
            * subst pr. apply (nok_out_notin_rem _ _ _ _ _ _ _ _ Hrb). exact (flat_ctx_tl_in ctxb outb Hpr).
            * subst pr. apply Hk1_notin. exact (flat_ctx_tl_in ctxb (k, 1) Hpr).
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 1) outb) (k, 0))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; try discriminate. apply (f_equal fst) in Heq. simpl in Heq. lia.
            * destruct Hle as [Heq | Heq]; try discriminate. apply (f_equal fst) in Heq. simpl in Heq. lia.
          + exact (nok_npu _ _ _ _ _ _ _ _ Hadd2 Hpu).
        - split.
          + left. change (fst (k, 0)) with k. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (mk_link (k, 1) outb) k)). apply has_agent_add_agent_g_self.
          + intros la Hla. change (fst (k, 0)) with k in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin). }
      assert (Hl2 : idx_net_ok idx_agent idx_arity (add_link_g idx_agent (add_link_g idx_agent (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (mk_link (k, 1) outb)) (mk_link (k, 2) (kb, 0))) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k (S kb)).
      { apply (idx_add_link_net_ok_mk idx_agent idx_arity _ (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) (k, 0) (k, 2) (kb, 0) k (S kb) Hl1).
        - left. change (fst (k, 2)) with k. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (mk_link (k, 1) outb) k)). apply has_agent_add_agent_g_self.
        - left. change (fst (kb, 0)) with kb.
          apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (mk_link (k, 1) outb) kb)).
          apply (has_agent_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k kb IA).
          apply has_agent_add_agent_g_self.
        - intros la Hla. change (fst (k, 2)) with k in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros la Hla. change (fst (kb, 0)) with kb in Hla.
          rewrite agent_label_add_link_g in Hla.
          assert (Hne1 : Nat.eqb k kb = false).
          { apply Nat.eqb_neq. intro Heq. subst k. lia. }
          rewrite (agent_label_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k kb IA Hne1) in Hla.
          rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 1) outb) (k, 2))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; try discriminate. apply (f_equal fst) in Heq. simpl in Heq. lia.
            * destruct Hle as [Heq | Heq]; try discriminate. apply (f_equal fst) in Heq. simpl in Heq. lia.
          + apply (proj1 (port_used_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA (k, 2))) in Hpu.
            apply (proj1 (port_used_add_agent_g idx_agent netb kb IE (k, 2))) in Hpu.
            destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 2) Hrb Hpu) as [[la [Hla _]] | Hin].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            * specialize (Hfresh (k, 2) Hin). simpl in Hfresh. lia.
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 1) outb) (kb, 0))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; apply (f_equal fst) in Heq; simpl in Heq; lia.
            * destruct Hle as [Heq | Heq]; apply (f_equal fst) in Heq; simpl in Heq; lia.
          + apply (proj1 (port_used_add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA (kb, 0))) in Hpu.
            apply (proj1 (port_used_add_agent_g idx_agent netb kb IE (kb, 0))) in Hpu.
            destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (kb, 0) Hrb Hpu) as [[la [Hla _]] | Hin].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb kb ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            * specialize (Hfresh (kb, 0) Hin). simpl in Hfresh. lia.
        - intro Heq. apply (f_equal fst) in Heq. simpl in Heq. lia.
        - intros pr Hpr Hle. unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 2) (kb, 0)) eqn:E; simpl in Hle.
          + destruct Hle as [Heq | Heq].
            * subst pr. apply Hk2_notin. exact (flat_ctx_tl_in ctxb (k, 2) Hpr).
            * subst pr. apply Hkb0_notin. exact (flat_ctx_tl_in ctxb (kb, 0) Hpr).
          + destruct Hle as [Heq | Heq].
            * subst pr. apply Hkb0_notin. exact (flat_ctx_tl_in ctxb (kb, 0) Hpr).
            * subst pr. apply Hk2_notin. exact (flat_ctx_tl_in ctxb (k, 2) Hpr).
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 2) (kb, 0)) (k, 0))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 2) (kb, 0)) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; try discriminate. apply (f_equal fst) in Heq. simpl in Heq. lia.
            * destruct Hle as [Heq | Heq]; try discriminate. apply (f_equal fst) in Heq. simpl in Heq. lia.
          + exact (nok_npu _ _ _ _ _ _ _ _ Hl1 Hpu).
        - split.
          + left. change (fst (k, 0)) with k. apply (proj2 (has_agent_add_link_g idx_agent (add_link_g idx_agent (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (mk_link (k, 1) outb)) (mk_link (k, 2) (kb, 0)) k)). apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (add_agent_g idx_agent netb kb IE) k IA) (mk_link (k, 1) outb) k)). apply has_agent_add_agent_g_self.
          + intros la Hla. change (fst (k, 0)) with k in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin). }
      exact Hl2.
    + assert (Hfr : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
      { intros pr Hin. apply (proj1 (in_flat_ctx_cons ((k, 2) :: nil) ctx pr)) in Hin.
        destruct Hin as [Hin | Hin].
        - simpl in Hin. destruct Hin as [Heq | Hin]; [subst pr; simpl; lia | contradiction].
        - specialize (Hfresh pr Hin). lia. }
      assert (Hnd' : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
      { unfold idx_ctx_nodup in *. simpl. apply NoDup_cons.
        - intro Hin. specialize (Hfresh (k, 2) Hin). simpl in Hfresh. lia.
        - exact Hnd. }
      assert (Hadequate' : ctx_adequate body (((k, 2) :: nil) :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil)).
        - simpl. rewrite Hlen. reflexivity.
        - exact Hadequate. }
      assert (Hrange' : idx_in_range body (length (((k, 2) :: nil) :: ctx))).
      { simpl. exact Hrange. }
      pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hfr Hnd' Hadequate' Hrange') as Hrb.
      destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hrb. simpl.
      change (flat_ctx (((k, 2) :: nil) :: ctx)) with ((k, 2) :: flat_ctx ctx) in Hrb.
      assert (Hkb : S k <= kb).
      { pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as H. rewrite Hb in H. simpl in H. exact H. }
      assert (Hout_lt : fst outb < kb).
      { apply (idx_net_ok_out_fst_lt _ _ _ _ _ _ _ _ Hrb). exact Hfr. }
      assert (Hout_k2 : fst outb = k -> outb = (k, 2)).
      { intro Heq. destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [[Hh | Hin] _].
        - pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb (fst outb) Hh) as Hr. lia.
        - simpl in Hin. destruct Hin as [Heq2 | Hin].
          + symmetry. exact Heq2.
          + specialize (Hfresh outb Hin). lia. }
      assert (Hk0_notin : ~ In (k, 0) (flat_ctx ctxb)).
      { intro Hin. assert (Hin' : In (k, 0) (flat_ctx (enc_ctx (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body ((k, 2) :: nil) ctx (S k) lvl (k, 0) Hin') as [H1 | [i Hi]].
        - simpl in H1. destruct H1 as [Heq | H1]; [discriminate | contradiction].
        - specialize (Hfresh (k, 0) (nth_entry_in_flat_ctx ctx i (k, 0) Hi)). simpl in Hfresh. lia. }
      assert (Hk1_notin : ~ In (k, 1) (flat_ctx ctxb)).
      { intro Hin. assert (Hin' : In (k, 1) (flat_ctx (enc_ctx (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body ((k, 2) :: nil) ctx (S k) lvl (k, 1) Hin') as [H1 | [i Hi]].
        - simpl in H1. destruct H1 as [Heq | H1]; [discriminate | contradiction].
        - specialize (Hfresh (k, 1) (nth_entry_in_flat_ctx ctx i (k, 1) Hi)). simpl in Hfresh. lia. }
      assert (Hadd : idx_net_ok idx_agent idx_arity (add_agent_g idx_agent netb k IA) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k kb).
      { apply (idx_net_ok_add_agent_gen idx_agent idx_arity netb ((k, 2) :: flat_ctx ctx) (flat_ctx ctx) (flat_ctx ctxb) (flat_ctx (tl ctxb)) outb (k, 0) (S k) kb k IA k kb Hrb).
        - intro Hh. pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb k Hh) as Hr. lia.
        - intros p Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          + apply (f_equal snd) in Heq. simpl in Heq. change (idx_arity IA) with 2. lia.
          + specialize (Hfresh (k, p) Hin). simpl in Hfresh. lia.
        - intros pr Hpr Hne _. simpl in Hpr. destruct Hpr as [Heq | Hpr].
          + subst pr. simpl in Hne. contradiction.
          + exact Hpr.
        - intro Hpu. destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 0) Hrb Hpu) as [[la [Hla _]] | Hin].
          + pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
          + simpl in Hin. destruct Hin as [Heq | Hin]; [discriminate |].
            specialize (Hfresh (k, 0) Hin). simpl in Hfresh. lia.
        - split.
          + left. apply has_agent_add_agent_g_self.
          + intros la Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros pr Hpr Hpu. apply (nok_rem_free _ _ _ _ _ _ _ _ Hrb pr).
          + exact (flat_ctx_tl_in ctxb pr Hpr).
          + exact Hpu.
        - intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hrb pr (flat_ctx_tl_in ctxb pr Hpr)) as Hf. lia.
        - exact (flat_ctx_tl_nodup ctxb (nok_rem_nodup _ _ _ _ _ _ _ _ Hrb)).
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin).
        - split; lia.
        - intros a Ha. lia.
        - lia.
        - lia. }
      assert (Hl : idx_net_ok idx_agent idx_arity (add_link_g idx_agent (add_agent_g idx_agent netb k IA) (mk_link (k, 1) outb)) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k kb).
      { apply (idx_add_link_net_ok_mk idx_agent idx_arity _ (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) (k, 0) (k, 1) outb k kb Hadd).
        - left. change (fst (k, 1)) with k. apply has_agent_add_agent_g_self.
        - destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [[Hh | Hin] _].
          + left. exact (has_agent_add_agent_g idx_agent netb k (fst outb) IA Hh).
          + simpl in Hin. destruct Hin as [Heq | Hin].
            * left. subst outb. change (fst (k, 2)) with k. apply has_agent_add_agent_g_self.
            * right. exact Hin.
        - intros la Hla. change (fst (k, 1)) with k in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros la Hla. destruct (Nat.eqb k (fst outb)) eqn:E.
          + apply (proj1 (Nat.eqb_eq k (fst outb))) in E. assert (Ho : outb = (k, 2)) by (apply Hout_k2; symmetry; exact E). subst outb.
            rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
          + rewrite (agent_label_add_agent_g idx_agent netb k (fst outb) IA E) in Hla.
            destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [_ Hbd]. exact (Hbd la Hla).
        - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent netb k IA (k, 1))) in Hpu.
          destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 1) Hrb Hpu) as [[la [Hla _]] | Hin].
          + pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
          + simpl in Hin. destruct Hin as [Heq | Hin]; [discriminate |].
            specialize (Hfresh (k, 1) Hin). simpl in Hfresh. lia.
        - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent netb k IA outb)) in Hpu.
          exact (nok_npu _ _ _ _ _ _ _ _ Hrb Hpu).
        - destruct (nok_out_valid _ _ _ _ _ _ _ _ Hrb) as [[Hh | Hin] _].
          + intro Heq. apply (f_equal fst) in Heq. simpl in Heq. pose proof (nok_ids _ _ _ _ _ _ _ _ Hrb (fst outb) Hh) as Hr. lia.
          + intro Heq. simpl in Hin. destruct Hin as [Heq2 | Hin].
            * subst outb. discriminate.
            * apply (f_equal fst) in Heq. simpl in Heq. specialize (Hfresh outb Hin). lia.
        - intros pr Hpr Hle. unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
          + destruct Hle as [Heq | Heq].
            * subst pr. apply Hk1_notin. exact (flat_ctx_tl_in ctxb (k, 1) Hpr).
            * subst pr. apply (nok_out_notin_rem _ _ _ _ _ _ _ _ Hrb). exact (flat_ctx_tl_in ctxb outb Hpr).
          + destruct Hle as [Heq | Heq].
            * subst pr. apply (nok_out_notin_rem _ _ _ _ _ _ _ _ Hrb). exact (flat_ctx_tl_in ctxb outb Hpr).
            * subst pr. apply Hk1_notin. exact (flat_ctx_tl_in ctxb (k, 1) Hpr).
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 1) outb) (k, 0))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; try discriminate.
              assert (Hfst : fst outb = k) by (apply (f_equal fst) in Heq; simpl in Heq; exact Heq).
              assert (Ho : outb = (k, 2)) by (apply Hout_k2; exact Hfst).
              rewrite Ho in Heq. discriminate Heq.
            * destruct Hle as [Heq | Heq]; try discriminate.
              assert (Hfst : fst outb = k) by (apply (f_equal fst) in Heq; simpl in Heq; exact Heq).
              assert (Ho : outb = (k, 2)) by (apply Hout_k2; exact Hfst).
              rewrite Ho in Heq. discriminate Heq.
          + exact (nok_npu _ _ _ _ _ _ _ _ Hadd Hpu).
        - split.
          + left. change (fst (k, 0)) with k. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent netb k IA) (mk_link (k, 1) outb) k)). apply has_agent_add_agent_g_self.
          + intros la Hla. change (fst (k, 0)) with k in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin). }
      exact Hl.
    + assert (Hlen2 : 2 <= length (occ_levels body 0 lvl)) by (rewrite Hlen; lia).
      destruct (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl Hlen2)
        as [tnet [troot [tports [tk [Htree Hspec]]]]].
      rewrite Htree. simpl.
      destruct Hspec as [Hports_len [Hports_nd [Hroot_eq [Hk_eq [Hag Hport_range]]]]].
      unfold build_tree in Htree.
      assert (Htree_wf : tree_child_wf (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl) (S k) (k, 0) ctx).
      { apply (build_tree_aux_wf (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ctx (k, 0)).
        - intros pr Hpr. specialize (Hfresh pr Hpr). lia.
        - exact Hnd.
        - lia.
        - lia.
        - simpl. lia.
        - intro Hin. specialize (Hfresh (k, 0) Hin). simpl in Hfresh. lia. }
      rewrite Htree in Htree_wf. simpl in Htree_wf.
      destruct Htree_wf as [Htree_ok [Hports_free [Hroot_notin [Hports_snd Hports_arity]]]].
      assert (Htk : S k <= tk) by (exact (nok_kle _ _ _ _ _ _ _ _ Htree_ok)).
      assert (Hfr_b : idx_ctx_fresh (tports :: ctx) tk).
      { intros pr Hin. apply (proj1 (in_flat_ctx_cons tports ctx pr)) in Hin.
        destruct Hin as [Hin | Hin].
        - pose proof (Hport_range pr Hin) as Hrng. lia.
        - specialize (Hfresh pr Hin). lia. }
      assert (Hnd_b : idx_ctx_nodup (tports :: ctx)).
      { unfold idx_ctx_nodup in *. simpl. apply NoDup_app.
        - exact Hports_nd.
        - exact Hnd.
        - intros pr Hpr Hpr2. pose proof (Hport_range pr Hpr) as Hrng. specialize (Hfresh pr Hpr2). lia. }
      assert (Hadequate_b : ctx_adequate body (tports :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl tports).
        - exact Hports_len.
        - exact Hadequate. }
      assert (Hrange_b : idx_in_range body (length (tports :: ctx))).
      { simpl. exact Hrange. }
      pose proof (IH (tports :: ctx) tk lvl Hfr_b Hnd_b Hadequate_b Hrange_b) as Hokb.
      destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hokb. simpl.
      change (flat_ctx (tports :: ctx)) with (tports ++ flat_ctx ctx) in Hokb.
      assert (Hkb : tk <= kb).
      { pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as H. rewrite Hb in H. simpl in H. exact H. }
      assert (Htree_wide : idx_net_ok idx_agent idx_arity tnet (tports ++ flat_ctx ctx) (flat_ctx ctx) troot (S k) tk).
      { apply (idx_net_ok_widen_ctx idx_agent idx_arity tnet tports (tports ++ flat_ctx ctx) (flat_ctx ctx) troot (S k) tk Htree_ok).
        intros pr Hpr. apply in_or_app. left. exact Hpr. }
      assert (Htroot : has_agent idx_agent tnet (fst troot)).
      { destruct (nok_out_valid _ _ _ _ _ _ _ _ Htree_ok) as [[Hh | Hin] _].
        - exact Hh.
        - exfalso. apply Hroot_notin. exact Hin. }
      assert (Htroot_lt : fst troot < tk).
      { pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia. }
      assert (Htroot_not_b : ~ has_agent idx_agent netb (fst troot)).
      { intro Hh. pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst troot) Hh) as Hr. lia. }
      assert (Hjoin : idx_net_ok idx_agent idx_arity (join_g idx_agent tnet netb) (tports ++ flat_ctx ctx) (flat_ctx ctxb) troot (S k) kb).
      { apply (idx_join_net_ok_same_ctx idx_agent idx_arity tnet netb (tports ++ flat_ctx ctx) (flat_ctx ctx) (flat_ctx ctxb) troot outb (S k) tk kb Htree_wide Hokb).
        - exact Htk.
        - exact Htroot_not_b.
        - intros a Hha1 Hha2. pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok a Hha1) as Hr1. pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb a Hha2) as Hr2. lia.
        - intros pr Hpr Hh. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
          + pose proof (Hport_range pr Hpr) as Hrng. pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst pr) Hh) as Hr. lia.
          + specialize (Hfresh pr Hpr). pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst pr) Hh) as Hr. lia.
        - intros pr la Hpr Hla. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
          + assert (Hsn : snd pr <= 2) by (exact (Hports_snd pr Hpr)).
            assert (Hin_ag : In (fst pr, la) (nt_agents tnet)) by (exact (agent_label_Some_In idx_agent tnet (fst pr) la Hla)).
            assert (Har : idx_arity la = 2) by (exact (Hports_arity (fst pr) la Hin_ag)).
            rewrite Har. exact Hsn.
          + exfalso. specialize (Hfresh pr Hpr).
            pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst pr) ltac:(unfold has_agent; rewrite Hla; discriminate)) as Hr. lia.
        - intros pr Hpu1 Hpu2.
          destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ pr Htree_ok Hpu1) as [[la1 [Hla1 _]] | Hin1];
          destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ pr Hokb Hpu2) as [[la2 [Hla2 _]] | Hin2].
          + pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst pr) ltac:(unfold has_agent; rewrite Hla1; discriminate)) as Hr1.
            pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst pr) ltac:(unfold has_agent; rewrite Hla2; discriminate)) as Hr2. lia.
          + apply in_app_or in Hin2. destruct Hin2 as [Hin2 | Hin2].
            * exact (Hports_free pr Hin2 Hpu1).
            * specialize (Hfresh pr Hin2).
              pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst pr) ltac:(unfold has_agent; rewrite Hla1; discriminate)) as Hr1. lia.
          + exact (Hports_free pr Hin1 Hpu1).
          + exact (Hports_free pr Hin1 Hpu1).
        - intros pr Hpr Hpu.
          assert (Hin' : In pr (flat_ctx (enc_ctx (encode_aux body (tports :: ctx) tk lvl)))) by (rewrite Hb; simpl; exact Hpr).
          destruct (idx_enc_ctx_entry_fst body tports ctx tk lvl pr Hin') as [Hin0 | [i Hi0]].
          + exact (Hports_free pr Hin0 Hpu).
          + specialize (Hfresh pr (nth_entry_in_flat_ctx ctx i pr Hi0)).
            destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ pr Htree_ok Hpu) as [[la [Hla _]] | Hin2].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst pr) ltac:(unfold has_agent; rewrite Hla; discriminate)) as Hr. lia.
            * pose proof (Hport_range pr Hin2) as Hrng. lia.
        - intro Hpu.
          destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ troot Hokb Hpu) as [[la [Hla _]] | Hin].
          + assert (Hha : has_agent idx_agent netb (fst troot)) by (unfold has_agent; rewrite Hla; discriminate).
            pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst troot) Hha) as Hr. lia.
          + apply in_app_or in Hin. destruct Hin as [Hin | Hin].
            * exfalso. apply Hroot_notin. exact Hin.
            * specialize (Hfresh troot Hin).
              pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia.
        - intro Hin.
          assert (Hin' : In troot (flat_ctx (enc_ctx (encode_aux body (tports :: ctx) tk lvl)))) by (rewrite Hb; simpl; exact Hin).
          destruct (idx_enc_ctx_entry_fst body tports ctx tk lvl troot Hin') as [Hin0 | [i Hi0]].
          + exact (Hroot_notin Hin0).
          + specialize (Hfresh troot (nth_entry_in_flat_ctx ctx i troot Hi0)).
            pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia. }
      assert (Htree_b : build_tree (occ_levels body 0 lvl) (S k) lvl = NodeRes tnet troot tports tk) by exact Htree.
      assert (Hp : forall p, In p tports -> has_agent idx_agent tnet (fst p)).
      { pose proof (build_tree_ports_has_agent (occ_levels body 0 lvl) (S k) lvl ltac:(lia)) as Hp0.
        rewrite Htree_b in Hp0. exact Hp0. }
      assert (Htroot_notin_b : ~ In troot (flat_ctx ctxb)).
      { intro Hin.
        assert (Hin' : In troot (flat_ctx (enc_ctx (encode_aux body (tports :: ctx) tk lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body tports ctx tk lvl troot Hin') as [Hin0 | [i Hi0]].
        - exact (Hroot_notin Hin0).
        - specialize (Hfresh troot (nth_entry_in_flat_ctx ctx i troot Hi0)).
          pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia. }
      assert (Hk0_notin : ~ In (k, 0) (flat_ctx ctxb)).
      { intro Hin.
        assert (Hin' : In (k, 0) (flat_ctx (enc_ctx (encode_aux body (tports :: ctx) tk lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body tports ctx tk lvl (k, 0) Hin') as [Hin0 | [i Hi0]].
        - pose proof (Hport_range (k, 0) Hin0) as Hrng. simpl in Hrng. lia.
        - specialize (Hfresh (k, 0) (nth_entry_in_flat_ctx ctx i (k, 0) Hi0)). simpl in Hfresh. lia. }
      assert (Hk1_notin : ~ In (k, 1) (flat_ctx ctxb)).
      { intro Hin.
        assert (Hin' : In (k, 1) (flat_ctx (enc_ctx (encode_aux body (tports :: ctx) tk lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body tports ctx tk lvl (k, 1) Hin') as [Hin0 | [i Hi0]].
        - pose proof (Hport_range (k, 1) Hin0) as Hrng. simpl in Hrng. lia.
        - specialize (Hfresh (k, 1) (nth_entry_in_flat_ctx ctx i (k, 1) Hi0)). simpl in Hfresh. lia. }
      assert (Hk2_notin : ~ In (k, 2) (flat_ctx ctxb)).
      { intro Hin.
        assert (Hin' : In (k, 2) (flat_ctx (enc_ctx (encode_aux body (tports :: ctx) tk lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (idx_enc_ctx_entry_fst body tports ctx tk lvl (k, 2) Hin') as [Hin0 | [i Hi0]].
        - pose proof (Hport_range (k, 2) Hin0) as Hrng. simpl in Hrng. lia.
        - specialize (Hfresh (k, 2) (nth_entry_in_flat_ctx ctx i (k, 2) Hi0)). simpl in Hfresh. lia. }
      assert (Hadd : idx_net_ok idx_agent idx_arity (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k kb).
      { apply (idx_net_ok_add_agent_gen idx_agent idx_arity (join_g idx_agent tnet netb) (tports ++ flat_ctx ctx) (flat_ctx ctx) (flat_ctx ctxb) (flat_ctx (tl ctxb)) troot (k, 0) (S k) kb k IA k kb Hjoin).
        - intro Hh. pose proof (nok_ids _ _ _ _ _ _ _ _ Hjoin k Hh) as Hr. lia.
        - intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
          + pose proof (Hport_range (k, p) Hin) as Hrng. simpl in Hrng. lia.
          + specialize (Hfresh (k, p) Hin). simpl in Hfresh. lia.
        - intros pr Hpr Hne Hna. apply in_app_or in Hpr. destruct Hpr as [Hpr | Hpr].
          + exfalso. apply Hna. exact (has_agent_join_g_left idx_agent tnet netb (fst pr) (Hp pr Hpr)).
          + exact Hpr.
        - intro Hpu. apply (proj1 (port_used_join_g idx_agent tnet netb (k, 0))) in Hpu.
          destruct Hpu as [Hpu | Hpu].
          + destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 0) Htree_ok Hpu) as [[la [Hla _]] | Hin].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            * pose proof (Hport_range (k, 0) Hin) as Hrng. simpl in Hrng. lia.
          + destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 0) Hokb Hpu) as [[la [Hla _]] | Hin].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            * apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              -- pose proof (Hport_range (k, 0) Hin) as Hrng. simpl in Hrng. lia.
              -- specialize (Hfresh (k, 0) Hin). simpl in Hfresh. lia.
        - split.
          + left. apply has_agent_add_agent_g_self.
          + intros la Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros pr Hpr Hpu. apply (nok_rem_free _ _ _ _ _ _ _ _ Hjoin pr).
          + exact (flat_ctx_tl_in ctxb pr Hpr).
          + exact Hpu.
        - intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin pr (flat_ctx_tl_in ctxb pr Hpr)) as Hf. lia.
        - exact (flat_ctx_tl_nodup ctxb (nok_rem_nodup _ _ _ _ _ _ _ _ Hjoin)).
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin).
        - split; lia.
        - intros a Ha. lia.
        - lia.
        - lia. }
      assert (Hl1 : idx_net_ok idx_agent idx_arity (add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (mk_link (k, 1) outb)) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k kb).
      { apply (idx_add_link_net_ok_mk idx_agent idx_arity _ (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) (k, 0) (k, 1) outb k kb Hadd).
        - left. change (fst (k, 1)) with k. apply has_agent_add_agent_g_self.
        - destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
          + left. exact (has_agent_add_agent_g idx_agent (join_g idx_agent tnet netb) k (fst outb) IA (has_agent_join_g_right idx_agent tnet netb (fst outb) Hh)).
          + apply in_app_or in Hin. destruct Hin as [Hin | Hin].
            * left. exact (has_agent_add_agent_g idx_agent (join_g idx_agent tnet netb) k (fst outb) IA (has_agent_join_g_left idx_agent tnet netb (fst outb) (Hp outb Hin))).
            * right. exact Hin.
        - intros la Hla. change (fst (k, 1)) with k in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros la Hla. destruct (Nat.eqb k (fst outb)) eqn:E.
          + apply (proj1 (Nat.eqb_eq k (fst outb))) in E. rewrite <- E in Hla.
            rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la.
            destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr. lia.
            * apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              -- assert (Hsn : snd outb <= 2) by (exact (Hports_snd outb Hin)). simpl. lia.
              -- specialize (Hfresh outb Hin). lia.
          + rewrite (agent_label_add_agent_g idx_agent (join_g idx_agent tnet netb) k (fst outb) IA E) in Hla.
            destruct (agent_label idx_agent tnet (fst outb)) as [lb | ] eqn:E1.
            * assert (Hin_ag : In (fst outb, lb) (nt_agents tnet)) by (exact (agent_label_Some_In idx_agent tnet (fst outb) lb E1)).
              assert (Har : idx_arity lb = 2) by (exact (Hports_arity (fst outb) lb Hin_ag)).
              rewrite (agent_label_join_g_left idx_agent tnet netb (fst outb) lb E1) in Hla.
              injection Hla as Heq. subst lb. rewrite Har.
              destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr.
                 pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst outb) ltac:(unfold has_agent; rewrite E1; discriminate)) as Hr2. lia.
              -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                 ++ assert (Hsn : snd outb <= 2) by (exact (Hports_snd outb Hin)). exact Hsn.
                 ++ specialize (Hfresh outb Hin).
                    pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst outb) ltac:(unfold has_agent; rewrite E1; discriminate)) as Hr2. lia.
            * rewrite (agent_label_join_g_right idx_agent tnet netb (fst outb) E1) in Hla.
              destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [_ Hbd]. exact (Hbd la Hla).
        - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent tnet netb) k IA (k, 1))) in Hpu.
          apply (proj1 (port_used_join_g idx_agent tnet netb (k, 1))) in Hpu.
          destruct Hpu as [Hpu | Hpu].
          + destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 1) Htree_ok Hpu) as [[la [Hla _]] | Hin].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            * pose proof (Hport_range (k, 1) Hin) as Hrng. simpl in Hrng. lia.
          + destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 1) Hokb Hpu) as [[la [Hla _]] | Hin].
            * pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            * apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              -- pose proof (Hport_range (k, 1) Hin) as Hrng. simpl in Hrng. lia.
              -- specialize (Hfresh (k, 1) Hin). simpl in Hfresh. lia.
        - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent tnet netb) k IA outb)) in Hpu.
          apply (proj1 (port_used_join_g idx_agent tnet netb outb)) in Hpu.
          destruct Hpu as [Hpu | Hpu].
          + destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ outb Htree_ok Hpu) as [[la [Hla _]] | Hin].
            * assert (Hha : has_agent idx_agent tnet (fst outb)) by (unfold has_agent; rewrite Hla; discriminate).
              destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin2] _].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr.
                 pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst outb) Hha) as Hr2. lia.
              -- apply in_app_or in Hin2. destruct Hin2 as [Hin2 | Hin2].
                 ++ exact (Hports_free outb Hin2 Hpu).
                 ++ specialize (Hfresh outb Hin2).
                    pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst outb) Hha) as Hr2. lia.
            * exact (Hports_free outb Hin Hpu).
          + exact (nok_npu _ _ _ _ _ _ _ _ Hokb Hpu).
        - destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
          + intro Heq. apply (f_equal fst) in Heq. simpl in Heq. pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr. lia.
          + intro Heq. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
            * apply (f_equal fst) in Heq. simpl in Heq. pose proof (Hport_range outb Hin) as Hrng. lia.
            * apply (f_equal fst) in Heq. simpl in Heq. specialize (Hfresh outb Hin). lia.
        - intros pr Hpr Hle. unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
          + destruct Hle as [Heq | Heq].
            * subst pr. apply Hk1_notin. exact (flat_ctx_tl_in ctxb (k, 1) Hpr).
            * subst pr. apply (nok_out_notin_rem _ _ _ _ _ _ _ _ Hokb). exact (flat_ctx_tl_in ctxb outb Hpr).
          + destruct Hle as [Heq | Heq].
            * subst pr. apply (nok_out_notin_rem _ _ _ _ _ _ _ _ Hokb). exact (flat_ctx_tl_in ctxb outb Hpr).
            * subst pr. apply Hk1_notin. exact (flat_ctx_tl_in ctxb (k, 1) Hpr).
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 1) outb) (k, 0))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; try discriminate.
              apply (f_equal fst) in Heq. simpl in Heq.
              destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr. lia.
              -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                 ++ pose proof (Hport_range outb Hin) as Hrng. lia.
                 ++ specialize (Hfresh outb Hin). lia.
            * destruct Hle as [Heq | Heq]; try discriminate.
              apply (f_equal fst) in Heq. simpl in Heq.
              destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr. lia.
              -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                 ++ pose proof (Hport_range outb Hin) as Hrng. lia.
                 ++ specialize (Hfresh outb Hin). lia.
          + exact (nok_npu _ _ _ _ _ _ _ _ Hadd Hpu).
        - split.
          + left. change (fst (k, 0)) with k. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (mk_link (k, 1) outb) k)). apply has_agent_add_agent_g_self.
          + intros la Hla. change (fst (k, 0)) with k in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin). }
      assert (Hl2 : idx_net_ok idx_agent idx_arity (add_link_g idx_agent (add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (mk_link (k, 1) outb)) (mk_link (k, 2) troot)) (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) k kb).
      { apply (idx_add_link_net_ok_mk idx_agent idx_arity _ (flat_ctx ctx) (flat_ctx (tl ctxb)) (k, 0) (k, 0) (k, 2) troot k kb Hl1).
        - left. change (fst (k, 2)) with k. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (mk_link (k, 1) outb) k)). apply has_agent_add_agent_g_self.
        - left. change (fst troot) with (fst troot).
          apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (mk_link (k, 1) outb) (fst troot))).
          apply (has_agent_add_agent_g idx_agent (join_g idx_agent tnet netb) k (fst troot) IA).
          exact (has_agent_join_g_left idx_agent tnet netb (fst troot) Htroot).
        - intros la Hla. change (fst (k, 2)) with k in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intros la Hla.
          rewrite agent_label_add_link_g in Hla.
          assert (Hne : Nat.eqb k (fst troot) = false).
          { apply Nat.eqb_neq. intro Heq. pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia. }
          rewrite (agent_label_add_agent_g idx_agent (join_g idx_agent tnet netb) k (fst troot) IA Hne) in Hla.
          destruct (agent_label idx_agent tnet (fst troot)) as [lb | ] eqn:E1.
          + rewrite (agent_label_join_g_left idx_agent tnet netb (fst troot) lb E1) in Hla.
            injection Hla as Heq. subst lb.
            destruct (nok_out_valid _ _ _ _ _ _ _ _ Htree_ok) as [_ Hbd]. exact (Hbd la E1).
          + rewrite (agent_label_join_g_right idx_agent tnet netb (fst troot) E1) in Hla.
            assert (Hha : has_agent idx_agent netb (fst troot)) by (unfold has_agent; rewrite Hla; discriminate).
            exfalso. exact (Htroot_not_b Hha).
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 1) outb) (k, 2))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; try discriminate.
              apply (f_equal fst) in Heq. simpl in Heq.
              destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr. lia.
              -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                 ++ pose proof (Hport_range outb Hin) as Hrng. lia.
                 ++ specialize (Hfresh outb Hin). lia.
            * destruct Hle as [Heq | Heq]; try discriminate.
              apply (f_equal fst) in Heq. simpl in Heq.
              destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr. lia.
              -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                 ++ pose proof (Hport_range outb Hin) as Hrng. lia.
                 ++ specialize (Hfresh outb Hin). lia.
          + apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent tnet netb) k IA (k, 2))) in Hpu.
            apply (proj1 (port_used_join_g idx_agent tnet netb (k, 2))) in Hpu.
            destruct Hpu as [Hpu | Hpu].
            * destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 2) Htree_ok Hpu) as [[la [Hla _]] | Hin].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
              -- pose proof (Hport_range (k, 2) Hin) as Hrng. simpl in Hrng. lia.
            * destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (k, 2) Hokb Hpu) as [[la [Hla _]] | Hin].
              -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb k ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
              -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                 ++ pose proof (Hport_range (k, 2) Hin) as Hrng. simpl in Hrng. lia.
                 ++ specialize (Hfresh (k, 2) Hin). simpl in Hfresh. lia.
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 1) outb) troot)) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 1) outb) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq].
              -- apply (f_equal fst) in Heq. simpl in Heq. pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia.
              -- assert (Hfst : fst outb = fst troot) by (apply (f_equal fst) in Heq; simpl in Heq; exact Heq).
                 destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
                 ++ pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr.
                    pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr2. lia.
                 ++ apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                    ** simpl in Heq. rewrite Heq in Hin. exact (Hroot_notin Hin).
                    ** specialize (Hfresh outb Hin).
                       pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr2. lia.
            * destruct Hle as [Heq | Heq].
              -- assert (Hfst : fst outb = fst troot) by (apply (f_equal fst) in Heq; simpl in Heq; exact Heq).
                 destruct (nok_out_valid _ _ _ _ _ _ _ _ Hokb) as [[Hh | Hin] _].
                 ++ pose proof (nok_ids _ _ _ _ _ _ _ _ Hokb (fst outb) Hh) as Hr.
                    pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr2. lia.
                 ++ apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                    ** simpl in Heq. rewrite Heq in Hin. exact (Hroot_notin Hin).
                    ** specialize (Hfresh outb Hin).
                       pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr2. lia.
              -- apply (f_equal fst) in Heq. simpl in Heq. pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia.
          + apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent tnet netb) k IA troot)) in Hpu.
            apply (proj1 (port_used_join_g idx_agent tnet netb troot)) in Hpu.
            destruct Hpu as [Hpu | Hpu].
            * exact (nok_npu _ _ _ _ _ _ _ _ Htree_ok Hpu).
            * destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ troot Hokb Hpu) as [[la [Hla _]] | Hin].
              -- assert (Hha : has_agent idx_agent netb (fst troot)) by (unfold has_agent; rewrite Hla; discriminate).
                 exact (Htroot_not_b Hha).
              -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
                 ++ exact (Hroot_notin Hin).
                 ++ specialize (Hfresh troot Hin).
                    pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia.
        - intro Heq. apply (f_equal fst) in Heq. simpl in Heq.
          pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia.
        - intros pr Hpr Hle. unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 2) troot) eqn:E; simpl in Hle.
          + destruct Hle as [Heq | Heq].
            * subst pr. apply Hk2_notin. exact (flat_ctx_tl_in ctxb (k, 2) Hpr).
            * subst pr. apply Htroot_notin_b. exact (flat_ctx_tl_in ctxb troot Hpr).
          + destruct Hle as [Heq | Heq].
            * subst pr. apply Htroot_notin_b. exact (flat_ctx_tl_in ctxb troot Hpr).
            * subst pr. apply Hk2_notin. exact (flat_ctx_tl_in ctxb (k, 2) Hpr).
        - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (k, 2) troot) (k, 0))) in Hpu.
          destruct Hpu as [Hle | Hpu].
          + unfold mk_link in Hle. destruct (PortRefOrder.leb (k, 2) troot) eqn:E; simpl in Hle.
            * destruct Hle as [Heq | Heq]; try discriminate.
              apply (f_equal fst) in Heq. simpl in Heq.
              pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia.
            * destruct Hle as [Heq | Heq]; try discriminate.
              apply (f_equal fst) in Heq. simpl in Heq.
              pose proof (nok_ids _ _ _ _ _ _ _ _ Htree_ok (fst troot) Htroot) as Hr. lia.
          + exact (nok_npu _ _ _ _ _ _ _ _ Hl1 Hpu).
        - split.
          + left. change (fst (k, 0)) with k. apply (proj2 (has_agent_add_link_g idx_agent (add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (mk_link (k, 1) outb)) (mk_link (k, 2) troot) k)). apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent tnet netb) k IA) (mk_link (k, 1) outb) k)). apply has_agent_add_agent_g_self.
          + intros la Hla. change (fst (k, 0)) with k in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
        - intro Hin. apply Hk0_notin. exact (flat_ctx_tl_in ctxb (k, 0) Hin). }
      exact Hl2.
  - destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl. simpl in Hrange.
    assert (Hokf : idx_net_ok idx_agent idx_arity netf (flat_ctx ctx) (flat_ctx ctxf) outf k kf).
    { specialize (IHf ctx k lvl Hfresh Hnd (ctx_adequate_app_left f a ctx Hadequate) (proj1 Hrange)). rewrite Hf in IHf. simpl in IHf. exact IHf. }
    assert (Hfreshf : idx_ctx_fresh ctxf kf).
    { pose proof (idx_ctx_fresh_enc f ctx k lvl Hfresh) as H. rewrite Hf in H. simpl in H. exact H. }
    assert (Hndf : idx_ctx_nodup ctxf).
    { pose proof (idx_ctx_nodup_enc f ctx k lvl Hfresh Hnd) as H. rewrite Hf in H. simpl in H. exact H. }
    assert (Hadda : ctx_adequate a ctxf).
    { pose proof (ctx_adequate_app_arg f a ctx k lvl Hadequate) as H. rewrite Hf in H. simpl in H. exact H. }
    assert (Hrangea : idx_in_range a (length ctxf)).
    { pose proof (idx_encode_aux_ctx_length f ctx k lvl) as Hlen. rewrite Hf in Hlen. simpl in Hlen. rewrite Hlen. exact (proj2 Hrange). }
    assert (Hoka : idx_net_ok idx_agent idx_arity neta (flat_ctx ctxf) (flat_ctx ctxa) outa kf ka).
    { specialize (IHa ctxf kf (S lvl) Hfreshf Hndf Hadda Hrangea). rewrite Ha in IHa. simpl in IHa. exact IHa. }
    assert (Hkka : k <= ka).
    { pose proof (idx_enc_k_ge f ctx k lvl) as H1. rewrite Hf in H1. simpl in H1.
      pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as H2. rewrite Ha in H2. simpl in H2. lia. }
    assert (Hkfka : kf <= ka).
    { pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as H2. rewrite Ha in H2. simpl in H2. exact H2. }
    assert (Houtf_lt : fst outf < kf).
    { apply (idx_net_ok_out_fst_lt _ _ _ _ _ _ _ _ Hokf). exact Hfresh. }
    assert (Houta_lt : fst outa < ka).
    { apply (idx_net_ok_out_fst_lt _ _ _ _ _ _ _ _ Hoka). exact Hfreshf. }
    assert (Hnpu2 : ~ port_used idx_agent neta outf).
    { intro Hpu.
      destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ outf Hoka Hpu) as [[la [Hla _]] | Hin].
      - pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst outf) ltac:(unfold has_agent; rewrite Hla; discriminate)) as Hr. lia.
      - exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hokf Hin). }
    assert (Houtf_notin_a : ~ In outf (flat_ctx ctxa)).
    { intro Hin.
      destruct (flat_ctx_entry_in ctxa outf Hin) as [i Hi].
      assert (Hprf : In outf (flat_ctx ctxf)).
      { apply (nth_entry_in_flat_ctx ctxf i outf).
        assert (Hi' : In outf (nth_entry (enc_ctx (encode_aux a ctxf kf (S lvl))) i)).
        { rewrite Ha. simpl. exact Hi. }
        exact (idx_enc_ctx_entry_subset a ctxf kf (S lvl) i outf Hi'). }
      exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hokf Hprf). }
    assert (Hjoin : idx_net_ok idx_agent idx_arity (join_g idx_agent netf neta) (flat_ctx ctx) (flat_ctx ctxa) outf k ka).
    { apply (idx_join_net_ok idx_agent idx_arity netf neta (flat_ctx ctx) (flat_ctx ctxf) (flat_ctx ctxf) (flat_ctx ctxa) outf outa k kf ka Hokf Hoka).
      - pose proof (idx_enc_k_ge f ctx k lvl) as H1. rewrite Hf in H1. simpl in H1. exact H1.
      - exact Hfresh.
      - intros pr Hpr. left.
        destruct (flat_ctx_entry_in ctxf pr Hpr) as [i Hi].
        apply (nth_entry_in_flat_ctx ctx i pr).
        assert (Hi' : In pr (nth_entry (enc_ctx (encode_aux f ctx k lvl)) i)).
        { rewrite Hf. simpl. exact Hi. }
        exact (idx_enc_ctx_entry_subset f ctx k lvl i pr Hi').
      - intros pr Hpu Hpu2.
        destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ pr Hokf Hpu) as [[la1 [Hla1 _]] | Hin1];
        destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ pr Hoka Hpu2) as [[la2 [Hla2 _]] | Hin2].
        + pose proof (nok_ids _ _ _ _ _ _ _ _ Hokf (fst pr) ltac:(unfold has_agent; rewrite Hla1; discriminate)) as Hr1.
          pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst pr) ltac:(unfold has_agent; rewrite Hla2; discriminate)) as Hr2. lia.
        + exfalso. exact (nok_rem_free _ _ _ _ _ _ _ _ Hokf pr Hin2 Hpu).
        + specialize (Hfresh pr Hin1).
          pose proof (idx_enc_k_ge f ctx k lvl) as H1. rewrite Hf in H1. simpl in H1.
          pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst pr) ltac:(unfold has_agent; rewrite Hla2; discriminate)) as Hr2. lia.
        + exfalso. exact (nok_rem_free _ _ _ _ _ _ _ _ Hokf pr Hin2 Hpu).
      - intros pr Hpr Hpu.
        destruct (flat_ctx_entry_in ctxa pr Hpr) as [i Hi].
        assert (Hprf : In pr (flat_ctx ctxf)).
        { apply (nth_entry_in_flat_ctx ctxf i pr).
          assert (Hi' : In pr (nth_entry (enc_ctx (encode_aux a ctxf kf (S lvl))) i)).
          { rewrite Ha. simpl. exact Hi. }
          exact (idx_enc_ctx_entry_subset a ctxf kf (S lvl) i pr Hi'). }
        exact (nok_rem_free _ _ _ _ _ _ _ _ Hokf pr Hprf Hpu).
      - exact Hnpu2.
      - exact Houtf_notin_a. }
    assert (Hadd : idx_net_ok idx_agent idx_arity (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (flat_ctx ctx) (flat_ctx ctxa) (ka, 1) k (S ka)).
    { apply (idx_net_ok_add_agent_gen idx_agent idx_arity (join_g idx_agent netf neta) (flat_ctx ctx) (flat_ctx ctx) (flat_ctx ctxa) (flat_ctx ctxa) outf (ka, 1) k ka ka IA k (S ka) Hjoin).
      - intro Hh. pose proof (nok_ids _ _ _ _ _ _ _ _ Hjoin ka Hh) as Hr. lia.
      - intros p Hin. specialize (Hfresh (ka, p) Hin). simpl in Hfresh. lia.
      - intros pr Hpr _ _. exact Hpr.
      - intro Hpu.
        destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (ka, 1) Hjoin Hpu) as [[la [Hla _]] | Hin].
        + pose proof (nok_ids _ _ _ _ _ _ _ _ Hjoin ka ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
        + specialize (Hfresh (ka, 1) Hin). simpl in Hfresh. lia.
      - split.
        + left. apply has_agent_add_agent_g_self.
        + intros la Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
      - intros pr Hpr Hpu. apply (nok_rem_free _ _ _ _ _ _ _ _ Hjoin pr Hpr Hpu).
      - intros pr Hpr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin pr Hpr) as Hrf. lia.
      - exact (nok_rem_nodup _ _ _ _ _ _ _ _ Hjoin).
      - intro Hin. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin (ka, 1) Hin) as Hrf. simpl in Hrf. lia.
      - split; lia.
      - intros a0 Hag. lia.
      - lia.
      - lia. }
    assert (Hl1 : idx_net_ok idx_agent idx_arity (add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (mk_link (ka, 0) outf)) (flat_ctx ctx) (flat_ctx ctxa) (ka, 1) k (S ka)).
    { apply (idx_add_link_net_ok_mk idx_agent idx_arity _ (flat_ctx ctx) (flat_ctx ctxa) (ka, 1) (ka, 1) (ka, 0) outf k (S ka) Hadd).
      - left. change (fst (ka, 0)) with ka. apply has_agent_add_agent_g_self.
      - destruct (nok_out_valid _ _ _ _ _ _ _ _ Hjoin) as [[Hh | Hin] _].
        + left. exact (has_agent_add_agent_g idx_agent (join_g idx_agent netf neta) ka (fst outf) IA Hh).
        + right. exact Hin.
      - intros la Hla. change (fst (ka, 0)) with ka in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
      - intros la Hla.
        assert (Hne : Nat.eqb ka (fst outf) = false).
        { apply Nat.eqb_neq. intro Heq. subst ka. lia. }
        rewrite (agent_label_add_agent_g idx_agent (join_g idx_agent netf neta) ka (fst outf) IA Hne) in Hla.
        destruct (nok_out_valid _ _ _ _ _ _ _ _ Hjoin) as [_ Hbd]. exact (Hbd la Hla).
      - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent netf neta) ka IA (ka, 0))) in Hpu.
        destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (ka, 0) Hjoin Hpu) as [[la [Hla _]] | Hin].
        + pose proof (nok_ids _ _ _ _ _ _ _ _ Hjoin ka ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
        + specialize (Hfresh (ka, 0) Hin). simpl in Hfresh. lia.
      - intro Hpu. apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent netf neta) ka IA outf)) in Hpu.
        exact (nok_npu _ _ _ _ _ _ _ _ Hjoin Hpu).
      - intro Heq. apply (f_equal fst) in Heq. simpl in Heq. lia.
      - intros pr Hpr Hle. unfold mk_link in Hle. destruct (PortRefOrder.leb (ka, 0) outf) eqn:E; simpl in Hle.
        + destruct Hle as [Heq | Heq].
          * subst pr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin (ka, 0) Hpr) as Hrf. simpl in Hrf. lia.
          * subst pr. exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hjoin Hpr).
        + destruct Hle as [Heq | Heq].
          * subst pr. exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hjoin Hpr).
          * subst pr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin (ka, 0) Hpr) as Hrf. simpl in Hrf. lia.
      - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (ka, 0) outf) (ka, 1))) in Hpu.
        destruct Hpu as [Hle | Hpu].
        + unfold mk_link in Hle. destruct (PortRefOrder.leb (ka, 0) outf) eqn:E; simpl in Hle.
          * destruct Hle as [Heq | Heq]; try discriminate.
            apply (f_equal fst) in Heq. simpl in Heq. lia.
          * destruct Hle as [Heq | Heq]; try discriminate.
            apply (f_equal fst) in Heq. simpl in Heq. lia.
        + exact (nok_npu _ _ _ _ _ _ _ _ Hadd Hpu).
      - split.
        + left. change (fst (ka, 1)) with ka. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (mk_link (ka, 0) outf) ka)). apply has_agent_add_agent_g_self.
        + intros la Hla. change (fst (ka, 1)) with ka in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
      - intro Hin. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin (ka, 1) Hin) as Hrf. simpl in Hrf. lia. }
    assert (Hl2 : idx_net_ok idx_agent idx_arity (add_link_g idx_agent (add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (mk_link (ka, 0) outf)) (mk_link (ka, 2) outa)) (flat_ctx ctx) (flat_ctx ctxa) (ka, 1) k (S ka)).
    { apply (idx_add_link_net_ok_mk idx_agent idx_arity _ (flat_ctx ctx) (flat_ctx ctxa) (ka, 1) (ka, 1) (ka, 2) outa k (S ka) Hl1).
      - left. change (fst (ka, 2)) with ka. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (mk_link (ka, 0) outf) ka)). apply has_agent_add_agent_g_self.
      - destruct (nok_out_valid _ _ _ _ _ _ _ _ Hoka) as [[Hh | Hin] _].
        + left. apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (mk_link (ka, 0) outf) (fst outa))).
          exact (has_agent_add_agent_g idx_agent (join_g idx_agent netf neta) ka (fst outa) IA (has_agent_join_g_right idx_agent netf neta (fst outa) Hh)).
        + right. destruct (flat_ctx_entry_in ctxf outa Hin) as [i Hi].
          apply (nth_entry_in_flat_ctx ctx i outa).
          assert (Hi' : In outa (nth_entry (enc_ctx (encode_aux f ctx k lvl)) i)).
          { rewrite Hf. simpl. exact Hi. }
          exact (idx_enc_ctx_entry_subset f ctx k lvl i outa Hi').
      - intros la Hla. change (fst (ka, 2)) with ka in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
      - intros la Hla.
        rewrite agent_label_add_link_g in Hla.
        assert (Hne : Nat.eqb ka (fst outa) = false).
        { apply Nat.eqb_neq. intro Heq. subst ka. lia. }
        rewrite (agent_label_add_agent_g idx_agent (join_g idx_agent netf neta) ka (fst outa) IA Hne) in Hla.
        destruct (agent_label idx_agent netf (fst outa)) as [lb | ] eqn:E1.
        + exfalso. pose proof (nok_ids _ _ _ _ _ _ _ _ Hokf (fst outa) ltac:(unfold has_agent; rewrite E1; discriminate)) as Hr1.
          destruct (nok_out_valid _ _ _ _ _ _ _ _ Hoka) as [[Hh | Hin] _].
          * pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst outa) Hh) as Hr2. lia.
          * destruct (flat_ctx_entry_in ctxf outa Hin) as [i Hi].
            assert (Hi' : In outa (nth_entry (enc_ctx (encode_aux f ctx k lvl)) i)).
            { rewrite Hf. simpl. exact Hi. }
            assert (Hinc : In outa (nth_entry ctx i))
              by (exact (idx_enc_ctx_entry_subset f ctx k lvl i outa Hi')).
            specialize (Hfresh outa (nth_entry_in_flat_ctx ctx i outa Hinc)). lia.
        + rewrite (agent_label_join_g_right idx_agent netf neta (fst outa) E1) in Hla.
          destruct (nok_out_valid _ _ _ _ _ _ _ _ Hoka) as [_ Hbd]. exact (Hbd la Hla).
      - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (ka, 0) outf) (ka, 2))) in Hpu.
        destruct Hpu as [Hle | Hpu].
        + unfold mk_link in Hle. destruct (PortRefOrder.leb (ka, 0) outf) eqn:E; simpl in Hle.
          * destruct Hle as [Heq | Heq]; try discriminate.
            apply (f_equal fst) in Heq. simpl in Heq. lia.
          * destruct Hle as [Heq | Heq]; try discriminate.
            apply (f_equal fst) in Heq. simpl in Heq. lia.
        + apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent netf neta) ka IA (ka, 2))) in Hpu.
          apply (proj1 (port_used_join_g idx_agent netf neta (ka, 2))) in Hpu.
          destruct Hpu as [Hpu | Hpu].
          * destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (ka, 2) Hokf Hpu) as [[la [Hla _]] | Hin].
            -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hokf ka ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            -- specialize (Hfresh (ka, 2) Hin). simpl in Hfresh. lia.
          * destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ (ka, 2) Hoka Hpu) as [[la [Hla _]] | Hin].
            -- pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka ka ltac:(unfold has_agent; simpl in Hla; rewrite Hla; discriminate)) as Hr. lia.
            -- specialize (Hfreshf (ka, 2) Hin). simpl in Hfreshf. lia.
      - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (ka, 0) outf) outa)) in Hpu.
        destruct Hpu as [Hle | Hpu].
        + unfold mk_link in Hle. destruct (PortRefOrder.leb (ka, 0) outf) eqn:E; simpl in Hle.
          * destruct Hle as [Heq | Heq].
            -- apply (f_equal fst) in Heq. simpl in Heq. lia.
            -- assert (Heq2 : outf = outa) by exact Heq.
               apply (f_equal fst) in Heq. simpl in Heq.
               destruct (nok_out_valid _ _ _ _ _ _ _ _ Hoka) as [[Hh | Hin] _].
               ++ pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst outa) Hh) as Hr. lia.
               ++ rewrite <- Heq2 in Hin. exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hokf Hin).
          * destruct Hle as [Heq | Heq].
            -- assert (Heq2 : outf = outa) by exact Heq.
               apply (f_equal fst) in Heq. simpl in Heq.
               destruct (nok_out_valid _ _ _ _ _ _ _ _ Hoka) as [[Hh | Hin] _].
               ++ pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst outa) Hh) as Hr. lia.
               ++ rewrite <- Heq2 in Hin. exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hokf Hin).
            -- apply (f_equal fst) in Heq. simpl in Heq. lia.
        + apply (proj1 (port_used_add_agent_g idx_agent (join_g idx_agent netf neta) ka IA outa)) in Hpu.
          apply (proj1 (port_used_join_g idx_agent netf neta outa)) in Hpu.
          destruct Hpu as [Hpu | Hpu].
          * destruct (idx_net_ok_port_used_end _ _ _ _ _ _ _ _ outa Hokf Hpu) as [[la [Hla _]] | Hin].
            -- assert (Hha : has_agent idx_agent netf (fst outa)) by (unfold has_agent; rewrite Hla; discriminate).
               destruct (nok_out_valid _ _ _ _ _ _ _ _ Hoka) as [[Hh | Hin2] _].
               ++ pose proof (nok_ids _ _ _ _ _ _ _ _ Hokf (fst outa) Hha) as Hr1.
                  pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst outa) Hh) as Hr2. lia.
               ++ exfalso. exact (nok_rem_free _ _ _ _ _ _ _ _ Hokf outa Hin2 Hpu).
            -- specialize (Hfresh outa Hin).
               destruct (nok_out_valid _ _ _ _ _ _ _ _ Hoka) as [[Hh | Hin2] _].
               ++ pose proof (idx_enc_k_ge f ctx k lvl) as H1. rewrite Hf in H1. simpl in H1.
                  pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst outa) Hh) as Hr. lia.
               ++ exfalso. exact (nok_rem_free _ _ _ _ _ _ _ _ Hokf outa Hin2 Hpu).
          * exact (nok_npu _ _ _ _ _ _ _ _ Hoka Hpu).
      - intro Heq. apply (f_equal fst) in Heq. simpl in Heq. lia.
      - intros pr Hpr Hle. unfold mk_link in Hle. destruct (PortRefOrder.leb (ka, 2) outa) eqn:E; simpl in Hle.
        + destruct Hle as [Heq | Heq].
          * subst pr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin (ka, 2) Hpr) as Hrf. simpl in Hrf. lia.
          * subst pr. exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hoka Hpr).
        + destruct Hle as [Heq | Heq].
          * subst pr. exact (nok_out_notin_rem _ _ _ _ _ _ _ _ Hoka Hpr).
          * subst pr. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin (ka, 2) Hpr) as Hrf. simpl in Hrf. lia.
      - intro Hpu. apply (proj1 (port_used_add_link_g idx_agent _ (mk_link (ka, 2) outa) (ka, 1))) in Hpu.
        destruct Hpu as [Hle | Hpu].
        + unfold mk_link in Hle. destruct (PortRefOrder.leb (ka, 2) outa) eqn:E; simpl in Hle.
          * destruct Hle as [Heq | Heq]; try discriminate.
            apply (f_equal fst) in Heq. simpl in Heq. lia.
          * destruct Hle as [Heq | Heq]; try discriminate.
            apply (f_equal fst) in Heq. simpl in Heq. lia.
        + exact (nok_npu _ _ _ _ _ _ _ _ Hl1 Hpu).
      - split.
        + left. change (fst (ka, 1)) with ka. apply (proj2 (has_agent_add_link_g idx_agent (add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (mk_link (ka, 0) outf)) (mk_link (ka, 2) outa) ka)). apply (proj2 (has_agent_add_link_g idx_agent (add_agent_g idx_agent (join_g idx_agent netf neta) ka IA) (mk_link (ka, 0) outf) ka)). apply has_agent_add_agent_g_self.
        + intros la Hla. change (fst (ka, 1)) with ka in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_link_g in Hla. rewrite agent_label_add_agent_g_self in Hla. injection Hla as Heq. subst la. simpl. lia.
      - intro Hin. pose proof (nok_rem_fresh _ _ _ _ _ _ _ _ Hjoin (ka, 1) Hin) as Hrf. simpl in Hrf. lia. }
    rewrite Hf. cbn [enc_ctx enc_k]. rewrite Ha. cbn [enc_net enc_out enc_ctx enc_k].
    exact Hl2.
Qed.

(** The full bundle for one [encode_aux] call: the [idx_net_ok] net
    together with the S2 consumption facts. *)
Lemma idx_encode_aux_ok : forall t ctx k lvl
    (Hfresh : idx_ctx_fresh ctx k) (Hnd : idx_ctx_nodup ctx)
    (Hadequate : ctx_adequate t ctx) (Hrange : idx_in_range t (length ctx)),
  idx_encode_ok t ctx k lvl Hfresh Hnd Hadequate Hrange.
Proof.
  intros t ctx k lvl Hfresh Hnd Hadequate Hrange.
  unfold idx_encode_ok.
  split; [exact (idx_encode_aux_net_ok t ctx k lvl Hfresh Hnd Hadequate Hrange) |].
  split.
  - exact (idx_encode_aux_consume t ctx k lvl).
  - exact (idx_encode_aux_ctx_length t ctx k lvl).
Qed.

(** A closed well-scoped term encodes to a well-formed net: with an
    empty input context the relative well-formedness has no dangling
    ends left, and the remaining context is empty. *)
Lemma idx_encode_wf_closed : forall t,
  idx_in_range t 0 -> well_formed idx_agent idx_arity (encode t).
Proof.
  intros t Hr.
  assert (Hfresh : idx_ctx_fresh nil 0).
  { intros pr Hin. simpl in Hin. contradiction. }
  assert (Hnd : idx_ctx_nodup nil).
  { unfold idx_ctx_nodup. simpl. constructor. }
  assert (Hadequate : ctx_adequate t nil).
  { intros i Hi. simpl in Hi. lia. }
  pose proof (idx_encode_aux_net_ok t nil 0 0 Hfresh Hnd Hadequate Hr) as Hok.
  unfold encode.
  cbn zeta in Hok.
  rewrite (idx_encode_ctx_nil t Hr) in Hok.
  simpl in Hok.
  apply (idx_rel_wf_nil_well_formed idx_agent idx_arity).
  exact (nok_rel _ _ _ _ _ _ _ _ Hok).
Qed.
