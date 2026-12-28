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
  | NodeRes _ root _ _ => ((parent_port, root) :: nil)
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
            ((enc_k ra, 0), enc_out rf))
         ((enc_k ra, 2), enc_out ra))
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
              ((k, 1), enc_out rb))
           ((k, 2), (enc_k rb, 0)))
        (k, 0) (tl (enc_ctx rb)) (S (enc_k rb))
    | 1 =>
      let rb := encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl in
      mkEncResult
        (idx_add_link (idx_add_agent (enc_net rb) k IA) ((k, 1), enc_out rb))
        (k, 0) (tl (enc_ctx rb)) (enc_k rb)
    | S (S _) =>
      let tree := build_tree occs (S k) lvl in
      match tree with
      | LeafRes _ =>
        let rb := encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl in
        mkEncResult
          (idx_add_link (idx_add_agent (enc_net rb) k IA) ((k, 1), enc_out rb))
          (k, 0) (tl (enc_ctx rb)) (enc_k rb)
      | NodeRes tnet troot tports tk =>
        let rb := encode_aux body (tports :: ctx) tk lvl in
        mkEncResult
          (idx_add_link
             (idx_add_link (idx_add_agent (idx_join tnet (enc_net rb)) k IA)
                           ((k, 1), enc_out rb))
             ((k, 2), troot))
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
