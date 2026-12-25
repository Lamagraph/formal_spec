(**
 * CommutationAgent — the agent-side decomposition for disjoint-pair
 * commutation.
 *
 * The first layer of the commutation development: the two double-splices
 * [sc_N12] and [sc_N21], their agent lists split into the common / [r1]-RHS
 * / [r2]-RHS blocks, the witnessing renaming [comm_map] on those blocks,
 * and the [ni_agents] permutation + [ni_inj] injectivity. Self-contained
 * over the shared commutation context; used by every later layer
 * ([Commutation] and its successors).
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
Require Import Splice.
Require Import SpliceProps.
Require Import LamaGraph.INet.Agent.
Require Import Step.
Require Export Shift.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Disjoint-pair commutation: the agent decomposition *)

(** The context is two disjoint active pairs [a b] and [c d] in a
    well-formed net [N], with valid rules [r1], [r2] oriented at those
    pairs. This Section builds the agent lists of the two double-splices
    and the renaming [comm_map] identifying them block by block. *)

Section CommutationPreAgent.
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
  Lemma Ha : has_agent A N a.
  Proof. exact (proj1 (proj2 Hap_ab)). Qed.
  Lemma Hb : has_agent A N b.
  Proof. exact (proj1 (proj2 (proj2 Hap_ab))). Qed.
  Lemma Hc : has_agent A N c.
  Proof. exact (proj1 (proj2 Hap_cd)). Qed.
  Lemma Hd : has_agent A N d.
  Proof. exact (proj1 (proj2 (proj2 Hap_cd))). Qed.
  Lemma Hlink_ab : has_link A N (a, 0) (b, 0).
  Proof. exact (proj2 (proj2 (proj2 Hap_ab))). Qed.
  Lemma Hlink_cd : has_link A N (c, 0) (d, 0).
  Proof. exact (proj2 (proj2 (proj2 Hap_cd))). Qed.

  (* The cross-disjointness facts, in the orientations the rewiring lemmas need. *)
  Lemma Hca : c <> a.
  Proof. intro H. apply (proj1 Hdisj). symmetry. exact H. Qed.
  Lemma Hcb : c <> b.
  Proof. intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H. Qed.
  Lemma Hda : d <> a.
  Proof. intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H. Qed.
  Lemma Hdb : d <> b.
  Proof. intro H. apply (proj2 (proj2 Hdisj)). symmetry. exact H. Qed.
  Lemma Hac : a <> c.
  Proof. exact (proj1 Hdisj). Qed.
  Lemma Had : a <> d.
  Proof. exact (proj1 (proj2 Hdisj)). Qed.
  Lemma Hbc : b <> c.
  Proof. exact (proj1 (proj2 (proj2 Hdisj))). Qed.
  Lemma Hbd : b <> d.
  Proof. exact (proj2 (proj2 (proj2 Hdisj))). Qed.

  (* The two agents of each fired pair are distinct (the first conjunct of
     [is_active_pair]), in both orientations. *)
  Lemma Hab : a <> b.
  Proof.
    change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
    exact (proj1 Hap_ab).
  Qed.
  Lemma Hba : b <> a.
  Proof. intro H. apply Hab. symmetry. exact H. Qed.
  Lemma Hcd : c <> d.
  Proof.
    change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
    exact (proj1 Hap_cd).
  Qed.
  Lemma Hdc : d <> c.
  Proof. intro H. apply Hcd. symmetry. exact H. Qed.

  (* The single and double splices, and their base maxima. *)
  Definition sc_N1  := raw_splice A Ar N a b r1.
  Definition sc_N2  := raw_splice A Ar N c d r2.
  Definition sc_N12 := raw_splice A Ar sc_N1 c d r2.
  Definition sc_N21 := raw_splice A Ar sc_N2 a b r1.
  (* The base maxima range over the agent ids: the identity block of
     [comm_map] must cover every agent id of the relevant net. *)
  Definition sc_M  := max_agent_id A N.
  Definition sc_M1 := max_agent_id A sc_N1.
  Definition sc_M2 := max_agent_id A sc_N2.

  (* [sc_rem2 x y p] is [true] when the agent id of [p] is neither [x] nor [y]. *)
  Definition sc_rem2 (x y : nat) (p : nat * A) : bool :=
    negb (Nat.eqb (fst p) x) && negb (Nat.eqb (fst p) y).

  (* The three agent blocks of the double-splices. [sc_C] is the common block
     (present, identically, in both orders); [sc_F1]/[sc_F2] are the [r1]/[r2]
     RHS freshened relative to [N]; [sc_F1p]/[sc_F2p] are the [r1]/[r2] RHS
     freshened relative to [sc_N2]/[sc_N1] (the other order's base). *)
  Definition sc_C   := filter (sc_rem2 a b) (filter (sc_rem2 c d) (nt_agents N)).
  Definition sc_F1  := map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r1)).
  Definition sc_F2  := map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r2)).
  Definition sc_F1p := map (fun p => (fresh_id A sc_N2 (fst p), snd p)) (nt_agents (ru_rhs r1)).
  Definition sc_F2p := map (fun p => (fresh_id A sc_N1 (fst p), snd p)) (nt_agents (ru_rhs r2)).

  (**************************************************************************)
  (* CLUSTER 1/5 — AGENT: decomposition of the double-splices' agent lists
     into the common / [r1]-RHS / [r2]-RHS blocks, the [comm_map] renaming on
     those blocks, and the [ni_agents] permutation + [ni_inj] injectivity.
     Self-contained: uses only the preamble. Used by every later cluster. *)
  (**************************************************************************)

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

  Lemma cm_id (x : nat) : x <= Nat.min sc_M sc_M1 -> comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    intros Hx. unfold comm_map.
    assert (Hb : Nat.leb x (Nat.min sc_M sc_M1) = true).
    { apply (proj2 (Nat.leb_le x (Nat.min sc_M sc_M1))). exact Hx. }
    rewrite Hb. reflexivity.
  Qed.

  Lemma cm_r1 (x : nat) : sc_M < x -> x <= sc_M1 -> comm_map sc_M sc_M1 sc_M2 x = shift sc_M2 sc_M x.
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

  Lemma cm_r2 (x : nat) : x > sc_M1 -> comm_map sc_M sc_M1 sc_M2 x = shift sc_M sc_M1 x.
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
  Lemma shift_r1 (u : nat) : shift sc_M2 sc_M (u + sc_M + 1) = u + sc_M2 + 1.
  Proof.
    unfold shift. destruct (Nat.leb sc_M sc_M2) eqn:Hb.
    - apply (proj1 (Nat.leb_le sc_M sc_M2)) in Hb. lia.
    - assert (Hnot : ~ sc_M <= sc_M2).
      { intro Hle. apply (proj2 (Nat.leb_le sc_M sc_M2)) in Hle.
        rewrite Hle in Hb. discriminate Hb. }
      lia.
  Qed.

  Lemma shift_r2 (v : nat) : shift sc_M sc_M1 (v + sc_M1 + 1) = v + sc_M + 1.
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

  Lemma sc_agents_N1 : nt_agents sc_N1 = filter (sc_rem2 a b) (nt_agents N) ++ sc_F1.
  Proof.
    unfold sc_N1, raw_splice, splice_agents, sc_F1, sc_rem2. reflexivity.
  Qed.

  Lemma sc_agents_N2 : nt_agents sc_N2 = filter (sc_rem2 c d) (nt_agents N) ++ sc_F2.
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
  Lemma nat_le_min (x u v : nat) : x <= u -> x <= v -> x <= Nat.min u v.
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
  Lemma sc_M1_ge_fresh1 (q : nat * A) (Hq : In q (nt_agents (ru_rhs r1))) :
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

  Lemma sc_ni_agents : Permutation (map cm_pair (nt_agents sc_N12)) (nt_agents sc_N21).
  Proof.
    rewrite sc_agents_N12, sc_agents_N21.
    rewrite (map_app cm_pair (sc_C ++ sc_F1) sc_F2p).
    rewrite (map_app cm_pair sc_C sc_F1).
    rewrite sc_map_C, sc_map_F1, sc_map_F2p.
    exact sc_perm_blocks.
  Qed.

  (* --- [ni_inj]: [comm_map] is injective on the agents of [sc_N12] --- *)

  (* The three blocks of [sc_N12]'s agents, by id. *)
  Definition ids_C   := map fst sc_C.
  Definition ids_F1  := map fst sc_F1.
  Definition ids_F2p := map fst sc_F2p.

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

  Definition ids_N12 := (ids_C ++ ids_F1) ++ ids_F2p.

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

  Lemma ids_N12_eq :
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
  Lemma sc_ni_inj : forall a1 a2,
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

End CommutationPreAgent.
