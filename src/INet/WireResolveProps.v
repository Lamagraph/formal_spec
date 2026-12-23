(**
 * WireResolveProps — wire-component facts and reverse-resolution-chain
 * lemmas.
 *
 * The property sections of the splice machinery about the *components* of
 * the wire: the decidable equalities on port references and links
 * ([port_ref_eqb_spec], [link_eqb_spec]), deduplication preserving
 * membership, the far-endpoint facts ([far_endpoint_in_Some],
 * [wire_far_endpoints]), the rewire characterizations ([rewire_at_bound_cases],
 * [rewire_endpoint_cases]), the hand-off-aware resolution facts
 * ([is_fresh_handoff_target], [resolve_ho_split], [resolve_plain_implies_ho])
 * and the reverse-resolution-chain lemmas ([rev_step], [rev_chain_from],
 * [dist_to] and the lemmas characterizing them).
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [Net], [Freshen], [Agent], [Boundary], [WireResolve], [Rewire],
 * [RawSplice], [SpliceLookup] and [RewireInj] and is depended on by
 * [WireSeparation], [ResolveWalk] and [Splice].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import WireResolve.
Require Import Rewire.
Require Import RawSplice.
Require Import SpliceLookup.
Require Import RewireInj.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the freshening arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.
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

(** [link_eqb] reflects equality on links. *)
Lemma link_eqb_spec (x y : port_ref * port_ref) :
  link_eqb x y = true <-> x = y.
Proof.
  split.
  - (* true -> equal *)
    intros Ht.
    destruct x as [[x1 u1] [x2 u2]]; destruct y as [[y1 v1] [y2 v2]].
    unfold link_eqb, port_ref_eqb in Ht.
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
    unfold link_eqb, port_ref_eqb.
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
  - set (E := existsb (fun y : port_ref * port_ref => link_eqb h y) (remove_dup_links t)).
    change (In x (if E then remove_dup_links t else h :: remove_dup_links t)).
    destruct E eqn:HE.
    + (* [h] duplicates a kept element *)
      change (In x (remove_dup_links t)).
      destruct H as [Hx|Hx].
      * subst x.
        apply (proj1 (existsb_exists (fun y : port_ref * port_ref => link_eqb h y)
                                     (remove_dup_links t))) in HE.
        destruct HE as [y [Hy Hhy]].
        apply (proj1 (link_eqb_spec h y)) in Hhy.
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

