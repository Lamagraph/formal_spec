(**
 * SpliceLookup — lookup, label, main-port and rewire-characterization facts.
 *
 * The property sections of the splice machinery that characterize how the raw
 * splice behaves on the *structure* of the net: left-to-right lookup on a
 * concatenation, the agent-label facts (fresh and kept agents), the list facts
 * used by the well-formedness proof, the fact that the main port is used only
 * by the main link, and the characterization of [rewire_endpoint] (how it acts
 * on the fired agents, the kept agents, and the hand-off / wire cases).
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [Net], [Agent], [Freshen], [Boundary], [Rewire] and [RawSplice]
 * and is depended on by [RewireValid], [RewireInj] and [Splice].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Net.
Require Import NetIso.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import Rewire.
Require Import RawSplice.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the rewire arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.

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

