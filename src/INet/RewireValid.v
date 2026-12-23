(**
 * RewireValid — connection-lookup, hand-off-port-uniqueness and
 * rewire-validity facts.
 *
 * The property sections establishing that the rewired endpoints produced by
 * the raw splice are *valid* splice ports: the connection-lookup facts
 * (relating [bound_flat], [conn_of_bound] and [handoff_port]), the hand-off
 * port uniqueness facts (a hand-off port occurs at a unique boundary
 * position), and [rewire_endpoint_valid] (every rewired endpoint is a port of
 * the spliced net).
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [SpliceLookup], [Net], [Agent], [Freshen], [Boundary], [Rewire]
 * and [RawSplice] and is depended on by [RewireInj] and [Splice].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import Rewire.
Require Import RawSplice.
Require Import SpliceLookup.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the rewire arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Connection lookup facts *)

(** [In i (bound_flat conn)] means some connection in [conn] carries the
    [EpBound i] endpoint. *)
Lemma bound_flat_In (A : Type) (conn : list (connection A)) (i : nat) :
  In i (bound_flat A conn) -> exists c, In c conn /\ conn_contains_bound A c i = true.
Proof.
  induction conn as [|c rest IH]; intros Hin.
  - inversion Hin.
  - simpl in Hin.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hin.
    + (* (EpBound i1, EpBound i2) *)
      destruct Hin as [H|Hin].
      * subst i. exists (EpBound i1, EpBound i2). split; [left; reflexivity | ].
        simpl. assert (Ht : Nat.eqb i1 i1 = true). { apply (proj2 (Nat.eqb_eq i1 i1)). reflexivity. }
        rewrite Ht. simpl. reflexivity.
      * destruct Hin as [H|Hin].
        ** subst i. exists (EpBound i1, EpBound i2). split; [left; reflexivity | ].
           simpl. assert (Ht : Nat.eqb i2 i2 = true). { apply (proj2 (Nat.eqb_eq i2 i2)). reflexivity. }
           rewrite Ht. rewrite Bool.orb_true_r. reflexivity.
        ** apply IH in Hin. destruct Hin as [c [Hc Hcb]].
           exists c. split; [right; assumption | assumption].
    + (* (EpBound i1, EpAgent p2) *)
      destruct Hin as [H|Hin].
      * subst i. exists (EpBound i1, EpAgent p2). split; [left; reflexivity | ].
        simpl. assert (Ht : Nat.eqb i1 i1 = true). { apply (proj2 (Nat.eqb_eq i1 i1)). reflexivity. }
        rewrite Ht. simpl. reflexivity.
      * apply IH in Hin. destruct Hin as [c [Hc Hcb]].
        exists c. split; [right; assumption | assumption].
    + (* (EpAgent p1, EpBound i2) *)
      destruct Hin as [H|Hin].
      * subst i. exists (EpAgent p1, EpBound i2). split; [left; reflexivity | ].
        simpl. assert (Ht : Nat.eqb i2 i2 = true). { apply (proj2 (Nat.eqb_eq i2 i2)). reflexivity. }
        rewrite Ht. simpl. reflexivity.
      * apply IH in Hin. destruct Hin as [c [Hc Hcb]].
        exists c. split; [right; assumption | assumption].
    + (* (EpAgent _, EpAgent _): the flat contribution is nil *)
      apply IH in Hin. destruct Hin as [c [Hc Hcb]].
      exists c. split; [right; assumption | assumption].
Qed.

(** [find] returns [Some] when some element of the list satisfies the
    predicate. *)
Lemma find_Some (X : Type) (P : X -> bool) (l : list X) :
  (exists x, In x l /\ P x = true) -> exists x, find P l = Some x.
Proof.
  induction l as [|x rest IH]; intros Hex.
  - destruct Hex as [x [Hx _]]. inversion Hx.
  - destruct (P x) eqn:Hpx.
    + destruct Hex as [y [Hy HyP]].
      exists x. simpl. rewrite Hpx. simpl. reflexivity.
    + destruct Hex as [y [Hy HyP]].
      destruct Hy as [|Hy].
      * exfalso. subst y. rewrite Hpx in HyP. discriminate HyP.
      * destruct (IH (ex_intro _ y (conj Hy HyP))) as [z Hz].
        exists z. simpl. rewrite Hpx. simpl. exact Hz.
Qed.

(** Under [conn_valid] and [i] in range, the lookup [conn_of_bound] succeeds:
    there is a connection in [conn] containing [EpBound i]. *)
Lemma conn_of_bound_Some (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn)
      (i : nat) (Hrange : i < Ar (fst lhs) + Ar (snd lhs)) :
  exists c, conn_of_bound A conn i = Some c /\ In c conn.
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  change (i < n) in Hrange.
  assert (Hin : In i (bound_flat A conn)).
  { apply (Permutation_in i (Permutation_sym (conn_valid_bound A Ar lhs rhs conn H))).
    apply (proj2 (in_seq n 0 i)).
    split; [lia | lia]. }
  destruct (bound_flat_In A conn i Hin) as [c [Hc Hcb]].
  set (P := fun c : connection A => conn_contains_bound A c i).
  destruct (find_Some _ P conn (ex_intro _ c (conj Hc Hcb))) as [c' Hfind].
  exists c'.
  split.
  - unfold conn_of_bound. exact Hfind.
  - exact (proj1 (find_some P conn Hfind)).
Qed.

(** The hand-off port of a connection in [cs] occurs in [agent_flat cs]: a
    hand-off contributes exactly its [EpAgent] port to the flattened agent
    list. This is the bridge from a looked-up hand-off port to the RHS
    interface (via [conn_valid_agent]). *)
Lemma handoff_port_in_agent_flat (A : Type) (cs : list (connection A)) (c : connection A)
      (pr : port_ref)
      (Hc : In c cs) (Hhp : handoff_port A c = Some pr) :
  In pr (agent_flat A cs).
Proof.
  induction cs as [|c0 rest IH].
  - inversion Hc.
  - destruct Hc as [Hhead|Htail].
    + subst c.
      destruct c0 as [e1 e2]; destruct e1; destruct e2; simpl in Hhp; try discriminate Hhp.
      * injection Hhp as Hpr. subst p. simpl. left. reflexivity.
      * injection Hhp as Hpr. subst p. simpl. left. reflexivity.
    + apply IH in Htail.
      destruct c0 as [e1 e2]; destruct e1; destruct e2; simpl.
      * exact Htail.
      * right. exact Htail.
      * right. exact Htail.
      * right. right. exact Htail.
Qed.

(** [bound_pos_of] on an in-range aux port of [a1] (resp. [a2]) yields the
    corresponding boundary position. These pin down the positional convention
    used by [rewire_endpoint]. *)
Lemma bound_pos_of_a1 (Ar_alpha Ar_beta : nat) (a1 a2 : nat) (p : nat)
      (Hlo : Nat.leb 1 p = true) (Hhi : Nat.leb p Ar_alpha = true) :
  bound_pos_of Ar_alpha Ar_beta a1 a2 (a1, p) = Some (p - 1).
Proof.
  destruct p eqn:Hp.
  - simpl in Hlo. discriminate Hlo.
  - simpl.
    assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
    rewrite Heq.
    simpl in Hhi.
    rewrite Hhi.
    simpl.
    reflexivity.
Qed.

Lemma bound_pos_of_a2 (Ar_alpha Ar_beta : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (p : nat)
      (Hlo : Nat.leb 1 p = true) (Hhi : Nat.leb p Ar_beta = true) :
  bound_pos_of Ar_alpha Ar_beta a1 a2 (a2, p) = Some (Ar_alpha + (p - 1)).
Proof.
  destruct p eqn:Hp.
  - simpl in Hlo. discriminate Hlo.
  - simpl.
    assert (Hneqb : Nat.eqb a2 a1 = false).
    { apply (not_true_is_false (Nat.eqb a2 a1)).
      intro H. apply (proj1 (Nat.eqb_eq a2 a1)) in H. apply Hneq. symmetry. exact H. }
    rewrite Hneqb.
    simpl.
    assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
    rewrite Heq.
    simpl in Hhi.
    rewrite Hhi.
    simpl.
    reflexivity.
Qed.

(** [is_wire_bound_pos] on a boundary port [e] at position [i] is exactly
    [is_wire_conn] of the connection looked up for [i]. *)
Lemma is_wire_bound_pos_of_conn (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (i : nat) (e : port_ref)
      (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = Some i)
      (c : connection A) (Hc : conn_of_bound A (ru_conn r) i = Some c) :
  is_wire_bound_pos A Ar a1 a2 r e = is_wire_conn A c.
Proof.
  unfold is_wire_bound_pos.
  rewrite Hpos.
  rewrite Hc.
  simpl.
  reflexivity.
Qed.

(** If an end [e] of a link [l] is a wire boundary position, then [l] is
    incident to a wire boundary. *)
Lemma link_incident_wire_bound_end (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (l : port_ref * port_ref) (e : port_ref)
      (He : link_end l e)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r e = true) :
  link_incident_wire_bound A Ar a1 a2 r l = true.
Proof.
  unfold link_incident_wire_bound.
  destruct He as [He|He].
  - subst e. rewrite Hwb. simpl. reflexivity.
  - subst e. rewrite Hwb. rewrite Bool.orb_true_r. reflexivity.
Qed.

(** A connection that carries [EpBound i] but has no hand-off port is a wire. *)
Lemma handoff_port_None_wire (A : Type) (c : connection A) (i : nat)
      (Hhb : conn_contains_bound A c i = true)
      (Hhp : handoff_port A c = None) :
  is_wire_conn A c = true.
Proof.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hhb, Hhp; try discriminate Hhp.
  - (* (EpBound i1, EpBound i2): a wire *)
    reflexivity.
  - (* (EpAgent _, EpAgent _): carries no EpBound — Hhb : false = true *)
    exfalso. discriminate Hhb.
Qed.

(** A **hand-off** boundary position rewires to a valid splice port: the
    hand-off port is a free port of the RHS (it occurs in [agent_flat], which
    is a permutation of the RHS interface), so its freshening is a fresh agent
    of the RHS with an in-range port. The wire case is excluded by
    [Hnotwirec]. This is the per-endpoint ingredient of [raw_splice_wf] for
    hand-off boundary ports. *)
Lemma handoff_rewire_valid (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (i : nat) (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
      (c : connection A) (Hc : conn_of_bound A (ru_conn r) i = Some c) (Hcin : In c (ru_conn r))
      (Hnotwirec : is_wire_conn A c = false)
      (e : port_ref) :
  exists la, agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_at_bound A Ar N r i e)) = Some la
            /\ port_of (rewire_at_bound A Ar N r i e) <= Ar la.
Proof.
  destruct (handoff_port A c) as [pr|] eqn:Hhp.
  - (* hand-off: rewire to freshen_pr pr *)
    assert (Hrw : rewire_at_bound A Ar N r i e = freshen_pr A N pr).
    { exact (rewire_at_bound_handoff A Ar N r i e c pr Hc Hhp). }
    assert (Haf : In pr (agent_flat A (ru_conn r))).
    { exact (handoff_port_in_agent_flat A (ru_conn r) c pr Hcin Hhp). }
    assert (Hiface : In pr (interface A Ar (ru_rhs r))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)). exact Haf. }
    assert (Hfree : is_free A Ar (ru_rhs r) pr).
    { exact (interface_free A Ar (ru_rhs r) Hrhs pr Hiface). }
    destruct Hfree as [la' [Hal' [Hpb _]]].
    assert (Hagent : In (agent_of pr, la') (nt_agents (ru_rhs r))).
    { exact (agent_label_Some_In A (ru_rhs r) (agent_of pr) la' Hal'). }
    exists la'; split; [
      rewrite Hrw;
      exact (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs (agent_of pr) la' Hagent)
    |
      rewrite Hrw;
      exact Hpb
    ].
  - (* wire: impossible (Hnotwirec) *)
    exfalso.
    assert (Hhb : conn_contains_bound A c i = true).
    { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hc)). }
    assert (Hwire : is_wire_conn A c = true).
    { exact (handoff_port_None_wire A c i Hhb Hhp). }
    rewrite Hwire in Hnotwirec. discriminate Hnotwirec.
Qed.

(**************************************************************************)
(** ** Hand-off port uniqueness *)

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

(** [agent_flat] is the flattening of [agent_ports_of] over the connections. *)
Lemma agent_flat_unfold (A : Type) (conn : list (connection A)) :
  agent_flat A conn = flat_map (agent_ports_of A) conn.
Proof.
  reflexivity.
Qed.

(** The hand-off port of a connection occurs in its agent-port segment. *)
Lemma handoff_port_Some_in_ports (A : Type) (c : connection A) (pr : port_ref)
      (Hhp : handoff_port A c = Some pr) :
  In pr (agent_ports_of A c).
Proof.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hhp; try discriminate Hhp.
  - (* (EpBound _, EpAgent p) *)
    injection Hhp as Hpr. subst p. left. reflexivity.
  - (* (EpAgent p, EpBound _) *)
    injection Hhp as Hpr. subst p. left. reflexivity.
Qed.

(** An element that occurs in both halves of an append occurs twice, so the
    append is not [NoDup]. *)
Lemma nodup_app_disjoint (B : Type) (l1 l2 : list B) (x : B) :
  NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y t1 IH]; intros Hnd Hx1 Hx2.
  - inversion Hx1.
  - inversion Hnd.
    destruct Hx1 as [Hx1'|Hx1'].
    + subst x.
      apply H1.
      apply (proj2 (in_app_iff t1 l2 y)).
      right.
      exact Hx2.
    + apply IH.
      * exact H2.
      * exact Hx1'.
      * exact Hx2.
Qed.

(** An element of the segment [f a] for [a] in [t] occurs in
    [flat_map f t]. *)
Lemma In_seg_flat_map (A B : Type) (f : A -> list B) (t : list A) (a : A) (x : B)
      (Ha : In a t) (Hxa : In x (f a)) :
  In x (flat_map f t).
Proof.
  induction t as [|h t' IH]; simpl.
  - inversion Ha.
  - destruct Ha as [Ha'|Ha'].
    + subst a.
      apply (proj2 (in_app_iff (f h) (flat_map f t') x)).
      left. exact Hxa.
    + apply (proj2 (in_app_iff (f h) (flat_map f t') x)).
      right. exact (IH Ha').
Qed.

(** An element that occurs in the segments of two distinct elements of [l]
    occurs twice in [flat_map f l]. *)
Lemma flat_map_nodup_disjoint_segments (A B : Type) (f : A -> list B) (l : list A)
      (a b : A) (x : B)
      (Hnd : NoDup (flat_map f l))
      (Ha : In a l) (Hb : In b l) (Hab : a <> b)
      (Hxa : In x (f a)) (Hxb : In x (f b)) : False.
Proof.
  intros.
  revert Hnd Ha Hb Hab Hxa Hxb.
  induction l as [|h t IH]; intros Hnd Ha Hb Hab Hxa Hxb.
  - inversion Ha.
  - simpl in Hnd.
    destruct Ha as [Ha'|Ha'].
    + subst a.
      destruct Hb as [Hb'|Hb'].
      * subst b. apply Hab. reflexivity.
      * exfalso.
        apply (nodup_app_disjoint B (f h) (flat_map f t) x);
          [ exact Hnd | exact Hxa | exact (In_seg_flat_map A B f t b x Hb' Hxb) ].
    + destruct Hb as [Hb'|Hb'].
      * subst b.
        exfalso.
        apply (nodup_app_disjoint B (f h) (flat_map f t) x);
          [ exact Hnd | exact Hxb | exact (In_seg_flat_map A B f t a x Ha' Hxa) ].
      * apply IH; [ exact (NoDup_app_remove_l (f h) (flat_map f t) Hnd)
                  | exact Ha'
                  | exact Hb'
                  | exact Hab
                  | exact Hxa
                  | exact Hxb ].
Qed.

(** A hand-off connection carries exactly one [EpBound] endpoint, so the
    boundary positions it contains coincide. *)
Lemma handoff_conn_single_bound (A : Type) (c : connection A) (pr : port_ref)
      (Hhp : handoff_port A c = Some pr)
      (i j : nat)
      (Hbi : conn_contains_bound A c i = true)
      (Hbj : conn_contains_bound A c j = true) :
  i = j.
Proof.
  destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
    simpl in Hhp, Hbi, Hbj; try discriminate Hhp.
  - (* (EpBound i1, EpAgent p2) *)
    injection Hhp as Hpr. subst p2.
    apply (proj1 (Nat.eqb_eq i1 i)) in Hbi. subst i.
    apply (proj1 (Nat.eqb_eq i1 j)) in Hbj.
    exact Hbj.
  - (* (EpAgent p1, EpBound i2) *)
    injection Hhp as Hpr. subst p1.
    apply (proj1 (Nat.eqb_eq i2 i)) in Hbi. subst i.
    apply (proj1 (Nat.eqb_eq i2 j)) in Hbj.
    exact Hbj.
Qed.

(** An endpoint at [a1] on an in-range auxiliary port of a link that is not
    incident to a wire boundary is a **hand-off**: it rewires to the freshened
    hand-off port of the connection at boundary position [p - 1]. The witness
    carries the connection and the port, for the uniqueness arguments. *)
Lemma rewire_endpoint_a1_handoff (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref)
      (Hnotwire : link_incident_wire_bound A Ar a1 a2 r l = false)
      (p : nat)
      (Hlo : Nat.leb 1 p = true)
      (Hhi : Nat.leb p (Ar (fst (ru_lhs r))) = true)
      (He : link_end l (a1, p)) :
  exists (c : connection A) (pi : port_ref),
    conn_of_bound A (ru_conn r) (p - 1) = Some c
    /\ In c (ru_conn r)
    /\ handoff_port A c = Some pi
    /\ rewire_endpoint A Ar N a1 a2 r (a1, p) = freshen_pr A N pi.
Proof.
  set (i := p - 1).
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  {
    apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r))))) in Hhi.
    apply (proj1 (Nat.leb_le 1 p)) in Hlo.
    lia.
  }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
  assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a1, p) = Some i).
  { exact (bound_pos_of_a1 (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 p Hlo Hhi). }
  assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = is_wire_conn A c).
  { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a1, p) Hpos c Hc). }
  assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = false).
  {
    destruct (is_wire_bound_pos A Ar a1 a2 r (a1, p)) eqn:Hwbv.
    - exfalso.
      assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
      { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a1, p) He Hwbv). }
      rewrite Ht in Hnotwire. discriminate Hnotwire.
    - reflexivity.
  }
  rewrite Hwb in Hnotwb.
  assert (Hhb : conn_contains_bound A c i = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hc)). }
  destruct (handoff_port A c) as [pi|] eqn:Hhp.
  - (* Some pi: the hand-off case *)
    exists c, pi.
    refine (conj Hc (conj Hcin (conj Hhp _))).
    assert (Hrw : rewire_endpoint A Ar N a1 a2 r (a1, p) = rewire_at_bound A Ar N r i (a1, p)).
    { exact (rewire_endpoint_a1 A Ar N a1 a2 r p Hlo Hhi). }
    rewrite Hrw.
    exact (rewire_at_bound_handoff A Ar N r i (a1, p) c pi Hc Hhp).
  - (* None: a wire — impossible (Hnotwb) *)
    exfalso.
    assert (Hwire : is_wire_conn A c = true).
    { exact (handoff_port_None_wire A c i Hhb Hhp). }
    rewrite Hwire in Hnotwb. discriminate Hnotwb.
Qed.

(** The [a2] counterpart of [rewire_endpoint_a1_handoff], at boundary position
    [Ar (fst (ru_lhs r)) + (p - 1)]. *)
Lemma rewire_endpoint_a2_handoff (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref)
      (Hnotwire : link_incident_wire_bound A Ar a1 a2 r l = false)
      (p : nat)
      (Hlo : Nat.leb 1 p = true)
      (Hhi : Nat.leb p (Ar (snd (ru_lhs r))) = true)
      (He : link_end l (a2, p)) :
  exists (c : connection A) (pi : port_ref),
    conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1)) = Some c
    /\ In c (ru_conn r)
    /\ handoff_port A c = Some pi
    /\ rewire_endpoint A Ar N a1 a2 r (a2, p) = freshen_pr A N pi.
Proof.
  set (i := Ar (fst (ru_lhs r)) + (p - 1)).
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  {
    apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r))))) in Hhi.
    apply (proj1 (Nat.leb_le 1 p)) in Hlo.
    lia.
  }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
  assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a2, p) = Some i).
  { exact (bound_pos_of_a2 (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq p Hlo Hhi). }
  assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = is_wire_conn A c).
  { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a2, p) Hpos c Hc). }
  assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = false).
  {
    destruct (is_wire_bound_pos A Ar a1 a2 r (a2, p)) eqn:Hwbv.
    - exfalso.
      assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
      { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a2, p) He Hwbv). }
      rewrite Ht in Hnotwire. discriminate Hnotwire.
    - reflexivity.
  }
  rewrite Hwb in Hnotwb.
  assert (Hhb : conn_contains_bound A c i = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hc)). }
  destruct (handoff_port A c) as [pi|] eqn:Hhp.
  - (* Some pi: the hand-off case *)
    exists c, pi.
    refine (conj Hc (conj Hcin (conj Hhp _))).
    assert (Hrw : rewire_endpoint A Ar N a1 a2 r (a2, p) = rewire_at_bound A Ar N r i (a2, p)).
    { exact (rewire_endpoint_a2 A Ar N a1 a2 r Hneq p Hlo Hhi). }
    rewrite Hrw.
    exact (rewire_at_bound_handoff A Ar N r i (a2, p) c pi Hc Hhp).
  - (* None: a wire — impossible (Hnotwb) *)
    exfalso.
    assert (Hwire : is_wire_conn A c = true).
    { exact (handoff_port_None_wire A c i Hhb Hhp). }
    rewrite Hwire in Hnotwb. discriminate Hnotwb.
Qed.

(** Two in-range boundary positions whose connections are hand-offs carrying
    the same port are the same position: distinct connections carry distinct
    agent ports ([conn_valid_agent_nodup], via [agent_flat_unfold] and
    [flat_map_nodup_disjoint_segments]), and a hand-off connection carries a
    unique [EpBound] ([handoff_conn_single_bound]). This is the [NoDup_nth]-
    style ingredient of [rewire_endpoint_inj] and [rewire_endpoint_distinct_ends]. *)
Lemma handoff_ports_distinct_positions (A : Type) (Ar : A -> nat) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (i j : nat)
      (ci cj : connection A)
      (Hci : conn_of_bound A (ru_conn r) i = Some ci)
      (Hcj : conn_of_bound A (ru_conn r) j = Some cj)
      (Hinci : In ci (ru_conn r)) (Hincj : In cj (ru_conn r))
      (pi pj : port_ref)
      (Hpi : handoff_port A ci = Some pi)
      (Hpj : handoff_port A cj = Some pj)
      (Heq : pi = pj) :
  i = j.
Proof.
  subst pj.
  assert (Hnd : NoDup (agent_flat A (ru_conn r))).
  { exact (conn_valid_agent_nodup A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn Hrhs). }
  rewrite (agent_flat_unfold A (ru_conn r)) in Hnd.
  assert (Hpi1 : In pi (agent_ports_of A ci)).
  { exact (handoff_port_Some_in_ports A ci pi Hpi). }
  assert (Hpi2 : In pi (agent_ports_of A cj)).
  { exact (handoff_port_Some_in_ports A cj pi Hpj). }
  assert (Hcc : ci = cj).
  {
    apply NNPP.
    intro Hneqc.
    apply (flat_map_nodup_disjoint_segments (connection A) port_ref (agent_ports_of A) (ru_conn r) ci cj pi).
    - exact Hnd.
    - exact Hinci.
    - exact Hincj.
    - exact Hneqc.
    - exact Hpi1.
    - exact Hpi2.
  }
  subst cj.
  assert (Hbi : conn_contains_bound A ci i = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c i) (ru_conn r) Hci)). }
  assert (Hbj : conn_contains_bound A ci j = true).
  { exact (proj2 (find_some (fun c : connection A => conn_contains_bound A c j) (ru_conn r) Hcj)). }
  exact (handoff_conn_single_bound A ci pi Hpi i j Hbi Hbj).
Qed.

(**************************************************************************)
(** ** Rewired endpoints are valid splice ports *)

(** Every endpoint of a non-main–main link of [N] rewires to a valid port of
    the splice: the agent it refers to is present in the splice, and the port
    number is in range for that agent's arity. This is the per-endpoint
    ingredient of the [wf_links] field of [raw_splice_wf].

    The proof splits on the agent [x] of the endpoint [(x, p)]:
    * [x] is neither [a1] nor [a2]: the endpoint is kept ([rewire_endpoint_kept])
      and inherits its label and port bound from [N];
    * [x = a1] (resp. [x = a2]): the endpoint must sit on an auxiliary port in
      range — port [0] would make the link the main–main link (excluded by
      [Hnotmm] via [main_port_only_main_link]), and a port above the arity is
      excluded by [wf_links] — so it is rewired ([rewire_endpoint_a1] /
      [rewire_endpoint_a2]) to a freshened RHS free port, whose label and bound
      come from the RHS interface. *)
Lemma rewire_endpoint_valid (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α)
      (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N)
      (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref)
      (Hl : In l (nt_links N))
      (Hnotmm : is_main_main_link a1 a2 l = false)
      (Hnotwire : link_incident_wire_bound A Ar a1 a2 r l = false)
      (e : port_ref)
      (He : link_end l e) :
  exists la, agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r e)) = Some la
            /\ port_of (rewire_endpoint A Ar N a1 a2 r e) <= Ar la.
Proof.
  set (sp := raw_splice A Ar N a1 a2 r).
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  destruct e as [x p].
  (* (x, p) is an endpoint of l, so x is an agent of N and p is in range for
     x's arity: p <= Ar la whenever agent_label N x = Some la. *)
  assert (Hxbound : forall la, agent_label A N x = Some la -> p <= Ar la).
  {
    intros la Hal.
    destruct l as [[a pa] [b pb]].
    destruct He as [He|He].
    - (* e = fst l = (a, pa) *)
      injection He as Ha Hpa. subst a pa.
      destruct (wf_link_agents A Ar N Hwf x b p pb Hl) as [Hxa Hxb].
      destruct (agent_label A N b) as [lb|] eqn:Hlbl.
      + destruct (wf_links Hwf x b p pb Hl) as [_ [_ Hbnd]].
        exact (proj1 (Hbnd la lb Hal Hlbl)).
      + exfalso. apply Hxb. exact Hlbl.
    - (* e = snd l = (b, pb) *)
      injection He as Hb Hpb. subst b pb.
      destruct (wf_link_agents A Ar N Hwf a x pa p Hl) as [Hxa Hxx].
      destruct (agent_label A N a) as [laa|] eqn:Halaa.
      + destruct (wf_links Hwf a x pa p Hl) as [_ [_ Hbnd]].
        exact (proj2 (Hbnd laa la Halaa Hal)).
      + exfalso. apply Hxa. exact Halaa.
  }
  (* Split on whether x is a1, a2, or neither. *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - (* x = a1 *)
    apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* 1 <= p <= Ar (fst (ru_lhs r)): hand-off boundary position p - 1 *)
        set (i := p - 1).
        assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        {
          apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r))))) in Hhi.
          apply (proj1 (Nat.leb_le 1 p)) in Hlo.
          rewrite Hlhs in Hhi. simpl in Hhi.
          rewrite Hlhs. simpl. lia.
        }
        destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
        assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a1, p) = Some i).
        {
          assert (Hhar : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
          rewrite Hhar.
          assert (Hhi' : Nat.leb p (Ar α) = true). { rewrite <- Hhar. exact Hhi. }
          exact (bound_pos_of_a1 (Ar α) (Ar (snd (ru_lhs r))) a1 a2 p Hlo Hhi').
        }
        assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = is_wire_conn A c).
        { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a1, p) Hpos c Hc). }
        assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a1, p) = false).
        {
          destruct (is_wire_bound_pos A Ar a1 a2 r (a1, p)) eqn:Hwbv.
          - exfalso.
            assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
            { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a1, p) He Hwbv). }
            rewrite Ht in Hnotwire. discriminate Hnotwire.
          - reflexivity.
        }
        rewrite Hwb in Hnotwb.
        (* Hnotwb : is_wire_conn A c = false — the position is a hand-off. *)
        assert (Hh : exists la, agent_label A sp (agent_of (rewire_at_bound A Ar N r i (a1, p))) = Some la
                             /\ port_of (rewire_at_bound A Ar N r i (a1, p)) <= Ar la).
        { exact (handoff_rewire_valid A Ar N a1 a2 r Hrhs Hconn i Hrange c Hc Hcin Hnotwb (a1, p)). }
        destruct Hh as [la [Hal Hpb]].
        assert (Hrw : rw (a1, p) = rewire_at_bound A Ar N r i (a1, p)).
        { exact (rewire_endpoint_a1 A Ar N a1 a2 r p Hlo Hhi). }
        rewrite <- Hrw in Hal, Hpb.
        exists la; split; assumption.
      * (* p > Ar (fst (ru_lhs r)): kept as (a1, p) — impossible *)
        assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
        rewrite Har in Hhi.
        change (Nat.leb p (Ar α) = false) in Hhi.
        assert (Hle : p <= Ar α). { exact (Hxbound α Hla). }
        assert (Ht : Nat.leb p (Ar α) = true).
        { apply (proj2 (Nat.leb_le p (Ar α))). exact Hle. }
        rewrite Ht in Hhi. discriminate Hhi.
    + (* p = 0: kept as (a1, 0) — impossible (would be the main–main link) *)
      (* Nat.leb 1 p = false means p = 0. *)
      assert (Hp0 : p = 0).
      { destruct p eqn:Hp.
        - reflexivity.
        - simpl in Hlo. discriminate Hlo. }
      subst p.
      (* Now e = (a1, 0), so l ends at (a1, 0). *)
      assert (Hmm : is_main_main_link a1 a2 l = true).
      { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He). }
      rewrite Hmm in Hnotmm. discriminate Hnotmm.
  - (* x ≠ a1 *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        { destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        - (* 1 <= p <= Ar (snd (ru_lhs r)): hand-off boundary position
              Ar α + (p - 1) *)
          set (i := Ar (fst (ru_lhs r)) + (p - 1)).
          assert (Hneq : a1 <> a2).
          { unfold is_active_pair in Hap. destruct Hap as [Hneq _]. exact Hneq. }
          assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
          {
            apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r))))) in Hhi.
            apply (proj1 (Nat.leb_le 1 p)) in Hlo.
            rewrite Hlhs in Hhi. simpl in Hhi.
            unfold i. rewrite Hlhs. simpl. lia.
          }
          destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
          assert (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 (a2, p) = Some i).
          {
            assert (Hhar : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
            assert (Hhar2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
            rewrite Hhar, Hhar2.
            assert (Hhi' : Nat.leb p (Ar β) = true). { rewrite <- Hhar2. exact Hhi. }
            assert (Hbp : bound_pos_of (Ar α) (Ar β) a1 a2 (a2, p) = Some (Ar α + (p - 1))).
            { exact (bound_pos_of_a2 (Ar α) (Ar β) a1 a2 Hneq p Hlo Hhi'). }
            rewrite Hbp.
            f_equal.
            unfold i.
            rewrite <- Hhar.
            reflexivity.
          }
          assert (Hwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = is_wire_conn A c).
          { exact (is_wire_bound_pos_of_conn A Ar a1 a2 r i (a2, p) Hpos c Hc). }
          assert (Hnotwb : is_wire_bound_pos A Ar a1 a2 r (a2, p) = false).
          {
            destruct (is_wire_bound_pos A Ar a1 a2 r (a2, p)) eqn:Hwbv.
            - exfalso.
              assert (Ht : link_incident_wire_bound A Ar a1 a2 r l = true).
              { exact (link_incident_wire_bound_end A Ar a1 a2 r l (a2, p) He Hwbv). }
              rewrite Ht in Hnotwire. discriminate Hnotwire.
            - reflexivity.
          }
          rewrite Hwb in Hnotwb.
          (* Hnotwb : is_wire_conn A c = false — the position is a hand-off. *)
          assert (Hh : exists la, agent_label A sp (agent_of (rewire_at_bound A Ar N r i (a2, p))) = Some la
                               /\ port_of (rewire_at_bound A Ar N r i (a2, p)) <= Ar la).
          { exact (handoff_rewire_valid A Ar N a1 a2 r Hrhs Hconn i Hrange c Hc Hcin Hnotwb (a2, p)). }
          destruct Hh as [la [Hal Hpb]].
          assert (Hrw : rw (a2, p) = rewire_at_bound A Ar N r i (a2, p)).
          { exact (rewire_endpoint_a2 A Ar N a1 a2 r Hneq p Hlo Hhi). }
          rewrite <- Hrw in Hal, Hpb.
          exists la; split; assumption.
        - (* p > Ar (snd (ru_lhs r)): kept as (a2, p) — impossible *)
          assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
          rewrite Har in Hhi.
          change (Nat.leb p (Ar β) = false) in Hhi.
          assert (Hle : p <= Ar β). { exact (Hxbound β Hlb). }
          assert (Ht : Nat.leb p (Ar β) = true).
          { apply (proj2 (Nat.leb_le p (Ar β))). exact Hle. }
          rewrite Ht in Hhi. discriminate Hhi.
        }
      * (* p = 0: kept as (a2, 0) — impossible (would be the main–main link) *)
        (* Nat.leb 1 p = false means p = 0. *)
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        (* Now e = (a2, 0), so l ends at (a2, 0). *)
        assert (Hmm : is_main_main_link a1 a2 l = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He). }
        rewrite Hmm in Hnotmm. discriminate Hnotmm.
    + (* x ≠ a2: kept *)
      (* The endpoint is kept unchanged. *)
      assert (Hrw : rw (x, p) = (x, p)).
      { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
      (* x is an agent of N (an endpoint agent of l). *)
      assert (Hxa : has_agent A N x).
      {
        destruct l as [[a pa] [b pb]].
        destruct He as [He|He].
        + injection He as Ha Hpa. subst a pa.
          exact (proj1 (wf_link_agents A Ar N Hwf x b p pb Hl)).
        + injection He as Hb Hpb. subst b pb.
          exact (proj2 (wf_link_agents A Ar N Hwf a x pa p Hl)).
      }
      destruct (agent_label A N x) as [la|] eqn:Hal.
      * (* x has label la in N; it is kept in the splice with the same label. *)
        assert (Hx1p : x <> a1).
        { intro H. subst x.
          assert (Ht : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
          rewrite Ht in Hx1. discriminate Hx1. }
        assert (Hx2p : x <> a2).
        { intro H. subst x.
          assert (Ht : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
          rewrite Ht in Hx2. discriminate Hx2. }
        exists la; split; [
          (* agent_label sp x = Some la *)
          rewrite Hrw;
          exact (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf x la Hx1p Hx2p Hal)
        |
          (* p <= Ar la *)
          rewrite Hrw;
          exact (Hxbound la eq_refl)
        ].
      * (* x has no label in N — impossible (x is an agent of N). *)
        exfalso. apply Hxa. exact Hal.
Qed.

