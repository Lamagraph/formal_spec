(**
 * WireSeparation — wire-link endpoint-separation lemmas and counting
 * helpers.
 *
 * The property section separating the endpoints of materialized wire links
 * from the endpoints of the other two components of [splice_links] (the
 * rewired kept links and the freshened RHS links) and from each other: the
 * [bound_seg] per-connection boundary-position segment and its unfolding
 * facts, the wire-partner facts ([wire_partner_sym],
 * [wire_partner_Some_is_wire_bound], [wire_partner_preserves_wire_bound]),
 * the carried-endpoint facts ([resolve_wire_endpoint_Some_carried],
 * [resolve_wire_endpoint_ho_Some_carrier], [wire_end_carried],
 * [wire_end_not_in_kept]) and the [occ_count]/[fold_right_sum] counting
 * helpers used to argue multiplicity.
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [WireResolveProps], [Net], [Freshen], [Agent], [Boundary],
 * [WireResolve], [Rewire], [RawSplice], [SpliceLookup], [RewireValid] and
 * [RewireInj] and is depended on by [ResolveWalk] and [Splice].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import WireResolve.
Require Import Rewire.
Require Import RawSplice.
Require Import SpliceLookup.
Require Import RewireValid.
Require Import RewireInj.
Require Import WireResolveProps.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the freshening arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.
(**************************************************************************)
(** ** Wire-link endpoint separation *)

(** The lemmas in this section separate the endpoints of materialized wire
    links from the endpoints of the other two components of [splice_links]
    (the rewired kept links and the freshened RHS links) and from each other.
    Together with the kept/fresh cases (discharged by [rewire_endpoint_inj]
    and friends) they cover the [wf_ports] and [wf_ends] obligations of
    [raw_splice_wf] for the wire component. *)

(** [bound_pos_of] and [bound_port_of_pos] are inverses on in-range positions. *)
Lemma bound_pos_of_bound_port_of_pos (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (i : nat)
      (Hrange : i < aa + ab) :
  bound_pos_of aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 i) = Some i.
Proof.
  unfold bound_port_of_pos.
  destruct (Nat.ltb i aa) eqn:Hi.
  - (* i < aa: bound port is (a1, i + 1) *)
    change (bound_pos_of aa ab a1 a2 (a1, i + 1) = Some i).
    assert (Hlt : i < aa).
    { apply (proj1 (Nat.ltb_lt i aa)) in Hi. exact Hi. }
    unfold bound_pos_of.
    change ((if Nat.eqb a1 a1 then
              (if Nat.leb 1 (i + 1) && Nat.leb (i + 1) aa then Some ((i + 1) - 1) else None)
             else
              (if Nat.eqb a1 a2 then
                (if Nat.leb 1 (i + 1) && Nat.leb (i + 1) ab then Some (aa + ((i + 1) - 1)) else None)
               else None))
            = Some i).
    destruct (Nat.eqb a1 a1) eqn:Hb1.
    + (* true *)
      destruct (Nat.leb 1 (i + 1) && Nat.leb (i + 1) aa) eqn:Hb2.
      ** (* true *)
        f_equal.
        lia.
      ** (* false: but the condition holds *)
        exfalso.
        assert (Htrue : (1 <=? i + 1) && (i + 1 <=? aa) = true).
        { apply (proj2 (andb_true_iff (1 <=? i + 1) (i + 1 <=? aa))). split.
          * apply (proj2 (Nat.leb_le 1 (i + 1))). lia.
          * apply (proj2 (Nat.leb_le (i + 1) aa)). lia. }
        rewrite Htrue in Hb2.
        discriminate Hb2.
    + (* false: but a1 = a1 *)
      exfalso.
      assert (Htrue : (a1 =? a1) = true).
      { exact (proj2 (Nat.eqb_eq a1 a1) eq_refl). }
      rewrite Htrue in Hb1.
      discriminate Hb1.
  - (* i >= aa: bound port is (a2, i - aa + 1) *)
    change (bound_pos_of aa ab a1 a2 (a2, i - aa + 1) = Some i).
    assert (Hige : aa <= i).
    { apply Nat.nlt_ge.
      intros Hlt.
      pose proof (proj2 (Nat.ltb_lt i aa) Hlt) as Hltb.
      rewrite Hltb in Hi.
      discriminate Hi. }
    unfold bound_pos_of.
    change ((if Nat.eqb a2 a1 then
              (if Nat.leb 1 (i - aa + 1) && Nat.leb (i - aa + 1) aa then Some ((i - aa + 1) - 1) else None)
             else
              (if Nat.eqb a2 a2 then
                (if Nat.leb 1 (i - aa + 1) && Nat.leb (i - aa + 1) ab then Some (aa + ((i - aa + 1) - 1)) else None)
               else None))
            = Some i).
    destruct (Nat.eqb a2 a1) eqn:Hb1.
    + (* true: but a2 <> a1 *)
      exfalso.
      apply Hneq.
      apply (proj1 (Nat.eqb_eq a2 a1)) in Hb1.
      exact (eq_sym Hb1).
    + (* false *)
      destruct (Nat.eqb a2 a2) eqn:Hb2.
      ** (* true *)
        destruct (Nat.leb 1 (i - aa + 1) && Nat.leb (i - aa + 1) ab) eqn:Hb3.
        *** (* true *)
          simpl.
          f_equal.
          lia.
        *** (* false: but the condition holds *)
          exfalso.
          assert (Htrue : (1 <=? i - aa + 1) && (i - aa + 1 <=? ab) = true).
          { apply (proj2 (andb_true_iff (1 <=? i - aa + 1) (i - aa + 1 <=? ab))). split.
            * apply (proj2 (Nat.leb_le 1 (i - aa + 1))). lia.
            * apply (proj2 (Nat.leb_le (i - aa + 1) ab)). lia. }
          rewrite Htrue in Hb3.
          discriminate Hb3.
      ** (* false: but a2 = a2 *)
        exfalso.
        assert (Htrue : (a2 =? a2) = true).
        { exact (proj2 (Nat.eqb_eq a2 a2) eq_refl). }
        rewrite Htrue in Hb2.
        discriminate Hb2.
Qed.

(** The boundary positions carried by a single [connection] (the per-connection
    segment that [bound_flat] flattens). *)
Definition bound_seg (A : Type) (c : connection A) : list nat :=
  match c with
  | (e1, e2) =>
      match e1, e2 with
      | EpBound i1, EpBound i2 => i1 :: i2 :: nil
      | EpBound i1, EpAgent _ => i1 :: nil
      | EpAgent _, EpBound i2 => i2 :: nil
      | _, _ => nil
      end
  end.

(** [bound_flat] is the flattening of [bound_seg] over the connection list. *)
Lemma bound_flat_unfold_seg (A : Type) (conn : list (connection A)) :
  bound_flat A conn = flat_map (bound_seg A) conn.
Proof.
  unfold bound_flat.
  change (flat_map (fun c : connection A =>
    match c with
    | (e1, e2) =>
        match e1, e2 with
        | EpBound i1, EpBound i2 => i1 :: i2 :: nil
        | EpBound i1, EpAgent _ => i1 :: nil
        | EpAgent _, EpBound i2 => i2 :: nil
        | _, _ => nil
        end
    end) conn
    = flat_map (bound_seg A) conn).
  reflexivity.
Qed.

(** A boundary position carried by a connection occurs in its [bound_seg]. *)
Lemma conn_contains_bound_In_seg (A : Type) (c : connection A) (i : nat)
      (Hcb : conn_contains_bound A c i = true) :
  In i (bound_seg A c).
Proof.
  unfold conn_contains_bound, bound_seg.
  destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
    simpl in Hcb; try discriminate Hcb.
  - (* (EpBound i1, EpBound i2) *)
    apply (proj1 (orb_true_iff (Nat.eqb i1 i) (Nat.eqb i2 i))) in Hcb.
    destruct Hcb as [Hcb|Hcb].
    + apply (proj1 (Nat.eqb_eq i1 i)) in Hcb. subst i1.
      left. reflexivity.
    + apply (proj1 (Nat.eqb_eq i2 i)) in Hcb. subst i2.
      right. left. reflexivity.
  - (* (EpBound i1, EpAgent _) *)
    apply (proj1 (Nat.eqb_eq i1 i)) in Hcb. subst i1.
    left. reflexivity.
  - (* (EpAgent _, EpBound i2) *)
    apply (proj1 (Nat.eqb_eq i2 i)) in Hcb. subst i2.
    left. reflexivity.
Qed.

(** A boundary position carried by a connection in [conn] occurs in
    [bound_flat conn]. *)
Lemma conn_contains_bound_In_flat (A : Type) (conn : list (connection A)) (c : connection A) (i : nat)
      (Hc : In c conn) (Hcb : conn_contains_bound A c i = true) :
  In i (bound_flat A conn).
Proof.
  rewrite (bound_flat_unfold_seg A conn).
  apply (In_seg_flat_map _ _ (bound_seg A) conn c i Hc).
  exact (conn_contains_bound_In_seg A c i Hcb).
Qed.

(** A boundary position carried by a connection in a valid connection list is
    in range: [i < Ar (fst lhs) + Ar (snd lhs)]. *)
Lemma conn_pos_in_range (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn)
      (c : connection A) (Hc : In c conn) (i : nat)
      (Hcb : conn_contains_bound A c i = true) :
  i < Ar (fst lhs) + Ar (snd lhs).
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  assert (Hinf : In i (bound_flat A conn)).
  { exact (conn_contains_bound_In_flat A conn c i Hc Hcb). }
  assert (Hperm : Permutation (bound_flat A conn) (seq 0 n)).
  { exact (conn_valid_bound A Ar lhs rhs conn H). }
  assert (Hin : In i (seq 0 n)).
  { apply (Permutation_in i Hperm). exact Hinf. }
  apply (proj1 (in_seq n 0 i)) in Hin.
  lia.
Qed.

(** The boundary port at an in-range position is a boundary port. *)
Lemma bound_port_is_bound_port (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2) (i : nat)
      (Hrange : i < aa + ab) :
  is_bound_port aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 i) = true.
Proof.
  unfold is_bound_port.
  rewrite (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq i Hrange).
  simpl.
  reflexivity.
Qed.

(** A wire connection [c] with positions [(i, j)] carries both [i] and [j]. *)
Lemma wire_positions_contains (A : Type) (c : connection A) (i j : nat)
      (Hwp : wire_positions A c = Some (i, j)) :
  conn_contains_bound A c i = true /\ conn_contains_bound A c j = true.
Proof.
  unfold wire_positions in Hwp.
  destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
    simpl in Hwp; try discriminate Hwp.
  - (* (EpBound i1, EpBound i2) *)
    injection Hwp as Hi1 Hj1. subst i1 i2.
    split.
    + unfold conn_contains_bound. simpl.
      assert (Heq : Nat.eqb i i = true).
      { exact (proj2 (Nat.eqb_eq i i) eq_refl). }
      rewrite Heq. simpl. reflexivity.
    + unfold conn_contains_bound. simpl.
      assert (Heq : Nat.eqb j j = true).
      { exact (proj2 (Nat.eqb_eq j j) eq_refl). }
      rewrite Heq.
      rewrite orb_true_r.
      reflexivity.
Qed.

(** The wire partner of a boundary port is itself a boundary port: under
    [conn_valid] the wire's positions are in range, so both ends are images of
    [bound_port_of_pos]. *)
Lemma wire_partner_Some_is_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (e fp : port_ref) :
  wire_partner_of A Ar a1 a2 r e = Some fp ->
  is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 fp = true.
Proof.
  intro H.
  unfold wire_partner_of in H.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|] eqn:Hbpe.
  (* main flow: e is a boundary port at position i *)
  destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
  (* main flow: c carries position i *)
  destruct (wire_positions A c) as [[j k]|] eqn:Hwp.
  (* main flow: c is the wire (j, k) *)
  simpl in H.
  destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:Heq.
  { (* fp = bound_port_of_pos ... k *)
    change (Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k) = Some fp) in H.
    injection H as Hfp. subst fp.
    assert (Hc_in : In c (ru_conn r)).
    { unfold conn_of_bound in Hcob. apply (proj1 (find_some _ _ Hcob)). }
    assert (Hck : conn_contains_bound A c k = true).
    { exact (proj2 (wire_positions_contains A c j k Hwp)). }
    assert (Hrange_k : k < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
    { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in k Hck). }
    exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq k Hrange_k). }
  { (* fp = bound_port_of_pos ... j *)
    change (Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = Some fp) in H.
    injection H as Hfp. subst fp.
    assert (Hc_in : In c (ru_conn r)).
    { unfold conn_of_bound in Hcob. apply (proj1 (find_some _ _ Hcob)). }
    assert (Hcj : conn_contains_bound A c j = true).
    { exact (proj1 (wire_positions_contains A c j k Hwp)). }
    assert (Hrange_j : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
    { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in j Hcj). }
    exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq j Hrange_j). }
  (* c is not a wire *)
  change (None = Some fp) in H. discriminate H.
  (* no connection carries position i *)
  change (None = Some fp) in H. discriminate H.
  (* e is not a boundary port *)
  change (None = Some fp) in H. discriminate H.
Qed.

(** A [Some] result of [resolve_wire_endpoint] from a boundary port [b] is the
    far end of the **last** link of the resolution chain: there is a link of
    [N] joining [e] to a boundary port. *)
Lemma resolve_wire_endpoint_Some_incident_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) :
  forall b e : port_ref,
  is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 b = true ->
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some e ->
  exists li bp, In li (nt_links N) /\ link_end li e /\ link_end li bp
               /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 bp = true.
Proof.
  induction n as [|n' IHn'].
  - intros b e Hb H. inversion H.
  - intros b e Hb H.
    simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port: recurse on the wire partner *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        -- (* fp exists: H reduces to the recursive call *)
           assert (Hfp_bound : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 fp = true).
           { exact (wire_partner_Some_is_bound A Ar a1 a2 r Hneq Hconn f fp Hwp). }
           apply (IHn' fp e Hfp_bound) in H.
           exact H.
        -- (* fp is None: H is None = Some e, contradiction *)
           inversion H.
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
        destruct Hfe as [li [Hli [Hli_b Hli_f]]].
        exists li, b. split. { exact Hli. }
        split. { exact Hli_f. }
        split. { exact Hli_b. }
        exact Hb.
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

(** A hand-off-aware wire endpoint is a well-formed port of the splice: its
    agent is present in the splice and its port number is in range. In the
    plain case the endpoint is a link end of [N] (kept, label preserved); in
    the hand-off case it is a freshened RHS port (label from the RHS). *)
Lemma wire_endpoint_ho_wf (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hap : is_active_pair A Ar N a1 a2)
      (α β : A) (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (bpos e : port_ref)
      (Hfe : resolve_wire_endpoint_ho A Ar N a1 a2 r
              (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bpos = Some e)
      (Hbpos : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 bpos = true) :
  has_agent A (raw_splice A Ar N a1 a2 r) (fst e)
  /\ (forall la, agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = Some la
        -> snd e <= Ar la).
Proof.
  set (n := Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  pose proof (resolve_ho_split A Ar N a1 a2 r n bpos e Hfe) as Hsplit.
  destruct Hsplit as [Hplain | Hfresh].
  - (* plain: e is a link end of N *)
    pose proof (resolve_wire_endpoint_Some_incident_bound A Ar N a1 a2 r Hneq Hconn
               n bpos e Hbpos Hplain) as Hli_ex.
    destruct Hli_ex as [li [bp [Hli_in [Hli_e [Hli_bp Hli_bp_bound]]]]].
    pose proof (link_end_agent_present A Ar N Hwf li Hli_in e Hli_e) as Hhas.
    destruct (agent_label A N (fst e)) as [la|] eqn:Hal.
    { (* la = the label of (fst e) in N *)
      assert (Hbnd : snd e <= Ar la).
      { destruct li as [[x u] [y v]].
        pose proof (wf_links Hwf x y u v Hli_in) as [Hwa [Hwb Hbnd']].
        destruct e as [ea ep].
        destruct Hli_e as [Hel1 | Hel2].
        - (* e = (x,u) *)
          injection Hel1 as Hea Hep. subst ea ep.
          destruct (agent_label A N y) as [ly|] eqn:Hal_y.
          * exact (proj1 (Hbnd' la ly Hal eq_refl)).
          * exfalso. apply Hwb. exact Hal_y.
        - (* e = (y,v) *)
          injection Hel2 as Hea Hep. subst ea ep.
          destruct (agent_label A N x) as [lx|] eqn:Hal_x.
          * exact (proj2 (Hbnd' lx la eq_refl Hal)).
          * exfalso. apply Hwa. exact Hal_x. }
      assert (Hlhs1 : fst (ru_lhs r) = α).
      { rewrite Hlhs. reflexivity. }
      assert (Hlhs2 : snd (ru_lhs r) = β).
      { rewrite Hlhs. reflexivity. }
      rewrite Hlhs1, Hlhs2 in Hli_bp_bound.
      assert (Henot : is_bound_port (Ar α) (Ar β) a1 a2 e = false).
      { assert (Hha : has_agent A N a1).
        { unfold has_agent. rewrite Hla. discriminate. }
        assert (Hhb : has_agent A N a2).
        { unfold has_agent. rewrite Hlb. discriminate. }
        pose proof (resolve_wire_endpoint_ho_Some_not_bound A Ar N a1 a2 r n Hha Hhb
                   bpos e Hfe) as Henot'.
        rewrite Hlhs1, Hlhs2 in Henot'.
        exact Henot'. }
      assert (He : e = (fst e, snd e)).
      { destruct e; reflexivity. }
      rewrite He in Hli_e, Henot.
      pose proof (wire_endpoint_not_main A Ar N a1 a2 Hneq Hwf Hap α β Hla Hlb
                 (fst e) (snd e) bp li Hli_in Hli_e Hli_bp Hli_bp_bound Henot la Hal Hbnd) as Han.
      destruct Han as [Hna1 Hna2].
      split.
      { (* has_agent in the splice *)
        unfold has_agent.
        intro Hnone.
        change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = None) in Hnone.
        rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf (fst e) la Hna1 Hna2 Hal) in Hnone.
        rewrite <- Hal in Hnone.
        exfalso. apply Hhas. exact Hnone. }
      { (* port bound *)
        intros la' Hal'.
        change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = Some la') in Hal'.
        rewrite (raw_splice_agent_label_kept A Ar N a1 a2 r Hwf (fst e) la Hna1 Hna2 Hal) in Hal'.
        injection Hal' as Hal'1. subst la'.
        exact Hbnd. } }
    { (* (fst e) not an agent of N: contradicts Hhas *)
      exfalso. apply Hhas. exact Hal. }
  - (* hand-off: e = freshen_pr A N pr for a hand-off port pr of r *)
    destruct Hfresh as [pr [Hhc Heq]].
    destruct Hhc as [c [Hcin Hhop]].
    assert (Hfa : fst e = fresh_id A N (fst pr)).
    { rewrite Heq. unfold freshen_pr. simpl. reflexivity. }
    assert (Hsa : snd e = snd pr).
    { rewrite Heq. unfold freshen_pr. simpl. reflexivity. }
    assert (Hpr_af : In pr (agent_flat A (ru_conn r))).
    { exact (handoff_port_in_agent_flat A (ru_conn r) c pr Hcin Hhop). }
    assert (Hpr_if : In pr (interface A Ar (ru_rhs r))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)).
      exact Hpr_af. }
    pose proof (interface_free A Ar (ru_rhs r) Hrhs pr Hpr_if) as Hfree.
    destruct Hfree as [la [Hal_rhs [Hbnd_rhs _]]].
    assert (Hx : In (fst pr, la) (nt_agents (ru_rhs r))).
    { apply (agent_label_Some_In A (ru_rhs r) (fst pr) la).
      simpl in Hal_rhs. exact Hal_rhs. }
    split.
    { (* has_agent in the splice *)
      unfold has_agent.
      intro Hnone.
      change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = None) in Hnone.
      rewrite Hfa in Hnone.
      rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs (fst pr) la Hx) in Hnone.
      discriminate Hnone. }
    { (* port bound *)
      intros la' Hal'.
      change (agent_label A (raw_splice A Ar N a1 a2 r) (fst e) = Some la') in Hal'.
      rewrite Hfa in Hal'.
      rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs (fst pr) la Hx) in Hal'.
      injection Hal' as Hal'1. subst la'.
      rewrite Hsa.
      simpl in Hbnd_rhs.
      exact Hbnd_rhs. }
Qed.


(** The boundary port at a wire position [i] of a wire connection [c] in
    [ru_conn r] is a wire-boundary port. *)
Lemma wire_bound_port_is_wire_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (i : nat) (Hcb : conn_contains_bound A c i = true)
      (Hwire : is_wire_conn A c = true) :
  is_wire_bound_pos A Ar a1 a2 r
    (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = true.
Proof.
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin i Hcb). }
  assert (Hbi : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = Some i).
  { exact (bound_pos_of_bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq i Hrange). }
  unfold is_wire_bound_pos.
  rewrite Hbi.
  assert (Hfind : exists c', conn_of_bound A (ru_conn r) i = Some c').
  { apply (find_Some _ (fun c => conn_contains_bound A c i) (ru_conn r)).
    exists c. split; assumption. }
  destruct Hfind as [c' Hc'].
  rewrite Hc'.
  assert (Hc'cont : conn_contains_bound A c' i = true).
  { exact (proj2 (find_some (fun c => conn_contains_bound A c i) (ru_conn r) Hc')). }
  assert (Hc'in : In c' (ru_conn r)).
  { exact (proj1 (find_some (fun c => conn_contains_bound A c i) (ru_conn r) Hc')). }
  assert (Hsame : c' = c).
  {
    destruct (classic (c' = c)) as [Hsame|Hcontra].
    - exact Hsame.
    - set (Hnd := conn_valid_bound_nodup A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn).
      rewrite (bound_flat_unfold_seg A (ru_conn r)) in Hnd.
      exfalso.
      apply (flat_map_nodup_disjoint_segments _ _ (bound_seg A) (ru_conn r) c' c i Hnd
             Hc'in Hcin Hcontra
             (conn_contains_bound_In_seg A c' i Hc'cont)
             (conn_contains_bound_In_seg A c i Hcb)).
  }
  subst c'.
  exact Hwire.
Qed.


(** An endpoint [e] of a materialized wire link [l] is carried by some link of
    [N]. The link [l = (qi, qj)] is oriented by boundary position ([qi] resolves
    position [i], [qj] resolves position [j]), so [e] is one of the two far
    endpoints; the witness link is the one incident to the corresponding
    boundary position. *)
Lemma wire_end_in_N (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (c : connection A)
      (l : port_ref * port_ref)
      (Hl : wire_link A Ar N a1 a2 r c = Some l)
      (e : port_ref) (He : link_end l e) :
  (exists li, In li (nt_links N) /\ link_end li e)
  \/ is_fresh_handoff_target A Ar N r e.
Proof.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i Hj].
  destruct Hj as [j Hj2].
  destruct Hj2 as [qi Hj3].
  destruct Hj3 as [qj Hrest].
  destruct Hrest as [Hwp Hrest2].
  destruct Hrest2 as [Hfe1 Hrest3].
  destruct Hrest3 as [Hfe2 Hlmk].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  (* [e] is an end of [l = mk_link qi qj], hence [e = qi] or [e = qj]. *)
  assert (Heq : e = qi \/ e = qj).
  { apply mk_link_end_cases. rewrite Hlmk in He. exact He. }
  destruct Heq as [Heq|Heq].
  - (* e = qi *)
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bi qi) in Hfe1.
    destruct Hfe1 as [Hfe1'|Hho].
    + apply (resolve_wire_endpoint_Some_in_N A Ar N a1 a2 r (aa + ab) bi qi) in Hfe1'.
      destruct Hfe1' as [li [Hli Hli_e]].
      left.
      exists li.
      split.
      { exact Hli. }
      { rewrite Heq. exact Hli_e. }
    + right. rewrite Heq. exact Hho.
  - (* e = qj *)
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bj qj) in Hfe2.
    destruct Hfe2 as [Hfe2'|Hho].
    + apply (resolve_wire_endpoint_Some_in_N A Ar N a1 a2 r (aa + ab) bj qj) in Hfe2'.
      destruct Hfe2' as [lj [Hlj Hlj_e]].
      left.
      exists lj.
      split.
      { exact Hlj. }
      { rewrite Heq. exact Hlj_e. }
    + right. rewrite Heq. exact Hho.
Qed.



(** An endpoint of a link with two known distinct ends is one of those ends. *)
Lemma link_end_is_one_of_two (A : Type) (l : port_ref * port_ref) (e1 e2 e : port_ref)
      (He1 : link_end l e1) (He2 : link_end l e2) (He12 : e1 <> e2)
      (He : link_end l e) : e = e1 \/ e = e2.
Proof.
  destruct l as [[x u] [y v]].
  simpl in He1, He2, He.
  (* He1 : (x,u) = e1 \/ (y,v) = e1; He2 : (x,u) = e2 \/ (y,v) = e2; He : (x,u) = e \/ (y,v) = e *)
  destruct He as [Hef|Hes].
  - (* e = (x, u) *)
    subst e.
    destruct He1 as [He1f|He1s].
    + (* e1 = (x, u) = e *)
      left. exact He1f.
    + (* e1 = (y, v) *)
      right.
      destruct He2 as [He2f|He2s].
      * exact He2f.
      * exfalso. apply He12.
        subst e1. exact He2s.
  - (* e = (y, v) *)
    subst e.
    destruct He1 as [He1f|He1s].
    + (* e1 = (x, u) *)
      right.
      destruct He2 as [He2f|He2s].
      * exfalso. apply He12.
        subst e2. exact (eq_sym He1f).
      * exact He2s.
    + (* e1 = (y, v) = e *)
      left. exact He1s.
Qed.



(** A hand-off port of [r] is a RHS free port (by [conn_valid_agent] and
    [handoff_port_in_agent_flat]), hence it is not an endpoint of any RHS link
    of [r] (a free port is unused). This is the fact that keeps the freshened
    hand-off targets produced by [wire_link] disjoint from the freshened RHS
    ports. *)
Lemma handoff_port_not_rhs_link_end (A : Type) (Ar : A -> nat) (r : Rule A)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (pr : port_ref)
      (Hhp : exists c, In c (ru_conn r) /\ handoff_port A c = Some pr)
      (l2r : port_ref * port_ref) (Hl2r : In l2r (nt_links (ru_rhs r))) :
  ~ link_end l2r pr.
Proof.
  intro Hle.
  destruct Hhp as [c [Hcin Hhp']].
  assert (Hflat : In pr (agent_flat A (ru_conn r))).
  { exact (handoff_port_in_agent_flat A (ru_conn r) c pr Hcin Hhp'). }
  assert (Hiface : In pr (interface A Ar (ru_rhs r))).
  { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)).
    exact Hflat. }
  assert (Hfree : is_free A Ar (ru_rhs r) pr).
  { exact (interface_free A Ar (ru_rhs r) Hrhs pr Hiface). }
  destruct Hfree as [la [Hlab [Hport Hnotused]]].
  assert (Hused : port_used A (ru_rhs r) pr).
  { exists l2r. split. { exact Hl2r. } { exact Hle. } }
  exact (Hnotused Hused).
Qed.

(** An endpoint of a materialized wire link cannot be a freshened RHS port:
    the wire endpoint either sits on an agent of [N] (a freshened port sits on
    a fresh id absent from [N]), or it is a freshened hand-off target (a hand-off
    port is a RHS free port, hence not an endpoint of any RHS link). *)
Lemma wire_end_not_fresh (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A)
      (l1 : port_ref * port_ref) (Hl1 : wire_link A Ar N a1 a2 r c = Some l1)
      (pr : port_ref) (Hend : link_end l1 pr)
      (l2r : port_ref * port_ref) (Hl2r : In l2r (nt_links (ru_rhs r))) :
  ~ link_end (freshen_pr A N (fst l2r), freshen_pr A N (snd l2r)) pr.
Proof.
  intro H.
  simpl in Hend.
  destruct Hend as [Hend|Hend].
  - (* pr = fst l1 = (a, p) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hap : link_end ((a, p), (b, q)) (a, p)).
    { unfold link_end. left. reflexivity. }
    simpl in H.
    destruct H as [H|H].
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
      destruct Hli_c as [Hli_c|Hho].
      * destruct Hli_c as [li [Hli Hli_fl]].
        assert (Hhasa : has_agent A N a).
        { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
        exact (freshen_pr_not_agent_of_N A N (fst l2r) a p H Hhasa).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. left. reflexivity.
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
      destruct Hli_c as [Hli_c|Hho].
      * destruct Hli_c as [li [Hli Hli_fl]].
        assert (Hhasa : has_agent A N a).
        { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
        exact (freshen_pr_not_agent_of_N A N (snd l2r) a p H Hhasa).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. right. reflexivity.
  - (* pr = snd l1 = (b, q) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hbq : link_end ((a, p), (b, q)) (b, q)).
    { unfold link_end. right. reflexivity. }
    simpl in H.
    destruct H as [H|H].
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
      destruct Hlj_c as [Hlj_c|Hho].
      * destruct Hlj_c as [lj [Hlj Hlj_fl]].
        assert (Hhasb : has_agent A N b).
        { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
        exact (freshen_pr_not_agent_of_N A N (fst l2r) b q H Hhasb).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. left. reflexivity.
    + pose proof (wire_end_in_N A Ar N a1 a2 r c ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
      destruct Hlj_c as [Hlj_c|Hho].
      * destruct Hlj_c as [lj [Hlj Hlj_fl]].
        assert (Hhasb : has_agent A N b).
        { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
        exact (freshen_pr_not_agent_of_N A N (snd l2r) b q H Hhasb).
      * destruct Hho as [pho [Hhp Heq_pho]].
        rewrite Heq_pho in H.
        apply (freshen_pr_inj A N) in H.
        apply (handoff_port_not_rhs_link_end A Ar r Hrhs Hconn pho Hhp l2r Hl2r).
        rewrite <- H.
        unfold link_end. right. reflexivity.
Qed.


(** Private occurrence counter for the boundary-coverage argument below
    (the stdlib [count_occ] variants are section-bound; this one is
    self-contained). *)
Local Fixpoint occ_count (l : list nat) (x : nat) : nat :=
  match l with
  | nil => 0
  | h :: t => if Nat.eqb h x then S (occ_count t x) else occ_count t x
  end.

Lemma eqb_false_is_ne (n m : nat) (H : Nat.eqb n m = false) : n <> m.
Proof.
  intro Hnm.
  assert (Ht : Nat.eqb n m = true).
  { apply (proj2 (Nat.eqb_eq n m)). exact Hnm. }
  rewrite Ht in H.
  discriminate H.
Qed.

Lemma in_inv_cons {A : Type} (x a : A) (l : list A) :
  In x (a :: l) -> x = a \/ In x l.
Proof.
  intros H.
  destruct H as [H|H].
  - left. symmetry. exact H.
  - right. exact H.
Qed.

Lemma occ_count_app (l1 l2 : list nat) (x : nat) :
  occ_count (l1 ++ l2) x = occ_count l1 x + occ_count l2 x.
Proof.
  induction l1 as [|h l1' IH]; simpl.
  - reflexivity.
  - destruct (Nat.eqb h x) eqn:Heq.
    + apply (proj1 (Nat.eqb_eq h x)) in Heq. subst h.
      rewrite IH.
      lia.
    + apply (eqb_false_is_ne h x) in Heq.
      exact IH.
Qed.

Lemma occ_count_flat_map (A : Type) (f : A -> list nat) (l : list A) (x : nat) :
  occ_count (flat_map f l) x = fold_right (fun a acc => occ_count (f a) x + acc) 0 l.
Proof.
  induction l as [|a l' IH]; simpl.
  - reflexivity.
  - rewrite (occ_count_app (f a) (flat_map f l') x).
    f_equal. apply IH.
Qed.

Lemma In_occ_count (l : list nat) (x : nat) (H : In x l) : 1 <= occ_count l x.
Proof.
  induction l as [|h t IH]; simpl.
  - inversion H.
  - destruct (Nat.eqb h x) eqn:Heq.
    + lia.
    + apply (eqb_false_is_ne h x) in Heq.
      apply (in_inv_cons x h t) in H as [Hh|Ht].
      { exfalso. apply Heq. symmetry. exact Hh. }
      apply IH in Ht.
      exact Ht.
Qed.

Lemma occ_count_not_In (l : list nat) (x : nat) (H : ~ In x l) : occ_count l x = 0.
Proof.
  induction l as [|h t IH]; simpl.
  - reflexivity.
  - destruct (Nat.eqb h x) eqn:Heq.
    + apply (proj1 (Nat.eqb_eq h x)) in Heq. subst h.
      exfalso. apply H.
      exact (in_eq x t).
    + apply (eqb_false_is_ne h x) in Heq.
      rewrite (IH (fun Ht => H (in_cons h x t Ht))).
      reflexivity.
Qed.

Lemma NoDup_occ_count (l : list nat) (Hnd : NoDup l) (x : nat) : occ_count l x <= 1.
Proof.
  induction l as [|h t IH]; simpl.
  - lia.
  - destruct (Nat.eqb h x) eqn:Heq.
    + apply (proj1 (Nat.eqb_eq h x)) in Heq. subst h.
      inversion Hnd.
      rewrite (occ_count_not_In t x H1).
      lia.
    + apply (eqb_false_is_ne h x) in Heq.
      inversion Hnd.
      rewrite (IH H2).
      lia.
Qed.

Lemma fold_right_sum_one_term (A : Type) (f : A -> nat) (l : list A) (a : A)
      (Ha : In a l) :
  fold_right (fun x acc => f x + acc) 0 l >= f a.
Proof.
  induction l as [|h l' IH].
  - inversion Ha.
  - destruct (classic (h = a)) as [Ha_h|Ha_h].
    + subst h.
      simpl.
      lia.
    + apply (in_inv_cons a h l') in Ha as [Ha_head|Ha_tail].
      { exfalso. apply Ha_h. symmetry. exact Ha_head. }
      pose proof (IH Ha_tail) as H1.
      simpl.
      lia.
Qed.

Lemma fold_right_sum_two_terms (A : Type) (f : A -> nat) (l : list A) (a b : A)
      (Ha : In a l) (Hb : In b l) (Hab : a <> b) :
  fold_right (fun x acc => f x + acc) 0 l >= f a + f b.
Proof.
  induction l as [|h l' IH].
  - inversion Ha.
  - destruct (classic (h = a)) as [Ha_h|Ha_h].
    + subst h.
      assert (Hb' : In b l').
      { apply (in_inv_cons b a l') in Hb as [Hb_head|Hb_tail].
        - exfalso. apply Hab. symmetry. exact Hb_head.
        - exact Hb_tail. }
      pose proof (fold_right_sum_one_term _ f l' b Hb') as H1.
      simpl.
      lia.
    + destruct (classic (h = b)) as [Hb_h|Hb_h].
      * subst h.
        assert (Ha' : In a l').
        { apply (in_inv_cons a b l') in Ha as [Ha_head|Ha_tail].
          - exfalso. apply Hab. exact Ha_head.
          - exact Ha_tail. }
        pose proof (fold_right_sum_one_term _ f l' a Ha') as H1.
        simpl.
        lia.
      * assert (Ha' : In a l').
        { apply (in_inv_cons a h l') in Ha as [Ha_head|Ha_tail].
          - exfalso. apply Ha_h. symmetry. exact Ha_head.
          - exact Ha_tail. }
        assert (Hb' : In b l').
        { apply (in_inv_cons b h l') in Hb as [Hb_head|Hb_tail].
          - exfalso. apply Hb_h. symmetry. exact Hb_head.
          - exact Hb_tail. }
        pose proof (IH Ha' Hb') as H1.
        simpl.
        lia.
Qed.


(** Two distinct connections of a valid connection list carry disjoint sets of
    boundary positions: a position occurring in the [bound_seg] of both would
    occur at least twice in [bound_flat], contradicting the boundary-coverage
    permutation (whose target [seq 0 n] has no duplicates). *)
Lemma conn_bound_seg_share_implies_eq (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (Hconn : conn_valid A Ar lhs rhs conn)
      (c1 c2 : connection A) (Hc1 : In c1 conn) (Hc2 : In c2 conn)
      (i : nat) (Hi1 : In i (bound_seg A c1)) (Hi2 : In i (bound_seg A c2)) :
  c1 = c2.
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  destruct (classic (c1 = c2)) as [H|H].
  - exact H.
  - exfalso.
    assert (Hnd : NoDup (bound_flat A conn)).
    { exact (conn_valid_bound_nodup A Ar lhs rhs conn Hconn). }
    assert (Hcnt1 : 1 <= occ_count (bound_seg A c1) i).
    { apply In_occ_count. exact Hi1. }
    assert (Hcnt2 : 1 <= occ_count (bound_seg A c2) i).
    { apply In_occ_count. exact Hi2. }
    assert (Hsum : occ_count (bound_flat A conn) i
             = fold_right (fun c acc => occ_count (bound_seg A c) i + acc) 0 conn).
    { rewrite (bound_flat_unfold_seg A conn).
      exact (occ_count_flat_map (connection A) (bound_seg A) conn i). }
    assert (Hge : fold_right (fun c acc => occ_count (bound_seg A c) i + acc) 0 conn
           >= occ_count (bound_seg A c1) i + occ_count (bound_seg A c2) i).
    { exact (fold_right_sum_two_terms _ (fun c : connection A => occ_count (bound_seg A c) i)
             conn c1 c2 Hc1 Hc2 H). }
    assert (Hcnt : 2 <= occ_count (bound_flat A conn) i).
    { rewrite Hsum.
      lia. }
    assert (Hle : occ_count (bound_flat A conn) i <= 1).
    { exact (NoDup_occ_count (bound_flat A conn) Hnd i). }
    lia.
Qed.
(** The wire partner relation is symmetric: if [fp] is the wire partner of [f],
    then [f] is the wire partner of [fp]. Both are the two boundary ports of the
    same wire connection, and under [conn_valid] a boundary position belongs to
    a unique connection. *)
Lemma wire_partner_sym (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (f fp : port_ref) :
  wire_partner_of A Ar a1 a2 r f = Some fp ->
  wire_partner_of A Ar a1 a2 r fp = Some f.
Proof.
  intro Hwp.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  destruct (bound_pos_of aa ab a1 a2 f) as [i|] eqn:Hbpf.
  (* f is a boundary port at position i — main flow *)
  destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
  (* c carries position i — main flow *)
  assert (Hc_in : In c (ru_conn r)).
  { unfold conn_of_bound in Hcob.
    apply (proj1 (find_some _ _ Hcob)). }
  destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
  (* c is the wire (j, k) — main flow *)
  assert (Hci : conn_contains_bound A c i = true).
  { unfold conn_of_bound in Hcob.
    apply (proj2 (find_some _ _ Hcob)). }
  assert (Hrange_i : i < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in i Hci). }
  assert (Hfi : f = bound_port_of_pos aa ab a1 a2 i).
  { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f i Hrange_i Hbpf). }
  assert (Hik : i = j \/ i = k).
  { unfold conn_contains_bound in Hci.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
      simpl in Hci, Hwpc; try discriminate Hwpc.
    injection Hwpc as Hi1 Hik1. subst i1 i2.
    apply (proj1 (orb_true_iff (Nat.eqb j i) (Nat.eqb k i))) in Hci.
    destruct Hci as [Hci|Hci].
    - apply (proj1 (Nat.eqb_eq j i)) in Hci.
      left. exact (eq_sym Hci).
    - apply (proj1 (Nat.eqb_eq k i)) in Hci.
      right. exact (eq_sym Hci). }
  assert (Hcj : conn_contains_bound A c j = true).
  { exact (proj1 (wire_positions_contains A c j k Hwpc)). }
  assert (Hck : conn_contains_bound A c k = true).
  { exact (proj2 (wire_positions_contains A c j k Hwpc)). }
  assert (Hrange_j : j < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in j Hcj). }
  assert (Hrange_k : k < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc_in k Hck). }
  assert (Hcobk : conn_of_bound A (ru_conn r) k = Some c).
  { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn k Hrange_k)
      as [c' [Hc' Hc'in]].
    assert (Hc'k : conn_contains_bound A c' k = true).
    { unfold conn_of_bound in Hc'. apply (proj2 (find_some _ _ Hc')). }
    assert (Heqc : c' = c).
    { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
             c' c Hc'in Hc_in k
             (conn_contains_bound_In_seg A c' k Hc'k)
             (conn_contains_bound_In_seg A c k Hck)). }
    subst c'.
    exact Hc'. }
  assert (Hcobj : conn_of_bound A (ru_conn r) j = Some c).
  { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j Hrange_j)
      as [c' [Hc' Hc'in]].
    assert (Hc'j : conn_contains_bound A c' j = true).
    { unfold conn_of_bound in Hc'. apply (proj2 (find_some _ _ Hc')). }
    assert (Heqc : c' = c).
    { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
             c' c Hc'in Hc_in j
             (conn_contains_bound_In_seg A c' j Hc'j)
             (conn_contains_bound_In_seg A c j Hcj)). }
    subst c'.
    exact Hc'. }
  assert (Hbpek : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
               (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k) = Some k).
  { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq k Hrange_k). }
  assert (Hbpej : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
               (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = Some j).
  { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq j Hrange_j). }
  (* Compute wire_partner_of for the two wire ends. *)
  assert (Hpartner_j : wire_partner_of A Ar a1 a2 r (bound_port_of_pos aa ab a1 a2 j) = Some (bound_port_of_pos aa ab a1 a2 k)).
  { unfold wire_partner_of.
    change (match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) with
            | None => None
            | Some i' =>
                match conn_of_bound A (ru_conn r) i' with
                | None => None
                | Some c' =>
                    match wire_positions A c' with
                    | None => None
                    | Some (j', k') =>
                        if port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)
                                        (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                        then Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k')
                        else Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                    end
                end
            end = Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)).
    rewrite Hbpej. simpl.
    rewrite Hcobj. simpl.
    rewrite Hwpc. simpl.
    assert (Htrue : port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)
                                (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = true).
    { apply (proj2 (port_ref_eqb_spec (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)
                                     (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j))). reflexivity. }
    rewrite Htrue.
    reflexivity. }
  assert (Hpartner_k : wire_partner_of A Ar a1 a2 r (bound_port_of_pos aa ab a1 a2 k) = Some (bound_port_of_pos aa ab a1 a2 j)).
  { unfold wire_partner_of.
    change (match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                 (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k) with
            | None => None
            | Some i' =>
                match conn_of_bound A (ru_conn r) i' with
                | None => None
                | Some c' =>
                    match wire_positions A c' with
                    | None => None
                    | Some (j', k') =>
                        if port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)
                                        (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                        then Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k')
                        else Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j')
                    end
                end
            end = Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)).
    rewrite Hbpek. simpl.
    rewrite Hcobk. simpl.
    rewrite Hwpc. simpl.
    destruct (port_ref_eqb (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)
                           (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:Hek.
    { (* true: the if returns Some (bound_port_of_pos ... k) *)
      simpl.
      apply (proj1 (port_ref_eqb_spec (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k)
                                      (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j))) in Hek.
      rewrite Hek.
      reflexivity. }
    { (* false: the else branch *)
      reflexivity. }
  }
  destruct Hik as [Hi|Hi].
  { (* i = j: f = bound_port_of_pos aa ab a1 a2 j, so fp = bound_port_of_pos aa ab a1 a2 k; show wire_partner_of bound_port_of_pos aa ab a1 a2 k = Some (bound_port_of_pos aa ab a1 a2 j) *)
    subst i.
    subst f.
    rewrite Hpartner_j in Hwp.
    injection Hwp as Hfp'. subst fp.
    exact Hpartner_k. }
  { (* i = k: f = bound_port_of_pos aa ab a1 a2 k, so fp = bound_port_of_pos aa ab a1 a2 j; show wire_partner_of bound_port_of_pos aa ab a1 a2 j = Some (bound_port_of_pos aa ab a1 a2 k) *)
    subst i.
    subst f.
    rewrite Hpartner_k in Hwp.
    injection Hwp as Hfp'. subst fp.
    exact Hpartner_j. }
  (* c is not a wire *)
  unfold wire_partner_of in Hwp.
  change (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i) in Hbpf.
  rewrite Hbpf in Hwp. simpl.
  rewrite Hcob in Hwp. simpl.
  rewrite Hwpc in Hwp. simpl.
  discriminate Hwp.
  (* no connection carries position i *)
  unfold wire_partner_of in Hwp.
  change (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i) in Hbpf.
  rewrite Hbpf in Hwp. simpl.
  rewrite Hcob in Hwp. simpl.
  discriminate Hwp.
  (* f is not a boundary port *)
  unfold wire_partner_of in Hwp.
  change (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = None) in Hbpf.
  rewrite Hbpf in Hwp. simpl.
  discriminate Hwp.
Qed.


(** If [wire_partner_of e] is [Some], then [e] is a wire-boundary position:
    the lookup only succeeds when [e] is a boundary port of a wire connection. *)
Lemma wire_partner_Some_is_wire_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (e fp : port_ref) :
  wire_partner_of A Ar a1 a2 r e = Some fp ->
  is_wire_bound_pos A Ar a1 a2 r e = true.
Proof.
  intro Hwp.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  unfold wire_partner_of in Hwp.
  change (match bound_pos_of aa ab a1 a2 e with
          | None => None
          | Some i => match conn_of_bound A (ru_conn r) i with
                      | None => None
                      | Some c => match wire_positions A c with
                                  | None => None
                                  | Some (j, k) =>
                                      if port_ref_eqb e (bound_port_of_pos aa ab a1 a2 j)
                                      then Some (bound_port_of_pos aa ab a1 a2 k)
                                      else Some (bound_port_of_pos aa ab a1 a2 j)
                                  end
                      end
          end = Some fp) in Hwp.
  destruct (bound_pos_of aa ab a1 a2 e) as [i|] eqn:Hbp.
  - destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    + destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      * (* [is_wire_bound_pos e = is_wire_conn c], and [c] is a wire *)
        rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r i e Hbp c Hcob).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
          simpl; try discriminate.
        reflexivity.
      * inversion Hwp.
    + inversion Hwp.
  - inversion Hwp.
Qed.


(** The wire partner of a wire-boundary position is also a wire-boundary
    position: both are boundary ports of the same wire connection, and under
    [conn_valid] a boundary position belongs to a unique connection. *)
Lemma wire_partner_preserves_wire_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (f fp : port_ref)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r f = true)
      (Hwp : wire_partner_of A Ar a1 a2 r f = Some fp) :
  is_wire_bound_pos A Ar a1 a2 r fp = true.
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  unfold wire_partner_of in Hwp.
  change (match bound_pos_of aa ab a1 a2 f with
          | None => None
          | Some i => match conn_of_bound A (ru_conn r) i with
                      | None => None
                      | Some c => match wire_positions A c with
                                  | None => None
                                  | Some (j, k) =>
                                      if port_ref_eqb f (bound_port_of_pos aa ab a1 a2 j)
                                      then Some (bound_port_of_pos aa ab a1 a2 k)
                                      else Some (bound_port_of_pos aa ab a1 a2 j)
                                  end
                      end
          end = Some fp) in Hwp.
  destruct (bound_pos_of aa ab a1 a2 f) as [i|] eqn:Hbpf.
  + destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    * destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      -- simpl in Hwp.
         assert (Hcin : In c (ru_conn r)).
         { unfold conn_of_bound. apply (proj1 (find_some _ _ Hcob)). }
         destruct (port_ref_eqb f (bound_port_of_pos aa ab a1 a2 j)) eqn:Heqj.
         *** (* fp = bound_port_of_pos aa ab a1 a2 k *)
             injection Hwp as Hfp. subst fp.
             assert (Hwirec : is_wire_conn A c = true).
             { unfold is_wire_bound_pos in Hwb.
               change (match bound_pos_of aa ab a1 a2 f with
                       | None => false
                       | Some i' => match conn_of_bound A (ru_conn r) i' with
                                    | None => false
                                    | Some c' => is_wire_conn A c'
                                    end
                       end = true) in Hwb.
               rewrite Hbpf in Hwb. rewrite Hcob in Hwb. simpl in Hwb. exact Hwb. }
             assert (Hrange_k : k < aa + ab).
             { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c
                       Hcin k (proj2 (wire_positions_contains A c j k Hwpc))). }
             assert (Hbpk : bound_pos_of aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 k) = Some k).
             { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq k Hrange_k). }
             assert (Hcobk : conn_of_bound A (ru_conn r) k = Some c).
             { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn k Hrange_k)
                 as [c' [Hc' Hc'in]].
               assert (Hc'k : conn_contains_bound A c' k = true).
               { unfold conn_of_bound. apply (proj2 (find_some _ _ Hc')). }
               assert (Hck : conn_contains_bound A c k = true).
               { exact (proj2 (wire_positions_contains A c j k Hwpc)). }
               assert (Heq : c' = c).
               { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
                        c' c Hc'in Hcin k
                        (conn_contains_bound_In_seg A c' k Hc'k)
                        (conn_contains_bound_In_seg A c k Hck)). }
               subst c'. exact Hc'. }
             rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r k (bound_port_of_pos aa ab a1 a2 k)
                      Hbpk c Hcobk).
             exact Hwirec.
         *** (* fp = bound_port_of_pos aa ab a1 a2 j *)
             injection Hwp as Hfp. subst fp.
             assert (Hwirec : is_wire_conn A c = true).
             { unfold is_wire_bound_pos in Hwb.
               change (match bound_pos_of aa ab a1 a2 f with
                       | None => false
                       | Some i' => match conn_of_bound A (ru_conn r) i' with
                                    | None => false
                                    | Some c' => is_wire_conn A c'
                                    end
                       end = true) in Hwb.
               rewrite Hbpf in Hwb. rewrite Hcob in Hwb. simpl in Hwb. exact Hwb. }
             assert (Hrange_j : j < aa + ab).
             { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c
                       Hcin j (proj1 (wire_positions_contains A c j k Hwpc))). }
             assert (Hbpj : bound_pos_of aa ab a1 a2 (bound_port_of_pos aa ab a1 a2 j) = Some j).
             { exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq j Hrange_j). }
             assert (Hcobj : conn_of_bound A (ru_conn r) j = Some c).
             { destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j Hrange_j)
                 as [c' [Hc' Hc'in]].
               assert (Hc'j : conn_contains_bound A c' j = true).
               { unfold conn_of_bound. apply (proj2 (find_some _ _ Hc')). }
               assert (Hcj : conn_contains_bound A c j = true).
               { exact (proj1 (wire_positions_contains A c j k Hwpc)). }
               assert (Heq : c' = c).
               { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn
                        c' c Hc'in Hcin j
                        (conn_contains_bound_In_seg A c' j Hc'j)
                        (conn_contains_bound_In_seg A c j Hcj)). }
               subst c'. exact Hc'. }
             rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r j (bound_port_of_pos aa ab a1 a2 j)
                      Hbpj c Hcobj).
             exact Hwirec.
      -- inversion Hwp.
    * inversion Hwp.
  + inversion Hwp.
Qed.

(** A [Some] result of [resolve_wire_endpoint] starting from a wire-boundary
    position is carried by a link incident to a wire-boundary position: every
    link in the resolution chain is incident to a wire-boundary position. *)
Lemma resolve_wire_endpoint_Some_carried (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) :
  forall b e : port_ref,
  is_wire_bound_pos A Ar a1 a2 r b = true ->
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some e ->
  exists li, In li (nt_links N) /\ link_end li e
    /\ link_incident_wire_bound A Ar a1 a2 r li = true.
Proof.
  induction n as [|n' IHn'].
  - intros b e Hwb H. inversion H.
  - intros b e Hwb H.
    simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * (* f is a boundary port: recurse on the wire partner *)
        destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        -- (* fp exists: H reduces to the recursive call; fp is wire-bound *)
           assert (Hf_wb : is_wire_bound_pos A Ar a1 a2 r f = true).
           { exact (wire_partner_Some_is_wire_bound A Ar a1 a2 r f fp Hwp). }
           assert (Hfp_wb : is_wire_bound_pos A Ar a1 a2 r fp = true).
           { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f fp Hf_wb Hwp). }
           apply (IHn' fp e Hfp_wb). exact H.
        -- (* fp is None: H is None = Some e, contradiction *)
           inversion H.
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
        destruct Hfe as [li [Hli [Hli_b Hli_f]]].
        exists li.
        refine (conj Hli (conj Hli_f _)).
        { (* li is incident to b, which is a wire-boundary position *)
          exact (link_incident_wire_bound_end A Ar a1 a2 r li b Hli_b Hwb). }
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

 (** Hand-off-aware analogue of [resolve_wire_endpoint_Some_carried]: a [Some]
     result of the hand-off-aware resolver is either carried by a link of [N]
     incident to a wire-boundary position, or it is a freshened hand-off target
     (in which case the carrier link is the one incident to the hand-off
     position the chain terminated at, still incident to a wire-boundary
     position). *)
Lemma resolve_wire_endpoint_ho_Some_carrier (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) :
  forall b e : port_ref,
  is_wire_bound_pos A Ar a1 a2 r b = true ->
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some e ->
  (exists li, In li (nt_links N) /\ link_incident_wire_bound A Ar a1 a2 r li = true
            /\ link_end li e)
  \/ (exists li f i c pr,
       In li (nt_links N) /\ link_incident_wire_bound A Ar a1 a2 r li = true
       /\ link_end li f
       /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = true
       /\ wire_partner_of A Ar a1 a2 r f = None
       /\ bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i
       /\ conn_of_bound A (ru_conn r) i = Some c
       /\ In c (ru_conn r)
       /\ handoff_port A c = Some pr
       /\ e = freshen_pr A N pr).
Proof.
  induction n as [|n' IHn']; intros b e Hwb H.
  - inversion H.
  - simpl in H.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * destruct (wire_partner_of A Ar a1 a2 r f) as [fp|] eqn:Hwp.
        { (* fp exists: recurse *)
          assert (Hf_wb : is_wire_bound_pos A Ar a1 a2 r f = true).
          { exact (wire_partner_Some_is_wire_bound A Ar a1 a2 r f fp Hwp). }
          assert (Hfp_wb : is_wire_bound_pos A Ar a1 a2 r fp = true).
          { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f fp Hf_wb Hwp). }
          apply (IHn' fp e Hfp_wb). exact H. }
        { (* fp is None: hand-off terminal *)
          destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) as [i|] eqn:Hbp; [|inversion H].
          destruct (conn_of_bound A (ru_conn r) i) as [cc|] eqn:Hcb; [|inversion H].
          destruct (handoff_port A cc) as [pr|] eqn:Hho; [|inversion H].
          change (Some (freshen_pr A N pr) = Some e) in H.
          injection H as He. subst e.
          apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
          destruct Hfe as [li [Hli [Hli_b Hli_f]]].
          right.
          exists li. exists f. exists i. exists cc. exists pr.
          assert (Hli_wb : link_incident_wire_bound A Ar a1 a2 r li = true).
          { exact (link_incident_wire_bound_end A Ar a1 a2 r li b Hli_b Hwb). }
          assert (Hccin : In cc (ru_conn r)).
          { unfold conn_of_bound in Hcb.
            apply (proj1 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 i) (ru_conn r) Hcb)). }
          tauto.
         }
      * (* f is not a boundary port: H = Some f = Some e *)
        change (Some f = Some e) in H.
        injection H as He. subst e.
        apply (far_endpoint_in_Some A (nt_links N) b f) in Hfe.
        destruct Hfe as [li [Hli [Hli_b Hli_f]]].
        left.
        exists li.
        assert (Hli_wb : link_incident_wire_bound A Ar a1 a2 r li = true).
        { exact (link_incident_wire_bound_end A Ar a1 a2 r li b Hli_b Hwb). }
        tauto.
    + (* far_endpoint is None: H is None = Some e, contradiction *)
      inversion H.
Qed.

(** A wire far endpoint [e] of a materialized wire link [l] is either carried
    by a link of [N] that is incident to a wire-boundary position, or it is a
    freshened hand-off target (the resolution chain terminated at a same-rule
    hand-off port, so no link of [N] carries the freshened endpoint). *)
Lemma wire_end_carried (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (l : port_ref * port_ref)
      (Hl : wire_link A Ar N a1 a2 r c = Some l)
      (e : port_ref) (He : link_end l e) :
  (exists li, In li (nt_links N)
    /\ link_end li e
    /\ link_incident_wire_bound A Ar a1 a2 r li = true)
  \/ is_fresh_handoff_target A Ar N r e.
Proof.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i Hj].
  destruct Hj as [j Hj2].
  destruct Hj2 as [qi Hj3].
  destruct Hj3 as [qj Hrest].
  destruct Hrest as [Hwp Hrest2].
  destruct Hrest2 as [Hfe1 Hrest3].
  destruct Hrest3 as [Hfe2 Hlmk].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  assert (Hwirec : is_wire_conn A c = true).
  { unfold wire_positions in Hwp.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
      simpl in Hwp; try discriminate Hwp.
    - unfold is_wire_conn. simpl. reflexivity. }
  (* [e] is an end of [l = mk_link qi qj], hence [e = qi] or [e = qj]. *)
  assert (Heq : e = qi \/ e = qj).
  { apply mk_link_end_cases. rewrite Hlmk in He. exact He. }
  destruct Heq as [Heq|Heq].
  - (* e = qi: the resolution chain from bi ends at qi, carried by a
       link incident to a wire-boundary position *)
    assert (Hcbi : conn_contains_bound A c i = true).
    { exact (proj1 (wire_positions_contains A c i j Hwp)). }
    assert (Hwbi : is_wire_bound_pos A Ar a1 a2 r bi = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin i Hcbi Hwirec). }
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bi qi) in Hfe1.
    destruct Hfe1 as [Hfe1'|Hho].
    + pose proof (resolve_wire_endpoint_Some_carried A Ar N a1 a2 r Hneq Hconn
                 (aa + ab) bi qi Hwbi Hfe1') as Hcar.
      destruct Hcar as [li [Hli [Hli_qi Hli_wb]]].
      left.
      exists li.
      refine (conj Hli (conj _ _)).
      { rewrite Heq. exact Hli_qi. }
      { exact Hli_wb. }
    + right.
      rewrite <- Heq in Hho.
      exact Hho.
  - (* e = qj: the resolution chain from bj ends at qj, carried by a
       link incident to a wire-boundary position *)
    assert (Hcbj : conn_contains_bound A c j = true).
    { exact (proj2 (wire_positions_contains A c i j Hwp)). }
    assert (Hwjb : is_wire_bound_pos A Ar a1 a2 r bj = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin j Hcbj Hwirec). }
    apply (resolve_ho_split A Ar N a1 a2 r (aa + ab) bj qj) in Hfe2.
    destruct Hfe2 as [Hfe2'|Hho].
    + pose proof (resolve_wire_endpoint_Some_carried A Ar N a1 a2 r Hneq Hconn
                 (aa + ab) bj qj Hwjb Hfe2') as Hcar.
      destruct Hcar as [lj [Hlj [Hlj_qj Hlj_wb]]].
      left.
      exists lj.
      refine (conj Hlj (conj _ _)).
      { rewrite Heq. exact Hlj_qj. }
      { exact Hlj_wb. }
    + right.
      rewrite <- Heq in Hho.
      exact Hho.
Qed.
(** If a wire far endpoint [e] is a freshened hand-off target and a port [x] of
    a link [l2n] of [N] rewires to [e], then [l2n] is incident to a
    wire-boundary position. Indeed, [x] sits at the hand-off position of the
    target port, which is exactly where the wire's resolution chain terminates;
    the last link of that chain (incident to the hand-off position) is therefore
    [l2n], and it is incident to the preceding wire-boundary position. *)
(** If a port [x] of [N] rewires to a freshened RHS port [freshen_pr A N pho],
    then [x] is the boundary port of a hand-off position whose connection
    carries [pho]. This is the case analysis of [rewire_endpoint] at a freshened
    target: the only way to reach a freshened port is to sit at a boundary
    position whose connection is a hand-off. *)
Lemma rewire_to_freshen_is_handoff_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (x : port_ref) (pho : port_ref)
      (Hx_agent : has_agent A N (fst x))
      (Hrw : rewire_endpoint A Ar N a1 a2 r x = freshen_pr A N pho) :
  exists (pos : nat) (c : connection A),
    x = bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 pos
    /\ conn_of_bound A (ru_conn r) pos = Some c
    /\ In c (ru_conn r)
    /\ handoff_port A c = Some pho.
Proof.
  destruct x as [a p].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  subst.
  destruct (Nat.eqb a a1) eqn:Ha1.
  - (* a = a1 *)
    apply (Nat.eqb_eq a a1) in Ha1. subst a.
    unfold rewire_endpoint in Hrw. simpl in Hrw.
    assert (Haa1 : Nat.eqb a1 a1 = true). { exact (proj2 (Nat.eqb_eq a1 a1) eq_refl). }
    rewrite Haa1 in Hrw. simpl in Hrw.
    destruct (Nat.leb 1 p && Nat.leb p aa) eqn:Hrange.
    + (* in range: rewire_at_bound (p-1) (a1, p) = freshen_pr A N pho *)
      unfold aa in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
      unfold rewire_at_bound in Hrw. simpl in Hrw.
      destruct (conn_of_bound A (ru_conn r) (p - 1)) as [c''|] eqn:Hcb''.
      { (* Some c'': the connection at position p-1 *)
        destruct (handoff_port A c'') as [pr''|] eqn:Hho''.
        { (* Some pr'': the hand-off case *)
          simpl in Hrw.
          apply (freshen_pr_inj A N pr'' pho) in Hrw. subst pr''.
          exists (p - 1), c''.
          assert (Hbpp : (a1, p) = bound_port_of_pos aa ab a1 a2 (p - 1)).
          { assert (Hlo : 1 <= p).
            { apply (proj1 (Nat.leb_le 1 p)).
              exact (proj1 (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p aa)) Hrange)). }
            assert (Hhi : p <= aa).
            { apply (proj1 (Nat.leb_le p aa)).
              exact (proj2 (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p aa)) Hrange)). }
            assert (Hbpp' : bound_port_of_pos aa ab a1 a2 (p - 1) = (a1, p)).
            { unfold bound_port_of_pos.
              assert (Hlt : Nat.ltb (p - 1) aa = true).
              { apply (proj2 (Nat.ltb_lt (p - 1) aa)). lia. }
              rewrite Hlt. simpl. f_equal. lia. }
            symmetry. exact Hbpp'. }
          assert (Hccin : In c'' (ru_conn r)).
          { unfold conn_of_bound in Hcb''.
            apply (proj1 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 (p - 1)) (ru_conn r) Hcb'')). }
          tauto. }
        { (* None: a wire — kept, contradiction *)
          simpl in Hrw.
          exfalso.
          symmetry in Hrw.
          exact (freshen_pr_not_agent_of_N A N pho a1 p Hrw Hx_agent). } }
      { (* None: no connection — kept, contradiction *)
        simpl in Hrw.
        exfalso.
        symmetry in Hrw.
        exact (freshen_pr_not_agent_of_N A N pho a1 p Hrw Hx_agent). }
    + (* out of range: kept, contradiction *)
      unfold aa in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
      exfalso.
      symmetry in Hrw.
      exact (freshen_pr_not_agent_of_N A N pho a1 p Hrw Hx_agent).
  - (* a <> a1 *)
    destruct (Nat.eqb a a2) eqn:Ha2.
    + (* a = a2 *)
      apply (Nat.eqb_eq a a2) in Ha2. subst a.
      unfold rewire_endpoint in Hrw. simpl in Hrw.
      assert (Haa2 : Nat.eqb a2 a2 = true). { exact (proj2 (Nat.eqb_eq a2 a2) eq_refl). }
      rewrite Haa2 in Hrw. simpl in Hrw.
      assert (Hna1 : Nat.eqb a2 a1 = false).
      { apply (Nat.eqb_neq a2 a1). intro h. apply Hneq. symmetry. exact h. }
      rewrite Hna1 in Hrw. simpl in Hrw.
      destruct (Nat.leb 1 p && Nat.leb p ab) eqn:Hrange.
      * (* in range: rewire_at_bound (aa + (p-1)) (a2, p) = freshen_pr A N pho *)
        unfold ab in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
        unfold rewire_at_bound in Hrw. simpl in Hrw.
        destruct (conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1))) as [c''|] eqn:Hcb''.
        { (* Some c'': the connection at position aa + (p-1) *)
          destruct (handoff_port A c'') as [pr''|] eqn:Hho''.
          { (* Some pr'': the hand-off case *)
            simpl in Hrw.
            apply (freshen_pr_inj A N pr'' pho) in Hrw. subst pr''.
            exists (aa + (p - 1)), c''.
            assert (Hnot : ~(aa + (p - 1) < aa)).
            { intro Hlt. lia. }
            rewrite <- (Nat.ltb_lt (aa + (p - 1)) aa) in Hnot.
            assert (Hbpp' : bound_port_of_pos aa ab a1 a2 (aa + (p - 1)) = (a2, p)).
            { assert (Hlo : 1 <= p).
              { apply (proj1 (Nat.leb_le 1 p)).
                exact (proj1 (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p ab)) Hrange)). }
              unfold bound_port_of_pos.
              assert (Hge : Nat.ltb (aa + (p - 1)) aa = false).
              { destruct (Nat.ltb (aa + (p - 1)) aa) eqn:Hltb.
                - exfalso. apply Hnot. reflexivity.
                - reflexivity. }
              rewrite Hge. simpl.
              f_equal. lia. }
            assert (Hccin : In c'' (ru_conn r)).
            { unfold conn_of_bound in Hcb''.
              apply (proj1 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 (aa + (p - 1))) (ru_conn r) Hcb'')). }
            assert (Hbpp : (a2, p) = bound_port_of_pos aa ab a1 a2 (aa + (p - 1))).
            { symmetry. exact Hbpp'. }
            tauto. }
          { (* None: a wire — kept, contradiction *)
            simpl in Hrw.
            exfalso.
            symmetry in Hrw.
            exact (freshen_pr_not_agent_of_N A N pho a2 p Hrw Hx_agent). } }
        { (* None: no connection — kept, contradiction *)
          simpl in Hrw.
          exfalso.
          symmetry in Hrw.
          exact (freshen_pr_not_agent_of_N A N pho a2 p Hrw Hx_agent). }
      * (* out of range: kept, contradiction *)
        unfold ab in Hrange. simpl in Hrange. rewrite Hrange in Hrw. simpl in Hrw.
        exfalso.
        symmetry in Hrw.
        exact (freshen_pr_not_agent_of_N A N pho a2 p Hrw Hx_agent).
    + (* a <> a2: kept, contradiction *)
      simpl in Hrw. rewrite Ha1 in Hrw. simpl in Hrw. rewrite Ha2 in Hrw. simpl in Hrw.
      exfalso.
      symmetry in Hrw.
      exact (freshen_pr_not_agent_of_N A N pho a p Hrw Hx_agent).
Qed.

Lemma rewire_to_wire_ho_target_wire_bound (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (l : port_ref * port_ref) (Hl : wire_link A Ar N a1 a2 r c = Some l)
      (e : port_ref) (He : link_end l e)
      (Hho : is_fresh_handoff_target A Ar N r e)
      (x : port_ref) (Hrw : rewire_endpoint A Ar N a1 a2 r x = e)
      (l2n : port_ref * port_ref) (Hl2n : In l2n (nt_links N)) (Hx : link_end l2n x) :
  link_incident_wire_bound A Ar a1 a2 r l2n = true.
Proof.
  destruct Hho as [pho [Hhp Heq_pho]].
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i [j [qi [qj [Hwp [Hfe1 [Hfe2 Hlmk]]]]]]].
  set (aa := Ar (fst (ru_lhs r))). set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i). set (bj := bound_port_of_pos aa ab a1 a2 j).
  rewrite Hlmk in He. apply (mk_link_end_cases qi qj e) in He. destruct He as [Heq|Heq].
  - (* e = qi *)
    assert (Hwirec : is_wire_conn A c = true).
    { unfold wire_positions in Hwp.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      - unfold is_wire_conn. simpl. reflexivity. }
    assert (Hcbi : conn_contains_bound A c i = true).
    { exact (proj1 (wire_positions_contains A c i j Hwp)). }
    assert (Hwbi : is_wire_bound_pos A Ar a1 a2 r bi = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin i Hcbi Hwirec). }
    rewrite <- Heq in Hfe1.
    pose proof (resolve_wire_endpoint_ho_Some_carrier A Ar N a1 a2 r Hneq Hconn (aa + ab) bi e Hwbi Hfe1) as Hcar.
    destruct Hcar as [Hcar1|Hcar2].
    + (* Hcar1: e is a link endpoint of N — impossible, e is freshened *)
      destruct Hcar1 as [li [Hli [Hli_wb Hli_e]]].
      destruct e as [y q].
      exfalso.
      symmetry in Heq_pho.
      pose proof (link_end_agent_present A Ar N Hwf li Hli (y, q) Hli_e) as Hhasa.
      exact (freshen_pr_not_agent_of_N A N pho y q Heq_pho Hhasa).
    + (* Hcar2: e is a freshened hand-off target *)
      destruct Hcar2 as [li [f [i' [c' [pr Hconj]]]]].
      destruct Hconj as [Hli [Hli_wb [Hli_f [Hib [Hwp_f [Hbp [Hcb' [Hccin [Hho Heq_pr]]]]]]]]].
      assert (Hpr_pho : pr = pho).
      { apply (freshen_pr_inj A N pr pho).
        rewrite Heq_pho in Heq_pr.
        symmetry. exact Heq_pr. }
      rewrite Hpr_pho in Hho.
      rewrite Heq_pho in Hrw.
      pose proof (link_end_agent_present A Ar N Hwf l2n Hl2n x Hx) as Hx_agent.
      pose proof (rewire_to_freshen_is_handoff_bound A Ar N a1 a2 r Hneq Hconn Hrhs x pho Hx_agent Hrw) as Hxb.
      destruct Hxb as [pos [c'' [Hx_bound [Hcb'' [Hccin'' Hho'']]]]].
      assert (Hcb'_cont : conn_contains_bound A c' i' = true).
      { unfold conn_of_bound in Hcb'.
        exact (proj2 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 i') (ru_conn r) Hcb')). }
      pose proof (handoff_ports_distinct_positions A Ar r Hconn Hrhs pos i' c'' c' Hcb'' Hcb' Hccin'' Hccin pho pho Hho'' Hho eq_refl) as Hpos_eq.
      assert (Hi_range : i' < aa + ab).
      { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c' Hccin i' Hcb'_cont). }
      pose proof (bound_pos_of_Some_inv aa ab a1 a2 Hneq f i' Hi_range Hbp) as Hf_bound.
      unfold aa in Hf_bound. unfold ab in Hf_bound.
      rewrite Hpos_eq in Hx_bound.
      rewrite <- Hf_bound in Hx_bound.
      rewrite Hx_bound in Hx.
      destruct (classic (l2n = li)) as [Hsame|Hcontra].
      * subst l2n. exact Hli_wb.
      * exfalso.
        apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra f Hx Hli_f).
  - (* e = qj *)
    assert (Hwirec : is_wire_conn A c = true).
    { unfold wire_positions in Hwp.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      - unfold is_wire_conn. simpl. reflexivity. }
    assert (Hcbj : conn_contains_bound A c j = true).
    { exact (proj2 (wire_positions_contains A c i j Hwp)). }
    assert (Hwbj : is_wire_bound_pos A Ar a1 a2 r bj = true).
    { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c Hcin j Hcbj Hwirec). }
    rewrite <- Heq in Hfe2.
    pose proof (resolve_wire_endpoint_ho_Some_carrier A Ar N a1 a2 r Hneq Hconn (aa + ab) bj e Hwbj Hfe2) as Hcar.
    destruct Hcar as [Hcar1|Hcar2].
    + (* Hcar1: e is a link endpoint of N — impossible, e is freshened *)
      destruct Hcar1 as [li [Hli [Hli_wb Hli_e]]].
      destruct e as [y q].
      exfalso.
      symmetry in Heq_pho.
      pose proof (link_end_agent_present A Ar N Hwf li Hli (y, q) Hli_e) as Hhasa.
      exact (freshen_pr_not_agent_of_N A N pho y q Heq_pho Hhasa).
    + (* Hcar2: e is a freshened hand-off target *)
      destruct Hcar2 as [li [f [i' [c' [pr Hconj]]]]].
      destruct Hconj as [Hli [Hli_wb [Hli_f [Hib [Hwp_f [Hbp [Hcb' [Hccin [Hho Heq_pr]]]]]]]]].
      assert (Hpr_pho : pr = pho).
      { apply (freshen_pr_inj A N pr pho).
        rewrite Heq_pho in Heq_pr.
        symmetry. exact Heq_pr. }
      rewrite Hpr_pho in Hho.
      rewrite Heq_pho in Hrw.
      pose proof (link_end_agent_present A Ar N Hwf l2n Hl2n x Hx) as Hx_agent.
      pose proof (rewire_to_freshen_is_handoff_bound A Ar N a1 a2 r Hneq Hconn Hrhs x pho Hx_agent Hrw) as Hxb.
      destruct Hxb as [pos [c'' [Hx_bound [Hcb'' [Hccin'' Hho'']]]]].
      assert (Hcb'_cont : conn_contains_bound A c' i' = true).
      { unfold conn_of_bound in Hcb'.
        exact (proj2 (List.find_some (fun c0 : connection A => conn_contains_bound A c0 i') (ru_conn r) Hcb')). }
      pose proof (handoff_ports_distinct_positions A Ar r Hconn Hrhs pos i' c'' c' Hcb'' Hcb' Hccin'' Hccin pho pho Hho'' Hho eq_refl) as Hpos_eq.
      assert (Hi_range : i' < aa + ab).
      { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c' Hccin i' Hcb'_cont). }
      pose proof (bound_pos_of_Some_inv aa ab a1 a2 Hneq f i' Hi_range Hbp) as Hf_bound.
      unfold aa in Hf_bound. unfold ab in Hf_bound.
      rewrite Hpos_eq in Hx_bound.
      rewrite <- Hf_bound in Hx_bound.
      rewrite Hx_bound in Hx.
      destruct (classic (l2n = li)) as [Hsame|Hcontra].
      * subst l2n. exact Hli_wb.
      * exfalso.
        apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra f Hx Hli_f).
Qed.

(** An endpoint of a materialized wire link cannot be an endpoint of a rewired
    kept link: the only link of [N] carrying a wire far endpoint is the dropped
    incident link, and a rewire is either a no-op or a jump to a fresh port. *)
Lemma wire_end_not_in_kept (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (c : connection A) (Hcin : In c (ru_conn r))
      (l1 : port_ref * port_ref) (Hl1 : wire_link A Ar N a1 a2 r c = Some l1)
      (pr : port_ref) (Hend : link_end l1 pr)
      (l2n : port_ref * port_ref) (Hl2n : In l2n (nt_links N))
      (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false) :
  ~ link_end (rewire_link A Ar N a1 a2 r l2n) pr.
Proof.
  simpl in Hend.
  destruct Hend as [Hend|Hend].
  - (* pr = fst l1 = (a, p) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hap : link_end ((a, p), (b, q)) (a, p)).
    { unfold link_end. left. reflexivity. }
    intro H.
    unfold rewire_link in H.
    change (rewire_endpoint A Ar N a1 a2 r (fst l2n) = (a, p) \/
            rewire_endpoint A Ar N a1 a2 r (snd l2n) = (a, p)) in H.
    destruct H as [H|H].
    + (* rw (fst l2n) = (a, p) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (fst l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (fst l2n) = fst l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (a, p)).
        { unfold link_end. left. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hli_c as [li [Hli [Hli_fl Hli_wb]]].
          assert (Hsame : l2n = li).
          { destruct (classic (l2n = li)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra (a, p) Hl2n_end Hli_fl). }
          subst l2n.
          rewrite Hli_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (a, p) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (a, p) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho a p Heq_pho Hhasa). }
      * (* rw (fst l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: li carries (a, p), so has_agent a, contradicts freshen *)
          destruct Hli_c as [li [Hli [Hli_fl _]]].
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' a p H Hhasa). }
        { (* hand-off: fst l2n rewires to (a, p), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (fst l2n) = (a, p)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (fst l2n)).
          { unfold link_end. left. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap Hho (fst l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
    + (* rw (snd l2n) = (a, p) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (snd l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (snd l2n) = snd l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (a, p)).
        { unfold link_end. right. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hli_c as [li [Hli [Hli_fl Hli_wb]]].
          assert (Hsame : l2n = li).
          { destruct (classic (l2n = li)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n li Hl2n Hli Hcontra (a, p) Hl2n_end Hli_fl). }
          subst l2n.
          rewrite Hli_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (a, p) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (a, p) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho a p Heq_pho Hhasa). }
      * (* rw (snd l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap) as Hli_c.
        destruct Hli_c as [Hli_c|Hho].
        { (* exists: li carries (a, p), so has_agent a, contradicts freshen *)
          destruct Hli_c as [li [Hli [Hli_fl _]]].
          assert (Hhasa : has_agent A N a).
          { exact (link_end_agent_present A Ar N Hwf li Hli (a, p) Hli_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' a p H Hhasa). }
        { (* hand-off: snd l2n rewires to (a, p), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (snd l2n) = (a, p)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (snd l2n)).
          { unfold link_end. right. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (a, p) Hap Hho (snd l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
  - (* pr = snd l1 = (b, q) *)
    subst pr.
    destruct l1 as [[a p] [b q]].
    assert (Hbq : link_end ((a, p), (b, q)) (b, q)).
    { unfold link_end. right. reflexivity. }
    intro H.
    unfold rewire_link in H.
    change (rewire_endpoint A Ar N a1 a2 r (fst l2n) = (b, q) \/
            rewire_endpoint A Ar N a1 a2 r (snd l2n) = (b, q)) in H.
    destruct H as [H|H].
    + (* rw (fst l2n) = (b, q) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (fst l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (fst l2n) = fst l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (b, q)).
        { unfold link_end. left. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl Hlj_wb]]].
          assert (Hsame : l2n = lj).
          { destruct (classic (l2n = lj)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n lj Hl2n Hlj Hcontra (b, q) Hl2n_end Hlj_fl). }
          subst l2n.
          rewrite Hlj_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (b, q) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (b, q) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho b q Heq_pho Hhasb). }
      * (* rw (fst l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: lj carries (b, q), so has_agent b, contradicts freshen *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl _]]].
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' b q H Hhasb). }
        { (* hand-off: fst l2n rewires to (b, q), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (fst l2n) = (b, q)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (fst l2n)).
          { unfold link_end. left. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq Hho (fst l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
    + (* rw (snd l2n) = (b, q) *)
      pose proof (rewire_endpoint_cases A Ar N a1 a2 r Hneq (snd l2n)) as Hrc.
      destruct Hrc as [Hrc|Hrc].
      * (* rw (snd l2n) = snd l2n *)
        rewrite Hrc in H.
        assert (Hl2n_end : link_end l2n (b, q)).
        { unfold link_end. right. exact H. }
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: l2n is the carried link, incident to a wire bound *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl Hlj_wb]]].
          assert (Hsame : l2n = lj).
          { destruct (classic (l2n = lj)) as [Hsame|Hcontra].
            - exact Hsame.
            - exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l2n lj Hl2n Hlj Hcontra (b, q) Hl2n_end Hlj_fl). }
          subst l2n.
          rewrite Hlj_wb in Hnw2.
          discriminate Hnw2. }
        { (* hand-off: (b, q) is freshened, but l2n (a link of N) carries it *)
          destruct Hho as [pho [Hhp Heq_pho]].
          symmetry in Heq_pho.
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf l2n Hl2n (b, q) Hl2n_end). }
          exact (freshen_pr_not_agent_of_N A N pho b q Heq_pho Hhasb). }
      * (* rw (snd l2n) = freshen_pr pr' *)
        destruct Hrc as [pr' Hrc].
        rewrite Hrc in H.
        pose proof (wire_end_carried A Ar N a1 a2 r Hneq Hconn c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq) as Hlj_c.
        destruct Hlj_c as [Hlj_c|Hho].
        { (* exists: lj carries (b, q), so has_agent b, contradicts freshen *)
          destruct Hlj_c as [lj [Hlj [Hlj_fl _]]].
          assert (Hhasb : has_agent A N b).
          { exact (link_end_agent_present A Ar N Hwf lj Hlj (b, q) Hlj_fl). }
          exact (freshen_pr_not_agent_of_N A N pr' b q H Hhasb). }
        { (* hand-off: snd l2n rewires to (b, q), a freshened hand-off target *)
          assert (Hrw' : rewire_endpoint A Ar N a1 a2 r (snd l2n) = (b, q)).
          { rewrite H in Hrc. exact Hrc. }
          assert (Hx : link_end l2n (snd l2n)).
          { unfold link_end. right. reflexivity. }
          pose proof (rewire_to_wire_ho_target_wire_bound A Ar N a1 a2 r Hneq Hwf Hconn Hrhs c Hcin ((a, p), (b, q)) Hl1 (b, q) Hbq Hho (snd l2n) Hrw' l2n Hl2n Hx) as Hho2.
          rewrite Hho2 in Hnw2.
          discriminate Hnw2. }
Qed.
(** A non-boundary port that is the far end of a link incident to boundary
    position [i] is the far end of a link incident to position [j] only when
    [i = j]: the two incident links both carry the port, so by [wf_ports] they
    coincide, and a link has only two ends. *)
Lemma far_end_determines_pos (A : Type) (Ar : A -> nat) (N : Net A)
      (aa ab : nat) (a1 a2 : nat) (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (i j : nat) (Hi : i < aa + ab) (Hj : j < aa + ab)
      (p : port_ref) (Hnb : is_bound_port aa ab a1 a2 p = false)
      (Hfi : exists li, In li (nt_links N)
             /\ link_end li (bound_port_of_pos aa ab a1 a2 i)
             /\ link_end li p)
      (Hfj : exists lj, In lj (nt_links N)
             /\ link_end lj (bound_port_of_pos aa ab a1 a2 j)
             /\ link_end lj p) :
  i = j.
Proof.
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  destruct Hfi as [li [Hli [Hli_bi Hli_p]]].
  destruct Hfj as [lj [Hlj [Hlj_bj Hlj_p]]].
  (* li and lj both carry p, so they are the same link. *)
  assert (Hsame : li = lj).
  { destruct (classic (li = lj)) as [H|H].
    - exact H.
    - exfalso.
      apply (wf_ports Hwf p li lj Hli Hlj H).
      split.
      { exact Hli_p. }
      { exact Hlj_p. } }
  subst lj.
  (* li carries bi and p, and also bj. *)
  assert (Hbip : bi <> p).
  { intro Heq.
    assert (Hbit : is_bound_port aa ab a1 a2 bi = true).
    { exact (bound_port_is_bound_port aa ab a1 a2 Hneq i Hi). }
    rewrite Heq in Hbit.
    rewrite Hnb in Hbit.
    discriminate Hbit. }
  assert (Hbj_case : bj = bi \/ bj = p).
  { apply (link_end_is_one_of_two A li bi p bj Hli_bi Hli_p Hbip).
    exact Hlj_bj. }
  destruct Hbj_case as [Hbj_bi|Hbj_p].
  - apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i j Hi Hj).
    symmetry. exact Hbj_bi.
  - assert (Hbpt : is_bound_port aa ab a1 a2 bj = true).
    { exact (bound_port_is_bound_port aa ab a1 a2 Hneq j Hj). }
    rewrite Hbj_p in Hbpt.
    rewrite Hnb in Hbpt.
    discriminate Hbpt.
Qed.

