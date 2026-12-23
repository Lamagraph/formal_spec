(**
 * RewireInj — distinct-links and rewire-injectivity facts.
 *
 * The property sections establishing that the raw splice does not collapse
 * distinct links onto a shared port: distinct links of a well-formed net do
 * not share an endpoint, and [rewire_endpoint] is injective on the links that
 * survive the splice (it maps distinct surviving links to distinct rewired
 * links, and a rewired endpoint is never a fresh link endpoint).
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [RewireValid], [SpliceLookup], [Net], [Agent], [Freshen],
 * [Boundary], [Rewire] and [RawSplice] and is depended on by [Splice].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import Rewire.
Require Import RawSplice.
Require Import SpliceLookup.
Require Import RewireValid.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the rewire arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Distinct links do not rewire onto a shared port *)

(** Two distinct links of a well-formed net do not share an endpoint. This is
    the [wf_ports] condition applied to a single shared port. *)
Lemma distinct_links_no_shared_end (A : Type) (Ar : A -> nat) (N : Net A)
      (Hwf : well_formed A Ar N)
      (l1 l2 : port_ref * port_ref)
      (Hl1 : In l1 (nt_links N)) (Hl2 : In l2 (nt_links N))
      (Hneq : l1 <> l2) (e : port_ref)
      (He1 : link_end l1 e) (He2 : link_end l2 e) : False.
Proof.
  exfalso.
  apply (wf_ports Hwf e l1 l2 Hl1 Hl2 Hneq).
  exact (conj He1 He2).
Qed.

(** A freshened port reference is not an endpoint at an agent of [N]: its agent
    is a fresh id, absent from [N]'s agent list. *)
Lemma freshen_pr_not_agent_of_N (A : Type) (N : Net A) (pr : port_ref) (y q : nat)
      (H : freshen_pr A N pr = (y, q)) (Hy : has_agent A N y) : False.
Proof.
  unfold freshen_pr in H.
  injection H as Hy' Hq. subst y.
  apply (fresh_id_notin_N A N (fst pr)).
  apply (proj1 (has_agent_In A N (fresh_id A N (fst pr)))).
  exact Hy.
Qed.

(** The agent of an endpoint of a link of a well-formed net is present in the
    net. This is the existence part of [wf_links] for a single endpoint. *)
Lemma link_end_agent_present (A : Type) (Ar : A -> nat) (N : Net A)
      (Hwf : well_formed A Ar N)
      (l : port_ref * port_ref) (Hl : In l (nt_links N))
      (e : port_ref) (He : link_end l e) :
  has_agent A N (agent_of e).
Proof.
  destruct e as [x p].
  destruct l as [[a pa] [b pb]].
  destruct He as [He|He].
  - injection He as Ha Hpa. subst a pa.
    exact (proj1 (wf_link_agents A Ar N Hwf x b p pb Hl)).
  - injection He as Hb Hpb. subst b pb.
    exact (proj2 (wf_link_agents A Ar N Hwf a x pa p Hl)).
Qed.

(** An endpoint at [a1] on an out-of-range auxiliary port
    [p > Ar (fst (ru_lhs r))] is kept unchanged (the in-range test fails). The
    main port [p = 0] also falls through to [kept], but is excluded separately
    by the non-main–main premise. *)
Lemma rewire_endpoint_a1_out (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (p : nat)
      (Hhi : Nat.leb p (Ar (fst (ru_lhs r))) = false) :
  rewire_endpoint A Ar N a1 a2 r (a1, p) = (a1, p).
Proof.
  unfold rewire_endpoint.
  simpl.
  assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
  rewrite Heq.
  simpl.
  (* The in-range test is false, so the whole condition is false. The
     condition's low test is shown in its reduced form to match the goal. *)
  assert (Hcond : (match p with 0 => false | S _ => true end)
                  && Nat.leb p (Ar (fst (ru_lhs r))) = false).
  {
    rewrite Hhi.
    destruct p as [|p'].
    - simpl. reflexivity.
    - simpl. reflexivity.
  }
  rewrite Hcond.
  simpl.
  reflexivity.
Qed.

(** An endpoint at [a2] on an out-of-range auxiliary port
    [p > Ar (snd (ru_lhs r))] is kept unchanged. The premise [a1 <> a2] decides
    the first agent test against [a1]. *)
Lemma rewire_endpoint_a2_out (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (p : nat)
      (Hhi : Nat.leb p (Ar (snd (ru_lhs r))) = false) :
  rewire_endpoint A Ar N a1 a2 r (a2, p) = (a2, p).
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
  simpl.
  (* The in-range test is false, so the whole condition is false. *)
  assert (Hcond : (match p with 0 => false | S _ => true end)
                  && Nat.leb p (Ar (snd (ru_lhs r))) = false).
  {
    rewrite Hhi.
    destruct p as [|p'].
    - simpl. reflexivity.
    - simpl. reflexivity.
  }
  rewrite Hcond.
  simpl.
  reflexivity.
Qed.

(** Two distinct non-main–main links of [N] that are not incident to a wire
    boundary do not rewire onto a shared port: if [l1] and [l2] are distinct
    non-main–main links, not incident to a wire boundary, and [e1], [e2] are
    endpoints of [l1], [l2] respectively, then [rewire_endpoint e1] and
    [rewire_endpoint e2] differ. This is the [N]-origin ingredient of the
    [wf_ports] field of [raw_splice_wf].

    The proof splits on the agent of each endpoint. An endpoint is either
    *kept* (its agent is neither [a1] nor [a2], or it sits on an out-of-range
    or main port) or *rewired* (it sits on an in-range auxiliary port of [a1]
    or [a2] and is a hand-off, sent to a freshened RHS free port; the
    wire-boundary case is excluded by the [Hnw1]/[Hnw2] premises). The
    combinations contradict:
    * kept + kept: the endpoints coincide, so [l1] and [l2] share an end
      ([distinct_links_no_shared_end]);
    * kept + rewired (either order): a fresh id would be an agent of [N]
      ([freshen_pr_not_agent_of_N]);
    * rewired + rewired, same source agent: the hand-off ports coincide, so
      the boundary positions coincide ([handoff_ports_distinct_positions]),
      so the endpoints coincide ([distinct_links_no_shared_end]);
    * rewired + rewired, different source agents: the boundary position ranges
      are disjoint, so the hand-off ports differ
      ([handoff_ports_distinct_positions] + arithmetic). *)
Lemma rewire_endpoint_inj (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l1 l2 : port_ref * port_ref)
      (Hl1 : In l1 (nt_links N)) (Hl2 : In l2 (nt_links N))
      (Hneq : l1 <> l2)
      (Hnm1 : is_main_main_link a1 a2 l1 = false)
      (Hnm2 : is_main_main_link a1 a2 l2 = false)
      (Hnw1 : link_incident_wire_bound A Ar a1 a2 r l1 = false)
      (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2 = false)
      (e1 : port_ref) (He1 : link_end l1 e1)
      (e2 : port_ref) (He2 : link_end l2 e2) :
  rewire_endpoint A Ar N a1 a2 r e1 <> rewire_endpoint A Ar N a1 a2 r e2.
Proof.
  intro Heq.
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  change (rw e1 = rw e2) in Heq.
  assert (Hneq12 : a1 <> a2).
  { unfold is_active_pair in Hap. destruct Hap as [Hneq12 _]. exact Hneq12. }
  destruct e1 as [x p].
  destruct e2 as [y q].
  (* ================= x = a1 ================= *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* e1 REWIRED (hand-off at position p - 1) *)
        {
          destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l1 Hnw1 p Hlo Hhi He1)
            as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
            change (rw (a1, p) = freshen_pr A N pi1) in Hrw1.
          rewrite Hrw1 in Heq.
          rewrite Har in Hhi.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED (hand-off at position q - 1): fresh-fresh, same source agent *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  rewrite Har2 in Hhi2.
                  apply (freshen_pr_inj A N pi1 pi2) in Heq.
                  assert (Hidx : p - 1 = q - 1).
                  {
                    refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                    - exact Hc1.
                    - exact Hc2.
                    - exact Hcin1.
                    - exact Hcin2.
                    - exact Heq.
                  }
                  (* p, q >= 1 and p - 1 = q - 1 give p = q, so e1 = e2. *)
                  assert (Hpq : p = q).
                  {
                    destruct p as [|p'].
                    - exfalso.
                      assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                      rewrite Ht in Hlo. discriminate Hlo.
                    - destruct q as [|q'].
                      + exfalso.
                        assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                        rewrite Ht in Hlo2. discriminate Hlo2.
                      + simpl in Hidx.
                        f_equal.
                        rewrite !Nat.sub_0_r in Hidx.
                        exact Hidx.
                  }
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                  - exact He1.
                  - subst q. exact He2.
                }
              ** (* e2 KEPT as (a1, q): fresh-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a1, q) He2).
                }
            * (* q = 0: l2 is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 l2 = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                rewrite Hmm in Hnm2. discriminate Hnm2.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position Ar α + q - 1): fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.
                    assert (Hidx : p - 1 = Ar (fst (ru_lhs r)) + (q - 1)).
                    {
                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                      - exact Hc1.
                      - exact Hc2.
                      - exact Hcin1.
                      - exact Hcin2.
                      - exact Heq.
                    }
                    (* p - 1 = Ar α + (q - 1) >= Ar α, so p >= Ar α + 1, but p <= Ar α. *)
                    assert (Hp : p <= Ar α). { apply (proj1 (Nat.leb_le p (Ar α))). exact Hhi. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    exfalso.
                    rewrite Har in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a2, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a2, q) He2).
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            + (* y ≠ a2: e2 KEPT *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi1 y q).
                - exact Heq.
                - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (y, q) He2).
              }
        }
      * (* e1 KEPT as (a1, p) [p > Ar α] *)
        {
          assert (Hrw1 : rw (a1, p) = (a1, p)).
          { exact (rewire_endpoint_a1_out A Ar N a1 a2 r p Hhi). }
          rewrite Hrw1 in Heq.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED (hand-off at position q - 1): kept-fresh *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a1, p) He1).
                }
              ** (* e2 KEPT as (a1, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                  - exact He1.
                  - rewrite <- Heq in He2. exact He2.
                }
            * (* q = 0: l2 is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 l2 = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                rewrite Hmm in Hnm2. discriminate Hnm2.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position Ar α + q - 1): kept-fresh *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a1, p) He1).
                  }
                ** (* e2 KEPT as (a2, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                    - exact He1.
                    - rewrite <- Heq in He2. exact He2.
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            + (* y ≠ a2: e2 KEPT: kept-kept *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a1, p)).
                - exact He1.
                - rewrite <- Heq in He2. exact He2.
              }
        }
    + (* p = 0: l1 is the main–main link *)
      {
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        assert (Hmm : is_main_main_link a1 a2 l1 = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He1). }
        rewrite Hmm in Hnm1. discriminate Hnm1.
      }
  - (* ================= x ≠ a1 ================= *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
        destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        ** (* e1 REWIRED (hand-off at position Ar α + p - 1) *)
          {
            destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l1 Hnw1 p Hlo Hhi He1)
              as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
              change (rw (a2, p) = freshen_pr A N pi1) in Hrw1.
            rewrite Hrw1 in Heq.
            rewrite Har in Hhi.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position q - 1): fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.
                    assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = q - 1).
                    {
                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                      - exact Hc1.
                      - exact Hc2.
                      - exact Hcin1.
                      - exact Hcin2.
                      - exact Heq.
                    }
                    (* Ar α + (p - 1) = q - 1, so q = Ar α + p >= Ar α + 1, but q <= Ar α. *)
                    assert (Hq : q <= Ar α). { apply (proj1 (Nat.leb_le q (Ar α))). exact Hhi2. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    exfalso.
                    rewrite Har2 in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a1, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a1, q) He2).
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED (hand-off at position Ar α + q - 1): fresh-fresh, same source agent *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                        change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      rewrite Har2 in Hhi2.
                      apply (freshen_pr_inj A N pi1 pi2) in Heq.
                      assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = Ar (fst (ru_lhs r)) + (q - 1)).
                      {
                        refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).
                        - exact Hc1.
                        - exact Hc2.
                        - exact Hcin1.
                        - exact Hcin2.
                        - exact Heq.
                      }
                      (* Ar α + (p - 1) = Ar α + (q - 1), so p - 1 = q - 1, so p = q, so e1 = e2. *)
                      assert (Hpq : p = q).
                      {
                        apply Nat.add_cancel_l in Hidx.
                        destruct p as [|p'].
                        - exfalso.
                          assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                          rewrite Ht in Hlo. discriminate Hlo.
                        - destruct q as [|q'].
                          + exfalso.
                            assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                            rewrite Ht in Hlo2. discriminate Hlo2.
                          + simpl in Hidx.
                            f_equal.
                            rewrite !Nat.sub_0_r in Hidx.
                            exact Hidx.
                      }
                      exfalso.
                      apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                      - exact He1.
                      - subst q. exact He2.
                    }
                  ** (* e2 KEPT as (a2, q): fresh-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                      - exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (a2, q) He2).
                    }
                * (* q = 0: l2 is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 l2 = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                    rewrite Hmm in Hnm2. discriminate Hnm2.
                  }
              + (* y ≠ a2: e2 KEPT *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 y q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l2 Hl2 (y, q) He2).
                }
          }
        ** (* e1 KEPT as (a2, p) [p > Ar β] *)
          {
            assert (Hrw1 : rw (a2, p) = (a2, p)).
            { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 p Hhi). }
            rewrite Hrw1 in Heq.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED (hand-off at position q - 1): kept-fresh *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a2, p) He1).
                  }
                ** (* e2 KEPT as (a1, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                    - exact He1.
                    - rewrite <- Heq in He2. exact He2.
                  }
              * (* q = 0: l2 is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 l2 = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
                  rewrite Hmm in Hnm2. discriminate Hnm2.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED (hand-off at position Ar α + q - 1): kept-fresh *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                        change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                      - symmetry. exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a2, p) He1).
                    }
                  ** (* e2 KEPT as (a2, q): kept-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                      - exact He1.
                      - rewrite <- Heq in He2. exact He2.
                    }
                * (* q = 0: l2 is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 l2 = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                    rewrite Hmm in Hnm2. discriminate Hnm2.
                  }
              + (* y ≠ a2: e2 KEPT: kept-kept *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (a2, p)).
                  - exact He1.
                  - rewrite <- Heq in He2. exact He2.
                }
          }
      * (* p = 0: l1 is the main–main link *)
        {
          assert (Hp0 : p = 0).
          { destruct p eqn:Hp.
            - reflexivity.
            - simpl in Hlo. discriminate Hlo. }
          subst p.
          assert (Hmm : is_main_main_link a1 a2 l1 = true).
          { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He1). }
          rewrite Hmm in Hnm1. discriminate Hnm1.
        }
    + (* x ≠ a2: e1 KEPT *)
      {
        assert (Hrw1 : rw (x, p) = (x, p)).
        { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
        rewrite Hrw1 in Heq.
        (* ---- y = a1 ---- *)
        destruct (Nat.eqb y a1) eqn:Hy1.
        - apply (Nat.eqb_eq y a1) in Hy1. subst y.
          destruct (Nat.leb 1 q) eqn:Hlo2.
          * (* q >= 1 *)
            assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
            destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
            ** (* e2 REWIRED (hand-off at position q - 1): kept-fresh *)
              {
                destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                  as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi2 x p).
                - symmetry. exact Heq.
                - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (x, p) He1).
              }
            ** (* e2 KEPT as (a1, q): kept-kept *)
              {
                assert (Hrw2 : rw (a1, q) = (a1, q)).
                { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (x, p)).
                - exact He1.
                - rewrite <- Heq in He2. exact He2.
              }
          * (* q = 0: l2 is the main–main link *)
            {
              assert (Hq0 : q = 0).
              { destruct q eqn:Hq.
                - reflexivity.
                - simpl in Hlo2. discriminate Hlo2. }
              subst q.
              assert (Hmm : is_main_main_link a1 a2 l2 = true).
              { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He2). }
              rewrite Hmm in Hnm2. discriminate Hnm2.
            }
        - (* y ≠ a1 *)
          destruct (Nat.eqb y a2) eqn:Hy2.
          + (* y = a2 *)
            apply (Nat.eqb_eq y a2) in Hy2. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED (hand-off at position Ar α + q - 1): kept-fresh *)
                {
                  destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l2 Hnw2 q Hlo2 Hhi2 He2)
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 x p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (x, p) He1).
                }
              ** (* e2 KEPT as (a2, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a2, q) = (a2, q)).
                  { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (x, p)).
                  - exact He1.
                  - rewrite <- Heq in He2. exact He2.
                }
            * (* q = 0: l2 is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 l2 = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l2 Hl2 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He2). }
                rewrite Hmm in Hnm2. discriminate Hnm2.
              }
          + (* y ≠ a2: e2 KEPT: kept-kept *)
            {
              assert (Hrw2 : rw (y, q) = (y, q)).
              { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
              rewrite Hrw2 in Heq.
              exfalso.
              apply (distinct_links_no_shared_end A Ar N Hwf l1 l2 Hl1 Hl2 Hneq (x, p)).
              - exact He1.
              - rewrite <- Heq in He2. exact He2.
            }
      }
Qed.
(** A rewired endpoint of a non-main–main link of [N] that is not incident to
    a wire boundary is never equal to a freshened endpoint of a link of the
    RHS: if the endpoint is kept, its agent is an agent of [N] (but a freshened
    port's agent is a fresh id, absent from [N]); if it is rewired (a hand-off),
    it lands on a freshened RHS free port, whereas an endpoint of a link of the
    RHS is a used port. This is the [N]-vs-[RHS] ingredient of the [wf_ports]
    field of [raw_splice_wf]. *)
Lemma rewire_endpoint_neq_fresh_link_end (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l1 : port_ref * port_ref) (Hl1 : In l1 (nt_links N))
      (Hnm1 : is_main_main_link a1 a2 l1 = false)
      (Hnw1 : link_incident_wire_bound A Ar a1 a2 r l1 = false)
      (e1 : port_ref) (He1 : link_end l1 e1)
      (l2 : port_ref * port_ref) (Hl2 : In l2 (nt_links (ru_rhs r)))
      (e2 : port_ref) (He2 : link_end l2 e2) :
  rewire_endpoint A Ar N a1 a2 r e1 <> freshen_pr A N e2.
Proof.
  intro Heq.
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  change (rw e1 = freshen_pr A N e2) in Heq.
  assert (Hneq12 : a1 <> a2).
  { unfold is_active_pair in Hap. destruct Hap as [Hneq12 _]. exact Hneq12. }
  destruct e1 as [x p].
  (* ================= x = a1 ================= *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* e1 REWIRED (hand-off at position p - 1): a freshened RHS free port, but e2 is a used RHS port *)
        {
          destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn l1 Hnw1 p Hlo Hhi He1)
            as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
          change (rw (a1, p) = freshen_pr A N pi1) in Hrw1.
          rewrite Hrw1 in Heq.
          apply (freshen_pr_inj A N pi1 e2) in Heq.
          (* e2 is a used port of the RHS *)
          assert (Hused : port_used A (ru_rhs r) e2).
          { exists l2. split; [exact Hl2 | exact He2]. }
          rewrite <- Heq in Hused.
          (* pi1 is a free port of the RHS: it occurs in agent_flat, which permutes the interface *)
          assert (Haf : In pi1 (agent_flat A (ru_conn r))).
          { exact (handoff_port_in_agent_flat A (ru_conn r) c1 pi1 Hcin1 Hhp1). }
          assert (Hiface : In pi1 (interface A Ar (ru_rhs r))).
          { apply (Permutation_in pi1 (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)). exact Haf. }
          assert (Hfree : is_free A Ar (ru_rhs r) pi1).
          { exact (interface_free A Ar (ru_rhs r) Hrhs pi1 Hiface). }
          destruct Hfree as [la [Hal [Hpb Hnotused]]].
          exact (Hnotused Hused).
        }
      * (* e1 KEPT as (a1, p): a fresh id would be an agent of N *)
        {
          assert (Hrw1 : rw (a1, p) = (a1, p)).
          { exact (rewire_endpoint_a1_out A Ar N a1 a2 r p Hhi). }
          rewrite Hrw1 in Heq.
          exfalso.
          apply (freshen_pr_not_agent_of_N A N e2 a1 p).
          - exact (eq_sym Heq).
          - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a1, p) He1).
        }
    + (* p = 0: l1 is the main–main link *)
      {
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        assert (Hmm : is_main_main_link a1 a2 l1 = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) He1). }
        rewrite Hmm in Hnm1. discriminate Hnm1.
      }
  - (* ================= x ≠ a1 ================= *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
        destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        ** (* e1 REWIRED (hand-off at position Ar α + p - 1): a freshened RHS free port *)
          {
            destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn l1 Hnw1 p Hlo Hhi He1)
              as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
            change (rw (a2, p) = freshen_pr A N pi1) in Hrw1.
            rewrite Hrw1 in Heq.
            apply (freshen_pr_inj A N pi1 e2) in Heq.
            assert (Hused : port_used A (ru_rhs r) e2).
            { exists l2. split; [exact Hl2 | exact He2]. }
            rewrite <- Heq in Hused.
            assert (Haf : In pi1 (agent_flat A (ru_conn r))).
            { exact (handoff_port_in_agent_flat A (ru_conn r) c1 pi1 Hcin1 Hhp1). }
            assert (Hiface : In pi1 (interface A Ar (ru_rhs r))).
            { apply (Permutation_in pi1 (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)). exact Haf. }
            assert (Hfree : is_free A Ar (ru_rhs r) pi1).
            { exact (interface_free A Ar (ru_rhs r) Hrhs pi1 Hiface). }
            destruct Hfree as [la [Hal [Hpb Hnotused]]].
            exact (Hnotused Hused).
          }
        ** (* e1 KEPT as (a2, p): a fresh id would be an agent of N *)
          {
            assert (Hrw1 : rw (a2, p) = (a2, p)).
            { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 p Hhi). }
            rewrite Hrw1 in Heq.
            exfalso.
            apply (freshen_pr_not_agent_of_N A N e2 a2 p).
            - exact (eq_sym Heq).
            - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (a2, p) He1).
          }
      * (* p = 0: l1 is the main–main link *)
        {
          assert (Hp0 : p = 0).
          { destruct p eqn:Hp.
            - reflexivity.
            - simpl in Hlo. discriminate Hlo. }
          subst p.
          assert (Hmm : is_main_main_link a1 a2 l1 = true).
          { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap l1 Hl1 (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) He1). }
          rewrite Hmm in Hnm1. discriminate Hnm1.
        }
    + (* x ≠ a2: e1 KEPT: a fresh id would be an agent of N *)
      {
        assert (Hrw1 : rw (x, p) = (x, p)).
        { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
        rewrite Hrw1 in Heq.
        exfalso.
        apply (freshen_pr_not_agent_of_N A N e2 x p).
        - exact (eq_sym Heq).
        - exact (link_end_agent_present A Ar N Hwf l1 Hl1 (x, p) He1).
      }
Qed.
(** The two ends of a single non-main–main link of [N] do not rewire onto the
    same port: if [l] is a non-main–main link of [N], then
    [rewire_endpoint (fst l)] and [rewire_endpoint (snd l)] differ. This is the
    [N]-origin ingredient of the [wf_ends] field of [raw_splice_wf].

    The proof splits on the agent of each end exactly as
    [rewire_endpoint_inj] does; the kept-kept and fresh-fresh-same-source
    leaves contradict the distinctness of the two ends of [l] ([wf_ends])
    instead of the distinctness of two links. *)
Lemma rewire_endpoint_distinct_ends (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (l : port_ref * port_ref) (Hl : In l (nt_links N))
      (Hnm : is_main_main_link a1 a2 l = false)
      (Hnw : link_incident_wire_bound A Ar a1 a2 r l = false) :
  rewire_endpoint A Ar N a1 a2 r (fst l) <> rewire_endpoint A Ar N a1 a2 r (snd l).
Proof.
  intro Heq.
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  change (rw (fst l) = rw (snd l)) in Heq.
  assert (Hneq12 : a1 <> a2).
  { unfold is_active_pair in Hap. destruct Hap as [Hneq12 _]. exact Hneq12. }
  assert (Hends : fst l <> snd l).
  { exact (wf_ends Hwf l Hl). }
  (* [lp] tracks the components of [l] through the destruct (and the later
     [subst]s of [p] and [q]): set-binders are transparent to conversion, so
     [link_end lp e] reduces to a statement about the components. *)
  set (lp := l).
  destruct l as [[x p] [y q]].
  change (rw (x, p) = rw (y, q)) in Heq.
  simpl in Hends.
  (* ================= x = a1 ================= *)
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (Nat.eqb_eq x a1) in Hx1. subst x.
    destruct (Nat.leb 1 p) eqn:Hlo.
    + (* p >= 1 *)
      assert (Har : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
      destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
      * (* e1 REWIRED to iface[p-1] *)
        {
          destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw p Hlo Hhi (or_introl eq_refl))
            as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
          change (rw (a1, p) = freshen_pr A N pi1) in Hrw1.
          rewrite Hrw1 in Heq.
          rewrite Har in Hhi.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED to iface[q-1]: fresh-fresh, same source agent *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  rewrite Har2 in Hhi2.
                  apply (freshen_pr_inj A N pi1 pi2) in Heq.

                  assert (Hidx : p - 1 = q - 1).

                  {

                    refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                    - exact Hc1.

                    - exact Hc2.

                    - exact Hcin1.

                    - exact Hcin2.

                    - exact Heq.

                  }
                  (* p, q >= 1 and p - 1 = q - 1 give p = q, so e1 = e2. *)
                  assert (Hpq : p = q).
                  {
                    destruct p as [|p'].
                    - exfalso.
                      assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                      rewrite Ht in Hlo. discriminate Hlo.
                    - destruct q as [|q'].
                      + exfalso.
                        assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                        rewrite Ht in Hlo2. discriminate Hlo2.
                      + simpl in Hidx.
                        f_equal.
                        rewrite !Nat.sub_0_r in Hidx.
                        exact Hidx.
                  }
                  exfalso.
                  apply Hends.
                  subst q.
                  reflexivity.
                }
              ** (* e2 KEPT as (a1, q): fresh-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, q) (or_intror eq_refl)).
                }
            * (* q = 0: l is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 lp = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                change (is_main_main_link a1 a2 lp = false) in Hnm.
                rewrite Hmm in Hnm. discriminate Hnm.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[Ar α + q - 1]: fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.

                    assert (Hidx : p - 1 = Ar (fst (ru_lhs r)) + (q - 1)).

                    {

                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (p - 1) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                      - exact Hc1.

                      - exact Hc2.

                      - exact Hcin1.

                      - exact Hcin2.

                      - exact Heq.

                    }
                    (* p - 1 = Ar α + (q - 1) >= Ar α, so p >= Ar α + 1, but p <= Ar α. *)
                    assert (Hp : p <= Ar α). { apply (proj1 (Nat.leb_le p (Ar α))). exact Hhi. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    assert (Har1 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                    exfalso.
                    rewrite Har1 in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a2, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, q) (or_intror eq_refl)).
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            + (* y ≠ a2: e2 KEPT *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi1 y q).
                - exact Heq.
                - exact (link_end_agent_present A Ar N Hwf lp Hl (y, q) (or_intror eq_refl)).
              }
        }
      * (* e1 KEPT as (a1, p) [p > Ar α] *)
        {
          assert (Hrw1 : rw (a1, p) = (a1, p)).
          { exact (rewire_endpoint_a1_out A Ar N a1 a2 r p Hhi). }
          rewrite Hrw1 in Heq.
          (* ---- y = a1 ---- *)
          destruct (Nat.eqb y a1) eqn:Hy1.
          - apply (Nat.eqb_eq y a1) in Hy1. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED to iface[q-1]: kept-fresh *)
                {
                  destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, p) (or_introl eq_refl)).
                }
              ** (* e2 KEPT as (a1, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a1, q) = (a1, q)).
                  { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply Hends.
                  exact Heq.
                }
            * (* q = 0: l is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 lp = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                change (is_main_main_link a1 a2 lp = false) in Hnm.
                rewrite Hmm in Hnm. discriminate Hnm.
              }
          - (* y ≠ a1 *)
            destruct (Nat.eqb y a2) eqn:Hy2.
            + (* y = a2 *)
              apply (Nat.eqb_eq y a2) in Hy2. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[Ar α + q - 1]: kept-fresh *)
                  {
                    destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a1 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, p) (or_introl eq_refl)).
                  }
                ** (* e2 KEPT as (a2, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a2, q) = (a2, q)).
                    { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply Hends.
                    exact Heq.
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            + (* y ≠ a2: e2 KEPT: kept-kept *)
              {
                assert (Hrw2 : rw (y, q) = (y, q)).
                { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply Hends.
                exact Heq.
              }
        }
    + (* p = 0: l is the main–main link *)
      {
        assert (Hp0 : p = 0).
        { destruct p eqn:Hp.
          - reflexivity.
          - simpl in Hlo. discriminate Hlo. }
        subst p.
        assert (Hmm : is_main_main_link a1 a2 lp = true).
        { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_introl eq_refl)). }
        change (is_main_main_link a1 a2 lp = false) in Hnm.
        rewrite Hmm in Hnm. discriminate Hnm.
      }
  - (* ================= x ≠ a1 ================= *)
    destruct (Nat.eqb x a2) eqn:Hx2.
    + (* x = a2 *)
      apply (Nat.eqb_eq x a2) in Hx2. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo.
      * (* p >= 1 *)
        assert (Har : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
        destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
        ** (* e1 REWIRED to iface[Ar α + p - 1] *)
          {
            destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw p Hlo Hhi (or_introl eq_refl))
              as [c1 [pi1 [Hc1 [Hcin1 [Hhp1 Hrw1]]]]].
            change (rw (a2, p) = freshen_pr A N pi1) in Hrw1.
            rewrite Hrw1 in Heq.
            rewrite Har in Hhi.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[q-1]: fresh-fresh, different source agents *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    rewrite Har2 in Hhi2.
                    apply (freshen_pr_inj A N pi1 pi2) in Heq.

                    assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = q - 1).

                    {

                      refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (q - 1) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                      - exact Hc1.

                      - exact Hc2.

                      - exact Hcin1.

                      - exact Hcin2.

                      - exact Heq.

                    }
                    (* Ar α + (p - 1) = q - 1, so q = Ar α + p >= Ar α + 1, but q <= Ar α. *)
                    assert (Hq : q <= Ar α). { apply (proj1 (Nat.leb_le q (Ar α))). exact Hhi2. }
                    assert (Hp1 : 1 <= p). { apply (proj1 (Nat.leb_le 1 p)). exact Hlo. }
                    assert (Hq1 : 1 <= q). { apply (proj1 (Nat.leb_le 1 q)). exact Hlo2. }
                    assert (Har1 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                    exfalso.
                    rewrite Har1 in Hidx.
                    lia.
                  }
                ** (* e2 KEPT as (a1, q): fresh-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi1 a1 q).
                    - exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a1, q) (or_intror eq_refl)).
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED to iface[Ar α + q - 1]: fresh-fresh, same source agent *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      rewrite Har2 in Hhi2.
                      apply (freshen_pr_inj A N pi1 pi2) in Heq.

                      assert (Hidx : Ar (fst (ru_lhs r)) + (p - 1) = Ar (fst (ru_lhs r)) + (q - 1)).

                      {

                        refine (handoff_ports_distinct_positions A Ar r Hconn Hrhs (Ar (fst (ru_lhs r)) + (p - 1)) (Ar (fst (ru_lhs r)) + (q - 1)) c1 c2 _ _ _ _ pi1 pi2 Hhp1 Hhp2 _).

                        - exact Hc1.

                        - exact Hc2.

                        - exact Hcin1.

                        - exact Hcin2.

                        - exact Heq.

                      }
                      (* Ar α + (p - 1) = Ar α + (q - 1), so p - 1 = q - 1, so p = q, so e1 = e2. *)
                      assert (Hpq : p = q).
                      {
                        apply Nat.add_cancel_l in Hidx.
                        destruct p as [|p'].
                        - exfalso.
                          assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                          rewrite Ht in Hlo. discriminate Hlo.
                        - destruct q as [|q'].
                          + exfalso.
                            assert (Ht : Nat.leb 1 0 = false). { simpl. reflexivity. }
                            rewrite Ht in Hlo2. discriminate Hlo2.
                          + simpl in Hidx.
                            f_equal.
                            rewrite !Nat.sub_0_r in Hidx.
                            exact Hidx.
                      }
                      exfalso.
                      apply Hends.
                      subst q.
                      reflexivity.
                    }
                  ** (* e2 KEPT as (a2, q): fresh-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi1 a2 q).
                      - exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, q) (or_intror eq_refl)).
                    }
                * (* q = 0: l is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 lp = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                    change (is_main_main_link a1 a2 lp = false) in Hnm.
                    rewrite Hmm in Hnm. discriminate Hnm.
                  }
              + (* y ≠ a2: e2 KEPT *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi1 y q).
                  - exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (y, q) (or_intror eq_refl)).
                }
          }
        ** (* e1 KEPT as (a2, p) [p > Ar β] *)
          {
            assert (Hrw1 : rw (a2, p) = (a2, p)).
            { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 p Hhi). }
            rewrite Hrw1 in Heq.
            (* ---- y = a1 ---- *)
            destruct (Nat.eqb y a1) eqn:Hy1.
            - apply (Nat.eqb_eq y a1) in Hy1. subst y.
              destruct (Nat.leb 1 q) eqn:Hlo2.
              * (* q >= 1 *)
                assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
                destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
                ** (* e2 REWIRED to iface[q-1]: kept-fresh *)
                  {
                    destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                      as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                    change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                    - symmetry. exact Heq.
                    - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, p) (or_introl eq_refl)).
                  }
                ** (* e2 KEPT as (a1, q): kept-kept *)
                  {
                    assert (Hrw2 : rw (a1, q) = (a1, q)).
                    { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                    rewrite Hrw2 in Heq.
                    exfalso.
                    apply Hends.
                    exact Heq.
                  }
              * (* q = 0: l is the main–main link *)
                {
                  assert (Hq0 : q = 0).
                  { destruct q eqn:Hq.
                    - reflexivity.
                    - simpl in Hlo2. discriminate Hlo2. }
                  subst q.
                  assert (Hmm : is_main_main_link a1 a2 lp = true).
                  { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
                  change (is_main_main_link a1 a2 lp = false) in Hnm.
                  rewrite Hmm in Hnm. discriminate Hnm.
                }
            - (* y ≠ a1 *)
              destruct (Nat.eqb y a2) eqn:Hy2.
              + (* y = a2 *)
                apply (Nat.eqb_eq y a2) in Hy2. subst y.
                destruct (Nat.leb 1 q) eqn:Hlo2.
                * (* q >= 1 *)
                  assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
                  destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
                  ** (* e2 REWIRED to iface[Ar α + q - 1]: kept-fresh *)
                    {
                      destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                        as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                      change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply (freshen_pr_not_agent_of_N A N pi2 a2 p).
                      - symmetry. exact Heq.
                      - exact (link_end_agent_present A Ar N Hwf lp Hl (a2, p) (or_introl eq_refl)).
                    }
                  ** (* e2 KEPT as (a2, q): kept-kept *)
                    {
                      assert (Hrw2 : rw (a2, q) = (a2, q)).
                      { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                      rewrite Hrw2 in Heq.
                      exfalso.
                      apply Hends.
                      exact Heq.
                    }
                * (* q = 0: l is the main–main link *)
                  {
                    assert (Hq0 : q = 0).
                    { destruct q eqn:Hq.
                      - reflexivity.
                      - simpl in Hlo2. discriminate Hlo2. }
                    subst q.
                    assert (Hmm : is_main_main_link a1 a2 lp = true).
                    { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                    change (is_main_main_link a1 a2 lp = false) in Hnm.
                    rewrite Hmm in Hnm. discriminate Hnm.
                  }
              + (* y ≠ a2: e2 KEPT: kept-kept *)
                {
                  assert (Hrw2 : rw (y, q) = (y, q)).
                  { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply Hends.
                  exact Heq.
                }
          }
      * (* p = 0: l is the main–main link *)
        {
          assert (Hp0 : p = 0).
          { destruct p eqn:Hp.
            - reflexivity.
            - simpl in Hlo. discriminate Hlo. }
          subst p.
          assert (Hmm : is_main_main_link a1 a2 lp = true).
          { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_introl eq_refl)). }
          change (is_main_main_link a1 a2 lp = false) in Hnm.
          rewrite Hmm in Hnm. discriminate Hnm.
        }
    + (* x ≠ a2: e1 KEPT *)
      {
        assert (Hrw1 : rw (x, p) = (x, p)).
        { exact (rewire_endpoint_kept A Ar N a1 a2 r x p Hx1 Hx2). }
        rewrite Hrw1 in Heq.
        (* ---- y = a1 ---- *)
        destruct (Nat.eqb y a1) eqn:Hy1.
        - apply (Nat.eqb_eq y a1) in Hy1. subst y.
          destruct (Nat.leb 1 q) eqn:Hlo2.
          * (* q >= 1 *)
            assert (Har2 : Ar (fst (ru_lhs r)) = Ar α). { rewrite Hlhs. simpl. reflexivity. }
            destruct (Nat.leb q (Ar (fst (ru_lhs r)))) eqn:Hhi2.
            ** (* e2 REWIRED to iface[q-1]: kept-fresh *)
              {
                destruct (rewire_endpoint_a1_handoff A Ar N a1 a2 r Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                  as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                change (rw (a1, q) = freshen_pr A N pi2) in Hrw2.
                rewrite Hrw2 in Heq.
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pi2 x p).
                - symmetry. exact Heq.
                - exact (link_end_agent_present A Ar N Hwf lp Hl (x, p) (or_introl eq_refl)).
              }
            ** (* e2 KEPT as (a1, q): kept-kept *)
              {
                assert (Hrw2 : rw (a1, q) = (a1, q)).
                { exact (rewire_endpoint_a1_out A Ar N a1 a2 r q Hhi2). }
                rewrite Hrw2 in Heq.
                exfalso.
                apply Hends.
                exact Heq.
              }
          * (* q = 0: l is the main–main link *)
            {
              assert (Hq0 : q = 0).
              { destruct q eqn:Hq.
                - reflexivity.
                - simpl in Hlo2. discriminate Hlo2. }
              subst q.
              assert (Hmm : is_main_main_link a1 a2 lp = true).
              { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a1, 0) (or_introl (eq_refl : (a1, 0) = (a1, 0))) (or_intror eq_refl)). }
              change (is_main_main_link a1 a2 lp = false) in Hnm.
              rewrite Hmm in Hnm. discriminate Hnm.
            }
        - (* y ≠ a1 *)
          destruct (Nat.eqb y a2) eqn:Hy2.
          + (* y = a2 *)
            apply (Nat.eqb_eq y a2) in Hy2. subst y.
            destruct (Nat.leb 1 q) eqn:Hlo2.
            * (* q >= 1 *)
              assert (Har2 : Ar (snd (ru_lhs r)) = Ar β). { rewrite Hlhs. simpl. reflexivity. }
              destruct (Nat.leb q (Ar (snd (ru_lhs r)))) eqn:Hhi2.
              ** (* e2 REWIRED to iface[Ar α + q - 1]: kept-fresh *)
                {
                  destruct (rewire_endpoint_a2_handoff A Ar N a1 a2 r Hneq12 Hconn lp Hnw q Hlo2 Hhi2 (or_intror eq_refl))
                    as [c2 [pi2 [Hc2 [Hcin2 [Hhp2 Hrw2]]]]].
                  change (rw (a2, q) = freshen_pr A N pi2) in Hrw2.
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply (freshen_pr_not_agent_of_N A N pi2 x p).
                  - symmetry. exact Heq.
                  - exact (link_end_agent_present A Ar N Hwf lp Hl (x, p) (or_introl eq_refl)).
                }
              ** (* e2 KEPT as (a2, q): kept-kept *)
                {
                  assert (Hrw2 : rw (a2, q) = (a2, q)).
                  { exact (rewire_endpoint_a2_out A Ar N a1 a2 r Hneq12 q Hhi2). }
                  rewrite Hrw2 in Heq.
                  exfalso.
                  apply Hends.
                  exact Heq.
                }
            * (* q = 0: l is the main–main link *)
              {
                assert (Hq0 : q = 0).
                { destruct q eqn:Hq.
                  - reflexivity.
                  - simpl in Hlo2. discriminate Hlo2. }
                subst q.
                assert (Hmm : is_main_main_link a1 a2 lp = true).
                { exact (main_port_only_main_link A Ar N a1 a2 Hwf Hap lp Hl (a2, 0) (or_intror (eq_refl : (a2, 0) = (a2, 0))) (or_intror eq_refl)). }
                change (is_main_main_link a1 a2 lp = false) in Hnm.
                rewrite Hmm in Hnm. discriminate Hnm.
              }
          + (* y ≠ a2: e2 KEPT: kept-kept *)
            {
              assert (Hrw2 : rw (y, q) = (y, q)).
              { exact (rewire_endpoint_kept A Ar N a1 a2 r y q Hy1 Hy2). }
              rewrite Hrw2 in Heq.
              exfalso.
              apply Hends.
              exact Heq.
            }
      }
Qed.

