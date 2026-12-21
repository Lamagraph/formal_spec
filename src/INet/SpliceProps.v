(**
 * SpliceProps — the splice preservation laws.
 *
 * One concern: the laws about what [raw_splice] (in [Splice]) preserves —
 * well-formedness ([raw_splice_wf]), link-keeping
 * ([raw_splice_link_kept]), and the preservation of active pairs, labels,
 * and agents ([raw_splice_pres_pair], [raw_splice_pres_label],
 * [raw_splice_pres_agent]) — together with the step-level form
 * ([step_preserves_pair]) and the list helper [filter_lookup_kept].
 *
 * These are the concrete proofs of the splice-preservation laws that the
 * [NetSig] interface will require (task #69, B.1).
 *
 * This module sits between [Splice] and [Rewrite] in the
 * {@ docs/design.md} layout: it depends on [Splice] (and through it on
 * [Net], [NetIso], [Freshen] and [Agent]) and is depended on by [Rewrite].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Sorting.Permutation.
Require Import Net.
Require Import NetIso.
Require Import Freshen.
Require Import Splice.
Require Import LamaGraph.INet.Agent.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

Lemma raw_splice_wf (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (α β : A)
      (Hla : agent_label A N a1 = Some α) (Hlb : agent_label A N a2 = Some β)
      (Hlhs : ru_lhs r = (α, β))
      (Hwf : well_formed A Ar N) (Hap : is_active_pair A Ar N a1 a2)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)) :
  well_formed A Ar (raw_splice A Ar N a1 a2 r).
Proof.
  set (sp := raw_splice A Ar N a1 a2 r).
  set (rw := fun e : port_ref => rewire_endpoint A Ar N a1 a2 r e).
  set (rwlink := fun l : port_ref * port_ref =>
           mk_link (fst (rewire_link A Ar N a1 a2 r l))
                   (snd (rewire_link A Ar N a1 a2 r l))).
  set (frlink := fun l : port_ref * port_ref =>
           mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))).
  set (fresh := fun p : nat * A => (fresh_id A N (fst p), snd p)).
  set (Q2 := fun l : port_ref * port_ref =>
             negb (is_main_main_link a1 a2 l)
             && negb (link_incident_wire_bound A Ar a1 a2 r l)).
  set (Qid := fun a : nat => negb (Nat.eqb a a1) && negb (Nat.eqb a a2)).
  change (well_formed A Ar sp).
  constructor.
  (* ==================== wf_ids ==================== *)
  - (* NoDup (map fst (nt_agents sp)) *)
    simpl.
    unfold splice_agents.
    change (NoDup (map fst (filter (fun p : nat * A => Qid (fst p)) (nt_agents N) ++ map fresh (nt_agents (ru_rhs r))))).
    rewrite map_app.
    rewrite (map_fst_filter_fst A Qid (nt_agents N)).
    apply NoDup_app.
    + (* kept part: NoDup is inherited from N *)
      apply NoDup_filter.
      exact (wf_ids Hwf).
    + (* freshened RHS part: freshening is injective on the RHS ids *)
      rewrite (map_map fresh fst (nt_agents (ru_rhs r))).
      simpl.
      apply (Injective_map_NoDup_in (fun p : nat * A => fresh_id A N (fst p))).
      * intros p1 p2 Hp1 Hp2 H.
        apply (fresh_id_inj A N (fst p1) (fst p2)) in H.
        destruct p1 as [x la1]; destruct p2 as [x' la2].
        simpl in H.
        subst x'.
        assert (Hlaeq : la1 = la2).
        { exact (wf_ids_functional Hrhs x la1 la2 Hp1 Hp2). }
        subst la2.
        reflexivity.
      * exact (nodup_fst_nodup A (nt_agents (ru_rhs r)) (wf_ids Hrhs)).
    + (* disjoint: a fresh id is not an id of N *)
      intros x Hx1 Hx2.
      rewrite (map_map fresh fst (nt_agents (ru_rhs r))) in Hx2.
      simpl in Hx2.
      apply (In_map_inv (fun p : nat * A => fresh_id A N (fst p)) (nt_agents (ru_rhs r)) x) in Hx2 as [p [Hp Hxp]].
      apply (fresh_id_notin_N A N (fst p)).
      rewrite Hxp.
      apply (proj1 (filter_In Qid x (map fst (nt_agents N)))) in Hx1.
      destruct Hx1 as [Hx1' _].
      exact Hx1'.
  (* ==================== wf_links ==================== *)
  - (* every link joins present agents with in-range ports *)
    intros a b p q Hl.
    change (In ((a, p), (b, q)) (splice_links A Ar N a1 a2 r)) in Hl.
    unfold splice_links in Hl.
    rewrite <- app_ass in Hl.
    apply (in_app_or (map rwlink (filter Q2 (nt_links N)) ++ map frlink (nt_links (ru_rhs r)))
                     (wire_links A Ar N a1 a2 r) ((a, p), (b, q))) in Hl.
    destruct Hl as [Hl12 | Hlw].
    + (* kept/rewired N link or freshened RHS link *)
      apply (in_app_or (map rwlink (filter Q2 (nt_links N))) (map frlink (nt_links (ru_rhs r))) ((a, p), (b, q))) in Hl12.
      destruct Hl12 as [Hl|Hl].
      { (* N-origin: ((a,p),(b,q)) = rwlink l' for a kept link l' of N *)
        apply (In_map_inv rwlink (filter Q2 (nt_links N)) ((a, p), (b, q))) in Hl as [l' [Hl' Hrw]].
        apply (proj1 (filter_In Q2 l' (nt_links N))) in Hl' as [Hln Hq2n].
        set (lp := l').
        apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l'))
                                    (negb (link_incident_wire_bound A Ar a1 a2 r l')))) in Hq2n.
        destruct Hq2n as [Hnn Hnw0].
        assert (Hqn' : is_main_main_link a1 a2 lp = false).
        { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 lp)) Hnn). }
        assert (Hnw' : link_incident_wire_bound A Ar a1 a2 r lp = false).
        { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r lp)) Hnw0). }
        destruct l' as [[x u] [y v]].
        apply eq_sym in Hrw.
        change (((a, p), (b, q)) = mk_link (rw (x, u)) (rw (y, v))) in Hrw.
        destruct (PortRefOrder.leb (rw (x, u)) (rw (y, v))) eqn:Hleb.
        - (* (a,p) = rw (x,u) and (b,q) = rw (y,v) *)
          rewrite (mk_link_leb_true (rw (x, u)) (rw (y, v)) Hleb) in Hrw.
          injection Hrw as Heqa Heqb.
          assert (Ha : a = agent_of (rw (x, u))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hpa : p = port_of (rw (x, u))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hb : b = agent_of (rw (y, v))).
          { simpl. rewrite <- Heqb. reflexivity. }
          assert (Hqb : q = port_of (rw (y, v))).
          { simpl. rewrite <- Heqb. reflexivity. }
          rewrite Ha, Hpa, Hb, Hqb.
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (x, u) (or_introl eq_refl)) as [la1 [Hla1 Hpb1]].
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (y, v) (or_intror eq_refl)) as [la2 [Hla2 Hpb2]].
          split.
          * unfold has_agent.
            intro Hnone.
            change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = None) in Hnone.
            rewrite Hla1 in Hnone.
            discriminate Hnone.
          * split.
            { unfold has_agent.
              intro Hnone.
              change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = None) in Hnone.
              rewrite Hla2 in Hnone.
              discriminate Hnone. }
            { intros la lb Hal Halb.
              split.
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = Some la) in Hal.
                rewrite Hla1 in Hal.
                injection Hal as Hal1. subst la.
                exact Hpb1. }
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = Some lb) in Halb.
                rewrite Hla2 in Halb.
                injection Halb as Halb1. subst lb.
                exact Hpb2. } }
        - (* (a,p) = rw (y,v) and (b,q) = rw (x,u) *)
          rewrite (mk_link_leb_false (rw (x, u)) (rw (y, v)) Hleb) in Hrw.
          injection Hrw as Heqa Heqb.
          assert (Ha : a = agent_of (rw (y, v))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hpa : p = port_of (rw (y, v))).
          { simpl. rewrite <- Heqa. reflexivity. }
          assert (Hb : b = agent_of (rw (x, u))).
          { simpl. rewrite <- Heqb. reflexivity. }
          assert (Hqb : q = port_of (rw (x, u))).
          { simpl. rewrite <- Heqb. reflexivity. }
          rewrite Ha, Hpa, Hb, Hqb.
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (x, u) (or_introl eq_refl)) as [la1 [Hla1 Hpb1]].
          destruct (rewire_endpoint_valid A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn lp Hln Hqn' Hnw' (y, v) (or_intror eq_refl)) as [la2 [Hla2 Hpb2]].
          split.
          * unfold has_agent.
            intro Hnone.
            change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = None) in Hnone.
            rewrite Hla2 in Hnone.
            discriminate Hnone.
          * split.
            { unfold has_agent.
              intro Hnone.
              change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = None) in Hnone.
              rewrite Hla1 in Hnone.
              discriminate Hnone. }
            { intros la lb Hal Halb.
              split.
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (y, v))) = Some la) in Hal.
                rewrite Hla2 in Hal.
                injection Hal as Hal1. subst la.
                exact Hpb2. }
              { change (agent_label A (raw_splice A Ar N a1 a2 r) (agent_of (rewire_endpoint A Ar N a1 a2 r (x, u))) = Some lb) in Halb.
                rewrite Hla1 in Halb.
                injection Halb as Halb1. subst lb.
                exact Hpb1. } }
      }
      { (* RHS-origin: ((a,p),(b,q)) = frlink l' for a link l' of the RHS *)
        apply (In_map_inv frlink (nt_links (ru_rhs r)) ((a, p), (b, q))) in Hl as [l' [Hlr Hrw]].
      destruct l' as [[x u] [y v]].
      apply eq_sym in Hrw.
      change (((a, p), (b, q)) = mk_link (freshen_pr A N (x, u)) (freshen_pr A N (y, v))) in Hrw.
      (* The canonical-order statement, proved once and reused for both
         orientations of the canonical link: the two freshened endpoints are
         agents of the splice carrying the RHS labels and port ranges. *)
      assert (Hcan_goal : has_agent A (raw_splice A Ar N a1 a2 r) (fresh_id A N x)
                         /\ has_agent A (raw_splice A Ar N a1 a2 r) (fresh_id A N y)
                         /\ forall la lb,
                            agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N x) = Some la
                            -> agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N y) = Some lb
                            -> u <= Ar la /\ v <= Ar lb).
      { destruct (wf_links Hrhs x y u v Hlr) as [Hax [Hby Hbnd]].
        destruct (agent_label A (ru_rhs r) x) as [la'|] eqn:Halx.
        * (* label of x present *)
          destruct (agent_label A (ru_rhs r) y) as [lb'|] eqn:Haly.
          { (* both labels present *)
            assert (Hagentx : In (x, la') (nt_agents (ru_rhs r))).
            { exact (agent_label_Some_In A (ru_rhs r) x la' Halx). }
            assert (Hagenty : In (y, lb') (nt_agents (ru_rhs r))).
            { exact (agent_label_Some_In A (ru_rhs r) y lb' Haly). }
            split.
            { unfold has_agent.
              intro Hnone.
              change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N x) = None) in Hnone.
              rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs x la' Hagentx) in Hnone.
              discriminate Hnone. }
            { split.
              { unfold has_agent.
                intro Hnone.
                change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N y) = None) in Hnone.
                rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs y lb' Hagenty) in Hnone.
                discriminate Hnone. }
              { intros la lb Hal Halb.
                split.
                { change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N x) = Some la) in Hal.
                  rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs x la' Hagentx) in Hal.
                  injection Hal as Hal1. subst la.
                  exact (proj1 (Hbnd la' lb' eq_refl eq_refl)). }
                { change (agent_label A (raw_splice A Ar N a1 a2 r) (fresh_id A N y) = Some lb) in Halb.
                  rewrite (raw_splice_agent_label_fresh A Ar N a1 a2 r Hrhs y lb' Hagenty) in Halb.
                  injection Halb as Halb1. subst lb.
                  exact (proj2 (Hbnd la' lb' eq_refl eq_refl)). } } } }
          { (* label of y absent *)
            exfalso.
            apply Hby.
            exact Haly. }
        * (* label of x absent *)
          exfalso.
          apply Hax.
          exact Halx. }
      destruct (PortRefOrder.leb (freshen_pr A N (x, u)) (freshen_pr A N (y, v))) eqn:Hleb.
      - (* (a,p) = freshen (x,u) and (b,q) = freshen (y,v) *)
        rewrite (mk_link_leb_true (freshen_pr A N (x, u)) (freshen_pr A N (y, v)) Hleb) in Hrw.
        injection Hrw as Hax0 Hpx0 Hbx0 Hqx0.
        rewrite Hax0, Hbx0, Hpx0, Hqx0.
        exact Hcan_goal.
      - (* (a,p) = freshen (y,v) and (b,q) = freshen (x,u) *)
        rewrite (mk_link_leb_false (freshen_pr A N (x, u)) (freshen_pr A N (y, v)) Hleb) in Hrw.
        injection Hrw as Hax0 Hpx0 Hbx0 Hqx0.
        rewrite Hax0, Hbx0, Hpx0, Hqx0.
        split.
        { exact (proj1 (proj2 Hcan_goal)). }
        { split.
          { exact (proj1 Hcan_goal). }
          { intros la lb Hal Halb.
            pose proof (proj2 (proj2 Hcan_goal) lb la Halb Hal) as Huv.
            split.
            { exact (proj2 Huv). }
            { exact (proj1 Huv). } } }
      }
    + (* wire-origin: ((a,p),(b,q)) is a materialized wire link *)
      unfold wire_links in Hlw.
      apply (In_remove_dup_links _ _) in Hlw.
      apply (proj1 (in_flat_map _ _ _)) in Hlw.
      destruct Hlw as [c [Hcin Hlc]].
      simpl in Hlc.
      assert (Hwl : wire_link A Ar N a1 a2 r c = Some ((a, p), (b, q))).
      { change (In ((a, p), (b, q)) (match wire_link A Ar N a1 a2 r c with
                                     | None => nil
                                     | Some l => l :: nil end)) in Hlc.
        destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
        - simpl in Hlc.
          destruct Hlc as [Hpair | Hnil].
          * exact (f_equal (fun z => Some z) Hpair).
          * exfalso. apply Hnil.
        - simpl in Hlc.
          inversion Hlc. }
      assert (Hlhs1 : fst (ru_lhs r) = α).
      { rewrite Hlhs. reflexivity. }
      assert (Hlhs2 : snd (ru_lhs r) = β).
      { rewrite Hlhs. reflexivity. }
      pose proof (wire_link_Some_char A Ar N a1 a2 r c ((a, p), (b, q)) Hwl) as Hwlc.
      destruct Hwlc as [i Hj].
      destruct Hj as [j Hj2].
      destruct Hj2 as [qi Hj3].
      destruct Hj3 as [qj Hrest].
      destruct Hrest as [Hwp Hrest2].
      destruct Hrest2 as [Hfe1 Hrest3].
      destruct Hrest3 as [Hfe2 Hlmk].
      assert (Hneq : a1 <> a2).
      { unfold is_active_pair in Hap. destruct Hap as [Hneq _]. exact Hneq. }
      set (aa := Ar α).
      set (ab := Ar β).
        (* [mk_link qi qj = (a,p),(b,q)]: the two ends are (a,p) and (b,q), in
           sorted order. Position i resolves to qi, position j resolves to qj.
           Each resolved endpoint is a well-formed splice port: either a plain
           link end of [N] (kept, label preserved) or a freshened hand-off
           port of the RHS (label from the RHS). *)
          assert (Hci : conn_contains_bound A c i = true).
          { exact (proj1 (wire_positions_contains A c i j Hwp)). }
          assert (Hrange_i : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
          { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin i Hci). }
          assert (Hbi_bound : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                             (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = true).
          { exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq i Hrange_i). }
          assert (Hcj : conn_contains_bound A c j = true).
          { exact (proj2 (wire_positions_contains A c i j Hwp)). }
          assert (Hrange_j : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
          { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin j Hcj). }
          assert (Hbj_bound : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2
                             (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) = true).
          { exact (bound_port_is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 Hneq j Hrange_j). }
          pose proof (wire_endpoint_ho_wf A Ar N a1 a2 r Hneq Hwf Hrhs Hconn Hap α β Hla Hlb Hlhs
                     (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) qi
                     Hfe1 Hbi_bound) as Hqe1.
          pose proof (wire_endpoint_ho_wf A Ar N a1 a2 r Hneq Hwf Hrhs Hconn Hap α β Hla Hlb Hlhs
                     (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j) qj
                     Hfe2 Hbj_bound) as Hqe2.
          (* [mk_link qi qj = (a,p),(b,q)]: the ends are (a,p) and (b,q). *)
          assert (Hends : qi = (a, p) /\ qj = (b, q) \/ qi = (b, q) /\ qj = (a, p)).
          { unfold mk_link in Hlmk.
            destruct (PortRefOrder.leb qi qj) eqn:Hle.
            - injection Hlmk as H1 H2. left. split.
              + symmetry. exact H1.
              + symmetry. exact H2.
            - injection Hlmk as H1 H2. right. split.
              + symmetry. exact H2.
              + symmetry. exact H1. }
          destruct Hends as [Hconj | Hconj].
          { (* qi = (a,p), qj = (b,q) *)
            destruct Hconj as [Hap_qi Hbq_qj].
            destruct qi as [a' p'].
            injection Hap_qi as Hea Hep. subst a' p'.
            destruct qj as [b' q'].
            injection Hbq_qj as Heb Hebq. subst b' q'.
            destruct Hqe1 as [Hqe1_ag Hqe1_bnd].
            destruct Hqe2 as [Hqe2_ag Hqe2_bnd].
            split.
            { exact Hqe1_ag. }
            split.
            { exact Hqe2_ag. }
            intros la lb Hal_a Hal_b.
            split.
            { exact (Hqe1_bnd la Hal_a). }
            exact (Hqe2_bnd lb Hal_b). }
          { (* qi = (b,q), qj = (a,p) *)
            destruct Hconj as [Hbq_qi Hap_qj].
            destruct qi as [b' q'].
            injection Hbq_qi as Heb Hebq. subst b' q'.
            destruct qj as [a' p'].
            injection Hap_qj as Hea Hep. subst a' p'.
            destruct Hqe2 as [Hqe2_ag Hqe2_bnd].
            destruct Hqe1 as [Hqe1_ag Hqe1_bnd].
            split.
            { exact Hqe2_ag. }
            split.
            { exact Hqe1_ag. }
            intros la lb Hal_a Hal_b.
            split.
            { exact (Hqe2_bnd la Hal_a). }
            exact (Hqe1_bnd lb Hal_b). }


  (* ==================== wf_ports ==================== *)
  - (* no port is an end of two distinct links *)
    intros pr l1 l2 Hl1 Hl2 Hneq.
    simpl in Hl1, Hl2.
    set (kept := map rwlink (filter Q2 (nt_links N))).
    set (fresh_l := map frlink (nt_links (ru_rhs r))).
    set (wire := wire_links A Ar N a1 a2 r).
    change (In l1 (kept ++ fresh_l ++ wire)) in Hl1.
    change (In l2 (kept ++ fresh_l ++ wire)) in Hl2.
    rewrite <- app_ass in Hl1, Hl2.
    apply (in_app_or (kept ++ fresh_l) wire l1) in Hl1.
    apply (in_app_or (kept ++ fresh_l) wire l2) in Hl2.
    destruct Hl1 as [Hl1kf|Hl1w].
    + (* l1 is kept/fresh *)
      apply (in_app_or kept fresh_l l1) in Hl1kf.
      destruct Hl1kf as [Hl1|Hl1].
      * (* l1 is N-origin *)
        {
          apply (In_map_inv rwlink (filter Q2 (nt_links N)) l1) in Hl1 as [l1n [Hl1n Hrw1]].
          apply (proj1 (filter_In Q2 l1n (nt_links N))) in Hl1n as [Hl1n' Hq1].
          apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l1n))
                                      (negb (link_incident_wire_bound A Ar a1 a2 r l1n)))) in Hq1.
          destruct Hq1 as [Hq1mm Hq1wb].
          assert (Hq1' : is_main_main_link a1 a2 l1n = false).
          { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 l1n)) Hq1mm). }
          assert (Hnw1 : link_incident_wire_bound A Ar a1 a2 r l1n = false).
          { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l1n)) Hq1wb). }
          destruct Hl2 as [Hl2kf|Hl2w].
          {
            (* l2 is kept/fresh *)
            apply (in_app_or kept fresh_l l2) in Hl2kf.
            destruct Hl2kf as [Hl2|Hl2].
            {
              (* l2 is N-origin: NN *)
              apply (In_map_inv rwlink (filter Q2 (nt_links N)) l2) in Hl2 as [l2n [Hl2n Hrw2]].
              apply (proj1 (filter_In Q2 l2n (nt_links N))) in Hl2n as [Hl2n' Hq2].
              apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l2n))
                                          (negb (link_incident_wire_bound A Ar a1 a2 r l2n)))) in Hq2.
              destruct Hq2 as [Hq2mm Hq2wb].
              assert (Hq2' : is_main_main_link a1 a2 l2n = false).
              { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 l2n)) Hq2mm). }
              assert (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false).
              { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l2n)) Hq2wb). }
              (* l1 <> l2 implies l1n <> l2n *)
              assert (Hneqn : l1n <> l2n).
              { intro Heq.
                apply Hneq.
                rewrite <- Hrw1, <- Hrw2.
                f_equal.
                exact Heq. }
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1n as [[x u] [y v]].
              destruct l2n as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((rw (x, u)), (rw (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x, u)), (rw (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((rw (x', u')), (rw (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x', u')), (rw (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = rw (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (x, u) (or_introl eq_refl) (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (x, u) (or_introl eq_refl) (y', v') (or_intror eq_refl) He1). }
              }
              { (* pr = rw (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (y, v) (or_intror eq_refl) (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_inj A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) ((x', u'), (y', v')) Hl1n' Hl2n' Hneqn Hq1' Hq2' Hnw1 Hnw2 (y, v) (or_intror eq_refl) (y', v') (or_intror eq_refl) He1). }
              }
            }
            {
              (* l2 is RHS-origin: NR *)
              apply (In_map_inv frlink (nt_links (ru_rhs r)) l2) in Hl2 as [l2r [Hl2r Hrw2]].
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1n as [[x u] [y v]].
              destruct l2r as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((rw (x, u)), (rw (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x, u)), (rw (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = rw (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (x, u) (or_introl eq_refl) ((x', u'), (y', v')) Hl2r (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (x, u) (or_introl eq_refl) ((x', u'), (y', v')) Hl2r (y', v') (or_intror eq_refl) He1). }
              }
              { (* pr = rw (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (y, v) (or_intror eq_refl) ((x', u'), (y', v')) Hl2r (x', u') (or_introl eq_refl) He1). }
                { rewrite <- He2 in He1.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x, u), (y, v)) Hl1n' Hq1' Hnw1 (y, v) (or_intror eq_refl) ((x', u'), (y', v')) Hl2r (y', v') (or_intror eq_refl) He1). }
              }
            }
          }
          {
            (* l2 is wire: NW *)
            unfold wire_links in Hl2w.
            apply (In_remove_dup_links _ _) in Hl2w.
            apply (proj1 (in_flat_map _ _ _)) in Hl2w.
            destruct Hl2w as [c [Hcin Hl2c]].
            simpl in Hl2c.
            assert (Hwl2 : wire_link A Ar N a1 a2 r c = Some l2).
            { change (In l2 (match wire_link A Ar N a1 a2 r c with
                          | None => nil
                          | Some l => l :: nil end)) in Hl2c.
              destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
              - simpl in Hl2c.
                destruct Hl2c as [Hpair | Hnil].
                * exact (f_equal (fun z => Some z) Hpair).
                * exfalso. apply Hnil.
              - simpl in Hl2c.
                inversion Hl2c. }
            intro Hends.
            destruct Hends as [He1 He2].
            rewrite <- Hrw1 in He1.
            assert (Hneqaa : a1 <> a2).
            { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
            apply (wire_end_not_in_kept A Ar N a1 a2 r Hneqaa Hwf Hconn Hrhs c Hcin l2 Hwl2 pr He2 l1n Hl1n' Hnw1).
            exact (proj1 (link_end_mk_link (rewire_link A Ar N a1 a2 r l1n) pr) He1).
          }
        }
      * (* l1 is RHS-origin *)
        {
          apply (In_map_inv frlink (nt_links (ru_rhs r)) l1) in Hl1 as [l1r [Hl1r Hrw1]].
          destruct Hl2 as [Hl2kf|Hl2w].
          {
            (* l2 is kept/fresh *)
            apply (in_app_or kept fresh_l l2) in Hl2kf.
            destruct Hl2kf as [Hl2|Hl2].
            {
              (* l2 is N-origin: RN *)
              apply (In_map_inv rwlink (filter Q2 (nt_links N)) l2) in Hl2 as [l2n [Hl2n Hrw2]].
              apply (proj1 (filter_In Q2 l2n (nt_links N))) in Hl2n as [Hl2n' Hq2].
              apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l2n))
                                          (negb (link_incident_wire_bound A Ar a1 a2 r l2n)))) in Hq2.
              destruct Hq2 as [Hq2mm Hq2wb].
              assert (Hq2' : is_main_main_link a1 a2 l2n = false).
              { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 l2n)) Hq2mm). }
              assert (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false).
              { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l2n)) Hq2wb). }
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1r as [[x u] [y v]].
              destruct l2n as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((rw (x', u')), (rw (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((rw (x', u')), (rw (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = freshen_pr (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (x', u') (or_introl eq_refl) ((x, u), (y, v)) Hl1r (x, u) (or_introl eq_refl) He2). }
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (y', v') (or_intror eq_refl) ((x, u), (y, v)) Hl1r (x, u) (or_introl eq_refl) He2). }
              }
              { (* pr = freshen_pr (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (x', u') (or_introl eq_refl) ((x, u), (y, v)) Hl1r (y, v) (or_intror eq_refl) He2). }
                { rewrite <- He1 in He2.
                  exact (rewire_endpoint_neq_fresh_link_end A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ((x', u'), (y', v')) Hl2n' Hq2' Hnw2 (y', v') (or_intror eq_refl) ((x, u), (y, v)) Hl1r (y, v) (or_intror eq_refl) He2). }
              }
            }
            {
              (* l2 is RHS-origin: RR *)
              apply (In_map_inv frlink (nt_links (ru_rhs r)) l2) in Hl2 as [l2r [Hl2r Hrw2]].
              (* l1 <> l2 implies l1r <> l2r *)
              assert (Hneqr : l1r <> l2r).
              { intro Heq.
                apply Hneq.
                rewrite <- Hrw1, <- Hrw2.
                f_equal.
                exact Heq. }
              intro Hends.
              destruct Hends as [He1 He2].
              rewrite <- Hrw1 in He1.
              rewrite <- Hrw2 in He2.
              destruct l1r as [[x u] [y v]].
              destruct l2r as [[x' u'] [y' v']].
              simpl in He1, He2.
              (* The ends of a canonical link are its two endpoints:
                 [link_end_mk_link] transfers endpoint membership from
                 the canonical link to the raw endpoint pair. *)
              assert (He1e : link_end ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x, u)), (freshen_pr A N (y, v))) pr)).
                destruct He1 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              assert (He2e : link_end ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr).
              { apply (proj1 (link_end_mk_link ((freshen_pr A N (x', u')), (freshen_pr A N (y', v'))) pr)).
                destruct He2 as [H|H].
                - exact (or_introl H).
                - exact (or_intror H). }
              simpl in He1e, He2e.
              clear He1 He2.
              destruct He1e as [He1|He1].
              { (* pr = freshen_pr (x, u) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (x, u) (x', u')) in He1.
                  injection He1 as Hx Hu. subst x. subst u.
                  apply (wf_ports Hrhs (x', u') ((x', u'), (y, v)) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_introl eq_refl). }
                  { exact (or_introl eq_refl). } }
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (x, u) (y', v')) in He1.
                  injection He1 as Hx Hu. subst x. subst u.
                  apply (wf_ports Hrhs (y', v') ((y', v'), (y, v)) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_introl eq_refl). }
                  { exact (or_intror eq_refl). } }
              }
              { (* pr = freshen_pr (y, v) *)
                destruct He2e as [He2|He2].
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (y, v) (x', u')) in He1.
                  injection He1 as Hx Hy. subst y. subst v.
                  apply (wf_ports Hrhs (x', u') ((x, u), (x', u')) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_intror eq_refl). }
                  { exact (or_introl eq_refl). } }
                { rewrite <- He2 in He1.
                  apply (freshen_pr_inj A N (y, v) (y', v')) in He1.
                  injection He1 as Hx Hy. subst y. subst v.
                  apply (wf_ports Hrhs (y', v') ((x, u), (y', v')) ((x', u'), (y', v')) Hl1r Hl2r Hneqr).
                  split.
                  { exact (or_intror eq_refl). }
                  { exact (or_intror eq_refl). } }
              }
            }
          }
          {
            (* l2 is wire: RW *)
            unfold wire_links in Hl2w.
            apply (In_remove_dup_links _ _) in Hl2w.
            apply (proj1 (in_flat_map _ _ _)) in Hl2w.
            destruct Hl2w as [c [Hcin Hl2c]].
            simpl in Hl2c.
            assert (Hwl2 : wire_link A Ar N a1 a2 r c = Some l2).
            { change (In l2 (match wire_link A Ar N a1 a2 r c with
                          | None => nil
                          | Some l => l :: nil end)) in Hl2c.
              destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
              - simpl in Hl2c.
                destruct Hl2c as [Hpair | Hnil].
                * exact (f_equal (fun z => Some z) Hpair).
                * exfalso. apply Hnil.
              - simpl in Hl2c.
                inversion Hl2c. }
            intro Hends.
            destruct Hends as [He1 He2].
            rewrite <- Hrw1 in He1.
            apply (wire_end_not_fresh A Ar N a1 a2 r Hwf Hrhs Hconn c l2 Hwl2 pr He2 l1r Hl1r).
            exact (proj1 (link_end_mk_link ((freshen_pr A N (fst l1r)), (freshen_pr A N (snd l1r))) pr) He1).
          }
        }
    + (* l1 is wire *)
      unfold wire_links in Hl1w.
      apply (In_remove_dup_links _ _) in Hl1w.
      apply (proj1 (in_flat_map _ _ _)) in Hl1w.
      destruct Hl1w as [c1 [Hc1in Hc1c]].
      simpl in Hc1c.
      assert (Hwl1 : wire_link A Ar N a1 a2 r c1 = Some l1).
      { change (In l1 (match wire_link A Ar N a1 a2 r c1 with
                    | None => nil
                    | Some l => l :: nil end)) in Hc1c.
        destruct (wire_link A Ar N a1 a2 r c1) as [l'|] eqn:Hwl0.
        - simpl in Hc1c.
          destruct Hc1c as [Hpair | Hnil].
          * exact (f_equal (fun z => Some z) Hpair).
          * exfalso. apply Hnil.
        - simpl in Hc1c.
          inversion Hc1c. }
      destruct Hl2 as [Hl2kf|Hl2w].
      {
        (* l2 is kept/fresh *)
        apply (in_app_or kept fresh_l l2) in Hl2kf.
        destruct Hl2kf as [Hl2|Hl2].
        {
          (* l2 is N-origin: WN *)
          apply (In_map_inv rwlink (filter Q2 (nt_links N)) l2) in Hl2 as [l2n [Hl2n Hrw2]].
          apply (proj1 (filter_In Q2 l2n (nt_links N))) in Hl2n as [Hl2n' Hq2].
          apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 l2n))
                                      (negb (link_incident_wire_bound A Ar a1 a2 r l2n)))) in Hq2.
          destruct Hq2 as [Hq2mm Hq2wb].
          assert (Hnw2 : link_incident_wire_bound A Ar a1 a2 r l2n = false).
          { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r l2n)) Hq2wb). }
          intro Hends.
          destruct Hends as [He1 He2].
          rewrite <- Hrw2 in He2.
          assert (Hneqaa : a1 <> a2).
          { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
          apply (wire_end_not_in_kept A Ar N a1 a2 r Hneqaa Hwf Hconn Hrhs c1 Hc1in l1 Hwl1 pr He1 l2n Hl2n' Hnw2).
          exact (proj1 (link_end_mk_link (rewire_link A Ar N a1 a2 r l2n) pr) He2).
        }
        {
          (* l2 is RHS-origin: WR *)
          apply (In_map_inv frlink (nt_links (ru_rhs r)) l2) in Hl2 as [l2r [Hl2r Hrw2]].
          intro Hends.
          destruct Hends as [He1 He2].
          rewrite <- Hrw2 in He2.
          apply (wire_end_not_fresh A Ar N a1 a2 r Hwf Hrhs Hconn c1 l1 Hwl1 pr He1 l2r Hl2r).
          exact (proj1 (link_end_mk_link ((freshen_pr A N (fst l2r)), (freshen_pr A N (snd l2r))) pr) He2).
        }
      }
      {
        (* l2 is wire: WW *)
        unfold wire_links in Hl2w.
        apply (In_remove_dup_links _ _) in Hl2w.
        apply (proj1 (in_flat_map _ _ _)) in Hl2w.
        destruct Hl2w as [c2 [Hc2in Hl2c]].
        simpl in Hl2c.
        assert (Hwl2 : wire_link A Ar N a1 a2 r c2 = Some l2).
        { change (In l2 (match wire_link A Ar N a1 a2 r c2 with
                      | None => nil
                      | Some l => l :: nil end)) in Hl2c.
          destruct (wire_link A Ar N a1 a2 r c2) as [l'|] eqn:Hwl0.
          - simpl in Hl2c.
            destruct Hl2c as [Hpair | Hnil].
            * exact (f_equal (fun z => Some z) Hpair).
            * exfalso. apply Hnil.
          - simpl in Hl2c.
            inversion Hl2c. }
        intro Hends.
        destruct Hends as [He1 He2].
        assert (Hneqaa : a1 <> a2).
        { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
        apply (wire_links_disjoint_ends A Ar N a1 a2 r Hneqaa Hwf Hrhs Hconn c1 c2 Hc1in Hc2in l1 l2 Hwl1 Hwl2 Hneq pr He1).
        exact He2.
      }
  (* ==================== wf_canonical ==================== *)
  - (* every link is stored in canonical (mk_link) orientation *)
    intros l Hl.
    simpl in Hl.
    set (kept := map rwlink (filter Q2 (nt_links N))).
    set (fresh_l := map frlink (nt_links (ru_rhs r))).
    set (wire := wire_links A Ar N a1 a2 r).
    change (In l (kept ++ fresh_l ++ wire)) in Hl.
    rewrite <- app_ass in Hl.
    apply (in_app_or (kept ++ fresh_l) wire l) in Hl.
    destruct Hl as [Hl12 | Hlw].
    + (* kept/fresh: rwlink and frlink are mk_link, hence idempotent *)
      apply (in_app_or kept fresh_l l) in Hl12.
      destruct Hl12 as [Hl|Hl].
      { apply (In_map_inv rwlink (filter Q2 (nt_links N)) l) in Hl as [lk [Hlk Hrw]].
        subst l.
        symmetry.
        destruct lk as [[x u] [y v]].
        exact (mk_link_idempotent (rw (x, u)) (rw (y, v))). }
      { apply (In_map_inv frlink (nt_links (ru_rhs r)) l) in Hl as [lk [Hlk Hrw]].
        subst l.
        symmetry.
        destruct lk as [[x u] [y v]].
        exact (mk_link_idempotent (freshen_pr A N (x, u)) (freshen_pr A N (y, v))). }
    + (* wire: a materialized wire link is a mk_link, hence idempotent *)
      unfold wire_links in Hlw.
      apply (In_remove_dup_links _ _) in Hlw.
      apply (proj1 (in_flat_map _ _ _)) in Hlw.
      destruct Hlw as [c [Hcin Hlc]].
      simpl in Hlc.
      destruct (wire_link A Ar N a1 a2 r c) as [lw|] eqn:Hwl.
      { (* Some lw: l = lw, a materialized wire link *)
        change (In l (lw :: nil)) in Hlc.
        destruct Hlc as [Hl|Hl].
        { subst l.
          exact (wire_link_canonical A Ar N a1 a2 r c lw Hwl). }
        { exfalso. apply Hl. }
      }
      { (* None: l is not in nil *)
        change (In l nil) in Hlc.
        inversion Hlc.
      }
(* ==================== wf_ends ==================== *)
  - (* the two ends of each link differ *)
    intros l Hl.
    simpl in Hl.
    set (kept := map rwlink (filter Q2 (nt_links N))).
    set (fresh_l := map frlink (nt_links (ru_rhs r))).
    set (wire := wire_links A Ar N a1 a2 r).
    change (In l (kept ++ fresh_l ++ wire)) in Hl.
    rewrite <- app_ass in Hl.
    apply (in_app_or (kept ++ fresh_l) wire l) in Hl.
    destruct Hl as [Hl12 | Hlw].
    + (* kept/fresh *)
      apply (in_app_or kept fresh_l l) in Hl12.
      destruct Hl12 as [Hl|Hl].
      { (* N-origin: the two ends of a non-main–main link of N rewire apart *)
        apply (In_map_inv rwlink (filter Q2 (nt_links N)) l) in Hl as [ln [Hln Hrw]].
        apply (proj1 (filter_In Q2 ln (nt_links N))) in Hln as [Hln' Hq].
        apply (proj1 (andb_true_iff (negb (is_main_main_link a1 a2 ln))
                                    (negb (link_incident_wire_bound A Ar a1 a2 r ln)))) in Hq.
        destruct Hq as [Hqmm Hqwb].
        assert (Hq' : is_main_main_link a1 a2 ln = false).
        { exact (proj1 (negb_true_iff (is_main_main_link a1 a2 ln)) Hqmm). }
        assert (Hnw : link_incident_wire_bound A Ar a1 a2 r ln = false).
        { exact (proj1 (negb_true_iff (link_incident_wire_bound A Ar a1 a2 r ln)) Hqwb). }
        intro Heq.
        rewrite <- Hrw in Heq.
        change (fst (mk_link (rw (fst ln)) (rw (snd ln)))
               = snd (mk_link (rw (fst ln)) (rw (snd ln)))) in Heq.
        (* Heq equates the two ends of the canonical link mk_link (rw (fst ln))
           (rw (snd ln)): whichever orientation, the raw rewired ends coincide. *)
        destruct (PortRefOrder.leb (rw (fst ln)) (rw (snd ln))) eqn:Hleb.
        - rewrite (mk_link_leb_true (rw (fst ln)) (rw (snd ln)) Hleb) in Heq.
          simpl in Heq.
          exact (rewire_endpoint_distinct_ends A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ln Hln' Hq' Hnw Heq).
        - rewrite (mk_link_leb_false (rw (fst ln)) (rw (snd ln)) Hleb) in Heq.
          simpl in Heq.
          symmetry in Heq.
          exact (rewire_endpoint_distinct_ends A Ar N a1 a2 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn ln Hln' Hq' Hnw Heq). }
      { (* RHS-origin: freshening is injective, so the distinct ends of a RHS link stay distinct *)
        apply (In_map_inv frlink (nt_links (ru_rhs r)) l) in Hl as [lr [Hlr Hrw]].
        intro Heq.
        rewrite <- Hrw in Heq.
        change (fst (mk_link (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)))
               = snd (mk_link (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)))) in Heq.
        (* Heq equates the two ends of the canonical link mk_link (freshen (fst lr))
           (freshen (snd lr)): whichever orientation, the raw freshened ends coincide. *)
        destruct (PortRefOrder.leb (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr))) eqn:Hleb.
        - rewrite (mk_link_leb_true (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)) Hleb) in Heq.
          simpl in Heq.
          apply (freshen_pr_inj A N (fst lr) (snd lr)) in Heq.
          exact (wf_ends Hrhs lr Hlr Heq).
        - rewrite (mk_link_leb_false (freshen_pr A N (fst lr)) (freshen_pr A N (snd lr)) Hleb) in Heq.
          simpl in Heq.
          symmetry in Heq.
          apply (freshen_pr_inj A N (fst lr) (snd lr)) in Heq.
          exact (wf_ends Hrhs lr Hlr Heq). }
    + (* l is a wire link: its two ends are distinct by construction *)
      unfold wire_links in Hlw.
      apply (In_remove_dup_links _ _) in Hlw.
      apply (proj1 (in_flat_map _ _ _)) in Hlw.
      destruct Hlw as [c [Hcin Hlc]].
      simpl in Hlc.
      assert (Hwl : wire_link A Ar N a1 a2 r c = Some l).
      { change (In l (match wire_link A Ar N a1 a2 r c with
                    | None => nil
                    | Some l => l :: nil end)) in Hlc.
        destruct (wire_link A Ar N a1 a2 r c) as [l'|] eqn:Hwl0.
        - simpl in Hlc.
          destruct Hlc as [Hpair | Hnil].
          * exact (f_equal (fun z => Some z) Hpair).
          * exfalso. apply Hnil.
        - simpl in Hlc.
          inversion Hlc. }
      assert (Hneqaa : a1 <> a2).
      { unfold is_active_pair in Hap. destruct Hap as [Hneqaa _]. exact Hneqaa. }
      exact (wire_link_ends_distinct A Ar N a1 a2 r Hneqaa Hwf Hconn Hrhs c Hcin l Hwl).
Qed.

(** A link of [N] whose two ends sit on agents other than [a] and [b] is kept
    unchanged by [raw_splice N a b r]: it is not the main–main link (so it
    survives the filter) and both of its endpoints are off the boundary (so
    [rewire_endpoint_kept] leaves them fixed). This is the link-level form of
    the disjointness preservation. *)
Lemma raw_splice_link_kept (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) (r : Rule A)
      (l : port_ref * port_ref)
      (Hl : In l (nt_links N))
      (Hnotmm : is_main_main_link a b l = false)
      (Hend : forall e, link_end l e -> agent_of e <> a /\ agent_of e <> b)
      (Hwf : well_formed A Ar N) :
  In l (nt_links (raw_splice A Ar N a b r)).
Proof.
  change (In l (splice_links A Ar N a b r)).
  unfold splice_links.
  apply in_or_app. left.
  (* rewire_link l = l: both endpoints are off the boundary. *)
  assert (Hrw : rewire_link A Ar N a b r l = l).
  { unfold rewire_link.
    assert (Hf : rewire_endpoint A Ar N a b r (fst l) = fst l).
    { destruct (fst l) as [x p] eqn:Hfl.
      assert (Hle : link_end l (x, p)). { left. exact Hfl. }
      apply (rewire_endpoint_kept A Ar N a b r x p).
      + apply (not_true_is_false (Nat.eqb x a)).
        intro Heq.
        apply (proj1 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x a)) in Heq. exact Heq.
      + apply (not_true_is_false (Nat.eqb x b)).
        intro Heq.
        apply (proj2 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x b)) in Heq. exact Heq. }
    assert (Hs : rewire_endpoint A Ar N a b r (snd l) = snd l).
    { destruct (snd l) as [x p] eqn:Hsl.
      assert (Hle : link_end l (x, p)). { right. exact Hsl. }
      apply (rewire_endpoint_kept A Ar N a b r x p).
      + apply (not_true_is_false (Nat.eqb x a)).
        intro Heq.
        apply (proj1 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x a)) in Heq. exact Heq.
      + apply (not_true_is_false (Nat.eqb x b)).
        intro Heq.
        apply (proj2 (Hend (x, p) Hle)).
        apply (proj1 (Nat.eqb_eq x b)) in Heq. exact Heq. }
    rewrite Hf, Hs.
    destruct l as [[x1 p1] [x2 p2]]. reflexivity. }
  (* l is not incident to a wire-boundary port: both endpoints are off a/b. *)
  assert (Hnw : link_incident_wire_bound A Ar a b r l = false).
  { destruct l as [[x1 p1] [x2 p2]].
    unfold link_incident_wire_bound, is_wire_bound_pos, bound_pos_of.
    simpl.
    assert (Hle1 : link_end ((x1, p1), (x2, p2)) (x1, p1)). { simpl. left. reflexivity. }
    assert (Hle2 : link_end ((x1, p1), (x2, p2)) (x2, p2)). { simpl. right. reflexivity. }
    assert (Hx1a : Nat.eqb x1 a = false).
    { apply (not_true_is_false (Nat.eqb x1 a)).
      intro Heq.
      apply (proj1 (Hend (x1, p1) Hle1)).
      apply (proj1 (Nat.eqb_eq x1 a)) in Heq. exact Heq. }
    assert (Hx1b : Nat.eqb x1 b = false).
    { apply (not_true_is_false (Nat.eqb x1 b)).
      intro Heq.
      apply (proj2 (Hend (x1, p1) Hle1)).
      apply (proj1 (Nat.eqb_eq x1 b)) in Heq. exact Heq. }
    assert (Hx2a : Nat.eqb x2 a = false).
    { apply (not_true_is_false (Nat.eqb x2 a)).
      intro Heq.
      apply (proj1 (Hend (x2, p2) Hle2)).
      apply (proj1 (Nat.eqb_eq x2 a)) in Heq. exact Heq. }
    assert (Hx2b : Nat.eqb x2 b = false).
    { apply (not_true_is_false (Nat.eqb x2 b)).
      intro Heq.
      apply (proj2 (Hend (x2, p2) Hle2)).
      apply (proj1 (Nat.eqb_eq x2 b)) in Heq. exact Heq. }
    rewrite Hx1a, Hx1b, Hx2a, Hx2b.
    simpl. reflexivity. }
  (* l survives the filter: it is a link of N, not the main–main link,
     and not incident to a wire-boundary port. The kept map canonicalizes
     each rewire; on [l] itself this is the identity, since [l] is
     canonical ([wf_canonical]) and [rewire_link l = l]. *)
  set (F := fun l => mk_link (fst (rewire_link A Ar N a b r l))
                          (snd (rewire_link A Ar N a b r l))).
  assert (HF : F l = l).
  { change (mk_link (fst (rewire_link A Ar N a b r l))
                  (snd (rewire_link A Ar N a b r l)) = l).
    rewrite Hrw.
    rewrite <- (wf_canonical Hwf l Hl).
    reflexivity. }
  rewrite <- HF.
  apply (In_map F
         (filter (fun l => negb (is_main_main_link a b l)
                     && negb (link_incident_wire_bound A Ar a b r l))
                (nt_links N)) l).
  apply (proj2 (filter_In (fun l => negb (is_main_main_link a b l)
                                && negb (link_incident_wire_bound A Ar a b r l))
                            l (nt_links N))).
  split.
  - exact Hl.
  - change (negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r l) = true).
    apply (proj2 (andb_true_iff _ _)).
    split.
    + apply (proj2 (negb_true_iff _)). exact Hnotmm.
    + apply (proj2 (negb_true_iff _)). exact Hnw.
Qed.

(** Reducing an active pair ([a], [b]) leaves every OTHER active pair intact:
    if ([c], [d]) is an active pair of [N] disjoint from ([a], [b]), then
    ([c], [d]) is still an active pair of [raw_splice N a b r] — the agents
    [c], [d] and their main link are untouched by the splice, which only
    removes ([a], [b]) and rewires links incident to the pair's boundary.
    Concrete (same ids), no isomorphism needed. This disjointness-driven
    preservation gates the commuting lemma. *)
Lemma raw_splice_pres_pair (A : Type) (Ar : A -> nat) (N : Net A) (a b c d : nat) (r : Rule A)
      (Hwf : well_formed A Ar N)
      (Hap_ab : is_active_pair A Ar N a b)
      (Hap_cd : is_active_pair A Ar N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d) :
  is_active_pair A Ar (raw_splice A Ar N a b r) c d.
Proof.
  set (M := raw_splice A Ar N a b r).
  unfold is_active_pair.
  destruct Hap_cd as [Hcd_neq [Hc_ag [Hd_ag Hcd_link]]].
  destruct Hdisj as [Hac [Had [Hbc Hbd]]].
  refine (conj Hcd_neq (conj _ (conj _ _))).
  - (* has_agent M c: c is an agent of N, c <> a, c <> b, so it survives. *)
    apply (proj2 (has_agent_In A M c)).
    change (In c (map fst (splice_agents A N a b r))).
    unfold splice_agents.
    rewrite map_app.
    apply in_or_app. left.
    apply (proj2 (in_map_iff (fun p : nat * A => fst p)
           (filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)) c)).
    apply (proj1 (has_agent_In A N c)) in Hc_ag.
    apply (proj1 (in_map_iff (fun p : nat * A => fst p) (nt_agents N) c)) in Hc_ag.
    destruct Hc_ag as [p [Hpc Hin]].
    exists p.
    split.
    + exact Hpc.
    + apply (proj2 (filter_In (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) p (nt_agents N))).
      split.
      * exact Hin.
      * { rewrite Hpc.
          change (negb (Nat.eqb c a) && negb (Nat.eqb c b) = true).
          apply (proj2 (andb_true_iff _ _)); split.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb c a) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq c a)) in Hb.
              exfalso.
              apply Hac. symmetry. exact Hb.
            + reflexivity.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb c b) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq c b)) in Hb.
              exfalso.
              apply Hbc. symmetry. exact Hb.
            + reflexivity. }
  - (* has_agent M d: symmetric. *)
    apply (proj2 (has_agent_In A M d)).
    change (In d (map fst (splice_agents A N a b r))).
    unfold splice_agents.
    rewrite map_app.
    apply in_or_app. left.
    apply (proj2 (in_map_iff (fun p : nat * A => fst p)
           (filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)) d)).
    apply (proj1 (has_agent_In A N d)) in Hd_ag.
    apply (proj1 (in_map_iff (fun p : nat * A => fst p) (nt_agents N) d)) in Hd_ag.
    destruct Hd_ag as [p [Hpd Hin]].
    exists p.
    split.
    + exact Hpd.
    + apply (proj2 (filter_In (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) p (nt_agents N))).
      split.
      * exact Hin.
      * { rewrite Hpd.
          change (negb (Nat.eqb d a) && negb (Nat.eqb d b) = true).
          apply (proj2 (andb_true_iff _ _)); split.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb d a) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq d a)) in Hb.
              exfalso.
              apply Had. symmetry. exact Hb.
            + reflexivity.
          - apply (proj2 (negb_true_iff _)).
            destruct (Nat.eqb d b) eqn:Hb.
            + apply (proj1 (Nat.eqb_eq d b)) in Hb.
              exfalso.
              apply Hbd. symmetry. exact Hb.
            + reflexivity. }
  - (* has_link M (c,0) (d,0): the main link of (c,d) survives unchanged. *)
    unfold has_link in Hcd_link.
    destruct Hcd_link as [Hl|Hl].
    + (* l = ((c,0),(d,0)) is a link of N. *)
      left.
      assert (Hca_f : Nat.eqb c a = false). { destruct (Nat.eqb c a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c a)) in Hb. apply Hac. symmetry. exact Hb. - reflexivity. }
      assert (Hdb_f : Nat.eqb d b = false). { destruct (Nat.eqb d b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d b)) in Hb. apply Hbd. symmetry. exact Hb. - reflexivity. }
      assert (Hcb_f : Nat.eqb c b = false). { destruct (Nat.eqb c b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c b)) in Hb. apply Hbc. symmetry. exact Hb. - reflexivity. }
      assert (Hda_f : Nat.eqb d a = false). { destruct (Nat.eqb d a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d a)) in Hb. apply Had. symmetry. exact Hb. - reflexivity. }
      assert (Hnotmm : is_main_main_link a b ((c, 0), (d, 0)) = false).
      { unfold is_main_main_link. cbn.
        rewrite Hca_f, Hdb_f, Hcb_f, Hda_f.
        simpl. reflexivity. }
      assert (Hend : forall e, link_end ((c, 0), (d, 0)) e -> agent_of e <> a /\ agent_of e <> b).
      { intros e He.
        destruct He as [He|He].
        - rewrite <- He. split.
          + intro H. apply Hac. symmetry. exact H.
          + intro H. apply Hbc. symmetry. exact H.
        - rewrite <- He. split.
          + intro H. apply Had. symmetry. exact H.
          + intro H. apply Hbd. symmetry. exact H. }
      exact (raw_splice_link_kept A Ar N a b r ((c, 0), (d, 0)) Hl Hnotmm Hend Hwf).
    + (* l = ((d,0),(c,0)) is a link of N. *)
      right.
      assert (Hca_f : Nat.eqb c a = false). { destruct (Nat.eqb c a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c a)) in Hb. apply Hac. symmetry. exact Hb. - reflexivity. }
      assert (Hdb_f : Nat.eqb d b = false). { destruct (Nat.eqb d b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d b)) in Hb. apply Hbd. symmetry. exact Hb. - reflexivity. }
      assert (Hcb_f : Nat.eqb c b = false). { destruct (Nat.eqb c b) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq c b)) in Hb. apply Hbc. symmetry. exact Hb. - reflexivity. }
      assert (Hda_f : Nat.eqb d a = false). { destruct (Nat.eqb d a) eqn:Hb. - exfalso. apply (proj1 (Nat.eqb_eq d a)) in Hb. apply Had. symmetry. exact Hb. - reflexivity. }
      assert (Hnotmm : is_main_main_link a b ((d, 0), (c, 0)) = false).
      { unfold is_main_main_link. cbn.
        rewrite Hca_f, Hdb_f, Hcb_f, Hda_f.
        simpl. reflexivity. }
      assert (Hend : forall e, link_end ((d, 0), (c, 0)) e -> agent_of e <> a /\ agent_of e <> b).
      { intros e He.
        destruct He as [He|He].
        - rewrite <- He. split.
          + intro H. apply Had. symmetry. exact H.
          + intro H. apply Hbd. symmetry. exact H.
        - rewrite <- He. split.
          + intro H. apply Hac. symmetry. exact H.
          + intro H. apply Hbc. symmetry. exact H. }
      exact (raw_splice_link_kept A Ar N a b r ((d, 0), (c, 0)) Hl Hnotmm Hend Hwf).
Qed.

(** Reducing one active pair ([a], [b]) leaves every other active pair
    ([c], [d]) intact, up to the isomorphism by which the reduction's target
    [N'] represents the raw splice of [N] at ([a], [b]) with [r]. This is the
    step-level form of [raw_splice_pres_pair]: a [step] is exactly a raw
    splice plus an isomorphism, so we state the preservation in terms of the
    raw splice [raw_splice N a b r] and the isomorphism [Hiso] to [N']
    (rather than the [step] inductive, which hides which pair was fired).
    The preserved pair in [N'] is ([ni_map Hiso c], [ni_map Hiso d]): the
    isomorphism's map carries the surviving agents ([c], [d]) to their images
    in [N']. (Injectivity of the map on the raw splice's agents is available
    to callers directly from [ni_inj Hiso].) Uses [net_iso_pres_active_pair]. *)
Lemma step_preserves_pair (A : Type) (S : System A) (N N' : Net A)
      (a b c d : nat) (r : Rule A)
      (Hiso : net_iso A (sys_arity S) (raw_splice A (sys_arity S) N a b r) N')
      (Hwf : well_formed A (sys_arity S) N)
      (Hap_ab : is_active_pair A (sys_arity S) N a b)
      (Hap_cd : is_active_pair A (sys_arity S) N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d) :
  is_active_pair A (sys_arity S) N' (ni_map Hiso c) (ni_map Hiso d).
Proof.
  set (Ar := sys_arity S).
  apply (net_iso_pres_active_pair A Ar (raw_splice A Ar N a b r) N' Hiso c d).
  apply (raw_splice_pres_pair A Ar N a b c d r Hwf Hap_ab Hap_cd Hdisj).
Qed.

(* Helper: filtering a list by a predicate that keeps every occurrence of
   [p] does not change the lookup of [p]. Used by [raw_splice_pres_label]. *)
Lemma filter_lookup_kept (A : Type) (p : nat) (l : list (nat * A)) (P : (nat * A) -> bool)
      (Hkeep : forall la, P (p, la) = true) :
  agent_label_lookup A p (filter P l) = agent_label_lookup A p l.
Proof.
  induction l as [| (id, la) rest IH].
  - reflexivity.
  - destruct (Nat.eqb id p) eqn:Hb.
    + (* id = p: both lookups return Some la. *)
      apply (Nat.eqb_eq id p) in Hb. subst id.
      assert (Hfilt : filter P ((p, la) :: rest) = (p, la) :: filter P rest).
      { change ((if P (p, la) then (p, la) :: filter P rest else filter P rest)
                = (p, la) :: filter P rest).
        rewrite (Hkeep la).
        simpl.
        reflexivity. }
      rewrite Hfilt.
      assert (HL : agent_label_lookup A p ((p, la) :: filter P rest) = Some la).
      { change ((if Nat.eqb p p then Some la else agent_label_lookup A p (filter P rest))
                = Some la).
        assert (Htt : Nat.eqb p p = true). { apply (proj2 (Nat.eqb_eq p p)). reflexivity. }
        rewrite Htt. simpl. reflexivity. }
      assert (HR : agent_label_lookup A p ((p, la) :: rest) = Some la).
      { change ((if Nat.eqb p p then Some la else agent_label_lookup A p rest)
                = Some la).
        assert (Htt : Nat.eqb p p = true). { apply (proj2 (Nat.eqb_eq p p)). reflexivity. }
        rewrite Htt. simpl. reflexivity. }
      rewrite HL, HR.
      reflexivity.
    + (* id <> p: both lookups skip the head. Hb : (id =? p) = false. *)
      destruct (P (id, la)) eqn:HP.
      * (* P (id, la) = true: filter keeps (id, la); the lookup of p skips it. *)
        assert (Hfilt : filter P ((id, la) :: rest) = (id, la) :: filter P rest).
        { change ((if P (id, la) then (id, la) :: filter P rest else filter P rest)
                  = (id, la) :: filter P rest).
          rewrite HP. simpl. reflexivity. }
        rewrite Hfilt.
        assert (HL : agent_label_lookup A p ((id, la) :: filter P rest)
                   = agent_label_lookup A p (filter P rest)).
        { change ((if Nat.eqb id p then Some la else agent_label_lookup A p (filter P rest))
                  = agent_label_lookup A p (filter P rest)).
          rewrite Hb. simpl. reflexivity. }
        assert (HR : agent_label_lookup A p ((id, la) :: rest)
                   = agent_label_lookup A p rest).
        { change ((if Nat.eqb id p then Some la else agent_label_lookup A p rest)
                  = agent_label_lookup A p rest).
          rewrite Hb. simpl. reflexivity. }
        rewrite HL, HR.
        exact IH.
      * (* P (id, la) = false: filter drops (id, la). *)
        assert (Hfilt : filter P ((id, la) :: rest) = filter P rest).
        { change ((if P (id, la) then (id, la) :: filter P rest else filter P rest)
                  = filter P rest).
          rewrite HP. simpl. reflexivity. }
        rewrite Hfilt.
        assert (HR : agent_label_lookup A p ((id, la) :: rest)
                   = agent_label_lookup A p rest).
        { change ((if Nat.eqb id p then Some la else agent_label_lookup A p rest)
                  = agent_label_lookup A p rest).
          rewrite Hb. simpl. reflexivity. }
        rewrite HR.
        exact IH.
Qed.

(** [raw_splice] preserves the label of any agent other than the fired pair:
    if [p] is an agent of [N] with [p <> a] and [p <> b], its label in
    [raw_splice N a b r] is the same as in [N] (the surviving agent is kept
    verbatim, and the freshened RHS ids are disjoint from [N]'s). *)
Lemma raw_splice_pres_label (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) (r : Rule A) (p : nat)
      (Hpna : p <> a) (Hpnb : p <> b) (Hp : has_agent A N p) :
  agent_label A (raw_splice A Ar N a b r) p = agent_label A N p.
Proof.
  unfold agent_label, raw_splice, splice_agents.
  set (P := fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b)).
  set (fresh := fun q : nat * A => (fresh_id A N (fst q), snd q)).
  change (agent_label_lookup A p (filter P (nt_agents N) ++ map fresh (nt_agents (ru_rhs r)))
          = agent_label_lookup A p (nt_agents N)).
  rewrite (agent_label_lookup_app A p (filter P (nt_agents N)) (map fresh (nt_agents (ru_rhs r)))).
  (* The filtered lookup equals the N lookup (P keeps every occurrence of p). *)
  assert (Hkeep : forall la, P (p, la) = true).
  { intros la.
    change (negb (Nat.eqb p a) && negb (Nat.eqb p b) = true).
    apply (proj2 (andb_true_iff _ _)); split.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb p a) eqn:Hb.
      + apply (proj1 (Nat.eqb_eq p a)) in Hb.
        exfalso. apply Hpna. exact Hb.
      + reflexivity.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb p b) eqn:Hb.
      + apply (proj1 (Nat.eqb_eq p b)) in Hb.
        exfalso. apply Hpnb. exact Hb.
      + reflexivity. }
  assert (Hfilt : agent_label_lookup A p (filter P (nt_agents N)) = agent_label_lookup A p (nt_agents N)).
  { exact (filter_lookup_kept A p (nt_agents N) P Hkeep). }
  (* The N lookup is Some (p is an agent of N), so the match takes the Some
     branch and the result is the N lookup itself. *)
  destruct (agent_label_lookup A p (nt_agents N)) as [la|] eqn:Hn.
  - rewrite Hfilt.
    simpl.
    reflexivity.
  - exfalso.
    apply (proj1 (has_agent_In A N p)) in Hp.
    apply (agent_label_In_map A p (nt_agents N)) in Hp.
    change (agent_label_lookup A p (nt_agents N) <> None) in Hp.
    apply Hp.
    exact Hn.
Qed.

(** The agent population of [raw_splice N a b r] is, up to permutation, the
    agents of [N] other than [a] and [b] followed by the freshened agents of
    the RHS of [r]: the fired pair's agents are removed and replaced by the
    (freshened) RHS agents, every other agent is preserved. *)
Lemma raw_splice_pres_agent (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat) (r : Rule A) :
  Permutation (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)
                ++ map (fun p : nat * A => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)))
          (nt_agents (raw_splice A Ar N a b r)).
Proof.
  unfold raw_splice, splice_agents.
  apply Permutation_refl.
Qed.
