(**
 * SpliceWf — the [well_formed] preservation for [raw_splice].
 *
 * One concern: that [raw_splice] (in [RawSplice]) preserves well-formedness —
 * the [raw_splice_wf] law, proved by discharging each conjunct of
 * [well_formed] ([wf_ids], [wf_links], [wf_ports], [wf_canonical],
 * [wf_ends]) in turn.
 *
 * This is the concrete proof of the splice well-formedness law that the
 * [NetSig] interface requires (task #69, B.1).
 *
 * This module sits between [Splice] and [SpliceProps] in the
 * {@ docs/design.md} layout: it depends on [Splice] (and through it on
 * [Net], [NetIso], [Freshen] and [Agent]) and is depended on by
 * [SpliceProps] (which re-[Export]s it) and, through that, by [Step],
 * [Commutation], [Rewrite] and [ListNet].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Sorting.Permutation.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.INet.Freshen.
Require Import LamaGraph.INet.Splice.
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

(** [raw_splice] preserves well-formedness: splicing a rule [r] at an active
    pair [a1, a2] of a well-formed net [N] (whose RHS is well-formed and whose
    connection is valid) yields a well-formed net. Proved by discharging each
    conjunct of [well_formed] in turn. This is the concrete discharge of the
    [NetSig.splice_wf] law. *)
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

(** [splice_at] preserves well-formedness (65-S1b): it is isomorphic to
    [raw_splice] ([splice_at_iso]) and [raw_splice] is well-formed
    ([raw_splice_wf]); well-formedness is preserved by isomorphism. Lives
    here, not in [RawSplice], because [raw_splice_wf] is proved here and
    [SpliceWf] depends on [RawSplice] (not vice versa). The range-
    disjointness hypothesis is inherited from [splice_at_iso] (65-T7). *)
Lemma splice_at_wf (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (bases : list nat) (alpha beta : A) :
  agent_label A N a1 = Some alpha -> agent_label A N a2 = Some beta ->
  ru_lhs r = (alpha, beta) -> well_formed A Ar N ->
  is_active_pair A Ar N a1 a2 -> well_formed A Ar (ru_rhs r) ->
  conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) ->
  NoDup bases ->
  (forall b, In b bases -> ~ has_agent A N b) ->
  length bases = length (nt_agents (ru_rhs r)) ->
  well_formed A Ar (splice_at A Ar N a1 a2 r bases).
Proof.
  intros Hla Hlb Hlhs Hwf Hap Hrhs Hconn Hnd Hdisj Hlen.
  apply (net_iso_pres_wf A Ar (raw_splice A Ar N a1 a2 r) (splice_at A Ar N a1 a2 r bases)).
  - exact (splice_at_iso A Ar N a1 a2 r bases Hnd Hdisj Hlen (wf_ids Hrhs)).
  - exact (raw_splice_wf A Ar N a1 a2 r alpha beta Hla Hlb Hlhs Hwf Hap Hrhs Hconn).
Qed.
