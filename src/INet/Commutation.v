(**
 * Commutation — the commutation isomorphism witnesses for disjoint-pair
 * reduction.
 *
 * One concern: the law that two disjoint active pairs may fire in either
 * order, together with the explicit isomorphism witnessing it. This module
 * develops the commutation machinery — the signed translation [shift], the
 * witnessing renaming [comm_map], the one-step commutation witness
 * [step_commuting], and the combined-resolution helper [comb_resolve] — the
 * law that the representation-independent signature [NetSig] will abstract.
 *
 * This module sits in the middle of the [INet] stack in the
 * {@ docs/design.md} layout: it depends on [Step] (and through it on
 * [Splice] and [SpliceProps], and through them on [Net], [NetIso],
 * [Freshen] and [Agent]) and is depended on by [Rewrite].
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
Require Import CommutationAgent.
Require Import CommutationLink.
Require Import CommutationCrux.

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
(** ** Disjoint-pair commutation: the isomorphism witness *)

(** Reducing two DISJOINT active pairs commutes up to renaming: the two
    double-splices [raw_splice (raw_splice N a b r1) c d r2] and
    [raw_splice (raw_splice N c d r2) a b r1] are isomorphic. This Section
    builds that isomorphism as a [net_iso] record, witnessing
    [step_commuting].

    The agents of the first double-splice split into three id-disjoint blocks:
    the COMMON agents of [N] (those other than [a, b, c, d]), the freshened
    [r1]-RHS agents, and the freshened [r2]-RHS agents. The second
    double-splice has the same three blocks, with the [r1]- and [r2]-RHS
    blocks freshened relative to different base maxima. [comm_map] is the
    identity on the common block and a (possibly negative) shift on each RHS
    block, landing it on the corresponding block of the other order. The
    links follow by the endpoint-rewiring facts. *)

Section CommutationResolve.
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

  (* Abbreviations restoring the short names of declarations
     discharged from earlier Sections (same context, in order). *)
  Local Abbreviation Ha := (Ha A Ar N a b Hap_ab).
  Local Abbreviation Hb := (Hb A Ar N a b Hap_ab).
  Local Abbreviation Hc := (Hc A Ar N c d Hap_cd).
  Local Abbreviation Hd := (Hd A Ar N c d Hap_cd).
  Local Abbreviation Hlink_ab := (Hlink_ab A Ar N a b Hap_ab).
  Local Abbreviation Hlink_cd := (Hlink_cd A Ar N c d Hap_cd).
  Local Abbreviation Hca := (Hca a b c d Hdisj).
  Local Abbreviation Hcb := (Hcb a b c d Hdisj).
  Local Abbreviation Hda := (Hda a b c d Hdisj).
  Local Abbreviation Hdb := (Hdb a b c d Hdisj).
  Local Abbreviation Hac := (Hac a b c d Hdisj).
  Local Abbreviation Had := (Had a b c d Hdisj).
  Local Abbreviation Hbc := (Hbc a b c d Hdisj).
  Local Abbreviation Hbd := (Hbd a b c d Hdisj).
  Local Abbreviation Hab := (Hab A Ar N a b Hap_ab).
  Local Abbreviation Hba := (Hba A Ar N a b Hap_ab).
  Local Abbreviation Hcd := (Hcd A Ar N c d Hap_cd).
  Local Abbreviation Hdc := (Hdc A Ar N c d Hap_cd).
  Local Abbreviation sc_N1 := (sc_N1 A Ar N a b r1).
  Local Abbreviation sc_N2 := (sc_N2 A Ar N c d r2).
  Local Abbreviation sc_N12 := (sc_N12 A Ar N a b c d r1 r2).
  Local Abbreviation sc_N21 := (sc_N21 A Ar N a b c d r1 r2).
  Local Abbreviation sc_M := (sc_M A N).
  Local Abbreviation sc_M1 := (sc_M1 A Ar N a b r1).
  Local Abbreviation sc_M2 := (sc_M2 A Ar N c d r2).
  Local Abbreviation sc_rem2 := (sc_rem2 A).
  Local Abbreviation sc_C := (sc_C A N a b c d).
  Local Abbreviation sc_F1 := (sc_F1 A N r1).
  Local Abbreviation sc_F2 := (sc_F2 A N r2).
  Local Abbreviation sc_F1p := (sc_F1p A Ar N c d r1 r2).
  Local Abbreviation sc_F2p := (sc_F2p A Ar N a b r1 r2).
  Local Abbreviation cm_id := (cm_id A Ar N a b c d r1 r2).
  Local Abbreviation cm_r1 := (cm_r1 A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation cm_r2 := (cm_r2 A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation shift_r1 := (shift_r1 A Ar N a b c d r2 Hdisj).
  Local Abbreviation shift_r2 := (shift_r2 A Ar N a b c d r1 Hdisj).
  Local Abbreviation sc_agents_N1 := (sc_agents_N1 A Ar N a b r1).
  Local Abbreviation sc_agents_N2 := (sc_agents_N2 A Ar N c d r2).
  Local Abbreviation nat_le_min := (nat_le_min a b c d Hdisj).
  Local Abbreviation sc_M1_ge_fresh1 := (sc_M1_ge_fresh1 A Ar N a b r1).
  Local Abbreviation sc_ni_agents := (sc_ni_agents A Ar N a b c d r1 r2 Hap_ab Hap_cd Hdisj).
  Local Abbreviation ids_C := (ids_C A N a b c d).
  Local Abbreviation ids_F1 := (ids_F1 A N r1).
  Local Abbreviation ids_F2p := (ids_F2p A Ar N a b r1 r2).
  Local Abbreviation ids_N12 := (ids_N12 A Ar N a b c d r1 r2).
  Local Abbreviation ids_N12_eq := (ids_N12_eq A Ar N a b c d r1 r2 Hap_cd).
  Local Abbreviation sc_ni_inj := (sc_ni_inj A Ar N a b c d r1 r2 Hap_cd Hdisj).
  Local Abbreviation cm_pair_link := (cm_pair_link A Ar N a b c d r1 r2).
  Local Abbreviation canon_rename := (canon_rename A Ar N a b c d r1 r2).
  Local Abbreviation rw1 := (rw1 A Ar N a b r1).
  Local Abbreviation rw2' := (rw2' A Ar N c d r2).
  Local Abbreviation rw2 := (rw2 A Ar N a b c d r1 r2).
  Local Abbreviation rw1' := (rw1' A Ar N a b c d r1 r2).
  Local Abbreviation wl1 := (wl1 A Ar N a b r1).
  Local Abbreviation wl2 := (wl2 A Ar N c d r2).
  Local Abbreviation wl1p := (wl1p A Ar N a b c d r1 r2).
  Local Abbreviation wl2p := (wl2p A Ar N a b c d r1 r2).
  Local Abbreviation Lk1 := (Lk1 A Ar N a b r1).
  Local Abbreviation Lk2 := (Lk2 A Ar N c d r2).
  Local Abbreviation Lk12 := (Lk12 A Ar N a b c d r1 r2).
  Local Abbreviation crw1 := (crw1 A Ar N a b r1).
  Local Abbreviation crw2' := (crw2' A Ar N c d r2).
  Local Abbreviation crw2 := (crw2 A Ar N a b c d r1 r2).
  Local Abbreviation crw1' := (crw1' A Ar N a b c d r1 r2).
  Local Abbreviation cfl1 := (cfl1 A N r1).
  Local Abbreviation cfl2 := (cfl2 A N r2).
  Local Abbreviation cfl1p := (cfl1p A Ar N c d r1 r2).
  Local Abbreviation cfl2p := (cfl2p A Ar N a b r1 r2).
  Local Abbreviation cwl1s := (cwl1s A Ar N a b c d r1 r2).
  Local Abbreviation cwl2s := (cwl2s A Ar N a b c d r1 r2).
  Local Abbreviation comb_resolve := (comb_resolve A Ar N a b c d r1 r2).
  Local Abbreviation sc_bb1 := (sc_bb1 A Ar r1).
  Local Abbreviation sc_bb2 := (sc_bb2 A Ar r2).
  Local Abbreviation sc_cb := (sc_cb A Ar r1 r2).
  Local Abbreviation comb_walk := (comb_walk A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_reaches_last := (comb_walk_reaches_last A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_head := (comb_walk_head A Ar N a b c d r1 r2).
  Local Abbreviation comb_resolve_from_walk := (comb_resolve_from_walk A Ar N a b c d r1 r2).
  Local Abbreviation fresh_id_gt_scM := (fresh_id_gt_scM A N a b c d Hdisj).
  Local Abbreviation abcd_le_scM := (abcd_le_scM A N).
  Local Abbreviation rewire_endpoint_fixed := (rewire_endpoint_fixed A Ar N).
  Local Abbreviation mm_cd_endpoints := (mm_cd_endpoints A Ar N c d Hap_cd).
  Local Abbreviation mm_ab_endpoints := (mm_ab_endpoints A Ar N a b Hap_ab).
  Local Abbreviation map_ptw_link := (map_ptw_link).
  Local Abbreviation sc_links_N1 := (sc_links_N1 A Ar N a b r1).
  Local Abbreviation sc_links_N2 := (sc_links_N2 A Ar N c d r2).
  Local Abbreviation sc_links_N12 := (sc_links_N12 A Ar N a b c d r1 r2 Hap_cd Hdisj).
  Local Abbreviation sc_links_N21 := (sc_links_N21 A Ar N a b c d r1 r2 Hap_ab Hdisj).
  Local Abbreviation cm_fresh1 := (cm_fresh1 A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation cm_fresh2p := (cm_fresh2p A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation rw1e := (rw1e A Ar N a b r1).
  Local Abbreviation rw2e := (rw2e A Ar N a b c d r1 r2).
  Local Abbreviation rw1'e := (rw1'e A Ar N a b c d r1 r2).
  Local Abbreviation rw2'e := (rw2'e A Ar N c d r2).
  Local Abbreviation rewire_endpoint_fixed_net := (rewire_endpoint_fixed_net A Ar).
  Local Abbreviation surv_scN1 := (surv_scN1 A Ar N a b r1).
  Local Abbreviation crux_conn_handoff := (crux_conn_handoff A Ar).
  Local Abbreviation sc_crux := (sc_crux A Ar N a b c d r1 r2 Hwf Hap_ab Hap_cd Hdisj Hr1 Hr2 Hc1 Hc2 Hol1 Hol2 Hol3 Hol4).

  (**************************************************************************)
  (* CLUSTER 4/5 — RESOLVE: the combined-resolution / resolution-walk
     machinery ([comb_resolve], [comb_walk], [sc_walk]), the far-endpoint
     characterization ([sc_far_endpoint]), and the wire-partner congruence
     ([r2_partner_resolves]). Uses CRUX + LINK + AGENT. *)
  (**************************************************************************)

  (* The [r2] wire resolution of a port [f] in [N], bounded by [sc_bb2] steps.
     Uses the hand-off-aware resolver, matching the materialized wire links
     (whose endpoints are hand-off-aware resolutions). *)
  Definition r2res (f : port_ref) : option port_ref :=
    resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 f.

  (* The [r2] wire jump: the resolved external endpoint of the other side of the
     [r2] wire containing [f] (when [f] is [r2] wire-bound). *)
  Definition r2_jump (f : port_ref) : option port_ref :=
    match wire_partner_of A Ar c d r2 f with
    | Some f' => r2res f'
    | None => None
    end.

  (* The [r1] wire resolution of a port [f] in [N], bounded by [sc_bb1] steps.
     Uses the hand-off-aware resolver, matching the materialized wire links. *)
  Definition r1res (f : port_ref) : option port_ref :=
    resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 f.

  (* The [r1] wire jump: the resolved external endpoint of the other side of the
     [r1] wire containing [f] (when [f] is [r1] wire-bound). *)
  Definition r1_jump (f : port_ref) : option port_ref :=
    match wire_partner_of A Ar a b r1 f with
    | Some f' => r1res f'
    | None => None
    end.

  (* A port [p] of [N] (outside [c d]) is not an endpoint of any fresh link of
     [sc_N2]: fresh links carry freshened ids, strictly above [sc_M]. *)
  Local Lemma sc_p_not_in_cfl2 (p : port_ref) (Hp : has_agent A N (fst p)) :
    forall l, In l cfl2 -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    unfold cfl2 in Hl.
    apply (proj1 (in_map_iff (fun l0 : port_ref * port_ref => mk_link (freshen_pr A N (fst l0)) (freshen_pr A N (snd l0))) (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l0 [Hl0 Hle']].
    subst l.
    destruct p as [pa pp].
    assert (Hpa : pa <= max_agent_id A N).
    { apply (proj1 (has_agent_In A N pa)) in Hp as Hin.
      apply (list_max_upper_bound (map fst (nt_agents N)) pa Hin). }
    unfold link_end in Hle.
    destruct Hle as [Hle|Hle].
    { (* p = fst (mk_link e1 e2) *)
      set (e1 := freshen_pr A N (fst l0)).
      set (e2 := freshen_pr A N (snd l0)).
      change (fst (mk_link e1 e2) = (pa, pp)) in Hle.
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (fst l0))).
        { exact (fresh_id_gt_max A N (fst (fst l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (fst l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (fst l0))) (max_agent_id A N) (fresh_id A N (fst (fst l0))) Hpa Hlt).
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (snd l0))).
        { exact (fresh_id_gt_max A N (fst (snd l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (snd l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (snd l0))) (max_agent_id A N) (fresh_id A N (fst (snd l0))) Hpa Hlt).
    }
    { (* p = snd (mk_link e1 e2) *)
      set (e1 := freshen_pr A N (fst l0)).
      set (e2 := freshen_pr A N (snd l0)).
      change (snd (mk_link e1 e2) = (pa, pp)) in Hle.
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (snd l0))).
        { exact (fresh_id_gt_max A N (fst (snd l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (snd l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (snd l0))) (max_agent_id A N) (fresh_id A N (fst (snd l0))) Hpa Hlt).
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (fst l0))).
        { exact (fresh_id_gt_max A N (fst (fst l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (fst l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (fst l0))) (max_agent_id A N) (fresh_id A N (fst (fst l0))) Hpa Hlt).
    }
  Qed.

  (* A port [p] of [N] is not an endpoint of any fresh link of [sc_N1]:
     fresh links carry freshened ids, strictly above [sc_M]. (Mirror of
     [sc_p_not_in_cfl2].) *)
  Lemma sc_p_not_in_cfl1 (p : port_ref) (Hp : has_agent A N (fst p)) :
    forall l, In l cfl1 -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    unfold cfl1 in Hl.
    apply (proj1 (in_map_iff (fun l0 : port_ref * port_ref => mk_link (freshen_pr A N (fst l0)) (freshen_pr A N (snd l0))) (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l0 [Hl0 Hle']].
    subst l.
    destruct p as [pa pp].
    assert (Hpa : pa <= max_agent_id A N).
    { apply (proj1 (has_agent_In A N pa)) in Hp as Hin.
      apply (list_max_upper_bound (map fst (nt_agents N)) pa Hin). }
    unfold link_end in Hle.
    destruct Hle as [Hle|Hle].
    { (* p = fst (mk_link e1 e2) *)
      set (e1 := freshen_pr A N (fst l0)).
      set (e2 := freshen_pr A N (snd l0)).
      change (fst (mk_link e1 e2) = (pa, pp)) in Hle.
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (fst l0))).
        { exact (fresh_id_gt_max A N (fst (fst l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (fst l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (fst l0))) (max_agent_id A N) (fresh_id A N (fst (fst l0))) Hpa Hlt).
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (snd l0))).
        { exact (fresh_id_gt_max A N (fst (snd l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (snd l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (snd l0))) (max_agent_id A N) (fresh_id A N (fst (snd l0))) Hpa Hlt).
    }
    { (* p = snd (mk_link e1 e2) *)
      set (e1 := freshen_pr A N (fst l0)).
      set (e2 := freshen_pr A N (snd l0)).
      change (snd (mk_link e1 e2) = (pa, pp)) in Hle.
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (snd l0))).
        { exact (fresh_id_gt_max A N (fst (snd l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (snd l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (snd l0))) (max_agent_id A N) (fresh_id A N (fst (snd l0))) Hpa Hlt).
      - unfold mk_link in Hle. rewrite Hord in Hle.
        injection Hle as Hpa' Hpp'.
        unfold freshen_pr in Hpa'.
        assert (Hlt : max_agent_id A N < fresh_id A N (fst (fst l0))).
        { exact (fresh_id_gt_max A N (fst (fst l0))). }
        rewrite <- Hpa' in Hpa.
        apply (Nat.lt_irrefl (fresh_id A N (fst (fst l0)))).
        apply (Nat.le_lt_trans (fresh_id A N (fst (fst l0))) (max_agent_id A N) (fresh_id A N (fst (fst l0))) Hpa Hlt).
    }
  Qed.

  (* [rewire_endpoint] either fixes its input or redirects it to a freshened
     RHS port: there is no third possibility. *)
  Lemma rewire_endpoint_char (M : Net A) (a1 a2 : nat) (r : Rule A) (e : port_ref) :
    rewire_endpoint A Ar M a1 a2 r e = e
    \/ exists pr, rewire_endpoint A Ar M a1 a2 r e = freshen_pr A M pr.
  Proof.
    unfold rewire_endpoint.
    destruct e as [x p].
    destruct (Nat.eqb x a1) eqn:H1.
    { destruct (Nat.leb 1 p) eqn:Hlo.
      { destruct (Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hhi.
        { change (rewire_at_bound A Ar M r (p - 1) (x, p) = (x, p)
                 \/ exists pr, rewire_at_bound A Ar M r (p - 1) (x, p) = freshen_pr A M pr).
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r) (p - 1)) as [cc|].
          { destruct (handoff_port A cc) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { left. reflexivity. } }
      { left. reflexivity. } }
    { destruct (Nat.eqb x a2) eqn:H2.
      { destruct (Nat.leb 1 p) eqn:Hlo.
        { destruct (Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hhi.
          { change (rewire_at_bound A Ar M r (Ar (fst (ru_lhs r)) + (p - 1)) (x, p) = (x, p)
                   \/ exists pr, rewire_at_bound A Ar M r (Ar (fst (ru_lhs r)) + (p - 1)) (x, p) = freshen_pr A M pr).
            unfold rewire_at_bound.
            destruct (conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1))) as [cc|].
            { destruct (handoff_port A cc) as [pr|].
              { right. exists pr. reflexivity. }
              { left. reflexivity. } }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { left. reflexivity. } }
      { left. reflexivity. } }
  Qed.

  (* [rw2'e] is injective onto non-fresh ports: if it maps [x] to [p] and [p]
     is not a freshened port, then [x = p] (the only non-identity branch of
     [rewire_endpoint] lands on a freshened port). *)
  Lemma rw2'e_inj (x : port_ref) (p : port_ref)
        (Hpe : rw2'e x = p) (Hpf : fst p <= max_agent_id A N) :
    x = p.
  Proof.
    unfold rw2'e in Hpe.
    destruct (rewire_endpoint_char N c d r2 x) as [Hsame | [pr Hfresh]].
    { rewrite Hsame in Hpe. exact Hpe. }
    { rewrite Hfresh in Hpe.
      unfold freshen_pr in Hpe.
      destruct p as [pa pp].
      injection Hpe as Hpa Hpp.
      assert (Hgt : max_agent_id A N < fresh_id A N (fst pr)).
      { exact (fresh_id_gt_max A N (fst pr)). }
      rewrite <- Hpa in Hpf.
      exfalso.
      apply (Nat.lt_irrefl (fresh_id A N (fst pr))).
      apply (Nat.le_lt_trans (fresh_id A N (fst pr)) (max_agent_id A N) (fresh_id A N (fst pr)) Hpf Hgt). }
  Qed.

  (* [rw1e] is injective off fresh ports. (Mirror of [rw2'e_inj].) *)
  Lemma rw1e_inj (x : port_ref) (p : port_ref)
        (Hpe : rw1e x = p) (Hpf : fst p <= max_agent_id A N) :
    x = p.
  Proof.
    unfold rw1e in Hpe.
    destruct (rewire_endpoint_char N a b r1 x) as [Hsame | [pr Hfresh]].
    { rewrite Hsame in Hpe. exact Hpe. }
    { rewrite Hfresh in Hpe.
      unfold freshen_pr in Hpe.
      destruct p as [pa pp].
      injection Hpe as Hpa Hpp.
      assert (Hgt : max_agent_id A N < fresh_id A N (fst pr)).
      { exact (fresh_id_gt_max A N (fst pr)). }
      rewrite <- Hpa in Hpf.
      exfalso.
      apply (Nat.lt_irrefl (fresh_id A N (fst pr))).
      apply (Nat.le_lt_trans (fresh_id A N (fst pr)) (max_agent_id A N) (fresh_id A N (fst pr)) Hpf Hgt). }
  Qed.

  (* If [p] is an end of [mk_link e1 e2], then [p] is [e1] or [e2]. (Distinct
     from the top-level [mk_link_ends], which states both ends are link-ends.) *)
  Local Lemma mk_link_ends_case (e1 e2 p : port_ref) :
    link_end (mk_link e1 e2) p -> e1 = p \/ e2 = p.
  Proof.
    intros Hle.
    destruct (PortRefOrder.leb e1 e2) eqn:Hord.
    { (* mk_link e1 e2 = (e1, e2) *)
      assert (Hml : mk_link e1 e2 = (e1, e2)).
      { unfold mk_link. rewrite Hord. simpl. reflexivity. }
      rewrite Hml in Hle.
      unfold link_end in Hle.
      destruct Hle as [Hle|Hle].
      { left. exact Hle. }
      { right. exact Hle. } }
    { (* mk_link e1 e2 = (e2, e1) *)
      assert (Hml : mk_link e1 e2 = (e2, e1)).
      { unfold mk_link. rewrite Hord. simpl. reflexivity. }
      rewrite Hml in Hle.
      unfold link_end in Hle.
      destruct Hle as [Hle|Hle].
      { right. exact Hle. }
      { left. exact Hle. } }
  Qed.

  (* [far_endpoint_in] returns [None] exactly when no link of the list is
     incident to the port. *)
  Local Lemma far_endpoint_in_None_char (links : list (port_ref * port_ref)) (p : port_ref) :
    far_endpoint_in A links p = None -> forall l, In l links -> ~ link_end l p.
  Proof.
    induction links as [|h t IH].
    - intros Hnone l Hl Hle. inversion Hl.
    - intros Hnone l Hl Hle.
      destruct (link_end_b h p) eqn:Hheb.
      { (* h incident to p: the scan returns Some, not None *)
        exfalso.
        unfold far_endpoint_in in Hnone.
        simpl in Hnone.
        rewrite Hheb in Hnone.
        simpl in Hnone.
        destruct h as [f1 f2].
        destruct (port_ref_eqb f1 p) eqn:Hfe.
        { change (Some f2 = None) in Hnone. inversion Hnone. }
        { change (Some f1 = None) in Hnone. inversion Hnone. } }
      { (* h not incident: continue on t *)
        unfold far_endpoint_in in Hnone.
        simpl in Hnone.
        rewrite Hheb in Hnone.
        simpl in Hnone.
        change (far_endpoint_in A t p = None) in Hnone.
        specialize (IH Hnone) as Hrest.
        destruct Hl as [Hlh|Hlt].
        { exfalso.
          subst l.
          apply (proj2 (link_end_b_spec h p)) in Hle.
          rewrite Hheb in Hle.
          discriminate Hle. }
        { exfalso. apply (Hrest l Hlt Hle). } }
  Qed.

  (* An agent id of [N] is at most [max_agent_id A N] (hence not fresh). *)
  Local Lemma sc_pf (p : port_ref) (Hp : has_agent A N (fst p)) :
    fst p <= max_agent_id A N.
  Proof.
    apply (proj1 (has_agent_In A N (fst p))) in Hp as Hin.
    apply (list_max_upper_bound (map fst (nt_agents N)) (fst p) Hin).
  Qed.

  (* If [p] is an end of some link of [N], then [far_endpoint A N p] is not
     [None] (the scan finds that link). *)
  Local Lemma far_endpoint_Some_when_link (l : port_ref * port_ref) (Hl : In l (nt_links N))
        (p : port_ref) (Hle : link_end l p) :
    far_endpoint A N p <> None.
  Proof.
    intro Hnone.
    unfold far_endpoint in Hnone.
    exact (far_endpoint_in_None_char (nt_links N) p Hnone l Hl Hle).
  Qed.

  (* If no link of [links] is incident to [p], then the scan returns [None]
     (the converse of [far_endpoint_in_None_char]). *)
  Lemma far_endpoint_in_None_when_no_link (links : list (port_ref * port_ref)) (p : port_ref) :
    (forall l, In l links -> ~ link_end l p) -> far_endpoint_in A links p = None.
  Proof.
    induction links as [|h t IH].
    - intro Hnl. reflexivity.
    - intro Hnl.
      destruct (link_end_b h p) eqn:Hheb.
      { (* h incident to p: contradicts the hypothesis *)
        exfalso.
        apply (proj1 (link_end_b_spec h p)) in Hheb.
        apply (Hnl h).
        { left. reflexivity. }
        { exact Hheb. } }
      { (* h not incident: the scan continues on t *)
        simpl. rewrite Hheb. simpl.
        apply IH.
        intros l Hl Hle.
        apply (Hnl l).
        { right. exact Hl. }
        { exact Hle. } }
  Qed.

  (* If [l] is the unique link of [links] incident to [p] and its other end is
     [q] ([p <> q]), then the scan returns [Some q]. *)
  Lemma far_endpoint_in_Some_of_unique (links : list (port_ref * port_ref)) (p q : port_ref) (Hpq : p <> q) :
    (exists l, In l links /\ link_end l p /\ link_end l q /\
      (forall l', In l' links -> link_end l' p -> l' = l)) ->
    far_endpoint_in A links p = Some q.
  Proof.
    intro H.
    destruct H as [l [Hl [Hlp [Hlq Huniq]]]].
    induction links as [|h t IH].
    - exfalso. exact Hl.
    - destruct (link_end_b h p) eqn:Hheb.
      { (* h incident to p: h = l *)
        assert (Hhl : h = l).
        { apply Huniq.
          { exact (or_introl eq_refl). }
          { apply (proj1 (link_end_b_spec h p)). exact Hheb. } }
        subst l.
        simpl. rewrite Hheb. simpl.
        destruct h as [f1 f2].
        destruct (port_ref_eqb f1 p) eqn:Hfe.
        { (* f1 = p: the far endpoint is f2, which must be q *)
          apply (proj1 (port_ref_eqb_spec f1 p)) in Hfe. subst f1.
          unfold link_end in Hlq. simpl in Hlq.
          destruct Hlq as [Hlq|Hlq].
          { exfalso. apply Hpq. exact Hlq. }
          { subst f2. reflexivity. } }
        { (* f1 <> p: the far endpoint is f1, which must be q *)
          simpl in Hlp.
          destruct Hlp as [Hlp|Hlp].
          { exfalso.
            apply (proj2 (port_ref_eqb_spec f1 p)) in Hlp.
            rewrite Hlp in Hfe. discriminate Hfe. }
          { simpl in Hlq.
            destruct Hlq as [Hlq|Hlq].
            { subst q. reflexivity. }
            { exfalso. apply Hpq. rewrite Hlp in Hlq. exact Hlq. } } } }
      { (* h not incident: the scan continues on t *)
        simpl. rewrite Hheb. simpl.
        apply IH.
        { (* In l t: from Hl : In l (h :: t), since h <> l *)
          apply (proj1 (in_app_iff (h :: nil) t l)) in Hl.
          destruct Hl as [Hl1|Hl2].
          { change (h = l \/ In l nil) in Hl1.
            destruct Hl1 as [Hl1|Hl1].
            { subst l.
              apply (proj2 (link_end_b_spec h p)) in Hlp.
              rewrite Hlp in Hheb. discriminate Hheb. }
            { exfalso. exact Hl1. } }
          { exact Hl2. } }
        { (* forall l', In l' t -> link_end l' p -> l' = l *)
          intros l' Hl' Hl'p.
          apply Huniq.
          { apply (proj2 (in_app_iff (h :: nil) t l')). right. exact Hl'. }
          { exact Hl'p. } } }
  Qed.

  (* An end of a materialized [r2] wire link is a link-end of [N]: each wire
     link joins two resolved external endpoints, and each such endpoint is a
     link-end of [N]. *)
  Local Lemma wl2_ends_in_N (l : port_ref * port_ref) (Hl : In l wl2) (p : port_ref)
        (Hle : link_end l p) :
    (exists li, In li (nt_links N) /\ link_end li p)
    \/ is_fresh_handoff_target A Ar N r2 p.
  Proof.
    set (F := fun cc : connection A =>
           match wire_link A Ar N c d r2 cc with
           | None => nil
           | Some l' => l' :: nil
           end).
    unfold wl2, wire_links in Hl.
    change (In l (remove_dup_links (flat_map F (ru_conn r2)))) in Hl.
    assert (Hl1 : In l (flat_map F (ru_conn r2))).
    { exact (In_remove_dup_links l (flat_map F (ru_conn r2)) Hl). }
    assert (Hl2 : exists cc, In cc (ru_conn r2) /\ In l (F cc)).
    { exact (proj1 (in_flat_map F (ru_conn r2) l) Hl1). }
    destruct Hl2 as [cc [Hc Hlin]].
    unfold F in Hlin.
    destruct (wire_link A Ar N c d r2 cc) as [wlk|] eqn:Hwl.
    { (* Some: F cc = wlk :: nil: l is the materialized wire link *)
      destruct Hlin as [Hlin|Hlin].
      { (* Hlin : l = wlk *)
        subst l.
        set (aa := Ar (fst (ru_lhs r2))).
        set (ab := Ar (snd (ru_lhs r2))).
        set (Hchar := wire_link_Some_char A Ar N c d r2 cc wlk Hwl).
        destruct Hchar as [i [j [qi [qj Hrest]]]].
        destruct Hrest as [Hwp [Hqi [Hqj Hlqj]]].
        rewrite Hlqj in Hle.
        apply (mk_link_ends_case qi qj p) in Hle.
        destruct Hle as [Hle|Hle].
        { subst p.
          destruct (resolve_ho_split A Ar N c d r2 (aa + ab) (bound_port_of_pos aa ab c d i) qi Hqi) as [Hqip|Hho].
          { left. exact (resolve_wire_endpoint_Some_in_N A Ar N c d r2 (aa + ab) (bound_port_of_pos aa ab c d i) qi Hqip). }
          { right. exact Hho. } }
        { subst p.
          destruct (resolve_ho_split A Ar N c d r2 (aa + ab) (bound_port_of_pos aa ab c d j) qj Hqj) as [Hqjp|Hho].
          { left. exact (resolve_wire_endpoint_Some_in_N A Ar N c d r2 (aa + ab) (bound_port_of_pos aa ab c d j) qj Hqjp). }
          { right. exact Hho. } } }
      { inversion Hlin. } }
    { (* None: F cc = nil: l is in no list *)
      inversion Hlin. }
  Qed.

  (* An end of a materialized [r1] wire link is a link-end of [N]. (Mirror of [wl2_ends_in_N].) *)
  Local Lemma wl1_ends_in_N (l : port_ref * port_ref) (Hl : In l wl1) (p : port_ref)
        (Hle : link_end l p) :
    (exists li, In li (nt_links N) /\ link_end li p)
    \/ is_fresh_handoff_target A Ar N r1 p.
  Proof.
    set (F := fun cc : connection A =>
           match wire_link A Ar N a b r1 cc with
           | None => nil
           | Some l' => l' :: nil
           end).
    unfold wl1, wire_links in Hl.
    change (In l (remove_dup_links (flat_map F (ru_conn r1)))) in Hl.
    assert (Hl1 : In l (flat_map F (ru_conn r1))).
    { exact (In_remove_dup_links l (flat_map F (ru_conn r1)) Hl). }
    assert (Hl2 : exists cc, In cc (ru_conn r1) /\ In l (F cc)).
    { exact (proj1 (in_flat_map F (ru_conn r1) l) Hl1). }
    destruct Hl2 as [cc [Hc Hlin]].
    unfold F in Hlin.
    destruct (wire_link A Ar N a b r1 cc) as [wlk|] eqn:Hwl.
    { (* Some: F cc = wlk :: nil: l is the materialized wire link *)
      destruct Hlin as [Hlin|Hlin].
      { (* Hlin : l = wlk *)
        subst l.
        set (aa := Ar (fst (ru_lhs r1))).
        set (ab := Ar (snd (ru_lhs r1))).
        set (Hchar := wire_link_Some_char A Ar N a b r1 cc wlk Hwl).
        destruct Hchar as [i [j [qi [qj Hrest]]]].
        destruct Hrest as [Hwp [Hqi [Hqj Hlqj]]].
        rewrite Hlqj in Hle.
        apply (mk_link_ends_case qi qj p) in Hle.
        destruct Hle as [Hle|Hle].
        { subst p.
          destruct (resolve_ho_split A Ar N a b r1 (aa + ab) (bound_port_of_pos aa ab a b i) qi Hqi) as [Hqip|Hho].
          { left. exact (resolve_wire_endpoint_Some_in_N A Ar N a b r1 (aa + ab) (bound_port_of_pos aa ab a b i) qi Hqip). }
          { right. exact Hho. } }
        { subst p.
          destruct (resolve_ho_split A Ar N a b r1 (aa + ab) (bound_port_of_pos aa ab a b j) qj Hqj) as [Hqjp|Hho].
          { left. exact (resolve_wire_endpoint_Some_in_N A Ar N a b r1 (aa + ab) (bound_port_of_pos aa ab a b j) qj Hqjp). }
          { right. exact Hho. } } }
      { inversion Hlin. } }
    { (* None: F cc = nil: l is in no list *)
      inversion Hlin. }
  Qed.

  (* If [p] is an end of no link of [N], then it is an end of no materialized
     [r2] wire link. *)
  Local Lemma sc_p_not_in_wl2 (p : port_ref) (Hp : has_agent A N (fst p))
        (Hnone : far_endpoint A N p = None) :
    forall l, In l wl2 -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    pose proof (wl2_ends_in_N l Hl p Hle) as Hw.
    destruct Hw as [HwN|Hho].
    { destruct HwN as [li [Hli Hlei]].
      exfalso.
      apply (far_endpoint_Some_when_link li Hli p Hlei) in Hnone.
      contradiction Hnone. }
    { (* p is a freshened hand-off target, but p is a port of N *)
      destruct Hho as [pr [Hhc Heq]].
      destruct Hhc as [c' [Hcin Hhop]].
      destruct p as [y q].
      exfalso.
      symmetry in Heq.
      exact (freshen_pr_not_agent_of_N A N pr y q Heq Hp). }
  Qed.

  (* If [p] is an end of no link of [N], it is an end of no materialized [r1] wire link. (Mirror of [sc_p_not_in_wl2].) *)
  Local Lemma sc_p_not_in_wl1 (p : port_ref) (Hp : has_agent A N (fst p))
        (Hnone : far_endpoint A N p = None) :
    forall l, In l wl1 -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    pose proof (wl1_ends_in_N l Hl p Hle) as Hw.
    destruct Hw as [HwN|Hho].
    { destruct HwN as [li [Hli Hlei]].
      exfalso.
      apply (far_endpoint_Some_when_link li Hli p Hlei) in Hnone.
      contradiction Hnone. }
    { (* p is a freshened hand-off target, but p is a port of N *)
      destruct Hho as [pr [Hhc Heq]].
      destruct Hhc as [c' [Hcin Hhop]].
      destruct p as [y q].
      exfalso.
      symmetry in Heq.
      exact (freshen_pr_not_agent_of_N A N pr y q Heq Hp). }
  Qed.

  (* If [p] (an agent port of [N] outside [c d]) is an end of no link of [N],
     then it is an end of no link of [sc_N2]: the kept block only rewires
     ([rw2'e] is injective off fresh ports), the fresh block carries freshened
     ids, and the wire block's ends are link-ends of [N]. *)
  Local Lemma sc_p_no_link_when_none (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpc : fst p <> c) (Hpd : fst p <> d)
        (Hnone : far_endpoint A N p = None) :
    forall l, In l (nt_links sc_N2) -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    rewrite sc_links_N2 in Hl.
    apply (proj1 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l)) in Hl.
    destruct Hl as [Hl1 | Hl23].
    { (* l in map crw2' Lk2 *)
      set (Pk2 := fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)).
      apply (proj1 (in_map_iff crw2' Lk2 l)) in Hl1.
      destruct Hl1 as [l0 [Hrw Hl0]].
      subst l.
      unfold crw2' in Hle.
      unfold rw2' in Hle.
      unfold rewire_link in Hle.
      simpl in Hle.
      assert (Hep : rw2'e (fst l0) = p \/ rw2'e (snd l0) = p).
      { apply (mk_link_ends_case (rw2'e (fst l0)) (rw2'e (snd l0)) p) in Hle.
        tauto. }
      destruct Hep as [Hep|Hep].
      { assert (Hl0p : link_end l0 p). { left. exact (rw2'e_inj (fst l0) p Hep (sc_pf p Hp)). }
        assert (Hl0N : In l0 (nt_links N)).
        { apply (proj1 (filter_In Pk2 l0 (nt_links N))) in Hl0. exact (proj1 Hl0). }
        exfalso.
        apply (far_endpoint_Some_when_link l0 Hl0N p Hl0p) in Hnone.
        contradiction Hnone. }
      { assert (Hl0p : link_end l0 p). { right. exact (rw2'e_inj (snd l0) p Hep (sc_pf p Hp)). }
        assert (Hl0N : In l0 (nt_links N)).
        { apply (proj1 (filter_In Pk2 l0 (nt_links N))) in Hl0. exact (proj1 Hl0). }
        exfalso.
        apply (far_endpoint_Some_when_link l0 Hl0N p Hl0p) in Hnone.
        contradiction Hnone. } }
    { (* l in cfl2 ++ wl2 *)
      apply (proj1 (in_app_iff cfl2 wl2 l)) in Hl23.
      destruct Hl23 as [Hl2 | Hl3].
      { (* l in cfl2 *)
        exact (sc_p_not_in_cfl2 p Hp l Hl2 Hle). }
      { (* l in wl2 *)
        exact (sc_p_not_in_wl2 p Hp Hnone l Hl3 Hle). } }
  Qed.

  (* If [p] (an agent port of [N] outside [a b]) is an end of no link of [N], it is an end of no link of [sc_N1]. (Mirror of [sc_p_no_link_when_none].) *)
  Lemma sc_p_no_link_when_none_r1 (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpa : fst p <> a) (Hpb : fst p <> b)
        (Hnone : far_endpoint A N p = None) :
    forall l, In l (nt_links sc_N1) -> ~ link_end l p.
  Proof.
    intros l Hl Hle.
    rewrite sc_links_N1 in Hl.
    apply (proj1 (in_app_iff (map crw1 Lk1) (cfl1 ++ wl1) l)) in Hl.
    destruct Hl as [Hl1 | Hl23].
    { (* l in map crw1 Lk1 *)
      set (Pk2 := fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l)
             && negb (link_incident_wire_bound A Ar a b r1 l)).
      apply (proj1 (in_map_iff crw1 Lk1 l)) in Hl1.
      destruct Hl1 as [l0 [Hrw Hl0]].
      subst l.
      unfold crw1 in Hle.
      unfold rw1 in Hle.
      unfold rewire_link in Hle.
      simpl in Hle.
      assert (Hep : rw1e (fst l0) = p \/ rw1e (snd l0) = p).
      { apply (mk_link_ends_case (rw1e (fst l0)) (rw1e (snd l0)) p) in Hle.
        tauto. }
      destruct Hep as [Hep|Hep].
      { assert (Hl0p : link_end l0 p). { left. exact (rw1e_inj (fst l0) p Hep (sc_pf p Hp)). }
        assert (Hl0N : In l0 (nt_links N)).
        { apply (proj1 (filter_In Pk2 l0 (nt_links N))) in Hl0. exact (proj1 Hl0). }
        exfalso.
        apply (far_endpoint_Some_when_link l0 Hl0N p Hl0p) in Hnone.
        contradiction Hnone. }
      { assert (Hl0p : link_end l0 p). { right. exact (rw1e_inj (snd l0) p Hep (sc_pf p Hp)). }
        assert (Hl0N : In l0 (nt_links N)).
        { apply (proj1 (filter_In Pk2 l0 (nt_links N))) in Hl0. exact (proj1 Hl0). }
        exfalso.
        apply (far_endpoint_Some_when_link l0 Hl0N p Hl0p) in Hnone.
        contradiction Hnone. } }
    { (* l in cfl1 ++ wl1 *)
      apply (proj1 (in_app_iff cfl1 wl1 l)) in Hl23.
      destruct Hl23 as [Hl2 | Hl3].
      { (* l in cfl1 *)
        exact (sc_p_not_in_cfl1 p Hp l Hl2 Hle). }
      { (* l in wl1 *)
        exact (sc_p_not_in_wl1 p Hp Hnone l Hl3 Hle). } }
  Qed.

  (* If [bound_pos_of] is [None], then [is_wire_bound_pos] is [false]. *)
  Local Lemma is_wire_bound_pos_None (e : port_ref) :
    bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = None
      -> is_wire_bound_pos A Ar c d r2 e = false.
  Proof.
    intro H.
    change (match bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e with None => false | Some i => match conn_of_bound A (ru_conn r2) i with None => false | Some c => is_wire_conn A c end end = false).
    rewrite H.
    simpl.
    reflexivity.
  Qed.

  (* [bound_pos_of] = None implies not [r1] wire-bound. (Mirror of [is_wire_bound_pos_None].) *)
  Local Lemma is_wire_bound_pos_None_r1 (e : port_ref) :
    bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = None
      -> is_wire_bound_pos A Ar a b r1 e = false.
  Proof.
    intro H.
    change (match bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e with None => false | Some i => match conn_of_bound A (ru_conn r1) i with None => false | Some a => is_wire_conn A a end end = false).
    rewrite H.
    simpl.
    reflexivity.
  Qed.

  (* An [r2] wire-bound port is a [c d] port. *)
  Lemma is_wire_bound_pos_cd (e : port_ref) :
    is_wire_bound_pos A Ar c d r2 e = true -> fst e = c \/ fst e = d.
  Proof.
    intro H.
    destruct e as [ea ep].
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (ea, ep)) as [i|] eqn:Hbp.
    { (* bound_pos_of = Some i: ea = c or ea = d *)
      destruct (Nat.eqb ea c) eqn:Hac.
      { apply (proj1 (Nat.eqb_eq ea c)) in Hac. left. exact Hac. }
      destruct (Nat.eqb ea d) eqn:Had.
      { apply (proj1 (Nat.eqb_eq ea d)) in Had. right. exact Had. }
      { exfalso.
        unfold bound_pos_of in Hbp.
        rewrite Hac, Had in Hbp.
        simpl in Hbp.
        discriminate Hbp. } }
    { (* bound_pos_of = None: is_wire_bound_pos = false, contradicting [H] *)
      exfalso.
      assert (Hfalse : is_wire_bound_pos A Ar c d r2 (ea, ep) = false).
      { exact (is_wire_bound_pos_None (ea, ep) Hbp). }
      rewrite Hfalse in H. discriminate H. }
  Qed.

  (* A port [p] outside [c d] is not an [r2] wire-bound port. *)
  Local Lemma sc_p_not_wire_bound (p : port_ref) (Hpc : fst p <> c) (Hpd : fst p <> d) :
    is_wire_bound_pos A Ar c d r2 p = false.
  Proof.
    destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hwb.
    { (* true: a wire-bound port is a [c d] port, contradicting [Hpc]/[Hpd] *)
      apply (is_wire_bound_pos_cd p) in Hwb.
      destruct Hwb as [H|H].
      { exfalso. apply Hpc. exact H. }
      { exfalso. apply Hpd. exact H. } }
    { (* false *)
      reflexivity. }
  Qed.


  (* A wire-bound port of [r1] is an [a b] port. (Mirror of [is_wire_bound_pos_cd].) *)
  Lemma is_wire_bound_pos_ab (e : port_ref) :
    is_wire_bound_pos A Ar a b r1 e = true -> fst e = a \/ fst e = b.
  Proof.
    intro H.
    destruct e as [ea ep].
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (ea, ep)) as [i|] eqn:Hbp.
    { (* bound_pos_of = Some i: ea = a or ea = b *)
      destruct (Nat.eqb ea a) eqn:Hac.
      { apply (proj1 (Nat.eqb_eq ea a)) in Hac. left. exact Hac. }
      destruct (Nat.eqb ea b) eqn:Had.
      { apply (proj1 (Nat.eqb_eq ea b)) in Had. right. exact Had. }
      { exfalso.
        unfold bound_pos_of in Hbp.
        rewrite Hac, Had in Hbp.
        simpl in Hbp.
        discriminate Hbp. } }
    { (* bound_pos_of = None: is_wire_bound_pos = false, contradicting [H] *)
      exfalso.
      assert (Hfalse : is_wire_bound_pos A Ar a b r1 (ea, ep) = false).
      { exact (is_wire_bound_pos_None_r1 (ea, ep) Hbp). }
      rewrite Hfalse in H. discriminate H. }
  Qed.


  (* A port [p] outside [a b] is not an [r1] wire-bound port. (Mirror of [sc_p_not_wire_bound].) *)
  Lemma sc_p_not_wire_bound_r1 (p : port_ref) (Hpa : fst p <> a) (Hpb : fst p <> b) :
    is_wire_bound_pos A Ar a b r1 p = false.
  Proof.
    destruct (is_wire_bound_pos A Ar a b r1 p) eqn:Hwb.
    { (* true: a wire-bound port is a [a b] port, contradicting [Hpc]/[Hpd] *)
      apply (is_wire_bound_pos_ab p) in Hwb.
      destruct Hwb as [H|H].
      { exfalso. apply Hpa. exact H. }
      { exfalso. apply Hpb. exact H. } }
    { (* false *)
      reflexivity. }
  Qed.

  (* [sc_N2] (= splice [r2] over [N]) is well-formed. *)
  Local Lemma sc_wf2 : well_formed A Ar sc_N2.
  Proof.
    unfold sc_N2.
    apply (raw_splice_wf A Ar N c d r2 (fst (ru_lhs r2)) (snd (ru_lhs r2))).
    - exact Hol3.
    - exact Hol4.
    - destruct (ru_lhs r2) as [α β]; reflexivity.
    - exact Hwf.
    - exact Hap_cd.
    - exact Hr2.
    - exact Hc2.
  Qed.

  Local Lemma app_cons_local (x : port_ref) (l l2 : list port_ref) :
    (x :: l) ++ l2 = x :: (l ++ l2).
  Proof.
    reflexivity.
  Qed.

  (* The list of bound ports visited by the [r2] resolution walk from [b] with
     budget [n], including the starting port. Mirrors [resolve_wire_endpoint]:
     the walk stops when the budget is exhausted, the far endpoint is absent,
     the far endpoint is a bound port without a wire partner, or the far
     endpoint is a non-bound port. *)
  Local Fixpoint sc_walk (n : nat) (b : port_ref) : list port_ref :=
    match n with
    | 0 => nil
    | S n' =>
        match far_endpoint A N b with
        | None => b :: nil
        | Some e =>
            if is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e then
              match wire_partner_of A Ar c d r2 e with
              | None => b :: nil
              | Some e' => b :: sc_walk n' e'
              end
            else b :: nil
        end
    end.

  (* A [Some] result of the [r2] resolution walk means the walk list ends at a
     position [bl] whose far endpoint is [e] (a non-bound port): the walk
     stopped at [bl] because [e] is not a bound port. *)
  Local Lemma sc_walk_reaches_last (n : nat) :
    forall bs e : port_ref,
    resolve_wire_endpoint A Ar N c d r2 n bs = Some e ->
    exists bl pre, sc_walk n bs = pre ++ bl :: nil
    /\ far_endpoint A N bl = Some e
    /\ is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false.
  Proof.
    induction n as [|n' IHn']; intros bs e H.
    - inversion H.
    - simpl in H.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      + destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hib.
        * (* f bound: the walk continues to the wire partner *)
          destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp.
          -- apply IHn' in H as [bl [pre [Hwalk [Hfe_bl Hnb]]]].
             exists bl, (bs :: pre).
             split.
             { simpl. rewrite Hfe. simpl. rewrite Hib. simpl. rewrite Hwp. simpl. rewrite Hwalk. reflexivity. }
             { exact (conj Hfe_bl Hnb). }
          -- inversion H.
        * (* f non-bound: the walk stops at [bs], returning [f] *)
          change (Some f = Some e) in H.
          injection H as He.
          exists bs, nil.
          split.
          ** simpl. rewrite Hfe. simpl. rewrite Hib. simpl. reflexivity.
          ** rewrite <- He. exact (conj Hfe Hib).
      + inversion H.
  Qed.

  (* The next port of the [r2] resolution walk from [b]: [Some b'] if the walk
     steps from [b] to [b'], [None] if the walk stops at [b]. *)
  Local Definition sc_next (bs : port_ref) : option port_ref :=
    match far_endpoint A N bs with
    | None => None
    | Some e => if is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e then
                 wire_partner_of A Ar c d r2 e
               else None
    end.


  (* A wire-bound port is a bound port. *)
  Local Lemma sc_wire_bound_implies_bound (x xp : port_ref)
        (Hxp : wire_partner_of A Ar c d r2 x = Some xp) :
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d x = true.
  Proof.
    unfold is_bound_port, wire_partner_of in *.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d x) as [i|] eqn:Hbp.
    { simpl. reflexivity. }
    { simpl in Hxp. inversion Hxp. }
  Qed.

  (* The walk step is reversible through the wire involution: if the walk steps
     from [x] to [y] (via far endpoint [e]) and both are wire-bound (partners
     [xp], [yp]), then the walk steps from [yp] to [xp] (via far endpoint [x]). *)
  Local Lemma sc_step_rev (x y xp yp e : port_ref)
        (Hfe : far_endpoint A N x = Some e)
        (Hib : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true)
        (Hwpe : wire_partner_of A Ar c d r2 e = Some y)
        (Hxp : wire_partner_of A Ar c d r2 x = Some xp)
        (Hyp : wire_partner_of A Ar c d r2 y = Some yp) :
    far_endpoint A N yp = Some x
    /\ is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d x = true
    /\ wire_partner_of A Ar c d r2 x = Some xp.
  Proof.
    assert (Hcd : c <> d).
    { unfold is_active_pair in Hap_cd.
      destruct Hap_cd as [Hcd _]. exact Hcd. }
    (* [yp = e] (wire involution: the partner of [y] is [e]) *)
    assert (Hype : yp = e).
    { apply (wire_partner_sym A Ar c d r2 Hcd Hc2 e y) in Hwpe as Hwpe'.
      rewrite Hyp in Hwpe'.
      injection Hwpe' as He. subst yp. reflexivity. }
    (* [far_endpoint yp = Some x] (far-endpoint symmetry) *)
    assert (Hfey : far_endpoint A N yp = Some x).
    { subst yp.
      exact (far_endpoint_sym A Ar N Hwf x e Hfe). }
    split.
    { exact Hfey. }
    { split.
      { exact (sc_wire_bound_implies_bound x xp Hxp). }
      { exact Hxp. } }
  Qed.

  (* A list [l] is a valid [r2] resolution walk: every consecutive pair is a
     walk step. *)
  Inductive sc_walks : list port_ref -> Prop :=
  | sc_walks_nil : sc_walks nil
  | sc_walks_single (x : port_ref) : sc_walks (x :: nil)
  | sc_walks_step (x y : port_ref) (rest : list port_ref)
      (H : sc_next x = Some y) (Hrest : sc_walks (y :: rest)) :
      sc_walks (x :: y :: rest).

  (* A non-empty [sc_walk] list starts at its start port. *)
  Local Lemma sc_walk_head (n : nat) :
    forall (bs : port_ref) (l : list port_ref) (H : sc_walk n bs = l)
           (Hnl : l <> nil) (x : port_ref) (rest : list port_ref),
      l = x :: rest -> x = bs.
  Proof.
    induction n as [|n' IHn']; intros bs l H Hnl x rest Hlr.
    - (* [n = 0]: [sc_walk 0 bs = nil] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold sc_walk in Hcomb. simpl in Hcomb.
      inversion Hcomb.
    - (* [n = S n'] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold sc_walk in Hcomb. cbn in Hcomb.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      { (* far endpoint present: [Some f] *)
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hib.
        { destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp.
          { (* walk continues: [Hcomb : bs :: sc_walk n' fp = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. }
          { (* no wire partner: [Hcomb : bs :: nil = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. } }
        { (* far endpoint not a bound port: [Hcomb : bs :: nil = x :: rest] *)
          injection Hcomb as Hx Hrest. subst x. reflexivity. } }
      { (* no far endpoint: [Hcomb : bs :: nil = x :: rest] *)
        injection Hcomb as Hx Hrest. subst x. reflexivity. }
  Qed.

  (* Every [sc_walk] list is a valid walk. *)
  Local Lemma sc_walk_is_walks (n : nat) : forall bs, sc_walks (sc_walk n bs).
  Proof.
    induction n as [|n' IHn']; intros bs.
    - simpl. now exact sc_walks_nil.
    - destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      { (* far endpoint present: case-split on whether it is a bound port *)
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hib.
        { destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp.
          { (* walk continues to the wire partner [fp] *)
            unfold sc_walk.
            rewrite Hfe. rewrite Hib. rewrite Hwp.
            simpl.
            (* goal: [sc_walks (bs :: sc_walk n' fp)]; split on the tail *)
            destruct (sc_walk n' fp) as [|fp' rest] eqn:Hsw.
            { (* tail is nil: single-element walk *)
              fold sc_walk.
              rewrite Hsw.
              now exact (sc_walks_single bs). }
            { (* tail is [fp' :: rest] *)
              fold sc_walk.
              rewrite Hsw.
              apply (sc_walks_step bs fp' rest).
              { (* [sc_next bs = Some fp'] *)
                unfold sc_next.
                rewrite Hfe. rewrite Hib. rewrite Hwp.
                (* goal: [Some fp = Some fp']; the tail head [fp'] is [fp] *)
                assert (Hfp' : fp' = fp).
                { refine (sc_walk_head n' fp (fp' :: rest) Hsw _ fp' rest eq_refl).
                  intro Hnil. inversion Hnil. }
                subst fp'. reflexivity. }
              { (* [sc_walks (fp' :: rest)] is [sc_walks (sc_walk n' fp)] *)
                pose proof (IHn' fp) as Hih.
                rewrite Hsw in Hih.
                exact Hih. } } }
          { (* no wire partner: the walk stops at [bs] *)
            unfold sc_walk.
            rewrite Hfe. rewrite Hib. rewrite Hwp.
            simpl. now exact (sc_walks_single bs). } }
        { (* far endpoint not a bound port: the walk stops at [bs] *)
          unfold sc_walk.
          rewrite Hfe. rewrite Hib.
          simpl. now exact (sc_walks_single bs). } }
      { (* no far endpoint: the walk stops at [bs] *)
        unfold sc_walk.
        rewrite Hfe.
        simpl. now exact (sc_walks_single bs). }
  Qed.

  (* The wire partner of [x], or [x] itself if [x] has no wire partner. *)
  Local Definition sc_partner (x : port_ref) : port_ref :=
    match wire_partner_of A Ar c d r2 x with
    | Some y => y
    | None => x
    end.

  (* Two bound ports with the same non-bound far endpoint are equal
     (far-endpoint symmetry). *)
  Local Lemma sc_walk_last_is_f (bl f qi : port_ref)
        (Hfe_bl : far_endpoint A N bl = Some qi)
        (Hff : far_endpoint A N f = Some qi) :
    bl = f.
  Proof.
    assert (H1 : far_endpoint A N qi = Some bl).
    { exact (far_endpoint_sym A Ar N Hwf bl qi Hfe_bl). }
    assert (H2 : far_endpoint A N qi = Some f).
    { exact (far_endpoint_sym A Ar N Hwf f qi Hff). }
    rewrite H2 in H1.
    injection H1 as He.
    exact (eq_sym He).
  Qed.



  (* If [f] and [bi] are wire-bound ports resolving to the same endpoint [qi],
     and [bi]'s wire partner [bj] resolves to [qj], then [f]'s wire partner
     [fp] also resolves to [qj]. Both resolution walks end at the same
     terminal port (same far endpoint), so one start lies on the other's walk;
     mirroring that walk across the wires puts the two partners on a single
     walk, which forces them to resolve to the same endpoint. *)
  Lemma none_neq_some (x : port_ref) : None <> Some x.
  Proof. intros H. discriminate H. Qed.
  Lemma r2_partner_resolves (a1 a2 : nat) (r : Rule A)
        (Hneq : a1 <> a2)
        (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
        (f fp bi bj qi qj : port_ref)
        (Hwpf : wire_partner_of A Ar a1 a2 r f  = Some fp)
        (Hwpbi: wire_partner_of A Ar a1 a2 r bi = Some bj)
        (Hwbf : is_wire_bound_pos A Ar a1 a2 r f  = true)
        (Hwbbi: is_wire_bound_pos A Ar a1 a2 r bi = true)
        (Hresf : resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) f  = Some qi)
        (Hresbi: resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bi = Some qi)
        (Hresbj: resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bj = Some qj)
        (Hnot_fresh : ~ is_fresh_handoff_target A Ar N r qi) :
    resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) fp = Some qj.
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    set (n  := aa + ab).
    change (resolve_wire_endpoint_ho A Ar N a1 a2 r n f  = Some qi) in Hresf.
    change (resolve_wire_endpoint_ho A Ar N a1 a2 r n bi = Some qi) in Hresbi.
    change (resolve_wire_endpoint_ho A Ar N a1 a2 r n bj = Some qj) in Hresbj.
    change (resolve_wire_endpoint_ho A Ar N a1 a2 r n fp = Some qj).
    destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n f qi Hresf)
      as [tl1 [bterm1 [Hc1r [Hlast1 Hfe1_or]]]].
    destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n bi qi Hresbi)
      as [tl2 [bterm2 [Hc2r [Hlast2 Hfe2_or]]]].
    destruct Hfe1_or as [Hfe1p|Hho1].
    { destruct Hfe2_or as [Hfe2p|Hho2].
      { (* plain/plain: continue with main proof *)
        assert (Hterm : bterm1 = bterm2).
        { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 qi
                 (proj1 Hfe1p) (proj1 Hfe2p)). }
        subst bterm2.
        destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 f bi (f :: tl1) (bi :: tl2) Hc1r Hc2r bterm1 Hlast1 Hlast2)
          as [Hfwd|Hrev].
        { (* Case FWD: bi lies on a t_chain from f *)
          destruct Hfwd as [l [Hcl Hbiin]].
          assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
          { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn f l Hcl Hwbf). }
          assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
          { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
            apply Hwb_all. exact Hx. }
          assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
          { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
            apply Hwb_all. exact Hx. }
          destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                     f bi l Hcl Hbiin Hbound Hwire)
            as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
          rewrite Hwpf in Hwpu. injection Hwpu as Hfpu. subst pu.
          rewrite Hwpbi in Hwpv. injection Hwpv as Hbiv. subst pv.
          apply (t_chain_on_resolves_ho A Ar N a1 a2 r n bj fp qj l' Hcl' Hpuin Hresbj).
        }
        { (* Case REV: f lies on a t_chain from bi *)
          destruct Hrev as [l [Hcl Hfin]].
          assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
          { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bi l Hcl Hwbbi). }
          assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
          { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
            apply Hwb_all. exact Hx. }
          assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
          { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
            apply Hwb_all. exact Hx. }
          destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                     bi f l Hcl Hfin Hbound Hwire)
            as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
          rewrite Hwpbi in Hwpu. injection Hwpu as Hbipu. subst pu.
          rewrite Hwpf in Hwpv. injection Hwpv as Hfpv. subst pv.
          assert (Hwbf' : is_wire_bound_pos A Ar a1 a2 r fp = true).
          { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f fp Hwbf Hwpf). }
          assert (Hwbbj : is_wire_bound_pos A Ar a1 a2 r bj = true).
          { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn bi bj Hwbbi Hwpbi). }
          destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n bj qj Hresbj)
            as [tlb [btb [Hcbj [Hlastbj Hfebj_or]]]].
          assert (Hstepbtb : t_step A Ar N a1 a2 r aa ab btb = None).
          { destruct Hfebj_or as [Hpl|Hho].
            - unfold t_step. unfold aa, ab. rewrite (proj1 Hpl). simpl.
              rewrite (proj2 Hpl). simpl. reflexivity.
            - destruct Hho as [fh [ih [ch [ph Hbody3]]]].
              destruct Hbody3 as [Hfef Hrest3].
              destruct Hrest3 as [Hibh Hrest3].
              destruct Hrest3 as [Hwph Hrest3].
              destruct Hrest3 as [Hbph Hrest3].
              destruct Hrest3 as [Hcbh Hrest3].
              destruct Hrest3 as [Hcinh Hrest3].
              destruct Hrest3 as [Hhoph Hqh].
              unfold t_step. unfold aa, ab. rewrite Hfef. simpl.
              rewrite Hibh, Hwph. reflexivity. }
          destruct (t_chain_reach_terminating A Ar N a1 a2 r aa ab
                     fp bj l' (bj :: tlb) btb
                     Hcl' Hpuin Hcbj Hlastbj Hstepbtb)
            as [lfp [Hclfp [Hlastfp Hstepfp]]].
          assert (Hlenfp : length lfp <= n).
          { apply (t_chain_terminating_len_bound A Ar N a1 a2 r aa ab Hneq Hconn
                   fp lfp btb Hclfp Hlastfp Hstepfp Hwbf'). }
          assert (Hlenbj : length (bj :: tlb) <= n).
          { apply (t_chain_terminating_len_bound A Ar N a1 a2 r aa ab Hneq Hconn
                   bj (bj :: tlb) btb Hcbj Hlastbj Hstepbtb Hwbbj). }
          destruct Hfebj_or as [Hpl|Hho].
          - apply (t_chain_terminating_resolves_ho A Ar N a1 a2 r n fp btb lfp qj
                   Hclfp Hlastfp Hstepfp (proj1 Hpl) (proj2 Hpl) Hlenfp).
          - destruct Hho as [fh [ih [ch [ph Hbody4]]]].
            destruct Hbody4 as [Hfef Hrest4].
            destruct Hrest4 as [Hibh Hrest4].
            destruct Hrest4 as [Hwph Hrest4].
            destruct Hrest4 as [Hbph Hrest4].
            destruct Hrest4 as [Hcbh Hrest4].
            destruct Hrest4 as [Hcinh Hrest4].
            destruct Hrest4 as [Hhoph Hqh].
            assert (Hresfp : resolve_wire_endpoint_ho A Ar N a1 a2 r n fp = Some (freshen_pr A N ph)).
            { apply (t_chain_terminating_resolves_ho_handoff A Ar N a1 a2 r n fp btb lfp
                     fh ih ch ph Hclfp Hlastfp Hstepfp Hfef Hibh Hwph Hbph Hcbh Hcinh Hhoph Hlenfp). }
            rewrite <- Hqh in Hresfp.
            exact Hresfp.
        }
      }
      { (* plain/hand-off: contradiction *)
        case Hho2 as [f2 [i2 [c2 [p2 Hbody2]]]].
        destruct Hbody2 as [Hfe2f Hrest2].
        destruct Hrest2 as [Hib2 Hrest2].
        destruct Hrest2 as [Hwp2 Hrest2].
        destruct Hrest2 as [Hbp2 Hrest2].
        destruct Hrest2 as [Hcb2 Hrest2].
        destruct Hrest2 as [Hcin2 Hrest2].
        destruct Hrest2 as [Hho2p Hq2].
        exfalso. apply Hnot_fresh.
        eexists p2. split.
        - eexists c2. split; auto.
        - auto. } }
    { (* hand-off: contradiction *)
      case Hho1 as [f1 [i1 [c1 [p1 Hbody1]]]].
      destruct Hbody1 as [Hfe1f Hrest1].
      destruct Hrest1 as [Hib1 Hrest1].
      destruct Hrest1 as [Hwp1 Hrest1].
      destruct Hrest1 as [Hbp1 Hrest1].
      destruct Hrest1 as [Hcb1 Hrest1].
      destruct Hrest1 as [Hcin1 Hrest1].
      destruct Hrest1 as [Hho1p Hq1].
      exfalso. apply Hnot_fresh.
      eexists p1. split.
      - eexists c1. split; auto.
      - auto. }
  Qed.

  (* The far endpoint of a port [p] of [N] outside [c d], in [sc_N2], is the
     [r2]-absorbed image of its far endpoint in [N]: if the far endpoint [f] is
     an [r2] wire-bound port, [p]'s link is dropped and rejoined by the [r2] wire
     materialization, so the far endpoint jumps to the resolved external endpoint
     of the other side of the [r2] wire; otherwise the link is kept and rewired
     by [rw2'e]. *)
  Lemma sc_far_endpoint (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpc : fst p <> c) (Hpd : fst p <> d) :
    far_endpoint A sc_N2 p
      = match far_endpoint A N p with
        | None => None
        | Some f => if is_wire_bound_pos A Ar c d r2 f then r2_jump f else Some (rw2'e f)
        end.
  Proof.
    destruct (far_endpoint A N p) as [f|] eqn:Hfp.
    { (* Some f *)
      destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb.
      { (* f wire-bound: r2_jump f *)
        (* [f]'s far endpoint in [N] is [p] (symmetry), and [p] is not a
           bound port, so [r2res f = Some p] when [sc_bb2 > 0]. The
           materialized wire link joins [r2res f] and [r2_jump f]. *)
        assert (Hff : far_endpoint A N f = Some p).
        { apply (far_endpoint_sym A Ar N Hwf p f). exact Hfp. }
        assert (Hnb : is_bound_port (Ar (fst (ru_lhs r2)))
                             (Ar (snd (ru_lhs r2))) c d p = false).
        { unfold is_bound_port, bound_pos_of.
          destruct p as [px pp].
          destruct (Nat.eqb px c) eqn:Hxc.
          { exfalso. apply (proj1 (Nat.eqb_eq px c)) in Hxc.
            apply Hpc. exact Hxc. }
          destruct (Nat.eqb px d) eqn:Hxd.
          { exfalso. apply (proj1 (Nat.eqb_eq px d)) in Hxd.
            apply Hpd. exact Hxd. }
          simpl. reflexivity. }
        destruct (r2_jump f) as [t|] eqn:Hjump.
        { (* Some t: p's unique link in sc_N2 joins p and t *)
          destruct (r2res f) as [p'|] eqn:Hr2resf.
          { (* r2res f = Some p': show p' = p *)
            assert (Hpp : p' = p).
            { unfold r2res in Hr2resf.
              destruct sc_bb2 as [|nbb].
              { (* sc_bb2 = 0: r2res f = None, contradiction *)
                unfold resolve_wire_endpoint_ho in Hr2resf.
                simpl in Hr2resf.
                change (None = Some p') in Hr2resf.
                inversion Hr2resf. }
              { (* sc_bb2 = S nbb: p is not a bound port, so the walk stops at p *)
                unfold resolve_wire_endpoint_ho in Hr2resf.
                simpl in Hr2resf.
                rewrite Hff in Hr2resf.
                rewrite Hnb in Hr2resf.
                simpl in Hr2resf.
                change (Some p = Some p') in Hr2resf.
                inversion Hr2resf. subst p'. reflexivity. } }
            subst p'.
            (* [l0] is the link of [N] joining [p] and [f]; it is dropped
               from [Lk2] because [f] is wire-bound *)
            apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
              as [l0 [Hl0N [Hl0p Hl0f]]].
            (* [f] is wire-bound and [l0] is incident to [f], so [l0] is
               dropped from [Lk2]. *)
            assert (Hliwb : link_incident_wire_bound A Ar c d r2 l0 = true).
            { change (is_wire_bound_pos A Ar c d r2 (fst l0) ||
                      is_wire_bound_pos A Ar c d r2 (snd l0) = true).
              destruct Hl0f as [Hl0f|Hl0f].
              { now (rewrite Hl0f; rewrite Hwb; simpl; reflexivity). }
              { now (rewrite Hl0f; rewrite Hwb;
                    rewrite (orb_true_r (is_wire_bound_pos A Ar c d r2
                                          (fst l0)));
                    reflexivity). } }
            assert (Hl0drop : ~ In l0 Lk2).
            { intro H.
              apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link c d l')
                     && negb (link_incident_wire_bound A Ar c d r2 l'))
                     l0 (nt_links N))) in H.
              destruct H as [_ Hfilt].
              rewrite Hliwb in Hfilt.
              now lia. }
            (* [p] is not an end of any fresh link of [sc_N2] *)
            assert (Hpnfresh : forall l, In l cfl2 -> ~ link_end l p).
            { intros l Hl Hle.
              exact (sc_p_not_in_cfl2 p Hp l Hl Hle). }
            (* [c <> d] (from the active pair) *)
            assert (Hcd : c <> d).
            { unfold is_active_pair in Hap_cd.
              destruct Hap_cd as [Hcd _]. exact Hcd. }
            (* [rw2'e] reflects into [p]: if [rw2'e e = p] then [e = p]
               ([p] is not a freshened port) *)
            assert (Hrwe_p : forall e, rw2'e e = p -> e = p).
            { intros e He.
              unfold rw2'e in He.
              pose proof (rewire_endpoint_cases A Ar N c d r2 Hcd e) as Hrc.
              destruct Hrc as [Heq|Hfr].
              { rewrite Heq in He. exact He. }
              { destruct Hfr as [pr Hfr].
                rewrite Hfr in He.
                destruct p as [py pq].
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pr py pq).
                { exact He. }
                { exact Hp. } } }
            (* [p] is not an end of any kept link of [sc_N2] *)
            assert (Hpnkept : forall l, In l (map crw2' Lk2) -> ~ link_end l p).
            { intros l Hl Hle.
              apply (proj1 (in_map_iff crw2' Lk2 l)) in Hl
                as [l0' [Hl0'l Hl0N']].
              assert (Hl0'p : link_end l0' p).
              { unfold crw2', rw2', rewire_link in Hl0'l.
                subst l.
                apply (proj1 (link_end_mk_link
                       (rewire_endpoint A Ar N c d r2 (fst l0'),
                        rewire_endpoint A Ar N c d r2 (snd l0')) p)) in Hle.
                destruct Hle as [Hle|Hle].
                { assert (Hf : fst l0' = p).
                  { apply (Hrwe_p (fst l0')). exact Hle. }
                  now (left; exact Hf). }
                { assert (Hs : snd l0' = p).
                  { apply (Hrwe_p (snd l0')). exact Hle. }
                  now (right; exact Hs). } }
              assert (Hl0'N : In l0' (nt_links N)).
              { apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link c d l')
                     && negb (link_incident_wire_bound A Ar c d r2 l'))
                     l0' (nt_links N))) in Hl0N'.
                exact (proj1 Hl0N'). }
              assert (Hneq : l0 <> l0').
              { intro Heq.
                apply Hl0drop.
                rewrite <- Heq in Hl0N'.
                exact Hl0N'. }
              exfalso.
              apply (wf_ports Hwf p l0 l0' Hl0N Hl0'N Hneq).
              split.
              { exact Hl0p. }
              { exact Hl0'p. } }
            (* Extract the wire connection [c0] containing [f] at position [i] *)
            unfold is_wire_bound_pos in Hwb.
            destruct (bound_pos_of (Ar (fst (ru_lhs r2)))
                                   (Ar (snd (ru_lhs r2))) c d f)
              as [i|] eqn:Hbp.
            { destruct (conn_of_bound A (ru_conn r2) i) as [c0|] eqn:Hcob.
              { change (is_wire_conn A c0 = true) in Hwb.
                (* [f'] is [f]'s wire partner; [r2res f' = Some t] *)
                unfold r2_jump in Hjump.
                destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp.
                { unfold r2res in Hjump.
                  (* [c0] is in [ru_conn r2] *)
                  assert (Hc0in : In c0 (ru_conn r2)).
                  { unfold conn_of_bound in Hcob.
                    apply (proj1 (find_some _ _ Hcob)). }
                  (* The wire positions of [c0] *)
                  destruct (wire_positions A c0) as [[wj wk]|] eqn:Hwpc.
                  { (* Some (wj, wk): case-split on which position is [f]'s *)
                    destruct (Nat.eqb wj i) eqn:Hwji.
                    { (* wj = i: [f] at [wj], [f'] at [wk] *)
                      (* [f = bound_port_of_pos ... wj] *)
                      assert (Hfwj : f = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wj).
                      { apply (bound_pos_of_Some_inv
                             (Ar (fst (ru_lhs r2)))
                             (Ar (snd (ru_lhs r2))) c d Hcd f wj).
                        { set (Hi := bound_pos_of_Some_range
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d f i Hbp).
                          now (rewrite <- (proj1 (Nat.eqb_eq wj i) Hwji)
                                in Hi; exact Hi). }
                        { now (rewrite <- (proj1 (Nat.eqb_eq wj i) Hwji)
                              in Hbp; exact Hbp). } }
                      (* [f' = bound_port_of_pos ... wk] (from [wire_partner_of]) *)
                      assert (Hfwk : f' = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wk).
                      { unfold wire_partner_of in Hwp.
                        rewrite Hbp in Hwp.
                        rewrite Hcob in Hwp.
                        rewrite Hwpc in Hwp.
                        rewrite Hfwj in Hwp.
                        assert (Heq : port_ref_eqb
                                       (bound_port_of_pos
                                          (Ar (fst (ru_lhs r2)))
                                          (Ar (snd (ru_lhs r2))) c d wj)
                                       (bound_port_of_pos
                                          (Ar (fst (ru_lhs r2)))
                                          (Ar (snd (ru_lhs r2))) c d wj)
                              = true).
                        { apply (proj2 (port_ref_eqb_spec
                               (bound_port_of_pos
                                  (Ar (fst (ru_lhs r2)))
                                  (Ar (snd (ru_lhs r2))) c d wj)
                               (bound_port_of_pos
                                  (Ar (fst (ru_lhs r2)))
                                  (Ar (snd (ru_lhs r2))) c d wj))).
                          reflexivity. }
                        rewrite Heq in Hwp.
                        simpl in Hwp.
                        injection Hwp as Hinj.
                        subst f'.
                        reflexivity. }
                      (* The wire link for [c0] is [mk_link p t] *)
                      assert (Hwlc0 : wire_link A Ar N c d r2 c0
                                     = Some (mk_link p t)).
                      { unfold wire_link.
                        rewrite Hwpc.
                        rewrite <- Hfwj.
                        rewrite <- Hfwk.
                        change (match resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 f,
                                 resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 f' with
                                | Some qi, Some qj => Some (mk_link qi qj)
                                | _, _ => None
                                end = Some (mk_link p t)).
                        unfold r2res in Hr2resf.
                        rewrite Hr2resf.
                        rewrite Hjump.
                        now (simpl; reflexivity). }
                      (* [mk_link p t] is a link of [wl2] (materialized by [c0]) *)
                      assert (Hwl : In (mk_link p t) wl2).
                      { unfold wl2, wire_links.
                        apply (In_In_remove_dup_links (mk_link p t) _).
                        apply (proj2 (in_flat_map _ (ru_conn r2) (mk_link p t))).
                        exists c0.
                        split.
                        { exact Hc0in. }
                        { rewrite Hwlc0.
                          now (simpl; left; reflexivity). } }
                      set (lt := mk_link p t).
                      (* [lt] is a link of [sc_N2] *)
                      assert (HltN2 : In lt (nt_links sc_N2)).
                      { rewrite sc_links_N2.
                        apply (proj2 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2)
                                                lt)).
                        right.
                        apply (proj2 (in_app_iff cfl2 wl2 lt)).
                        right.
                        exact Hwl. }
                      (* [p] <> [t] (the two ends of the link) *)
                      assert (Hpt : p <> t).
                      { intro Heq.
                        assert (Hends : fst (mk_link p t) <> snd (mk_link p t)).
                        { exact (wf_ends sc_wf2 (mk_link p t) HltN2). }
                        unfold mk_link in Hends.
                        destruct (PortRefOrder.leb p t) eqn:Hord.
                        { change (p <> t) in Hends.
                          exfalso. apply Hends. exact Heq. }
                        { change (t <> p) in Hends.
                          exfalso. apply Hends. symmetry. exact Heq. } }
                      (* [lt] is the unique link of [sc_N2] incident to [p]
                         (well-formedness of [sc_N2]) *)
                      assert (Huniq : forall l', In l' (nt_links sc_N2)
                                                 -> link_end l' p
                                                 -> l' = lt).
                      { intros l' Hl'N2 Hl'p.
                        destruct (classic (l' = lt)) as [H|H].
                        { exact H. }
                        { exfalso.
                          apply (wf_ports sc_wf2 p lt l'
                                 HltN2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                          split.
                          { apply (proj2 (link_end_mk_link (p, t) p)).
                            now (simpl; left; reflexivity). }
                          { exact Hl'p. } } }
                      (* [lt] joins [p] and [t] *)
                      assert (Hltp : link_end lt p).
                      { apply (proj2 (link_end_mk_link (p, t) p)).
                        now (simpl; left; reflexivity). }
                      assert (Hltt : link_end lt t).
                      { apply (proj2 (link_end_mk_link (p, t) t)).
                        now (simpl; right; reflexivity). }
                      (* conclude *)
                      change (far_endpoint_in A (nt_links sc_N2) p = Some t).
                      apply (far_endpoint_in_Some_of_unique
                             (nt_links sc_N2) p t Hpt).
                      exists lt.
                      tauto. }
                    { (* wk = i: [f] at [wk], [f'] at [wj] *)
                      (* [c0] carries bound [i] at one of its wire positions *)
                      assert (Hci : conn_contains_bound A c0 i = true).
                      { unfold conn_of_bound in Hcob.
                        apply (proj2 (find_some _ _ Hcob)). }
                      assert (Hik : i = wj \/ i = wk).
                      { unfold conn_contains_bound in Hci.
                        destruct c0 as [e1 e2]; destruct e1 as [i1|p1];
                          destruct e2 as [i2|p2];
                          simpl in Hci, Hwpc; try discriminate Hwpc.
                        injection Hwpc as Hi1 Hik1. subst i1 i2.
                        apply (proj1 (orb_true_iff (Nat.eqb wj i)
                                                   (Nat.eqb wk i))) in Hci.
                        destruct Hci as [Hci|Hci].
                        - apply (proj1 (Nat.eqb_eq wj i)) in Hci.
                          left. exact (eq_sym Hci).
                        - apply (proj1 (Nat.eqb_eq wk i)) in Hci.
                          right. exact (eq_sym Hci). }
                      destruct Hik as [Hik|Hik].
                      { (* i = wj: contradicts [(wj =? i) = false] *)
                        rewrite Hik in Hwji.
                        assert (Htt : (wj =? wj) = true).
                        { apply (proj2 (Nat.eqb_eq wj wj)). reflexivity. }
                        rewrite Htt in Hwji.
                        discriminate Hwji. }
                      (* [i = wk] *)
                      subst i.
                      (* [f = bound_port_of_pos ... wk] *)
                      assert (Hfwk : f = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wk).
                      { apply (bound_pos_of_Some_inv
                             (Ar (fst (ru_lhs r2)))
                             (Ar (snd (ru_lhs r2))) c d Hcd f wk).
                        { exact (bound_pos_of_Some_range
                                 (Ar (fst (ru_lhs r2)))
                                 (Ar (snd (ru_lhs r2))) c d f wk Hbp). }
                        { exact Hbp. } }
                      (* [f' = bound_port_of_pos ... wj] (the other side of
                         the wire) *)
                      assert (Hfwj : f' = bound_port_of_pos
                                         (Ar (fst (ru_lhs r2)))
                                         (Ar (snd (ru_lhs r2))) c d wj).
                      { unfold wire_partner_of in Hwp.
                        rewrite Hbp in Hwp.
                        rewrite Hcob in Hwp.
                        rewrite Hwpc in Hwp.
                        rewrite Hfwk in Hwp.
                        (* the if-condition is false: [bpp wk] <> [bpp wj] *)
                        assert (Hwjk : wj <> wk).
                        { intro Heq.
                          rewrite Heq in Hwji.
                          assert (Htt : (wk =? wk) = true).
                          { apply (proj2 (Nat.eqb_eq wk wk)). reflexivity. }
                          rewrite Htt in Hwji.
                          discriminate Hwji. }
                        assert (Hneq : port_ref_eqb
                                        (bound_port_of_pos
                                           (Ar (fst (ru_lhs r2)))
                                           (Ar (snd (ru_lhs r2))) c d wk)
                                        (bound_port_of_pos
                                           (Ar (fst (ru_lhs r2)))
                                           (Ar (snd (ru_lhs r2))) c d wj)
                             = false).
                        { destruct (port_ref_eqb
                                    (bound_port_of_pos
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d wk)
                                    (bound_port_of_pos
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d wj))
                          eqn:Htrue.
                          { (* true: [bpp wk] = [bpp wj], so [wk = wj] *)
                            apply (proj1 (port_ref_eqb_spec
                                  (bound_port_of_pos
                                     (Ar (fst (ru_lhs r2)))
                                     (Ar (snd (ru_lhs r2))) c d wk)
                                  (bound_port_of_pos
                                     (Ar (fst (ru_lhs r2)))
                                     (Ar (snd (ru_lhs r2))) c d wj))) in Htrue.
                            assert (Hww : wk = wj).
                            { apply (bound_port_of_pos_inj
                                   (Ar (fst (ru_lhs r2)))
                                   (Ar (snd (ru_lhs r2))) c d Hcd wk wj).
                              { exact (bound_pos_of_Some_range
                                       (Ar (fst (ru_lhs r2)))
                                       (Ar (snd (ru_lhs r2))) c d f wk Hbp). }
                              { exact (conn_pos_in_range A Ar
                                       (ru_lhs r2) (ru_rhs r2) (ru_conn r2)
                                       Hc2 c0 Hc0in wj
                                       (proj1 (wire_positions_contains A c0
                                                  wj wk Hwpc))). }
                              { exact Htrue. } }
                            exfalso. apply Hwjk. symmetry. exact Hww. }
                          { (* false *)
                            reflexivity. } }
                        rewrite Hneq in Hwp.
                        simpl in Hwp.
                        injection Hwp as Hinj.
                        subst f'.
                        reflexivity. }
                      (* The wire link for [c0] is [mk_link p t] *)
                      assert (Hwlc0 : wire_link A Ar N c d r2 c0
                                     = Some (mk_link p t)).
                      { unfold wire_link.
                        rewrite Hwpc.
                        rewrite <- Hfwj.
                        rewrite <- Hfwk.
                        change (match resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 f',
                                 resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 f with
                                | Some qi, Some qj => Some (mk_link qi qj)
                                | _, _ => None
                                end = Some (mk_link p t)).
                        unfold r2res in Hr2resf.
                        rewrite Hjump.
                        rewrite Hr2resf.
                        now (rewrite (mk_link_comm t p); reflexivity). }
                      (* [mk_link p t] is a link of [wl2] (materialized by
                         [c0]) *)
                      assert (Hwl : In (mk_link p t) wl2).
                      { unfold wl2, wire_links.
                        apply (In_In_remove_dup_links (mk_link p t) _).
                        apply (proj2 (in_flat_map _ (ru_conn r2)
                                               (mk_link p t))).
                        exists c0.
                        split.
                        { exact Hc0in. }
                        { rewrite Hwlc0.
                          now (simpl; left; reflexivity). } }
                      set (lt := mk_link p t).
                      (* [lt] is a link of [sc_N2] *)
                      assert (HltN2 : In lt (nt_links sc_N2)).
                      { rewrite sc_links_N2.
                        apply (proj2 (in_app_iff (map crw2' Lk2)
                                                 (cfl2 ++ wl2) lt)).
                        right.
                        apply (proj2 (in_app_iff cfl2 wl2 lt)).
                        right.
                        exact Hwl. }
                      (* [p] <> [t] (the two ends of the link) *)
                      assert (Hpt : p <> t).
                      { intro Heq.
                        assert (Hends : fst (mk_link p t)
                                               <> snd (mk_link p t)).
                        { exact (wf_ends sc_wf2 (mk_link p t) HltN2). }
                        unfold mk_link in Hends.
                        destruct (PortRefOrder.leb p t) eqn:Hord.
                        { change (p <> t) in Hends.
                          exfalso. apply Hends. exact Heq. }
                        { change (t <> p) in Hends.
                          exfalso. apply Hends. symmetry. exact Heq. } }
                      (* [lt] is the unique link of [sc_N2] incident to [p]
                         (well-formedness of [sc_N2]) *)
                      assert (Huniq : forall l', In l' (nt_links sc_N2)
                                                 -> link_end l' p
                                                 -> l' = lt).
                      { intros l' Hl'N2 Hl'p.
                        destruct (classic (l' = lt)) as [H|H].
                        { exact H. }
                        { exfalso.
                          apply (wf_ports sc_wf2 p lt l'
                                 HltN2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                          split.
                          { apply (proj2 (link_end_mk_link (p, t) p)).
                            now (simpl; left; reflexivity). }
                          { exact Hl'p. } } }
                      (* [lt] joins [p] and [t] *)
                      assert (Hltp : link_end lt p).
                      { apply (proj2 (link_end_mk_link (p, t) p)).
                        now (simpl; left; reflexivity). }
                      assert (Hltt : link_end lt t).
                      { apply (proj2 (link_end_mk_link (p, t) t)).
                        now (simpl; right; reflexivity). }
                      (* conclude *)
                      change (far_endpoint_in A (nt_links sc_N2) p
                             = Some t).
                      apply (far_endpoint_in_Some_of_unique
                             (nt_links sc_N2) p t Hpt).
                      exists lt.
                      tauto. } }
                  { (* None: [c0] is not a wire, contradicting [Hwb] *)
                    unfold is_wire_conn in Hwb.
                    unfold wire_positions in Hwpc.
                    destruct c0 as [e1 e2]; destruct e1 as [i1|p1];
                      destruct e2 as [i2|p2];
                      simpl in Hwb, Hwpc;
                      now (try discriminate Hwpc; discriminate Hwb). } }
                { inversion Hjump. } }
              { inversion Hwb. } }
            { inversion Hwb. } }
          { (* r2res f = None: contradicts [r2_jump f = Some t] *)
            unfold r2_jump in Hjump.
            unfold r2res in Hjump, Hr2resf.
            destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp2.
            { (* wire_partner_of f = Some f' *)
              destruct sc_bb2 as [|nbb].
              { (* sc_bb2 = 0: [r2res f' = None] *)
                change (None = Some t) in Hjump.
                inversion Hjump. }
              { (* sc_bb2 = S nbb: p is not a bound port, so r2res f = Some p *)
                unfold resolve_wire_endpoint_ho in Hr2resf.
                simpl in Hr2resf.
                rewrite Hff in Hr2resf.
                rewrite Hnb in Hr2resf.
                simpl in Hr2resf.
                change (Some p = None) in Hr2resf.
                inversion Hr2resf. } }
            { inversion Hjump. } } }
        { (* None: [r2_jump f = None] — [p] is an end of no link of [sc_N2] *)
          change (far_endpoint_in A (nt_links sc_N2) p = None).
          apply (far_endpoint_in_None_when_no_link (nt_links sc_N2) p).
          intros l Hl Hle.
          rewrite sc_links_N2 in Hl.
          apply (proj1 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l)) in Hl.
          destruct Hl as [Hl1 | Hl23].
          { (* [map crw2' Lk2]: [p]'s link [l0] is dropped, [rw2'e] reflects into [p] *)
            apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
              as [l0 [Hl0N [Hl0p Hl0f]]].
            assert (Hliwb : link_incident_wire_bound A Ar c d r2 l0 = true).
            { change (is_wire_bound_pos A Ar c d r2 (fst l0) ||
                      is_wire_bound_pos A Ar c d r2 (snd l0) = true).
              destruct Hl0f as [Hl0f|Hl0f].
              { now (rewrite Hl0f; rewrite Hwb; simpl; reflexivity). }
              { now (rewrite Hl0f; rewrite Hwb;
                    rewrite (orb_true_r (is_wire_bound_pos A Ar c d r2
                                          (fst l0)));
                    reflexivity). } }
            assert (Hl0drop : ~ In l0 Lk2).
            { intro H.
              apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link c d l')
                     && negb (link_incident_wire_bound A Ar c d r2 l'))
                     l0 (nt_links N))) in H.
              destruct H as [_ Hfilt].
              rewrite Hliwb in Hfilt.
              now lia. }
            assert (Hcd : c <> d).
            { unfold is_active_pair in Hap_cd.
              destruct Hap_cd as [Hcd _]. exact Hcd. }
            assert (Hrwe_p : forall e, rw2'e e = p -> e = p).
            { intros e He.
              unfold rw2'e in He.
              pose proof (rewire_endpoint_cases A Ar N c d r2 Hcd e) as Hrc.
              destruct Hrc as [Heq|Hfr].
              { rewrite Heq in He. exact He. }
              { destruct Hfr as [pr Hfr].
                rewrite Hfr in He.
                destruct p as [py pq].
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pr py pq).
                { exact He. }
                { exact Hp. } } }
            apply (proj1 (in_map_iff crw2' Lk2 l)) in Hl1
              as [l0' [Hl0'l Hl0N']].
            assert (Hl0'p : link_end l0' p).
            { unfold crw2', rw2', rewire_link in Hl0'l.
              subst l.
              apply (proj1 (link_end_mk_link
                     (rewire_endpoint A Ar N c d r2 (fst l0'),
                      rewire_endpoint A Ar N c d r2 (snd l0')) p)) in Hle.
              destruct Hle as [Hle|Hle].
              { assert (Hf : fst l0' = p).
                { apply (Hrwe_p (fst l0')). exact Hle. }
                now (left; exact Hf). }
              { assert (Hs : snd l0' = p).
                { apply (Hrwe_p (snd l0')). exact Hle. }
                now (right; exact Hs). } }
            assert (Hl0'N : In l0' (nt_links N)).
            { apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                   negb (is_main_main_link c d l')
                   && negb (link_incident_wire_bound A Ar c d r2 l'))
                   l0' (nt_links N))) in Hl0N'.
              exact (proj1 Hl0N'). }
            assert (Hneq : l0 <> l0').
            { intro Heq.
              apply Hl0drop.
              rewrite <- Heq in Hl0N'.
              exact Hl0N'. }
            exfalso.
            apply (wf_ports Hwf p l0 l0' Hl0N Hl0'N Hneq).
            split.
            { exact Hl0p. }
            { exact Hl0'p. } }
          { (* [cfl2 ++ wl2] *)
            apply (proj1 (in_app_iff cfl2 wl2 l)) in Hl23.
            destruct Hl23 as [Hl2 | Hl3].
            { (* [cfl2] *)
              exact (sc_p_not_in_cfl2 p Hp l Hl2 Hle). }
            { (* [wl2]: [p] is an end of no wire link (r2_jump f = None) *)
              set (F := fun cc : connection A =>
                     match wire_link A Ar N c d r2 cc with
                     | None => nil
                     | Some l' => l' :: nil
                     end).
              unfold wl2, wire_links in Hl3.
              change (In l (remove_dup_links (flat_map F (ru_conn r2)))) in Hl3.
              assert (Hl31 : In l (flat_map F (ru_conn r2))).
              { exact (In_remove_dup_links l (flat_map F (ru_conn r2)) Hl3). }
              assert (Hl32 : exists cc, In cc (ru_conn r2) /\ In l (F cc)).
              { exact (proj1 (in_flat_map F (ru_conn r2) l) Hl31). }
              destruct Hl32 as [cc [Hc Hlin]].
              unfold F in Hlin.
              destruct (wire_link A Ar N c d r2 cc) as [wlk|] eqn:Hwl.
              { (* Some wlk: [l] is the materialized wire link for [cc] *)
                destruct Hlin as [Hlin|Hlin].
                { (* [l = wlk] *)
                  subst l.
                  pose proof (wire_link_Some_char A Ar N c d r2 cc wlk Hwl) as Hchar.
                  destruct Hchar as [wi [wj [qi [qj [Hwpos [Hresi [Hresj Hlq]]]]]]].
                  (* Resolved endpoints are not bound ports of [c d] *)
                  assert (Hnbqi : is_bound_port (Ar (fst (ru_lhs r2)))
                                     (Ar (snd (ru_lhs r2))) c d qi = false).
                  { exact (resolve_wire_endpoint_ho_Some_not_bound A Ar N c d r2 sc_bb2
                           (proj1 (proj2 Hap_cd)) (proj1 (proj2 (proj2 Hap_cd)))
                           (bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                               (Ar (snd (ru_lhs r2))) c d wi) qi Hresi). }
                  assert (Hnbqj : is_bound_port (Ar (fst (ru_lhs r2)))
                                     (Ar (snd (ru_lhs r2))) c d qj = false).
                  { exact (resolve_wire_endpoint_ho_Some_not_bound A Ar N c d r2 sc_bb2
                           (proj1 (proj2 Hap_cd)) (proj1 (proj2 (proj2 Hap_cd)))
                           (bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                               (Ar (snd (ru_lhs r2))) c d wj) qj Hresj). }
                  (* [p] is an end of [mk_link qi qj] *)
                  assert (Hpq : p = qi \/ p = qj).
                  { apply (mk_link_end_cases qi qj p).
                    rewrite Hlq in Hle.
                    exact Hle. }
                  (* fp is f's wire partner; [r2_jump f = None] forces [r2res fp = None],
                     but [r2_partner_resolves] forces [r2res fp = Some qj] (or [qi]) —
                     contradiction. *)
                  pose proof (wire_bound_pos_has_partner A Ar c d r2 f Hwb) as Hwbp.
                  destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwpf.
                  { (* Some fp *)
                    destruct Hpq as [Hpqi|Hpqj].
                    { (* p = qi *)
                      subst p.
                      set (bi := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wi).
                      set (bj := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wj).
                      assert (Hresf : r2res f = Some qi).
                      { unfold r2res.
                        unfold r2res in Hresi.
                        destruct sc_bb2 as [|nbb] eqn:Hscbb2.
                        { (* sc_bb2 = 0: r2res bi = None, contradicting Hresi *)
                          unfold sc_bb2 in Hscbb2.
                          rewrite Hscbb2 in Hresi.
                          unfold resolve_wire_endpoint_ho in Hresi.
                          simpl in Hresi.
                          discriminate Hresi. }
                        { (* sc_bb2 = S nbb: qi is not a bound port, walk stops at qi *)
                          unfold resolve_wire_endpoint_ho.
                          simpl.
                          rewrite Hff. simpl.
                          rewrite Hnbqi. simpl.
                          reflexivity. } }
                      assert (Hcd : c <> d).
                      { unfold is_active_pair in Hap_cd.
                        destruct Hap_cd as [Hcd _]. exact Hcd. }
                      assert (Hcbi : conn_contains_bound A cc wi = true).
                      { destruct (wire_positions_contains A cc wi wj Hwpos) as [Hcbi _]. exact Hcbi. }
                      assert (Hi : wi < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
                      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hc wi Hcbi). }
                      assert (Hwpbi : wire_partner_of A Ar c d r2 bi = Some bj).
                      { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hc wi wj Hwpos Hi). }
                      assert (Hwbbi : is_wire_bound_pos A Ar c d r2 bi = true).
                      { exact (wire_partner_Some_is_wire_bound A Ar c d r2 bi bj Hwpbi). }
                      assert (Hnot_fresh : ~ is_fresh_handoff_target A Ar N r2 qi).
                      { intro Hf. destruct Hf as [pr [Hhc Heq]].
                        destruct Hhc as [c' [Hcin Hhop]].
                        destruct qi as [y q].
                        exfalso. symmetry in Heq.
                        exact (freshen_pr_not_agent_of_N A N pr y q Heq Hp). }
                      pose proof (r2_partner_resolves c d r2 Hcd Hc2 f fp bi bj qi qj
                                 Hwpf Hwpbi Hwb Hwbbi Hresf Hresi Hresj Hnot_fresh) as Hresfp.
                      unfold r2_jump in Hjump.
                      rewrite Hwpf in Hjump.
                      unfold r2res in Hjump.
                      unfold sc_bb2 in Hjump.
                      rewrite Hjump in Hresfp.
                      exact (none_neq_some qj Hresfp). }
                    { (* p = qj *)
                      subst p.
                      set (bi := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wi).
                      set (bj := bound_port_of_pos (Ar (fst (ru_lhs r2)))
                                                   (Ar (snd (ru_lhs r2))) c d wj).
                      assert (Hresf : r2res f = Some qj).
                      { unfold r2res.
                        unfold r2res in Hresj.
                        destruct sc_bb2 as [|nbb] eqn:Hscbb2.
                        { (* sc_bb2 = 0: r2res bj = None, contradicting Hresj *)
                          unfold sc_bb2 in Hscbb2.
                          rewrite Hscbb2 in Hresj.
                          unfold resolve_wire_endpoint_ho in Hresj.
                          simpl in Hresj.
                          discriminate Hresj. }
                        { (* sc_bb2 = S nbb: qj is not a bound port, walk stops at qj *)
                          unfold resolve_wire_endpoint_ho.
                          simpl.
                          rewrite Hff. simpl.
                          rewrite Hnbqj. simpl.
                          reflexivity. } }
                      assert (Hcd : c <> d).
                      { unfold is_active_pair in Hap_cd.
                        destruct Hap_cd as [Hcd _]. exact Hcd. }
                      assert (Hcbi : conn_contains_bound A cc wi = true).
                      { destruct (wire_positions_contains A cc wi wj Hwpos) as [Hcbi _]. exact Hcbi. }
                      assert (Hi : wi < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
                      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hc wi Hcbi). }
                      assert (Hwpbi : wire_partner_of A Ar c d r2 bi = Some bj).
                      { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hc wi wj Hwpos Hi). }
                      assert (Hwpbj : wire_partner_of A Ar c d r2 bj = Some bi).
                      { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 bi bj Hwpbi). }
                      assert (Hwbbj : is_wire_bound_pos A Ar c d r2 bj = true).
                      { exact (wire_partner_Some_is_wire_bound A Ar c d r2 bj bi Hwpbj). }
                      assert (Hnot_fresh : ~ is_fresh_handoff_target A Ar N r2 qj).
                      { intro Hf. destruct Hf as [pr [Hhc Heq]].
                        destruct Hhc as [c' [Hcin Hhop]].
                        destruct qj as [y q].
                        exfalso. symmetry in Heq.
                        exact (freshen_pr_not_agent_of_N A N pr y q Heq Hp). }
                      pose proof (r2_partner_resolves c d r2 Hcd Hc2 f fp bj bi qj qi
                                 Hwpf Hwpbj Hwb Hwbbj Hresf Hresj Hresi Hnot_fresh) as Hresfp.
                      unfold r2_jump in Hjump.
                      rewrite Hwpf in Hjump.
                      unfold r2res in Hjump.
                      unfold sc_bb2 in Hjump.
                      rewrite Hjump in Hresfp.
                      discriminate Hresfp. } }
                  { (* None *)
                    destruct Hpq as [Hpqi|Hpqj].
                    { subst p. exact (Hwbp (eq_refl : None = None)). }
                    { subst p. exact (Hwbp (eq_refl : None = None)). } }
                  }
                { inversion Hlin. } }
              { inversion Hlin. } } } } }
      { (* f not wire-bound: Some (rw2'e f) *)
        change (far_endpoint_in A (nt_links N) p = Some f) in Hfp.
        (* [p] and [f] are the two distinct ends of a link of [N] *)
        assert (Hpnf : p <> f).
        { apply (far_endpoint_in_Some_distinct A (nt_links N) p f
                 (fun l Hl => wf_ends Hwf l Hl)).
          exact Hfp. }
        (* [l0] is the link of [N] joining [p] and [f] *)
        apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
          as [l0 [Hl0N [Hl0p Hl0f]]].
        (* [rw2'e] fixes [p] (a port outside [c d]) *)
        assert (Hrwp : rw2'e p = p).
        { unfold rw2'e.
          destruct p as [px pp].
          exact (rewire_endpoint_fixed_net N c d r2 px pp Hpc Hpd). }
        destruct p as [px pp].
        set (p := (px, pp)).
        destruct l0 as [[lx lu] [ly lv]].
        set (l0 := ((lx, lu), (ly, lv))).
        destruct Hl0p as [Hl0p|Hl0p].
        { (* [l0] = [p, f]: the first end is [p] *)
          injection Hl0p as Hlx Hlu. subst lx. subst lu.
          destruct Hl0f as [Hl0f|Hl0fs].
          { exfalso. apply Hpnf. exact Hl0f. }
          { (* [Hl0fs : (ly,lv) = f], so [l0] = [p, f] *)
            set (l2 := crw2' l0).
            (* [l2] = [mk_link p (rw2'e f)] *)
            assert (Hl2form : l2 = mk_link (px, pp) (rw2'e f)).
            { change ((ly, lv) = f) in Hl0fs.
              unfold l2. unfold crw2'. unfold rw2'.
              f_equal.
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (px, pp) = (px, pp)).
                exact (rewire_endpoint_fixed_net N c d r2 px pp Hpc Hpd). }
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (ly, lv) = rw2'e f).
                unfold rw2'e.
                rewrite <- Hl0fs.
                simpl.
                reflexivity. } }
            (* [l0] is kept in [Lk2] *)
            assert (Hl0Lk : In l0 Lk2).
            { unfold Lk2.
              apply (proj2 (filter_In (fun l : port_ref * port_ref =>
                     negb (is_main_main_link c d l)
                     && negb (link_incident_wire_bound A Ar c d r2 l))
                     l0 (nt_links N))).
              split.
              { exact Hl0N. }
              { assert (Hmml : is_main_main_link c d l0 = false).
                { simpl.
                  destruct (Nat.eqb px c) eqn:Hpcb.
                  { apply (proj1 (Nat.eqb_eq px c)) in Hpcb.
                    exfalso. apply Hpc. exact Hpcb. }
                  destruct (Nat.eqb px d) eqn:Hpdb.
                  { apply (proj1 (Nat.eqb_eq px d)) in Hpdb.
                    exfalso. apply Hpd. exact Hpdb. }
                  simpl. reflexivity. }
                assert (Hiwb : link_incident_wire_bound A Ar c d r2 l0 = false).
                { change ((ly, lv) = f) in Hl0fs.
                  change (is_wire_bound_pos A Ar c d r2 (px, pp)
                         || is_wire_bound_pos A Ar c d r2 (ly, lv) = false).
                  rewrite Hl0fs.
                  rewrite (sc_p_not_wire_bound (px, pp) Hpc Hpd).
                  rewrite Hwb.
                  reflexivity. }
                rewrite Hmml, Hiwb.
                reflexivity. } }
            (* [l2] is a link of [sc_N2] *)
            assert (Hl2N2 : In l2 (nt_links sc_N2)).
            { rewrite sc_links_N2.
              apply (proj2 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l2)).
              left.
              apply (proj2 (in_map_iff crw2' Lk2 l2)).
              exists l0.
              split. { reflexivity. } { exact Hl0Lk. } }
            (* [l2] joins [p] and [rw2'e f] *)
            assert (Hl2p : link_end l2 p).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((px, pp), (rw2'e f)) p)).
              simpl. left. reflexivity. }
            assert (Hl2f : link_end l2 (rw2'e f)).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((px, pp), (rw2'e f)) (rw2'e f))).
              simpl. right. reflexivity. }
            (* [p] <> [rw2'e f] (the two ends of the link [l2]) *)
            assert (Hpnrf : p <> rw2'e f).
            { intro Heq.
              set (Hends := wf_ends sc_wf2 l2 Hl2N2).
              rewrite Hl2form in Hends.
              unfold mk_link in Hends.
              destruct (PortRefOrder.leb (px, pp) (rw2'e f)) eqn:Hord.
              { change ((px, pp) <> rw2'e f) in Hends.
                exfalso. apply Hends. exact Heq. }
              { change (rw2'e f <> (px, pp)) in Hends.
                exfalso. apply Hends. symmetry. exact Heq. } }
            (* [l2] is the unique link of [sc_N2] incident to [p] *)
            assert (Huniq : forall l', In l' (nt_links sc_N2) -> link_end l' p -> l' = l2).
            { intros l' Hl'N2 Hl'p.
              destruct (classic (l' = l2)) as [H|H].
              { exact H. }
              { exfalso.
                apply (wf_ports sc_wf2 p l2 l' Hl2N2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                split. { exact Hl2p. } { exact Hl'p. } } }
            (* conclude *)
            change (far_endpoint_in A (nt_links sc_N2) p = Some (rw2'e f)).
            apply (far_endpoint_in_Some_of_unique (nt_links sc_N2) p (rw2'e f) Hpnrf).
            exists l2.
            tauto. } }
        { (* [l0] = [f, p]: the second end is [p] *)
          injection Hl0p as Hly' Hlv'. subst ly. subst lv.
          destruct Hl0f as [Hl0fs|Hl0f].
          { (* [Hl0fs : (lx,lu) = f], so [l0] = [f, p] *)
            set (l2 := crw2' l0).
            (* [l2] = [mk_link (rw2'e f) p] *)
            assert (Hl2form : l2 = mk_link (rw2'e f) (px, pp)).
            { change ((lx, lu) = f) in Hl0fs.
              unfold l2. unfold crw2'. unfold rw2'.
              f_equal.
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (lx, lu) = rw2'e f).
                unfold rw2'e.
                rewrite <- Hl0fs.
                simpl.
                reflexivity. }
              { unfold rewire_link.
                change (rewire_endpoint A Ar N c d r2 (px, pp) = (px, pp)).
                exact (rewire_endpoint_fixed_net N c d r2 px pp Hpc Hpd). } }
            assert (Hl0Lk : In l0 Lk2).
            { unfold Lk2.
              apply (proj2 (filter_In (fun l : port_ref * port_ref =>
                     negb (is_main_main_link c d l)
                     && negb (link_incident_wire_bound A Ar c d r2 l))
                     l0 (nt_links N))).
              split.
              { exact Hl0N. }
              { assert (Hmml : is_main_main_link c d l0 = false).
                { simpl.
                  destruct (Nat.eqb px c) eqn:Hpcb.
                  { apply (proj1 (Nat.eqb_eq px c)) in Hpcb.
                    exfalso. apply Hpc. exact Hpcb. }
                  destruct (Nat.eqb px d) eqn:Hpdb.
                  { apply (proj1 (Nat.eqb_eq px d)) in Hpdb.
                    exfalso. apply Hpd. exact Hpdb. }
                  now (simpl; destruct (Nat.eqb lx c); destruct (Nat.eqb lx d);
                      destruct (Nat.eqb lu 0); destruct (Nat.eqb pp 0);
                      simpl; reflexivity). }
                assert (Hiwb : link_incident_wire_bound A Ar c d r2 l0 = false).
                { change ((lx, lu) = f) in Hl0fs.
                  change (is_wire_bound_pos A Ar c d r2 (lx, lu)
                         || is_wire_bound_pos A Ar c d r2 (px, pp) = false).
                  rewrite Hl0fs.
                  rewrite Hwb.
                  rewrite (sc_p_not_wire_bound (px, pp) Hpc Hpd).
                  reflexivity. }
                rewrite Hmml, Hiwb.
                reflexivity. } }
            assert (Hl2N2 : In l2 (nt_links sc_N2)).
            { rewrite sc_links_N2.
              apply (proj2 (in_app_iff (map crw2' Lk2) (cfl2 ++ wl2) l2)).
              left.
              apply (proj2 (in_map_iff crw2' Lk2 l2)).
              exists l0.
              split. { reflexivity. } { exact Hl0Lk. } }
            assert (Hl2p : link_end l2 p).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((rw2'e f), (px, pp)) p)).
              simpl. right. reflexivity. }
            assert (Hl2f : link_end l2 (rw2'e f)).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((rw2'e f), (px, pp)) (rw2'e f))).
              simpl. left. reflexivity. }
            assert (Hpnrf : p <> rw2'e f).
            { intro Heq.
              set (Hends := wf_ends sc_wf2 l2 Hl2N2).
              rewrite Hl2form in Hends.
              unfold mk_link in Hends.
              destruct (PortRefOrder.leb (rw2'e f) (px, pp)) eqn:Hord.
              { change (rw2'e f <> (px, pp)) in Hends.
                exfalso. apply Hends. symmetry. exact Heq. }
              { change ((px, pp) <> rw2'e f) in Hends.
                exfalso. apply Hends. exact Heq. } }
            assert (Huniq : forall l', In l' (nt_links sc_N2) -> link_end l' p -> l' = l2).
            { intros l' Hl'N2 Hl'p.
              destruct (classic (l' = l2)) as [H|H].
              { exact H. }
              { exfalso.
                apply (wf_ports sc_wf2 p l2 l' Hl2N2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                split. { exact Hl2p. } { exact Hl'p. } } }
            change (far_endpoint_in A (nt_links sc_N2) p = Some (rw2'e f)).
            apply (far_endpoint_in_Some_of_unique (nt_links sc_N2) p (rw2'e f) Hpnrf).
            exists l2.
            tauto. }
          { exfalso. simpl in Hl0f. apply Hpnf. exact Hl0f. } } } }
    { (* None *)
      simpl.
      change (far_endpoint_in A (nt_links sc_N2) p = None).
      apply (far_endpoint_in_None_when_no_link (nt_links sc_N2) p).
      intros l Hl Hle.
      exact (sc_p_no_link_when_none p Hp Hpc Hpd Hfp l Hl Hle). }
  Qed.

  (* The terminal of the [r1] resolution of [p] in [sc_N2] (where [r2]'s wires
     are already materialized) is the [rw2'e]-image of the terminal of the
     order-independent combined resolution [comb_resolve] in [N]. The
     [n + sc_bb2] bound accounts for the extra steps [comb_resolve] takes to
     walk the [r2] wire sub-chain step-by-step. *)
  (* --- Helpers for the [sc_N2] <-> [comb_resolve] bridge --- *)

  (* An [r2]-wire-bound port is a [c d] port, hence (by [Hdisj]) not an [a b]
     port, so it is not an [r1]-wire-bound port. *)
  Lemma sc_f_not_r1wb (f : port_ref) (Hwb : is_wire_bound_pos A Ar c d r2 f = true) :
    is_wire_bound_pos A Ar a b r1 f = false.
  Proof.
    destruct f as [fx fp].
    apply (is_wire_bound_pos_cd (fx, fp)) in Hwb.
    simpl in Hwb.
    destruct Hwb as [Hfc|Hfd].
    - subst fx.
      unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (c, fp)) as [i|] eqn:Hbp.
      { destruct (Nat.eqb c a) eqn:Hca.
        { apply (proj1 (Nat.eqb_eq c a)) in Hca. exfalso. apply (proj1 Hdisj). exact (eq_sym Hca). }
        destruct (Nat.eqb c b) eqn:Hcb.
        { apply (proj1 (Nat.eqb_eq c b)) in Hcb. exfalso. apply (proj1 (proj2 (proj2 Hdisj))). exact (eq_sym Hcb). }
        unfold bound_pos_of in Hbp. rewrite Hca, Hcb in Hbp. simpl in Hbp. discriminate Hbp. }
      { reflexivity. }
    - subst fx.
      unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (d, fp)) as [i|] eqn:Hbp.
      { destruct (Nat.eqb d a) eqn:Hda.
        { apply (proj1 (Nat.eqb_eq d a)) in Hda. exfalso. apply (proj1 (proj2 Hdisj)). exact (eq_sym Hda). }
        destruct (Nat.eqb d b) eqn:Hdb.
        { apply (proj1 (Nat.eqb_eq d b)) in Hdb. exfalso. apply (proj2 (proj2 (proj2 Hdisj))). exact (eq_sym Hdb). }
        unfold bound_pos_of in Hbp. rewrite Hda, Hdb in Hbp. simpl in Hbp. discriminate Hbp. }
      { reflexivity. }
  Qed.

  (* A [Some] result of [r2_jump] pins down the wire partner and the [r2]
     resolution of that partner. *)
  Local Lemma r2_jump_Some_char (f : port_ref) (e : port_ref) (H : r2_jump f = Some e) :
    exists f', wire_partner_of A Ar c d r2 f = Some f' /\ r2res f' = Some e.
  Proof.
    unfold r2_jump in H.
    destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp.
    - change (r2res f' = Some e) in H.
      exists f'. split.
      { reflexivity. }
      { exact H. }
    - change (None = Some e) in H.
      discriminate H.
  Qed.

  (* [r1_jump f = Some e] characterizes the [r1] wire partner chain. (Mirror of [r2_jump_Some_char].) *)
  Local Lemma r1_jump_Some_char (f : port_ref) (e : port_ref) (H : r1_jump f = Some e) :
    exists f', wire_partner_of A Ar a b r1 f = Some f' /\ r1res f' = Some e.
  Proof.
    unfold r1_jump in H.
    destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp.
    - change (r1res f' = Some e) in H.
      exists f'. split.
      { reflexivity. }
      { exact H. }
    - change (None = Some e) in H.
      discriminate H.
  Qed.

  (* A port whose agent is neither [a] nor [b] is not an [r1] boundary port. *)
  Local Lemma not_ab_port_not_r1bound (x : nat) (Hxa : x <> a) (Hxb : x <> b) (p : nat) :
    is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, p) = false.
  Proof.
    unfold is_bound_port.
    assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, p) = None).
    { unfold bound_pos_of.
      assert (Hfa : Nat.eqb x a = false). { exact (proj2 (Nat.eqb_neq x a) Hxa). }
      assert (Hfb : Nat.eqb x b = false). { exact (proj2 (Nat.eqb_neq x b) Hxb). }
      rewrite Hfa. simpl. rewrite Hfb. simpl. reflexivity. }
    rewrite Hnone. simpl. reflexivity.
  Qed.

  (* A freshened RHS port is not an [r1] boundary port: its fresh agent id is
     absent from [N], hence distinct from [a] and [b]. *)
  Lemma fresh_port_not_r1bound (pr : port_ref) :
    is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (freshen_pr A N pr) = false.
  Proof.
    unfold is_bound_port, freshen_pr.
    assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b ((fresh_id A N (fst pr)), snd pr) = None).
    { unfold bound_pos_of.
      assert (Ha : has_agent A N a). { unfold has_agent. rewrite Hol1. intro H. discriminate H. }
      assert (Hb : has_agent A N b). { unfold has_agent. rewrite Hol2. intro H. discriminate H. }
      assert (Hneq_a : fresh_id A N (fst pr) <> a).
      { intro Hc.
        assert (Hina : In a (map fst (nt_agents N))). { exact (proj1 (has_agent_In A N a) Ha). }
        rewrite <- Hc in Hina.
        apply (fresh_id_notin_N A N (fst pr)) in Hina.
        exact Hina. }
      assert (Hneq_b : fresh_id A N (fst pr) <> b).
      { intro Hc.
        assert (Hinb : In b (map fst (nt_agents N))). { exact (proj1 (has_agent_In A N b) Hb). }
        rewrite <- Hc in Hinb.
        apply (fresh_id_notin_N A N (fst pr)) in Hinb.
        exact Hinb. }
      assert (Hfa : Nat.eqb (fresh_id A N (fst pr)) a = false). { exact (proj2 (Nat.eqb_neq (fresh_id A N (fst pr)) a) Hneq_a). }
      assert (Hfb : Nat.eqb (fresh_id A N (fst pr)) b = false). { exact (proj2 (Nat.eqb_neq (fresh_id A N (fst pr)) b) Hneq_b). }
      rewrite Hfa. simpl. rewrite Hfb. simpl. reflexivity. }
    rewrite Hnone. simpl. reflexivity.
  Qed.

  (* Rewiring a [c] port of [N] by [r2] either keeps it or freshens it to an
     RHS port; it never yields an [r1] boundary port. *)
  Local Lemma rw2e_c_fp (fp : nat) :
    rw2'e (c, fp) = (c, fp) \/ exists pr : port_ref, rw2'e (c, fp) = freshen_pr A N pr.
  Proof.
    unfold rw2'e, rewire_endpoint.
    cbn.
    assert (Heq : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
    rewrite Heq.
    cbn.
    destruct fp as [| fp'].
    { (* fp = 0 *)
      cbn.
      left. reflexivity. }
    { (* fp = S fp' *)
      cbn.
      destruct (Ar (fst (ru_lhs r2))) as [| m'].
      { (* Ar = 0 *)
        cbn.
        left. reflexivity. }
      { (* Ar = S m' *)
        cbn.
        destruct (Nat.leb fp' m') eqn:Hhi.
        { (* in range *)
          cbn.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (fp' - 0)) as [c2|].
          { destruct (handoff_port A c2) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { (* out of range *)
          left. reflexivity. } } }
  Qed.

  (* Rewiring a [d] port of [N] by [r2] either keeps it or freshens it to an
     RHS port; it never yields an [r1] boundary port. *)
  Local Lemma rw2e_d_fp (fp : nat) :
    rw2'e (d, fp) = (d, fp) \/ exists pr : port_ref, rw2'e (d, fp) = freshen_pr A N pr.
  Proof.
    unfold rw2'e, rewire_endpoint.
    cbn.
    assert (Hneqc : Nat.eqb d c = false). { apply (proj2 (Nat.eqb_neq d c)). exact (fun H => proj1 Hap_cd (eq_sym H)). }
    assert (Heq : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
    rewrite Hneqc.
    cbn.
    rewrite Heq.
    cbn.
    destruct fp as [| fp'].
    { (* fp = 0 *)
      cbn.
      left. reflexivity. }
    { (* fp = S fp' *)
      cbn.
      destruct (Ar (snd (ru_lhs r2))) as [| m'].
      { (* Ar = 0 *)
        cbn.
        left. reflexivity. }
      { (* Ar = S m' *)
        cbn.
        destruct (Nat.leb fp' m') eqn:Hhi.
        { (* in range *)
          cbn.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (Ar (fst (ru_lhs r2)) + (fp' - 0))) as [c2|].
          { destruct (handoff_port A c2) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { (* out of range *)
          left. reflexivity. } } }
  Qed.

  (* If [rw2'e f] is an [r1] boundary port, then [f] is fixed by [rw2'e]:
     [rewire_endpoint] only moves [c]/[d] ports (to themselves or to a fresh
     RHS port), so an [r1]-boundary result forces [f] to be an [a]/[b] port,
     which [rewire_endpoint] leaves unchanged. *)
  Lemma rw2e_r1bound_fixed (f : port_ref)
        (H : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e f) = true) :
    f = rw2'e f.
  Proof.
    destruct f as [fx fp].
    destruct (Nat.eqb fx c) eqn:Hfc.
    { (* fx = c *)
      apply (proj1 (Nat.eqb_eq fx c)) in Hfc. subst fx.
      exfalso.
      destruct (rw2e_c_fp fp) as [Hcfp | [pr Hpr]].
      { rewrite Hcfp in H.
        rewrite (not_ab_port_not_r1bound c (fun H => proj1 Hdisj (eq_sym H)) (fun H => proj1 (proj2 (proj2 Hdisj)) (eq_sym H)) fp) in H.
        discriminate H. }
      { rewrite Hpr in H.
        rewrite (fresh_port_not_r1bound pr) in H.
        discriminate H. } }
    destruct (Nat.eqb fx d) eqn:Hfd.
    { (* fx = d *)
      apply (proj1 (Nat.eqb_eq fx d)) in Hfd. subst fx.
      exfalso.
      destruct (rw2e_d_fp fp) as [Hdfp | [pr Hpr]].
      { rewrite Hdfp in H.
        rewrite (not_ab_port_not_r1bound d (fun H => proj1 (proj2 Hdisj) (eq_sym H)) (fun H => proj2 (proj2 (proj2 Hdisj)) (eq_sym H)) fp) in H.
        discriminate H. }
      { rewrite Hpr in H.
        rewrite (fresh_port_not_r1bound pr) in H.
        discriminate H. } }
    { (* fx <> c, fx <> d *)
      symmetry.
      unfold rw2'e.
      apply (rewire_endpoint_fixed_net N c d r2 fx fp (eqb_false_is_ne fx c Hfc) (eqb_false_is_ne fx d Hfd)). }
  Qed.

  Local Lemma not_cd_port_not_r2bound (x : nat) (Hxc : x <> c) (Hxd : x <> d) (p : nat) :
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (x, p) = false.
  Proof.
    unfold is_bound_port.
    assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (x, p) = None).
    { unfold bound_pos_of.
      assert (Hfc : Nat.eqb x c = false). { exact (proj2 (Nat.eqb_neq x c) Hxc). }
      assert (Hfd : Nat.eqb x d = false). { exact (proj2 (Nat.eqb_neq x d) Hxd). }
      rewrite Hfc. simpl. rewrite Hfd. simpl. reflexivity. }
    rewrite Hnone. simpl. reflexivity.
  Qed.

  Lemma fresh_port_not_r2bound (pr : port_ref) :
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (freshen_pr A N pr) = false.
  Proof.
    unfold is_bound_port, freshen_pr.
    assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d ((fresh_id A N (fst pr)), snd pr) = None).
    { unfold bound_pos_of.
      assert (Hc : has_agent A N c). { unfold has_agent. rewrite Hol3. intro H. discriminate H. }
      assert (Hd : has_agent A N d). { unfold has_agent. rewrite Hol4. intro H. discriminate H. }
      assert (Hneq_c : fresh_id A N (fst pr) <> c).
      { intro Heq.
        assert (Hinc : In c (map fst (nt_agents N))). { exact (proj1 (has_agent_In A N c) Hc). }
        rewrite <- Heq in Hinc.
        apply (fresh_id_notin_N A N (fst pr)) in Hinc.
        exact Hinc. }
      assert (Hneq_d : fresh_id A N (fst pr) <> d).
      { intro Heq.
        assert (Hind : In d (map fst (nt_agents N))). { exact (proj1 (has_agent_In A N d) Hd). }
        rewrite <- Heq in Hind.
        apply (fresh_id_notin_N A N (fst pr)) in Hind.
        exact Hind. }
      assert (Hfc : Nat.eqb (fresh_id A N (fst pr)) c = false). { exact (proj2 (Nat.eqb_neq (fresh_id A N (fst pr)) c) Hneq_c). }
      assert (Hfd : Nat.eqb (fresh_id A N (fst pr)) d = false). { exact (proj2 (Nat.eqb_neq (fresh_id A N (fst pr)) d) Hneq_d). }
      rewrite Hfc. simpl. rewrite Hfd. simpl. reflexivity. }
    rewrite Hnone. simpl. reflexivity.
  Qed.

  Local Lemma rw1e_a_fp (fp : nat) :
    rw1e (a, fp) = (a, fp) \/ exists pr : port_ref, rw1e (a, fp) = freshen_pr A N pr.
  Proof.
    unfold rw1e, rewire_endpoint.
    cbn.
    assert (Heq : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
    rewrite Heq.
    cbn.
    destruct fp as [| fp'].
    { cbn. left. reflexivity. }
    { cbn.
      destruct (Ar (fst (ru_lhs r1))) as [| m'].
      { cbn. left. reflexivity. }
      { cbn.
        destruct (Nat.leb fp' m') eqn:Hhi.
        { cbn.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r1) (fp' - 0)) as [c2|].
          { destruct (handoff_port A c2) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { left. reflexivity. } } }
  Qed.

  Local Lemma rw1e_b_fp (fp : nat) :
    rw1e (b, fp) = (b, fp) \/ exists pr : port_ref, rw1e (b, fp) = freshen_pr A N pr.
  Proof.
    unfold rw1e, rewire_endpoint.
    cbn.
    assert (Hneqa : Nat.eqb b a = false). { apply (proj2 (Nat.eqb_neq b a)). exact (fun H => proj1 Hap_ab (eq_sym H)). }
    assert (Heq : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
    rewrite Hneqa.
    cbn.
    rewrite Heq.
    cbn.
    destruct fp as [| fp'].
    { cbn. left. reflexivity. }
    { cbn.
      destruct (Ar (snd (ru_lhs r1))) as [| m'].
      { cbn. left. reflexivity. }
      { cbn.
        destruct (Nat.leb fp' m') eqn:Hhi.
        { cbn.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r1) (Ar (fst (ru_lhs r1)) + (fp' - 0))) as [c2|].
          { destruct (handoff_port A c2) as [pr|].
            { right. exists pr. reflexivity. }
            { left. reflexivity. } }
          { left. reflexivity. } }
        { left. reflexivity. } } }
  Qed.

  Lemma rw1e_r2bound_fixed (f : port_ref)
        (H : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e f) = true) :
    f = rw1e f.
  Proof.
    destruct f as [fx fp].
    destruct (Nat.eqb fx a) eqn:Hfa.
    { apply (proj1 (Nat.eqb_eq fx a)) in Hfa. subst fx.
      exfalso.
      destruct (rw1e_a_fp fp) as [Hafp | [pr Hpr]].
      { rewrite Hafp in H.
        rewrite (not_cd_port_not_r2bound a (fun H => proj1 Hdisj H) (fun H => proj1 (proj2 Hdisj) H) fp) in H.
        discriminate H. }
      { rewrite Hpr in H.
        rewrite (fresh_port_not_r2bound pr) in H.
        discriminate H. } }
    destruct (Nat.eqb fx b) eqn:Hfb.
    { apply (proj1 (Nat.eqb_eq fx b)) in Hfb. subst fx.
      exfalso.
      destruct (rw1e_b_fp fp) as [Hbfp | [pr Hpr]].
      { rewrite Hbfp in H.
        rewrite (not_cd_port_not_r2bound b (fun H => proj1 (proj2 (proj2 Hdisj)) H) (fun H => proj2 (proj2 (proj2 Hdisj)) H) fp) in H.
        discriminate H. }
      { rewrite Hpr in H.
        rewrite (fresh_port_not_r2bound pr) in H.
        discriminate H. } }
    { symmetry.
      unfold rw1e.
      apply (rewire_endpoint_fixed_net N a b r1 fx fp (eqb_false_is_ne fx a Hfa) (eqb_false_is_ne fx b Hfb)). }
  Qed.

  (* An [r1] boundary port is an [a] or [b] port. *)
  Lemma r1bound_ab_port (e : port_ref)
        (H : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true) :
    fst e = a \/ fst e = b.
  Proof.
    destruct e as [ex ep].
    unfold is_bound_port in H.
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (ex, ep)) as [i|] eqn:Hbp.
    { destruct (Nat.eqb ex a) eqn:Hfa.
      { apply (proj1 (Nat.eqb_eq ex a)) in Hfa. subst ex. left. reflexivity. }
      destruct (Nat.eqb ex b) eqn:Hfb.
      { apply (proj1 (Nat.eqb_eq ex b)) in Hfb. subst ex. right. reflexivity. }
      { exfalso.
        unfold bound_pos_of in Hbp.
        rewrite Hfa, Hfb in Hbp.
        simpl in Hbp.
        discriminate Hbp. } }
    { simpl in H. discriminate H. }
  Qed.

  (* A [r2]-bound port is a [c d] port. (Mirror of [r1bound_ab_port].) *)
  Lemma r2bound_cd_port (e : port_ref)
        (H : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true) :
    fst e = c \/ fst e = d.
  Proof.
    destruct e as [ex ep].
    unfold is_bound_port in H.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (ex, ep)) as [i|] eqn:Hbp.
    { destruct (Nat.eqb ex c) eqn:Hfa.
      { apply (proj1 (Nat.eqb_eq ex c)) in Hfa. subst ex. left. reflexivity. }
      destruct (Nat.eqb ex d) eqn:Hfb.
      { apply (proj1 (Nat.eqb_eq ex d)) in Hfb. subst ex. right. reflexivity. }
      { exfalso.
        unfold bound_pos_of in Hbp.
        rewrite Hfa, Hfb in Hbp.
        simpl in Hbp.
        discriminate Hbp. } }
    { simpl in H. discriminate H. }
  Qed.

  (* [comb_resolve] is monotone in its step budget: extending the budget by
     one step preserves a [Some] result. [comb_resolve n p = Some e] means the
     deterministic walk from [p] reaches a non-wire-bound port [e] within
     [<= n] steps (each far-endpoint hop or wire jump consumes one step), so
     the extra step is simply unused. Base case: a 1-step walk terminates
     immediately at a non-wire-bound endpoint, hence so does the 2-step walk. *)
  Local Lemma comb_resolve_mono (n : nat) (wlp e : port_ref) :
    comb_resolve (S n) wlp = Some e -> comb_resolve (S (S n)) wlp = Some e.
  Proof.
    revert wlp e.
    induction n as [|n' IHn']; intros wlp e H.
    { (* [n = 0]: one-level [change] on both sides, then case-split the walk *)
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve 0 e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve 0 e'
              end
            else Some e0
        end = Some e) in H.
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve 1 e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve 1 e'
              end
            else Some e0
        end = Some e).
      destruct (far_endpoint A N wlp) as [f|] eqn:Hfe.
      { (* [Some f] *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { (* [f] r1-wire-bound: the 1-step walk is [None] *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { simpl in H. discriminate H. }
          { discriminate H. } }
        { (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound: the 1-step walk is [None] *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { simpl in H. discriminate H. }
            { discriminate H. } }
          { (* [f] not wire-bound: both walks terminate at [f] *)
            exact H. } } }
      { (* [None] *)
        discriminate H. } }
    { (* [n = S n']: the wire-bound branches consume one step, so the IH
          lands on the partner; the non-wire-bound branch terminates at [f]. *)
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve (S n') e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve (S n') e'
              end
            else Some e0
        end = Some e) in H.
      change (match far_endpoint A N wlp with
        | None => None
        | Some e0 =>
            if is_wire_bound_pos A Ar a b r1 e0 then
              match wire_partner_of A Ar a b r1 e0 with
              | None => None
              | Some e' => comb_resolve (S (S n')) e'
              end
            else if is_wire_bound_pos A Ar c d r2 e0 then
              match wire_partner_of A Ar c d r2 e0 with
              | None => None
              | Some e' => comb_resolve (S (S n')) e'
              end
            else Some e0
        end = Some e).
      destruct (far_endpoint A N wlp) as [f|] eqn:Hfe.
      { (* [Some f] *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { (* [f] r1-wire-bound: continuation from the partner [fp] *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { apply (IHn' fp e). exact H. }
          { discriminate H. } }
        { (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound: continuation from the partner [fp] *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { apply (IHn' fp e). exact H. }
            { discriminate H. } }
          { (* [f] not wire-bound: both walks terminate at [f] *)
            exact H. } } }
      { (* [None] *)
        discriminate H. } }
  Qed.

  (* Multi-step monotonicity: extending the budget by any amount preserves
     a [Some] result. Follows by iterating [comb_resolve_mono]. *)
  Local Lemma comb_resolve_mono_multi (n m : nat) (wlp e : port_ref) :
    comb_resolve (S n) wlp = Some e -> comb_resolve (S (n + m)) wlp = Some e.
  Proof.
    induction m as [|m' IHm']; intro H.
    { rewrite Nat.add_0_r. exact H. }
    { rewrite Nat.add_succ_r.
      apply (comb_resolve_mono (n + m') wlp e).
      apply IHm'. exact H. }
  Qed.



  (* Extending the [comb_resolve] budget preserves a [Some] result: a walk that
     terminates within [n] steps also terminates within [n + m] steps. *)
  Local Lemma comb_resolve_ext (n m : nat) (wlp e : port_ref) :
    comb_resolve n wlp = Some e -> comb_resolve (n + m) wlp = Some e.
  Proof.
    intro H.
    destruct n as [|n0].
    { simpl in H. discriminate H. }
    { rewrite Nat.add_succ_l.
      exact (comb_resolve_mono_multi n0 m wlp e H). }
  Qed.


  (* bound_pos_of Some -> the port's agent is one of the two rule agents. *)
  Lemma bound_pos_agent (aa ab a1 a2 : nat) (e : port_ref) (i : nat) :
    bound_pos_of aa ab a1 a2 e = Some i -> fst e = a1 \/ fst e = a2.
  Proof.
    intro H.
    destruct e as [x p].
    unfold bound_pos_of in H.
    destruct (Nat.eqb x a1) eqn:Hx1.
    { left. apply (proj1 (Nat.eqb_eq x a1)) in Hx1. exact Hx1. }
    destruct (Nat.eqb x a2) eqn:Hx2.
    { right. apply (proj1 (Nat.eqb_eq x a2)) in Hx2. exact Hx2. }
    change (None = Some i) in H. discriminate H.
  Qed.
  (* A [comb_resolve] result is always a port of [N]: the combined walk only
     traverses ports of [N] (each step follows a far-endpoint in [N] or jumps to
     a wire-partner, which is a boundary port of the rule's agents). *)
  Lemma comb_resolve_result_in_N (n : nat) (q : port_ref)
        (Hq : has_agent A N (fst q)) :
    forall x, comb_resolve n q = Some x -> has_agent A N (fst x).
  Proof.
    revert q Hq.
    induction n as [|n' IHn']; intros q Hq x Hres.
    { simpl in Hres. inversion Hres. }
    { unfold comb_resolve. cbn in Hres.
      destruct (far_endpoint A N q) as [f|] eqn:Hfe.
      { (* far endpoint [f] present: [f] is a port of [N] (incident link) *)
        pose proof (far_endpoint_in_Some A (nt_links N) q f Hfe) as Hlink.
        destruct Hlink as [l [Hlin [Hle Hlf]]].
        assert (Hfa : has_agent A N (fst f)).
        { exact (link_end_agent_present A Ar N Hwf l Hlin f Hlf). }
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { simpl in Hres.
            assert (Hfp_agent : has_agent A N (fst fp)).
            { (* [fp] is a boundary port of [a]/[b] *)
              assert (Hfp_bd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b fp = true).
              { exact (wire_bound_implies_bound A Ar a b r1 fp
                         (wire_partner_preserves_wire_bound A Ar a b r1
                            (proj1 Hap_ab) Hc1 f fp Hib1 Hwp1)). }
              destruct (r1bound_ab_port fp Hfp_bd) as [Hfa'|Hfb'].
              { rewrite Hfa'. exact (proj1 (proj2 Hap_ab)). }
              { rewrite Hfb'. exact (proj1 (proj2 (proj2 Hap_ab))). } }
            apply (IHn' fp Hfp_agent).
            exact Hres. }
          { simpl in Hres. inversion Hres. } }
        { destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { simpl in Hres.
              assert (Hfp_agent : has_agent A N (fst fp)).
              { (* [fp] is a boundary port of [c]/[d] *)
                assert (Hfp_bd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d fp = true).
                { exact (wire_bound_implies_bound A Ar c d r2 fp
                           (wire_partner_preserves_wire_bound A Ar c d r2
                              (proj1 Hap_cd) Hc2 f fp Hib2 Hwp2)). }
                unfold is_bound_port in Hfp_bd.
                destruct fp as [fx pf].
                unfold bound_pos_of in Hfp_bd.
                destruct (Nat.eqb fx c) eqn:Hfc.
                { apply (proj1 (Nat.eqb_eq fx c)) in Hfc. rewrite Hfc.
                  exact (proj1 (proj2 Hap_cd)). }
                destruct (Nat.eqb fx d) eqn:Hfd.
                { apply (proj1 (Nat.eqb_eq fx d)) in Hfd. rewrite Hfd.
                  exact (proj1 (proj2 (proj2 Hap_cd))). }
                { discriminate Hfp_bd. } }
              apply (IHn' fp Hfp_agent).
              exact Hres. }
            { simpl in Hres. inversion Hres. } }
          { simpl in Hres.
            (* [x = f]: [f] is the far-endpoint of [q] in [N] *)
            injection Hres as Hxf. subst x.
            exact Hfa. } } }
      { simpl in Hres. inversion Hres. } }
  Qed.

  
  (* If e is r2-boundary (is_bound_port c d), then e is not r1-wire-bound. *)
  Lemma sc_bound_r2_not_r1wb (e : port_ref)
      (Hbp : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true) :
    is_wire_bound_pos A Ar a b r1 e = false.
  Proof.
    unfold is_bound_port in Hbp.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i'|] eqn:Hbp2.
    { unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|] eqn:Hbp1.
      { pose proof (bound_pos_agent (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i Hbp1) as Hag1.
        pose proof (bound_pos_agent (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i' Hbp2) as Hag2.
        destruct Hag1 as [Hfa|Hfb].
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc. }
          { exfalso. apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd. } }
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc. }
          { exfalso. apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. } } }
      { simpl. reflexivity. } }
    { simpl in Hbp. discriminate Hbp. }
  Qed.
  
  (* The combined walk from [q] follows the r2 t_chain [l] to its terminal [t],
     whose far endpoint [e] is r1-wire-bound with partner [esc]; the walk then
     jumps to [esc]. Total [length l] steps. *)
  Lemma comb_resolve_r2chain_step (n : nat) (q : port_ref) (l : list port_ref)
        (t e esc : port_ref)
        (Hchain : t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) q l)
        (Hlast : t_last l = Some t)
        (Hstep : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) t = None)
        (Hfe_t : far_endpoint A N t = Some e)
        (Hwbe : is_wire_bound_pos A Ar a b r1 e = true)
        (Hwpe : wire_partner_of A Ar a b r1 e = Some esc) :
    comb_resolve (n + length l) q = comb_resolve n esc.
  Proof.
    induction Hchain as [Hbase | pb ptl Hrest Hch Hch2 IH].
    { (* base: l = q :: nil, t = q (q is now Hbase) *)
      injection Hlast as Htq. subst t.
      simpl.
      assert (Hb : n + 1 = S n). { lia. }
      rewrite Hb.
      unfold comb_resolve. cbn.
      rewrite Hfe_t. cbn.
      destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1.
      { destruct (wire_partner_of A Ar a b r1 e) eqn:Hwp1.
        { injection Hwpe as Hesc. subst esc.
          reflexivity. }
        { discriminate Hwpe. } }
      { discriminate Hwbe. } }
    { (* inductive: l = pb :: ptl :: Hrest *)
      simpl.
      rewrite Nat.add_succ_r.
      unfold comb_resolve. cbn.
      destruct (far_endpoint A N pb) as [e0|] eqn:Hfe_q.
      { (* Some e0 *)
        unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e0) eqn:Hbp.
        { (* true: Hch : wire_partner_of ... r2 e0 = Some ptl *)
          destruct (is_wire_bound_pos A Ar a b r1 e0) eqn:Hwb1.
          { (* e0 r1-wire-bound: contradicts e0 r2-boundary *)
            pose proof (sc_bound_r2_not_r1wb e0 Hbp) as Hcontra.
            change (is_wire_bound_pos A Ar a b r1 e0 = false) in Hcontra.
            rewrite Hcontra in Hwb1. discriminate Hwb1. }
          destruct (is_wire_bound_pos A Ar c d r2 e0) eqn:Hwb2.
          { (* e0 r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 e0) eqn:Hwp2.
            { (* Some p: walk takes comb_resolve (n + length (ptl :: Hrest)) p *)
              injection Hch as Hpp. subst p.
              assert (Hlast' : t_last (ptl :: Hrest) = Some t).
              { rewrite (t_last_cons pb (ptl :: Hrest) (cons_ne_nil ptl Hrest)) in Hlast.
                exact Hlast. }
              exact (IH Hlast'). }
            { (* None: contradicts Hch *)
              change (None = Some ptl) in Hch. discriminate Hch. } }
          { (* e0 not r2-wire-bound *)
            pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e0 ptl Hch) as Hwb2t.
            change (is_wire_bound_pos A Ar c d r2 e0 = true) in Hwb2t.
            rewrite Hwb2t in Hwb2. discriminate Hwb2. } }
        { (* false: t_step pb = None, contradicts Hch *)
          change (None = Some ptl) in Hch. discriminate Hch. } }
      { (* None: t_step pb = None *)
        unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        change (None = Some ptl) in Hch. discriminate Hch. } }
  Qed.

  (* The combined walk from [q] (head of an r2 t_chain [l] ending at [t],
     whose far endpoint [e] is not wire-bound by either rule) follows the
     chain to [t] and stops at [e]. This is the hand-off termination case:
     [e] is a boundary port of a hand-off connection (r2-bound but not
     r2-wire-bound), so the walk halts there. *)
  Lemma comb_resolve_r2chain_stop (n : nat) (q : port_ref) (l : list port_ref)
        (t e : port_ref)
        (Hchain : t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) q l)
        (Hlast : t_last l = Some t)
        (Hstep : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) t = None)
        (Hfe_t : far_endpoint A N t = Some e)
        (Hnb1 : is_wire_bound_pos A Ar a b r1 e = false)
        (Hnb2 : is_wire_bound_pos A Ar c d r2 e = false) :
    comb_resolve (n + length l) q = Some e.
  Proof.
    induction Hchain as [Hbase | pb ptl Hrest Hch Hch2 IH].
    { (* base: l = q :: nil, t = q *)
      injection Hlast as Htq. subst t.
      simpl.
      assert (Hb : n + 1 = S n). { lia. }
      rewrite Hb.
      unfold comb_resolve. cbn.
      rewrite Hfe_t. cbn.
      destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1.
      { discriminate Hnb1. }
      destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hwb2.
      { discriminate Hnb2. }
      { reflexivity. } }
    { (* inductive: l = pb :: ptl :: Hrest *)
      simpl.
      rewrite Nat.add_succ_r.
      unfold comb_resolve. cbn.
      destruct (far_endpoint A N pb) as [e0|] eqn:Hfe_q.
      { (* Some e0 *)
        unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e0) eqn:Hbp.
        { (* true: Hch : wire_partner_of ... r2 e0 = Some ptl *)
          destruct (is_wire_bound_pos A Ar a b r1 e0) eqn:Hwb1.
          { (* e0 r1-wire-bound: contradicts e0 r2-boundary *)
            pose proof (sc_bound_r2_not_r1wb e0 Hbp) as Hcontra.
            change (is_wire_bound_pos A Ar a b r1 e0 = false) in Hcontra.
            rewrite Hcontra in Hwb1. discriminate Hwb1. }
          destruct (is_wire_bound_pos A Ar c d r2 e0) eqn:Hwb2.
          { (* e0 r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 e0) eqn:Hwp2.
            { (* Some p: walk continues to ptl *)
              injection Hch as Hpp. subst p.
              assert (Hlast' : t_last (ptl :: Hrest) = Some t).
              { rewrite (t_last_cons pb (ptl :: Hrest) (cons_ne_nil ptl Hrest)) in Hlast.
                exact Hlast. }
              exact (IH Hlast'). }
            { (* None: contradicts Hch *)
              change (None = Some ptl) in Hch. discriminate Hch. } }
          { (* e0 not r2-wire-bound *)
            pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e0 ptl Hch) as Hwb2t.
            change (is_wire_bound_pos A Ar c d r2 e0 = true) in Hwb2t.
            rewrite Hwb2t in Hwb2. discriminate Hwb2. } }
        { (* false: t_step pb = None, contradicts Hch *)
          change (None = Some ptl) in Hch. discriminate Hch. } }
      { (* None: t_step pb = None *)
        unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        change (None = Some ptl) in Hch. discriminate Hch. } }
  Qed.

  Lemma comb_resolve_r1chain_step (n : nat) (q : port_ref) (l : list port_ref)
        (t e esc : port_ref)
        (Hchain : t_chain A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) q l)
        (Hlast : t_last l = Some t)
        (Hstep : t_step A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) t = None)
        (Hfe_t : far_endpoint A N t = Some e)
        (Hwbe : is_wire_bound_pos A Ar c d r2 e = true)
        (Hwpe : wire_partner_of A Ar c d r2 e = Some esc) :
    comb_resolve (n + length l) q = comb_resolve n esc.
  Proof.
    induction Hchain as [Hbase | pb ptl Hrest Hch Hch2 IH].
    { injection Hlast as Htq. subst t.
      simpl.
      assert (Hb : n + 1 = S n). { lia. }
      rewrite Hb.
      unfold comb_resolve. cbn.
      rewrite Hfe_t. cbn.
      destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1.
      { pose proof (sc_f_not_r1wb e Hwbe) as Hcontra.
        rewrite Hcontra in Hwb1. discriminate Hwb1. }
      destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hwb2.
      { destruct (wire_partner_of A Ar c d r2 e) eqn:Hwp1.
        { injection Hwpe as Hesc. subst esc. reflexivity. }
        { discriminate Hwpe. } }
      { discriminate Hwbe. } }
    { simpl.
      rewrite Nat.add_succ_r.
      unfold comb_resolve. cbn.
      destruct (far_endpoint A N pb) as [e0|] eqn:Hfe_q.
      { unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e0) eqn:Hbp.
        { destruct (is_wire_bound_pos A Ar a b r1 e0) eqn:Hwb1.
          { destruct (wire_partner_of A Ar a b r1 e0) eqn:Hwp2.
            { injection Hch as Hpp. subst p.
              assert (Hlast' : t_last (ptl :: Hrest) = Some t).
              { rewrite (t_last_cons pb (ptl :: Hrest) (cons_ne_nil ptl Hrest)) in Hlast.
                exact Hlast. }
              exact (IH Hlast'). }
            { change (None = Some ptl) in Hch. discriminate Hch. } }
          { pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e0 ptl Hch) as Hwb1t.
            change (is_wire_bound_pos A Ar a b r1 e0 = true) in Hwb1t.
            rewrite Hwb1t in Hwb1. discriminate Hwb1. } }
        { change (None = Some ptl) in Hch. discriminate Hch. } }
      { unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        change (None = Some ptl) in Hch. discriminate Hch. } }
  Qed.

  Lemma comb_resolve_r1chain_stop (n : nat) (q : port_ref) (l : list port_ref)
        (t e : port_ref)
        (Hchain : t_chain A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) q l)
        (Hlast : t_last l = Some t)
        (Hstep : t_step A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) t = None)
        (Hfe_t : far_endpoint A N t = Some e)
        (Hnb1 : is_wire_bound_pos A Ar a b r1 e = false)
        (Hnb2 : is_wire_bound_pos A Ar c d r2 e = false) :
    comb_resolve (n + length l) q = Some e.
  Proof.
    induction Hchain as [Hbase | pb ptl Hrest Hch Hch2 IH].
    { injection Hlast as Htq. subst t.
      simpl.
      assert (Hb : n + 1 = S n). { lia. }
      rewrite Hb.
      unfold comb_resolve. cbn.
      rewrite Hfe_t. cbn.
      destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1.
      { discriminate Hnb1. }
      destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hwb2.
      { discriminate Hnb2. }
      { reflexivity. } }
    { simpl.
      rewrite Nat.add_succ_r.
      unfold comb_resolve. cbn.
      destruct (far_endpoint A N pb) as [e0|] eqn:Hfe_q.
      { unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e0) eqn:Hbp.
        { destruct (is_wire_bound_pos A Ar a b r1 e0) eqn:Hwb1.
          { destruct (wire_partner_of A Ar a b r1 e0) eqn:Hwp2.
            { injection Hch as Hpp. subst p.
              assert (Hlast' : t_last (ptl :: Hrest) = Some t).
              { rewrite (t_last_cons pb (ptl :: Hrest) (cons_ne_nil ptl Hrest)) in Hlast.
                exact Hlast. }
              exact (IH Hlast'). }
            { change (None = Some ptl) in Hch. discriminate Hch. } }
          { pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e0 ptl Hch) as Hwb1t.
            change (is_wire_bound_pos A Ar a b r1 e0 = true) in Hwb1t.
            rewrite Hwb1t in Hwb1. discriminate Hwb1. } }
        { change (None = Some ptl) in Hch. discriminate Hch. } }
      { unfold t_step in Hch. rewrite Hfe_q in Hch. simpl in Hch.
        change (None = Some ptl) in Hch. discriminate Hch. } }
  Qed.

  (* The next port of the combined walk from [bs]: [Some e'] when the walk
     jumps from [bs] to [e'] (the far endpoint of [bs] is a wire-bound port of
     [r1] or [r2] with partner [e']), and [None] when the walk stops at [bs]. *)
  Definition comb_next (bs : port_ref) : option port_ref :=
    match far_endpoint A N bs with
    | None => None
    | Some e =>
        if is_wire_bound_pos A Ar a b r1 e then
          match wire_partner_of A Ar a b r1 e with
          | None => None
          | Some e' => Some e'
          end
        else if is_wire_bound_pos A Ar c d r2 e then
          match wire_partner_of A Ar c d r2 e with
          | None => None
          | Some e' => Some e'
          end
        else None
    end.

  (* One step of [comb_walk]: peel off the start port and continue from the
     next port (or stop). *)
  Lemma comb_walk_step (n : nat) (bs : port_ref) :
    comb_walk (S n) bs =
      match comb_next bs with
      | Some e' => bs :: comb_walk n e'
      | None => bs :: nil
      end.
  Proof.
    unfold comb_next.
    destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
    - (* far endpoint [f] present *)
      assert (Hlhs : comb_walk (S n) bs =
            match far_endpoint A N bs with
            | None => bs :: nil
            | Some e =>
                if is_wire_bound_pos A Ar a b r1 e then
                  match wire_partner_of A Ar a b r1 e with
                  | None => bs :: nil
                  | Some e' => bs :: comb_walk n e'
                  end
                else if is_wire_bound_pos A Ar c d r2 e then
                  match wire_partner_of A Ar c d r2 e with
                  | None => bs :: nil
                  | Some e' => bs :: comb_walk n e'
                  end
                else bs :: nil
            end).
      { reflexivity. }
      rewrite Hlhs.
      rewrite Hfe.
      cbn.
      destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
      + destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
        * cbn. reflexivity.
        * cbn. reflexivity.
      + destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
        * destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
          { cbn. reflexivity. }
          { cbn. reflexivity. }
        * cbn. reflexivity.
    - (* far endpoint absent *)
      simpl. rewrite Hfe. simpl. reflexivity.
  Qed.

  (* A terminating combined walk is stable under one extra step: once the walk
     reaches its terminal (a port whose far endpoint is non-wire-bound), a
     further step adds nothing. Induct on [n]; in the step case the first jump
     of both walks is the same, so the induction hypothesis applies to the
     continuation. *)
  Local Lemma comb_walk_stable_one (n : nat) (p e : port_ref) :
    comb_resolve n p = Some e -> comb_walk (S n) p = comb_walk n p.
  Proof.
    revert p e.
    induction n as [|n' IHn']; intros p e H.
    - (* [n = 0]: [comb_resolve 0 p = None] *)
      simpl in H. inversion H.
    - (* [n = S n'] *)
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + (* far endpoint [f] present *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        * (* [f] r1-wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* partner [fp]: both walks jump to [fp] *)
            simpl in H. rewrite Hfe in H. simpl in H.
            rewrite Hib1 in H. simpl in H. rewrite Hwp1 in H. simpl in H.
            apply IHn' in H.
            rewrite (comb_walk_step (S n') p), (comb_walk_step n' p).
            assert (Hnext : comb_next p = Some fp).
            { unfold comb_next. rewrite Hfe. cbn.
              rewrite Hib1. cbn. rewrite Hwp1. cbn. reflexivity. }
            rewrite Hnext.
            change (match Some fp with Some e' => p :: comb_walk (S n') e'
                     | None => p :: nil end)
              with (p :: comb_walk (S n') fp).
            change (match Some fp with Some e' => p :: comb_walk n' e'
                     | None => p :: nil end)
              with (p :: comb_walk n' fp).
            rewrite H. reflexivity. }
          { (* no partner: [comb_resolve (S n') p = None] *)
            simpl in H. rewrite Hfe in H. simpl in H.
            rewrite Hib1 in H. simpl in H. rewrite Hwp1 in H. simpl in H.
            inversion H. }
        * (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* partner [fp]: both walks jump to [fp] *)
              simpl in H. rewrite Hfe in H. simpl in H.
              rewrite Hib1 in H. simpl in H. rewrite Hib2 in H. simpl in H.
              rewrite Hwp2 in H. simpl in H.
              apply IHn' in H.
              rewrite (comb_walk_step (S n') p), (comb_walk_step n' p).
              assert (Hnext : comb_next p = Some fp).
              { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
                rewrite Hib2. cbn. rewrite Hwp2. cbn. reflexivity. }
              rewrite Hnext.
              change (match Some fp with Some e' => p :: comb_walk (S n') e'
                       | None => p :: nil end)
                with (p :: comb_walk (S n') fp).
              change (match Some fp with Some e' => p :: comb_walk n' e'
                       | None => p :: nil end)
                with (p :: comb_walk n' fp).
              rewrite H. reflexivity. }
            { (* no partner: [comb_resolve (S n') p = None] *)
              simpl in H. rewrite Hfe in H. simpl in H.
              rewrite Hib1 in H. simpl in H. rewrite Hib2 in H. simpl in H.
              rewrite Hwp2 in H. simpl in H.
              inversion H. } }
          { (* [f] non-wire-bound: the walk stops at [p] *)
            simpl in H. rewrite Hfe in H. simpl in H.
            rewrite Hib1 in H. simpl in H. rewrite Hib2 in H. simpl in H.
            (* [H : Some f = Some e]; the goal does not depend on [e] *)
            rewrite (comb_walk_step (S n') p), (comb_walk_step n' p).
            assert (Hnext : comb_next p = None).
            { unfold comb_next. rewrite Hfe. cbn. rewrite Hib1. cbn.
              rewrite Hib2. cbn. reflexivity. }
            rewrite Hnext.
            (* both sides reduce to [p :: nil]; the recursive call sits in the
               discarded [Some] branch, so no over-unfolding *)
            reflexivity. }
      + (* far endpoint absent: [comb_resolve (S n') p = None] *)
        simpl in H. rewrite Hfe in H. simpl in H. inversion H.
  Qed.

  (* A terminating combined walk is stable under any number of extra steps:
     once the walk reaches its terminal, further steps add nothing. Iterates
     [comb_walk_stable_one] along [comb_resolve_ext]. *)
  Local Lemma comb_walk_stable (n : nat) (p e : port_ref) :
    comb_resolve n p = Some e -> forall k, comb_walk (n + k) p = comb_walk n p.
  Proof.
    intros Hterm k.
    induction k as [|k' IHk'].
    - rewrite Nat.add_0_r. reflexivity.
    - (* [k = S k']: [comb_walk (n + S k') p = comb_walk n p] *)
      rewrite Nat.add_succ_r.
      assert (Hst : comb_walk (S (n + k')) p = comb_walk (n + k') p).
      { apply (comb_walk_stable_one (n + k') p e).
        apply (comb_resolve_ext n k' p e). exact Hterm. }
      rewrite Hst.
      apply IHk'.
  Qed.

  (* Successor characterization: in a terminating combined walk, the port
     immediately after [q] is [comb_next q]. Stated as: if the walk from [p]
     is [pre ++ q :: r :: rest], then [comb_next q = Some r]. Induct on the
     budget [B], peeling off the head port at each step. *)
  Local Lemma comb_walk_succ (B : nat) :
    forall (p t : port_ref),
      comb_resolve B p = Some t ->
      forall (pre : list port_ref) (q r : port_ref) (rest : list port_ref),
        comb_walk B p = pre ++ q :: r :: rest -> comb_next q = Some r.
  Proof.
    induction B as [|B' IH].
    - intros p t Hterm pre q r rest Hwalk. simpl in Hterm. inversion Hterm.
    - intros p t Hterm pre q r rest Hwalk.
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + (* far endpoint [f] present *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        * (* [f] r1-wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* partner [fp]: [comb_walk (S B') p = p :: comb_walk B' fp] *)
            simpl in Hwalk.
            rewrite Hfe in Hwalk. simpl in Hwalk.
            rewrite Hib1 in Hwalk. simpl in Hwalk.
            rewrite Hwp1 in Hwalk. simpl in Hwalk.
            destruct pre as [ | x pre'].
            { (* [pre = nil]: [q = p], [comb_walk B' fp = r :: rest] *)
              injection Hwalk as Hpq Htail. subst q.
              (* [Htail : comb_walk B' fp = r :: rest] *)
              assert (Hwalk2 : comb_walk (S B') p = p :: r :: rest).
              { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl.
                rewrite Hwp1. simpl. rewrite Htail. reflexivity. }
              assert (Hstep : comb_walk (S B') p =
                    match comb_next p with
                    | Some e' => p :: comb_walk B' e'
                    | None => p :: nil
                    end).
              { exact (comb_walk_step B' p). }
              rewrite Hstep in Hwalk2.
              destruct (comb_next p) as [e'|].
              { (* [comb_next p = Some e']: [comb_walk B' e' = r :: rest] *)
                simpl in Hwalk2. injection Hwalk2 as Hc.
                assert (Hnl : comb_walk B' e' <> nil).
                { intro Hnil. rewrite Hc in Hnil. inversion Hnil. }
                pose proof (comb_walk_head B' e' (comb_walk B' e') eq_refl
                                 Hnl r rest Hc) as He.
                rewrite He. reflexivity. }
              { (* [comb_next p = None] *)
                simpl in Hwalk2. inversion Hwalk2. } }
            { (* [pre = x :: pre']: [p = x], [comb_walk B' fp = pre' ++ q :: r :: rest] *)
              injection Hwalk as Hpx Htail. subst x.
              simpl in Hterm. rewrite Hfe in Hterm. simpl in Hterm.
              rewrite Hib1 in Hterm. simpl in Hterm.
              rewrite Hwp1 in Hterm. simpl in Hterm.
              apply (IH fp t Hterm) in Htail.
              exact Htail. } }
          { (* no partner: [comb_walk (S B') p = p :: nil], too short *)
            simpl in Hwalk.
            rewrite Hfe in Hwalk. simpl in Hwalk.
            rewrite Hib1 in Hwalk. simpl in Hwalk.
            rewrite Hwp1 in Hwalk. simpl in Hwalk.
            assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
            rewrite (length_app pre (q :: r :: rest)) in Hlen.
            simpl in Hlen. lia. }
        * (* [f] not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2-wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* partner [fp]: [comb_walk (S B') p = p :: comb_walk B' fp] *)
              simpl in Hwalk.
              rewrite Hfe in Hwalk. simpl in Hwalk.
              rewrite Hib1 in Hwalk. simpl in Hwalk.
              rewrite Hib2 in Hwalk. simpl in Hwalk.
              rewrite Hwp2 in Hwalk. simpl in Hwalk.
              destruct pre as [ | x pre'].
              { (* [pre = nil]: [q = p], [comb_walk B' fp = r :: rest] *)
                injection Hwalk as Hpq Htail. subst q.
                (* [Htail : comb_walk B' fp = r :: rest] *)
                assert (Hwalk2 : comb_walk (S B') p = p :: r :: rest).
                { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl.
                  rewrite Hib2. simpl. rewrite Hwp2. simpl.
                  rewrite Htail. reflexivity. }
                assert (Hstep : comb_walk (S B') p =
                      match comb_next p with
                      | Some e' => p :: comb_walk B' e'
                      | None => p :: nil
                      end).
                { exact (comb_walk_step B' p). }
                rewrite Hstep in Hwalk2.
                destruct (comb_next p) as [e'|].
                { (* [comb_next p = Some e'] *)
                  simpl in Hwalk2. injection Hwalk2 as Hc.
                  assert (Hnl : comb_walk B' e' <> nil).
                  { intro Hnil. rewrite Hc in Hnil. inversion Hnil. }
                  pose proof (comb_walk_head B' e' (comb_walk B' e') eq_refl
                                   Hnl r rest Hc) as He.
                  rewrite He. reflexivity. }
                { (* [comb_next p = None] *)
                  simpl in Hwalk2. inversion Hwalk2. } }
              { (* [pre = x :: pre'] *)
                injection Hwalk as Hpx Htail. subst x.
                simpl in Hterm. rewrite Hfe in Hterm. simpl in Hterm.
                rewrite Hib1 in Hterm. simpl in Hterm.
                rewrite Hib2 in Hterm. simpl in Hterm.
                rewrite Hwp2 in Hterm. simpl in Hterm.
                apply (IH fp t Hterm) in Htail.
                exact Htail. } }
            { (* no partner: [comb_walk (S B') p = p :: nil] *)
              simpl in Hwalk.
              rewrite Hfe in Hwalk. simpl in Hwalk.
              rewrite Hib1 in Hwalk. simpl in Hwalk.
              rewrite Hib2 in Hwalk. simpl in Hwalk.
              rewrite Hwp2 in Hwalk. simpl in Hwalk.
              assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
              rewrite (length_app pre (q :: r :: rest)) in Hlen.
              simpl in Hlen. lia. } }
          { (* [f] non-wire-bound: [comb_walk (S B') p = p :: nil] *)
            simpl in Hwalk.
            rewrite Hfe in Hwalk. simpl in Hwalk.
            rewrite Hib1 in Hwalk. simpl in Hwalk.
            rewrite Hib2 in Hwalk. simpl in Hwalk.
            assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
            rewrite (length_app pre (q :: r :: rest)) in Hlen.
            simpl in Hlen. lia. }
      + (* no far endpoint: [comb_walk (S B') p = p :: nil], too short *)
        simpl in Hwalk. rewrite Hfe in Hwalk. simpl in Hwalk.
        (* [Hwalk : p :: nil = pre ++ q :: r :: rest]; lengths disagree *)
        assert (Hlen : length (p :: nil) = length (pre ++ q :: r :: rest)).
            { rewrite Hwalk. reflexivity. } simpl in Hlen.
        rewrite (length_app pre (q :: r :: rest)) in Hlen. simpl in Hlen. lia.
  Qed.

  (* [In x (l ++ a :: nil)] means [x] is in [l] or [x = a]. Used to peel the
     trailing element off an [In] hypothesis. *)
  Local Lemma in_app_singleton (T : Type) (x : T) (l : list T) (z : T) :
    In x (l ++ z :: nil) -> In x l \/ x = z.
  Proof.
    intro H. induction l as [ | y l' IH].
    - cbn in H. destruct H as [Hheq | H1].
      { right. symmetry. exact Hheq. }
      { exfalso. cbn in H1. inversion H1. }
    - cbn in H. destruct H as [Hheq | H1].
      { left. cbn. left. exact Hheq. }
      { destruct (IH H1) as [Hl | Heq].
        { left. cbn. right. exact Hl. }
        { right. exact Heq. } }
  Qed.

  (* [NoDup (x :: x :: l)] is impossible: [x] appears twice. *)
  Local Lemma nodup_no_double_head (T : Type) (x : T) (l : list T) :
    NoDup (x :: x :: l) -> False.
  Proof.
    intros Hnodup.
    inversion Hnodup.
    apply H1.
    simpl. left. reflexivity.
  Qed.

  (* [NoDup (x :: l)] and [In x l] are contradictory. *)
  Local Lemma nodup_cons_contra (T : Type) (x : T) (l : list T) :
    NoDup (x :: l) -> In x l -> False.
  Proof.
    intros Hnodup Hin.
    inversion Hnodup.
    exact (H1 Hin).
  Qed.

  (* [In p l] decomposes [l] as [pre_a ++ p :: pre_b]. *)
  Local Lemma in_split_at' (T : Type) (p : T) (l : list T) :
    In p l -> exists pre_a pre_b, l = pre_a ++ p :: pre_b.
  Proof.
    induction l as [ | z l0 IHl].
    - intros H. inversion H.
    - intros H. cbn in H. destruct H as [Hheq | H2].
      { subst z. exists nil, l0. simpl. reflexivity. }
      { destruct (IHl H2) as [pre_a [pre_b Heq]].
        exists (z :: pre_a), pre_b.
        rewrite Heq. simpl. reflexivity. }
  Qed.

  (* Left-associated append associativity: [(l ++ l1) ++ l2 = l ++ (l1 ++ l2)]. *)
  Local Lemma app_assoc' (T : Type) (l l1 l2 : list T) :
    (l ++ l1) ++ l2 = l ++ (l1 ++ l2).
  Proof.
    induction l as [ | x l0 IHl].
    - simpl. reflexivity.
    - simpl. f_equal. apply IHl.
  Qed.

  (* [In x l'] implies [In x (l ++ l')]. *)
  Local Lemma in_app_r' (T : Type) (x : T) (l l' : list T) :
    In x l' -> In x (l ++ l').
  Proof.
    intros H.
    induction l as [ | y l0 IHl].
    - simpl. exact H.
    - simpl. right. exact IHl.
  Qed.

  (* If [p] is in [pre''], the walk from [fp] is [fp :: pre'' ++ bl :: nil],
     and [comb_next p = Some fp], then [fp] appears in the tail
     [pre'' ++ bl :: nil]: the deterministic walk steps from [p] back to [fp],
     so [fp] is visited twice. *)
  Local Lemma fp_in_tail (B' : nat) (fp p bl t : port_ref)
      (pre'' : list port_ref)
      (Hres_fp : comb_resolve B' fp = Some t)
      (Hc : comb_walk B' fp = fp :: pre'' ++ bl :: nil)
      (Hnext : comb_next p = Some fp)
      (Hhin : In p pre'') :
    In fp (pre'' ++ bl :: nil).
  Proof.
    destruct (in_split_at' _ p pre'' Hhin) as [pre_a [pre_b Heq_split]].
    rewrite Heq_split in Hc.
    rewrite Heq_split.
    (* Hc : comb_walk B' fp = fp :: (pre_a ++ p :: pre_b) ++ bl :: nil *)
    (* Goal: In fp ((pre_a ++ p :: pre_b) ++ bl :: nil) *)
    destruct pre_b as [ | r0 rest0].
    { (* pre_b = nil: the element after [p] is [bl]; hence [bl = fp]. *)
      assert (Happ : (pre_a ++ p :: nil) ++ bl :: nil = pre_a ++ p :: bl :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ in Hc.
      assert (Hwalk : comb_walk B' fp = (fp :: pre_a) ++ p :: bl :: nil).
      { rewrite Hc. simpl. reflexivity. }
      pose proof (comb_walk_succ B' fp t Hres_fp (fp :: pre_a) p bl nil Hwalk)
        as Hsucc.
      assert (Heq : Some fp = Some bl).
      { rewrite <- Hsucc. symmetry. exact Hnext. }
      injection Heq as Hbl. subst bl.
      assert (Happ2 : (pre_a ++ p :: nil) ++ fp :: nil = pre_a ++ p :: fp :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ2.
      apply in_app_r'.
      simpl. right. simpl. left. reflexivity. }
    { (* pre_b = r0 :: rest0: the element after [p] is [r0]; hence [r0 = fp]. *)
      assert (Happ : (pre_a ++ p :: r0 :: rest0) ++ bl :: nil
                    = pre_a ++ p :: r0 :: rest0 ++ bl :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ in Hc.
      assert (Hwalk : comb_walk B' fp =
            (fp :: pre_a) ++ p :: r0 :: rest0 ++ bl :: nil).
      { rewrite Hc. simpl. reflexivity. }
      pose proof (comb_walk_succ B' fp t Hres_fp (fp :: pre_a) p r0
            (rest0 ++ bl :: nil) Hwalk) as Hsucc.
      assert (Heq : Some fp = Some r0).
      { rewrite <- Hsucc. symmetry. exact Hnext. }
      injection Heq as Hr0. subst r0.
      assert (Happ2 : (pre_a ++ p :: fp :: rest0) ++ bl :: nil
                    = pre_a ++ p :: fp :: rest0 ++ bl :: nil).
      { rewrite app_assoc'. simpl. reflexivity. }
      rewrite Happ2.
      apply in_app_r'.
      simpl. right. simpl. left. reflexivity. }
  Qed.

  (* [comb_walk (S n) p] in the [Some]/[None] cases of [comb_next p]. *)
  Lemma comb_walk_step_Some (n : nat) (p e' : port_ref) :
    comb_next p = Some e' -> comb_walk (S n) p = p :: comb_walk n e'.
  Proof.
    intro H.
    rewrite (comb_walk_step n p).
    rewrite H.
    simpl. reflexivity.
  Qed.

  Lemma comb_walk_step_None (n : nat) (p : port_ref) :
    comb_next p = None -> comb_walk (S n) p = p :: nil.
  Proof.
    intro H.
    rewrite (comb_walk_step n p).
    rewrite H.
    simpl. reflexivity.
  Qed.

  (* A shorter combined walk from the same start port is a prefix of a longer
     one: increasing the budget only extends the walk (the first step is the
     same, so the induction hypothesis applies to the shared continuation). *)
  Local Lemma comb_walk_prefix_mono (n1 n2 : nat) (p : port_ref) (Hle : n1 <= n2) :
    exists K, comb_walk n2 p = comb_walk n1 p ++ K.
  Proof.
    generalize dependent p.
    generalize dependent n1.
    induction n2 as [|n2' IHN2']; intros n1 Hle p.
    - (* [n2 = 0]: [n1 = 0] *)
      assert (Hn1 : n1 = 0). { lia. }
      subst n1.
      exists nil. simpl. reflexivity.
    - (* [n2 = S n2'] *)
      destruct n1 as [|n1'].
      + (* [n1 = 0]: [comb_walk 0 p = nil] is a prefix of anything *)
        exists (comb_walk (S n2') p). simpl. reflexivity.
      + (* [n1 = S n1']: both walks take the same first step *)
        assert (Hle' : n1' <= n2'). { lia. }
        destruct (comb_next p) eqn:Hnext.
        * (* [comb_next p = Some p0]: both continue to [p0] *)
          rewrite (comb_walk_step_Some n2' p p0 Hnext),
                  (comb_walk_step_Some n1' p p0 Hnext).
          pose proof (IHN2' n1' Hle' p0) as HK.
          destruct HK as [K Hk].
          exists K.
          rewrite Hk.
          simpl. reflexivity.
        * (* [comb_next p = None]: both stop at [p] *)
          rewrite (comb_walk_step_None n2' p Hnext),
                  (comb_walk_step_None n1' p Hnext).
          exists nil. simpl. reflexivity.
  Qed.

  (* [pre' ++ q :: rest] is never empty (it contains [q]). *)
  Lemma app_cons_ne_nil (pre' rest : list port_ref) (q : port_ref) :
    pre' ++ q :: rest <> nil.
  Proof.
    induction pre' as [|y pre'' _]; intro H.
    - simpl in H. inversion H.
    - simpl in H. inversion H.
  Qed.

  (* The suffix of a combined walk starting at [q] is the walk from [q] with the
     remaining budget: if [q] occurs at position [length pre] in [comb_walk N esc],
     then the continuation of the walk from [q] is exactly [comb_walk (N - length pre) q].
     This holds because the walk is deterministic (each step is fixed by
     [comb_next]), so the continuation from [q] does not depend on how [q] was reached. *)
  Lemma comb_walk_suffix (B : nat) (esc q : port_ref) (pre rest : list port_ref) :
    comb_walk B esc = pre ++ q :: rest ->
    comb_walk (B - length pre) q = q :: rest.
  Proof.
    revert esc q pre rest.
    induction B as [|n' IHB]; intros esc q pre rest H.
    - (* [B = 0]: [comb_walk 0 esc = nil] but [pre ++ q :: rest] is a cons *)
      simpl in H.
      exfalso.
      apply (app_cons_ne_nil pre rest q).
      exact (eq_sym H).
    - (* [B = S n'] *)
      assert (Hstep : comb_walk (S n') esc =
            match comb_next esc with
            | Some e' => esc :: comb_walk n' e'
            | None => esc :: nil
            end).
      { exact (comb_walk_step n' esc). }
      rewrite Hstep in H.
      destruct pre as [|x pre'].
      + (* [pre = nil]: [comb_walk (S n') esc = q :: rest], so [q = esc] *)
        destruct (comb_next esc) eqn:Hnext.
        * (* [Some p]: [esc :: comb_walk n' p = q :: rest] *)
          injection H as Heq Hq. subst q.
          assert (Hsub : S n' - length (@nil port_ref) = S n'). { simpl. reflexivity. }
          rewrite Hsub.
          rewrite (comb_walk_step_Some n' esc p Hnext).
          rewrite Hq. reflexivity.
        * (* [None]: [esc :: nil = q :: rest] *)
          injection H as Heq Hq. subst q.
          assert (Hsub : S n' - length (@nil port_ref) = S n'). { simpl. reflexivity. }
          rewrite Hsub.
          rewrite (comb_walk_step_None n' esc Hnext).
          rewrite Hq. reflexivity.
      + (* [pre = x :: pre']: [comb_walk (S n') esc = x :: (pre' ++ q :: rest)] *)
        destruct (comb_next esc) eqn:Hnext.
        * (* [Some p]: [esc :: comb_walk n' p = x :: (pre' ++ q :: rest)] *)
          injection H as Hx Hpre. subst x.
          simpl.
          exact (IHB p q pre' rest Hpre).
        * (* [None]: [esc :: nil = x :: (pre' ++ q :: rest)] -- impossible *)
          injection H as Hx Hnil. subst x.
          exfalso.
          apply (app_cons_ne_nil pre' rest q).
          exact (eq_sym Hnil).
  Qed.

  (* Increasing the budget by one does not extend a walk that already ends at a
     stopping point (a port whose [comb_next] is [None]). *)
  Local Lemma comb_walk_stable_step (B : nat) (q bl : port_ref) (pre : list port_ref) :
    comb_walk B q = pre ++ bl :: nil ->
    comb_next bl = None ->
    comb_walk (S B) q = pre ++ bl :: nil.
  Proof.
    generalize dependent pre.
    generalize dependent bl.
    generalize dependent q.
    induction B as [|B' IHB]; intros q bl pre H Hstop.
    - (* [B = 0]: [comb_walk 0 q = nil] but [pre ++ bl :: nil] is a cons *)
      simpl in H.
      exfalso.
      apply (app_cons_ne_nil pre nil bl).
      exact (eq_sym H).
    - (* [B = S B'] *)
      destruct (comb_next q) eqn:Hnext.
      + (* [comb_next q = Some p] *)
        assert (Hstep : comb_walk (S B') q = q :: comb_walk B' p).
        { exact (comb_walk_step_Some B' q p Hnext). }
        rewrite Hstep in H.
        destruct pre as [|p0 pre'].
        * (* [pre = nil]: [q :: comb_walk B' p = bl :: nil], so [q = bl]; but
             [comb_next q = Some p] and [comb_next bl = None] -- contradiction *)
          simpl in H.
          injection H as Hq Hrest. subst q.
          rewrite Hnext in Hstop.
          inversion Hstop.
        * (* [pre = p0 :: pre']: [q :: comb_walk B' p = p0 :: (pre' ++ bl :: nil)] *)
          simpl in H.
          injection H as Hp0 Hrest. subst p0.
          assert (Hstep2 : comb_walk (S (S B')) q = q :: comb_walk (S B') p).
          { exact (comb_walk_step_Some (S B') q p Hnext). }
          rewrite Hstep2.
          assert (HIH : comb_walk (S B') p = pre' ++ bl :: nil).
          { exact (IHB p bl pre' Hrest Hstop). }
          rewrite HIH.
          simpl.
          reflexivity.
      + (* [comb_next q = None]: both [comb_walk (S B') q] and [comb_walk (S (S B')) q] are [q :: nil] *)
        assert (Hstep : comb_walk (S B') q = q :: nil).
        { exact (comb_walk_step_None B' q Hnext). }
        rewrite Hstep in H.
        assert (Hstep2 : comb_walk (S (S B')) q = q :: nil).
        { exact (comb_walk_step_None (S B') q Hnext). }
        rewrite Hstep2.
        exact H.
  Qed.

  (* A walk that ends at a stopping point is unchanged by any budget increase. *)
  Local Lemma comb_walk_stable_at_stop (B m : nat) (q bl : port_ref) (pre : list port_ref) :
    comb_walk B q = pre ++ bl :: nil ->
    comb_next bl = None ->
    comb_walk (B + m) q = pre ++ bl :: nil.
  Proof.
    generalize dependent pre.
    generalize dependent bl.
    generalize dependent q.
    generalize dependent B.
    induction m as [|m' IHM]; intros B q bl pre H Hstop.
    - (* [m = 0] *)
      rewrite Nat.add_0_r. exact H.
    - (* [m = S m'] *)
      assert (HH : comb_walk (B + m') q = pre ++ bl :: nil).
      { exact (IHM B q bl pre H Hstop). }
      assert (Hstep : comb_walk (S (B + m')) q = pre ++ bl :: nil).
      { exact (comb_walk_stable_step (B + m') q bl pre HH Hstop). }
      rewrite Nat.add_succ_r.
      exact Hstep.
  Qed.

  (* [n <=? m = true] implies [n <= m]. *)
  Local Lemma leb_true_le (n m : nat) :
    (n <=? m) = true -> n <= m.
  Proof.
    generalize dependent m.
    induction n as [|n' IHN]; intros m H.
    - lia.
    - destruct m as [|m'].
      + simpl in H. discriminate H.
      + simpl in H.
        assert (Hnm : n' <= m'). { apply IHN. exact H. }
        lia.
  Qed.

  (* [n <=? m = false] implies [m <= n]. *)
  Local Lemma leb_false_ge (n m : nat) :
    (n <=? m) = false -> m <= n.
  Proof.
    generalize dependent m.
    induction n as [|n' IHN]; intros m H.
    - simpl in H. discriminate H.
    - destruct m as [|m'].
      + simpl in H. lia.
      + simpl in H.
        assert (Hnm : m' <= n'). { apply IHN. exact H. }
        lia.
  Qed.

  (* A walk that ends at a stopping point is a prefix of the walk from the same
     start with any other budget: the shorter walk is a prefix of the longer, and
     the longer cannot extend past the stopping point. *)
  Lemma comb_walk_prefix_of_terminated (B B' : nat) (q bl : port_ref) (pre : list port_ref) :
    comb_walk B q = pre ++ bl :: nil ->
    comb_next bl = None ->
    exists K, (pre ++ bl :: nil) = comb_walk B' q ++ K.
  Proof.
    intros H Hstop.
    destruct (Nat.leb B' B) eqn:Hle.
    - (* [B' <= B]: the shorter walk is a prefix of the longer *)
      pose proof (comb_walk_prefix_mono B' B q (leb_true_le B' B Hle)) as HK.
      destruct HK as [K Hk].
      exists K.
      rewrite <- H.
      exact Hk.
    - (* [B < B']: the longer walk cannot extend past the stopping point *)
      exists nil.
      assert (Hle_nat : B <= B'). { apply leb_false_ge. exact Hle. }
      assert (Hdiff : B' = B + (B' - B)). { lia. }
      rewrite Hdiff.
      simpl.
      assert (Hstable : comb_walk (B + (B' - B)) q = pre ++ bl :: nil).
      { exact (comb_walk_stable_at_stop B (B' - B) q bl pre H Hstop). }
      rewrite Hstable.
      now rewrite app_nil_r.
  Qed.

  (* [NoDup] (Stdlib) implies [t_nodup] (the inductive used by the
     position-injectivity lemmas). *)
  Local Lemma nodup_to_tnodup (l : list port_ref) (Hnd : NoDup l) : t_nodup l.
  Proof.
    induction l as [|h tl IHl]; simpl.
    { apply tn_nil. }
    { apply (proj1 (NoDup_cons_iff h tl)) in Hnd.
      destruct Hnd as [Hnh Htl].
      apply (tn_cons h tl).
      { exact Hnh. }
      { exact (IHl Htl). } }
  Qed.

  (* A [NoDup] list of r2-wire-bound [c d] ports has length at most [sc_bb2]:
     each such port occupies a distinct boundary position in [0, sc_bb2). *)
  Local Lemma r2wb_nodup_len_bound (L : list port_ref)
        (Hnd : NoDup L)
        (Hwb : forall x, In x L -> is_wire_bound_pos A Ar c d r2 x = true) :
    length L <= sc_bb2.
  Proof.
    set (aa' := Ar (fst (ru_lhs r2))).
    set (ab' := Ar (snd (ru_lhs r2))).
    pose proof (nodup_to_tnodup L Hnd) as Htn.
    (* Every element is a boundary port with an in-range position. *)
    assert (Hpos : forall x, In x L -> exists i, bound_pos_of aa' ab' c d x = Some i /\ i < aa' + ab').
    { intros x Hx.
      pose proof (wire_bound_implies_bound A Ar c d r2 x (Hwb x Hx)) as Hbound.
      unfold is_bound_port in Hbound.
      destruct (bound_pos_of aa' ab' c d x) as [i|] eqn:Hposx.
      { exists i. split.
        { reflexivity. }
        { exact (bound_pos_of_Some_range aa' ab' c d x i Hposx). } }
      { exfalso. unfold aa' in Hposx. unfold ab' in Hposx.
        rewrite Hposx in Hbound. simpl in Hbound. inversion Hbound. } }
    (* Distinct elements have distinct positions. *)
    assert (Hposinj : forall x y, In x L -> In y L -> x <> y ->
      pos_of aa' ab' c d x <> pos_of aa' ab' c d y).
    { intros x y Hx Hy Hxy.
      destruct (Hpos x Hx) as [ix [Hpx Hix]].
      destruct (Hpos y Hy) as [iy [Hpy Hiy]].
      intro Hpeq.
      unfold pos_of in Hpeq.
      rewrite Hpx in Hpeq.
      rewrite Hpy in Hpeq.
      simpl in Hpeq.
      subst iy.
      pose proof (bound_pos_of_Some_inv aa' ab' c d (proj1 Hap_cd) x ix Hix Hpx) as Hxport.
      pose proof (bound_pos_of_Some_inv aa' ab' c d (proj1 Hap_cd) y ix Hiy Hpy) as Hyport.
      apply Hxy.
      rewrite Hxport.
      rewrite <- Hyport.
      reflexivity. }
    pose proof (map_inj_nodup (pos_of aa' ab' c d) L Htn Hposinj) as Hmapnodup.
    assert (Hmaprange : forall x, In x (map (pos_of aa' ab' c d) L) -> x < aa' + ab').
    { intros x Hx.
      apply (proj1 (in_map_iff (pos_of aa' ab' c d) L x)) in Hx.
      destruct Hx as [y [Hyf Hy]].
      destruct (Hpos y Hy) as [iy [Hpy Hiy]].
      rewrite <- Hyf.
      unfold pos_of.
      rewrite Hpy.
      simpl.
      exact Hiy. }
    pose proof (t_nodup_range_len (aa' + ab') (map (pos_of aa' ab' c d) L) Hmapnodup Hmaprange) as Hlen.
    rewrite (List.length_map (pos_of aa' ab' c d) L) in Hlen.
    change (aa' + ab') with sc_bb2 in Hlen.
    exact Hlen.
  Qed.

  (* A [NoDup] list of [r1] wire-bound ports has length <= [sc_bb1]. (Mirror of [r2wb_nodup_len_bound].) *)
  Local Lemma r1wb_nodup_len_bound (L : list port_ref)
        (Hnd : NoDup L)
        (Hwb : forall x, In x L -> is_wire_bound_pos A Ar a b r1 x = true) :
    length L <= sc_bb1.
  Proof.
    set (aa' := Ar (fst (ru_lhs r1))).
    set (ab' := Ar (snd (ru_lhs r1))).
    pose proof (nodup_to_tnodup L Hnd) as Htn.
    (* Every element is a boundary port with an in-range position. *)
    assert (Hpos : forall x, In x L -> exists i, bound_pos_of aa' ab' a b x = Some i /\ i < aa' + ab').
    { intros x Hx.
      pose proof (wire_bound_implies_bound A Ar a b r1 x (Hwb x Hx)) as Hbound.
      unfold is_bound_port in Hbound.
      destruct (bound_pos_of aa' ab' a b x) as [i|] eqn:Hposx.
      { exists i. split.
        { reflexivity. }
        { exact (bound_pos_of_Some_range aa' ab' a b x i Hposx). } }
      { exfalso. unfold aa' in Hposx. unfold ab' in Hposx.
        rewrite Hposx in Hbound. simpl in Hbound. inversion Hbound. } }
    (* Distinct elements have distinct positions. *)
    assert (Hposinj : forall x y, In x L -> In y L -> x <> y ->
      pos_of aa' ab' a b x <> pos_of aa' ab' a b y).
    { intros x y Hx Hy Hxy.
      destruct (Hpos x Hx) as [ix [Hpx Hix]].
      destruct (Hpos y Hy) as [iy [Hpy Hiy]].
      intro Hpeq.
      unfold pos_of in Hpeq.
      rewrite Hpx in Hpeq.
      rewrite Hpy in Hpeq.
      simpl in Hpeq.
      subst iy.
      pose proof (bound_pos_of_Some_inv aa' ab' a b (proj1 Hap_ab) x ix Hix Hpx) as Hxport.
      pose proof (bound_pos_of_Some_inv aa' ab' a b (proj1 Hap_ab) y ix Hiy Hpy) as Hyport.
      apply Hxy.
      rewrite Hxport.
      rewrite <- Hyport.
      reflexivity. }
    pose proof (map_inj_nodup (pos_of aa' ab' a b) L Htn Hposinj) as Hmapnodup.
    assert (Hmaprange : forall x, In x (map (pos_of aa' ab' a b) L) -> x < aa' + ab').
    { intros x Hx.
      apply (proj1 (in_map_iff (pos_of aa' ab' a b) L x)) in Hx.
      destruct Hx as [y [Hyf Hy]].
      destruct (Hpos y Hy) as [iy [Hpy Hiy]].
      rewrite <- Hyf.
      unfold pos_of.
      rewrite Hpy.
      simpl.
      exact Hiy. }
    pose proof (t_nodup_range_len (aa' + ab') (map (pos_of aa' ab' a b) L) Hmapnodup Hmaprange) as Hlen.
    rewrite (List.length_map (pos_of aa' ab' a b) L) in Hlen.
    change (aa' + ab') with sc_bb1 in Hlen.
    exact Hlen.
  Qed.

  (* Every port of a combined walk whose start is wire-bound is itself wire-bound
     (under r1 or r2). The start is wire-bound; each successor is the wire partner
     of a wire-bound far endpoint, hence wire-bound under the same rule. Used to
     show the r1/r2 wire-bound ports partition the walk. *)
  Lemma comb_walk_wb_ports (B : nat) (wstart : port_ref) :
    (is_wire_bound_pos A Ar a b r1 wstart = true \/ is_wire_bound_pos A Ar c d r2 wstart = true) ->
    forall x, In x (comb_walk B wstart) ->
    is_wire_bound_pos A Ar a b r1 x = true \/ is_wire_bound_pos A Ar c d r2 x = true.
  Proof.
    generalize dependent wstart.
    induction B as [|n' IHn']; intros wstart Hwb x Hx.
    { (* B = 0: comb_walk 0 wstart = nil *)
      simpl in Hx. inversion Hx. }
    { (* B = S n' *)
      rewrite (comb_walk_step n' wstart) in Hx.
      destruct (comb_next wstart) as [e'|] eqn:Hnext.
      { (* Some e': comb_walk (S n') wstart = wstart :: comb_walk n' e' *)
        destruct Hx as [Hxh|Hxt] eqn:Hxdestr.
        { (* x = wstart: use Hwb *)
          subst x.
          exact Hwb. }
        { (* x in comb_walk n' e': e' is wire-bound (wire partner of a wb far endpoint) *)
          assert (He'wb : is_wire_bound_pos A Ar a b r1 e' = true \/ is_wire_bound_pos A Ar c d r2 e' = true).
          { unfold comb_next in Hnext.
            destruct (far_endpoint A N wstart) as [f|] eqn:Hfe.
            { (* Some f *)
              destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
              { (* f r1-wb *)
                destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
                { (* Some fp: e' = fp, f r1-wb partner e' *)
                  cbn in Hnext. injection Hnext as He. subst e'.
                  left.
                  apply (wire_partner_Some_is_wire_bound A Ar a b r1 fp f).
                  apply (wire_partner_sym A Ar a b r1 (proj1 Hap_ab) Hc1 f fp).
                  exact Hwp1. }
                { (* None: contradicts Hnext *)
                  cbn in Hnext. inversion Hnext. } }
              { (* f not r1-wb *)
                destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
                { (* f r2-wb *)
                  destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
                  { (* Some fp: e' = fp, f r2-wb partner e' *)
                    cbn in Hnext. injection Hnext as He. subst e'.
                    right.
                    apply (wire_partner_Some_is_wire_bound A Ar c d r2 fp f).
                    apply (wire_partner_sym A Ar c d r2 (proj1 Hap_cd) Hc2 f fp).
                    exact Hwp2. }
                  { (* None: contradicts Hnext *)
                    cbn in Hnext. inversion Hnext. } }
                { (* f not r2-wb: contradicts Hnext *)
                  cbn in Hnext. inversion Hnext. } }
            }
            { (* None: contradicts Hnext *)
              cbn in Hnext. inversion Hnext. }
          }
          apply (IHn' e' He'wb x Hxt). }
      }
      { (* None: comb_walk (S n') wstart = wstart :: nil *)
        destruct Hx as [Hxh|Hxt] eqn:Hxdestr2.
        { subst x. exact Hwb. }
        { simpl in Hxt. inversion Hxt. }
      }
    }
  Qed.


  (* The a/b ports visited by the pure-r1 walk [resolve_wire_endpoint sc_N2 a b r1 n b]:
     [b] followed by the r1-partners of the a/b-bound far endpoints, up to [n] steps.
     The terminal (a non-a/b-bound far endpoint) is not included. This is the
     sc_N2 counterpart of the r1-wire-bound ports of the combined N-walk. *)
  Local Fixpoint sc2_r1_walk (n : nat) (bs : port_ref) : list port_ref :=
    match n with
    | 0 => nil
    | S n' =>
        match far_endpoint A sc_N2 bs with
        | None => bs :: nil
        | Some e =>
            if is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e then
              match wire_partner_of A Ar a b r1 e with
              | None => bs :: nil
              | Some e' => bs :: sc2_r1_walk n' e'
              end
            else bs :: nil
        end
    end.

  (* The pure-r1 walk with budget [n] visits at most [n] a/b ports. *)
  Local Lemma sc2_r1_walk_len (n : nat) (bs : port_ref) : length (sc2_r1_walk n bs) <= n.
  Proof.
    generalize dependent bs.
    induction n as [|n' IHn']; intros bs.
    { simpl. reflexivity. }
    { simpl.
      destruct (far_endpoint A sc_N2 bs) as [e|] eqn:Hfe; simpl.
      { destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hib; simpl.
        { destruct (wire_partner_of A Ar a b r1 e) as [e'|] eqn:Hwp; simpl.
          { pose proof (IHn' e') as HIHe'. lia. }
          { lia. } }
        { lia. } }
      { lia. } }
  Qed.

  (* The [r2]-segment of the combined walk from an [r2]-wire-bound start [b]:
     the maximal prefix following [r2] wire partners (the same step condition
     as [t_step] for [r2]). *)
  Fixpoint r2seg (n : nat) (b : port_ref) : list port_ref :=
    match n with
    | 0 => nil
    | S n' =>
        match far_endpoint A N b with
        | None => b :: nil
        | Some e =>
            if is_wire_bound_pos A Ar c d r2 e then
              match wire_partner_of A Ar c d r2 e with
              | None => b :: nil
              | Some e' => b :: r2seg n' e'
              end
            else b :: nil
        end
    end.

  (* An [r1]-wire-bound port is not [r2]-wire-bound (disjoint agents a/b vs c/d). *)
  Lemma r1wb_not_r2wb (e : port_ref) (He : is_wire_bound_pos A Ar a b r1 e = true) :
    is_wire_bound_pos A Ar c d r2 e = false.
  Proof.
    assert (Heb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true).
    { exact (wire_bound_implies_bound A Ar a b r1 e He). }
    destruct e as [ea ep].
    destruct (r1bound_ab_port (ea, ep) Heb) as [Hea|Heb2].
    { simpl in Hea. subst ea.
      unfold is_wire_bound_pos.
      assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (a, ep) = None).
      { unfold bound_pos_of.
        assert (Hac : Nat.eqb a c = false). { exact (proj2 (Nat.eqb_neq a c) (proj1 Hdisj)). }
        assert (Had : Nat.eqb a d = false). { exact (proj2 (Nat.eqb_neq a d) (proj1 (proj2 Hdisj))). }
        rewrite Hac. simpl. rewrite Had. simpl. reflexivity. }
      rewrite Hnone. simpl. reflexivity. }
    { simpl in Heb2. subst ea.
      unfold is_wire_bound_pos.
      assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (b, ep) = None).
      { unfold bound_pos_of.
        assert (Hbc : Nat.eqb b c = false). { exact (proj2 (Nat.eqb_neq b c) (proj1 (proj2 (proj2 Hdisj)))). }
        assert (Hbd : Nat.eqb b d = false). { exact (proj2 (Nat.eqb_neq b d) (proj2 (proj2 (proj2 Hdisj)))). }
        rewrite Hbc. simpl. rewrite Hbd. simpl. reflexivity. }
      rewrite Hnone. simpl. reflexivity. }
  Qed.

  (* Prepending [f'] to the [r2]-segment [r2seg n e1'] (a [t_chain] from [e1'])
     yields a [t_chain] from [f'], provided [t_step f' = Some e1']. Extracted to a
     top-level lemma to avoid a focus error from a deeply-nested list destruct. *)
  Local Lemma r2seg_tc_cons (aa2 ab2 : nat) (f' e1' : port_ref) (l : list port_ref)
      (Hstep : t_step A Ar N c d r2 aa2 ab2 f' = Some e1')
      (Htc : t_chain A Ar N c d r2 aa2 ab2 e1' l) :
    t_chain A Ar N c d r2 aa2 ab2 f' (f' :: l).
  Proof.
    inversion Htc.
    { (* [tc_base]: [l = e1' :: nil]. *)
      apply (tc_cons A Ar N c d r2 aa2 ab2 f' e1' nil).
      { exact Hstep. }
      { exact (tc_base A Ar N c d r2 aa2 ab2 e1'). } }
    { (* [tc_cons]: [l = e1' :: b' :: tl]. *)
      apply (tc_cons A Ar N c d r2 aa2 ab2 f' e1' (b' :: tl)).
      { exact Hstep. }
      { apply (tc_cons A Ar N c d r2 aa2 ab2 e1' b' tl).
        { exact H. }
        { exact H0. } } }
  Qed.

  (* If the combined walk from an [r2]-wire-bound [f'] reaches an [r1]-wire-bound
     port (its [r1]-filter is non-empty), then its [r2]-segment [r2seg n' f'] is a
     terminating [r2] [t_chain] from [f']: its last element [t2] has
     [t_step N c d r2 t2 = None] and far endpoint [f0] (not [r2]-wire-bound). *)
  Local Lemma r2seg_terminating (n' : nat) (f' : port_ref)
      (Hf'_r2wb : is_wire_bound_pos A Ar c d r2 f' = true)
      (h0 : port_ref) (tl0 : list port_ref)
      (Hhead : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n' f') = h0 :: tl0) :
    exists t2 f0,
      t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) f' (r2seg n' f')
      /\ t_last (r2seg n' f') = Some t2
      /\ t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) t2 = None
      /\ far_endpoint A N t2 = Some f0
      /\ is_wire_bound_pos A Ar c d r2 f0 = false.
  Proof.
    set (aa2 := Ar (fst (ru_lhs r2))).
    set (ab2 := Ar (snd (ru_lhs r2))).
    set (TC2 := fun (b : port_ref) (l : list port_ref) =>
                 t_chain A Ar N c d r2 aa2 ab2 b l).
    set (ST2 := fun (b : port_ref) =>
                 t_step A Ar N c d r2 aa2 ab2 b).
    revert f' Hf'_r2wb h0 tl0 Hhead.
    induction n' as [|n'' IH].
    { (* [n' = 0]: [comb_walk 0 f' = nil], filter = nil, contradicts [h0 :: tl0]. *)
      intros f' Hf'_r2wb h0 tl0 Hhead.
      assert (Hnil : comb_walk 0 f' = nil). { cbn. reflexivity. }
      rewrite Hnil in Hhead. simpl in Hhead. discriminate Hhead. }
    { (* [n' = S n''] *)
      intros f' Hf'_r2wb h0 tl0 Hhead.
      assert (Hf'_not_r1wb : is_wire_bound_pos A Ar a b r1 f' = false).
      { pose proof (wire_bound_implies_bound A Ar c d r2 f' Hf'_r2wb) as Hf'_bound.
        exact (sc_bound_r2_not_r1wb f' Hf'_bound). }
      destruct (far_endpoint A N f') as [e1|] eqn:Hfe.
      { (* [far_endpoint N f' = Some e1] *)
        destruct (is_wire_bound_pos A Ar a b r1 e1) eqn:He1_r1.
        { (* [e1 r1-wb]: the r2-segment is just [f']; [r2seg (S n'') f' = f' :: nil]. *)
          assert (Hseg : r2seg (S n'') f' = f' :: nil).
          { cbn. rewrite Hfe. cbn. rewrite (r1wb_not_r2wb e1 He1_r1). cbn. reflexivity. }
          exists f', e1.
          split. { rewrite Hseg. exact (tc_base A Ar N c d r2 aa2 ab2 f'). }
          split. { rewrite Hseg. simpl. reflexivity. }
          split.
          { (* [t_step N c d r2 f' = None]: [e1] is r1-wb, hence not r2-bound. *)
            change (t_step A Ar N c d r2 aa2 ab2 f' = None).
            unfold t_step. rewrite Hfe. cbn.
            assert (He1_not_r2bound : is_bound_port aa2 ab2 c d e1 = false).
            { (* [e1] r1-wb => agent a/b => not a r2 boundary port. *)
              assert (He1_r1bound : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e1 = true).
              { exact (wire_bound_implies_bound A Ar a b r1 e1 He1_r1). }
              destruct e1 as [ea1 ep1].
              destruct (r1bound_ab_port (ea1, ep1) He1_r1bound) as [Hea|Heb2].
              { simpl in Hea. subst ea1.
                unfold is_bound_port.
                assert (Hnone : bound_pos_of aa2 ab2 c d (a, ep1) = None).
                { unfold bound_pos_of.
                  assert (Hac : Nat.eqb a c = false). { exact (proj2 (Nat.eqb_neq a c) (proj1 Hdisj)). }
                  assert (Had : Nat.eqb a d = false). { exact (proj2 (Nat.eqb_neq a d) (proj1 (proj2 Hdisj))). }
                  rewrite Hac. simpl. rewrite Had. simpl. reflexivity. }
                rewrite Hnone. simpl. reflexivity. }
              { simpl in Heb2. subst ea1.
                unfold is_bound_port.
                assert (Hnone : bound_pos_of aa2 ab2 c d (b, ep1) = None).
                { unfold bound_pos_of.
                  assert (Hbc : Nat.eqb b c = false). { exact (proj2 (Nat.eqb_neq b c) (proj1 (proj2 (proj2 Hdisj)))). }
                  assert (Hbd : Nat.eqb b d = false). { exact (proj2 (Nat.eqb_neq b d) (proj2 (proj2 (proj2 Hdisj)))). }
                  rewrite Hbc. simpl. rewrite Hbd. simpl. reflexivity. }
                rewrite Hnone. simpl. reflexivity. } }
            rewrite He1_not_r2bound. cbn. reflexivity. }
          split. { exact Hfe. }
          exact (r1wb_not_r2wb e1 He1_r1). }
        { (* [e1 not r1-wb] *)
          destruct (is_wire_bound_pos A Ar c d r2 e1) eqn:He1_r2.
          { (* [e1 r2-wb]: the r2-segment continues; [r2seg (S n'') f' = f' :: r2seg n'' e1']. *)
            destruct (wire_partner_of A Ar c d r2 e1) as [e1'|] eqn:Hwp_e1.
            { (* [e1' = r2-partner of e1] *)
              assert (Hseg : r2seg (S n'') f' = f' :: r2seg n'' e1').
              { cbn. rewrite Hfe. cbn. rewrite He1_r2. cbn. rewrite Hwp_e1. cbn. reflexivity. }
              assert (He1'_r2wb : is_wire_bound_pos A Ar c d r2 e1' = true).
              { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 e1 e1' He1_r2 Hwp_e1). }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f')
                           = filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n'' e1')).
              { assert (Hcw : comb_walk (S n'') f' = f' :: comb_walk n'' e1').
                { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite He1_r2. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead.
              pose proof (IH e1' He1'_r2wb h0 tl0 Hhead) as HIH.
              destruct HIH as [t2 [f0 [Htc2 [Hlast2 [Hstep2 [Hfe2 Hnb2]]]]]].
              exists t2, f0.
              split.
              { (* [TC2 f' (f' :: r2seg n'' e1')] by [r2seg_tc_cons]. *)
                rewrite Hseg.
                assert (Hstep : t_step A Ar N c d r2 aa2 ab2 f' = Some e1').
                { simpl. unfold t_step. rewrite Hfe. cbn.
                  assert (He1_r2bound : is_bound_port aa2 ab2 c d e1 = true).
                  { exact (wire_bound_implies_bound A Ar c d r2 e1 He1_r2). }
                  rewrite He1_r2bound. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                exact (r2seg_tc_cons aa2 ab2 f' e1' (r2seg n'' e1') Hstep Htc2). }
              split.
              { (* [t_last (f' :: r2seg n'' e1') = Some t2] *)
                rewrite Hseg.
                (* [r2seg n'' e1'] is non-empty (it is a t_chain from [e1']). *)
                assert (Hne : r2seg n'' e1' <> nil).
                { intro H.
                  rewrite H in Htc2.
                  pose proof (t_chain_nonempty A Ar N c d r2 aa2 ab2 e1' nil Htc2) as Hnm.
                  apply Hnm. reflexivity. }
                assert (Hlast_cons : t_last (f' :: r2seg n'' e1') = t_last (r2seg n'' e1')).
                { exact (t_last_cons f' (r2seg n'' e1') Hne). }
                rewrite Hlast_cons. exact Hlast2. }
              split. { exact Hstep2. }
              split. { exact Hfe2. }
              exact Hnb2. }
            { (* [no r2 partner]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
              assert (Hcw : comb_walk (S n'') f' = f' :: nil).
              { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite He1_r2. cbn.
                rewrite Hwp_e1. cbn. reflexivity. }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f') = nil).
              { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } }
          { (* [e1 neither r1 nor r2 wb]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
            assert (Hcw : comb_walk (S n'') f' = f' :: nil).
            { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite He1_r2. cbn. reflexivity. }
            assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f') = nil).
            { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
            rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } } }
      { (* [far_endpoint N f' = None]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
        assert (Hcw : comb_walk (S n'') f' = f' :: nil).
        { cbn. rewrite Hfe. cbn. reflexivity. }
        assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f') = nil).
        { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
        rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } }
  Qed.
  (* If [bs] is [r1]-wire-bound and the walk [comb_walk n bs] is non-empty, then
     the head of the [r1]-wire-bound filter of that walk is [bs] itself: [bs] is
     the first element of the walk and it passes the filter. *)
  Local Lemma filter_comb_walk_head_is_start (n : nat) (bs : port_ref)
    (Hwb : is_wire_bound_pos A Ar a b r1 bs = true)
    (Hnl : comb_walk n bs <> nil) :
    exists h tl, filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n bs) = h :: tl
    /\ h = bs.
  Proof.
    generalize dependent bs.
    induction n as [|n' IH].
    { (* [n = 0]: [comb_walk 0 bs = nil], contradicting [Hnl]. *)
      intros bs Hwb Hnl.
      assert (Hnil : comb_walk 0 bs = nil). { cbn. reflexivity. }
      contradiction Hnl. }
    { (* [n = S n']: [comb_walk (S n') bs = bs :: rest]. *)
      intros bs Hwb Hnl.
      assert (Hdecomp : exists rest, comb_walk (S n') bs = bs :: rest).
      { cbn.
        destruct (far_endpoint A N bs) as [fe|].
        { destruct (is_wire_bound_pos A Ar a b r1 fe) eqn:Hfe_r1.
          { destruct (wire_partner_of A Ar a b r1 fe) as [fe'|].
            { exists (comb_walk n' fe'). reflexivity. }
            { exists nil. reflexivity. } }
          { destruct (is_wire_bound_pos A Ar c d r2 fe) eqn:Hfe_r2.
            { destruct (wire_partner_of A Ar c d r2 fe) as [fe'|].
              { exists (comb_walk n' fe'). reflexivity. }
              { exists nil. reflexivity. } }
            { exists nil. reflexivity. } } }
        { exists nil. reflexivity. } }
      destruct Hdecomp as [rest Hdecomp].
      assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n') bs)
                   = bs :: filter (fun x => is_wire_bound_pos A Ar a b r1 x) rest).
      { rewrite Hdecomp. cbn. rewrite Hwb. simpl. reflexivity. }
      exists bs, (filter (fun x => is_wire_bound_pos A Ar a b r1 x) rest).
      split.
      { rewrite Hfilter. reflexivity. }
      { reflexivity. } }
  Qed.

  (* If [e] is [r1]-boundary ([is_bound_port a b]), then [e] is not [r2]-boundary
     ([is_bound_port c d]): a port sits at a single agent, and [a]/[b] are
     distinct from [c]/[d]. Converse of [sc_bound_r2_not_r1wb]. *)
  Lemma sc_bound_r1_not_r2bound (e : port_ref)
      (Hbp : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true) :
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false.
  Proof.
    unfold is_bound_port.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i2|] eqn:Hbp2.
    { (* [e] r2-bound at position [i2]. *)
      unfold is_bound_port in Hbp.
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i1|] eqn:Hbp1.
      { pose proof (bound_pos_agent (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i1 Hbp1) as Hag1.
        pose proof (bound_pos_agent (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i2 Hbp2) as Hag2.
        destruct Hag1 as [Hfa|Hfb].
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc. }
          { exfalso. apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd. } }
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc. }
          { exfalso. apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. } } }
      { simpl in Hbp. discriminate Hbp. } }
    { (* [e] not r2-bound. *)
      reflexivity. }
  Qed.


  (* [comb_walk (S n) p] is always non-nil (it starts with [p]). *)
  Lemma comb_walk_S_nonnil (n : nat) (p : port_ref) :
    comb_walk (S n) p <> nil.
  Proof.
    intro H.
    simpl in H.
    destruct (far_endpoint A N p) as [f|] eqn:Hfe.
    { destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
      { destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
        { simpl in H. inversion H. }
        { simpl in H. inversion H. } }
      { destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
        { destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
          { simpl in H. inversion H. }
          { simpl in H. inversion H. } }
        { simpl in H. inversion H. } } }
    { simpl in H. inversion H. }
  Qed.

  (* A combined walk that is strictly shorter than its budget terminated early:
     its last port is a stopping point ([comb_next = None]). *)
  Local Lemma comb_walk_short_terminates (n : nat) (wst : port_ref) (l : list port_ref) :
    comb_walk n wst = l -> l <> nil -> length l < n ->
    exists bl pre, l = pre ++ bl :: nil /\ comb_next bl = None.
  Proof.
    intros Hwalk Hnl Hlen.
    generalize dependent Hlen.
    generalize dependent Hnl.
    generalize dependent Hwalk.
    generalize dependent l.
    generalize dependent wst.
    induction n as [|n' IHn']; intros wst l Hwalk Hnl Hlen.
    { (* [n = 0]: [length l < 0] is impossible. *)
      exfalso. lia. }
    { (* [n = S n'] *)
      simpl in Hwalk.
      destruct (far_endpoint A N wst) as [f|] eqn:Hfe.
      { (* [far_endpoint wst = Some f] *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { (* [f] r1 wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* [r1 partner fp]: [l = wst :: comb_walk n' fp] *)
            destruct l as [|x l'].
            { exfalso. apply Hnl. simpl in Hwalk. inversion Hwalk. }
            { injection Hwalk as Hpx Hrest. subst x.
              assert (Hlen' : length (comb_walk n' fp) < n').
              { simpl in Hlen. rewrite <- Hrest in Hlen. lia. }
              assert (Hnl' : comb_walk n' fp <> nil).
              { intro Hnil. rewrite Hnil in Hlen'. simpl in Hlen'.
                destruct n' as [|n''].
                { lia. }
                { exact (comb_walk_S_nonnil n'' fp Hnil). } }
              destruct (IHn' fp (comb_walk n' fp) eq_refl Hnl' Hlen') as [bl [pre Hconj]].
              destruct Hconj as [Hbl Hblstop].
              exists bl, (wst :: pre). split.
              { rewrite Hrest in Hbl. rewrite Hbl. simpl. reflexivity. }
              exact Hblstop. } }
          { (* [r1 partner absent]: [l = wst :: nil] *)
            destruct l as [|x l'].
            { exfalso. apply Hnl. simpl in Hwalk. inversion Hwalk. }
            { injection Hwalk as Hpx Hnil2. subst x.
              exists wst, nil. split.
              { simpl. rewrite Hnil2. reflexivity. }
              { unfold comb_next. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hwp1. simpl. reflexivity. } } } }
        { (* [f] not r1 wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* [f] r2 wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* [r2 partner fp]: [l = wst :: comb_walk n' fp] *)
              destruct l as [|x l'].
              { exfalso. apply Hnl. simpl in Hwalk. inversion Hwalk. }
              { injection Hwalk as Hpx Hrest. subst x.
                assert (Hlen' : length (comb_walk n' fp) < n').
                { simpl in Hlen. rewrite <- Hrest in Hlen. lia. }
                assert (Hnl' : comb_walk n' fp <> nil).
                { intro Hnil. rewrite Hnil in Hlen'. simpl in Hlen'.
                  destruct n' as [|n''].
                  { lia. }
                  { exact (comb_walk_S_nonnil n'' fp Hnil). } }
                destruct (IHn' fp (comb_walk n' fp) eq_refl Hnl' Hlen') as [bl [pre Hconj]].
                destruct Hconj as [Hbl Hblstop].
                exists bl, (wst :: pre). split.
                { rewrite Hrest in Hbl. rewrite Hbl. simpl. reflexivity. }
                exact Hblstop. } }
            { (* [r2 partner absent]: [l = wst :: nil] *)
              destruct l as [|x l'].
              { exfalso. apply Hnl. simpl in Hwalk. inversion Hwalk. }
              { injection Hwalk as Hpx Hnil2. subst x.
                exists wst, nil. split.
                { simpl. rewrite Hnil2. reflexivity. }
                { unfold comb_next. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl. rewrite Hwp2. simpl. reflexivity. } } } }
          { (* [f] not wire-bound: [l = wst :: nil] *)
            destruct l as [|x l'].
            { exfalso. apply Hnl. simpl in Hwalk. inversion Hwalk. }
            { injection Hwalk as Hpx Hnil2. subst x.
              exists wst, nil. split.
              { simpl. rewrite Hnil2. reflexivity. }
              { unfold comb_next. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl. reflexivity. } } } } }
      { (* [far_endpoint wst = None]: [l = wst :: nil] *)
        destruct l as [|x l'].
        { exfalso. apply Hnl. simpl in Hwalk. inversion Hwalk. }
        { injection Hwalk as Hpx Hnil2. subst x.
          exists wst, nil. split.
          { simpl. rewrite Hnil2. reflexivity. }
          { unfold comb_next. rewrite Hfe. simpl. reflexivity. } } } }
  Qed.

  (* Strengthened [r2seg_terminating]: the terminal far endpoint [f0] of the
     [r2]-segment [r2seg n' f'] is [r1]-wire-bound, and its [r1]-partner is
     [h0] (the first [r1]-wire-bound port of the combined walk [comb_walk n' f']).
     The r2-segment is the r2-prefix of the combined walk; since the combined
     walk reaches an r1-wb port and no r2-segment port is r1-wb, the walk must
     switch to r1 exactly at [f0]. *)
  Lemma r2seg_terminating_r1 (n' : nat) (f' : port_ref)
      (Hf'_r2wb : is_wire_bound_pos A Ar c d r2 f' = true)
      (h0 : port_ref) (tl0 : list port_ref)
      (Hhead : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n' f') = h0 :: tl0) :
    exists t2 f0,
      t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) f' (r2seg n' f')
      /\ t_last (r2seg n' f') = Some t2
      /\ t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) t2 = None
      /\ far_endpoint A N t2 = Some f0
      /\ is_wire_bound_pos A Ar a b r1 f0 = true
      /\ wire_partner_of A Ar a b r1 f0 = Some h0.
  Proof.
    set (aa2 := Ar (fst (ru_lhs r2))).
    set (ab2 := Ar (snd (ru_lhs r2))).
    set (TC2 := fun (b : port_ref) (l : list port_ref) =>
                 t_chain A Ar N c d r2 aa2 ab2 b l).
    set (ST2 := fun (b : port_ref) =>
                 t_step A Ar N c d r2 aa2 ab2 b).
    revert f' Hf'_r2wb h0 tl0 Hhead.
    induction n' as [|n'' IH].
    { (* [n' = 0]: [comb_walk 0 f' = nil], filter = nil, contradicts [h0 :: tl0]. *)
      intros f' Hf'_r2wb h0 tl0 Hhead.
      assert (Hnil : comb_walk 0 f' = nil). { cbn. reflexivity. }
      rewrite Hnil in Hhead. simpl in Hhead. discriminate Hhead. }
    { (* [n' = S n''] *)
      intros f' Hf'_r2wb h0 tl0 Hhead.
      assert (Hf'_not_r1wb : is_wire_bound_pos A Ar a b r1 f' = false).
      { pose proof (wire_bound_implies_bound A Ar c d r2 f' Hf'_r2wb) as Hf'_bound.
        exact (sc_bound_r2_not_r1wb f' Hf'_bound). }
      destruct (far_endpoint A N f') as [e1|] eqn:Hfe.
      { (* [far_endpoint N f' = Some e1] *)
        destruct (is_wire_bound_pos A Ar a b r1 e1) eqn:He1_r1.
        { (* [e1 r1-wb]: the r2-segment is just [f']; [t2 = f'], [f0 = e1]. *)
          assert (Hseg : r2seg (S n'') f' = f' :: nil).
          { cbn. rewrite Hfe. cbn. rewrite (r1wb_not_r2wb e1 He1_r1). cbn. reflexivity. }
          exists f', e1.
          split. { rewrite Hseg. exact (tc_base A Ar N c d r2 aa2 ab2 f'). }
          split. { rewrite Hseg. simpl. reflexivity. }
          split.
          { (* [t_step N c d r2 f' = None]: [e1] is r1-wb, hence not r2-bound. *)
            change (t_step A Ar N c d r2 aa2 ab2 f' = None).
            unfold t_step. rewrite Hfe. cbn.
            assert (He1_not_r2bound : is_bound_port aa2 ab2 c d e1 = false).
            { assert (He1_r1bound : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e1 = true).
              { exact (wire_bound_implies_bound A Ar a b r1 e1 He1_r1). }
              exact (sc_bound_r1_not_r2bound e1 He1_r1bound). }
            rewrite He1_not_r2bound. cbn. reflexivity. }
          split. { exact Hfe. }
          split. { exact He1_r1. }
          (* [wire_partner_of a b r1 e1 = Some h0]. *)
          { (* [comb_walk (S n'') f' = f' :: comb_walk n'' e1'] where [e1' = r1-partner of e1]. *)
            destruct (wire_partner_of A Ar a b r1 e1) as [e1'|] eqn:Hwp_e1.
            { assert (Hcw : comb_walk (S n'') f' = f' :: comb_walk n'' e1').
              { rewrite (comb_walk_step n'' f').
                assert (Hnext : comb_next f' = Some e1').
                { unfold comb_next. rewrite Hfe. cbn.
                  rewrite He1_r1. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                rewrite Hnext. cbn. reflexivity. }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f')
                           = filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n'' e1')).
              { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead.
              assert (He1'_r1wb : is_wire_bound_pos A Ar a b r1 e1' = true).
              { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 e1 e1' He1_r1 Hwp_e1). }
              assert (Hwalk_nonnil : comb_walk n'' e1' <> nil).
              { intro Hnil. rewrite Hnil in Hhead. simpl in Hhead. discriminate Hhead. }
              pose proof (filter_comb_walk_head_is_start n'' e1' He1'_r1wb Hwalk_nonnil) as Hhead2.
              destruct Hhead2 as [h Hhead2c].
              destruct Hhead2c as [tl Hconj].
              destruct Hconj as [Hh_eq Hh_bs].
              rewrite Hh_eq in Hhead.
              injection Hhead as Hh_h0 Hh_tl.
              rewrite Hh_bs in Hh_h0.
              rewrite Hh_h0. reflexivity. }
            { (* [no r1 partner]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
              assert (Hcw : comb_walk (S n'') f' = f' :: nil).
              { rewrite (comb_walk_step n'' f').
                assert (Hnext : comb_next f' = None).
                { unfold comb_next. rewrite Hfe. cbn.
                  rewrite He1_r1. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                rewrite Hnext. cbn. reflexivity. }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f') = nil).
              { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } } }
        { (* [e1 not r1-wb] *)
          destruct (is_wire_bound_pos A Ar c d r2 e1) eqn:He1_r2.
          { (* [e1 r2-wb]: the r2-segment continues; [r2seg (S n'') f' = f' :: r2seg n'' e1']. *)
            destruct (wire_partner_of A Ar c d r2 e1) as [e1'|] eqn:Hwp_e1.
            { (* [e1' = r2-partner of e1] *)
              assert (Hseg : r2seg (S n'') f' = f' :: r2seg n'' e1').
              { cbn. rewrite Hfe. cbn. rewrite He1_r2. cbn. rewrite Hwp_e1. cbn. reflexivity. }
              assert (He1'_r2wb : is_wire_bound_pos A Ar c d r2 e1' = true).
              { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 e1 e1' He1_r2 Hwp_e1). }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f')
                           = filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n'' e1')).
              { assert (Hcw : comb_walk (S n'') f' = f' :: comb_walk n'' e1').
                { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite He1_r2. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead.
              pose proof (IH e1' He1'_r2wb h0 tl0 Hhead) as HIH.
              destruct HIH as [t2 [f0 [Htc2 [Hlast2 [Hstep2 [Hfe2 [Hf0_r1wb Hf0_partner]]]]]]].
              exists t2, f0.
              split.
              { (* [TC2 f' (f' :: r2seg n'' e1')] by [r2seg_tc_cons]. *)
                rewrite Hseg.
                assert (Hstep : t_step A Ar N c d r2 aa2 ab2 f' = Some e1').
                { simpl. unfold t_step. rewrite Hfe. cbn.
                  assert (He1_r2bound : is_bound_port aa2 ab2 c d e1 = true).
                  { exact (wire_bound_implies_bound A Ar c d r2 e1 He1_r2). }
                  rewrite He1_r2bound. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                exact (r2seg_tc_cons aa2 ab2 f' e1' (r2seg n'' e1') Hstep Htc2). }
              split.
              { (* [t_last (f' :: r2seg n'' e1') = Some t2] *)
                rewrite Hseg.
                assert (Hne : r2seg n'' e1' <> nil).
                { intro H.
                  rewrite H in Htc2.
                  pose proof (t_chain_nonempty A Ar N c d r2 aa2 ab2 e1' nil Htc2) as Hnm.
                  apply Hnm. reflexivity. }
                assert (Hlast_cons : t_last (f' :: r2seg n'' e1') = t_last (r2seg n'' e1')).
                { exact (t_last_cons f' (r2seg n'' e1') Hne). }
                rewrite Hlast_cons. exact Hlast2. }
              split. { exact Hstep2. }
              split. { exact Hfe2. }
              split. { exact Hf0_r1wb. }
              exact Hf0_partner. }
            { (* [no r2 partner]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
              assert (Hcw : comb_walk (S n'') f' = f' :: nil).
              { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite He1_r2. cbn.
                rewrite Hwp_e1. cbn. reflexivity. }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f') = nil).
              { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } }
          { (* [e1 neither r1 nor r2 wb]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
            assert (Hcw : comb_walk (S n'') f' = f' :: nil).
            { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite He1_r2. cbn. reflexivity. }
            assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f') = nil).
            { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
            rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } } }
      { (* [far_endpoint N f' = None]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
        assert (Hcw : comb_walk (S n'') f' = f' :: nil).
        { cbn. rewrite Hfe. cbn. reflexivity. }
        assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk (S n'') f') = nil).
        { rewrite Hcw. cbn. rewrite Hf'_not_r1wb. simpl. reflexivity. }
        rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } }
  Qed.

End CommutationResolve.

Section CommutationAssemble.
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

  (* Abbreviations restoring the short names of declarations
     discharged from earlier Sections (same context, in order). *)
  Local Abbreviation Ha := (Ha A Ar N a b Hap_ab).
  Local Abbreviation Hb := (Hb A Ar N a b Hap_ab).
  Local Abbreviation Hc := (Hc A Ar N c d Hap_cd).
  Local Abbreviation Hd := (Hd A Ar N c d Hap_cd).
  Local Abbreviation Hlink_ab := (Hlink_ab A Ar N a b Hap_ab).
  Local Abbreviation Hlink_cd := (Hlink_cd A Ar N c d Hap_cd).
  Local Abbreviation Hca := (Hca a b c d Hdisj).
  Local Abbreviation Hcb := (Hcb a b c d Hdisj).
  Local Abbreviation Hda := (Hda a b c d Hdisj).
  Local Abbreviation Hdb := (Hdb a b c d Hdisj).
  Local Abbreviation Hac := (Hac a b c d Hdisj).
  Local Abbreviation Had := (Had a b c d Hdisj).
  Local Abbreviation Hbc := (Hbc a b c d Hdisj).
  Local Abbreviation Hbd := (Hbd a b c d Hdisj).
  Local Abbreviation Hab := (Hab A Ar N a b Hap_ab).
  Local Abbreviation Hba := (Hba A Ar N a b Hap_ab).
  Local Abbreviation Hcd := (Hcd A Ar N c d Hap_cd).
  Local Abbreviation Hdc := (Hdc A Ar N c d Hap_cd).
  Local Abbreviation sc_N1 := (sc_N1 A Ar N a b r1).
  Local Abbreviation sc_N2 := (sc_N2 A Ar N c d r2).
  Local Abbreviation sc_N12 := (sc_N12 A Ar N a b c d r1 r2).
  Local Abbreviation sc_N21 := (sc_N21 A Ar N a b c d r1 r2).
  Local Abbreviation sc_M := (sc_M A N).
  Local Abbreviation sc_M1 := (sc_M1 A Ar N a b r1).
  Local Abbreviation sc_M2 := (sc_M2 A Ar N c d r2).
  Local Abbreviation sc_rem2 := (sc_rem2 A).
  Local Abbreviation sc_C := (sc_C A N a b c d).
  Local Abbreviation sc_F1 := (sc_F1 A N r1).
  Local Abbreviation sc_F2 := (sc_F2 A N r2).
  Local Abbreviation sc_F1p := (sc_F1p A Ar N c d r1 r2).
  Local Abbreviation sc_F2p := (sc_F2p A Ar N a b r1 r2).
  Local Abbreviation cm_id := (cm_id A Ar N a b c d r1 r2).
  Local Abbreviation cm_r1 := (cm_r1 A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation cm_r2 := (cm_r2 A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation shift_r1 := (shift_r1 A Ar N a b c d r2 Hdisj).
  Local Abbreviation shift_r2 := (shift_r2 A Ar N a b c d r1 Hdisj).
  Local Abbreviation sc_agents_N1 := (sc_agents_N1 A Ar N a b r1).
  Local Abbreviation sc_agents_N2 := (sc_agents_N2 A Ar N c d r2).
  Local Abbreviation nat_le_min := (nat_le_min a b c d Hdisj).
  Local Abbreviation sc_M1_ge_fresh1 := (sc_M1_ge_fresh1 A Ar N a b r1).
  Local Abbreviation sc_ni_agents := (sc_ni_agents A Ar N a b c d r1 r2 Hap_ab Hap_cd Hdisj).
  Local Abbreviation ids_C := (ids_C A N a b c d).
  Local Abbreviation ids_F1 := (ids_F1 A N r1).
  Local Abbreviation ids_F2p := (ids_F2p A Ar N a b r1 r2).
  Local Abbreviation ids_N12 := (ids_N12 A Ar N a b c d r1 r2).
  Local Abbreviation ids_N12_eq := (ids_N12_eq A Ar N a b c d r1 r2 Hap_cd).
  Local Abbreviation sc_ni_inj := (sc_ni_inj A Ar N a b c d r1 r2 Hap_cd Hdisj).
  Local Abbreviation cm_pair_link := (cm_pair_link A Ar N a b c d r1 r2).
  Local Abbreviation canon_rename := (canon_rename A Ar N a b c d r1 r2).
  Local Abbreviation rw1 := (rw1 A Ar N a b r1).
  Local Abbreviation rw2' := (rw2' A Ar N c d r2).
  Local Abbreviation rw2 := (rw2 A Ar N a b c d r1 r2).
  Local Abbreviation rw1' := (rw1' A Ar N a b c d r1 r2).
  Local Abbreviation wl1 := (wl1 A Ar N a b r1).
  Local Abbreviation wl2 := (wl2 A Ar N c d r2).
  Local Abbreviation wl1p := (wl1p A Ar N a b c d r1 r2).
  Local Abbreviation wl2p := (wl2p A Ar N a b c d r1 r2).
  Local Abbreviation Lk1 := (Lk1 A Ar N a b r1).
  Local Abbreviation Lk2 := (Lk2 A Ar N c d r2).
  Local Abbreviation Lk12 := (Lk12 A Ar N a b c d r1 r2).
  Local Abbreviation crw1 := (crw1 A Ar N a b r1).
  Local Abbreviation crw2' := (crw2' A Ar N c d r2).
  Local Abbreviation crw2 := (crw2 A Ar N a b c d r1 r2).
  Local Abbreviation crw1' := (crw1' A Ar N a b c d r1 r2).
  Local Abbreviation cfl1 := (cfl1 A N r1).
  Local Abbreviation cfl2 := (cfl2 A N r2).
  Local Abbreviation cfl1p := (cfl1p A Ar N c d r1 r2).
  Local Abbreviation cfl2p := (cfl2p A Ar N a b r1 r2).
  Local Abbreviation cwl1s := (cwl1s A Ar N a b c d r1 r2).
  Local Abbreviation cwl2s := (cwl2s A Ar N a b c d r1 r2).
  Local Abbreviation comb_resolve := (comb_resolve A Ar N a b c d r1 r2).
  Local Abbreviation sc_bb1 := (sc_bb1 A Ar r1).
  Local Abbreviation sc_bb2 := (sc_bb2 A Ar r2).
  Local Abbreviation sc_cb := (sc_cb A Ar r1 r2).
  Local Abbreviation comb_walk := (comb_walk A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_reaches_last := (comb_walk_reaches_last A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_head := (comb_walk_head A Ar N a b c d r1 r2).
  Local Abbreviation comb_resolve_from_walk := (comb_resolve_from_walk A Ar N a b c d r1 r2).
  Local Abbreviation fresh_id_gt_scM := (fresh_id_gt_scM A N a b c d Hdisj).
  Local Abbreviation abcd_le_scM := (abcd_le_scM A N).
  Local Abbreviation rewire_endpoint_fixed := (rewire_endpoint_fixed A Ar N).
  Local Abbreviation mm_cd_endpoints := (mm_cd_endpoints A Ar N c d Hap_cd).
  Local Abbreviation mm_ab_endpoints := (mm_ab_endpoints A Ar N a b Hap_ab).
  Local Abbreviation map_ptw_link := (map_ptw_link).
  Local Abbreviation sc_links_N1 := (sc_links_N1 A Ar N a b r1).
  Local Abbreviation sc_links_N2 := (sc_links_N2 A Ar N c d r2).
  Local Abbreviation sc_links_N12 := (sc_links_N12 A Ar N a b c d r1 r2 Hap_cd Hdisj).
  Local Abbreviation sc_links_N21 := (sc_links_N21 A Ar N a b c d r1 r2 Hap_ab Hdisj).
  Local Abbreviation cm_fresh1 := (cm_fresh1 A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation cm_fresh2p := (cm_fresh2p A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation rw1e := (rw1e A Ar N a b r1).
  Local Abbreviation rw2e := (rw2e A Ar N a b c d r1 r2).
  Local Abbreviation rw1'e := (rw1'e A Ar N a b c d r1 r2).
  Local Abbreviation rw2'e := (rw2'e A Ar N c d r2).
  Local Abbreviation rewire_endpoint_fixed_net := (rewire_endpoint_fixed_net A Ar).
  Local Abbreviation surv_scN1 := (surv_scN1 A Ar N a b r1).
  Local Abbreviation crux_conn_handoff := (crux_conn_handoff A Ar).
  Local Abbreviation sc_crux := (sc_crux A Ar N a b c d r1 r2 Hwf Hap_ab Hap_cd Hdisj Hr1 Hr2 Hc1 Hc2 Hol1 Hol2 Hol3 Hol4).
  Local Abbreviation r2res := (r2res A Ar N c d r2).
  Local Abbreviation r2_jump := (r2_jump A Ar N c d r2).
  Local Abbreviation r1res := (r1res A Ar N a b r1).
  Local Abbreviation r1_jump := (r1_jump A Ar N a b r1).
  Local Abbreviation sc_p_not_in_cfl1 := (sc_p_not_in_cfl1 A N r1).
  Local Abbreviation rewire_endpoint_char := (rewire_endpoint_char A Ar).
  Local Abbreviation rw2'e_inj := (rw2'e_inj A Ar N c d r2).
  Local Abbreviation rw1e_inj := (rw1e_inj A Ar N a b r1).
  Local Abbreviation far_endpoint_in_None_when_no_link := (far_endpoint_in_None_when_no_link A).
  Local Abbreviation far_endpoint_in_Some_of_unique := (far_endpoint_in_Some_of_unique A).
  Local Abbreviation sc_p_no_link_when_none_r1 := (sc_p_no_link_when_none_r1 A Ar N a b c d r1 Hdisj).
  Local Abbreviation is_wire_bound_pos_cd := (is_wire_bound_pos_cd A Ar c d r2).
  Local Abbreviation is_wire_bound_pos_ab := (is_wire_bound_pos_ab A Ar a b r1).
  Local Abbreviation sc_p_not_wire_bound_r1 := (sc_p_not_wire_bound_r1 A Ar a b r1).
  Local Abbreviation none_neq_some := (none_neq_some).
  Local Abbreviation r2_partner_resolves := (r2_partner_resolves A Ar N Hwf).
  Local Abbreviation sc_far_endpoint := (sc_far_endpoint A Ar N a b c d r2 Hwf Hap_cd Hdisj Hr2 Hc2 Hol3 Hol4).
  Local Abbreviation sc_f_not_r1wb := (sc_f_not_r1wb A Ar a b c d r1 r2 Hdisj).
  Local Abbreviation fresh_port_not_r1bound := (fresh_port_not_r1bound A Ar N a b r1 Hol1 Hol2).
  Local Abbreviation rw2e_r1bound_fixed := (rw2e_r1bound_fixed A Ar N a b c d r1 r2 Hap_cd Hdisj Hol1 Hol2).
  Local Abbreviation fresh_port_not_r2bound := (fresh_port_not_r2bound A Ar N c d r2 Hol3 Hol4).
  Local Abbreviation rw1e_r2bound_fixed := (rw1e_r2bound_fixed A Ar N a b c d r1 r2 Hap_ab Hdisj Hol3 Hol4).
  Local Abbreviation r1bound_ab_port := (r1bound_ab_port A Ar a b r1).
  Local Abbreviation r2bound_cd_port := (r2bound_cd_port A Ar c d r2).
  Local Abbreviation bound_pos_agent := (bound_pos_agent).
  Local Abbreviation comb_resolve_result_in_N := (comb_resolve_result_in_N A Ar N a b c d r1 r2 Hwf Hap_ab Hap_cd Hc1 Hc2).
  Local Abbreviation sc_bound_r2_not_r1wb := (sc_bound_r2_not_r1wb A Ar a b c d r1 r2 Hdisj).
  Local Abbreviation comb_resolve_r2chain_step := (comb_resolve_r2chain_step A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation comb_resolve_r2chain_stop := (comb_resolve_r2chain_stop A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation comb_resolve_r1chain_step := (comb_resolve_r1chain_step A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation comb_resolve_r1chain_stop := (comb_resolve_r1chain_stop A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation comb_next := (comb_next A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_step := (comb_walk_step A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_step_Some := (comb_walk_step_Some A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_step_None := (comb_walk_step_None A Ar N a b c d r1 r2).
  Local Abbreviation app_cons_ne_nil := (app_cons_ne_nil).
  Local Abbreviation comb_walk_suffix := (comb_walk_suffix A Ar N a b c d r1 r2).
  Local Abbreviation comb_walk_prefix_of_terminated := (comb_walk_prefix_of_terminated A Ar N a b c d r1 r2 Hdisj).
  Local Abbreviation comb_walk_wb_ports := (comb_walk_wb_ports A Ar N a b c d r1 r2 Hap_ab Hap_cd Hc1 Hc2).
  Local Abbreviation r2seg := (r2seg A Ar N c d r2).
  Local Abbreviation r1wb_not_r2wb := (r1wb_not_r2wb A Ar a b c d r1 r2 Hdisj).
  Local Abbreviation sc_bound_r1_not_r2bound := (sc_bound_r1_not_r2bound A Ar a b c d r1 r2 Hdisj).
  Local Abbreviation comb_walk_S_nonnil := (comb_walk_S_nonnil A Ar N a b c d r1 r2).
  Local Abbreviation r2seg_terminating_r1 := (r2seg_terminating_r1 A Ar N a b c d r1 r2 Hap_ab Hap_cd Hdisj Hc1 Hc2).

  (**************************************************************************)
  (* CLUSTER 5/5 — ASSEMBLE: the [canon_*] link-block lemmas, the
     wire-link permutation ([sc_wl_block], discharged in #94 S3), and the final
     [ni_links] assembly + the [step_commuting] witness. Uses all earlier
     clusters. This is the concrete discharge of [NetSig.step_commuting]. *)
  (**************************************************************************)

  (* [canon_rename] commutes with [mk_link]: renaming both endpoints and
     re-canonicalizing is the same as canonicalizing the renamed endpoints. *)
  Local Lemma canon_rename_mk_link (e1 e2 : port_ref) :
    canon_rename (mk_link e1 e2)
      = mk_link (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1)
                (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2).
  Proof.
    unfold canon_rename, cm_pair_link.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - assert (Hml : mk_link e1 e2 = (e1, e2)).
      { unfold mk_link. rewrite Hleb. simpl. reflexivity. }
      rewrite Hml.
      simpl.
      reflexivity.
    - assert (Hml : mk_link e1 e2 = (e2, e1)).
      { unfold mk_link. rewrite Hleb. simpl. reflexivity. }
      rewrite Hml.
      simpl.
      rewrite (mk_link_comm (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2)
                            (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1)).
      reflexivity.
  Qed.

  (* The kept-links block: a kept link, rewired by [r1] then [r2] and renamed
     (canonicalized), equals the same kept link rewired by [r2] then [r1]. This
     is [sc_crux] plus the [mk_link]-commutation of [canon_rename]. *)
  Local Lemma canon_kept (l : port_ref * port_ref) (Hl : In l Lk12) :
    canon_rename (crw2 (rw1 l)) = crw1' (rw2' l).
  Proof.
    unfold crw2, crw1'.
    set (e1 := fst (rw2 (rw1 l))).
    set (e2 := snd (rw2 (rw1 l))).
    change (canon_rename (mk_link e1 e2) = mk_link (fst (rw1' (rw2' l))) (snd (rw1' (rw2' l)))).
    rewrite (canon_rename_mk_link e1 e2).
    assert (H1 : (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1) = fst (cm_pair_link (rw2 (rw1 l)))).
    { unfold cm_pair_link, e1. simpl. reflexivity. }
    assert (H2 : (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2) = snd (cm_pair_link (rw2 (rw1 l)))).
    { unfold cm_pair_link, e2. simpl. reflexivity. }
    rewrite H1, H2.
    assert (Hcrux : cm_pair_link (rw2 (rw1 l)) = rw1' (rw2' l)).
    { exact (sc_crux l Hl). }
    rewrite Hcrux.
    reflexivity.
  Qed.

  (* The [r1] fresh-links block: [canon_rename] carries the [r1] fresh links
     (freshened rel. [N]) to the [r1] fresh links freshened rel. [sc_N2]. This
     is [map_cm_fl1] lifted through [mk_link]. *)
  Local Lemma canon_cfl1 : map canon_rename cfl1 = cfl1p.
  Proof.
    unfold cfl1, cfl1p.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    set (e1 := freshen_pr A N (x, u)).
    set (e2 := freshen_pr A N (y, v)).
    change (canon_rename (mk_link e1 e2)
           = mk_link (freshen_pr A sc_N2 (x, u)) (freshen_pr A sc_N2 (y, v))).
    rewrite (canon_rename_mk_link e1 e2).
    assert (H1 : comm_map sc_M sc_M1 sc_M2 (fst e1) = fst (freshen_pr A sc_N2 (x, u))).
    { unfold e1, freshen_pr.
      simpl.
      assert (Hx : In x (map fst (nt_agents (ru_rhs r1)))).
      { apply (proj1 (has_agent_In A (ru_rhs r1) x)).
        exact (proj1 (wf_links Hr1 x y u v Hl)). }
      exact (cm_fresh1 x Hx). }
    assert (H2 : comm_map sc_M sc_M1 sc_M2 (fst e2) = fst (freshen_pr A sc_N2 (y, v))).
    { unfold e2, freshen_pr.
      simpl.
      assert (Hy : In y (map fst (nt_agents (ru_rhs r1)))).
      { apply (proj1 (has_agent_In A (ru_rhs r1) y)).
        exact (proj1 (proj2 (wf_links Hr1 x y u v Hl))). }
      exact (cm_fresh1 y Hy). }
    rewrite H1, H2.
    unfold e1, e2, freshen_pr.
    simpl.
    reflexivity.
  Qed.

  (* The [r2] fresh-links block: [canon_rename] carries the [r2] fresh links
     (freshened rel. [sc_N1]) back to the [r2] fresh links freshened rel. [N].
     This is [map_cm_fl2p] lifted through [mk_link]. *)
  Local Lemma canon_cfl2p : map canon_rename cfl2p = cfl2.
  Proof.
    unfold cfl2p, cfl2.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    set (e1 := freshen_pr A sc_N1 (x, u)).
    set (e2 := freshen_pr A sc_N1 (y, v)).
    change (canon_rename (mk_link e1 e2)
           = mk_link (freshen_pr A N (x, u)) (freshen_pr A N (y, v))).
    rewrite (canon_rename_mk_link e1 e2).
    assert (H1 : comm_map sc_M sc_M1 sc_M2 (fst e1) = fst (freshen_pr A N (x, u))).
    { unfold e1, freshen_pr.
      simpl.
      exact (cm_fresh2p x). }
    assert (H2 : comm_map sc_M sc_M1 sc_M2 (fst e2) = fst (freshen_pr A N (y, v))).
    { unfold e2, freshen_pr.
      simpl.
      exact (cm_fresh2p y). }
    rewrite H1, H2.
    unfold e1, e2, freshen_pr.
    simpl.
    reflexivity.
  Qed.

  (* --- Well-formedness of the single splices --- *)

  (* [sc_N1] (= splice [r1] over [N]) is well-formed. *)
  Local Lemma sc_wf1 : well_formed A Ar sc_N1.
  Proof.
    unfold sc_N1.
    apply (raw_splice_wf A Ar N a b r1 (fst (ru_lhs r1)) (snd (ru_lhs r1))).
    - exact Hol1.
    - exact Hol2.
    - destruct (ru_lhs r1) as [α β]; reflexivity.
    - exact Hwf.
    - exact Hap_ab.
    - exact Hr1.
    - exact Hc1.
  Qed.

  (* Mirror of [sc_far_endpoint] for the [sc_N1] side: the far endpoint of a
     port [p] (outside [a b]) in [sc_N1], expressed in terms of its far endpoint
     in [N] and the [r1] wire jump. (Generated by mirroring [sc_far_endpoint];
     swap sc_N2->sc_N1, c d r2->a b r1, r2_jump->r1_jump, rw2'e->rw1e,
     crw2'->crw1, rw2'->rw1, wl2->wl1, sc_wf2->sc_wf1, sc_links_N2->sc_links_N1,
     sc_p_not_wire_bound->sc_p_not_wire_bound_r1, is_wire_bound_pos_cd->is_wire_bound_pos_ab,
     sc_p_no_link_when_none->sc_p_no_link_when_none_r1,
     Hap_cd->Hap_ab, Hc2->Hc1, Hcd->Hab.) *)
  Local Lemma sc_far_endpoint_sym (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpa : fst p <> a) (Hpb : fst p <> b) :
    far_endpoint A sc_N1 p
      = match far_endpoint A N p with
        | None => None
        | Some f => if is_wire_bound_pos A Ar a b r1 f then r1_jump f else Some (rw1e f)
        end.
  Proof.
    destruct (far_endpoint A N p) as [f|] eqn:Hfp.
    { (* Some f *)
      destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb.
      { (* f wire-bound: r1_jump f *)
        (* [f]'s far endpoint in [N] is [p] (symmetry), and [p] is not a
           bound port, so [r1res f = Some p] when [sc_bb1 > 0]. The
           materialized wire link joins [r1res f] and [r1_jump f]. *)
        assert (Hff : far_endpoint A N f = Some p).
        { apply (far_endpoint_sym A Ar N Hwf p f). exact Hfp. }
        assert (Hnb : is_bound_port (Ar (fst (ru_lhs r1)))
                             (Ar (snd (ru_lhs r1))) a b p = false).
        { unfold is_bound_port, bound_pos_of.
          destruct p as [px pp].
          destruct (Nat.eqb px a) eqn:Hxc.
          { exfalso. apply (proj1 (Nat.eqb_eq px a)) in Hxc.
            apply Hpa. exact Hxc. }
          destruct (Nat.eqb px b) eqn:Hxd.
          { exfalso. apply (proj1 (Nat.eqb_eq px b)) in Hxd.
            apply Hpb. exact Hxd. }
          simpl. reflexivity. }
        destruct (r1_jump f) as [t|] eqn:Hjump.
        { (* Some t: p's unique link in sc_N1 joins p and t *)
          destruct (r1res f) as [p'|] eqn:Hr2resf.
          { (* r1res f = Some p': show p' = p *)
            assert (Hpp : p' = p).
            { unfold r1res in Hr2resf.
              destruct sc_bb1 as [|nbb].
              { (* sc_bb1 = 0: r1res f = None, contradiction *)
                unfold resolve_wire_endpoint_ho in Hr2resf.
                simpl in Hr2resf.
                change (None = Some p') in Hr2resf.
                inversion Hr2resf. }
              { (* sc_bb1 = S nbb *)
                unfold resolve_wire_endpoint_ho in Hr2resf.
                simpl in Hr2resf.
                rewrite Hff in Hr2resf.
                rewrite Hnb in Hr2resf.
                simpl in Hr2resf.
                change (Some p = Some p') in Hr2resf.
                inversion Hr2resf. subst p'. reflexivity. } }
            subst p'.
            (* [l0] is the link of [N] joining [p] and [f]; it is dropped
               from [Lk1] because [f] is wire-bound *)
            apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
              as [l0 [Hl0N [Hl0p Hl0f]]].
            (* [f] is wire-bound and [l0] is incident to [f], so [l0] is
               dropped from [Lk1]. *)
            assert (Hliwb : link_incident_wire_bound A Ar a b r1 l0 = true).
            { change (is_wire_bound_pos A Ar a b r1 (fst l0) ||
                      is_wire_bound_pos A Ar a b r1 (snd l0) = true).
              destruct Hl0f as [Hl0f|Hl0f].
              { now (rewrite Hl0f; rewrite Hwb; simpl; reflexivity). }
              { now (rewrite Hl0f; rewrite Hwb;
                    rewrite (orb_true_r (is_wire_bound_pos A Ar a b r1
                                          (fst l0)));
                    reflexivity). } }
            assert (Hl0drop : ~ In l0 Lk1).
            { intro H.
              apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link a b l')
                     && negb (link_incident_wire_bound A Ar a b r1 l'))
                     l0 (nt_links N))) in H.
              destruct H as [_ Hfilt].
              rewrite Hliwb in Hfilt.
              now lia. }
            (* [p] is not an end of any fresh link of [sc_N1] *)
            assert (Hpnfresh : forall l, In l cfl1 -> ~ link_end l p).
            { intros l Hl Hle.
              exact (sc_p_not_in_cfl1 p Hp l Hl Hle). }
            (* [a <> b] (from the active pair) *)
            assert (Hab : a <> b).
            { unfold is_active_pair in Hap_ab.
              destruct Hap_ab as [Hab _]. exact Hab. }
            (* [rw1e] reflects into [p]: if [rw1e e = p] then [e = p]
               ([p] is not a freshened port) *)
            assert (Hrwe_p : forall e, rw1e e = p -> e = p).
            { intros e He.
              unfold rw1e in He.
              pose proof (rewire_endpoint_cases A Ar N a b r1 Hab e) as Hrc.
              destruct Hrc as [Heq|Hfr].
              { rewrite Heq in He. exact He. }
              { destruct Hfr as [pr Hfr].
                rewrite Hfr in He.
                destruct p as [py pq].
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pr py pq).
                { exact He. }
                { exact Hp. } } }
            (* [p] is not an end of any kept link of [sc_N1] *)
            assert (Hpnkept : forall l, In l (map crw1 Lk1) -> ~ link_end l p).
            { intros l Hl Hle.
              apply (proj1 (in_map_iff crw1 Lk1 l)) in Hl
                as [l0' [Hl0'l Hl0N']].
              assert (Hl0'p : link_end l0' p).
              { unfold crw1, rw1, rewire_link in Hl0'l.
                subst l.
                apply (proj1 (link_end_mk_link
                       (rewire_endpoint A Ar N a b r1 (fst l0'),
                        rewire_endpoint A Ar N a b r1 (snd l0')) p)) in Hle.
                destruct Hle as [Hle|Hle].
                { assert (Hf : fst l0' = p).
                  { apply (Hrwe_p (fst l0')). exact Hle. }
                  now (left; exact Hf). }
                { assert (Hs : snd l0' = p).
                  { apply (Hrwe_p (snd l0')). exact Hle. }
                  now (right; exact Hs). } }
              assert (Hl0'N : In l0' (nt_links N)).
              { apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link a b l')
                     && negb (link_incident_wire_bound A Ar a b r1 l'))
                     l0' (nt_links N))) in Hl0N'.
                exact (proj1 Hl0N'). }
              assert (Hneq : l0 <> l0').
              { intro Heq.
                apply Hl0drop.
                rewrite <- Heq in Hl0N'.
                exact Hl0N'. }
              exfalso.
              apply (wf_ports Hwf p l0 l0' Hl0N Hl0'N Hneq).
              split.
              { exact Hl0p. }
              { exact Hl0'p. } }
            (* Extract the wire connection [c0] containing [f] at position [i] *)
            unfold is_wire_bound_pos in Hwb.
            destruct (bound_pos_of (Ar (fst (ru_lhs r1)))
                                   (Ar (snd (ru_lhs r1))) a b f)
              as [i|] eqn:Hbp.
            { destruct (conn_of_bound A (ru_conn r1) i) as [c0|] eqn:Hcob.
              { change (is_wire_conn A c0 = true) in Hwb.
                (* [f'] is [f]'s wire partner; [r1res f' = Some t] *)
                unfold r1_jump in Hjump.
                destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp.
                { unfold r1res in Hjump.
                  (* [c0] is in [ru_conn r1] *)
                  assert (Hc0in : In c0 (ru_conn r1)).
                  { unfold conn_of_bound in Hcob.
                    apply (proj1 (find_some _ _ Hcob)). }
                  (* The wire positions of [c0] *)
                  destruct (wire_positions A c0) as [[wj wk]|] eqn:Hwpc.
                  { (* Some (wj, wk): case-split on which position is [f]'s *)
                    destruct (Nat.eqb wj i) eqn:Hwji.
                    { (* wj = i: [f] at [wj], [f'] at [wk] *)
                      (* [f = bound_port_of_pos ... wj] *)
                      assert (Hfwj : f = bound_port_of_pos
                                         (Ar (fst (ru_lhs r1)))
                                         (Ar (snd (ru_lhs r1))) a b wj).
                      { apply (bound_pos_of_Some_inv
                             (Ar (fst (ru_lhs r1)))
                             (Ar (snd (ru_lhs r1))) a b Hab f wj).
                        { set (Hi := bound_pos_of_Some_range
                                       (Ar (fst (ru_lhs r1)))
                                       (Ar (snd (ru_lhs r1))) a b f i Hbp).
                          now (rewrite <- (proj1 (Nat.eqb_eq wj i) Hwji)
                                in Hi; exact Hi). }
                        { now (rewrite <- (proj1 (Nat.eqb_eq wj i) Hwji)
                              in Hbp; exact Hbp). } }
                      (* [f' = bound_port_of_pos ... wk] (from [wire_partner_of]) *)
                      assert (Hfwk : f' = bound_port_of_pos
                                         (Ar (fst (ru_lhs r1)))
                                         (Ar (snd (ru_lhs r1))) a b wk).
                      { unfold wire_partner_of in Hwp.
                        rewrite Hbp in Hwp.
                        rewrite Hcob in Hwp.
                        rewrite Hwpc in Hwp.
                        rewrite Hfwj in Hwp.
                        assert (Heq : port_ref_eqb
                                       (bound_port_of_pos
                                          (Ar (fst (ru_lhs r1)))
                                          (Ar (snd (ru_lhs r1))) a b wj)
                                       (bound_port_of_pos
                                          (Ar (fst (ru_lhs r1)))
                                          (Ar (snd (ru_lhs r1))) a b wj)
                              = true).
                        { apply (proj2 (port_ref_eqb_spec
                               (bound_port_of_pos
                                  (Ar (fst (ru_lhs r1)))
                                  (Ar (snd (ru_lhs r1))) a b wj)
                               (bound_port_of_pos
                                  (Ar (fst (ru_lhs r1)))
                                  (Ar (snd (ru_lhs r1))) a b wj))).
                          reflexivity. }
                        rewrite Heq in Hwp.
                        simpl in Hwp.
                        injection Hwp as Hinj.
                        subst f'.
                        reflexivity. }
                      (* The wire link for [c0] is [mk_link p t] *)
                      assert (Hwlc0 : wire_link A Ar N a b r1 c0
                                     = Some (mk_link p t)).
                      { unfold wire_link.
                        rewrite Hwpc.
                        rewrite <- Hfwj.
                        rewrite <- Hfwk.
                        change (match resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 f,
                                 resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 f' with
                                | Some qi, Some qj => Some (mk_link qi qj)
                                | _, _ => None
                                end = Some (mk_link p t)).
                        unfold r1res in Hr2resf.
                        rewrite Hr2resf.
                        rewrite Hjump.
                        now (simpl; reflexivity). }
                      (* [mk_link p t] is a link of [wl1] (materialized by [c0]) *)
                      assert (Hwl : In (mk_link p t) wl1).
                      { unfold wl1, wire_links.
                        apply (In_In_remove_dup_links (mk_link p t) _).
                        apply (proj2 (in_flat_map _ (ru_conn r1) (mk_link p t))).
                        exists c0.
                        split.
                        { exact Hc0in. }
                        { rewrite Hwlc0.
                          now (simpl; left; reflexivity). } }
                      set (lt := mk_link p t).
                      (* [lt] is a link of [sc_N1] *)
                      assert (HltN2 : In lt (nt_links sc_N1)).
                      { rewrite sc_links_N1.
                        apply (proj2 (in_app_iff (map crw1 Lk1) (cfl1 ++ wl1)
                                                lt)).
                        right.
                        apply (proj2 (in_app_iff cfl1 wl1 lt)).
                        right.
                        exact Hwl. }
                      (* [p] <> [t] (the two ends of the link) *)
                      assert (Hpt : p <> t).
                      { intro Heq.
                        assert (Hends : fst (mk_link p t) <> snd (mk_link p t)).
                        { exact (wf_ends sc_wf1 (mk_link p t) HltN2). }
                        unfold mk_link in Hends.
                        destruct (PortRefOrder.leb p t) eqn:Hord.
                        { change (p <> t) in Hends.
                          exfalso. apply Hends. exact Heq. }
                        { change (t <> p) in Hends.
                          exfalso. apply Hends. symmetry. exact Heq. } }
                      (* [lt] is the unique link of [sc_N1] incident to [p]
                         (well-formedness of [sc_N1]) *)
                      assert (Huniq : forall l', In l' (nt_links sc_N1)
                                                 -> link_end l' p
                                                 -> l' = lt).
                      { intros l' Hl'N2 Hl'p.
                        destruct (classic (l' = lt)) as [H|H].
                        { exact H. }
                        { exfalso.
                          apply (wf_ports sc_wf1 p lt l'
                                 HltN2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                          split.
                          { apply (proj2 (link_end_mk_link (p, t) p)).
                            now (simpl; left; reflexivity). }
                          { exact Hl'p. } } }
                      (* [lt] joins [p] and [t] *)
                      assert (Hltp : link_end lt p).
                      { apply (proj2 (link_end_mk_link (p, t) p)).
                        now (simpl; left; reflexivity). }
                      assert (Hltt : link_end lt t).
                      { apply (proj2 (link_end_mk_link (p, t) t)).
                        now (simpl; right; reflexivity). }
                      (* conclude *)
                      change (far_endpoint_in A (nt_links sc_N1) p = Some t).
                      apply (far_endpoint_in_Some_of_unique
                             (nt_links sc_N1) p t Hpt).
                      exists lt.
                      tauto. }
                    { (* wk = i: [f] at [wk], [f'] at [wj] *)
                      (* [c0] carries bound [i] at one of its wire positions *)
                      assert (Hci : conn_contains_bound A c0 i = true).
                      { unfold conn_of_bound in Hcob.
                        apply (proj2 (find_some _ _ Hcob)). }
                      assert (Hik : i = wj \/ i = wk).
                      { unfold conn_contains_bound in Hci.
                        destruct c0 as [e1 e2]; destruct e1 as [i1|p1];
                          destruct e2 as [i2|p2];
                          simpl in Hci, Hwpc; try discriminate Hwpc.
                        injection Hwpc as Hi1 Hik1. subst i1 i2.
                        apply (proj1 (orb_true_iff (Nat.eqb wj i)
                                                   (Nat.eqb wk i))) in Hci.
                        destruct Hci as [Hci|Hci].
                        - apply (proj1 (Nat.eqb_eq wj i)) in Hci.
                          left. exact (eq_sym Hci).
                        - apply (proj1 (Nat.eqb_eq wk i)) in Hci.
                          right. exact (eq_sym Hci). }
                      destruct Hik as [Hik|Hik].
                      { (* i = wj: contradicts [(wj =? i) = false] *)
                        rewrite Hik in Hwji.
                        assert (Htt : (wj =? wj) = true).
                        { apply (proj2 (Nat.eqb_eq wj wj)). reflexivity. }
                        rewrite Htt in Hwji.
                        discriminate Hwji. }
                      (* [i = wk] *)
                      subst i.
                      (* [f = bound_port_of_pos ... wk] *)
                      assert (Hfwk : f = bound_port_of_pos
                                         (Ar (fst (ru_lhs r1)))
                                         (Ar (snd (ru_lhs r1))) a b wk).
                      { apply (bound_pos_of_Some_inv
                             (Ar (fst (ru_lhs r1)))
                             (Ar (snd (ru_lhs r1))) a b Hab f wk).
                        { exact (bound_pos_of_Some_range
                                 (Ar (fst (ru_lhs r1)))
                                 (Ar (snd (ru_lhs r1))) a b f wk Hbp). }
                        { exact Hbp. } }
                      (* [f' = bound_port_of_pos ... wj] (the other side of
                         the wire) *)
                      assert (Hfwj : f' = bound_port_of_pos
                                         (Ar (fst (ru_lhs r1)))
                                         (Ar (snd (ru_lhs r1))) a b wj).
                      { unfold wire_partner_of in Hwp.
                        rewrite Hbp in Hwp.
                        rewrite Hcob in Hwp.
                        rewrite Hwpc in Hwp.
                        rewrite Hfwk in Hwp.
                        (* the if-condition is false: [bpp wk] <> [bpp wj] *)
                        assert (Hwjk : wj <> wk).
                        { intro Heq.
                          rewrite Heq in Hwji.
                          assert (Htt : (wk =? wk) = true).
                          { apply (proj2 (Nat.eqb_eq wk wk)). reflexivity. }
                          rewrite Htt in Hwji.
                          discriminate Hwji. }
                        assert (Hneq : port_ref_eqb
                                        (bound_port_of_pos
                                           (Ar (fst (ru_lhs r1)))
                                           (Ar (snd (ru_lhs r1))) a b wk)
                                        (bound_port_of_pos
                                           (Ar (fst (ru_lhs r1)))
                                           (Ar (snd (ru_lhs r1))) a b wj)
                             = false).
                        { destruct (port_ref_eqb
                                    (bound_port_of_pos
                                       (Ar (fst (ru_lhs r1)))
                                       (Ar (snd (ru_lhs r1))) a b wk)
                                    (bound_port_of_pos
                                       (Ar (fst (ru_lhs r1)))
                                       (Ar (snd (ru_lhs r1))) a b wj))
                          eqn:Htrue.
                          { (* true: [bpp wk] = [bpp wj], so [wk = wj] *)
                            apply (proj1 (port_ref_eqb_spec
                                  (bound_port_of_pos
                                     (Ar (fst (ru_lhs r1)))
                                     (Ar (snd (ru_lhs r1))) a b wk)
                                  (bound_port_of_pos
                                     (Ar (fst (ru_lhs r1)))
                                     (Ar (snd (ru_lhs r1))) a b wj))) in Htrue.
                            assert (Hww : wk = wj).
                            { apply (bound_port_of_pos_inj
                                   (Ar (fst (ru_lhs r1)))
                                   (Ar (snd (ru_lhs r1))) a b Hab wk wj).
                              { exact (bound_pos_of_Some_range
                                       (Ar (fst (ru_lhs r1)))
                                       (Ar (snd (ru_lhs r1))) a b f wk Hbp). }
                              { exact (conn_pos_in_range A Ar
                                       (ru_lhs r1) (ru_rhs r1) (ru_conn r1)
                                       Hc1 c0 Hc0in wj
                                       (proj1 (wire_positions_contains A c0
                                                  wj wk Hwpc))). }
                              { exact Htrue. } }
                            exfalso. apply Hwjk. symmetry. exact Hww. }
                          { (* false *)
                            reflexivity. } }
                        rewrite Hneq in Hwp.
                        simpl in Hwp.
                        injection Hwp as Hinj.
                        subst f'.
                        reflexivity. }
                      (* The wire link for [c0] is [mk_link p t] *)
                      assert (Hwlc0 : wire_link A Ar N a b r1 c0
                                     = Some (mk_link p t)).
                      { unfold wire_link.
                        rewrite Hwpc.
                        rewrite <- Hfwj.
                        rewrite <- Hfwk.
                        change (match resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 f',
                                 resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 f with
                                | Some qi, Some qj => Some (mk_link qi qj)
                                | _, _ => None
                                end = Some (mk_link p t)).
                        unfold r1res in Hr2resf.
                        rewrite Hjump.
                        rewrite Hr2resf.
                        now (rewrite (mk_link_comm t p); reflexivity). }
                      (* [mk_link p t] is a link of [wl1] (materialized by
                         [c0]) *)
                      assert (Hwl : In (mk_link p t) wl1).
                      { unfold wl1, wire_links.
                        apply (In_In_remove_dup_links (mk_link p t) _).
                        apply (proj2 (in_flat_map _ (ru_conn r1)
                                               (mk_link p t))).
                        exists c0.
                        split.
                        { exact Hc0in. }
                        { rewrite Hwlc0.
                          now (simpl; left; reflexivity). } }
                      set (lt := mk_link p t).
                      (* [lt] is a link of [sc_N1] *)
                      assert (HltN2 : In lt (nt_links sc_N1)).
                      { rewrite sc_links_N1.
                        apply (proj2 (in_app_iff (map crw1 Lk1)
                                                 (cfl1 ++ wl1) lt)).
                        right.
                        apply (proj2 (in_app_iff cfl1 wl1 lt)).
                        right.
                        exact Hwl. }
                      (* [p] <> [t] (the two ends of the link) *)
                      assert (Hpt : p <> t).
                      { intro Heq.
                        assert (Hends : fst (mk_link p t)
                                               <> snd (mk_link p t)).
                        { exact (wf_ends sc_wf1 (mk_link p t) HltN2). }
                        unfold mk_link in Hends.
                        destruct (PortRefOrder.leb p t) eqn:Hord.
                        { change (p <> t) in Hends.
                          exfalso. apply Hends. exact Heq. }
                        { change (t <> p) in Hends.
                          exfalso. apply Hends. symmetry. exact Heq. } }
                      (* [lt] is the unique link of [sc_N1] incident to [p]
                         (well-formedness of [sc_N1]) *)
                      assert (Huniq : forall l', In l' (nt_links sc_N1)
                                                 -> link_end l' p
                                                 -> l' = lt).
                      { intros l' Hl'N2 Hl'p.
                        destruct (classic (l' = lt)) as [H|H].
                        { exact H. }
                        { exfalso.
                          apply (wf_ports sc_wf1 p lt l'
                                 HltN2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                          split.
                          { apply (proj2 (link_end_mk_link (p, t) p)).
                            now (simpl; left; reflexivity). }
                          { exact Hl'p. } } }
                      (* [lt] joins [p] and [t] *)
                      assert (Hltp : link_end lt p).
                      { apply (proj2 (link_end_mk_link (p, t) p)).
                        now (simpl; left; reflexivity). }
                      assert (Hltt : link_end lt t).
                      { apply (proj2 (link_end_mk_link (p, t) t)).
                        now (simpl; right; reflexivity). }
                      (* conclude *)
                      change (far_endpoint_in A (nt_links sc_N1) p
                             = Some t).
                      apply (far_endpoint_in_Some_of_unique
                             (nt_links sc_N1) p t Hpt).
                      exists lt.
                      tauto. } }
                  { (* None: [c0] is not a wire, contradicting [Hwb] *)
                    unfold is_wire_conn in Hwb.
                    unfold wire_positions in Hwpc.
                    destruct c0 as [e1 e2]; destruct e1 as [i1|p1];
                      destruct e2 as [i2|p2];
                      simpl in Hwb, Hwpc;
                      now (try discriminate Hwpc; discriminate Hwb). } }
                { inversion Hjump. } }
              { inversion Hwb. } }
            { inversion Hwb. } }
          { (* r1res f = None: contradicts [r1_jump f = Some t] *)
            unfold r1_jump in Hjump.
            unfold r1res in Hjump, Hr2resf.
            destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp2.
            { (* wire_partner_of f = Some f' *)
              destruct sc_bb1 as [|nbb].
              { (* sc_bb1 = 0: [r1res f' = None] *)
                change (None = Some t) in Hjump.
                inversion Hjump. }
              { (* sc_bb1 = S nbb: [r1res f = Some p] *)
                unfold resolve_wire_endpoint_ho in Hr2resf.
                simpl in Hr2resf.
                rewrite Hff in Hr2resf.
                rewrite Hnb in Hr2resf.
                simpl in Hr2resf.
                change (Some p = None) in Hr2resf.
                inversion Hr2resf. } }
            { inversion Hjump. } } }
        { (* None: [r1_jump f = None] — [p] is an end of no link of [sc_N1] *)
          change (far_endpoint_in A (nt_links sc_N1) p = None).
          apply (far_endpoint_in_None_when_no_link (nt_links sc_N1) p).
          intros l Hl Hle.
          rewrite sc_links_N1 in Hl.
          apply (proj1 (in_app_iff (map crw1 Lk1) (cfl1 ++ wl1) l)) in Hl.
          destruct Hl as [Hl1 | Hl23].
          { (* [map crw1 Lk1]: [p]'s link [l0] is dropped, [rw1e] reflects into [p] *)
            apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
              as [l0 [Hl0N [Hl0p Hl0f]]].
            assert (Hliwb : link_incident_wire_bound A Ar a b r1 l0 = true).
            { change (is_wire_bound_pos A Ar a b r1 (fst l0) ||
                      is_wire_bound_pos A Ar a b r1 (snd l0) = true).
              destruct Hl0f as [Hl0f|Hl0f].
              { now (rewrite Hl0f; rewrite Hwb; simpl; reflexivity). }
              { now (rewrite Hl0f; rewrite Hwb;
                    rewrite (orb_true_r (is_wire_bound_pos A Ar a b r1
                                          (fst l0)));
                    reflexivity). } }
            assert (Hl0drop : ~ In l0 Lk1).
            { intro H.
              apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                     negb (is_main_main_link a b l')
                     && negb (link_incident_wire_bound A Ar a b r1 l'))
                     l0 (nt_links N))) in H.
              destruct H as [_ Hfilt].
              rewrite Hliwb in Hfilt.
              now lia. }
            assert (Hab : a <> b).
            { unfold is_active_pair in Hap_ab.
              destruct Hap_ab as [Hab _]. exact Hab. }
            assert (Hrwe_p : forall e, rw1e e = p -> e = p).
            { intros e He.
              unfold rw1e in He.
              pose proof (rewire_endpoint_cases A Ar N a b r1 Hab e) as Hrc.
              destruct Hrc as [Heq|Hfr].
              { rewrite Heq in He. exact He. }
              { destruct Hfr as [pr Hfr].
                rewrite Hfr in He.
                destruct p as [py pq].
                exfalso.
                apply (freshen_pr_not_agent_of_N A N pr py pq).
                { exact He. }
                { exact Hp. } } }
            apply (proj1 (in_map_iff crw1 Lk1 l)) in Hl1
              as [l0' [Hl0'l Hl0N']].
            assert (Hl0'p : link_end l0' p).
            { unfold crw1, rw1, rewire_link in Hl0'l.
              subst l.
              apply (proj1 (link_end_mk_link
                     (rewire_endpoint A Ar N a b r1 (fst l0'),
                      rewire_endpoint A Ar N a b r1 (snd l0')) p)) in Hle.
              destruct Hle as [Hle|Hle].
              { assert (Hf : fst l0' = p).
                { apply (Hrwe_p (fst l0')). exact Hle. }
                now (left; exact Hf). }
              { assert (Hs : snd l0' = p).
                { apply (Hrwe_p (snd l0')). exact Hle. }
                now (right; exact Hs). } }
            assert (Hl0'N : In l0' (nt_links N)).
            { apply (proj1 (filter_In (fun l' : port_ref * port_ref =>
                   negb (is_main_main_link a b l')
                   && negb (link_incident_wire_bound A Ar a b r1 l'))
                   l0' (nt_links N))) in Hl0N'.
              exact (proj1 Hl0N'). }
            assert (Hneq : l0 <> l0').
            { intro Heq.
              apply Hl0drop.
              rewrite <- Heq in Hl0N'.
              exact Hl0N'. }
            exfalso.
            apply (wf_ports Hwf p l0 l0' Hl0N Hl0'N Hneq).
            split.
            { exact Hl0p. }
            { exact Hl0'p. } }
          { (* [cfl1 ++ wl1] *)
            apply (proj1 (in_app_iff cfl1 wl1 l)) in Hl23.
            destruct Hl23 as [Hl2 | Hl3].
            { (* [cfl1] *)
              exact (sc_p_not_in_cfl1 p Hp l Hl2 Hle). }
            { (* [wl1]: [p] is an end of no wire link (r1_jump f = None) *)
              set (F := fun cc : connection A =>
                     match wire_link A Ar N a b r1 cc with
                     | None => nil
                     | Some l' => l' :: nil
                     end).
              unfold wl1, wire_links in Hl3.
              change (In l (remove_dup_links (flat_map F (ru_conn r1)))) in Hl3.
              assert (Hl31 : In l (flat_map F (ru_conn r1))).
              { exact (In_remove_dup_links l (flat_map F (ru_conn r1)) Hl3). }
              assert (Hl32 : exists cc, In cc (ru_conn r1) /\ In l (F cc)).
              { exact (proj1 (in_flat_map F (ru_conn r1) l) Hl31). }
              destruct Hl32 as [cc [Hc Hlin]].
              unfold F in Hlin.
              destruct (wire_link A Ar N a b r1 cc) as [wlk|] eqn:Hwl.
              { (* Some wlk: [l] is the materialized wire link for [cc] *)
                destruct Hlin as [Hlin|Hlin].
                { (* [l = wlk] *)
                  subst l.
                  pose proof (wire_link_Some_char A Ar N a b r1 cc wlk Hwl) as Hchar.
                  destruct Hchar as [wi [wj [qi [qj [Hwpos [Hresi [Hresj Hlq]]]]]]].
                  (* Resolved endpoints are not bound ports of [a b] *)
                  assert (Hnbqi : is_bound_port (Ar (fst (ru_lhs r1)))
                                     (Ar (snd (ru_lhs r1))) a b qi = false).
                  { exact (resolve_wire_endpoint_ho_Some_not_bound A Ar N a b r1 sc_bb1
                           (proj1 (proj2 Hap_ab)) (proj1 (proj2 (proj2 Hap_ab)))
                           (bound_port_of_pos (Ar (fst (ru_lhs r1)))
                                               (Ar (snd (ru_lhs r1))) a b wi) qi Hresi). }
                  assert (Hnbqj : is_bound_port (Ar (fst (ru_lhs r1)))
                                     (Ar (snd (ru_lhs r1))) a b qj = false).
                  { exact (resolve_wire_endpoint_ho_Some_not_bound A Ar N a b r1 sc_bb1
                           (proj1 (proj2 Hap_ab)) (proj1 (proj2 (proj2 Hap_ab)))
                           (bound_port_of_pos (Ar (fst (ru_lhs r1)))
                                               (Ar (snd (ru_lhs r1))) a b wj) qj Hresj). }
                  (* [p] is an end of [mk_link qi qj] *)
                  assert (Hpq : p = qi \/ p = qj).
                  { apply (mk_link_end_cases qi qj p).
                    rewrite Hlq in Hle.
                    exact Hle. }
                  (* fp is f's wire partner; [r1_jump f = None] forces [r1res fp = None],
                     but [r2_partner_resolves] forces [r1res fp = Some qj] (or [qi]) —
                     contradiction. *)
                  pose proof (wire_bound_pos_has_partner A Ar a b r1 f Hwb) as Hwbp.
                  destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwpf.
                  { (* Some fp *)
                    destruct Hpq as [Hpqi|Hpqj].
                    { (* p = qi *)
                      subst p.
                      set (bi := bound_port_of_pos (Ar (fst (ru_lhs r1)))
                                                   (Ar (snd (ru_lhs r1))) a b wi).
                      set (bj := bound_port_of_pos (Ar (fst (ru_lhs r1)))
                                                   (Ar (snd (ru_lhs r1))) a b wj).
                      assert (Hresf : r1res f = Some qi).
                      { unfold r1res.
                        unfold r1res in Hresi.
                        destruct sc_bb1 as [|nbb] eqn:Hscbb2.
                        { (* sc_bb1 = 0: r1res bi = None, contradicting Hresi *)
                          unfold sc_bb1 in Hscbb2.
                          rewrite Hscbb2 in Hresi.
                          unfold resolve_wire_endpoint_ho in Hresi.
                          simpl in Hresi.
                          discriminate Hresi. }
                        { (* sc_bb1 = S nbb *)
                          unfold resolve_wire_endpoint_ho.
                          simpl.
                          rewrite Hff. simpl.
                          rewrite Hnbqi. simpl.
                          reflexivity. } }
                      assert (Hab : a <> b).
                      { unfold is_active_pair in Hap_ab.
                        destruct Hap_ab as [Hab _]. exact Hab. }
                      assert (Hcbi : conn_contains_bound A cc wi = true).
                      { destruct (wire_positions_contains A cc wi wj Hwpos) as [Hcbi _]. exact Hcbi. }
                      assert (Hi : wi < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
                      { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hc wi Hcbi). }
                      assert (Hwpbi : wire_partner_of A Ar a b r1 bi = Some bj).
                      { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hc wi wj Hwpos Hi). }
                      assert (Hwbbi : is_wire_bound_pos A Ar a b r1 bi = true).
                      { exact (wire_partner_Some_is_wire_bound A Ar a b r1 bi bj Hwpbi). }
                      assert (Hnot_fresh : ~ is_fresh_handoff_target A Ar N r1 qi).
                      { intro Hf. destruct Hf as [pr [Hhc Heq]].
                        destruct Hhc as [c' [Hcin Hhop]].
                        destruct qi as [y q].
                        exfalso. symmetry in Heq.
                        exact (freshen_pr_not_agent_of_N A N pr y q Heq Hp). }
                      pose proof (r2_partner_resolves a b r1 Hab Hc1 f fp bi bj qi qj
                                 Hwpf Hwpbi Hwb Hwbbi Hresf Hresi Hresj Hnot_fresh) as Hresfp.
                      unfold r1_jump in Hjump.
                      rewrite Hwpf in Hjump.
                      unfold r1res in Hjump.
                      unfold sc_bb1 in Hjump.
                      rewrite Hjump in Hresfp.
                      exact (none_neq_some qj Hresfp). }
                    { (* p = qj *)
                      subst p.
                      set (bi := bound_port_of_pos (Ar (fst (ru_lhs r1)))
                                                   (Ar (snd (ru_lhs r1))) a b wi).
                      set (bj := bound_port_of_pos (Ar (fst (ru_lhs r1)))
                                                   (Ar (snd (ru_lhs r1))) a b wj).
                      assert (Hresf : r1res f = Some qj).
                      { unfold r1res.
                        unfold r1res in Hresj.
                        destruct sc_bb1 as [|nbb] eqn:Hscbb2.
                        { (* sc_bb1 = 0: r1res bj = None, contradicting Hresj *)
                          unfold sc_bb1 in Hscbb2.
                          rewrite Hscbb2 in Hresj.
                          unfold resolve_wire_endpoint_ho in Hresj.
                          simpl in Hresj.
                          discriminate Hresj. }
                        { (* sc_bb1 = S nbb *)
                          unfold resolve_wire_endpoint_ho.
                          simpl.
                          rewrite Hff. simpl.
                          rewrite Hnbqj. simpl.
                          reflexivity. } }
                      assert (Hab : a <> b).
                      { unfold is_active_pair in Hap_ab.
                        destruct Hap_ab as [Hab _]. exact Hab. }
                      assert (Hcbi : conn_contains_bound A cc wi = true).
                      { destruct (wire_positions_contains A cc wi wj Hwpos) as [Hcbi _]. exact Hcbi. }
                      assert (Hi : wi < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
                      { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hc wi Hcbi). }
                      assert (Hwpbi : wire_partner_of A Ar a b r1 bi = Some bj).
                      { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hc wi wj Hwpos Hi). }
                      assert (Hwpbj : wire_partner_of A Ar a b r1 bj = Some bi).
                      { exact (wire_partner_sym A Ar a b r1 Hab Hc1 bi bj Hwpbi). }
                      assert (Hwbbj : is_wire_bound_pos A Ar a b r1 bj = true).
                      { exact (wire_partner_Some_is_wire_bound A Ar a b r1 bj bi Hwpbj). }
                      assert (Hnot_fresh : ~ is_fresh_handoff_target A Ar N r1 qj).
                      { intro Hf. destruct Hf as [pr [Hhc Heq]].
                        destruct Hhc as [c' [Hcin Hhop]].
                        destruct qj as [y q].
                        exfalso. symmetry in Heq.
                        exact (freshen_pr_not_agent_of_N A N pr y q Heq Hp). }
                      pose proof (r2_partner_resolves a b r1 Hab Hc1 f fp bj bi qj qi
                                 Hwpf Hwpbj Hwb Hwbbj Hresf Hresj Hresi Hnot_fresh) as Hresfp.
                      unfold r1_jump in Hjump.
                      rewrite Hwpf in Hjump.
                      unfold r1res in Hjump.
                      unfold sc_bb1 in Hjump.
                      rewrite Hjump in Hresfp.
                      exact (none_neq_some qi Hresfp). } }
                  { (* None *)
                    destruct Hpq as [Hpqi|Hpqj].
                    { subst p. exact (Hwbp (eq_refl : None = None)). }
                    { subst p. exact (Hwbp (eq_refl : None = None)). } }
                  }
                { inversion Hlin. } }
              { inversion Hlin. } } } } }
      { (* f not wire-bound: Some (rw1e f) *)
        change (far_endpoint_in A (nt_links N) p = Some f) in Hfp.
        (* [p] and [f] are the two distinct ends of a link of [N] *)
        assert (Hpnf : p <> f).
        { apply (far_endpoint_in_Some_distinct A (nt_links N) p f
                 (fun l Hl => wf_ends Hwf l Hl)).
          exact Hfp. }
        (* [l0] is the link of [N] joining [p] and [f] *)
        apply (far_endpoint_in_Some A (nt_links N) p f) in Hfp
          as [l0 [Hl0N [Hl0p Hl0f]]].
        (* [rw1e] fixes [p] (a port outside [a b]) *)
        assert (Hrwp : rw1e p = p).
        { unfold rw1e.
          destruct p as [px pp].
          exact (rewire_endpoint_fixed_net N a b r1 px pp Hpa Hpb). }
        destruct p as [px pp].
        set (p := (px, pp)).
        destruct l0 as [[lx lu] [ly lv]].
        set (l0 := ((lx, lu), (ly, lv))).
        destruct Hl0p as [Hl0p|Hl0p].
        { (* [l0] = [p, f]: the first end is [p] *)
          injection Hl0p as Hlx Hlu. subst lx. subst lu.
          destruct Hl0f as [Hl0f|Hl0fs].
          { exfalso. apply Hpnf. exact Hl0f. }
          { (* [Hl0fs : (ly,lv) = f], so [l0] = [p, f] *)
            set (l2 := crw1 l0).
            (* [l2] = [mk_link p (rw1e f)] *)
            assert (Hl2form : l2 = mk_link (px, pp) (rw1e f)).
            { change ((ly, lv) = f) in Hl0fs.
              unfold l2. unfold crw1. unfold rw1.
              f_equal.
              { unfold rewire_link.
                change (rewire_endpoint A Ar N a b r1 (px, pp) = (px, pp)).
                exact (rewire_endpoint_fixed_net N a b r1 px pp Hpa Hpb). }
              { unfold rewire_link.
                change (rewire_endpoint A Ar N a b r1 (ly, lv) = rw1e f).
                unfold rw1e.
                rewrite <- Hl0fs.
                simpl.
                reflexivity. } }
            (* [l0] is kept in [Lk1] *)
            assert (Hl0Lk : In l0 Lk1).
            { unfold Lk1.
              apply (proj2 (filter_In (fun l : port_ref * port_ref =>
                     negb (is_main_main_link a b l)
                     && negb (link_incident_wire_bound A Ar a b r1 l))
                     l0 (nt_links N))).
              split.
              { exact Hl0N. }
              { assert (Hmml : is_main_main_link a b l0 = false).
                { simpl.
                  destruct (Nat.eqb px a) eqn:Hpcb.
                  { apply (proj1 (Nat.eqb_eq px a)) in Hpcb.
                    exfalso. apply Hpa. exact Hpcb. }
                  destruct (Nat.eqb px b) eqn:Hpdb.
                  { apply (proj1 (Nat.eqb_eq px b)) in Hpdb.
                    exfalso. apply Hpb. exact Hpdb. }
                  simpl. reflexivity. }
                assert (Hiwb : link_incident_wire_bound A Ar a b r1 l0 = false).
                { change ((ly, lv) = f) in Hl0fs.
                  change (is_wire_bound_pos A Ar a b r1 (px, pp)
                         || is_wire_bound_pos A Ar a b r1 (ly, lv) = false).
                  rewrite Hl0fs.
                  rewrite (sc_p_not_wire_bound_r1 (px, pp) Hpa Hpb).
                  rewrite Hwb.
                  reflexivity. }
                rewrite Hmml, Hiwb.
                reflexivity. } }
            (* [l2] is a link of [sc_N1] *)
            assert (Hl2N2 : In l2 (nt_links sc_N1)).
            { rewrite sc_links_N1.
              apply (proj2 (in_app_iff (map crw1 Lk1) (cfl1 ++ wl1) l2)).
              left.
              apply (proj2 (in_map_iff crw1 Lk1 l2)).
              exists l0.
              split. { reflexivity. } { exact Hl0Lk. } }
            (* [l2] joins [p] and [rw1e f] *)
            assert (Hl2p : link_end l2 p).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((px, pp), (rw1e f)) p)).
              simpl. left. reflexivity. }
            assert (Hl2f : link_end l2 (rw1e f)).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((px, pp), (rw1e f)) (rw1e f))).
              simpl. right. reflexivity. }
            (* [p] <> [rw1e f] (the two ends of the link [l2]) *)
            assert (Hpnrf : p <> rw1e f).
            { intro Heq.
              set (Hends := wf_ends sc_wf1 l2 Hl2N2).
              rewrite Hl2form in Hends.
              unfold mk_link in Hends.
              destruct (PortRefOrder.leb (px, pp) (rw1e f)) eqn:Hord.
              { change ((px, pp) <> rw1e f) in Hends.
                exfalso. apply Hends. exact Heq. }
              { change (rw1e f <> (px, pp)) in Hends.
                exfalso. apply Hends. symmetry. exact Heq. } }
            (* [l2] is the unique link of [sc_N1] incident to [p] *)
            assert (Huniq : forall l', In l' (nt_links sc_N1) -> link_end l' p -> l' = l2).
            { intros l' Hl'N2 Hl'p.
              destruct (classic (l' = l2)) as [H|H].
              { exact H. }
              { exfalso.
                apply (wf_ports sc_wf1 p l2 l' Hl2N2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                split. { exact Hl2p. } { exact Hl'p. } } }
            (* conclude *)
            change (far_endpoint_in A (nt_links sc_N1) p = Some (rw1e f)).
            apply (far_endpoint_in_Some_of_unique (nt_links sc_N1) p (rw1e f) Hpnrf).
            exists l2.
            tauto. } }
        { (* [l0] = [f, p]: the second end is [p] *)
          injection Hl0p as Hly' Hlv'. subst ly. subst lv.
          destruct Hl0f as [Hl0fs|Hl0f].
          { (* [Hl0fs : (lx,lu) = f], so [l0] = [f, p] *)
            set (l2 := crw1 l0).
            (* [l2] = [mk_link (rw1e f) p] *)
            assert (Hl2form : l2 = mk_link (rw1e f) (px, pp)).
            { change ((lx, lu) = f) in Hl0fs.
              unfold l2. unfold crw1. unfold rw1.
              f_equal.
              { unfold rewire_link.
                change (rewire_endpoint A Ar N a b r1 (lx, lu) = rw1e f).
                unfold rw1e.
                rewrite <- Hl0fs.
                simpl.
                reflexivity. }
              { unfold rewire_link.
                change (rewire_endpoint A Ar N a b r1 (px, pp) = (px, pp)).
                exact (rewire_endpoint_fixed_net N a b r1 px pp Hpa Hpb). } }
            assert (Hl0Lk : In l0 Lk1).
            { unfold Lk1.
              apply (proj2 (filter_In (fun l : port_ref * port_ref =>
                     negb (is_main_main_link a b l)
                     && negb (link_incident_wire_bound A Ar a b r1 l))
                     l0 (nt_links N))).
              split.
              { exact Hl0N. }
              { assert (Hmml : is_main_main_link a b l0 = false).
                { simpl.
                  destruct (Nat.eqb px a) eqn:Hpcb.
                  { apply (proj1 (Nat.eqb_eq px a)) in Hpcb.
                    exfalso. apply Hpa. exact Hpcb. }
                  destruct (Nat.eqb px b) eqn:Hpdb.
                  { apply (proj1 (Nat.eqb_eq px b)) in Hpdb.
                    exfalso. apply Hpb. exact Hpdb. }
                  now (simpl; destruct (Nat.eqb lx a); destruct (Nat.eqb lx b);
                      destruct (Nat.eqb lu 0); destruct (Nat.eqb pp 0);
                      simpl; reflexivity). }
                assert (Hiwb : link_incident_wire_bound A Ar a b r1 l0 = false).
                { change ((lx, lu) = f) in Hl0fs.
                  change (is_wire_bound_pos A Ar a b r1 (lx, lu)
                         || is_wire_bound_pos A Ar a b r1 (px, pp) = false).
                  rewrite Hl0fs.
                  rewrite Hwb.
                  rewrite (sc_p_not_wire_bound_r1 (px, pp) Hpa Hpb).
                  reflexivity. }
                rewrite Hmml, Hiwb.
                reflexivity. } }
            assert (Hl2N2 : In l2 (nt_links sc_N1)).
            { rewrite sc_links_N1.
              apply (proj2 (in_app_iff (map crw1 Lk1) (cfl1 ++ wl1) l2)).
              left.
              apply (proj2 (in_map_iff crw1 Lk1 l2)).
              exists l0.
              split. { reflexivity. } { exact Hl0Lk. } }
            assert (Hl2p : link_end l2 p).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((rw1e f), (px, pp)) p)).
              simpl. right. reflexivity. }
            assert (Hl2f : link_end l2 (rw1e f)).
            { rewrite Hl2form.
              apply (proj2 (link_end_mk_link ((rw1e f), (px, pp)) (rw1e f))).
              simpl. left. reflexivity. }
            assert (Hpnrf : p <> rw1e f).
            { intro Heq.
              set (Hends := wf_ends sc_wf1 l2 Hl2N2).
              rewrite Hl2form in Hends.
              unfold mk_link in Hends.
              destruct (PortRefOrder.leb (rw1e f) (px, pp)) eqn:Hord.
              { change (rw1e f <> (px, pp)) in Hends.
                exfalso. apply Hends. symmetry. exact Heq. }
              { change ((px, pp) <> rw1e f) in Hends.
                exfalso. apply Hends. exact Heq. } }
            assert (Huniq : forall l', In l' (nt_links sc_N1) -> link_end l' p -> l' = l2).
            { intros l' Hl'N2 Hl'p.
              destruct (classic (l' = l2)) as [H|H].
              { exact H. }
              { exfalso.
                apply (wf_ports sc_wf1 p l2 l' Hl2N2 Hl'N2 (fun Hc => H (eq_sym Hc))).
                split. { exact Hl2p. } { exact Hl'p. } } }
            change (far_endpoint_in A (nt_links sc_N1) p = Some (rw1e f)).
            apply (far_endpoint_in_Some_of_unique (nt_links sc_N1) p (rw1e f) Hpnrf).
            exists l2.
            tauto. }
          { exfalso. simpl in Hl0f. apply Hpnf. exact Hl0f. } } } }
    { (* None *)
      simpl.
      change (far_endpoint_in A (nt_links sc_N1) p = None).
      apply (far_endpoint_in_None_when_no_link (nt_links sc_N1) p).
      intros l Hl Hle.
      exact (sc_p_no_link_when_none_r1 p Hp Hpa Hpb Hfp l Hl Hle). }
  Qed.

  (* [comm_map] fixes a [c d] port id: such ids are [<= sc_M] and survive the
     [r1] splice (hence [<= sc_M1]), so they fall in the identity block. *)
  Local Lemma cm_fixes_cd (x : nat) (Hx : x = c \/ x = d) :
    comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    destruct Hx as [Hx|Hx]; subst x.
    - assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
      assert (HcM1 : c <= sc_M1).
      { apply surv_scN1.
        - exact Hc.
        - intro H. apply Hac. symmetry. exact H.
        - intro H. apply Hbc. symmetry. exact H. }
      apply cm_id. apply nat_le_min. exact HcM. exact HcM1.
    - assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
      assert (HdM1 : d <= sc_M1).
      { apply surv_scN1.
        - exact Hd.
        - intro H. apply Had. symmetry. exact H.
        - intro H. apply Hbd. symmetry. exact H. }
      apply cm_id. apply nat_le_min. exact HdM. exact HdM1.
  Qed.

  (* [comm_map] fixes the id of any agent of [N] outside the four fired agents:
     it is [<= sc_M] and survives the [r1] splice (hence [<= sc_M1] by
     [surv_scN1]), so it falls in the identity block. (The [c d] case is
     [cm_fixes_cd].) *)
  Local Lemma cm_fixes_agent (x : nat) (Hx : has_agent A N x)
        (Hxa : x <> a) (Hxb : x <> b) (Hxc : x <> c) (Hxd : x <> d) :
    comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    apply cm_id. apply nat_le_min.
    - exact (agent_id_le_max_agent_id A N x Hx).
    - exact (surv_scN1 x Hx Hxa Hxb).
  Qed.

  (* [comm_map] fixes every agent id of [N], given the [a b] ids are in the
     identity block: [c d] and outside ids by [cm_fixes_cd] /
     [cm_fixes_agent]; [a b] by [cm_id] using [abcd_le_scM] and the
     [a <= sc_M1 /\ b <= sc_M1] premise (the [a b] agents are removed by
     the [r1] splice, so their [sc_M1] bound is not automatic). *)
  Local Lemma comm_map_fixes_agent_ab (x : nat) (Hx : has_agent A N x)
        (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    comm_map sc_M sc_M1 sc_M2 x = x.
  Proof.
    destruct (Nat.eq_dec x a) as [->|Hxa].
    { apply cm_id. apply nat_le_min. { exact (abcd_le_scM a Ha). } { exact (proj1 HabM1). } }
    destruct (Nat.eq_dec x b) as [->|Hxb].
    { apply cm_id. apply nat_le_min. { exact (abcd_le_scM b Hb). } { exact (proj2 HabM1). } }
    destruct (Nat.eq_dec x c) as [->|Hxc].
    { exact (cm_fixes_cd c (or_introl eq_refl)). }
    destruct (Nat.eq_dec x d) as [->|Hxd].
    { exact (cm_fixes_cd d (or_intror eq_refl)). }
    exact (cm_fixes_agent x Hx Hxa Hxb Hxc Hxd).
  Qed.

  (* The endpoint bridge: renaming by [comm_map] commutes with the [r2] rewire,
     comparing the rewire relative to [sc_N1] ([rw2e]) against the rewire
     relative to [N] ([rw2'e]). The two rewires agree everywhere except the
     hand-off case, where they differ only in the freshening base
     ([fresh_id A sc_N1] vs [fresh_id A N]); [comm_map] exactly undoes that
     shift ([cm_fresh2p]). Off [c d] both rewires are the identity and
     [comm_map] fixes the id ([cm_fixes_cd] / [cm_fixes_agent]). The premises
     pin [e] to a port of [N] outside [a b] (the case the correspondence
     needs: a resolution terminal). *)
  Local Lemma bridge_ep (e : port_ref) (He : has_agent A N (fst e))
        (Hea : fst e <> a) (Heb : fst e <> b) :
    (comm_map sc_M sc_M1 sc_M2 (fst (rw2e e)), snd (rw2e e)) = rw2'e e.
  Proof.
    destruct e as [x p].
    unfold rw2e, rw2'e, rewire_endpoint.
    destruct (Nat.eqb x c) eqn:Hxc.
    - (* e is a [c] port *)
      apply (proj1 (Nat.eqb_eq x c)) in Hxc. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r2)))) eqn:Hr.
      + (* in range *)
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r2) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { (* hand-off: freshening bases differ, [cm] undoes the shift *)
            destruct pr as [ia pa].
            unfold freshen_pr.
            change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 ia), pa)
                   = (fresh_id A N ia, pa)).
            f_equal.
            exact (cm_fresh2p ia). }
          { (* wire / no hand-off: kept unchanged *)
            simpl.
            change ((comm_map sc_M sc_M1 sc_M2 c, p) = (c, p)).
            f_equal.
            exact (cm_fixes_cd c (or_introl eq_refl)). } }
        { (* no connection: kept unchanged *)
          simpl.
          change ((comm_map sc_M sc_M1 sc_M2 c, p) = (c, p)).
          f_equal.
          exact (cm_fixes_cd c (or_introl eq_refl)). }
      + (* out of range: kept unchanged *)
        simpl.
        change ((comm_map sc_M sc_M1 sc_M2 c, p) = (c, p)).
        f_equal.
        exact (cm_fixes_cd c (or_introl eq_refl)).
    - (* e is not a [c] port *)
      destruct (Nat.eqb x d) eqn:Hxd.
      + (* e is a [d] port *)
        apply (proj1 (Nat.eqb_eq x d)) in Hxd. subst x.
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r2)))) eqn:Hr.
        * (* in range *)
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (Ar (fst (ru_lhs r2)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { (* hand-off *)
              destruct pr as [ia pa].
              unfold freshen_pr.
              change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 ia), pa)
                     = (fresh_id A N ia, pa)).
              f_equal.
              exact (cm_fresh2p ia). }
            { (* wire / no hand-off *)
              simpl.
              change ((comm_map sc_M sc_M1 sc_M2 d, p) = (d, p)).
              f_equal.
              exact (cm_fixes_cd d (or_intror eq_refl)). } }
          { (* no connection *)
            simpl.
            change ((comm_map sc_M sc_M1 sc_M2 d, p) = (d, p)).
            f_equal.
            exact (cm_fixes_cd d (or_intror eq_refl)). }
        * (* out of range *)
          simpl.
          change ((comm_map sc_M sc_M1 sc_M2 d, p) = (d, p)).
          f_equal.
          exact (cm_fixes_cd d (or_intror eq_refl)).
      + (* e is neither [c] nor [d]: both rewires fix it, [cm] fixes the id *)
        assert (Hxcn : x <> c).
        { intro Heq. apply (proj2 (Nat.eqb_eq x c)) in Heq.
          rewrite Hxc in Heq. discriminate Heq. }
        assert (Hxdn : x <> d).
        { intro Heq. apply (proj2 (Nat.eqb_eq x d)) in Heq.
          rewrite Hxd in Heq. discriminate Heq. }
        simpl.
        change ((comm_map sc_M sc_M1 sc_M2 x, p) = (x, p)).
        f_equal.
        exact (cm_fixes_agent x He Hea Heb Hxcn Hxdn).
  Qed.

  (* A hand-off port of a connection of [r1] is an agent of [ru_rhs r1]: the
     hand-off port is in the agent-flat of the connections, which permutes to
     the interface of [ru_rhs r1]; freeness then pins it to an RHS agent. This
     is the [In] premise [cm_fresh1] needs. *)
  Local Lemma handoff_in_rhs (i : nat) (hc : connection A)
          (Hhc : conn_of_bound A (ru_conn r1) i = Some hc)
          (pr : port_ref) (Hhp : handoff_port A hc = Some pr) :
    In (fst pr) (map fst (nt_agents (ru_rhs r1))).
  Proof.
    assert (Hfind : In hc (ru_conn r1) /\ conn_contains_bound A hc i = true).
    { unfold conn_of_bound in Hhc.
      exact (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hhc). }
    assert (Hflat : In pr (agent_flat A (ru_conn r1))).
    { exact (handoff_port_in_agent_flat A (ru_conn r1) hc pr (proj1 Hfind) Hhp). }
    assert (Hin : In pr (interface A Ar (ru_rhs r1))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1)).
      exact Hflat. }
    assert (Hfree : is_free A Ar (ru_rhs r1) pr).
    { exact (interface_free A Ar (ru_rhs r1) Hr1 pr Hin). }
    destruct Hfree as [la [Hal _]].
    apply (proj2 (in_map_iff fst (nt_agents (ru_rhs r1)) (fst pr))).
    exists (fst pr, la).
    split.
    - reflexivity.
    - exact (agent_label_Some_In A (ru_rhs r1) (fst pr) la Hal).
  Qed.

  (* The r1 mirror of [bridge_ep]: [canon_rename] commutes with the r1 rewire,
     comparing the rewire relative to [N] ([rw1e]) against the rewire relative
     to [sc_N2] ([rw1'e]). The two rewires agree everywhere except the hand-off
     case, where they differ only in the freshening base ([fresh_id A N] vs
     [fresh_id A sc_N2]); [comm_map] exactly performs that shift ([cm_fresh1]).
     Off [a b] both rewires are the identity and [comm_map] fixes the id
     ([cm_fixes_agent]). The extra premise [a <= sc_M1 /\ b <= sc_M1] covers the
     wire / no-connection case for [a b] ports (where both rewires keep the port
     and [comm_map] must fix the [a b] id): unlike [c d] in [bridge_ep], the
     [a b] agents are removed by the r1 splice, so they are not automatically in
     the identity block. *)
  Local Lemma bridge_ep_r1 (e : port_ref) (He : has_agent A N (fst e))
          (Hec : fst e <> c) (Hed : fst e <> d)
          (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    (comm_map sc_M sc_M1 sc_M2 (fst (rw1e e)), snd (rw1e e)) = rw1'e e.
  Proof.
    destruct e as [x p].
    simpl in He, Hec, Hed.
    unfold rw1e, rw1'e, rewire_endpoint.
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* e is an [a] port *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r1)))) eqn:Hr.
      { (* in range *)
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r1) (p - 1)) as [hc|] eqn:Hcb.
        { destruct (handoff_port A hc) as [pr|] eqn:Hhp.
          { (* hand-off: [rw1e] freshens in [N], [rw1'e] freshens in [sc_N2] *)
            destruct pr as [ia pa].
            unfold freshen_pr.
            change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A N ia), pa)
                   = (fresh_id A sc_N2 ia, pa)).
            f_equal.
            exact (cm_fresh1 ia (handoff_in_rhs (p - 1) hc Hcb (ia, pa) Hhp)). }
          { (* wire / no hand-off: both rewires keep the port, [cm] fixes [a] *)
            simpl.
            change ((comm_map sc_M sc_M1 sc_M2 a, p) = (a, p)).
            f_equal.
            apply cm_id. apply nat_le_min.
            - exact (abcd_le_scM a He).
            - exact (proj1 HabM1). } }
        { (* no connection: kept unchanged, [cm] fixes [a] *)
          simpl.
          change ((comm_map sc_M sc_M1 sc_M2 a, p) = (a, p)).
          f_equal.
          apply cm_id. apply nat_le_min.
          - exact (abcd_le_scM a He).
          - exact (proj1 HabM1). }
      }
      { (* out of range: kept unchanged, [cm] fixes [a] *)
        simpl.
        change ((comm_map sc_M sc_M1 sc_M2 a, p) = (a, p)).
        f_equal.
        apply cm_id. apply nat_le_min.
        - exact (abcd_le_scM a He).
        - exact (proj1 HabM1).
      }
    - (* e is not an [a] port *)
      destruct (Nat.eqb x b) eqn:Hxb.
      + (* e is a [b] port *)
        apply (proj1 (Nat.eqb_eq x b)) in Hxb. subst x.
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r1)))) eqn:Hr.
        { (* in range *)
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r1) (Ar (fst (ru_lhs r1)) + (p - 1))) as [hc|] eqn:Hcb.
          { destruct (handoff_port A hc) as [pr|] eqn:Hhp.
            { (* hand-off *)
              destruct pr as [ia pa].
              unfold freshen_pr.
              change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A N ia), pa)
                     = (fresh_id A sc_N2 ia, pa)).
              f_equal.
              exact (cm_fresh1 ia (handoff_in_rhs (Ar (fst (ru_lhs r1)) + (p - 1)) hc Hcb (ia, pa) Hhp)). }
            { (* wire / no hand-off *)
              simpl.
              change ((comm_map sc_M sc_M1 sc_M2 b, p) = (b, p)).
              f_equal.
              apply cm_id. apply nat_le_min.
              - exact (abcd_le_scM b He).
              - exact (proj2 HabM1). } }
          { (* no connection *)
            simpl.
            change ((comm_map sc_M sc_M1 sc_M2 b, p) = (b, p)).
            f_equal.
            apply cm_id. apply nat_le_min.
            - exact (abcd_le_scM b He).
            - exact (proj2 HabM1). }
        }
        { (* out of range *)
          simpl.
          change ((comm_map sc_M sc_M1 sc_M2 b, p) = (b, p)).
          f_equal.
          apply cm_id. apply nat_le_min.
          - exact (abcd_le_scM b He).
          - exact (proj2 HabM1).
        }
      + (* e is neither [a] nor [b]: both rewires fix it, [cm] fixes the id *)
        assert (Hxan : x <> a).
        { intro Heq. apply (proj2 (Nat.eqb_eq x a)) in Heq.
          rewrite Hxa in Heq. discriminate Heq. }
        assert (Hxbn : x <> b).
        { intro Heq. apply (proj2 (Nat.eqb_eq x b)) in Heq.
          rewrite Hxb in Heq. discriminate Heq. }
        simpl.
        change ((comm_map sc_M sc_M1 sc_M2 x, p) = (x, p)).
        f_equal.
        exact (cm_fixes_agent x He Hxan Hxbn Hec Hed).
  Qed.

  (* --- The wire block: the materialized wire links commute --- *)

  (* The **combined** wire link of [N] for a wire connection [cc] of rule [r]
     (agents [a1 a2]): it joins the **combined-resolved** external endpoints of
     the two boundary positions (each resolved through the wire graphs of
     **both** [r1] and [r2] by [comb_resolve]). This is the order-independent
     wire link: it does not depend on which rule is spliced first. [None] when
     either side is dangling. *)
  Local Definition comb_wire_link (a1 a2 : nat) (r : Rule A) (cc : connection A) : option (port_ref * port_ref) :=
    match wire_positions A cc with
    | None => None
    | Some (i, j) =>
        let aa := Ar (fst (ru_lhs r)) in
        let ab := Ar (snd (ru_lhs r)) in
        let bi := bound_port_of_pos aa ab a1 a2 i in
        let bj := bound_port_of_pos aa ab a1 a2 j in
        match comb_resolve sc_cb bi, comb_resolve sc_cb bj with
        | Some qi, Some qj => Some (mk_link qi qj)
        | _, _ => None
        end
    end.

  (* The combined wire links of [N], one per wire connection of [r1] (resp.
     [r2]), deduplicated within each rule. [cwl_comb] is their concatenation,
     deduplicated ACROSS the two halves: a crossing component (an r1 wire
     connection and an r2 wire connection merged by an (a/b)-(c/d) link in [N])
     contributes the SAME combined link to both [cwl1_comb] and [cwl2_comb], so
     the cross-dedup yields exactly one copy per component — the
     order-independent wire-link multiset that both [sc_N12] and [sc_N21] carry
     (up to the [canon_rename] renaming). Without the cross-dedup, [cwl_comb]
     would double-count crossing links and the "both sides permute to
     [cwl_comb]" argument would fail on multiplicity. *)
  Local Definition cwl1_comb :=
    remove_dup_links (flat_map (fun cc : connection A =>
      match comb_wire_link a b r1 cc with
      | None => nil
      | Some l => l :: nil
      end) (ru_conn r1)).
  Local Definition cwl2_comb :=
    remove_dup_links (flat_map (fun cc : connection A =>
      match comb_wire_link c d r2 cc with
      | None => nil
      | Some l => l :: nil
      end) (ru_conn r2)).
  Local Definition cwl_comb := remove_dup_links (cwl1_comb ++ cwl2_comb).

  (* The wire-link block: [canon_rename] carries the [r1] wire links that survive
     the [c d] splice (plus the [r2] wire links materialized in [sc_N1]) to the
     [r2] wire links that survive the [a b] splice (plus the [r1] wire links
     materialized in [sc_N2]). *)
   (* [PROOF PLAN for [sc_wl_block] — executed in #94 S3 (2026-12-25).]
      REFINED (2026-12-18, after the hand-off probe — see
      tasks/proof_notes/59/S4/probe-wire-bridge.md): the original plan routed both
      sides through [cwl_comb]; the probe shows a single-splice resolution terminal
      can be a *hand-off*-bound port of the other rule, where the rewire freshens
      it but [comb_resolve] stops at it, so [cwl2s] (rewire-based) != [cwl2_comb]
      (combined-resolution-based) on such terminals. The DIRECT relation between
      the two splice orders still holds (both sides use *materialized* wire links,
      which account for freshening); the key tool is [bridge_ep] (above):
      [canon_rename] commutes with the rewire, undoing the freshening-base shift.
      Strategy:
        (A) map canon_rename cwl1s ~ (non-crossing part of wl1p)   [r1 wires]
        (B) map canon_rename wl2p  ~ cwl2s ++ (crossing part of wl1p) [r2 wires]
      then [sc_wl_block] by [Permutation_app] / [Permutation_app_comm], since
      [wl1p = (non-crossing wl1p) ++ (crossing wl1p)]. The per-connection
      wire-link bridge lemmas are proved from [bridge_ep] + the I3 mirrors
      ([sc_far_endpoint_sym], the sc_N1 mirror of [sc_far_endpoint]).
      [cwl_comb] / [cwl*_comb] / [comb_wire_link] above are superseded by this
      plan (kept for reference). Note: the [sc_wl_char_sym] mirror was removed
      as dead code (never used; sole cause of a red build).
      --- Original plan (superseded) ---
     Both sides permute to [cwl_comb] (the order-independent combined wire links
     of [N], banked above):
       (1) map canon_rename (cwl1s ++ wl2p) ~ cwl_comb
       (2) cwl2s ++ wl1p                 ~ cwl_comb
     and [sc_wl_block] follows by [Permutation_trans].
     The tool is the single-splice <-> combined-resolution bridge: the [r1]
     resolution in [sc_N2] (where [r2]'s wires are materialized as links) equals
     the combined resolution in [N] with the [r2] wire sub-chains collapsed, the
     terminal related by [rw2'e]. The crux is the far-endpoint compatibility:
       far_endpoint A sc_N2 p = Some e /\ e r1-wire-bound
       -> exists f, far_endpoint A N p = Some f /\ e = rw2'e f.
     Decomposing the link of [sc_N2] joining [p] and [e] against
     [sc_links_N2 : nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2]:
       - [map crw2' Lk2] (kept link rewired): PROVABLE. [p] is an [r1]-bound
         port (a/b, not c/d by [Hdisj]), so [rw2'e] is the identity on [p]'s
         preimage [p0]; hence [p = p0], [far_endpoint A N p = Some e0], and
         [e = rw2'e e0] with [f := e0].
       - [cfl2] (r2 fresh): [e] would be a fresh port (id > sc_M), contradicting
         [e] r1-wire-bound (id a or b < sc_M). DISCHARGE by id-range.
       - [wl2] (r2 wire link): the "crossing" case — [e] is the far endpoint of
         an [r2]-wire-bound port; [f] is that [r2]-wire-bound port and the [r2]
         wire partner chain must be walked. This is the remaining work. *)
  (* --- S15 scaffolding: crossing predicate and wl1p partition --- *)

  (* An r1 wire connection [c] is "crossing" when its materialized link in [N]
     is dropped from [cwl1s] (the [c d] main link, or incident to a [c d]
     wire-bound port). This is the negation of the [cwl1s] filter. *)
  Local Definition is_crossing_r1_conn (cc : connection A) : bool :=
    match wire_link A Ar N a b r1 cc with
    | None => false
    | Some l => is_main_main_link c d l
                || link_incident_wire_bound A Ar c d r2 l
    end.

  (* The raw (pre-dedup) partition of [wl1p] by crossing status. *)
  Local Definition wl1p_raw_nc :=
    flat_map (fun cc : connection A =>
      match is_crossing_r1_conn cc, wire_link A Ar sc_N2 a b r1 cc with
      | false, Some l => l :: nil
      | _, _ => nil
      end) (ru_conn r1).
  Local Definition wl1p_raw_x :=
    flat_map (fun cc : connection A =>
      match is_crossing_r1_conn cc, wire_link A Ar sc_N2 a b r1 cc with
      | true, Some l => l :: nil
      | _, _ => nil
      end) (ru_conn r1).
  Local Definition wl1p_nc := remove_dup_links wl1p_raw_nc.
  Local Definition wl1p_x  := remove_dup_links wl1p_raw_x.

  (* Mirror of [is_crossing_r1_conn] for [r2] connections: crossing
     when its materialized link in [N] is the [a b] main link or
     incident to an [a b] wire-bound port. *)
  Local Definition is_crossing_r2_conn (cc : connection A) : bool :=
    match wire_link A Ar N c d r2 cc with
    | None => false
    | Some l => is_main_main_link a b l
                || link_incident_wire_bound A Ar a b r1 l
    end.

  (**************************************************************************)
  (* #93 crux infrastructure — walk-level cross-resolution commutation.
     These lemmas build the crossing bridge [bridge_r2_x] that discharges
     [sc_wl_block]; see tasks/proof_notes/93/S1/proof-plan.md. *)
  (**************************************************************************)

  (* An [r1]-wire-bound port is an [a b] port, hence (by [Hdisj]) not a [c d]
     port, so it is not an [r2]-wire-bound port. (Mirror of [sc_f_not_r1wb].) *)
  Local Lemma sc_f_not_r2wb (f : port_ref) (Hwb : is_wire_bound_pos A Ar a b r1 f = true) :
    is_wire_bound_pos A Ar c d r2 f = false.
  Proof.
    destruct f as [fx fp].
    apply (is_wire_bound_pos_ab (fx, fp)) in Hwb.
    simpl in Hwb.
    destruct Hwb as [Hfa|Hfb].
    - subst fx.
      unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (a, fp)) as [i|] eqn:Hbp.
      { destruct (Nat.eqb a c) eqn:Hac.
        { apply (proj1 (Nat.eqb_eq a c)) in Hac. exfalso. apply (proj1 Hdisj). exact Hac. }
        destruct (Nat.eqb a d) eqn:Had.
        { apply (proj1 (Nat.eqb_eq a d)) in Had. exfalso. apply (proj1 (proj2 Hdisj)). exact Had. }
        unfold bound_pos_of in Hbp. rewrite Hac, Had in Hbp. simpl in Hbp. discriminate Hbp. }
      { reflexivity. }
    - subst fx.
      unfold is_wire_bound_pos.
      destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (b, fp)) as [i|] eqn:Hbp.
      { destruct (Nat.eqb b c) eqn:Hbc.
        { apply (proj1 (Nat.eqb_eq b c)) in Hbc. exfalso. apply (proj1 (proj2 (proj2 Hdisj))). exact Hbc. }
        destruct (Nat.eqb b d) eqn:Hbd.
        { apply (proj1 (Nat.eqb_eq b d)) in Hbd. exfalso. apply (proj2 (proj2 (proj2 Hdisj))). exact Hbd. }
        unfold bound_pos_of in Hbp. rewrite Hbc, Hbd in Hbp. simpl in Hbp. discriminate Hbp. }
      { reflexivity. }
  Qed.

  (* One [r1]-step of the [sc_N2] resolution of [p] (outside [c d]): the
     [sc_N2] far-endpoint is the [r2_jump] of the [N] far-endpoint [f] when [f]
     is [r2]-wire-bound (the crossing branch), else the rewired [f]. (Step form
     of [sc_far_endpoint].) *)
  Local Lemma scN2_step (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpc : fst p <> c) (Hpd : fst p <> d)
        (f : port_ref) (Hfe : far_endpoint A N p = Some f) :
    far_endpoint A sc_N2 p =
      if is_wire_bound_pos A Ar c d r2 f then r2_jump f else Some (rw2'e f).
  Proof.
    rewrite (sc_far_endpoint p Hp Hpc Hpd).
    rewrite Hfe. simpl. reflexivity.
  Qed.

  (* Mirror of [scN2_step] for the [sc_N1] [r2]-resolution (step form of
     [sc_far_endpoint_sym]). *)
  Local Lemma scN1_step (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpa : fst p <> a) (Hpb : fst p <> b)
        (f : port_ref) (Hfe : far_endpoint A N p = Some f) :
    far_endpoint A sc_N1 p =
      if is_wire_bound_pos A Ar a b r1 f then r1_jump f else Some (rw1e f).
  Proof.
    rewrite (sc_far_endpoint_sym p Hp Hpa Hpb).
    rewrite Hfe. simpl. reflexivity.
  Qed.

  (* The [r1]-segment of the combined walk from an [r1]-wire-bound start [p]:
     the maximal prefix following [r1] wire partners (the same step condition
     as [t_step] for [r1]). (Mirror of [r2seg].) *)
  Local Fixpoint r1seg (n : nat) (p : port_ref) : list port_ref :=
    match n with
    | 0 => nil
    | S n' =>
        match far_endpoint A N p with
        | None => p :: nil
        | Some e =>
            if is_wire_bound_pos A Ar a b r1 e then
              match wire_partner_of A Ar a b r1 e with
              | None => p :: nil
              | Some e' => p :: r1seg n' e'
              end
            else p :: nil
        end
    end.

  (* Prepending [f'] to the [r1]-segment [r1seg n e1'] (a [t_chain] from [e1'])
     yields a [t_chain] from [f'], provided [t_step f' = Some e1']. (Mirror of
     [r2seg_tc_cons].) *)
  Local Lemma r1seg_tc_cons (aa1 ab1 : nat) (f' e1' : port_ref) (l : list port_ref)
      (Hstep : t_step A Ar N a b r1 aa1 ab1 f' = Some e1')
      (Htc : t_chain A Ar N a b r1 aa1 ab1 e1' l) :
    t_chain A Ar N a b r1 aa1 ab1 f' (f' :: l).
  Proof.
    inversion Htc.
    { (* [tc_base]: [l = e1' :: nil]. *)
      apply (tc_cons A Ar N a b r1 aa1 ab1 f' e1' nil).
      { exact Hstep. }
      { exact (tc_base A Ar N a b r1 aa1 ab1 e1'). } }
    { (* [tc_cons]: [l = e1' :: b' :: tl]. *)
      apply (tc_cons A Ar N a b r1 aa1 ab1 f' e1' (b' :: tl)).
      { exact Hstep. }
      { apply (tc_cons A Ar N a b r1 aa1 ab1 e1' b' tl).
        { exact H. }
        { exact H0. } } }
  Qed.

  (* If [bs] is [r2]-wire-bound and the walk [comb_walk n bs] is non-empty, then
     the head of the [r2]-wire-bound filter of that walk is [bs] itself: [bs] is
     the first element of the walk and it passes the filter. (Mirror of
     [filter_comb_walk_head_is_start].) *)
  Local Lemma filter_comb_walk_head_is_start_r2 (n : nat) (bs : port_ref)
    (Hwb : is_wire_bound_pos A Ar c d r2 bs = true)
    (Hnl : comb_walk n bs <> nil) :
    exists h tl, filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n bs) = h :: tl
    /\ h = bs.
  Proof.
    generalize dependent bs.
    induction n as [|n' IH].
    { (* [n = 0]: [comb_walk 0 bs = nil], contradicting [Hnl]. *)
      intros bs Hwb Hnl.
      assert (Hnil : comb_walk 0 bs = nil). { cbn. reflexivity. }
      contradiction Hnl. }
    { (* [n = S n']: [comb_walk (S n') bs = bs :: rest]. *)
      intros bs Hwb Hnl.
      assert (Hdecomp : exists rest, comb_walk (S n') bs = bs :: rest).
      { cbn.
        destruct (far_endpoint A N bs) as [fe|].
        { destruct (is_wire_bound_pos A Ar a b r1 fe) eqn:Hfe_r1.
          { destruct (wire_partner_of A Ar a b r1 fe) as [fe'|].
            { exists (comb_walk n' fe'). reflexivity. }
            { exists nil. reflexivity. } }
          { destruct (is_wire_bound_pos A Ar c d r2 fe) eqn:Hfe_r2.
            { destruct (wire_partner_of A Ar c d r2 fe) as [fe'|].
              { exists (comb_walk n' fe'). reflexivity. }
              { exists nil. reflexivity. } }
            { exists nil. reflexivity. } } }
        { exists nil. reflexivity. } }
      destruct Hdecomp as [rest Hdecomp].
      assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk (S n') bs)
                   = bs :: filter (fun x => is_wire_bound_pos A Ar c d r2 x) rest).
      { rewrite Hdecomp. cbn. rewrite Hwb. simpl. reflexivity. }
      exists bs, (filter (fun x => is_wire_bound_pos A Ar c d r2 x) rest).
      split.
      { rewrite Hfilter. reflexivity. }
      { reflexivity. } }
  Qed.

  (* If [e] is [r2]-boundary ([is_bound_port c d]), then [e] is not [r1]-boundary
     ([is_bound_port a b]): a port sits at a single agent, and [c]/[d] are
     distinct from [a]/[b]. (Mirror of [sc_bound_r1_not_r2bound].) *)
  Local Lemma sc_bound_r2_not_r1bound (e : port_ref)
      (Hbp : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true) :
    is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false.
  Proof.
    unfold is_bound_port.
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i1|] eqn:Hbp1.
    { (* [e] r1-bound at position [i1]. *)
      unfold is_bound_port in Hbp.
      destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i2|] eqn:Hbp2.
      { pose proof (bound_pos_agent (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i1 Hbp1) as Hag1.
        pose proof (bound_pos_agent (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i2 Hbp2) as Hag2.
        destruct Hag1 as [Hfa|Hfb].
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc. }
          { exfalso. apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd. } }
        { destruct Hag2 as [Hfc|Hfd].
          { exfalso. apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc. }
          { exfalso. apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. } } }
      { simpl in Hbp. discriminate Hbp. } }
    { (* [e] not r1-bound. *)
      reflexivity. }
  Qed.

  (* Strengthened [r1seg_terminating]: the terminal far endpoint [f0] of the
     [r1]-segment [r1seg n' f'] is [r2]-wire-bound, and its [r2]-partner is
     [h0] (the first [r2]-wire-bound port of the combined walk [comb_walk n' f']).
     The r1-segment is the r1-prefix of the combined walk; since the combined
     walk reaches an r2-wb port and no r1-segment port is r2-wb, the walk must
     switch to r2 exactly at [f0]. (Mirror of [r2seg_terminating_r1].) *)
  Local Lemma r1seg_terminating_r2 (n' : nat) (f' : port_ref)
      (Hf'_r1wb : is_wire_bound_pos A Ar a b r1 f' = true)
      (h0 : port_ref) (tl0 : list port_ref)
      (Hhead : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f') = h0 :: tl0) :
    exists t2 f0,
      t_chain A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) f' (r1seg n' f')
      /\ t_last (r1seg n' f') = Some t2
      /\ t_step A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) t2 = None
      /\ far_endpoint A N t2 = Some f0
      /\ is_wire_bound_pos A Ar c d r2 f0 = true
      /\ wire_partner_of A Ar c d r2 f0 = Some h0.
  Proof.
    set (aa1 := Ar (fst (ru_lhs r1))).
    set (ab1 := Ar (snd (ru_lhs r1))).
    set (TC1 := fun (w : port_ref) (l : list port_ref) =>
                 t_chain A Ar N a b r1 aa1 ab1 w l).
    set (ST1 := fun (w : port_ref) =>
                 t_step A Ar N a b r1 aa1 ab1 w).
    revert f' Hf'_r1wb h0 tl0 Hhead.
    induction n' as [|n'' IH].
    { (* [n' = 0]: [comb_walk 0 f' = nil], filter = nil, contradicts [h0 :: tl0]. *)
      intros f' Hf'_r1wb h0 tl0 Hhead.
      assert (Hnil : comb_walk 0 f' = nil). { cbn. reflexivity. }
      rewrite Hnil in Hhead. simpl in Hhead. discriminate Hhead. }
    { (* [n' = S n''] *)
      intros f' Hf'_r1wb h0 tl0 Hhead.
      assert (Hf'_not_r2wb : is_wire_bound_pos A Ar c d r2 f' = false).
      { exact (sc_f_not_r2wb f' Hf'_r1wb). }
      destruct (far_endpoint A N f') as [e1|] eqn:Hfe.
      { (* [far_endpoint N f' = Some e1] *)
        destruct (is_wire_bound_pos A Ar c d r2 e1) eqn:He1_r2.
        { (* [e1 r2-wb]: the r1-segment is just [f']; [t2 = f'], [f0 = e1]. *)
          assert (Hseg : r1seg (S n'') f' = f' :: nil).
          { cbn. rewrite Hfe. cbn. rewrite (sc_f_not_r1wb e1 He1_r2). cbn. reflexivity. }
          exists f', e1.
          split. { rewrite Hseg. exact (tc_base A Ar N a b r1 aa1 ab1 f'). }
          split. { rewrite Hseg. simpl. reflexivity. }
          split.
          { (* [t_step N a b r1 f' = None]: [e1] is r2-wb, hence not r1-bound. *)
            change (t_step A Ar N a b r1 aa1 ab1 f' = None).
            unfold t_step. rewrite Hfe. cbn.
            assert (He1_r2bound : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e1 = true).
            { exact (wire_bound_implies_bound A Ar c d r2 e1 He1_r2). }
            assert (He1_not_r1bound : is_bound_port aa1 ab1 a b e1 = false).
            { exact (sc_bound_r2_not_r1bound e1 He1_r2bound). }
            rewrite He1_not_r1bound. cbn. reflexivity. }
          split. { exact Hfe. }
          split. { exact He1_r2. }
          (* [wire_partner_of c d r2 e1 = Some h0]. *)
          { (* [comb_walk (S n'') f' = f' :: comb_walk n'' e1'] where [e1' = r2-partner of e1]. *)
            destruct (wire_partner_of A Ar c d r2 e1) as [e1'|] eqn:Hwp_e1.
            { assert (Hcw : comb_walk (S n'') f' = f' :: comb_walk n'' e1').
              { rewrite (comb_walk_step n'' f').
                assert (Hnext : comb_next f' = Some e1').
                { unfold comb_next. rewrite Hfe. cbn.
                  rewrite (sc_f_not_r1wb e1 He1_r2). cbn. rewrite He1_r2. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                rewrite Hnext. cbn. reflexivity. }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk (S n'') f')
                           = filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n'' e1')).
              { rewrite Hcw. cbn. rewrite Hf'_not_r2wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead.
              assert (He1'_r2wb : is_wire_bound_pos A Ar c d r2 e1' = true).
              { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 e1 e1' He1_r2 Hwp_e1). }
              assert (Hwalk_nonnil : comb_walk n'' e1' <> nil).
              { intro Hnil. rewrite Hnil in Hhead. simpl in Hhead. discriminate Hhead. }
              pose proof (filter_comb_walk_head_is_start_r2 n'' e1' He1'_r2wb Hwalk_nonnil) as Hhead2.
              destruct Hhead2 as [h Hhead2c].
              destruct Hhead2c as [tl Hconj].
              destruct Hconj as [Hh_eq Hh_bs].
              rewrite Hh_eq in Hhead.
              injection Hhead as Hh_h0 Hh_tl.
              rewrite Hh_bs in Hh_h0.
              rewrite Hh_h0. reflexivity. }
            { (* [no r2 partner]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
              assert (Hcw : comb_walk (S n'') f' = f' :: nil).
              { rewrite (comb_walk_step n'' f').
                assert (Hnext : comb_next f' = None).
                { unfold comb_next. rewrite Hfe. cbn.
                  rewrite (sc_f_not_r1wb e1 He1_r2). cbn. rewrite He1_r2. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                rewrite Hnext. cbn. reflexivity. }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk (S n'') f') = nil).
              { rewrite Hcw. cbn. rewrite Hf'_not_r2wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } } }
        { (* [e1 not r2-wb] *)
          destruct (is_wire_bound_pos A Ar a b r1 e1) eqn:He1_r1.
          { (* [e1 r1-wb]: the r1-segment continues; [r1seg (S n'') f' = f' :: r1seg n'' e1']. *)
            destruct (wire_partner_of A Ar a b r1 e1) as [e1'|] eqn:Hwp_e1.
            { (* [e1' = r1-partner of e1] *)
              assert (Hseg : r1seg (S n'') f' = f' :: r1seg n'' e1').
              { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite Hwp_e1. cbn. reflexivity. }
              assert (He1'_r1wb : is_wire_bound_pos A Ar a b r1 e1' = true).
              { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 e1 e1' He1_r1 Hwp_e1). }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk (S n'') f')
                           = filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n'' e1')).
              { assert (Hcw : comb_walk (S n'') f' = f' :: comb_walk n'' e1').
                { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                rewrite Hcw. cbn. rewrite Hf'_not_r2wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead.
              pose proof (IH e1' He1'_r1wb h0 tl0 Hhead) as HIH.
              destruct HIH as [t2 [f0 [Htc2 [Hlast2 [Hstep2 [Hfe2 [Hf0_r2wb Hf0_partner]]]]]]].
              exists t2, f0.
              split.
              { (* [TC1 f' (f' :: r1seg n'' e1')] by [r1seg_tc_cons]. *)
                rewrite Hseg.
                assert (Hstep : t_step A Ar N a b r1 aa1 ab1 f' = Some e1').
                { simpl. unfold t_step. rewrite Hfe. cbn.
                  assert (He1_r1bound : is_bound_port aa1 ab1 a b e1 = true).
                  { exact (wire_bound_implies_bound A Ar a b r1 e1 He1_r1). }
                  rewrite He1_r1bound. cbn. rewrite Hwp_e1. cbn. reflexivity. }
                exact (r1seg_tc_cons aa1 ab1 f' e1' (r1seg n'' e1') Hstep Htc2). }
              split.
              { (* [t_last (f' :: r1seg n'' e1') = Some t2] *)
                rewrite Hseg.
                assert (Hne : r1seg n'' e1' <> nil).
                { intro H.
                  rewrite H in Htc2.
                  pose proof (t_chain_nonempty A Ar N a b r1 aa1 ab1 e1' nil Htc2) as Hnm.
                  apply Hnm. reflexivity. }
                assert (Hlast_cons : t_last (f' :: r1seg n'' e1') = t_last (r1seg n'' e1')).
                { exact (t_last_cons f' (r1seg n'' e1') Hne). }
                rewrite Hlast_cons. exact Hlast2. }
              split. { exact Hstep2. }
              split. { exact Hfe2. }
              split. { exact Hf0_r2wb. }
              exact Hf0_partner. }
            { (* [no r1 partner]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
              assert (Hcw : comb_walk (S n'') f' = f' :: nil).
              { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn.
                rewrite Hwp_e1. cbn. reflexivity. }
              assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk (S n'') f') = nil).
              { rewrite Hcw. cbn. rewrite Hf'_not_r2wb. simpl. reflexivity. }
              rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } }
          { (* [e1 neither r2 nor r1 wb]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
            assert (Hcw : comb_walk (S n'') f' = f' :: nil).
            { cbn. rewrite Hfe. cbn. rewrite He1_r1. cbn. rewrite He1_r2. cbn. reflexivity. }
            assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk (S n'') f') = nil).
            { rewrite Hcw. cbn. rewrite Hf'_not_r2wb. simpl. reflexivity. }
            rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } } }
      { (* [far_endpoint N f' = None]: [comb_walk (S n'') f' = f' :: nil], filter = nil, contradiction. *)
        assert (Hcw : comb_walk (S n'') f' = f' :: nil).
        { cbn. rewrite Hfe. cbn. reflexivity. }
        assert (Hfilter : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk (S n'') f') = nil).
        { rewrite Hcw. cbn. rewrite Hf'_not_r2wb. simpl. reflexivity. }
        rewrite Hfilter in Hhead. simpl in Hhead. discriminate Hhead. } }
  Qed.

  (* The r2-wire-bound (c/d) ports visited by the combined walk [comb_walk B p],
     in order, form a [t_chain] from their first element on [sc_N1]. An r1
     diversion is collapsed to the single r2 step that [sc_far_endpoint_sym] /
     [r1_jump] perform, and [rw1e] is the identity on c/d ports, so
     consecutive r2-wb ports are r2-successors on [sc_N1]. (Mirror of
     [comb_walk_r1_tchain].) *)
  Local Lemma comb_walk_r2_tchain (B : nat) :
    forall (p : port_ref) (l : list port_ref),
      l = filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk B p) ->
        l = nil \/ exists h tl, l = h :: tl /\
          t_chain A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) h (h :: tl).
  Proof.
    set (aa2 := Ar (fst (ru_lhs r2))).
    set (ab2 := Ar (snd (ru_lhs r2))).
    set (TC := fun (h : port_ref) (ll : list port_ref) =>
                t_chain A Ar sc_N1 c d r2 aa2 ab2 h ll).
    (* [rw1e] is the identity on an [r2]-boundary port (a [c]/[d] port). *)
    assert (Hrw_id : forall (f : port_ref),
              is_wire_bound_pos A Ar c d r2 f = true -> rw1e f = f).
    { intros f Hfwb.
      destruct f as [fx fp].
      destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (fx, fp)) as [i|] eqn:Hbp.
      { (* [(fx,fp)] is bound: a c/d port, so its agent is neither [a] nor [b]. *)
        assert (Hfbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (fx, fp) = true).
        { unfold is_bound_port. rewrite Hbp. simpl. reflexivity. }
        destruct (r2bound_cd_port (fx, fp) Hfbd) as [Hfc|Hfd2].
        { (* [fx = c] *)
          assert (Hfx_a : fx <> a). { intro H. apply (proj1 Hdisj). exact (eq_trans (eq_sym H) Hfc). }
          assert (Hfx_b : fx <> b). { intro H. apply (proj1 (proj2 (proj2 Hdisj))). exact (eq_trans (eq_sym H) Hfc). }
          unfold rw1e.
          exact (rewire_endpoint_fixed_net N a b r1 fx fp Hfx_a Hfx_b). }
        { (* [fx = d] *)
          assert (Hfx_a : fx <> a). { intro H. apply (proj1 (proj2 Hdisj)). exact (eq_trans (eq_sym H) Hfd2). }
          assert (Hfx_b : fx <> b). { intro H. apply (proj2 (proj2 (proj2 Hdisj))). exact (eq_trans (eq_sym H) Hfd2). }
          unfold rw1e.
          exact (rewire_endpoint_fixed_net N a b r1 fx fp Hfx_a Hfx_b). } }
      { (* [(fx,fp)] not bound: contradicts [is_wire_bound_pos = true]. *)
        assert (Hwbf : is_wire_bound_pos A Ar c d r2 (fx, fp) = false).
        { unfold is_wire_bound_pos. rewrite Hbp. simpl. reflexivity. }
        rewrite Hwbf in Hfwb. discriminate Hfwb. } }
    induction B as [|n' IH].
    { (* [B = 0]: [comb_walk 0 p = nil], so [l = filter ... nil = nil]. *)
      intros p l Hl.
      left.
      subst l. cbn. simpl. reflexivity. }
    { (* [B = S n'] *)
      intros p l Hl.
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { (* [far_endpoint N p = Some f] *)
        destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hfc.
        { (* [f] r2-wb: an r2 step. *)
          destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp.
          { (* [f' = r2 partner of f]: [comb_walk (S n') p = p :: comb_walk n' f']. *)
            assert (Hcw : comb_walk (S n') p = p :: comb_walk n' f').
            { rewrite (comb_walk_step n' p).
              assert (Hnext : comb_next p = Some f').
              { unfold comb_next. rewrite Hfe. cbn.
                rewrite (sc_f_not_r1wb f Hfc). cbn. rewrite Hfc. cbn. rewrite Hwp. cbn. reflexivity. }
              rewrite Hnext. cbn. reflexivity. }
            subst l. rewrite Hcw.
            destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
            { (* [p] r2-wb: [l = p :: filter ... (comb_walk n' f')]. *)
              simpl. rewrite Hpb. simpl.
              assert (HIM : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f') = nil
                          \/ exists h tl, filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f') = h :: tl
                             /\ TC h (h :: tl)).
              { apply (IH f' (filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f'))). reflexivity. }
              destruct HIM as [HMnil | Hex].
              { (* [filter = nil]: [l = p :: nil]. *)
                right. exists p, nil. split.
                { rewrite HMnil. simpl. reflexivity. }
                { exact (tc_base A Ar sc_N1 c d r2 aa2 ab2 p). } }
              { (* [filter = h0 :: tl0 /\ TC h0 (h0 :: tl0)]: [l = p :: h0 :: tl0]. *)
                destruct Hex as [h0 Hex2].
                destruct Hex2 as [tl0 Hconj].
                destruct Hconj as [Hhtl Htc].
                right. exists p, (h0 :: tl0). split.
                { rewrite Hhtl. simpl. reflexivity. }
                { (* [TC p (p :: h0 :: tl0)] by [tc_cons]: need [t_step sc_N1 p = Some h0]. *)
                  apply (tc_cons A Ar sc_N1 c d r2 aa2 ab2 p h0 tl0).
                  { (* [t_step sc_N1 p = Some h0]: show [t_step sc_N1 p = Some f'] and [h0 = f']. *)
                    (* [p] r2-wb: [fst p = c \/ fst p = d], [has_agent], [<> a], [<> b]. *)
                    assert (Hpb_bd : is_bound_port aa2 ab2 c d p = true).
                    { exact (wire_bound_implies_bound A Ar c d r2 p Hpb). }
                    assert (Hpecd : fst p = c \/ fst p = d). { exact (r2bound_cd_port p Hpb_bd). }
                    assert (Hage : has_agent A N (fst p)).
                    { unfold has_agent.
                      destruct Hpecd as [Hpc_|Hpd_].
                      { rewrite Hpc_. rewrite Hol3. intro Hc. discriminate Hc. }
                      { rewrite Hpd_. rewrite Hol4. intro Hc. discriminate Hc. } }
                    assert (Hpa : fst p <> a).
                    { destruct Hpecd as [Hpc_|Hpd_].
                      { rewrite Hpc_. intro H. apply (proj1 Hdisj). exact (eq_sym H). }
                      { rewrite Hpd_. intro H. apply (proj1 (proj2 Hdisj)). exact (eq_sym H). } }
                    assert (Hpb2 : fst p <> b).
                    { destruct Hpecd as [Hpc_|Hpd_].
                      { rewrite Hpc_. intro H. apply (proj1 (proj2 (proj2 Hdisj))). exact (eq_sym H). }
                      { rewrite Hpd_. intro H. apply (proj2 (proj2 (proj2 Hdisj))). exact (eq_sym H). } }
                    (* [f] r2-wb, so not r1-wb (disjoint rules). *)
                    assert (Hf_not_r1wb : is_wire_bound_pos A Ar a b r1 f = false).
                    { exact (sc_f_not_r1wb f Hfc). }
                    (* [far_endpoint sc_N1 p = Some f] (rw1e is identity on r2-wb f). *)
                    assert (Hfe2 : far_endpoint A sc_N1 p = Some f).
                    { pose proof (sc_far_endpoint_sym p Hage Hpa Hpb2) as HfeN_eq.
                      rewrite HfeN_eq.
                      rewrite Hfe. rewrite Hf_not_r1wb. simpl.
                      rewrite (Hrw_id f Hfc). simpl. reflexivity. }
                    (* [t_step sc_N1 p = Some f']. *)
                    assert (Hstep_p : t_step A Ar sc_N1 c d r2 aa2 ab2 p = Some f').
                    { unfold t_step.
                      rewrite Hfe2.
                      assert (Hf_bd : is_bound_port aa2 ab2 c d f = true).
                      { exact (wire_bound_implies_bound A Ar c d r2 f Hfc). }
                      rewrite Hf_bd. simpl.
                      rewrite Hwp. simpl. reflexivity. }
                    (* [h0 = f']: the head of [filter ... (comb_walk n' f')] is [f'],
                       since [f'] is r2-wb and is the head of the non-nil walk. *)
                    assert (Hh0 : h0 = f').
                    { (* [f'] is r2-wb (partner of r2-wb [f]). *)
                      assert (Hf'_wb : is_wire_bound_pos A Ar c d r2 f' = true).
                      { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f' Hfc Hwp). }
                      (* [comb_walk n' f'] is non-nil (its filter is [h0 :: tl0]). *)
                      assert (Hwalk_nonnil : comb_walk n' f' <> nil).
                      { intro Hnil. rewrite Hnil in Hhtl. simpl in Hhtl. discriminate Hhtl. }
                      (* The head of the filter is [f']. *)
                      pose proof (filter_comb_walk_head_is_start_r2 n' f' Hf'_wb Hwalk_nonnil) as Hhead.
                      destruct Hhead as [h Hhead2].
                      destruct Hhead2 as [tl Hconj].
                      destruct Hconj as [Hh_eq Hh_bs].
                      rewrite Hh_eq in Hhtl.
                      injection Hhtl as Hh_h0 Hh_tl.
                      rewrite Hh_bs in Hh_h0.
                      exact (eq_sym Hh_h0). }
                    rewrite Hh0.
                    exact Hstep_p. }
                  { exact Htc. } } } }
            { (* [p] not r2-wb: [l = filter ... (comb_walk n' f')]. *)
              simpl. rewrite Hpb. simpl.
              apply (IH f' (filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f'))).
              reflexivity. } }
          { (* [no r2 partner]: [comb_walk (S n') p = p :: nil]. *)
            assert (Hcw : comb_walk (S n') p = p :: nil).
            { rewrite (comb_walk_step n' p).
              assert (Hnext : comb_next p = None).
              { unfold comb_next. rewrite Hfe. cbn.
                rewrite (sc_f_not_r1wb f Hfc). cbn. rewrite Hfc. cbn. rewrite Hwp. cbn. reflexivity. }
              rewrite Hnext. cbn. reflexivity. }
            subst l. rewrite Hcw.
            destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
            { right. exists p, nil. split.
              { simpl. rewrite Hpb. simpl. reflexivity. }
              { exact (tc_base A Ar sc_N1 c d r2 aa2 ab2 p). } }
            { left.
              simpl. rewrite Hpb. simpl. reflexivity. } } }
        { (* [f] not r2-wb *)
          destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hfb.
          { (* [f] r1-wb: an r1 diversion (B1). *)
            destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp2.
            { (* [f' = r1 partner of f]: [comb_walk (S n') p = p :: comb_walk n' f']. *)
              assert (Hcw : comb_walk (S n') p = p :: comb_walk n' f').
              { rewrite (comb_walk_step n' p).
                assert (Hnext : comb_next p = Some f').
                { unfold comb_next. rewrite Hfe. cbn.
                  rewrite Hfb. cbn. rewrite Hwp2. cbn. reflexivity. }
                rewrite Hnext. cbn. reflexivity. }
              subst l. rewrite Hcw.
              destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
              { (* [p] r2-wb: [l = p :: filter ... (comb_walk n' f')]. *)
                simpl. rewrite Hpb. simpl.
                assert (HIM : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f') = nil
                            \/ exists h tl, filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f') = h :: tl
                               /\ TC h (h :: tl)).
                { apply (IH f' (filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f'))). reflexivity. }
                destruct HIM as [HMnil | Hex].
                { (* [filter = nil]: [l = p :: nil]. *)
                  right. exists p, nil. split.
                  { rewrite HMnil. simpl. reflexivity. }
                  { exact (tc_base A Ar sc_N1 c d r2 aa2 ab2 p). } }
                { (* [filter = h0 :: tl0 /\ TC h0 (h0 :: tl0)]: [l = p :: h0 :: tl0]. *)
                  destruct Hex as [h0 Hex2].
                  destruct Hex2 as [tl0 Hconj].
                  destruct Hconj as [Hhtl Htc].
                  right. exists p, (h0 :: tl0). split.
                  { rewrite Hhtl. simpl. reflexivity. }
                  { (* [TC p (p :: h0 :: tl0)] by [tc_cons]: need [t_step sc_N1 p = Some h0]. *)
                    apply (tc_cons A Ar sc_N1 c d r2 aa2 ab2 p h0 tl0).
                    { (* [t_step sc_N1 p = Some h0]: the r1 diversion collapses to an r2 step. *)
                      (* [p] r2-wb: [fst p = c \/ fst p = d], [has_agent], [<> a], [<> b]. *)
                      assert (Hpb_bd : is_bound_port aa2 ab2 c d p = true).
                      { exact (wire_bound_implies_bound A Ar c d r2 p Hpb). }
                      assert (Hpecd : fst p = c \/ fst p = d). { exact (r2bound_cd_port p Hpb_bd). }
                      assert (Hage : has_agent A N (fst p)).
                      { unfold has_agent.
                        destruct Hpecd as [Hpc_|Hpd_].
                        { rewrite Hpc_. rewrite Hol3. intro Hc. discriminate Hc. }
                        { rewrite Hpd_. rewrite Hol4. intro Hc. discriminate Hc. } }
                      assert (Hpa : fst p <> a).
                      { destruct Hpecd as [Hpc_|Hpd_].
                        { rewrite Hpc_. intro H. apply (proj1 Hdisj). exact (eq_sym H). }
                        { rewrite Hpd_. intro H. apply (proj1 (proj2 Hdisj)). exact (eq_sym H). } }
                      assert (Hpb2 : fst p <> b).
                      { destruct Hpecd as [Hpc_|Hpd_].
                        { rewrite Hpc_. intro H. apply (proj1 (proj2 (proj2 Hdisj))). exact (eq_sym H). }
                        { rewrite Hpd_. intro H. apply (proj2 (proj2 (proj2 Hdisj))). exact (eq_sym H). } }
                      (* [far_endpoint sc_N1 p = r1_jump f = r1res f']. *)
                      pose proof (sc_far_endpoint_sym p Hage Hpa Hpb2) as HfeN_eq.
                      unfold t_step.
                      rewrite HfeN_eq.
                      rewrite Hfe. rewrite Hfb. simpl.
                      unfold r1_jump. rewrite Hwp2. simpl.
                      (* [f'] is r1-wb (r1 partner of r1-wb [f]). *)
                      assert (Hf'_r1wb : is_wire_bound_pos A Ar a b r1 f' = true).
                      { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f' Hfb Hwp2). }
                      (* The r1-segment [r1seg n' f'] is a terminating r1 t_chain from [f']
                         whose terminal far endpoint [f0] is r2-wb with r2-partner [h0]. *)
                      pose proof (r1seg_terminating_r2 n' f' Hf'_r1wb h0 tl0 Hhtl) as Hseg_term.
                      destruct Hseg_term as [t2 [f0 [Htc2 [Hlast2 [Hstep2 [Hfe2 [Hf0_r2wb Hf0_partner]]]]]]].
                      (* [f0] is r2-wb, hence r2-bound and not r1-bound. *)
                      assert (Hf0_r2bound : is_bound_port aa2 ab2 c d f0 = true).
                      { exact (wire_bound_implies_bound A Ar c d r2 f0 Hf0_r2wb). }
                      assert (Hf0_not_r1bound : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f0 = false).
                      { exact (sc_bound_r2_not_r1bound f0 Hf0_r2bound). }
                      (* [length (r1seg n' f') <= sc_bb1]. *)
                      pose proof (t_chain_terminating_len_bound A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1)))
                                 (proj1 Hap_ab) Hc1 f' (r1seg n' f') t2 Htc2 Hlast2 Hstep2 Hf'_r1wb) as Hlen2.
                      (* [r1res f' = Some f0]. *)
                      pose proof (t_chain_terminating_resolves_ho A Ar N a b r1 sc_bb1 f' t2 (r1seg n' f') f0
                                 Htc2 Hlast2 Hstep2 Hfe2 Hf0_not_r1bound Hlen2) as Hr1res.
                      unfold r1res. rewrite Hr1res. simpl.
                      (* [f0] is r2-bound with r2-partner [h0]. *)
                      rewrite Hf0_r2bound. simpl.
                      exact Hf0_partner. }
                    { exact Htc. } } } }
              { (* [p] not r2-wb: [l = filter ... (comb_walk n' f')]. *)
                simpl. rewrite Hpb. simpl.
                apply (IH f' (filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f'))).
                reflexivity. } }
            { (* [no r1 partner]: [comb_walk (S n') p = p :: nil]. *)
              assert (Hcw : comb_walk (S n') p = p :: nil).
              { rewrite (comb_walk_step n' p).
                assert (Hnext : comb_next p = None).
                { unfold comb_next. rewrite Hfe. cbn.
                  rewrite Hfb. cbn. rewrite Hwp2. cbn. reflexivity. }
                rewrite Hnext. cbn. reflexivity. }
              subst l. rewrite Hcw.
              destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
              { right. exists p, nil. split.
                { simpl. rewrite Hpb. simpl. reflexivity. }
                { exact (tc_base A Ar sc_N1 c d r2 aa2 ab2 p). } }
              { left.
                simpl. rewrite Hpb. simpl. reflexivity. } } }
          { (* [f] not r1-wb: [comb_walk (S n') p = p :: nil]. *)
            assert (Hcw : comb_walk (S n') p = p :: nil).
            { rewrite (comb_walk_step n' p).
              assert (Hnext : comb_next p = None).
              { unfold comb_next. rewrite Hfe. cbn.
                rewrite Hfb. cbn. rewrite Hfc. cbn. reflexivity. }
              rewrite Hnext. cbn. reflexivity. }
            subst l. rewrite Hcw.
            destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
            { right. exists p, nil. split.
              { simpl. rewrite Hpb. simpl. reflexivity. }
              { exact (tc_base A Ar sc_N1 c d r2 aa2 ab2 p). } }
            { left.
              simpl. rewrite Hpb. simpl. reflexivity. } } } }
      { (* [far_endpoint N p = None]: [comb_walk (S n') p = p :: nil]. *)
        assert (Hcw : comb_walk (S n') p = p :: nil).
        { rewrite (comb_walk_step n' p).
          assert (Hnext : comb_next p = None).
          { unfold comb_next. rewrite Hfe. cbn. reflexivity. }
          rewrite Hnext. cbn. reflexivity. }
        subst l. rewrite Hcw.
        destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
        { (* [p] r2-wb: [l = p :: nil]. *)
          right. exists p, nil. split.
          { simpl. rewrite Hpb. simpl. reflexivity. }
          { exact (tc_base A Ar sc_N1 c d r2 aa2 ab2 p). } }
        { (* [p] not r2-wb: [l = nil]. *)
          left.
          simpl. rewrite Hpb. simpl. reflexivity. } } }
  Qed.

  (* --- Strengthened per-leg bridges for the cross-resolution crux (#93/#94).
     The lemmas below strengthen [comb_walk_r1_tchain]: under a
     [comb_resolve] success premise, the r1-wire-bound filter of a combined
     walk is not only a [t_chain] on [sc_N2] but a *terminating* one, whose
     last port has [sc_N2]-far-endpoint [rw2'e e] for the combined terminal
     [e].  The three step helpers isolate the cases of the induction. *)

  Local Lemma rw2e_id_r1wb (f : port_ref)
    (Hfwb : is_wire_bound_pos A Ar a b r1 f = true) : rw2'e f = f.
  Proof.
    destruct f as [fx fp].
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (fx, fp)) as [i|] eqn:Hbp.
    - assert (Hbd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (fx, fp) = true).
      { unfold is_bound_port. rewrite Hbp. reflexivity. }
      destruct (r1bound_ab_port (fx, fp) Hbd) as [Hfa|Hfb]; simpl in *.
      + assert (Hxc : fx <> c). { intro H. subst fx. apply (proj1 Hdisj). exact H. }
        assert (Hxd : fx <> d). { intro H. subst fx. apply (proj1 (proj2 Hdisj)). exact H. }
        unfold rw2'e. exact (rewire_endpoint_fixed_net N c d r2 fx fp Hxc Hxd).
      + assert (Hxc : fx <> c). { intro H. subst fx. apply (proj1 (proj2 (proj2 Hdisj))). exact H. }
        assert (Hxd : fx <> d). { intro H. subst fx. apply (proj2 (proj2 (proj2 Hdisj))). exact H. }
        unfold rw2'e. exact (rewire_endpoint_fixed_net N c d r2 fx fp Hxc Hxd).
    - assert (Hwbf : is_wire_bound_pos A Ar a b r1 (fx, fp) = false).
      { unfold is_wire_bound_pos. rewrite Hbp. reflexivity. }
      rewrite Hwbf in Hfwb. discriminate Hfwb.
  Qed.

  Local Lemma filter_comb_walk_head_is_start_r1 (n : nat) (bs : port_ref)
    (Hwb : is_wire_bound_pos A Ar a b r1 bs = true)
    (Hnl : comb_walk n bs <> nil) :
    exists (h : port_ref) (tl : list port_ref),
      filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n bs) = h :: tl /\ h = bs.
  Proof.
    destruct n as [|n'].
    - simpl in Hnl. contradiction.
    - rewrite (comb_walk_step n' bs).
      destruct (comb_next bs) as [e'|] eqn:Hnext.
      + exists bs, (filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n' e')).
        split.
        * simpl. rewrite Hwb. reflexivity.
        * reflexivity.
      + exists bs, nil. split.
        * simpl. rewrite Hwb. reflexivity.
        * reflexivity.
  Qed.

  Local Lemma scN2_direct_tstep (p f f' : port_ref)
    (Hpb : is_wire_bound_pos A Ar a b r1 p = true)
    (Hfe : far_endpoint A N p = Some f)
    (Hfb : is_wire_bound_pos A Ar a b r1 f = true)
    (Hwp : wire_partner_of A Ar a b r1 f = Some f') :
    t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p = Some f'.
  Proof.
    assert (Hpb_bd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b p = true).
    { exact (wire_bound_implies_bound A Ar a b r1 p Hpb). }
    destruct (r1bound_ab_port p Hpb_bd) as [Hpa|Hpb2]; simpl in *.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpa. exact Ha. }
      assert (Hpc : fst p <> c). { rewrite Hpa. exact (proj1 Hdisj). }
      assert (Hpd : fst p <> d). { rewrite Hpa. exact (proj1 (proj2 Hdisj)). }
      assert (Hfe2 : far_endpoint A sc_N2 p = Some f).
      { rewrite (sc_far_endpoint p Hage Hpc Hpd). rewrite Hfe.
        rewrite (sc_f_not_r2wb f Hfb). simpl.
        rewrite (rw2e_id_r1wb f Hfb). reflexivity. }
      unfold t_step. rewrite Hfe2.
      rewrite (wire_bound_implies_bound A Ar a b r1 f Hfb). rewrite Hwp. reflexivity.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpb2. exact Hb. }
      assert (Hpc : fst p <> c). { rewrite Hpb2. exact (proj1 (proj2 (proj2 Hdisj))). }
      assert (Hpd : fst p <> d). { rewrite Hpb2. exact (proj2 (proj2 (proj2 Hdisj))). }
      assert (Hfe2 : far_endpoint A sc_N2 p = Some f).
      { rewrite (sc_far_endpoint p Hage Hpc Hpd). rewrite Hfe.
        rewrite (sc_f_not_r2wb f Hfb). simpl.
        rewrite (rw2e_id_r1wb f Hfb). reflexivity. }
      unfold t_step. rewrite Hfe2.
      rewrite (wire_bound_implies_bound A Ar a b r1 f Hfb). rewrite Hwp. reflexivity.
  Qed.

  Local Lemma scN2_diversion_tstep (n' : nat) (p f f' h : port_ref) (tl : list port_ref)
    (Hpb : is_wire_bound_pos A Ar a b r1 p = true)
    (Hfe : far_endpoint A N p = Some f)
    (Hfc : is_wire_bound_pos A Ar c d r2 f = true)
    (Hwp : wire_partner_of A Ar c d r2 f = Some f')
    (Hfilt : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk n' f') = h :: tl) :
    t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p = Some h.
  Proof.
    assert (Hf'_r2wb : is_wire_bound_pos A Ar c d r2 f' = true).
    { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f' Hfc Hwp). }
    destruct (r2seg_terminating_r1 n' f' Hf'_r2wb h tl Hfilt)
      as [t2 [f0 [Htc2 [Hlast2 [Hstep2 [Hfe2 [Hf0_r1wb Hf0_partner]]]]]]].
    assert (Hlen2 : length (r2seg n' f') <= sc_bb2).
    { unfold sc_bb2.
      exact (t_chain_terminating_len_bound A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2)))
               (proj1 Hap_cd) Hc2 f' (r2seg n' f') t2 Htc2 Hlast2 Hstep2 Hf'_r2wb). }
    assert (Hf0_not_r2bound : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f0 = false).
    { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f0) eqn:Hbnd.
      - exfalso. rewrite (sc_bound_r2_not_r1wb f0 Hbnd) in Hf0_r1wb. discriminate Hf0_r1wb.
      - reflexivity. }
    assert (Hr2res : r2res f' = Some f0).
    { unfold r2res, sc_bb2.
      exact (t_chain_terminating_resolves_ho A Ar N c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
               f' t2 (r2seg n' f') f0 Htc2 Hlast2 Hstep2 Hfe2 Hf0_not_r2bound Hlen2). }
    assert (Hpb_bd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b p = true).
    { exact (wire_bound_implies_bound A Ar a b r1 p Hpb). }
    destruct (r1bound_ab_port p Hpb_bd) as [Hpa|Hpb2]; simpl in *.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpa. exact Ha. }
      assert (Hpc : fst p <> c). { rewrite Hpa. exact (proj1 Hdisj). }
      assert (Hpd : fst p <> d). { rewrite Hpa. exact (proj1 (proj2 Hdisj)). }
      assert (Hfe_sc : far_endpoint A sc_N2 p = Some f0).
      { rewrite (sc_far_endpoint p Hage Hpc Hpd). rewrite Hfe. rewrite Hfc. simpl.
        unfold r2_jump. rewrite Hwp. simpl. exact Hr2res. }
      unfold t_step. rewrite Hfe_sc.
      rewrite (wire_bound_implies_bound A Ar a b r1 f0 Hf0_r1wb). exact Hf0_partner.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpb2. exact Hb. }
      assert (Hpc : fst p <> c). { rewrite Hpb2. exact (proj1 (proj2 (proj2 Hdisj))). }
      assert (Hpd : fst p <> d). { rewrite Hpb2. exact (proj2 (proj2 (proj2 Hdisj))). }
      assert (Hfe_sc : far_endpoint A sc_N2 p = Some f0).
      { rewrite (sc_far_endpoint p Hage Hpc Hpd). rewrite Hfe. rewrite Hfc. simpl.
        unfold r2_jump. rewrite Hwp. simpl. exact Hr2res. }
      unfold t_step. rewrite Hfe_sc.
      rewrite (wire_bound_implies_bound A Ar a b r1 f0 Hf0_r1wb). exact Hf0_partner.
  Qed.

  Local Lemma scN2_stop (p e : port_ref)
    (Hpb : is_wire_bound_pos A Ar a b r1 p = true)
    (Hfe : far_endpoint A N p = Some e)
    (He1 : is_wire_bound_pos A Ar a b r1 e = false)
    (He2 : is_wire_bound_pos A Ar c d r2 e = false) :
    far_endpoint A sc_N2 p = Some (rw2'e e) /\
    t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p = None.
  Proof.
    assert (Hpeab : fst p = a \/ fst p = b).
    { exact (r1bound_ab_port p (wire_bound_implies_bound A Ar a b r1 p Hpb)). }
    assert (Hage : has_agent A N (fst p)).
    { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. exact Ha. - rewrite Hpb2. exact Hb. }
    assert (Hpc : fst p <> c).
    { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. exact (proj1 Hdisj). - rewrite Hpb2. exact (proj1 (proj2 (proj2 Hdisj))). }
    assert (Hpd : fst p <> d).
    { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. exact (proj1 (proj2 Hdisj)). - rewrite Hpb2. exact (proj2 (proj2 (proj2 Hdisj))). }
    assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e e)).
    { rewrite (sc_far_endpoint p Hage Hpc Hpd). rewrite Hfe. rewrite He2. reflexivity. }
    split. { exact Hfe_sc. }
    unfold t_step. rewrite Hfe_sc.
    destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e e)) eqn:Hbd.
    - assert (He_eq : rw2'e e = e).
      { symmetry. apply (rw2'e_inj e (rw2'e e)). reflexivity.
        destruct (r1bound_ab_port (rw2'e e) Hbd) as [Hq|Hq]; simpl in *.
        - rewrite Hq. exact (abcd_le_scM a Ha).
        - rewrite Hq. exact (abcd_le_scM b Hb). }
      rewrite He_eq.
      destruct (wire_partner_of A Ar a b r1 e) eqn:Hwp.
      + pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e p0 Hwp) as Hw.
        rewrite He1 in Hw. discriminate Hw.
      + reflexivity.
    - reflexivity.
  Qed.

  Local Lemma t_chain_head_r2 (bs : port_ref) (l : list port_ref)
    (Htc : t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bs l) :
    exists tl, l = bs :: tl.
  Proof.
    inversion Htc as [|b' tl Hstep Htc']; subst.
    - exists nil. reflexivity.
    - exists (b' :: tl). reflexivity.
  Qed.

  (* When a combined walk from an [r2]-wire-bound start has no [r1]-wire-bound
     element, it is exactly an [r2] [t_chain] in [N], ending at the combined
     terminal. *)
  Local Lemma comb_walk_pure_r2 (B : nat) (f' e : port_ref)
    (Hf' : is_wire_bound_pos A Ar c d r2 f' = true)
    (Hfilt : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk B f') = nil)
    (Hres : comb_resolve B f' = Some e) :
    exists bl, t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) f' (comb_walk B f')
      /\ t_last (comb_walk B f') = Some bl
      /\ far_endpoint A N bl = Some e
      /\ t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bl = None.
  Proof.
    revert f' e Hf' Hfilt Hres.
    induction B as [|n' IH]; intros f' e Hf' Hfilt Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N f') as [f|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hfb.
        * destruct (wire_partner_of A Ar a b r1 f) as [f''|] eqn:Hwp.
          -- assert (Hres' : comb_resolve n' f'' = Some e).
             { simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. exact Hres. }
             exfalso.
             assert (Hcw : comb_walk (S n') f' = f' :: comb_walk n' f'').
             { rewrite (comb_walk_step n' f').
               assert (Hnext : comb_next f' = Some f'').
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hwp. reflexivity. }
               rewrite Hnext. reflexivity. }
             rewrite Hcw in Hfilt. simpl in Hfilt.
             rewrite (sc_f_not_r1wb f' Hf') in Hfilt. simpl in Hfilt.
             assert (Hf''_wb : is_wire_bound_pos A Ar a b r1 f'' = true).
             { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f'' Hfb Hwp). }
             assert (Hnl : comb_walk n' f'' <> nil).
             { destruct n' as [|n'']. - simpl in Hres'. discriminate Hres'. - apply comb_walk_S_nonnil. }
             destruct (filter_comb_walk_head_is_start_r1 n' f'' Hf''_wb Hnl)
               as [h [tl [Hh_eq _]]].
             rewrite Hh_eq in Hfilt. discriminate Hfilt.
          -- simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. discriminate Hres.
        * destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hfc.
          -- destruct (wire_partner_of A Ar c d r2 f) as [f''|] eqn:Hwp.
             ++ assert (Hres' : comb_resolve n' f'' = Some e).
                { simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. exact Hres. }
                assert (Hcw : comb_walk (S n') f' = f' :: comb_walk n' f'').
                { rewrite (comb_walk_step n' f').
                  assert (Hnext : comb_next f' = Some f'').
                  { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. simpl. rewrite Hwp. reflexivity. }
                  rewrite Hnext. reflexivity. }
                rewrite Hcw in Hfilt. simpl in Hfilt.
                rewrite (sc_f_not_r1wb f' Hf') in Hfilt. simpl in Hfilt.
                assert (Hf''_wb : is_wire_bound_pos A Ar c d r2 f'' = true).
                { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f'' Hfc Hwp). }
                destruct (IH f'' e Hf''_wb Hfilt Hres') as [bl [Htc [Hlast [Hfe_bl Hstep_bl]]]].
                destruct (t_chain_head_r2 f'' (comb_walk n' f'') Htc) as [tl0 Hhead].
                rewrite Hhead in Htc, Hlast.
                exists bl. split.
                --- rewrite Hcw. rewrite Hhead.
                    apply (tc_cons A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) f' f'' tl0).
                    +++ unfold t_step. rewrite Hfe. simpl.
                        rewrite (wire_bound_implies_bound A Ar c d r2 f Hfc). rewrite Hwp. reflexivity.
                    +++ exact Htc.
                --- split.
                    +++ rewrite Hcw. rewrite Hhead.
                        rewrite (t_last_cons f' (f'' :: tl0) (cons_ne_nil f'' tl0)). exact Hlast.
                    +++ split. { exact Hfe_bl. } { exact Hstep_bl. }
             ++ simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. discriminate Hres.
          -- assert (He_eq : e = f).
             { simpl in Hres. rewrite Hfe, Hfb, Hfc in Hres. injection Hres as Heq. symmetry. exact Heq. }
             subst e.
             assert (Hcw : comb_walk (S n') f' = f' :: nil).
             { rewrite (comb_walk_step n' f').
               assert (Hnext : comb_next f' = None).
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. reflexivity. }
               rewrite Hnext. reflexivity. }
             exists f'. split.
             ** rewrite Hcw. exact (tc_base A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) f').
             ** split. { rewrite Hcw. reflexivity. }
                split. { exact Hfe. }
                unfold t_step. rewrite Hfe.
                destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbd.
                ++ destruct (wire_partner_of A Ar c d r2 f) eqn:Hwp.
                   { pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 f p Hwp) as Hw.
                     rewrite Hfc in Hw. discriminate Hw. }
                   { reflexivity. }
                ++ reflexivity.
      + simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  (* Mirrors of the [r1]-bridge helpers, swapping [r1 <-> r2],
     [a b <-> c d], [sc_N2 <-> sc_N1], [rw2'e <-> rw1e]. *)
  Local Lemma rw1e_id_r2wb (f : port_ref)
    (Hfwb : is_wire_bound_pos A Ar c d r2 f = true) : rw1e f = f.
  Proof.
    destruct f as [fx fp].
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (fx, fp)) as [i|] eqn:Hbp.
    - assert (Hbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (fx, fp) = true).
      { unfold is_bound_port. rewrite Hbp. reflexivity. }
      destruct (r2bound_cd_port (fx, fp) Hbd) as [Hfc|Hfd]; simpl in *.
      + assert (Hxa : fx <> a). { rewrite Hfc. intro H. apply (proj1 Hdisj). symmetry. exact H. }
        assert (Hxb : fx <> b). { rewrite Hfc. intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H. }
        unfold rw1e. exact (rewire_endpoint_fixed_net N a b r1 fx fp Hxa Hxb).
      + assert (Hxa : fx <> a). { rewrite Hfd. intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H. }
        assert (Hxb : fx <> b). { rewrite Hfd. intro H. apply (proj2 (proj2 (proj2 Hdisj))). symmetry. exact H. }
        unfold rw1e. exact (rewire_endpoint_fixed_net N a b r1 fx fp Hxa Hxb).
    - assert (Hwbf : is_wire_bound_pos A Ar c d r2 (fx, fp) = false).
      { unfold is_wire_bound_pos. rewrite Hbp. reflexivity. }
      rewrite Hwbf in Hfwb. discriminate Hfwb.
  Qed.

  Local Lemma rw1e_id_of_not_bound (e : port_ref)
    (Hbd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false) : rw1e e = e.
  Proof.
    destruct e as [x p].
    assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, p) = None).
    { unfold is_bound_port in Hbd. destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, p)) as [i|].
      - discriminate Hbd.
      - reflexivity. }
    unfold rw1e, rewire_endpoint.
    destruct (Nat.eqb x a) eqn:Hxa.
    - destruct ((1 <=? p) && (p <=? Ar (fst (ru_lhs r1)))) eqn:Hr.
      + exfalso. unfold bound_pos_of in Hbp. rewrite Hxa, Hr in Hbp. discriminate Hbp.
      + reflexivity.
    - destruct (Nat.eqb x b) eqn:Hxb.
      + destruct ((1 <=? p) && (p <=? Ar (snd (ru_lhs r1)))) eqn:Hr.
        * exfalso. unfold bound_pos_of in Hbp. rewrite Hxa, Hxb, Hr in Hbp. discriminate Hbp.
        * reflexivity.
      + reflexivity.
  Qed.

  Local Lemma scN1_direct_tstep (p f f' : port_ref)
    (Hpb : is_wire_bound_pos A Ar c d r2 p = true)
    (Hfe : far_endpoint A N p = Some f)
    (Hfb : is_wire_bound_pos A Ar c d r2 f = true)
    (Hwp : wire_partner_of A Ar c d r2 f = Some f') :
    t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p = Some f'.
  Proof.
    assert (Hpb_bd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d p = true).
    { exact (wire_bound_implies_bound A Ar c d r2 p Hpb). }
    destruct (r2bound_cd_port p Hpb_bd) as [Hpc|Hpd2]; simpl in *.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpc. exact Hc. }
      assert (Hpa : fst p <> a). { rewrite Hpc. intro H. apply (proj1 Hdisj). symmetry. exact H. }
      assert (Hpb2 : fst p <> b). { rewrite Hpc. intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H. }
      assert (Hfe2 : far_endpoint A sc_N1 p = Some f).
      { rewrite (scN1_step p Hage Hpa Hpb2 f Hfe).
        rewrite (sc_f_not_r1wb f Hfb). simpl.
        rewrite (rw1e_id_r2wb f Hfb). reflexivity. }
      unfold t_step. rewrite Hfe2.
      rewrite (wire_bound_implies_bound A Ar c d r2 f Hfb). rewrite Hwp. reflexivity.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpd2. exact Hd. }
      assert (Hpa : fst p <> a). { rewrite Hpd2. intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H. }
      assert (Hpb2 : fst p <> b). { rewrite Hpd2. intro H. apply (proj2 (proj2 (proj2 Hdisj))). symmetry. exact H. }
      assert (Hfe2 : far_endpoint A sc_N1 p = Some f).
      { rewrite (scN1_step p Hage Hpa Hpb2 f Hfe).
        rewrite (sc_f_not_r1wb f Hfb). simpl.
        rewrite (rw1e_id_r2wb f Hfb). reflexivity. }
      unfold t_step. rewrite Hfe2.
      rewrite (wire_bound_implies_bound A Ar c d r2 f Hfb). rewrite Hwp. reflexivity.
  Qed.

  Local Lemma scN1_diversion_tstep (n' : nat) (p f f' h : port_ref) (tl : list port_ref)
    (Hpb : is_wire_bound_pos A Ar c d r2 p = true)
    (Hfe : far_endpoint A N p = Some f)
    (Hfb : is_wire_bound_pos A Ar a b r1 f = true)
    (Hwp : wire_partner_of A Ar a b r1 f = Some f')
    (Hfilt : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk n' f') = h :: tl) :
    t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p = Some h.
  Proof.
    assert (Hf'_r1wb : is_wire_bound_pos A Ar a b r1 f' = true).
    { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f' Hfb Hwp). }
    destruct (r1seg_terminating_r2 n' f' Hf'_r1wb h tl Hfilt)
      as [t2 [f0 [Htc2 [Hlast2 [Hstep2 [Hfe2 [Hf0_r2wb Hf0_partner]]]]]]].
    assert (Hlen2 : length (r1seg n' f') <= sc_bb1).
    { unfold sc_bb1.
      exact (t_chain_terminating_len_bound A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1)))
               (proj1 Hap_ab) Hc1 f' (r1seg n' f') t2 Htc2 Hlast2 Hstep2 Hf'_r1wb). }
    assert (Hf0_not_r1bound : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f0 = false).
    { destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f0) eqn:Hbnd.
      - exfalso.
        assert (Hb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f0 = true).
        { exact (wire_bound_implies_bound A Ar c d r2 f0 Hf0_r2wb). }
        rewrite (sc_bound_r1_not_r2bound f0 Hbnd) in Hb2. discriminate Hb2.
      - reflexivity. }
    assert (Hr1res : r1res f' = Some f0).
    { unfold r1res, sc_bb1.
      exact (t_chain_terminating_resolves_ho A Ar N a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
               f' t2 (r1seg n' f') f0 Htc2 Hlast2 Hstep2 Hfe2 Hf0_not_r1bound Hlen2). }
    assert (Hpb_bd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d p = true).
    { exact (wire_bound_implies_bound A Ar c d r2 p Hpb). }
    destruct (r2bound_cd_port p Hpb_bd) as [Hpc|Hpd2]; simpl in *.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpc. exact Hc. }
      assert (Hpa : fst p <> a). { rewrite Hpc. intro H. apply (proj1 Hdisj). symmetry. exact H. }
      assert (Hpb2 : fst p <> b). { rewrite Hpc. intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H. }
      assert (Hfe_sc : far_endpoint A sc_N1 p = Some f0).
      { rewrite (scN1_step p Hage Hpa Hpb2 f Hfe). rewrite Hfb. simpl.
        unfold r1_jump. rewrite Hwp. simpl. exact Hr1res. }
      unfold t_step. rewrite Hfe_sc.
      rewrite (wire_bound_implies_bound A Ar c d r2 f0 Hf0_r2wb). exact Hf0_partner.
    - assert (Hage : has_agent A N (fst p)). { rewrite Hpd2. exact Hd. }
      assert (Hpa : fst p <> a). { rewrite Hpd2. intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H. }
      assert (Hpb2 : fst p <> b). { rewrite Hpd2. intro H. apply (proj2 (proj2 (proj2 Hdisj))). symmetry. exact H. }
      assert (Hfe_sc : far_endpoint A sc_N1 p = Some f0).
      { rewrite (scN1_step p Hage Hpa Hpb2 f Hfe). rewrite Hfb. simpl.
        unfold r1_jump. rewrite Hwp. simpl. exact Hr1res. }
      unfold t_step. rewrite Hfe_sc.
      rewrite (wire_bound_implies_bound A Ar c d r2 f0 Hf0_r2wb). exact Hf0_partner.
  Qed.

  Local Lemma scN1_stop (p e : port_ref)
    (Hpb : is_wire_bound_pos A Ar c d r2 p = true)
    (Hfe : far_endpoint A N p = Some e)
    (He1 : is_wire_bound_pos A Ar c d r2 e = false)
    (He2 : is_wire_bound_pos A Ar a b r1 e = false) :
    far_endpoint A sc_N1 p = Some (rw1e e) /\
    t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p = None.
  Proof.
    assert (Hpeab : fst p = c \/ fst p = d).
    { exact (r2bound_cd_port p (wire_bound_implies_bound A Ar c d r2 p Hpb)). }
    assert (Hage : has_agent A N (fst p)).
    { destruct Hpeab as [Hpc|Hpd2]. - rewrite Hpc. exact Hc. - rewrite Hpd2. exact Hd. }
    assert (Hpa : fst p <> a).
    { destruct Hpeab as [Hpc|Hpd2]. - rewrite Hpc. intro H. apply (proj1 Hdisj). symmetry. exact H. - rewrite Hpd2. intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H. }
    assert (Hpb2 : fst p <> b).
    { destruct Hpeab as [Hpc|Hpd2]. - rewrite Hpc. intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H. - rewrite Hpd2. intro H. apply (proj2 (proj2 (proj2 Hdisj))). symmetry. exact H. }
    assert (Hfe_sc : far_endpoint A sc_N1 p = Some (rw1e e)).
    { rewrite (scN1_step p Hage Hpa Hpb2 e Hfe). rewrite He2. reflexivity. }
    split. { exact Hfe_sc. }
    unfold t_step. rewrite Hfe_sc.
    destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e e)) eqn:Hbd.
    - assert (He_eq : rw1e e = e).
      { symmetry. apply (rw1e_inj e (rw1e e)). reflexivity.
        destruct (r2bound_cd_port (rw1e e) Hbd) as [Hq|Hq]; simpl in *.
        - rewrite Hq. exact (abcd_le_scM c Hc).
        - rewrite Hq. exact (abcd_le_scM d Hd). }
      rewrite He_eq.
      destruct (wire_partner_of A Ar c d r2 e) eqn:Hwp.
      + pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e p0 Hwp) as Hw.
        rewrite He1 in Hw. discriminate Hw.
      + reflexivity.
    - reflexivity.
  Qed.

  Local Lemma t_chain_head_r1 (bs : port_ref) (l : list port_ref)
    (Htc : t_chain A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) bs l) :
    exists tl, l = bs :: tl.
  Proof.
    inversion Htc as [|b' tl Hstep Htc']; subst.
    - exists nil. reflexivity.
    - exists (b' :: tl). reflexivity.
  Qed.

  Local Lemma comb_walk_pure_r1 (B : nat) (f' e : port_ref)
    (Hf' : is_wire_bound_pos A Ar a b r1 f' = true)
    (Hfilt : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk B f') = nil)
    (Hres : comb_resolve B f' = Some e) :
    exists bl, t_chain A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) f' (comb_walk B f')
      /\ t_last (comb_walk B f') = Some bl
      /\ far_endpoint A N bl = Some e
      /\ t_step A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) bl = None.
  Proof.
    revert f' e Hf' Hfilt Hres.
    induction B as [|n' IH]; intros f' e Hf' Hfilt Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N f') as [f|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hfb.
        * destruct (wire_partner_of A Ar a b r1 f) as [f''|] eqn:Hwp.
          -- assert (Hres' : comb_resolve n' f'' = Some e).
             { simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. exact Hres. }
             assert (Hcw : comb_walk (S n') f' = f' :: comb_walk n' f'').
             { rewrite (comb_walk_step n' f').
               assert (Hnext : comb_next f' = Some f'').
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hwp. reflexivity. }
               rewrite Hnext. reflexivity. }
             rewrite Hcw in Hfilt. simpl in Hfilt.
             rewrite (sc_f_not_r2wb f' Hf') in Hfilt. simpl in Hfilt.
             assert (Hf''_wb : is_wire_bound_pos A Ar a b r1 f'' = true).
             { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f'' Hfb Hwp). }
             destruct (IH f'' e Hf''_wb Hfilt Hres') as [bl [Htc [Hlast [Hfe_bl Hstep_bl]]]].
             destruct (t_chain_head_r1 f'' (comb_walk n' f'') Htc) as [tl0 Hhead].
             rewrite Hhead in Htc, Hlast.
             exists bl. split.
             --- rewrite Hcw. rewrite Hhead.
                 apply (tc_cons A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) f' f'' tl0).
                 +++ unfold t_step. rewrite Hfe. simpl.
                     rewrite (wire_bound_implies_bound A Ar a b r1 f Hfb). rewrite Hwp. reflexivity.
                 +++ exact Htc.
             --- split.
                 +++ rewrite Hcw. rewrite Hhead.
                     rewrite (t_last_cons f' (f'' :: tl0) (cons_ne_nil f'' tl0)). exact Hlast.
                 +++ split. { exact Hfe_bl. } { exact Hstep_bl. }
          -- simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. discriminate Hres.
        * destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hfc.
          -- destruct (wire_partner_of A Ar c d r2 f) as [f''|] eqn:Hwp.
             ++ assert (Hres' : comb_resolve n' f'' = Some e).
                { simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. exact Hres. }
                exfalso.
                assert (Hcw : comb_walk (S n') f' = f' :: comb_walk n' f'').
                { rewrite (comb_walk_step n' f').
                  assert (Hnext : comb_next f' = Some f'').
                  { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. simpl. rewrite Hwp. reflexivity. }
                  rewrite Hnext. reflexivity. }
                rewrite Hcw in Hfilt. simpl in Hfilt.
                rewrite (sc_f_not_r2wb f' Hf') in Hfilt. simpl in Hfilt.
                assert (Hf''_wb : is_wire_bound_pos A Ar c d r2 f'' = true).
                { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f'' Hfc Hwp). }
                assert (Hnl : comb_walk n' f'' <> nil).
                { destruct n' as [|n'']. - simpl in Hres'. discriminate Hres'. - apply comb_walk_S_nonnil. }
                destruct (filter_comb_walk_head_is_start_r2 n' f'' Hf''_wb Hnl)
                  as [h [tl [Hh_eq _]]].
                rewrite Hh_eq in Hfilt. discriminate Hfilt.
             ++ simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. discriminate Hres.
          -- assert (He_eq : e = f).
             { simpl in Hres. rewrite Hfe, Hfb, Hfc in Hres. injection Hres as Heq. symmetry. exact Heq. }
             subst e.
             assert (Hcw : comb_walk (S n') f' = f' :: nil).
             { rewrite (comb_walk_step n' f').
               assert (Hnext : comb_next f' = None).
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. reflexivity. }
               rewrite Hnext. reflexivity. }
             exists f'. split.
             ** rewrite Hcw. exact (tc_base A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) f').
             ** split. { rewrite Hcw. reflexivity. }
                split. { exact Hfe. }
                unfold t_step. rewrite Hfe.
                destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbd.
                ++ destruct (wire_partner_of A Ar a b r1 f) eqn:Hwp.
                   { pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 f p Hwp) as Hw.
                     rewrite Hfb in Hw. discriminate Hw. }
                   { reflexivity. }
                ++ reflexivity.
      + simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  Local Lemma r1res_comb_pure (B : nat) (f' e : port_ref)
    (Hf' : is_wire_bound_pos A Ar a b r1 f' = true)
    (Hfilt : filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk B f') = nil)
    (Hres : comb_resolve B f' = Some e) :
    r1res f' = Some (rw1e e).
  Proof.
    destruct (comb_walk_pure_r1 B f' e Hf' Hfilt Hres)
      as [bl [Htc [Hlast [Hfe_bl Hstep_bl]]]].
    assert (Hlen : length (comb_walk B f') <= sc_bb1).
    { unfold sc_bb1.
      exact (t_chain_terminating_len_bound A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1)))
               (proj1 Hap_ab) Hc1 f' (comb_walk B f') bl Htc Hlast Hstep_bl Hf'). }
    destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hbd.
    - assert (Hwp_none : wire_partner_of A Ar a b r1 e = None).
      { unfold t_step in Hstep_bl. rewrite Hfe_bl, Hbd in Hstep_bl. exact Hstep_bl. }
      assert (Hbp : exists i, bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i).
      { unfold is_bound_port in Hbd. destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|].
        - exists i. reflexivity.
        - discriminate Hbd. }
      destruct Hbp as [i Hbp].
      destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 i
                  (bound_pos_of_Some_range (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i Hbp))
        as [cc [Hcc Hccin]].
      assert (Hnot_wire : is_wire_conn A cc = false).
      { destruct (is_wire_conn A cc) eqn:Hwic.
        - exfalso.
          assert (He2 : is_wire_bound_pos A Ar a b r1 e = false).
          { destruct (comb_walk_reaches_last B f' e Hres) as [bl2 [pre [Hwalk [Hfe2 [He1 _]]]]]. exact He1. }
          assert (Hwb : is_wire_bound_pos A Ar a b r1 e = true).
          { unfold is_wire_bound_pos. rewrite Hbp, Hcc, Hwic. reflexivity. }
          rewrite Hwb in He2. discriminate He2.
        - reflexivity. }
      assert (Hho : exists pr, handoff_port A cc = Some pr).
      { destruct (handoff_port A cc) as [pr|] eqn:Hh.
        - exists pr. reflexivity.
        - exfalso.
          assert (Hcin : conn_contains_bound A cc i = true).
          { unfold conn_of_bound in Hcc. exact (proj2 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)). }
          rewrite (handoff_port_None_wire A cc i Hcin Hh) in Hnot_wire. discriminate Hnot_wire. }
      destruct Hho as [pr Hho].
      assert (Hr1res : r1res f' = Some (freshen_pr A N pr)).
      { unfold r1res, sc_bb1.
        exact (t_chain_terminating_resolves_ho_handoff A Ar N a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                 f' bl (comb_walk B f') e i cc pr Htc Hlast Hstep_bl Hfe_bl Hbd Hwp_none Hbp Hcc Hccin Hho Hlen). }
      rewrite Hr1res.
      f_equal.
      destruct e as [x p].
      destruct (Nat.eqb x a) eqn:Hxa.
      + assert (Hr : (1 <=? p) && (p <=? Ar (fst (ru_lhs r1))) = true).
        { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxa in Hbp2.
          destruct ((1 <=? p) && (p <=? Ar (fst (ru_lhs r1)))) eqn:Hr.
          - reflexivity.
          - discriminate Hbp2. }
        assert (Hi : i = p - 1).
        { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxa, Hr in Hbp2. injection Hbp2 as Hi. symmetry. exact Hi. }
        subst i.
        unfold rw1e, rewire_endpoint. rewrite Hxa, Hr.
        unfold rewire_at_bound. rewrite Hcc, Hho. reflexivity.
      + destruct (Nat.eqb x b) eqn:Hxb.
        * assert (Hr : (1 <=? p) && (p <=? Ar (snd (ru_lhs r1))) = true).
          { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxa, Hxb in Hbp2.
            destruct ((1 <=? p) && (p <=? Ar (snd (ru_lhs r1)))) eqn:Hr.
            - reflexivity.
            - discriminate Hbp2. }
          assert (Hi : i = Ar (fst (ru_lhs r1)) + (p - 1)).
          { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxa, Hxb, Hr in Hbp2. injection Hbp2 as Hi. symmetry. exact Hi. }
          subst i.
          unfold rw1e, rewire_endpoint. rewrite Hxa, Hxb, Hr.
          unfold rewire_at_bound. rewrite Hcc, Hho. reflexivity.
        * exfalso. pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxa, Hxb in Hbp2. discriminate Hbp2.
    - assert (Hr1res : r1res f' = Some e).
      { unfold r1res, sc_bb1.
        exact (t_chain_terminating_resolves_ho A Ar N a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                 f' bl (comb_walk B f') e Htc Hlast Hstep_bl Hfe_bl Hbd Hlen). }
      rewrite Hr1res.
      f_equal. symmetry. exact (rw1e_id_of_not_bound e Hbd).
  Qed.

  Local Lemma scN1_tstep_none_of_far (p e : port_ref)
    (Hfe_sc : far_endpoint A sc_N1 p = Some (rw1e e))
    (He1 : is_wire_bound_pos A Ar c d r2 e = false) :
    t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p = None.
  Proof.
    unfold t_step. rewrite Hfe_sc.
    destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e e)) eqn:Hbd.
    - assert (He_eq : rw1e e = e).
      { symmetry. apply (rw1e_inj e (rw1e e)). reflexivity.
        destruct (r2bound_cd_port (rw1e e) Hbd) as [Hq|Hq]; simpl in *.
        - rewrite Hq. exact (abcd_le_scM c Hc).
        - rewrite Hq. exact (abcd_le_scM d Hd). }
      rewrite He_eq.
      destruct (wire_partner_of A Ar c d r2 e) eqn:Hwp.
      + pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e p0 Hwp) as Hw.
        rewrite He1 in Hw. discriminate Hw.
      + reflexivity.
    - reflexivity.
  Qed.

  (* Strengthened [comb_walk_r2_tchain]: under [comb_resolve B p = Some e],
     the r2-wire-bound filter of [comb_walk B p] is a *terminating* [t_chain]
     on [sc_N1] whose last port has far endpoint [rw1e e]. *)
  Local Lemma comb_filter_r2_term (B : nat) (p e : port_ref)
    (Hres : comb_resolve B p = Some e) :
    filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk B p) = nil \/
    exists (h : port_ref) (tl : list port_ref) (last : port_ref),
      filter (fun x => is_wire_bound_pos A Ar c d r2 x) (comb_walk B p) = h :: tl /\
      t_chain A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) h (h :: tl) /\
      t_last (h :: tl) = Some last /\
      t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) last = None /\
      far_endpoint A sc_N1 last = Some (rw1e e).
  Proof.
    revert p e Hres.
    induction B as [|n' IH]; intros p e Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hfc.
        * destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp.
          -- assert (Hfb : is_wire_bound_pos A Ar a b r1 f = false).
             { exact (sc_f_not_r1wb f Hfc). }
             assert (Hres' : comb_resolve n' f' = Some e).
             { simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. exact Hres. }
             assert (Hcw : comb_walk (S n') p = p :: comb_walk n' f').
             { rewrite (comb_walk_step n' p).
               assert (Hnext : comb_next p = Some f').
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. simpl. rewrite Hwp. reflexivity. }
               rewrite Hnext. reflexivity. }
             assert (Hf'_wb : is_wire_bound_pos A Ar c d r2 f' = true).
             { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f' Hfc Hwp). }
             assert (Hnl : comb_walk n' f' <> nil).
             { destruct n' as [|n'']. - simpl in Hres'. discriminate Hres'. - apply comb_walk_S_nonnil. }
             destruct (IH f' e Hres') as [Hnil|Hex].
             ++ destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
                ** exfalso.
                   destruct (filter_comb_walk_head_is_start_r2 n' f' Hf'_wb Hnl) as [h [tl [Hh_eq _]]].
                   rewrite Hh_eq in Hnil. discriminate Hnil.
                ** left. rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hnil.
             ++ destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe_last]]]]]]].
                destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
                ** right. exists p, (h :: tl), last. split.
                   --- rewrite Hcw. simpl. rewrite Hpb. simpl. rewrite Hfilt. reflexivity.
                   --- split.
                       +++ apply (tc_cons A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p h tl).
                           *** assert (Hh : h = f').
                               { destruct (filter_comb_walk_head_is_start_r2 n' f' Hf'_wb Hnl) as [hh2 [tt2 [Hhh_eq Hhh_bs]]].
                                 rewrite Hfilt in Hhh_eq. injection Hhh_eq as Hh2 _. rewrite Hhh_bs in Hh2. exact Hh2. }
                               rewrite Hh. exact (scN1_direct_tstep p f f' Hpb Hfe Hfc Hwp).
                           *** exact Htc.
                       +++ split.
                           *** rewrite (t_last_cons p (h :: tl) (cons_ne_nil h tl)). exact Hlast.
                           *** split. { exact Hstep. } { exact Hfe_last. }
                ** right. exists h, tl, last. split.
                   --- rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hfilt.
                   --- split. { exact Htc. } split. { exact Hlast. } split. { exact Hstep. } { exact Hfe_last. }
          -- assert (Hfb : is_wire_bound_pos A Ar a b r1 f = false).
             { exact (sc_f_not_r1wb f Hfc). }
             simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. discriminate Hres.
        * destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hfb.
          -- destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp.
             ++ assert (Hres' : comb_resolve n' f' = Some e).
                { simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. exact Hres. }
                assert (Hcw : comb_walk (S n') p = p :: comb_walk n' f').
                { rewrite (comb_walk_step n' p).
                  assert (Hnext : comb_next p = Some f').
                  { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hwp. reflexivity. }
                  rewrite Hnext. reflexivity. }
                assert (Hf'_wb : is_wire_bound_pos A Ar a b r1 f' = true).
                { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f' Hfb Hwp). }
                destruct (IH f' e Hres') as [Hnil|Hex].
                *** destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
                    ---- right. exists p, nil, p. split.
                         ++++ rewrite Hcw. simpl. rewrite Hpb. simpl. rewrite Hnil. reflexivity.
                         ++++ split.
                              **** exact (tc_base A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p).
                              **** split. { reflexivity. }
                                   assert (He1 : is_wire_bound_pos A Ar c d r2 e = false).
                                   { destruct (comb_walk_reaches_last (S n') p e Hres) as [bl2 [pre [Hwalk [Hfe2 [_ He2]]]]]. exact He2. }
                                   assert (Hpeab : fst p = c \/ fst p = d).
                                   { exact (r2bound_cd_port p (wire_bound_implies_bound A Ar c d r2 p Hpb)). }
                                   assert (Hage : has_agent A N (fst p)).
                                   { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. exact Hc. - rewrite Hpb2. exact Hd. }
                                   assert (Hpc : fst p <> a).
                                   { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. intro H. apply (proj1 Hdisj). symmetry. exact H. - rewrite Hpb2. intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H. }
                                   assert (Hpd : fst p <> b).
                                   { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H. - rewrite Hpb2. intro H. apply (proj2 (proj2 (proj2 Hdisj))). symmetry. exact H. }
                                   assert (Hfe_sc : far_endpoint A sc_N1 p = Some (rw1e e)).
                                   { rewrite (scN1_step p Hage Hpc Hpd f Hfe). rewrite Hfb. simpl.
                                     unfold r1_jump. rewrite Hwp. simpl.
                                     exact (r1res_comb_pure n' f' e Hf'_wb Hnil Hres'). }
                                   split. { exact (scN1_tstep_none_of_far p e Hfe_sc He1). } { exact Hfe_sc. }
                    ---- left. rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hnil.
                *** destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe_last]]]]]]].
                    destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
                    ---- right. exists p, (h :: tl), last. split.
                         ++++ rewrite Hcw. simpl. rewrite Hpb. simpl. rewrite Hfilt. reflexivity.
                         ++++ split.
                              **** apply (tc_cons A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p h tl).
                                   { exact (scN1_diversion_tstep n' p f f' h tl Hpb Hfe Hfb Hwp Hfilt). }
                                   { exact Htc. }
                              **** split.
                                   { rewrite (t_last_cons p (h :: tl) (cons_ne_nil h tl)). exact Hlast. }
                                   { split. { exact Hstep. } { exact Hfe_last. } }
                    ---- right. exists h, tl, last. split.
                         ++++ rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hfilt.
                         ++++ split. { exact Htc. } split. { exact Hlast. } split. { exact Hstep. } { exact Hfe_last. }
             ++ simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. discriminate Hres.
          -- assert (He_eq : e = f).
             { simpl in Hres. rewrite Hfe, Hfb, Hfc in Hres. injection Hres as Heq. symmetry. exact Heq. }
             subst e.
             assert (Hcw : comb_walk (S n') p = p :: nil).
             { rewrite (comb_walk_step n' p).
               assert (Hnext : comb_next p = None).
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. reflexivity. }
               rewrite Hnext. reflexivity. }
             destruct (is_wire_bound_pos A Ar c d r2 p) eqn:Hpb.
             ++ right. exists p, nil, p. split.
                ** rewrite Hcw. simpl. rewrite Hpb. simpl. reflexivity.
                ** split.
                   --- exact (tc_base A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p).
                   --- split. { reflexivity. }
                       destruct (scN1_stop p f Hpb Hfe Hfc Hfb) as [Hfe_sc Hstep_none].
                       split. { exact Hstep_none. } { exact Hfe_sc. }
             ++ left. rewrite Hcw. simpl. rewrite Hpb. simpl. reflexivity.
      + simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  Local Lemma rw2e_id_of_not_bound (e : port_ref)
    (Hbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false) : rw2'e e = e.
  Proof.
    destruct e as [x p].
    assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (x, p) = None).
    { unfold is_bound_port in Hbd. destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (x, p)) as [i|].
      - discriminate Hbd.
      - reflexivity. }
    unfold rw2'e, rewire_endpoint.
    destruct (Nat.eqb x c) eqn:Hxc.
    - destruct ((1 <=? p) && (p <=? Ar (fst (ru_lhs r2)))) eqn:Hr.
      + exfalso. unfold bound_pos_of in Hbp. rewrite Hxc, Hr in Hbp. discriminate Hbp.
      + reflexivity.
    - destruct (Nat.eqb x d) eqn:Hxd.
      + destruct ((1 <=? p) && (p <=? Ar (snd (ru_lhs r2)))) eqn:Hr.
        * exfalso. unfold bound_pos_of in Hbp. rewrite Hxc, Hxd, Hr in Hbp. discriminate Hbp.
        * reflexivity.
      + reflexivity.
  Qed.

  Local Lemma r2res_comb_pure (B : nat) (f' e : port_ref)
    (Hf' : is_wire_bound_pos A Ar c d r2 f' = true)
    (Hfilt : filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk B f') = nil)
    (Hres : comb_resolve B f' = Some e) :
    r2res f' = Some (rw2'e e).
  Proof.
    destruct (comb_walk_pure_r2 B f' e Hf' Hfilt Hres)
      as [bl [Htc [Hlast [Hfe_bl Hstep_bl]]]].
    assert (Hlen : length (comb_walk B f') <= sc_bb2).
    { unfold sc_bb2.
      exact (t_chain_terminating_len_bound A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2)))
               (proj1 Hap_cd) Hc2 f' (comb_walk B f') bl Htc Hlast Hstep_bl Hf'). }
    destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) eqn:Hbd.
    - assert (Hwp_none : wire_partner_of A Ar c d r2 e = None).
      { unfold t_step in Hstep_bl. rewrite Hfe_bl, Hbd in Hstep_bl. exact Hstep_bl. }
      assert (Hbp : exists i, bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i).
      { unfold is_bound_port in Hbd. destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i|].
        - exists i. reflexivity.
        - discriminate Hbd. }
      destruct Hbp as [i Hbp].
      destruct (conn_of_bound_Some A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 i
                  (bound_pos_of_Some_range (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i Hbp))
        as [cc [Hcc Hccin]].
      assert (Hnot_wire : is_wire_conn A cc = false).
      { destruct (is_wire_conn A cc) eqn:Hwic.
        - exfalso.
          assert (He2 : is_wire_bound_pos A Ar c d r2 e = false).
          { destruct (comb_walk_reaches_last B f' e Hres) as [bl2 [pre [Hwalk [Hfe2 [He1 He2]]]]]. exact He2. }
          assert (Hwb : is_wire_bound_pos A Ar c d r2 e = true).
          { unfold is_wire_bound_pos. rewrite Hbp, Hcc, Hwic. reflexivity. }
          rewrite Hwb in He2. discriminate He2.
        - reflexivity. }
      assert (Hho : exists pr, handoff_port A cc = Some pr).
      { destruct (handoff_port A cc) as [pr|] eqn:Hh.
        - exists pr. reflexivity.
        - exfalso.
          assert (Hcin : conn_contains_bound A cc i = true).
          { unfold conn_of_bound in Hcc. exact (proj2 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r2) Hcc)). }
          rewrite (handoff_port_None_wire A cc i Hcin Hh) in Hnot_wire. discriminate Hnot_wire. }
      destruct Hho as [pr Hho].
      assert (Hr2res : r2res f' = Some (freshen_pr A N pr)).
      { unfold r2res, sc_bb2.
        exact (t_chain_terminating_resolves_ho_handoff A Ar N c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                 f' bl (comb_walk B f') e i cc pr Htc Hlast Hstep_bl Hfe_bl Hbd Hwp_none Hbp Hcc Hccin Hho Hlen). }
      rewrite Hr2res.
      f_equal.
      destruct e as [x p].
      destruct (Nat.eqb x c) eqn:Hxc.
      + assert (Hr : (1 <=? p) && (p <=? Ar (fst (ru_lhs r2))) = true).
        { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxc in Hbp2.
          destruct ((1 <=? p) && (p <=? Ar (fst (ru_lhs r2)))) eqn:Hr.
          - reflexivity.
          - discriminate Hbp2. }
        assert (Hi : i = p - 1).
        { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxc, Hr in Hbp2. injection Hbp2 as Hi. symmetry. exact Hi. }
        subst i.
        unfold rw2'e, rewire_endpoint. rewrite Hxc, Hr.
        unfold rewire_at_bound. rewrite Hcc, Hho. reflexivity.
      + destruct (Nat.eqb x d) eqn:Hxd.
        * assert (Hr : (1 <=? p) && (p <=? Ar (snd (ru_lhs r2))) = true).
          { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxc, Hxd in Hbp2.
            destruct ((1 <=? p) && (p <=? Ar (snd (ru_lhs r2)))) eqn:Hr.
            - reflexivity.
            - discriminate Hbp2. }
          assert (Hi : i = Ar (fst (ru_lhs r2)) + (p - 1)).
          { pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxc, Hxd, Hr in Hbp2. injection Hbp2 as Hi. symmetry. exact Hi. }
          subst i.
          unfold rw2'e, rewire_endpoint. rewrite Hxc, Hxd, Hr.
          unfold rewire_at_bound. rewrite Hcc, Hho. reflexivity.
        * exfalso. pose proof Hbp as Hbp2. unfold bound_pos_of in Hbp2. rewrite Hxc, Hxd in Hbp2. discriminate Hbp2.
    - assert (Hr2res : r2res f' = Some e).
      { unfold r2res, sc_bb2.
        exact (t_chain_terminating_resolves_ho A Ar N c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                 f' bl (comb_walk B f') e Htc Hlast Hstep_bl Hfe_bl Hbd Hlen). }
      rewrite Hr2res.
      f_equal. symmetry. exact (rw2e_id_of_not_bound e Hbd).
  Qed.

  Local Lemma scN2_tstep_none_of_far (p e : port_ref)
    (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e e))
    (He1 : is_wire_bound_pos A Ar a b r1 e = false) :
    t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p = None.
  Proof.
    unfold t_step. rewrite Hfe_sc.
    destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e e)) eqn:Hbd.
    - assert (He_eq : rw2'e e = e).
      { symmetry. apply (rw2'e_inj e (rw2'e e)). reflexivity.
        destruct (r1bound_ab_port (rw2'e e) Hbd) as [Hq|Hq]; simpl in *.
        - rewrite Hq. exact (abcd_le_scM a Ha).
        - rewrite Hq. exact (abcd_le_scM b Hb). }
      rewrite He_eq.
      destruct (wire_partner_of A Ar a b r1 e) eqn:Hwp.
      + pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e p0 Hwp) as Hw.
        rewrite He1 in Hw. discriminate Hw.
      + reflexivity.
    - reflexivity.
  Qed.

  (* Strengthened [comb_walk_r1_tchain]: under [comb_resolve B p = Some e],
     the r1-wire-bound filter of [comb_walk B p] is a *terminating* [t_chain]
     on [sc_N2] whose last port has far endpoint [rw2'e e]. *)
  Local Lemma comb_filter_r1_term (B : nat) (p e : port_ref)
    (Hres : comb_resolve B p = Some e) :
    filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk B p) = nil \/
    exists (h : port_ref) (tl : list port_ref) (last : port_ref),
      filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk B p) = h :: tl /\
      t_chain A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) h (h :: tl) /\
      t_last (h :: tl) = Some last /\
      t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) last = None /\
      far_endpoint A sc_N2 last = Some (rw2'e e).
  Proof.
    revert p e Hres.
    induction B as [|n' IH]; intros p e Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hfb.
        * destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp.
          -- assert (Hres' : comb_resolve n' f' = Some e).
             { simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. exact Hres. }
             assert (Hcw : comb_walk (S n') p = p :: comb_walk n' f').
             { rewrite (comb_walk_step n' p).
               assert (Hnext : comb_next p = Some f').
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hwp. reflexivity. }
               rewrite Hnext. reflexivity. }
             assert (Hf'_wb : is_wire_bound_pos A Ar a b r1 f' = true).
             { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f' Hfb Hwp). }
             assert (Hnl : comb_walk n' f' <> nil).
             { destruct n' as [|n'']. - simpl in Hres'. discriminate Hres'. - apply comb_walk_S_nonnil. }
             destruct (IH f' e Hres') as [Hnil|Hex].
             ++ destruct (is_wire_bound_pos A Ar a b r1 p) eqn:Hpb.
                ** exfalso.
                   destruct (filter_comb_walk_head_is_start_r1 n' f' Hf'_wb Hnl) as [h [tl [Hh_eq _]]].
                   rewrite Hh_eq in Hnil. discriminate Hnil.
                ** left. rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hnil.
             ++ destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe_last]]]]]]].
                destruct (is_wire_bound_pos A Ar a b r1 p) eqn:Hpb.
                ** right. exists p, (h :: tl), last. split.
                   --- rewrite Hcw. simpl. rewrite Hpb. simpl. rewrite Hfilt. reflexivity.
                   --- split.
                       +++ apply (tc_cons A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p h tl).
                           *** assert (Hh : h = f').
                               { destruct (filter_comb_walk_head_is_start_r1 n' f' Hf'_wb Hnl) as [hh2 [tt2 [Hhh_eq Hhh_bs]]].
                                 rewrite Hfilt in Hhh_eq. injection Hhh_eq as Hh2 _. rewrite Hhh_bs in Hh2. exact Hh2. }
                               rewrite Hh. exact (scN2_direct_tstep p f f' Hpb Hfe Hfb Hwp).
                           *** exact Htc.
                       +++ split.
                           *** rewrite (t_last_cons p (h :: tl) (cons_ne_nil h tl)). exact Hlast.
                           *** split. { exact Hstep. } { exact Hfe_last. }
                ** right. exists h, tl, last. split.
                   --- rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hfilt.
                   --- split. { exact Htc. } split. { exact Hlast. } split. { exact Hstep. } { exact Hfe_last. }
          -- simpl in Hres. rewrite Hfe, Hfb, Hwp in Hres. discriminate Hres.
        * destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hfc.
          -- destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp.
             ++ assert (Hres' : comb_resolve n' f' = Some e).
                { simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. exact Hres. }
                assert (Hcw : comb_walk (S n') p = p :: comb_walk n' f').
                { rewrite (comb_walk_step n' p).
                  assert (Hnext : comb_next p = Some f').
                  { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. simpl. rewrite Hwp. reflexivity. }
                  rewrite Hnext. reflexivity. }
                assert (Hf'_wb : is_wire_bound_pos A Ar c d r2 f' = true).
                { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f' Hfc Hwp). }
                destruct (IH f' e Hres') as [Hnil|Hex].
                *** destruct (is_wire_bound_pos A Ar a b r1 p) eqn:Hpb.
                    ---- right. exists p, nil, p. split.
                         ++++ rewrite Hcw. simpl. rewrite Hpb. simpl. rewrite Hnil. reflexivity.
                         ++++ split.
                              **** exact (tc_base A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p).
                              **** split. { reflexivity. }
                                   assert (He1 : is_wire_bound_pos A Ar a b r1 e = false).
                                   { destruct (comb_walk_reaches_last (S n') p e Hres) as [bl2 [pre [Hwalk [Hfe2 [He1 _]]]]]. exact He1. }
                                   assert (Hpeab : fst p = a \/ fst p = b).
                                   { exact (r1bound_ab_port p (wire_bound_implies_bound A Ar a b r1 p Hpb)). }
                                   assert (Hage : has_agent A N (fst p)).
                                   { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. exact Ha. - rewrite Hpb2. exact Hb. }
                                   assert (Hpc : fst p <> c).
                                   { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. exact (proj1 Hdisj). - rewrite Hpb2. exact (proj1 (proj2 (proj2 Hdisj))). }
                                   assert (Hpd : fst p <> d).
                                   { destruct Hpeab as [Hpa|Hpb2]. - rewrite Hpa. exact (proj1 (proj2 Hdisj)). - rewrite Hpb2. exact (proj2 (proj2 (proj2 Hdisj))). }
                                   assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e e)).
                                   { rewrite (sc_far_endpoint p Hage Hpc Hpd). rewrite Hfe. rewrite Hfc. simpl.
                                     unfold r2_jump. rewrite Hwp. simpl.
                                     exact (r2res_comb_pure n' f' e Hf'_wb Hnil Hres'). }
                                   split. { exact (scN2_tstep_none_of_far p e Hfe_sc He1). } { exact Hfe_sc. }
                    ---- left. rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hnil.
                *** destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe_last]]]]]]].
                    destruct (is_wire_bound_pos A Ar a b r1 p) eqn:Hpb.
                    ---- right. exists p, (h :: tl), last. split.
                         ++++ rewrite Hcw. simpl. rewrite Hpb. simpl. rewrite Hfilt. reflexivity.
                         ++++ split.
                              **** apply (tc_cons A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p h tl).
                                   { exact (scN2_diversion_tstep n' p f f' h tl Hpb Hfe Hfc Hwp Hfilt). }
                                   { exact Htc. }
                              **** split.
                                   { rewrite (t_last_cons p (h :: tl) (cons_ne_nil h tl)). exact Hlast. }
                                   { split. { exact Hstep. } { exact Hfe_last. } }
                    ---- right. exists h, tl, last. split.
                         ++++ rewrite Hcw. simpl. rewrite Hpb. simpl. exact Hfilt.
                         ++++ split. { exact Htc. } split. { exact Hlast. } split. { exact Hstep. } { exact Hfe_last. }
             ++ simpl in Hres. rewrite Hfe, Hfb, Hfc, Hwp in Hres. discriminate Hres.
          -- assert (He_eq : e = f).
             { simpl in Hres. rewrite Hfe, Hfb, Hfc in Hres. injection Hres as Heq. symmetry. exact Heq. }
             subst e.
             assert (Hcw : comb_walk (S n') p = p :: nil).
             { rewrite (comb_walk_step n' p).
               assert (Hnext : comb_next p = None).
               { unfold comb_next. rewrite Hfe. simpl. rewrite Hfb. simpl. rewrite Hfc. reflexivity. }
               rewrite Hnext. reflexivity. }
             destruct (is_wire_bound_pos A Ar a b r1 p) eqn:Hpb.
             ++ right. exists p, nil, p. split.
                ** rewrite Hcw. simpl. rewrite Hpb. simpl. reflexivity.
                ** split.
                   --- exact (tc_base A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p).
                   --- split. { reflexivity. }
                       destruct (scN2_stop p f Hpb Hfe Hfb Hfc) as [Hfe_sc Hstep_none].
                       split. { exact Hstep_none. } { exact Hfe_sc. }
             ++ left. rewrite Hcw. simpl. rewrite Hpb. simpl. reflexivity.
      + simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  (* Under the no-hand-off hypothesis, a combined terminal is bound by
     neither rule: a bound terminal would sit at a [conn_of_bound]
     connection, which is either a wire (contradicting
     [comb_walk_reaches_last]) or a hand-off (contradicting [Hnoho]). *)
  Local Lemma comb_terminal_unbound_of_noho (B : nat) (f e : port_ref)
    (Hres : comb_resolve B f = Some e)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false /\
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false.
  Proof.
    destruct (comb_walk_reaches_last B f e Hres) as [bl [pre [Hwalk [Hfe2 [He1 He2]]]]].
    assert (Hnb1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false).
    { destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hbd; [|reflexivity].
      destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|] eqn:Hbp.
      - destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
        + destruct (handoff_port A cc) as [pr|] eqn:Hho.
          * exfalso. assert (Hcin : In cc (ru_conn r1)).
            { unfold conn_of_bound in Hcc.
              exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)). }
            rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho.
          * assert (Hw : is_wire_conn A cc = true).
            { assert (Hcin : conn_contains_bound A cc i = true).
              { unfold conn_of_bound in Hcc.
                exact (proj2 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)). }
              exact (handoff_port_None_wire A cc i Hcin Hho). }
            unfold is_wire_bound_pos in He1. rewrite Hbp, Hcc, Hw in He1. discriminate He1.
        + exfalso.
          destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 i
                      (bound_pos_of_Some_range (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i Hbp))
            as [cc [Hcc2 _]]. rewrite Hcc2 in Hcc. discriminate Hcc.
      - exfalso. unfold is_bound_port in Hbd. rewrite Hbp in Hbd. discriminate Hbd. }
    assert (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
    { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) eqn:Hbd; [|reflexivity].
      destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i|] eqn:Hbp.
      - destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc.
        + destruct (handoff_port A cc) as [pr|] eqn:Hho.
          * exfalso. assert (Hcin : In cc (ru_conn r2)).
            { unfold conn_of_bound in Hcc.
              exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r2) Hcc)). }
            rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho.
          * assert (Hw : is_wire_conn A cc = true).
            { assert (Hcin : conn_contains_bound A cc i = true).
              { unfold conn_of_bound in Hcc.
                exact (proj2 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r2) Hcc)). }
              exact (handoff_port_None_wire A cc i Hcin Hho). }
            unfold is_wire_bound_pos in He2. rewrite Hbp, Hcc, Hw in He2. discriminate He2.
        + exfalso.
          destruct (conn_of_bound_Some A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 i
                      (bound_pos_of_Some_range (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i Hbp))
            as [cc [Hcc2 _]]. rewrite Hcc2 in Hcc. discriminate Hcc.
      - exfalso. unfold is_bound_port in Hbd. rewrite Hbp in Hbd. discriminate Hbd. }
    split. { exact Hnb1. } { exact Hnb2. }
  Qed.

  (* [r2res] segment feeding a combined walk: if [r2res f' = Some q] ends
     at an [r1]-wire-bound [q] whose [r1] partner is [esc], then a
     combined resolution from [f'] reaches exactly what [esc] reaches.
     The hand-off end of the [r2] chain is impossible: a freshened
     endpoint is bound to neither [a] nor [b]. *)
  Local Lemma comb_resolve_r2res_to_partner (f' q esc : port_ref)
    (Hq_wb : is_wire_bound_pos A Ar a b r1 q = true)
    (Hwp : wire_partner_of A Ar a b r1 q = Some esc)
    (Hr : r2res f' = Some q)
    (B : nat) (e : port_ref) (HB : comb_resolve B esc = Some e) :
    exists B', comb_resolve B' f' = Some e.
  Proof.
    unfold r2res, sc_bb2 in Hr.
    destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) f' q Hr)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    assert (Hq_bound_r1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q = true).
    { exact (wire_bound_implies_bound A Ar a b r1 q Hq_wb). }
    assert (Hq_not_r2bound : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q = false).
    { destruct q as [x p].
      destruct (r1bound_ab_port (x, p) Hq_bound_r1) as [Hx|Hx]; simpl in *.
      - unfold is_bound_port, bound_pos_of.
        assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
        assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
        rewrite Hxc, Hxd. reflexivity.
      - unfold is_bound_port, bound_pos_of.
        assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
        assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
        rewrite Hxc, Hxd. reflexivity. }
    destruct Hfe_or as [Hfe_plain|Hfe_ho].
    - assert (Hstep : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bterm = None).
      { unfold t_step. rewrite (proj1 Hfe_plain). rewrite Hq_not_r2bound. reflexivity. }
      exists (B + length (f' :: tl)).
      rewrite (comb_resolve_r2chain_step B f' (f' :: tl) bterm q esc Htc Hlast Hstep (proj1 Hfe_plain) Hq_wb Hwp).
      exact HB.
    - destruct Hfe_ho as [fh [i [cc [ph Hbody]]]].
      destruct Hbody as [Hfe_fh Hrest].
      destruct Hrest as [Hib_fh Hrest].
      destruct Hrest as [Hwp_fh Hrest].
      destruct Hrest as [Hbp_fh Hrest].
      destruct Hrest as [Hcc_fh Hrest].
      destruct Hrest as [Hcin_fh Hrest].
      destruct Hrest as [Hho_fh Hq_eq].
      exfalso.
      assert (Hq_fresh : q = freshen_pr A N ph). { exact Hq_eq. }
      rewrite Hq_fresh in Hq_bound_r1.
      unfold freshen_pr in Hq_bound_r1. simpl in Hq_bound_r1.
      destruct (r1bound_ab_port (fresh_id A N (fst ph), snd ph) Hq_bound_r1) as [Hq|Hq]; simpl in *.
      + unfold fresh_id in Hq. simpl in Hq.
        pose proof (agent_id_le_max_agent_id A N a Ha). lia.
      + unfold fresh_id in Hq. simpl in Hq.
        pose proof (agent_id_le_max_agent_id A N b Hb). lia.
  Qed.

  (* [r2res] segment ending at an [r1]-non-wire-bound [q]: either the
     [r2] chain stops plainly at [q] (and the combined walk from [f']
     stops at [q] too), or it ends in a hand-off, freshening [q] in [N]. *)
  Local Lemma comb_resolve_r2res_stop_or_fresh (f' q : port_ref)
    (Hq_r1 : is_wire_bound_pos A Ar a b r1 q = false)
    (Hr : r2res f' = Some q) :
    (exists B, comb_resolve B f' = Some q) \/ is_fresh_handoff_target A Ar N r2 q.
  Proof.
    unfold r2res, sc_bb2 in Hr.
    destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) f' q Hr)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    destruct Hfe_or as [Hfe_plain|Hfe_ho].
    - left. exists (length (f' :: tl)).
      apply (comb_resolve_r2chain_stop 0 f' (f' :: tl) bterm q Htc Hlast).
      + unfold t_step. rewrite (proj1 Hfe_plain). rewrite (proj2 Hfe_plain). reflexivity.
      + exact (proj1 Hfe_plain).
      + exact Hq_r1.
      + assert (Hb : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q = false).
        { exact (proj2 Hfe_plain). }
        unfold is_wire_bound_pos.
        destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q) eqn:Eb.
        * unfold is_bound_port in Hb. rewrite Eb in Hb. discriminate Hb.
        * reflexivity.
    - right. destruct Hfe_ho as [fh [i [cc [ph Hbody]]]].
      destruct Hbody as [Hfe_fh Hrest].
      destruct Hrest as [Hib_fh Hrest].
      destruct Hrest as [Hwp_fh Hrest].
      destruct Hrest as [Hbp_fh Hrest].
      destruct Hrest as [Hcc_fh Hrest].
      destruct Hrest as [Hcin_fh Hrest].
      destruct Hrest as [Hho_fh Hq_eq].
      unfold is_fresh_handoff_target. exists ph. split.
      { exists cc. split. { exact Hcin_fh. } { exact Hho_fh. } }
      { exact Hq_eq. }
  Qed.

  Local Lemma comb_resolve_r1res_to_partner (f' q esc : port_ref)
    (Hq_wb : is_wire_bound_pos A Ar c d r2 q = true)
    (Hwp : wire_partner_of A Ar c d r2 q = Some esc)
    (Hr : r1res f' = Some q)
    (B : nat) (e : port_ref) (HB : comb_resolve B esc = Some e) :
    exists B', comb_resolve B' f' = Some e.
  Proof.
    unfold r1res, sc_bb1 in Hr.
    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) f' q Hr)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    assert (Hq_bound_r2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q = true).
    { exact (wire_bound_implies_bound A Ar c d r2 q Hq_wb). }
    assert (Hq_not_r1bound : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q = false).
    { destruct q as [x p].
      destruct (r2bound_cd_port (x, p) Hq_bound_r2) as [Hx|Hx]; simpl in *.
      - unfold is_bound_port, bound_pos_of.
        assert (Hxa : Nat.eqb x a = false). { apply (proj2 (Nat.eqb_neq x a)). rewrite Hx. apply not_eq_sym. exact (proj1 Hdisj). }
        assert (Hxb : Nat.eqb x b = false). { apply (proj2 (Nat.eqb_neq x b)). rewrite Hx. apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))). }
        rewrite Hxa, Hxb. reflexivity.
      - unfold is_bound_port, bound_pos_of.
        assert (Hxa : Nat.eqb x a = false). { apply (proj2 (Nat.eqb_neq x a)). rewrite Hx. apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
        assert (Hxb : Nat.eqb x b = false). { apply (proj2 (Nat.eqb_neq x b)). rewrite Hx. apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
        rewrite Hxa, Hxb. reflexivity. }
    destruct Hfe_or as [Hfe_plain|Hfe_ho].
    - assert (Hstep : t_step A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) bterm = None).
      { unfold t_step. rewrite (proj1 Hfe_plain). rewrite Hq_not_r1bound. reflexivity. }
      exists (B + length (f' :: tl)).
      rewrite (comb_resolve_r1chain_step B f' (f' :: tl) bterm q esc Htc Hlast Hstep (proj1 Hfe_plain) Hq_wb Hwp).
      exact HB.
    - destruct Hfe_ho as [fh [i [cc [ph Hbody]]]].
      destruct Hbody as [Hfe_fh Hrest].
      destruct Hrest as [Hib_fh Hrest].
      destruct Hrest as [Hwp_fh Hrest].
      destruct Hrest as [Hbp_fh Hrest].
      destruct Hrest as [Hcc_fh Hrest].
      destruct Hrest as [Hcin_fh Hrest].
      destruct Hrest as [Hho_fh Hq_eq].
      exfalso.
      assert (Hq_fresh : q = freshen_pr A N ph). { exact Hq_eq. }
      rewrite Hq_fresh in Hq_bound_r2.
      unfold freshen_pr in Hq_bound_r2. simpl in Hq_bound_r2.
      destruct (r2bound_cd_port (fresh_id A N (fst ph), snd ph) Hq_bound_r2) as [Hq|Hq]; simpl in *.
      + unfold fresh_id in Hq. simpl in Hq.
        pose proof (agent_id_le_max_agent_id A N c Hc). lia.
      + unfold fresh_id in Hq. simpl in Hq.
        pose proof (agent_id_le_max_agent_id A N d Hd). lia.
  Qed.

  (* [r1res] segment ending at a [c d]-non-wire-bound [q]: either the
     [r1] chain stops plainly at [q] (and the combined walk from [f']
     stops at [q] too), or it ends in a hand-off, freshening [q] in [N]. *)
  Local Lemma comb_resolve_r1res_stop_or_fresh (f' q : port_ref)
    (Hq_r2 : is_wire_bound_pos A Ar c d r2 q = false)
    (Hr : r1res f' = Some q) :
    (exists B, comb_resolve B f' = Some q) \/ is_fresh_handoff_target A Ar N r1 q.
  Proof.
    unfold r1res, sc_bb1 in Hr.
    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) f' q Hr)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    destruct Hfe_or as [Hfe_plain|Hfe_ho].
    - left. exists (length (f' :: tl)).
      apply (comb_resolve_r1chain_stop 0 f' (f' :: tl) bterm q Htc Hlast).
      + unfold t_step. rewrite (proj1 Hfe_plain). rewrite (proj2 Hfe_plain). reflexivity.
      + exact (proj1 Hfe_plain).
      + assert (Hb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q = false).
        { exact (proj2 Hfe_plain). }
        unfold is_wire_bound_pos.
        destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) eqn:Eb.
        * unfold is_bound_port in Hb. rewrite Eb in Hb. discriminate Hb.
        * reflexivity.
      + exact Hq_r2.
    - right. destruct Hfe_ho as [fh [i [cc [ph Hbody]]]].
      destruct Hbody as [Hfe_fh Hrest].
      destruct Hrest as [Hib_fh Hrest].
      destruct Hrest as [Hwp_fh Hrest].
      destruct Hrest as [Hbp_fh Hrest].
      destruct Hrest as [Hcc_fh Hrest].
      destruct Hrest as [Hcin_fh Hrest].
      destruct Hrest as [Hho_fh Hq_eq].
      unfold is_fresh_handoff_target. exists ph. split.
      { exists cc. split. { exact Hcin_fh. } { exact Hho_fh. } }
      { exact Hq_eq. }
  Qed.

  (* The [sc_N2]-to-[comb_resolve] bridge in trichotomy form. From an
     [sc_N2]-level hand-off resolution, either the combined walk from
     [p] resolves (the case [comb_filter_r1_term] consumes), or [t]
     is an [r1] hand-off freshening in [sc_N2], or it is an [r2]
     hand-off freshening in [N] reached through a diversion. Fuel
     induction on [n]; a diversion step is discharged by the two
     [r2res] segment lemmas above. (This superseded the plain-resolution
     [sc_wl_char] bridge, removed as dead code.) *)
  Local Lemma comb_resolve_exists_of_scN2_resolve (n : nat) (p t : port_ref)
    (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n p = Some t) :
    (exists B e, comb_resolve B p = Some e)
    \/ is_fresh_handoff_target A Ar sc_N2 r1 t
    \/ is_fresh_handoff_target A Ar N r2 t.
  Proof.
    revert p t Hp Hpc Hpd Hres.
    induction n as [|n' IH]; intros p t Hp Hpc Hpd Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [g|] eqn:Hg.
      + destruct (is_wire_bound_pos A Ar a b r1 g) eqn:Hgb.
        * destruct (wire_partner_of A Ar a b r1 g) as [g'|] eqn:Hwp.
          -- assert (Hg_r2 : is_wire_bound_pos A Ar c d r2 g = false).
             { destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e g)).
             { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hg_r2. reflexivity. }
             assert (Hrw : rw2'e g = g).
             { apply (rw2e_id_of_not_bound g).
               destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n' g' = Some t).
             { simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. rewrite Hrw in Hres.
               destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) eqn:Hbd.
               - rewrite Hwp in Hres. exact Hres.
               - exfalso. assert (Hb2 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g = true).
                 { exact (wire_bound_implies_bound A Ar a b r1 g Hgb). }
                 rewrite Hbd in Hb2. discriminate Hb2. }
             assert (Hg'_wb : is_wire_bound_pos A Ar a b r1 g' = true).
             { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 g g' Hgb Hwp). }
             assert (Hg'_ab : fst g' = a \/ fst g' = b).
             { exact (r1bound_ab_port g' (wire_bound_implies_bound A Ar a b r1 g' Hg'_wb)). }
             assert (Hp' : has_agent A N (fst g')).
             { destruct Hg'_ab as [Hq|Hq]. - rewrite Hq. exact Ha. - rewrite Hq. exact Hb. }
             assert (Hpc' : fst g' <> c).
             { destruct Hg'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 Hdisj). - rewrite Hq. exact (proj1 (proj2 (proj2 Hdisj))). }
             assert (Hpd' : fst g' <> d).
             { destruct Hg'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 (proj2 Hdisj)). - rewrite Hq. exact (proj2 (proj2 (proj2 Hdisj))). }
             destruct (IH g' t Hp' Hpc' Hpd' Hres') as [[B [e HB]]|[Hfresh|[ph Hph]]].
             +++ left. exists (S B), e. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hwp. exact HB.
             +++ right. left. exact Hfresh.
             +++ right. right. exists ph. exact Hph.
          -- assert (Hg_r2 : is_wire_bound_pos A Ar c d r2 g = false).
             { destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e g)).
             { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hg_r2. reflexivity. }
             assert (Hrw : rw2'e g = g).
             { apply (rw2e_id_of_not_bound g).
               destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. rewrite Hrw in Hres.
             destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) eqn:Hbd.
             ++ rewrite Hwp in Hres.
                destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) as [i|] eqn:Hbp.
                ** destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
                   --- destruct (handoff_port A cc) as [pr|] eqn:Hho.
                       *** injection Hres as Ht_eq. symmetry in Ht_eq.
                           right. left. exists pr. split.
                           ---- exists cc. split.
                                ++++ unfold conn_of_bound in Hcc.
                                     exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)).
                                ++++ exact Hho.
                           ---- exact Ht_eq.
                       *** simpl in Hres. discriminate Hres.
                   --- simpl in Hres. discriminate Hres.
                ** simpl in Hres. discriminate Hres.
             ++ exfalso. assert (Hb2 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g = true).
                { exact (wire_bound_implies_bound A Ar a b r1 g Hgb). }
                rewrite Hbd in Hb2. discriminate Hb2.
        * destruct (is_wire_bound_pos A Ar c d r2 g) eqn:Hgc.
          -- destruct (wire_partner_of A Ar c d r2 g) as [g'|] eqn:Hwp.
             ++ assert (Hfe_sc : far_endpoint A sc_N2 p = r2_jump g).
                { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hgc. reflexivity. }
                assert (Hfe_sc2 : far_endpoint A sc_N2 p = r2res g').
                { rewrite Hfe_sc. unfold r2_jump. rewrite Hwp. reflexivity. }
                destruct (r2res g') as [f|] eqn:Hr.
                ** destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbf.
                   --- destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwpf.
                       ---- assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n' f' = Some t).
                            { simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. rewrite Hwpf in Hres. exact Hres. }
                            assert (Hf_wb : is_wire_bound_pos A Ar a b r1 f = true).
                            { exact (wire_partner_Some_is_wire_bound A Ar a b r1 f f' Hwpf). }
                            assert (Hf'_ab : fst f' = a \/ fst f' = b).
                            { exact (r1bound_ab_port f' (wire_bound_implies_bound A Ar a b r1 f' (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f' Hf_wb Hwpf))). }
                            assert (Hp' : has_agent A N (fst f')).
                            { destruct Hf'_ab as [Hq|Hq]. - rewrite Hq. exact Ha. - rewrite Hq. exact Hb. }
                            assert (Hpc' : fst f' <> c).
                            { destruct Hf'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 Hdisj). - rewrite Hq. exact (proj1 (proj2 (proj2 Hdisj))). }
                            assert (Hpd' : fst f' <> d).
                            { destruct Hf'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 (proj2 Hdisj)). - rewrite Hq. exact (proj2 (proj2 (proj2 Hdisj))). }
                            destruct (IH f' t Hp' Hpc' Hpd' Hres') as [[B [e HB]]|[Hfresh|[ph Hph]]].
                            ++++ left. destruct (comb_resolve_r2res_to_partner g' f f' Hf_wb Hwpf Hr B e HB) as [B' HB'].
                                 exists (S B'), e. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. simpl. rewrite Hwp. exact HB'.
                            ++++ right. left. exact Hfresh.
                            ++++ right. right. exists ph. exact Hph.
                       ---- simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. rewrite Hwpf in Hres.
                            destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) as [i|] eqn:Hbp.
                            { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
                              - destruct (handoff_port A cc) as [pr|] eqn:Hho.
                                + injection Hres as Ht_eq. symmetry in Ht_eq.
                                  right. left. exists pr. split.
                                  * exists cc. split.
                                    -- unfold conn_of_bound in Hcc.
                                       exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)).
                                    -- exact Hho.
                                  * exact Ht_eq.
                                + simpl in Hres. discriminate Hres.
                              - simpl in Hres. discriminate Hres. }
                            { simpl in Hres. discriminate Hres. }
                   --- assert (Hf_wb_r1 : is_wire_bound_pos A Ar a b r1 f = false).
                       { unfold is_wire_bound_pos.
                         destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Eb.
                         - unfold is_bound_port in Hbf. rewrite Eb in Hbf. discriminate Hbf.
                         - reflexivity. }
                       assert (Ht_eq : t = f).
                       { simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. simpl in Hres. injection Hres as Heq. symmetry. exact Heq. }
                       destruct (comb_resolve_r2res_stop_or_fresh g' f Hf_wb_r1 Hr) as [[B HB]|Hfresh].
                       ++++ left. exists (S B), f. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. simpl. rewrite Hwp. exact HB.
                       ++++ right. right. rewrite Ht_eq. exact Hfresh.
                ** simpl in Hres. rewrite Hfe_sc2 in Hres. simpl in Hres. discriminate Hres.
             ++ assert (Hfe_sc : far_endpoint A sc_N2 p = None).
                { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hgc. simpl. unfold r2_jump. rewrite Hwp. reflexivity. }
                simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. discriminate Hres.
          -- assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e g)).
             { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hgc. reflexivity. }
             simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres.
             destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e g)) eqn:Hbd.
             ++ assert (Hg_eq : g = rw2'e g). { exact (rw2e_r1bound_fixed g Hbd). }
                rewrite <- Hg_eq in Hres.
                destruct (wire_partner_of A Ar a b r1 g) as [g'|] eqn:Hwp.
                ** exfalso. assert (Hwb : is_wire_bound_pos A Ar a b r1 g = true).
                   { exact (wire_partner_Some_is_wire_bound A Ar a b r1 g g' Hwp). }
                   rewrite Hgb in Hwb. discriminate Hwb.
                ** destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) as [i|] eqn:Hbp.
                   { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
                     - destruct (handoff_port A cc) as [pr|] eqn:Hho.
                       + injection Hres as Ht_eq. symmetry in Ht_eq.
                         right. left. exists pr. split.
                         * exists cc. split.
                           -- unfold conn_of_bound in Hcc.
                              exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)).
                           -- exact Hho.
                         * exact Ht_eq.
                       + simpl in Hres. discriminate Hres.
                     - simpl in Hres. discriminate Hres. }
                   { simpl in Hres. discriminate Hres. }
             ++ left. exists 1, g. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. reflexivity.
      + assert (Hfe : far_endpoint A sc_N2 p = None).
        { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. reflexivity. }
        simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  Local Lemma handoff_not_wire_bound (a1 a2 : nat) (r : Rule A) (e : port_ref)
      (i : nat) (cc : connection A) (pr : port_ref)
      (Hbp : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = Some i)
      (Hcc : conn_of_bound A (ru_conn r) i = Some cc)
      (Hho : handoff_port A cc = Some pr) :
    is_wire_bound_pos A Ar a1 a2 r e = false.
  Proof.
    unfold is_wire_bound_pos. rewrite Hbp. rewrite Hcc.
    destruct cc as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2].
    - simpl in Hho. discriminate Hho.
    - reflexivity.
    - reflexivity.
    - simpl in Hho. discriminate Hho.
  Qed.

  (* Walk version of [comb_resolve_r1chain_step]: following an [r1] [t_chain]
     from [q] to its terminal [t] (whose far endpoint [e] is [r2]-wire-bound
     with partner [esc]) reaches [esc], and from there the walk continues as
     the walk from [esc]; so a terminal form [pre ++ bl :: nil] from [esc]
     lifts to a terminal form from [q]. *)
  Local Lemma comb_walk_r1chain_to_partner (q : port_ref) (l : list port_ref)
      (t e esc : port_ref)
      (Hchain : t_chain A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) q l)
      (Hlast : t_last l = Some t)
      (Hfe_t : far_endpoint A N t = Some e)
      (Hnb1 : is_wire_bound_pos A Ar a b r1 e = false)
      (Hwbe : is_wire_bound_pos A Ar c d r2 e = true)
      (Hwp : wire_partner_of A Ar c d r2 e = Some esc)
      (B : nat) (pre : list port_ref) (bl : port_ref)
      (Hw : comb_walk B esc = pre ++ bl :: nil) :
    exists B' pre', comb_walk B' q = pre' ++ bl :: nil.
  Proof.
    induction Hchain as [Hbase | pb ptl Hrest Hch Hch2 IH].
    - injection Hlast as Htq. subst t.
      assert (Hwstep : comb_walk (S B) Hbase = Hbase :: comb_walk B esc).
      { unfold comb_walk. cbn. rewrite Hfe_t. cbn. rewrite Hnb1. cbn.
        rewrite Hwbe. cbn. rewrite Hwp. cbn. reflexivity. }
      exists (S B), (Hbase :: pre). rewrite Hwstep. rewrite Hw. reflexivity.
    - assert (Hlast' : t_last (ptl :: Hrest) = Some t).
      { rewrite (t_last_cons pb (ptl :: Hrest) (cons_ne_nil ptl Hrest)) in Hlast.
        exact Hlast. }
      destruct (IH Hlast') as [B' [pre' Hw']].
      exists (S B'), (pb :: pre').
      pose proof (t_step_Some_char A Ar N a b r1
                (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) pb ptl Hch) as Hstc.
      destruct Hstc as [f [Hfe0 [Hbp0 Hwp0]]].
      assert (Hf_r1wb : is_wire_bound_pos A Ar a b r1 f = true).
      { exact (wire_partner_Some_is_wire_bound A Ar a b r1 f ptl Hwp0). }
      assert (Hwstep : comb_walk (S B') pb = pb :: comb_walk B' ptl).
      { unfold comb_walk. cbn. rewrite Hfe0. cbn.
        rewrite Hf_r1wb. cbn. rewrite Hwp0. cbn. reflexivity. }
      rewrite Hwstep. rewrite Hw'. reflexivity.
  Qed.

  (* Every [r1res] segment ending at an [r2]-non-wire-bound [q] is also
     resolved by the combined walk: in the plain case to [q] itself, in
     the hand-off case to the hand-off port [fh] (not to its freshened
     image, which the combined walk never produces). *)
  Local Lemma comb_resolve_r1res_comb (f' q : port_ref)
      (Hq_r2 : is_wire_bound_pos A Ar c d r2 q = false)
      (Hr : r1res f' = Some q) :
    exists B e, comb_resolve B f' = Some e.
  Proof.
    unfold r1res, sc_bb1 in Hr.
    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) f' q Hr)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    destruct Hfe_or as [[Hfe_b Hnb]|[fh [i [cc [ph Hbody]]]]].
    - exists (length (f' :: tl)), q.
      apply (comb_resolve_r1chain_stop 0 f' (f' :: tl) bterm q Htc Hlast).
      + unfold t_step. rewrite Hfe_b. rewrite Hnb. reflexivity.
      + exact Hfe_b.
      + unfold is_wire_bound_pos.
        destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) eqn:Eb.
        * unfold is_bound_port in Hnb. rewrite Eb in Hnb. discriminate Hnb.
        * reflexivity.
      + exact Hq_r2.
    - destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Hq_eq]]]]]]].
      exists (length (f' :: tl)), fh.
      apply (comb_resolve_r1chain_stop 0 f' (f' :: tl) bterm fh Htc Hlast).
      + unfold t_step. rewrite Hfe_fh. rewrite Hib_fh. rewrite Hwp_fh. reflexivity.
      + exact Hfe_fh.
      + exact (handoff_not_wire_bound a b r1 fh i cc ph Hbp_fh Hcc_fh Hho_fh).
      + assert (Hbnd2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d fh = false).
        { exact (sc_bound_r1_not_r2bound fh Hib_fh). }
        unfold is_wire_bound_pos.
        destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d fh) eqn:Eb.
        * unfold is_bound_port in Hbnd2. rewrite Eb in Hbnd2. discriminate Hbnd2.
        * reflexivity.
  Qed.

  (* Mirror of [comb_resolve_exists_of_scN2_resolve] for [sc_N1]:
     from an [sc_N1]-level [r2] resolution, either the combined walk
     from [p] resolves, or [t] is an [r2] hand-off freshening in
     [sc_N1], or it is an [r1] hand-off freshening in [N] reached
     through a diversion. Fuel induction on [n]; a diversion step is
     discharged by the two [r1res] segment lemmas above. *)
  Local Lemma comb_resolve_exists_of_scN1_resolve (n : nat) (p t : port_ref)
    (Hp : has_agent A N (fst p)) (Hpa : fst p <> a) (Hpb : fst p <> b)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n p = Some t) :
    (exists B e, comb_resolve B p = Some e)
    \/ (exists pr B pre bl g i cc,
          comb_walk B p = pre ++ bl :: nil
          /\ far_endpoint A N bl = Some g
          /\ is_wire_bound_pos A Ar c d r2 g = true
          /\ wire_partner_of A Ar c d r2 g = None
          /\ bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g = Some i
          /\ conn_of_bound A (ru_conn r2) i = Some cc
          /\ In cc (ru_conn r2)
          /\ handoff_port A cc = Some pr
          /\ t = freshen_pr A sc_N1 pr)
    \/ (exists pr B pre bl g i cc,
          comb_walk B p = pre ++ bl :: nil
          /\ far_endpoint A N bl = Some g
          /\ is_wire_bound_pos A Ar a b r1 g = true
          /\ wire_partner_of A Ar a b r1 g = None
          /\ bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g = Some i
          /\ conn_of_bound A (ru_conn r1) i = Some cc
          /\ In cc (ru_conn r1)
          /\ handoff_port A cc = Some pr
          /\ t = freshen_pr A N pr).
  Proof.
    revert p t Hp Hpa Hpb Hres.
    induction n as [|n' IH]; intros p t Hp Hpa Hpb Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [g|] eqn:Hg.
      + destruct (is_wire_bound_pos A Ar c d r2 g) eqn:Hgc.
        * destruct (wire_partner_of A Ar c d r2 g) as [g'|] eqn:Hwp.
          -- assert (Hga : is_wire_bound_pos A Ar a b r1 g = false).
             { exact (sc_f_not_r1wb g Hgc). }
             assert (Hfe_sc : far_endpoint A sc_N1 p = Some (rw1e g)).
             { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hg. simpl. rewrite Hga. reflexivity. }
             assert (Hrw : rw1e g = g). { exact (rw1e_id_r2wb g Hgc). }
             assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n' g' = Some t).
             { simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. rewrite Hrw in Hres.
               destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g) eqn:Hbd.
               - rewrite Hwp in Hres. exact Hres.
               - exfalso. assert (Hb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g = true).
                 { exact (wire_bound_implies_bound A Ar c d r2 g Hgc). }
                 rewrite Hbd in Hb2. discriminate Hb2. }
             assert (Hg'_wb : is_wire_bound_pos A Ar c d r2 g' = true).
             { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 g g' Hgc Hwp). }
             assert (Hg'_cd : fst g' = c \/ fst g' = d).
             { exact (r2bound_cd_port g' (wire_bound_implies_bound A Ar c d r2 g' Hg'_wb)). }
             assert (Hp' : has_agent A N (fst g')).
             { destruct Hg'_cd as [Hq|Hq]. - rewrite Hq. exact Hc. - rewrite Hq. exact Hd. }
             assert (Hpa' : fst g' <> a).
             { destruct Hg'_cd as [Hq|Hq]. - rewrite Hq. apply not_eq_sym. exact (proj1 Hdisj). - rewrite Hq. apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
             assert (Hpb' : fst g' <> b).
             { destruct Hg'_cd as [Hq|Hq]. - rewrite Hq. apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))). - rewrite Hq. apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
             destruct (IH g' t Hp' Hpa' Hpb' Hres') as
               [[B [e HB]]
               | [[pr0 [B0 [pre0 [bl0 [g0 [i0 [cc0 [Hwalk0 [Hfar0 [Hwb0 [Hwp0 [Hbp0 [Hcc0 [Hcin0 [Hho0 Ht0]]]]]]]]]]]]]]]
               | [pr1 [B1 [pre1 [bl1 [g1 [i1 [cc1 [Hwalk1 [Hfar1 [Hwb1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Ht1]]]]]]]]]]]]]]]]].
             +++ left. exists (S B), e. simpl. rewrite Hg. simpl. rewrite Hga. simpl. rewrite Hgc. simpl. rewrite Hwp. exact HB.
             +++ assert (Hwstep : comb_walk (S B0) p = p :: comb_walk B0 g').
                 { unfold comb_walk. cbn. rewrite Hg. cbn. rewrite Hga. cbn.
                   rewrite Hgc. cbn. rewrite Hwp. cbn. reflexivity. }
                 assert (Hwalk_p : comb_walk (S B0) p = (p :: pre0) ++ bl0 :: nil).
                 { rewrite Hwstep. rewrite Hwalk0. reflexivity. }
                 right. left. exists pr0, (S B0), (p :: pre0), bl0, g0, i0, cc0.
                 split. { exact Hwalk_p. } repeat split; assumption.
             +++ assert (Hwstep : comb_walk (S B1) p = p :: comb_walk B1 g').
                 { unfold comb_walk. cbn. rewrite Hg. cbn. rewrite Hga. cbn.
                   rewrite Hgc. cbn. rewrite Hwp. cbn. reflexivity. }
                 assert (Hwalk_p : comb_walk (S B1) p = (p :: pre1) ++ bl1 :: nil).
                 { rewrite Hwstep. rewrite Hwalk1. reflexivity. }
                 right. right. exists pr1, (S B1), (p :: pre1), bl1, g1, i1, cc1.
                 split. { exact Hwalk_p. } repeat split; assumption.
          -- assert (Hga : is_wire_bound_pos A Ar a b r1 g = false).
             { exact (sc_f_not_r1wb g Hgc). }
             assert (Hfe_sc : far_endpoint A sc_N1 p = Some (rw1e g)).
             { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hg. simpl. rewrite Hga. reflexivity. }
             assert (Hrw : rw1e g = g). { exact (rw1e_id_r2wb g Hgc). }
             simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. rewrite Hrw in Hres.
             destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g) eqn:Hbd.
             ++ rewrite Hwp in Hres.
                destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g) as [i|] eqn:Hbp.
                ** destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc.
                   --- destruct (handoff_port A cc) as [pr|] eqn:Hho.
                       *** injection Hres as Ht_eq. symmetry in Ht_eq.
                           assert (Hwstep : comb_walk 1 p = p :: nil).
                           { unfold comb_walk. cbn. rewrite Hg. cbn. rewrite Hga. cbn.
                             rewrite Hgc. cbn. rewrite Hwp. cbn. reflexivity. }
                           right. left. exists pr, 1, nil, p, g, i, cc.
                           split. { simpl. exact Hwstep. }
                           split. { exact Hg. }
                           split. { exact Hgc. }
                           split. { exact Hwp. }
                           split. { exact Hbp. }
                           split. { exact Hcc. }
                           split.
                           { unfold conn_of_bound in Hcc.
                             exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r2) Hcc)). }
                           split. { exact Hho. }
                           { exact Ht_eq. }
                       *** simpl in Hres. discriminate Hres.
                   --- simpl in Hres. discriminate Hres.
                ** simpl in Hres. discriminate Hres.
             ++ exfalso. assert (Hb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g = true).
                { exact (wire_bound_implies_bound A Ar c d r2 g Hgc). }
                rewrite Hbd in Hb2. discriminate Hb2.
        * destruct (is_wire_bound_pos A Ar a b r1 g) eqn:Hgb.
          -- destruct (wire_partner_of A Ar a b r1 g) as [g'|] eqn:Hwp.
             ++ assert (Hfe_sc : far_endpoint A sc_N1 p = r1_jump g).
                { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hg. simpl. rewrite Hgb. reflexivity. }
                assert (Hfe_sc2 : far_endpoint A sc_N1 p = r1res g').
                { rewrite Hfe_sc. unfold r1_jump. rewrite Hwp. reflexivity. }
                destruct (r1res g') as [f|] eqn:Hr.
                ** destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbf.
                   --- destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwpf.
                       ---- assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n' f' = Some t).
                            { simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. rewrite Hwpf in Hres. exact Hres. }
                            assert (Hf_wb : is_wire_bound_pos A Ar c d r2 f = true).
                            { exact (wire_partner_Some_is_wire_bound A Ar c d r2 f f' Hwpf). }
                            assert (Hf'_cd : fst f' = c \/ fst f' = d).
                            { exact (r2bound_cd_port f' (wire_bound_implies_bound A Ar c d r2 f' (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f' Hf_wb Hwpf))). }
                            assert (Hp' : has_agent A N (fst f')).
                            { destruct Hf'_cd as [Hq|Hq]. - rewrite Hq. exact Hc. - rewrite Hq. exact Hd. }
                            assert (Hpa' : fst f' <> a).
                            { destruct Hf'_cd as [Hq|Hq]. - rewrite Hq. apply not_eq_sym. exact (proj1 Hdisj). - rewrite Hq. apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
                            assert (Hpb' : fst f' <> b).
                            { destruct Hf'_cd as [Hq|Hq]. - rewrite Hq. apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))). - rewrite Hq. apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
                             destruct (IH f' t Hp' Hpa' Hpb' Hres') as
                               [[B [e HB]]
                               | [[pr0 [B0 [pre0 [bl0 [g0 [i0 [cc0 [Hwalk0 [Hfar0 [Hwb0 [Hwp0 [Hbp0 [Hcc0 [Hcin0 [Hho0 Ht0]]]]]]]]]]]]]]]
                               | [pr1 [B1 [pre1 [bl1 [g1 [i1 [cc1 [Hwalk1 [Hfar1 [Hwb1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Ht1]]]]]]]]]]]]]]]]].
                             ++++ left. destruct (comb_resolve_r1res_to_partner g' f f' Hf_wb Hwpf Hr B e HB) as [B' HB'].
                                  exists (S B'), e. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hwp. exact HB'.
                             ++++ assert (Hwalk_g' : exists Bg preg, comb_walk Bg g' = preg ++ bl0 :: nil).
                                  { unfold r1res, sc_bb1 in Hr.
                                    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1
                                                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g' f Hr)
                                      as [tl [bterm [Htc [Hlast Hfe_or]]]].
                                    destruct Hfe_or as [[Hfe_b Hnb]|[fh [ih [cch [phh Hbody]]]]].
                                    - assert (Hnb1_f : is_wire_bound_pos A Ar a b r1 f = false).
                                      { unfold is_wire_bound_pos.
                                        destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Eb.
                                        * unfold is_bound_port in Hnb. rewrite Eb in Hnb. discriminate Hnb.
                                        * reflexivity. }
                                      exact (comb_walk_r1chain_to_partner g' (g' :: tl) bterm f f' Htc Hlast Hfe_b Hnb1_f Hf_wb Hwpf B0 pre0 bl0 Hwalk0).
                                    - destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Hf_eq]]]]]]].
                                      exfalso.
                                      assert (Hf_bound_r2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f = true).
                                      { exact (wire_bound_implies_bound A Ar c d r2 f Hf_wb). }
                                      rewrite Hf_eq in Hf_bound_r2.
                                      unfold freshen_pr in Hf_bound_r2. simpl in Hf_bound_r2.
                                      destruct (r2bound_cd_port (fresh_id A N (fst phh), snd phh) Hf_bound_r2) as [Hq|Hq]; simpl in *.
                                      + unfold fresh_id in Hq. simpl in Hq.
                                        pose proof (agent_id_le_max_agent_id A N c Hc). lia.
                                      + unfold fresh_id in Hq. simpl in Hq.
                                        pose proof (agent_id_le_max_agent_id A N d Hd). lia. }
                                  destruct Hwalk_g' as [Bg [preg Hwalk_g']].
                                  assert (Hwstep : comb_walk (S Bg) p = p :: comb_walk Bg g').
                                  { unfold comb_walk. cbn. rewrite Hg. cbn. rewrite Hgb. cbn. rewrite Hwp. cbn. reflexivity. }
                                  assert (Hwalk_p : comb_walk (S Bg) p = (p :: preg) ++ bl0 :: nil).
                                  { rewrite Hwstep. rewrite Hwalk_g'. reflexivity. }
                                  right. left. exists pr0, (S Bg), (p :: preg), bl0, g0, i0, cc0.
                                  split. { exact Hwalk_p. } repeat split; assumption.
                             ++++ assert (Hwalk_g' : exists Bg preg, comb_walk Bg g' = preg ++ bl1 :: nil).
                                  { unfold r1res, sc_bb1 in Hr.
                                    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1
                                                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g' f Hr)
                                      as [tl [bterm [Htc [Hlast Hfe_or]]]].
                                    destruct Hfe_or as [[Hfe_b Hnb]|[fh [ih [cch [phh Hbody]]]]].
                                    - assert (Hnb1_f : is_wire_bound_pos A Ar a b r1 f = false).
                                      { unfold is_wire_bound_pos.
                                        destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Eb.
                                        * unfold is_bound_port in Hnb. rewrite Eb in Hnb. discriminate Hnb.
                                        * reflexivity. }
                                      exact (comb_walk_r1chain_to_partner g' (g' :: tl) bterm f f' Htc Hlast Hfe_b Hnb1_f Hf_wb Hwpf B1 pre1 bl1 Hwalk1).
                                    - destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Hf_eq]]]]]]].
                                      exfalso.
                                      assert (Hf_bound_r2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f = true).
                                      { exact (wire_bound_implies_bound A Ar c d r2 f Hf_wb). }
                                      rewrite Hf_eq in Hf_bound_r2.
                                      unfold freshen_pr in Hf_bound_r2. simpl in Hf_bound_r2.
                                      destruct (r2bound_cd_port (fresh_id A N (fst phh), snd phh) Hf_bound_r2) as [Hq|Hq]; simpl in *.
                                      + unfold fresh_id in Hq. simpl in Hq.
                                        pose proof (agent_id_le_max_agent_id A N c Hc). lia.
                                      + unfold fresh_id in Hq. simpl in Hq.
                                        pose proof (agent_id_le_max_agent_id A N d Hd). lia. }
                                  destruct Hwalk_g' as [Bg [preg Hwalk_g']].
                                  assert (Hwstep : comb_walk (S Bg) p = p :: comb_walk Bg g').
                                  { unfold comb_walk. cbn. rewrite Hg. cbn. rewrite Hgb. cbn. rewrite Hwp. cbn. reflexivity. }
                                  assert (Hwalk_p : comb_walk (S Bg) p = (p :: preg) ++ bl1 :: nil).
                                  { rewrite Hwstep. rewrite Hwalk_g'. reflexivity. }
                                  right. right. exists pr1, (S Bg), (p :: preg), bl1, g1, i1, cc1.
                                  split. { exact Hwalk_p. } repeat split; assumption.
                       ---- simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. rewrite Hwpf in Hres.
                            destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) as [i|] eqn:Hbp.
                            { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc.
                              - destruct (handoff_port A cc) as [pr|] eqn:Hho.
                                + injection Hres as Ht_eq. symmetry in Ht_eq.
                                  assert (Hf_r2wb_false : is_wire_bound_pos A Ar c d r2 f = false).
                                  { exact (handoff_not_wire_bound c d r2 f i cc pr Hbp Hcc Hho). }
                                  assert (Hcomb_g' : exists Bg, comb_resolve Bg g' = Some f).
                                  { unfold r1res, sc_bb1 in Hr.
                                    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1
                                                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g' f Hr)
                                      as [tl [bterm [Htc [Hlast Hfe_or]]]].
                                    destruct Hfe_or as [[Hfe_b Hnb]|[fh [ih [cch [phh Hbody]]]]].
                                    - exists (length (g' :: tl)).
                                      apply (comb_resolve_r1chain_stop 0 g' (g' :: tl) bterm f Htc Hlast).
                                      + unfold t_step. rewrite Hfe_b. rewrite Hnb. reflexivity.
                                      + exact Hfe_b.
                                      + unfold is_wire_bound_pos.
                                        destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Eb.
                                        * unfold is_bound_port in Hnb. rewrite Eb in Hnb. discriminate Hnb.
                                        * reflexivity.
                                      + exact Hf_r2wb_false.
                                    - destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Hf_eq]]]]]]].
                                      exfalso. rewrite Hf_eq in Hbf.
                                      unfold freshen_pr in Hbf. simpl in Hbf.
                                      destruct (r2bound_cd_port (fresh_id A N (fst phh), snd phh) Hbf) as [Hq|Hq]; simpl in *.
                                      + unfold fresh_id in Hq. simpl in Hq.
                                        pose proof (agent_id_le_max_agent_id A N c Hc). lia.
                                      + unfold fresh_id in Hq. simpl in Hq.
                                        pose proof (agent_id_le_max_agent_id A N d Hd). lia. }
                                  destruct Hcomb_g' as [Bg HBg].
                                  left. exists (S Bg), f. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hwp. exact HBg.
                                + simpl in Hres. discriminate Hres.
                              - simpl in Hres. discriminate Hres. }
                            { simpl in Hres. discriminate Hres. }
                   --- assert (Hf_wb_r2 : is_wire_bound_pos A Ar c d r2 f = false).
                       { unfold is_wire_bound_pos.
                         destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Eb.
                         - unfold is_bound_port in Hbf. rewrite Eb in Hbf. discriminate Hbf.
                         - reflexivity. }
                       assert (Ht_eq : t = f).
                       { simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. simpl in Hres. injection Hres as Heq. symmetry. exact Heq. }
                       destruct (comb_resolve_r1res_comb g' f Hf_wb_r2 Hr) as [B [e HB]].
                       left. exists (S B), e. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hwp. exact HB.
                ** assert (Hfe_sc_none : far_endpoint A sc_N1 p = None).
                   { rewrite Hfe_sc. unfold r1_jump. rewrite Hwp. exact Hr. }
                   simpl in Hres. rewrite Hfe_sc_none in Hres. simpl in Hres. discriminate Hres.
             ++ assert (Hfe_none : far_endpoint A sc_N1 p = None).
                { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hg. simpl. rewrite Hgb. simpl. unfold r1_jump. rewrite Hwp. reflexivity. }
                simpl in Hres. rewrite Hfe_none in Hres. simpl in Hres. discriminate Hres.
          -- assert (Hfe_sc : far_endpoint A sc_N1 p = Some (rw1e g)).
             { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hg. simpl. rewrite Hgb. reflexivity. }
             simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres.
             destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e g)) eqn:Hbd.
             ++ assert (Hg_eq : g = rw1e g). { exact (rw1e_r2bound_fixed g Hbd). }
                rewrite <- Hg_eq in Hres.
                destruct (wire_partner_of A Ar c d r2 g) as [g'|] eqn:Hwp.
                ** exfalso. assert (Hwb : is_wire_bound_pos A Ar c d r2 g = true).
                   { exact (wire_partner_Some_is_wire_bound A Ar c d r2 g g' Hwp). }
                   rewrite Hgc in Hwb. discriminate Hwb.
                ** destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g) as [i|] eqn:Hbp.
                   { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc.
                     - destruct (handoff_port A cc) as [pr|] eqn:Hho.
                       + injection Hres as Ht_eq. symmetry in Ht_eq.
                         left. exists 1, g. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. reflexivity.
                       + simpl in Hres. discriminate Hres.
                     - simpl in Hres. discriminate Hres. }
                   { simpl in Hres. discriminate Hres. }
             ++ left. exists 1, g. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. reflexivity.
      + assert (Hfe : far_endpoint A sc_N1 p = None).
        { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hg. reflexivity. }
        simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  (* [r1res] terminal reversal: if [p] is [r1]-wire-bound with partner [s]
     whose combined resolution is [e], and the [r1]-only resolution of [p]
     terminates at [j], then the combined resolution from [j] walks back
     along the [r1] chain (by [far_endpoint] symmetry and
     [wire_partner_sym]) and reaches the same [e]. The [r2]-wire-bound
     hypothesis on [j] excludes the hand-off terminal, whose freshened
     endpoint is bound to neither [c] nor [d]. This is the commonality
     step: applied to [p] = the [r1] partner of [f] and [s] = [f], it
     gives a combined resolution of [r1_jump f] to the [f]-terminal. *)
  Local Lemma comb_resolve_of_r1res (n : nat) (p s e j : port_ref) (B : nat)
    (Hwp : wire_partner_of A Ar a b r1 p = Some s)
    (Hcomb : comb_resolve B s = Some e)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1 n p = Some j)
    (Hcross : is_wire_bound_pos A Ar c d r2 j = true) :
    exists B', comb_resolve B' j = Some e.
  Proof.
    revert p s B Hwp Hcomb Hres.
    induction n as [|n' IH]; intros p s B Hwp Hcomb Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [q|] eqn:Hfe.
      unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) eqn:Hb.
      { destruct (wire_partner_of A Ar a b r1 q) as [p'|] eqn:Hwpq.
        { assert (Hfeq : far_endpoint A N q = Some p). { exact (far_endpoint_sym A Ar N Hwf p q Hfe). }
          assert (Hpb : is_wire_bound_pos A Ar a b r1 p = true). { exact (wire_partner_Some_is_wire_bound A Ar a b r1 p s Hwp). }
          assert (Hcomb_q : comb_resolve (S B) q = Some e).
          { simpl. rewrite Hfeq. simpl. rewrite Hpb. simpl. rewrite Hwp. exact Hcomb. }
          change (resolve_wire_endpoint_ho A Ar N a b r1 n' p' = Some j) in Hres.
          apply (IH p' q (S B)).
          { exact (wire_partner_sym A Ar a b r1 Hab Hc1 q p' Hwpq). }
          { exact Hcomb_q. }
          { exact Hres. } }
        { destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) as [i|] eqn:Hbp; simpl in Hres.
          { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc; simpl in Hres.
            { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
              { injection Hres as Hj. subst j.
                exfalso.
                assert (Hbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (freshen_pr A N pr) = true).
                { exact (wire_bound_implies_bound A Ar c d r2 (freshen_pr A N pr) Hcross). }
                destruct (r2bound_cd_port (freshen_pr A N pr) Hbd) as [Hfst|Hfst]; simpl in Hfst; unfold freshen_pr in Hfst; simpl in Hfst.
                - pose proof (agent_id_le_max_agent_id A N c Hc). unfold fresh_id in Hfst. lia.
                - pose proof (agent_id_le_max_agent_id A N d Hd). unfold fresh_id in Hfst. lia. }
              { discriminate Hres. } }
            { discriminate Hres. } }
          { discriminate Hres. } } }
      { injection Hres as Hj. subst j.
        assert (Hfeq : far_endpoint A N q = Some p). { exact (far_endpoint_sym A Ar N Hwf p q Hfe). }
        assert (Hpb : is_wire_bound_pos A Ar a b r1 p = true). { exact (wire_partner_Some_is_wire_bound A Ar a b r1 p s Hwp). }
        exists (S B). simpl. rewrite Hfeq. simpl. rewrite Hpb. simpl. rewrite Hwp. exact Hcomb. }
      unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  (* Commonality of the combined terminal, in [r1_jump] form: if [f]
     combined-resolves to [e] and [j = r1_jump f] is [r2]-wire-bound,
     then [j] combined-resolves to the same [e]. This is
     [comb_resolve_of_r1res] applied at the [r1] partner of [f]. *)
  Local Lemma comb_commonality_r1_jump (f e j : port_ref) (B : nat)
    (Hres : comb_resolve B f = Some e)
    (Hjump : r1_jump f = Some j)
    (Hcross : is_wire_bound_pos A Ar c d r2 j = true) :
    exists B', comb_resolve B' j = Some e.
  Proof.
    unfold r1_jump in Hjump. destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp; simpl in Hjump.
    { unfold r1res in Hjump.
      exact (comb_resolve_of_r1res sc_bb1 f' f e j B (wire_partner_sym A Ar a b r1 Hab Hc1 f f' Hwp) Hres Hjump Hcross). }
    { discriminate Hjump. }
  Qed.

  (* Reverse commonality of the combined terminal, in [r1_jump] form:
     if [j = r1_jump f] is [r2]-wire-bound and [j] combined-resolves
     to [e], then [f] combined-resolves to the same [e]. Dual to
     [comb_commonality_r1_jump]: the induction on the [r1res] fuel
     walks the [resolve_wire_endpoint_ho] chain from the [r1] partner
     of [f] to [j], inverting one [comb_resolve] step at each stage
     (via [far_endpoint_sym] and [wire_partner_sym]) instead of
     building one. The hand-off terminal is excluded by the
     [r2]-wire-bound hypothesis on [j], as in
     [comb_resolve_of_r1res]. *)
  Local Lemma comb_commonality_r1_jump_rev (f e j : port_ref) (B : nat)
    (Hjump : r1_jump f = Some j)
    (Hcross : is_wire_bound_pos A Ar c d r2 j = true)
    (Hcomb : comb_resolve B j = Some e) :
    exists B', comb_resolve B' f = Some e.
  Proof.
    unfold r1_jump in Hjump. destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwp; simpl in Hjump.
    - unfold r1res in Hjump.
      assert (Hkey : forall n p s e0 j0 B0,
        wire_partner_of A Ar a b r1 p = Some s ->
        resolve_wire_endpoint_ho A Ar N a b r1 n p = Some j0 ->
        is_wire_bound_pos A Ar c d r2 j0 = true ->
        comb_resolve B0 j0 = Some e0 ->
        exists B', comb_resolve B' s = Some e0).
      + induction n as [|n' IH]; intros p s e0 j0 B0 Hwp0 Hres0 Hcross0 Hcomb0.
        * simpl in Hres0. discriminate Hres0.
        * destruct (far_endpoint A N p) as [q|] eqn:Hfe.
          -- unfold resolve_wire_endpoint_ho in Hres0. simpl in Hres0. rewrite Hfe in Hres0. simpl in Hres0.
             destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) eqn:Hb.
             ++ destruct (wire_partner_of A Ar a b r1 q) as [p'|] eqn:Hwpq.
                ** change (resolve_wire_endpoint_ho A Ar N a b r1 n' p' = Some j0) in Hres0.
                   destruct (IH p' q e0 j0 B0 (wire_partner_sym A Ar a b r1 Hab Hc1 q p' Hwpq) Hres0 Hcross0 Hcomb0) as [B' Hcomb_q].
                   destruct B' as [|B'']; [simpl in Hcomb_q; discriminate Hcomb_q|].
                   exists B''.
                   assert (Hfeq : far_endpoint A N q = Some p). { exact (far_endpoint_sym A Ar N Hwf p q Hfe). }
                   assert (Hpb : is_wire_bound_pos A Ar a b r1 p = true). { exact (wire_partner_Some_is_wire_bound A Ar a b r1 p s Hwp0). }
                   simpl in Hcomb_q. rewrite Hfeq in Hcomb_q. simpl in Hcomb_q. rewrite Hpb in Hcomb_q. simpl in Hcomb_q. rewrite Hwp0 in Hcomb_q. exact Hcomb_q.
                ** destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) as [i|] eqn:Hbp; simpl in Hres0.
                   --- destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc; simpl in Hres0.
                       +++ destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres0.
                           *** injection Hres0 as Hj. subst j0.
                               exfalso.
                               assert (Hbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (freshen_pr A N pr) = true).
                               { exact (wire_bound_implies_bound A Ar c d r2 (freshen_pr A N pr) Hcross0). }
                               destruct (r2bound_cd_port (freshen_pr A N pr) Hbd) as [Hfst|Hfst]; simpl in Hfst; unfold freshen_pr in Hfst; simpl in Hfst.
                               ++++ pose proof (agent_id_le_max_agent_id A N c Hc). unfold fresh_id in Hfst. lia.
                               ++++ pose proof (agent_id_le_max_agent_id A N d Hd). unfold fresh_id in Hfst. lia.
                           *** discriminate Hres0.
                       +++ discriminate Hres0.
                   --- discriminate Hres0.
             ++ injection Hres0 as Hj. subst j0.
                destruct B0 as [|B']; [simpl in Hcomb0; discriminate Hcomb0|].
                exists B'.
                assert (Hfeq : far_endpoint A N q = Some p). { exact (far_endpoint_sym A Ar N Hwf p q Hfe). }
                assert (Hpb : is_wire_bound_pos A Ar a b r1 p = true). { exact (wire_partner_Some_is_wire_bound A Ar a b r1 p s Hwp0). }
                simpl in Hcomb0. rewrite Hfeq in Hcomb0. simpl in Hcomb0. rewrite Hpb in Hcomb0. simpl in Hcomb0. rewrite Hwp0 in Hcomb0. exact Hcomb0.
          -- unfold resolve_wire_endpoint_ho in Hres0. simpl in Hres0. rewrite Hfe in Hres0. simpl in Hres0. discriminate Hres0.
      + exact (Hkey sc_bb1 f' f e j B (wire_partner_sym A Ar a b r1 Hab Hc1 f f' Hwp) Hjump Hcross Hcomb).
    - discriminate Hjump.
  Qed.

  (* The [sc_N2] resolution of an [r1]-wire-bound port, under no
     hand-off, is the combined terminal of that port: the
     [comb_resolve] existence trichotomy kills the fresh
     disjuncts by [Hnoho], and [comb_filter_r1_term] plus
     [t_chain_terminal_unique] identifies the two terminals.
     This is the first half of [cross_resolve_comm_noho],
     factored out for the link-level bridge. *)
  Local Lemma scN2_res_eq_comb_of_noho (p t : port_ref)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some t)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    exists (B : nat) (e : port_ref),
      comb_resolve B p = Some e /\ t = e.
  Proof.
    assert (Hfab : fst p = a \/ fst p = b). { exact (r1bound_ab_port p (wire_bound_implies_bound A Ar a b r1 p Hp)). }
    assert (Hage_p : has_agent A N (fst p)). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Ha. } { exact Hb. } }
    assert (Hpc_p : fst p <> c). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact (proj1 Hdisj). } { exact (proj1 (proj2 (proj2 Hdisj))). } }
    assert (Hpd_p : fst p <> d). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact (proj1 (proj2 Hdisj)). } { exact (proj2 (proj2 (proj2 Hdisj))). } }
    destruct (comb_resolve_exists_of_scN2_resolve sc_bb1 p t Hage_p Hpc_p Hpd_p Hres) as [[B [e Hcomb]]|[Hfresh1|Hfresh2]].
    { exists B, e. split. { exact Hcomb. }
      destruct (comb_filter_r1_term B p e Hcomb) as [Hnil|Hex1].
      { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
        destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
      destruct Hex1 as [h [tl [last [Hfilt [Htc1 [Hlast1 [Hstep1 Hfe1]]]]]]].
      assert (Hh_p : h = p).
      { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
        destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
        rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
      subst h.
      destruct (resolve_ho_gives_t_chain A Ar sc_N2 a b r1 Hc1 sc_bb1 p t Hres) as [tl2 [bterm [Htc2 [Hlast2 Hfe_or]]]].
      destruct Hfe_or as [[Hfe2 Hnb2]|[fh [i [cc [ph Hbody]]]]].
      { assert (Hstep2 : t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) bterm = None).
        { unfold t_step. rewrite Hfe2. rewrite Hnb2. reflexivity. }
        assert (Hlast_eq : last = bterm).
        { exact (t_chain_terminal_unique A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p (p :: tl) (p :: tl2) last bterm Htc1 Htc2 Hlast1 Hstep1 Hlast2 Hstep2). }
        assert (Htrw : t = rw2'e e).
        { rewrite Hlast_eq in Hfe1. rewrite Hfe1 in Hfe2. injection Hfe2 as Ht. symmetry. exact Ht. }
        rewrite Htrw.
        apply (rw2e_id_of_not_bound e). exact (proj2 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
      { destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 _]]]]]]].
        exfalso. rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin1) in Hho1. discriminate Hho1. } }
    unfold is_fresh_handoff_target in Hfresh1. destruct Hfresh1 as [pr [[cc [Hcin Hho]] _]]. rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho.
    unfold is_fresh_handoff_target in Hfresh2. destruct Hfresh2 as [pr [[cc [Hcin Hho]] _]]. rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho.
  Qed.

  (* The [sc_N1] resolution of an [r2]-wire-bound port, under no
     hand-off, is its combined terminal. This is the second half
     of [cross_resolve_comm_noho], factored out for the
     link-level bridge: [comb_filter_r2_term] gives a terminating
     [sc_N1] chain whose far endpoint is [rw1e] of the combined
     terminal, and [rw1e] is the identity under [Hnoho]. *)
  Local Lemma scN1_res_eq_comb_of_noho (p e : port_ref) (B : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some e.
  Proof.
    assert (Hjcd : fst p = c \/ fst p = d). { exact (r2bound_cd_port p (wire_bound_implies_bound A Ar c d r2 p Hp)). }
    assert (Hage_p : has_agent A N (fst p)). { destruct Hjcd as [Hq|Hq]; rewrite Hq. { exact Hc. } { exact Hd. } }
    assert (He_agent : has_agent A N (fst e)). { exact (comb_resolve_result_in_N B p Hage_p e Hcomb). }
    destruct (comb_filter_r2_term B p e Hcomb) as [Hnil2|Hex2].
    { exfalso. destruct B as [|B'']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r2 (S B'') p Hp (comb_walk_S_nonnil B'' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil2. discriminate Hnil2. }
    destruct Hex2 as [h2 [tl2 [last2 [Hfilt2 [Htc2 [Hlast2 [Hstep2 Hfe2]]]]]]].
    assert (Hh2_p : h2 = p).
    { destruct B as [|B'']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r2 (S B'') p Hp (comb_walk_S_nonnil B'' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
      rewrite Hfilt0 in Hfilt2. injection Hfilt2 as Hh _. symmetry in Hh. rewrite Hh0 in Hh. symmetry. symmetry. exact Hh. }
    subst h2.
    assert (Hnb2_e : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
    { exact (proj2 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
    assert (Hrwe : rw1e e = e).
    { apply (rw1e_id_of_not_bound e). exact (proj1 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
    rewrite Hrwe in Hfe2.
    assert (Hlen : length (p :: tl2) <= sc_bb2).
    { unfold sc_bb2. exact (t_chain_terminating_len_bound A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) (proj1 Hap_cd) Hc2 p (p :: tl2) last2 Htc2 Hlast2 Hstep2 Hp). }
    exact (t_chain_terminating_resolves_ho A Ar sc_N1 c d r2 sc_bb2 p last2 (p :: tl2) e Htc2 Hlast2 Hstep2 Hfe2 Hnb2_e Hlen).
  Qed.

  (* The [sc_N1] resolution of an [r2]-wire-bound port, under no
     hand-off, is the combined terminal of that port: the mirror of
     [scN2_res_eq_comb_of_noho], via [comb_filter_r2_term] and
     [t_chain_terminal_unique] with [rw1e] the identity under
     [Hnoho]. *)
  Local Lemma scN1_res_comb_of_noho (p t : port_ref)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some t)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    exists (B : nat) (e : port_ref),
      comb_resolve B p = Some e /\ t = e.
  Proof.
    assert (Hjcd : fst p = c \/ fst p = d). { exact (r2bound_cd_port p (wire_bound_implies_bound A Ar c d r2 p Hp)). }
    assert (Hage_p : has_agent A N (fst p)). { destruct Hjcd as [Hq|Hq]; rewrite Hq. { exact Hc. } { exact Hd. } }
    assert (Hpa_p : fst p <> a). { destruct Hjcd as [Hq|Hq]; rewrite Hq. { apply not_eq_sym. exact (proj1 Hdisj). } { apply not_eq_sym. exact (proj1 (proj2 Hdisj)). } }
    assert (Hpb_p : fst p <> b). { destruct Hjcd as [Hq|Hq]; rewrite Hq. { apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))). } { apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). } }
    destruct (comb_resolve_exists_of_scN1_resolve sc_bb2 p t Hage_p Hpa_p Hpb_p Hres) as [[B [e Hcomb]]|[Hfresh1|Hfresh2]].
    { exists B, e. split. { exact Hcomb. }
      destruct (comb_filter_r2_term B p e Hcomb) as [Hnil|Hex].
      { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
        destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
      destruct Hex as [h [tl [last [Hfilt [Htc1 [Hlast1 [Hstep1 Hfe1]]]]]]].
      assert (Hh_p : h = p).
      { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
        destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
        rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
      subst h.
      destruct (resolve_ho_gives_t_chain A Ar sc_N1 c d r2 Hc2 sc_bb2 p t Hres) as [tl2 [bterm [Htc2 [Hlast2 Hfe_or]]]].
      destruct Hfe_or as [[Hfe2 Hnb2]|[fh [i [cc [ph Hbody]]]]].
      { assert (Hstep2 : t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bterm = None).
        { unfold t_step. rewrite Hfe2. rewrite Hnb2. reflexivity. }
        assert (Hlast_eq : last = bterm).
        { exact (t_chain_terminal_unique A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p (p :: tl) (p :: tl2) last bterm Htc1 Htc2 Hlast1 Hstep1 Hlast2 Hstep2). }
        assert (Htrw : t = rw1e e).
        { rewrite Hlast_eq in Hfe1. rewrite Hfe1 in Hfe2. injection Hfe2 as Ht. symmetry. exact Ht. }
        rewrite Htrw.
        apply (rw1e_id_of_not_bound e). exact (proj1 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
      { destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 _]]]]]]].
        exfalso. rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin1) in Hho1. discriminate Hho1. } }
    destruct Hfresh1 as [pr0 [B0 [pre0 [bl0 [g0 [i0 [cc0 [Hwalk0 [Hfar0 [Hwb0 [Hwp0 [Hbp0 [Hcc0 [Hcin0 [Hho0 Ht0]]]]]]]]]]]]]]].
    rewrite (Hnoho r2 (or_intror eq_refl) cc0 Hcin0) in Hho0. discriminate Hho0.
    destruct Hfresh2 as [pr1 [B1 [pre1 [bl1 [g1 [i1 [cc1 [Hwalk1 [Hfar1 [Hwb1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Ht1]]]]]]]]]]]]]]].
    rewrite (Hnoho r1 (or_introl eq_refl) cc1 Hcin1) in Hho1. discriminate Hho1.
  Qed.

  (* [comb_resolve] from a start [p] whose [r1]-resolution in [N]
     terminates at an [r2]-wire-bound [j] steps through that walk
     and one more step to the [r2] partner [g] of [j]: the
     combined terminal of [p] is the combined terminal of [g].
     Fuel induction on the [r1]-resolution, as in
     [comb_resolve_of_r1res]; the hand-off branch is excluded by
     [Hcross] (a freshened port is bound to neither [c] nor [d]). *)
  Local Lemma comb_resolve_r1res_to_r2partner (n : nat) (p j g e : port_ref) (B : nat)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1 n p = Some j)
    (Hcross : is_wire_bound_pos A Ar c d r2 j = true)
    (Hwp : wire_partner_of A Ar c d r2 j = Some g)
    (Hcomb : comb_resolve B p = Some e) :
    exists B', comb_resolve B' g = Some e.
  Proof.
    revert p B Hres Hcomb.
    induction n as [|n' IH]; intros p B Hres Hcomb.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [q|] eqn:Hfe.
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
        destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) eqn:Hb.
        { destruct (wire_partner_of A Ar a b r1 q) as [p'|] eqn:Hwpq.
          { assert (Hwbq : is_wire_bound_pos A Ar a b r1 q = true).
            { exact (wire_partner_Some_is_wire_bound A Ar a b r1 q p' Hwpq). }
            destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
            assert (Hcomb_p' : comb_resolve B' p' = Some e).
            { simpl in Hcomb. rewrite Hfe in Hcomb. simpl in Hcomb. rewrite Hwbq in Hcomb. simpl in Hcomb. rewrite Hwpq in Hcomb. exact Hcomb. }
            change (resolve_wire_endpoint_ho A Ar N a b r1 n' p' = Some j) in Hres.
            exact (IH p' B' Hres Hcomb_p'). }
          { destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q) as [i|] eqn:Hbp; simpl in Hres.
            { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc; simpl in Hres.
              { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                { injection Hres as Hj. subst j.
                  exfalso.
                  assert (Hbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (freshen_pr A N pr) = true).
                  { exact (wire_bound_implies_bound A Ar c d r2 (freshen_pr A N pr) Hcross). }
                  destruct (r2bound_cd_port (freshen_pr A N pr) Hbd) as [Hfst|Hfst]; simpl in Hfst; unfold freshen_pr in Hfst; simpl in Hfst.
                  - pose proof (agent_id_le_max_agent_id A N c Hc). unfold fresh_id in Hfst. lia.
                  - pose proof (agent_id_le_max_agent_id A N d Hd). unfold fresh_id in Hfst. lia. }
                { discriminate Hres. } }
              { discriminate Hres. } }
            { discriminate Hres. } } }
        { injection Hres as Hj. subst j.
          destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
          simpl in Hcomb. rewrite Hfe in Hcomb. simpl in Hcomb.
          destruct (is_wire_bound_pos A Ar a b r1 q) eqn:Hwbq.
          { exfalso. apply (wire_bound_implies_bound A Ar a b r1 q) in Hwbq. rewrite Hb in Hwbq. discriminate Hwbq. }
          simpl in Hcomb. destruct (is_wire_bound_pos A Ar c d r2 q) eqn:Hwbq2.
          { exists B'. rewrite Hwp in Hcomb. exact Hcomb. }
          { exfalso. discriminate Hcross. } } }
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  Local Lemma comb_resolve_of_r2res (n : nat) (p s e j : port_ref) (B : nat)
    (Hwp : wire_partner_of A Ar c d r2 p = Some s)
    (Hcomb : comb_resolve B s = Some e)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2 n p = Some j)
    (Hcross : is_wire_bound_pos A Ar a b r1 j = true) :
    exists B', comb_resolve B' j = Some e.
  Proof.
    revert p s B Hwp Hcomb Hres.
    induction n as [|n' IH]; intros p s B Hwp Hcomb Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [q|] eqn:Hfe.
      unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q) eqn:Hbnd.
      { destruct (wire_partner_of A Ar c d r2 q) as [p'|] eqn:Hwpq.
        { assert (Hfeq : far_endpoint A N q = Some p). { exact (far_endpoint_sym A Ar N Hwf p q Hfe). }
          assert (Hpb : is_wire_bound_pos A Ar c d r2 p = true). { exact (wire_partner_Some_is_wire_bound A Ar c d r2 p s Hwp). }
          assert (Hpa_p : is_wire_bound_pos A Ar a b r1 p = false). { exact (sc_f_not_r1wb p Hpb). }
          assert (Hcomb_q : comb_resolve (S B) q = Some e).
          { simpl. rewrite Hfeq. simpl. rewrite Hpa_p. simpl. rewrite Hpb. simpl. rewrite Hwp. exact Hcomb. }
          change (resolve_wire_endpoint_ho A Ar N c d r2 n' p' = Some j) in Hres.
          apply (IH p' q (S B)).
          { exact (wire_partner_sym A Ar c d r2 (proj1 Hap_cd) Hc2 q p' Hwpq). }
          { exact Hcomb_q. }
          { exact Hres. } }
        { destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q) as [i|] eqn:Hbp; simpl in Hres.
          { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc; simpl in Hres.
            { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
              { injection Hres as Hj. subst j.
                exfalso.
                assert (Hbd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (freshen_pr A N pr) = true).
                { exact (wire_bound_implies_bound A Ar a b r1 (freshen_pr A N pr) Hcross). }
                destruct (r1bound_ab_port (freshen_pr A N pr) Hbd) as [Hfst|Hfst]; simpl in Hfst; unfold freshen_pr in Hfst; simpl in Hfst.
                - pose proof (agent_id_le_max_agent_id A N a Ha). unfold fresh_id in Hfst. lia.
                - pose proof (agent_id_le_max_agent_id A N b Hb). unfold fresh_id in Hfst. lia. }
              { discriminate Hres. } }
            { discriminate Hres. } }
          { discriminate Hres. } } }
      { injection Hres as Hj. subst j.
        assert (Hfeq : far_endpoint A N q = Some p). { exact (far_endpoint_sym A Ar N Hwf p q Hfe). }
        assert (Hpb : is_wire_bound_pos A Ar c d r2 p = true). { exact (wire_partner_Some_is_wire_bound A Ar c d r2 p s Hwp). }
        assert (Hpa_p : is_wire_bound_pos A Ar a b r1 p = false). { exact (sc_f_not_r1wb p Hpb). }
        exists (S B). simpl. rewrite Hfeq. simpl. rewrite Hpa_p. simpl. rewrite Hpb. simpl. rewrite Hwp. exact Hcomb. }
      unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  (* Commonality of the combined terminal, in [r2_jump] form: if [f]
     combined-resolves to [e] and [j = r2_jump f] is [r1]-wire-bound,
     then [j] combined-resolves to the same [e]. *)
  Local Lemma comb_commonality_r2_jump (f e j : port_ref) (B : nat)
    (Hres : comb_resolve B f = Some e)
    (Hjump : r2_jump f = Some j)
    (Hcross : is_wire_bound_pos A Ar a b r1 j = true) :
    exists B', comb_resolve B' j = Some e.
  Proof.
    unfold r2_jump in Hjump. destruct (wire_partner_of A Ar c d r2 f) as [f'|] eqn:Hwp; simpl in Hjump.
    { unfold r2res in Hjump.
      exact (comb_resolve_of_r2res sc_bb2 f' f e j B (wire_partner_sym A Ar c d r2 (proj1 Hap_cd) Hc2 f f' Hwp) Hres Hjump Hcross). }
    { discriminate Hjump. }
  Qed.

  (* [comb_resolve] from a start [p] whose [r2]-resolution in [N]
     terminates at an [r1]-wire-bound [j] steps through that walk
     and one more step to the [r1] partner [g] of [j]: the
     combined terminal of [p] is the combined terminal of [g].
     Mirror of [comb_resolve_r1res_to_r2partner]. *)
  Local Lemma comb_resolve_r2res_to_r1partner (n : nat) (p j g e : port_ref) (B : nat)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2 n p = Some j)
    (Hcross : is_wire_bound_pos A Ar a b r1 j = true)
    (Hwp : wire_partner_of A Ar a b r1 j = Some g)
    (Hcomb : comb_resolve B p = Some e) :
    exists B', comb_resolve B' g = Some e.
  Proof.
    revert p B Hres Hcomb.
    induction n as [|n' IH]; intros p B Hres Hcomb.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [q|] eqn:Hfe.
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q) eqn:Hbnd.
        { destruct (wire_partner_of A Ar c d r2 q) as [p'|] eqn:Hwpq.
          { assert (Hwbq : is_wire_bound_pos A Ar c d r2 q = true).
            { exact (wire_partner_Some_is_wire_bound A Ar c d r2 q p' Hwpq). }
            assert (Hqa : is_wire_bound_pos A Ar a b r1 q = false). { exact (sc_f_not_r1wb q Hwbq). }
            destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
            assert (Hcomb_p' : comb_resolve B' p' = Some e).
            { simpl in Hcomb. rewrite Hfe in Hcomb. simpl in Hcomb. rewrite Hqa in Hcomb. simpl in Hcomb. rewrite Hwbq in Hcomb. simpl in Hcomb. rewrite Hwpq in Hcomb. exact Hcomb. }
            change (resolve_wire_endpoint_ho A Ar N c d r2 n' p' = Some j) in Hres.
            exact (IH p' B' Hres Hcomb_p'). }
          { destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q) as [i|] eqn:Hbp; simpl in Hres.
            { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc; simpl in Hres.
              { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                { injection Hres as Hj. subst j.
                  exfalso.
                  assert (Hbd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (freshen_pr A N pr) = true).
                  { exact (wire_bound_implies_bound A Ar a b r1 (freshen_pr A N pr) Hcross). }
                  destruct (r1bound_ab_port (freshen_pr A N pr) Hbd) as [Hfst|Hfst]; simpl in Hfst; unfold freshen_pr in Hfst; simpl in Hfst.
                  - pose proof (agent_id_le_max_agent_id A N a Ha). unfold fresh_id in Hfst. lia.
                  - pose proof (agent_id_le_max_agent_id A N b Hb). unfold fresh_id in Hfst. lia. }
                { discriminate Hres. } }
              { discriminate Hres. } }
            { discriminate Hres. } } }
        { injection Hres as Hj. subst j.
          destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
          simpl in Hcomb. rewrite Hfe in Hcomb. simpl in Hcomb.
          destruct (is_wire_bound_pos A Ar a b r1 q) eqn:Hwbq.
          { exists B'. rewrite Hwp in Hcomb. exact Hcomb. }
          simpl in Hcomb. destruct (is_wire_bound_pos A Ar c d r2 q) eqn:Hwbq2.
          { exfalso. apply (wire_bound_implies_bound A Ar c d r2 q) in Hwbq2. rewrite Hbnd in Hwbq2. discriminate Hwbq2. }
          { exfalso. discriminate Hcross. } } }
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* A [far_endpoint] step is a link. *)
  Local Lemma has_link_of_far_Some (p q : port_ref)
    (Hfe : far_endpoint A N p = Some q) : has_link A N p q.
  Proof.
    destruct (far_endpoint_in_Some A (nt_links N) p q Hfe) as [l [Hln [Hend1 Hend2]]].
    destruct l as [[lx lu] [ly lv]]. unfold link_end in Hend1, Hend2. simpl in Hend1, Hend2, Hln.
    destruct Hend1 as [H1|H1]; destruct Hend2 as [H2|H2].
    - subst p q. exfalso. exact (t_far_distinct A Ar N Hwf _ _ Hfe eq_refl).
    - subst p q. left. exact Hln.
    - subst p q. right. exact Hln.
    - subst p q. exfalso. exact (t_far_distinct A Ar N Hwf _ _ Hfe eq_refl).
  Qed.

  (* An [r1]-resolution in [N] from an [r1]-wire-bound port never
     terminates at a [c d] main port: in the plain case the last
     [t_chain] element is an [r1]-wire-bound [a b] port linked to
     the main port, and [link_unique] against the [c d] main--main
     link forces it to be the other main port (contradicting
     [Hdisj]); in the hand-off case the terminal is a freshened
     port, above every agent id. *)
  Local Lemma resolve_ho_N_not_cd_main (p q : port_ref)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p = Some q) :
    q <> (c, 0) /\ q <> (d, 0).
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1 sc_bb1 p q Hres) as [tl [bterm [Htc [Hlast Hfe_or]]]].
    assert (Hbterm_wb : is_wire_bound_pos A Ar a b r1 bterm = true).
    { exact (t_chain_elems_wire_bound A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) Hab Hc1 p (p :: tl) Htc Hp bterm (t_last_In (p :: tl) bterm Hlast)). }
    assert (Hbterm_ab : fst bterm = a \/ fst bterm = b).
    { exact (is_wire_bound_pos_ab bterm Hbterm_wb). }
    split.
    - destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
      { intro Hq. subst q.
        assert (Hhl : has_link A N (c, 0) bterm).
        { exact (proj2 (has_link_sym A N (c, 0) bterm) (has_link_of_far_Some bterm (c, 0) Hfe)). }
        assert (Heq : (d, 0) = bterm).
        { exact (link_unique A Ar N Hwf (c, 0) (d, 0) bterm Hlink_cd Hhl). }
        rewrite <- Heq in Hbterm_ab. simpl in Hbterm_ab. destruct Hbterm_ab as [Hq|Hq].
        { apply (proj1 (proj2 Hdisj)). symmetry. exact Hq. }
        { apply (proj2 (proj2 (proj2 Hdisj))). symmetry. exact Hq. } }
      { destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
        intro Heq. rewrite Heq in Hqe. unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh Hp0.
        pose proof (fresh_id_above_all A N (fst ph) c Hc) as Hgt. lia. }
    - destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
      { intro Hq. subst q.
        assert (Hhl : has_link A N (d, 0) bterm).
        { exact (proj2 (has_link_sym A N (d, 0) bterm) (has_link_of_far_Some bterm (d, 0) Hfe)). }
        assert (Heq : (c, 0) = bterm).
        { exact (link_unique A Ar N Hwf (d, 0) (c, 0) bterm (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd) Hhl). }
        rewrite <- Heq in Hbterm_ab. simpl in Hbterm_ab. destruct Hbterm_ab as [Hq|Hq].
        { apply (proj1 Hdisj). symmetry. exact Hq. }
        { apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact Hq. } }
      { destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
        intro Heq. rewrite Heq in Hqe. unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh Hp0.
        pose proof (fresh_id_above_all A N (fst ph) d Hd) as Hgt. lia. }
  Qed.

  (* A wire link of [N] for [r1] is never the [c d] main--main
     link (its endpoints are [r1]-resolutions in [N]). *)
  Local Lemma wire_link_N_not_main_main_cd (cc : connection A) (l : port_ref * port_ref)
    (Hcc : In cc (ru_conn r1))
    (Hw : wire_link A Ar N a b r1 cc = Some l) :
    is_main_main_link c d l = false.
  Proof.
    destruct (wire_link_Some_char A Ar N a b r1 cc l Hw) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hl]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hwb_i : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
        (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hcc i j Hwp Hi_lt)). }
    assert (Hwb_j : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
        (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hcc i j Hwp Hi_lt))). }
    destruct (is_main_main_link c d l) eqn:Hmm; [|reflexivity].
    exfalso.
    destruct (mm_cd_endpoints l Hmm) as [Hend_c Hend_d].
    rewrite Hl in Hend_c, Hend_d. unfold mk_link in Hend_c, Hend_d.
    destruct (PortRefOrder.leb qi qj); simpl in Hend_c, Hend_d.
    - assert (Hqi_c : qi <> (c, 0)). { exact (proj1 (resolve_ho_N_not_cd_main _ qi Hwb_i Hres_i)). }
      assert (Hqj_c : qj <> (c, 0)). { exact (proj1 (resolve_ho_N_not_cd_main _ qj Hwb_j Hres_j)). }
      destruct Hend_c as [H|H]. { apply Hqi_c. exact H. } { apply Hqj_c. exact H. }
    - assert (Hqi_c : qi <> (c, 0)). { exact (proj1 (resolve_ho_N_not_cd_main _ qi Hwb_i Hres_i)). }
      assert (Hqj_c : qj <> (c, 0)). { exact (proj1 (resolve_ho_N_not_cd_main _ qj Hwb_j Hres_j)). }
      destruct Hend_c as [H|H]. { apply Hqj_c. exact H. } { apply Hqi_c. exact H. }
  Qed.

  (* Mirror of [resolve_ho_N_not_cd_main] for [r2] resolutions:
     an [r2]-resolution in [N] from an [r2]-wire-bound port never
     terminates at an [a b] main port. *)
  Local Lemma resolve_ho_N_not_ab_main (p q : port_ref)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 p = Some q) :
    q <> (a, 0) /\ q <> (b, 0).
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 sc_bb2 p q Hres) as [tl [bterm [Htc [Hlast Hfe_or]]]].
    assert (Hbterm_wb : is_wire_bound_pos A Ar c d r2 bterm = true).
    { exact (t_chain_elems_wire_bound A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) Hcd Hc2 p (p :: tl) Htc Hp bterm (t_last_In (p :: tl) bterm Hlast)). }
    assert (Hbterm_cd : fst bterm = c \/ fst bterm = d).
    { exact (r2bound_cd_port bterm (wire_bound_implies_bound A Ar c d r2 bterm Hbterm_wb)). }
    split.
    - destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
      { intro Hq. subst q.
        assert (Hhl : has_link A N (a, 0) bterm).
        { exact (proj2 (has_link_sym A N (a, 0) bterm) (has_link_of_far_Some bterm (a, 0) Hfe)). }
        assert (Heq : (b, 0) = bterm).
        { exact (link_unique A Ar N Hwf (a, 0) (b, 0) bterm Hlink_ab Hhl). }
        rewrite <- Heq in Hbterm_cd. simpl in Hbterm_cd. destruct Hbterm_cd as [Hq|Hq].
        { apply (proj1 (proj2 (proj2 Hdisj))). exact Hq. }
        { apply (proj2 (proj2 (proj2 Hdisj))). exact Hq. } }
      { destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
        intro Heq. rewrite Heq in Hqe. unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh Hp0.
        pose proof (fresh_id_above_all A N (fst ph) a Ha) as Hgt. lia. }
    - destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
      { intro Hq. subst q.
        assert (Hhl : has_link A N (b, 0) bterm).
        { exact (proj2 (has_link_sym A N (b, 0) bterm) (has_link_of_far_Some bterm (b, 0) Hfe)). }
        assert (Heq : (a, 0) = bterm).
        { exact (link_unique A Ar N Hwf (b, 0) (a, 0) bterm (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab) Hhl). }
        rewrite <- Heq in Hbterm_cd. simpl in Hbterm_cd. destruct Hbterm_cd as [Hq|Hq].
        { apply (proj1 Hdisj). exact Hq. }
        { apply (proj1 (proj2 Hdisj)). exact Hq. } }
      { destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
        intro Heq. rewrite Heq in Hqe. unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh Hp0.
        pose proof (fresh_id_above_all A N (fst ph) b Hb) as Hgt. lia. }
  Qed.

  (* Mirror of [wire_link_N_not_main_main_cd]: a wire link of [N]
     for [r2] is never the [a b] main--main link. *)
  Local Lemma wire_link_N_not_main_main_ab (cc : connection A) (l : port_ref * port_ref)
    (Hcc : In cc (ru_conn r2))
    (Hw : wire_link A Ar N c d r2 cc = Some l) :
    is_main_main_link a b l = false.
  Proof.
    destruct (wire_link_Some_char A Ar N c d r2 cc l Hw) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hl]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hwb_i : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
        (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hcc i j Hwp Hi_lt)). }
    assert (Hwb_j : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
        (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hcc i j Hwp Hi_lt))). }
    destruct (is_main_main_link a b l) eqn:Hmm; [|reflexivity].
    exfalso.
    destruct (mm_ab_endpoints l Hmm) as [Hend_a Hend_b].
    rewrite Hl in Hend_a, Hend_b. unfold mk_link in Hend_a, Hend_b.
    destruct (PortRefOrder.leb qi qj); simpl in Hend_a, Hend_b.
    - assert (Hqi_a : qi <> (a, 0)). { exact (proj1 (resolve_ho_N_not_ab_main _ qi Hwb_i Hres_i)). }
      assert (Hqj_a : qj <> (a, 0)). { exact (proj1 (resolve_ho_N_not_ab_main _ qj Hwb_j Hres_j)). }
      destruct Hend_a as [H|H]. { apply Hqi_a. exact H. } { apply Hqj_a. exact H. }
    - assert (Hqi_a : qi <> (a, 0)). { exact (proj1 (resolve_ho_N_not_ab_main _ qi Hwb_i Hres_i)). }
      assert (Hqj_a : qj <> (a, 0)). { exact (proj1 (resolve_ho_N_not_ab_main _ qj Hwb_j Hres_j)). }
      destruct Hend_a as [H|H]. { apply Hqj_a. exact H. } { apply Hqi_a. exact H. }
  Qed.

  (* The [sc_N2] resolution of an [r1]-wire-bound port whose combined
     resolution is [e] is [e]: mirror of [scN1_res_eq_comb_of_noho],
     via [comb_filter_r1_term] and [rw2e] the identity under
     [Hnoho]. *)
  Local Lemma scN2_res_of_comb_of_noho (p e : port_ref) (B : nat)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some e.
  Proof.
    assert (Hfab : fst p = a \/ fst p = b). { exact (r1bound_ab_port p (wire_bound_implies_bound A Ar a b r1 p Hp)). }
    assert (Hage_p : has_agent A N (fst p)). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Ha. } { exact Hb. } }
    assert (He_agent : has_agent A N (fst e)). { exact (comb_resolve_result_in_N B p Hage_p e Hcomb). }
    destruct (comb_filter_r1_term B p e Hcomb) as [Hnil|Hex].
    { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
    destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe]]]]]]].
    assert (Hh_p : h = p).
    { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
      rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
    subst h.
    assert (Hnb1_e : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false).
    { exact (proj1 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
    assert (Hnb2_e : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
    { exact (proj2 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
    assert (Hrwe : rw2'e e = e).
    { apply (rw2e_id_of_not_bound e). exact Hnb2_e. }
    rewrite Hrwe in Hfe.
    assert (Hlen : length (p :: tl) <= sc_bb1).
    { unfold sc_bb1. exact (t_chain_terminating_len_bound A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) (proj1 Hap_ab) Hc1 p (p :: tl) last Htc Hlast Hstep Hp). }
    exact (t_chain_terminating_resolves_ho A Ar sc_N2 a b r1 sc_bb1 p last (p :: tl) e Htc Hlast Hstep Hfe Hnb1_e Hlen).
  Qed.

  (* [rw2'e] fixes an [r1]-bound port: its agent is [a] or [b], neither
     of which is rewired by [r2]. *)
  Local Lemma rw2e_id_of_r1bound (e : port_ref)
    (Hbd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true) :
    rw2'e e = e.
  Proof.
    destruct e as [x p].
    destruct (r1bound_ab_port (x, p) Hbd) as [Hq|Hq]; simpl in Hq; subst x.
    - unfold rw2'e. apply (rewire_endpoint_fixed_net N c d r2 a p).
      + intro H. apply (proj1 Hdisj). exact H.
      + intro H. apply (proj1 (proj2 Hdisj)). exact H.
    - unfold rw2'e. apply (rewire_endpoint_fixed_net N c d r2 b p).
      + intro H. apply (proj1 (proj2 (proj2 Hdisj))). exact H.
      + intro H. apply (proj2 (proj2 (proj2 Hdisj))). exact H.
  Qed.

  (* Strong form of [scN2_res_of_comb_ho]: in the hand-off branch the
     witnessing connection facts are retained, so that [rw1e] can be
     evaluated on the terminal. *)
  Local Lemma scN2_res_of_comb_ho_strong (p e : port_ref) (B : nat)
      (Hp : is_wire_bound_pos A Ar a b r1 p = true)
      (Hcomb : comb_resolve B p = Some e) :
  (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false /\
     resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some (rw2'e e))
  \/ (exists pr i cc, is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true /\
                 wire_partner_of A Ar a b r1 e = None /\
                 bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i /\
                 conn_of_bound A (ru_conn r1) i = Some cc /\
                 In cc (ru_conn r1) /\ handoff_port A cc = Some pr /\
                 resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some (freshen_pr A sc_N2 pr)).
  Proof.
    destruct (comb_filter_r1_term B p e Hcomb) as [Hnil|Hex].
    { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
    destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe]]]]]]].
    assert (Hh_p : h = p).
    { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
      rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
    subst h.
    assert (Hlen : length (p :: tl) <= sc_bb1).
    { unfold sc_bb1. exact (t_chain_terminating_len_bound A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) (proj1 Hap_ab) Hc1 p (p :: tl) last Htc Hlast Hstep Hp). }
    destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hbd.
    - right.
      assert (He_not_wire : is_wire_bound_pos A Ar a b r1 e = false).
      { destruct (comb_walk_reaches_last B p e Hcomb) as [bl [pre [Hwalk [Hfe2 [He1 _]]]]]. exact He1. }
      assert (Hwp_none : wire_partner_of A Ar a b r1 e = None).
      { destruct (wire_partner_of A Ar a b r1 e) as [fp|] eqn:Hwp; [|reflexivity].
        pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e fp Hwp) as Hw.
        rewrite He_not_wire in Hw. discriminate Hw. }
      assert (Hrwe : rw2'e e = e). { exact (rw2e_id_of_r1bound e Hbd). }
      rewrite Hrwe in Hfe.
      assert (Hbp : exists i, bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i).
      { unfold is_bound_port in Hbd. destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|].
        - exists i. reflexivity.
        - discriminate Hbd. }
      destruct Hbp as [i Hbp].
      destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 i
                  (bound_pos_of_Some_range (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i Hbp))
        as [cc [Hcc Hccin]].
      assert (Hnot_wire_conn : is_wire_conn A cc = false).
      { destruct (is_wire_conn A cc) eqn:Hwic; [|reflexivity].
        exfalso.
        assert (Hwb : is_wire_bound_pos A Ar a b r1 e = true).
        { unfold is_wire_bound_pos. rewrite Hbp, Hcc, Hwic. reflexivity. }
        rewrite Hwb in He_not_wire. discriminate He_not_wire. }
      assert (Hho : exists pr, handoff_port A cc = Some pr).
      { destruct (handoff_port A cc) as [pr|] eqn:Hh; [exists pr; reflexivity|].
        exfalso.
        assert (Hcin : conn_contains_bound A cc i = true).
        { unfold conn_of_bound in Hcc. exact (proj2 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)). }
        rewrite (handoff_port_None_wire A cc i Hcin Hh) in Hnot_wire_conn. discriminate Hnot_wire_conn. }
      destruct Hho as [pr Hho].
      exists pr, i, cc. split. { reflexivity. } split. { exact Hwp_none. }
      split. { exact Hbp. } split. { exact Hcc. } split. { exact Hccin. }
      split. { exact Hho. }
      exact (t_chain_terminating_resolves_ho_handoff A Ar sc_N2 a b r1 sc_bb1 p last (p :: tl) e i cc pr Htc Hlast Hstep Hfe Hbd Hwp_none Hbp Hcc Hccin Hho Hlen).
    - left. split. { reflexivity. }
      assert (Hnb_rw : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e e) = false).
      { destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e e)) eqn:Hbr; [|reflexivity].
        exfalso.
        assert (Heq : e = rw2'e e). { exact (rw2e_r1bound_fixed e Hbr). }
        rewrite Heq in Hbd. rewrite Hbr in Hbd. discriminate Hbd. }
      exact (t_chain_terminating_resolves_ho A Ar sc_N2 a b r1 sc_bb1 p last (p :: tl) (rw2'e e) Htc Hlast Hstep Hfe Hnb_rw Hlen).
  Qed.

  (* A wire-bound port cannot have [wire_partner_of] equal to [None]:
     [is_wire_bound_pos] unfolding through [bound_pos_of] and
     [conn_of_bound] forces the connection to be a wire, whose
     [wire_positions] is [Some _], so [wire_partner_of] is [Some _]. *)
  Local Lemma wire_bound_partner_not_None (a1 a2 : nat) (r : Rule A) (g : port_ref) (i : nat) (cc : connection A)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r g = true)
      (Hwp : wire_partner_of A Ar a1 a2 r g = None)
      (Hbp : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 g = Some i)
      (Hcc : conn_of_bound A (ru_conn r) i = Some cc) :
    False.
  Proof.
    unfold is_wire_bound_pos in Hwb. rewrite Hbp, Hcc in Hwb.
    unfold wire_partner_of in Hwp. rewrite Hbp, Hcc in Hwp.
    destruct cc as [e1 e2]. destruct e1 as [i1|pr1]; destruct e2 as [i2|pr2]; try discriminate Hwb.
    cbn in Hwp. destruct (port_ref_eqb g (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i1)); discriminate Hwp.
  Qed.

  (* Walk-carrying form of [comb_resolve_r2res_stop_or_fresh]: in the
     hand-off case the combined walk from [f'] ends at a port whose far
     endpoint [g] is the hand-off bound port itself (non-wire-bound by
     both rules, so the walk stops there), retaining the connection
     facts that [rw2'e] evaluates on [g]. *)
  Local Lemma comb_resolve_r2res_stop_or_fresh_ho (f' q : port_ref)
    (Hq_r1 : is_wire_bound_pos A Ar a b r1 q = false)
    (Hr : r2res f' = Some q) :
    (exists B, comb_resolve B f' = Some q)
    \/ (exists pr B pre bl g i cc,
          comb_walk B f' = pre ++ bl :: nil
          /\ far_endpoint A N bl = Some g
          /\ is_wire_bound_pos A Ar a b r1 g = false
          /\ is_wire_bound_pos A Ar c d r2 g = false
          /\ wire_partner_of A Ar c d r2 g = None
          /\ bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g = Some i
          /\ conn_of_bound A (ru_conn r2) i = Some cc
          /\ In cc (ru_conn r2)
          /\ handoff_port A cc = Some pr
          /\ q = freshen_pr A N pr).
  Proof.
    unfold r2res, sc_bb2 in Hr.
    destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) f' q Hr)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    destruct Hfe_or as [[Hfe_plain Hnb_plain]|[fh [i [cc [ph Hbody]]]]].
    - left. exists (length (f' :: tl)).
      apply (comb_resolve_r2chain_stop 0 f' (f' :: tl) bterm q Htc Hlast).
      + unfold t_step. rewrite Hfe_plain. rewrite Hnb_plain. reflexivity.
      + exact Hfe_plain.
      + exact Hq_r1.
      + unfold is_wire_bound_pos.
        destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q) eqn:Eb.
        * unfold is_bound_port in Hnb_plain. rewrite Eb in Hnb_plain. discriminate Hnb_plain.
        * reflexivity.
    - destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Hq_eq]]]]]]].
      assert (Hstep : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bterm = None).
      { unfold t_step. rewrite Hfe_fh. rewrite Hib_fh. rewrite Hwp_fh. reflexivity. }
      assert (Hnb1 : is_wire_bound_pos A Ar a b r1 fh = false).
      { exact (sc_bound_r2_not_r1wb fh Hib_fh). }
      assert (Hnb2 : is_wire_bound_pos A Ar c d r2 fh = false).
      { exact (handoff_not_wire_bound c d r2 fh i cc ph Hbp_fh Hcc_fh Hho_fh). }
      assert (Hcomb : comb_resolve (length (f' :: tl)) f' = Some fh).
      { replace (length (f' :: tl)) with (0 + length (f' :: tl)) by lia.
        exact (comb_resolve_r2chain_stop 0 f' (f' :: tl) bterm fh Htc Hlast Hstep Hfe_fh Hnb1 Hnb2). }
      destruct (comb_walk_reaches_last (length (f' :: tl)) f' fh Hcomb)
        as [bl [pre [Hwalk [Hfe_bl [Hnb1' Hnb2']]]]].
      right. exists ph, (length (f' :: tl)), pre, bl, fh, i, cc.
      split. { exact Hwalk. } split. { exact Hfe_bl. }
      split. { exact Hnb1'. } split. { exact Hnb2'. }
      split. { exact Hwp_fh. } split. { exact Hbp_fh. }
      split. { exact Hcc_fh. } split. { exact Hcin_fh. }
      split. { exact Hho_fh. } { exact Hq_eq. }
  Qed.

  (* Walk-carrying strengthening of [comb_resolve_exists_of_scN2_resolve]:
     the hand-off disjuncts retain the combined walk that stops at the
     hand-off bound port [g] (non-wire-bound by both rules), so the
     caller can turn the walk back into a [comb_resolve] and evaluate
     [rw2'e] / the [r1] hand-off facts on [g]. Fuel induction on [n],
     as in [comb_resolve_exists_of_scN2_resolve]; a diversion step is
     discharged by [comb_resolve_r2res_stop_or_fresh_ho] and the
     existing [comb_resolve_r2res_to_partner]. Fresh branches coming
     from the induction hypothesis are lifted through the first step
     by converting the walk to a [comb_resolve] with
     [comb_resolve_from_walk], stepping once, and converting back with
     [comb_walk_reaches_last]. Direct hand-off cases with
     [is_wire_bound_pos] [true] and partner [None] are impossible by
     [wire_bound_partner_not_None]. *)
  Local Lemma comb_resolve_exists_of_scN2_resolve_ho (n : nat) (p t : port_ref)
    (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n p = Some t) :
    (exists B e, comb_resolve B p = Some e)
    \/ (exists pr B pre bl g i cc,
          comb_walk B p = pre ++ bl :: nil
          /\ far_endpoint A N bl = Some g
          /\ is_wire_bound_pos A Ar a b r1 g = false
          /\ is_wire_bound_pos A Ar c d r2 g = false
          /\ wire_partner_of A Ar a b r1 g = None
          /\ bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g = Some i
          /\ conn_of_bound A (ru_conn r1) i = Some cc
          /\ In cc (ru_conn r1)
          /\ handoff_port A cc = Some pr
          /\ t = freshen_pr A sc_N2 pr)
    \/ (exists pr B pre bl g i cc,
          comb_walk B p = pre ++ bl :: nil
          /\ far_endpoint A N bl = Some g
          /\ is_wire_bound_pos A Ar a b r1 g = false
          /\ is_wire_bound_pos A Ar c d r2 g = false
          /\ wire_partner_of A Ar c d r2 g = None
          /\ bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g = Some i
          /\ conn_of_bound A (ru_conn r2) i = Some cc
          /\ In cc (ru_conn r2)
          /\ handoff_port A cc = Some pr
          /\ t = freshen_pr A N pr).
  Proof.
    revert p t Hp Hpc Hpd Hres.
    induction n as [|n' IH]; intros p t Hp Hpc Hpd Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [g|] eqn:Hg.
      + destruct (is_wire_bound_pos A Ar a b r1 g) eqn:Hgb.
        * destruct (wire_partner_of A Ar a b r1 g) as [g'|] eqn:Hwp.
          -- assert (Hg_r2 : is_wire_bound_pos A Ar c d r2 g = false).
             { destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e g)).
             { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hg_r2. reflexivity. }
             assert (Hrw : rw2'e g = g).
             { apply (rw2e_id_of_not_bound g).
               destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n' g' = Some t).
             { simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. rewrite Hrw in Hres.
               destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) eqn:Hbd.
               - rewrite Hwp in Hres. exact Hres.
               - exfalso. assert (Hb2 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g = true).
                 { exact (wire_bound_implies_bound A Ar a b r1 g Hgb). }
                 rewrite Hbd in Hb2. discriminate Hb2. }
             assert (Hg'_wb : is_wire_bound_pos A Ar a b r1 g' = true).
             { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 g g' Hgb Hwp). }
             assert (Hg'_ab : fst g' = a \/ fst g' = b).
             { exact (r1bound_ab_port g' (wire_bound_implies_bound A Ar a b r1 g' Hg'_wb)). }
             assert (Hp' : has_agent A N (fst g')).
             { destruct Hg'_ab as [Hq|Hq]. - rewrite Hq. exact Ha. - rewrite Hq. exact Hb. }
             assert (Hpc' : fst g' <> c).
             { destruct Hg'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 Hdisj). - rewrite Hq. exact (proj1 (proj2 (proj2 Hdisj))). }
             assert (Hpd' : fst g' <> d).
             { destruct Hg'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 (proj2 Hdisj)). - rewrite Hq. exact (proj2 (proj2 (proj2 Hdisj))). }
             destruct (IH g' t Hp' Hpc' Hpd' Hres') as
               [[B [e HB]]
               | [[pr0 [B0 [pre0 [bl0 [g0 [i0 [cc0 [Hwalk0 [Hfe0 [Hnb10 [Hnb20 [Hwp0 [Hbp0 [Hcc0 [Hcin0 [Hho0 Ht0]]]]]]]]]]]]]]]]
               | [pr1 [B1 [pre1 [bl1 [g1 [i1 [cc1 [Hwalk1 [Hfe1 [Hnb11 [Hnb21 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Ht1]]]]]]]]]]]]]]]]]].
             +++ left. exists (S B), e. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hwp. exact HB.
             +++ assert (Hcomb_g' : comb_resolve B0 g' = Some g0).
                 { apply (proj2 (comb_resolve_from_walk B0 g' g0)). exists bl0, pre0. repeat split; assumption. }
                 assert (Hcomb_p : comb_resolve (S B0) p = Some g0).
                 { simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hwp. exact Hcomb_g'. }
                 destruct (comb_walk_reaches_last (S B0) p g0 Hcomb_p)
                   as [bl [pre [Hwalk_p [Hfe_p [Hnb1_p Hnb2_p]]]]].
                 right. left. exists pr0, (S B0), pre, bl, g0, i0, cc0.
                 split. { exact Hwalk_p. } split. { exact Hfe_p. }
                 split. { exact Hnb1_p. } split. { exact Hnb2_p. }
                 split. { exact Hwp0. } split. { exact Hbp0. }
                 split. { exact Hcc0. } split. { exact Hcin0. }
                 split. { exact Hho0. } { exact Ht0. }
             +++ assert (Hcomb_g' : comb_resolve B1 g' = Some g1).
                 { apply (proj2 (comb_resolve_from_walk B1 g' g1)). exists bl1, pre1. repeat split; assumption. }
                 assert (Hcomb_p : comb_resolve (S B1) p = Some g1).
                 { simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hwp. exact Hcomb_g'. }
                 destruct (comb_walk_reaches_last (S B1) p g1 Hcomb_p)
                   as [bl [pre [Hwalk_p [Hfe_p [Hnb1_p Hnb2_p]]]]].
                 right. right. exists pr1, (S B1), pre, bl, g1, i1, cc1.
                 split. { exact Hwalk_p. } split. { exact Hfe_p. }
                 split. { exact Hnb1_p. } split. { exact Hnb2_p. }
                 split. { exact Hwp1. } split. { exact Hbp1. }
                 split. { exact Hcc1. } split. { exact Hcin1. }
                 split. { exact Hho1. } { exact Ht1. }
          -- assert (Hg_r2 : is_wire_bound_pos A Ar c d r2 g = false).
             { destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_wire_bound_pos, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e g)).
             { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hg_r2. reflexivity. }
             assert (Hrw : rw2'e g = g).
             { apply (rw2e_id_of_not_bound g).
               destruct g as [x p0].
               destruct (r1bound_ab_port (x, p0) (wire_bound_implies_bound A Ar a b r1 (x, p0) Hgb)) as [Hx|Hx]; simpl in *.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 Hdisj). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj1 (proj2 Hdisj)). }
                 rewrite Hxc, Hxd. reflexivity.
               - unfold is_bound_port, bound_pos_of.
                 assert (Hxc : Nat.eqb x c = false). { apply (proj2 (Nat.eqb_neq x c)). rewrite Hx. exact (proj1 (proj2 (proj2 Hdisj))). }
                 assert (Hxd : Nat.eqb x d = false). { apply (proj2 (Nat.eqb_neq x d)). rewrite Hx. exact (proj2 (proj2 (proj2 Hdisj))). }
                 rewrite Hxc, Hxd. reflexivity. }
             simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. rewrite Hrw in Hres.
             destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) eqn:Hbd.
             ++ rewrite Hwp in Hres.
                destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) as [i|] eqn:Hbp.
                ** destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
                   --- destruct (handoff_port A cc) as [pr|] eqn:Hho.
                       *** exfalso. exact (wire_bound_partner_not_None a b r1 g i cc Hgb Hwp Hbp Hcc).
                       *** simpl in Hres. discriminate Hres.
                   --- simpl in Hres. discriminate Hres.
                ** simpl in Hres. discriminate Hres.
             ++ exfalso. assert (Hb2 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g = true).
                { exact (wire_bound_implies_bound A Ar a b r1 g Hgb). }
                rewrite Hbd in Hb2. discriminate Hb2.
        * destruct (is_wire_bound_pos A Ar c d r2 g) eqn:Hgc.
          -- destruct (wire_partner_of A Ar c d r2 g) as [g'|] eqn:Hwp.
             ++ assert (Hfe_sc : far_endpoint A sc_N2 p = r2_jump g).
                { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hgc. reflexivity. }
                assert (Hfe_sc2 : far_endpoint A sc_N2 p = r2res g').
                { rewrite Hfe_sc. unfold r2_jump. rewrite Hwp. reflexivity. }
                destruct (r2res g') as [f|] eqn:Hr.
                ** destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbf.
                   --- destruct (wire_partner_of A Ar a b r1 f) as [f'|] eqn:Hwpf.
                       ---- assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n' f' = Some t).
                            { simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. rewrite Hwpf in Hres. exact Hres. }
                            assert (Hf_wb : is_wire_bound_pos A Ar a b r1 f = true).
                            { exact (wire_partner_Some_is_wire_bound A Ar a b r1 f f' Hwpf). }
                            assert (Hf'_ab : fst f' = a \/ fst f' = b).
                            { exact (r1bound_ab_port f' (wire_bound_implies_bound A Ar a b r1 f' (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f' Hf_wb Hwpf))). }
                            assert (Hp' : has_agent A N (fst f')).
                            { destruct Hf'_ab as [Hq|Hq]. - rewrite Hq. exact Ha. - rewrite Hq. exact Hb. }
                            assert (Hpc' : fst f' <> c).
                            { destruct Hf'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 Hdisj). - rewrite Hq. exact (proj1 (proj2 (proj2 Hdisj))). }
                            assert (Hpd' : fst f' <> d).
                            { destruct Hf'_ab as [Hq|Hq]. - rewrite Hq. exact (proj1 (proj2 Hdisj)). - rewrite Hq. exact (proj2 (proj2 (proj2 Hdisj))). }
                            destruct (IH f' t Hp' Hpc' Hpd' Hres') as
                              [[B [e HB]]
                              | [[pr0 [B0 [pre0 [bl0 [g0 [i0 [cc0 [Hwalk0 [Hfe0 [Hnb10 [Hnb20 [Hwp0 [Hbp0 [Hcc0 [Hcin0 [Hho0 Ht0]]]]]]]]]]]]]]]]
                              | [pr1 [B1 [pre1 [bl1 [g1 [i1 [cc1 [Hwalk1 [Hfe1 [Hnb11 [Hnb21 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Ht1]]]]]]]]]]]]]]]]]].
                            ++++ left. destruct (comb_resolve_r2res_to_partner g' f f' Hf_wb Hwpf Hr B e HB) as [B' HB'].
                                 exists (S B'), e. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. simpl. rewrite Hwp. exact HB'.
                            ++++ assert (Hcomb_f' : comb_resolve B0 f' = Some g0).
                                 { apply (proj2 (comb_resolve_from_walk B0 f' g0)). exists bl0, pre0. repeat split; assumption. }
                                 destruct (comb_resolve_r2res_to_partner g' f f' Hf_wb Hwpf Hr B0 g0 Hcomb_f')
                                   as [Bg Hcomb_g'].
                                 assert (Hcomb_p : comb_resolve (S Bg) p = Some g0).
                                 { simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. simpl. rewrite Hwp. exact Hcomb_g'. }
                                 destruct (comb_walk_reaches_last (S Bg) p g0 Hcomb_p)
                                   as [bl [pre [Hwalk_p [Hfe_p [Hnb1_p Hnb2_p]]]]].
                                 right. left. exists pr0, (S Bg), pre, bl, g0, i0, cc0.
                                 split. { exact Hwalk_p. } split. { exact Hfe_p. }
                                 split. { exact Hnb1_p. } split. { exact Hnb2_p. }
                                 split. { exact Hwp0. } split. { exact Hbp0. }
                                 split. { exact Hcc0. } split. { exact Hcin0. }
                                 split. { exact Hho0. } { exact Ht0. }
                            ++++ assert (Hcomb_f' : comb_resolve B1 f' = Some g1).
                                 { apply (proj2 (comb_resolve_from_walk B1 f' g1)). exists bl1, pre1. repeat split; assumption. }
                                 destruct (comb_resolve_r2res_to_partner g' f f' Hf_wb Hwpf Hr B1 g1 Hcomb_f')
                                   as [Bg Hcomb_g'].
                                 assert (Hcomb_p : comb_resolve (S Bg) p = Some g1).
                                 { simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. simpl. rewrite Hwp. exact Hcomb_g'. }
                                 destruct (comb_walk_reaches_last (S Bg) p g1 Hcomb_p)
                                   as [bl [pre [Hwalk_p [Hfe_p [Hnb1_p Hnb2_p]]]]].
                                 right. right. exists pr1, (S Bg), pre, bl, g1, i1, cc1.
                                 split. { exact Hwalk_p. } split. { exact Hfe_p. }
                                 split. { exact Hnb1_p. } split. { exact Hnb2_p. }
                                 split. { exact Hwp1. } split. { exact Hbp1. }
                                 split. { exact Hcc1. } split. { exact Hcin1. }
                                 split. { exact Hho1. } { exact Ht1. }
                       ---- simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. rewrite Hwpf in Hres.
                            destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) as [i|] eqn:Hbp.
                            { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
                              - destruct (handoff_port A cc) as [pr|] eqn:Hho.
                                + injection Hres as Ht_eq. symmetry in Ht_eq.
                                  assert (Hnb1_f : is_wire_bound_pos A Ar a b r1 f = false).
                                  { exact (handoff_not_wire_bound a b r1 f i cc pr Hbp Hcc Hho). }
                                  assert (Hnb2_f : is_wire_bound_pos A Ar c d r2 f = false).
                                  { assert (Hbnd2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f = false).
                                    { exact (sc_bound_r1_not_r2bound f Hbf). }
                                    unfold is_wire_bound_pos.
                                    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Eb.
                                    * unfold is_bound_port in Hbnd2. rewrite Eb in Hbnd2. discriminate Hbnd2.
                                    * reflexivity. }
                                  unfold r2res, sc_bb2 in Hr.
                                  destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2
                                              (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) g' f Hr)
                                    as [tl [bterm [Htc [Hlast Hfe_or]]]].
                                  destruct Hfe_or as [[Hfe_b Hnb]|[fh [ih [cch [phh Hbody]]]]].
                                  * assert (Hstep : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bterm = None).
                                    { unfold t_step. rewrite Hfe_b. rewrite Hnb. reflexivity. }
                                    assert (Hcomb_g' : comb_resolve (length (g' :: tl)) g' = Some f).
                                    { replace (length (g' :: tl)) with (0 + length (g' :: tl)) by lia.
                                      exact (comb_resolve_r2chain_stop 0 g' (g' :: tl) bterm f Htc Hlast Hstep Hfe_b Hnb1_f Hnb2_f). }
                                    assert (Hcomb_p : comb_resolve (S (length (g' :: tl))) p = Some f).
                                    { simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. simpl. rewrite Hwp. exact Hcomb_g'. }
                                    destruct (comb_walk_reaches_last (S (length (g' :: tl))) p f Hcomb_p)
                                      as [bl [pre [Hwalk_p [Hfe_p [Hnb1_p Hnb2_p]]]]].
                                    right. left. exists pr, (S (length (g' :: tl))), pre, bl, f, i, cc.
                                    split. { exact Hwalk_p. } split. { exact Hfe_p. }
                                    split. { exact Hnb1_p. } split. { exact Hnb2_p. }
                                    split. { exact Hwpf. } split. { exact Hbp. }
                                    split. { exact Hcc. }
                                    split.
                                    { unfold conn_of_bound in Hcc.
                                      exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)). }
                                    split. { exact Hho. } { exact Ht_eq. }
                                  * destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Hf_eq]]]]]]].
                                    exfalso. rewrite Hf_eq in Hbf.
                                    unfold freshen_pr in Hbf. simpl in Hbf.
                                    destruct (r1bound_ab_port (fresh_id A N (fst phh), snd phh) Hbf) as [Hq|Hq]; simpl in *.
                                    -- unfold fresh_id in Hq. simpl in Hq.
                                       pose proof (agent_id_le_max_agent_id A N a Ha). lia.
                                    -- unfold fresh_id in Hq. simpl in Hq.
                                       pose proof (agent_id_le_max_agent_id A N b Hb). lia.
                                + simpl in Hres. discriminate Hres.
                              - simpl in Hres. discriminate Hres. }
                            { simpl in Hres. discriminate Hres. }
                   --- assert (Hf_wb_r1 : is_wire_bound_pos A Ar a b r1 f = false).
                       { unfold is_wire_bound_pos.
                         destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Eb.
                         - unfold is_bound_port in Hbf. rewrite Eb in Hbf. discriminate Hbf.
                         - reflexivity. }
                       assert (Ht_eq : t = f).
                       { simpl in Hres. rewrite Hfe_sc2 in Hres. rewrite Hbf in Hres. simpl in Hres. injection Hres as Heq. symmetry. exact Heq. }
                       destruct (comb_resolve_r2res_stop_or_fresh_ho g' f Hf_wb_r1 Hr) as [[B HB]|[pr [B [pre [bl [gseg [i [cc [Hwalk_seg [Hfe_seg [Hnb1_seg [Hnb2_seg [Hwp_seg [Hbp_seg [Hcc_seg [Hcin_seg [Hho_seg Ht_seg]]]]]]]]]]]]]]]]].
                       ++++ left. exists (S B), f. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. simpl. rewrite Hwp. exact HB.
                       ++++ assert (Hwstep : comb_walk (S B) p = p :: comb_walk B g').
                            { unfold comb_walk. cbn. rewrite Hg. cbn. rewrite Hgb. cbn.
                              rewrite Hgc. cbn. rewrite Hwp. cbn. reflexivity. }
                            assert (Hwalk_p : comb_walk (S B) p = (p :: pre) ++ bl :: nil).
                            { rewrite Hwstep. rewrite Hwalk_seg. reflexivity. }
                            right. right. exists pr, (S B), (p :: pre), bl, gseg, i, cc.
                            split. { exact Hwalk_p. } split. { exact Hfe_seg. }
                            split. { exact Hnb1_seg. } split. { exact Hnb2_seg. }
                            split. { exact Hwp_seg. } split. { exact Hbp_seg. }
                            split. { exact Hcc_seg. } split. { exact Hcin_seg. }
                            split. { exact Hho_seg. }
                            { rewrite <- Ht_seg. exact Ht_eq. }
                ** simpl in Hres. rewrite Hfe_sc2 in Hres. simpl in Hres. discriminate Hres.
             ++ assert (Hfe_sc : far_endpoint A sc_N2 p = None).
                { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hgc. simpl. unfold r2_jump. rewrite Hwp. reflexivity. }
                simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. discriminate Hres.
          -- assert (Hfe_sc : far_endpoint A sc_N2 p = Some (rw2'e g)).
             { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. simpl. rewrite Hgc. reflexivity. }
             simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres.
             destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e g)) eqn:Hbd.
             ++ assert (Hg_eq : g = rw2'e g). { exact (rw2e_r1bound_fixed g Hbd). }
                rewrite <- Hg_eq in Hres.
                destruct (wire_partner_of A Ar a b r1 g) as [g'|] eqn:Hwp.
                ** exfalso. assert (Hwb : is_wire_bound_pos A Ar a b r1 g = true).
                   { exact (wire_partner_Some_is_wire_bound A Ar a b r1 g g' Hwp). }
                   rewrite Hgb in Hwb. discriminate Hwb.
                ** destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g) as [i|] eqn:Hbp.
                   { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
                     - destruct (handoff_port A cc) as [pr|] eqn:Hho.
                       + injection Hres as Ht_eq. symmetry in Ht_eq.
                         assert (Hwstep : comb_walk 1 p = p :: nil).
                         { unfold comb_walk. cbn. rewrite Hg. cbn. rewrite Hgb. cbn. rewrite Hgc. cbn. reflexivity. }
                         right. left. exists pr, 1, nil, p, g, i, cc.
                         split. { simpl. exact Hwstep. }
                         split. { exact Hg. }
                         split. { exact Hgb. }
                         split. { exact Hgc. }
                         split. { exact Hwp. }
                         split. { exact Hbp. }
                         split. { exact Hcc. }
                         split.
                         { unfold conn_of_bound in Hcc.
                           exact (proj1 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r1) Hcc)). }
                         split. { exact Hho. }
                         { exact Ht_eq. }
                       + simpl in Hres. discriminate Hres.
                     - simpl in Hres. discriminate Hres. }
                   { simpl in Hres. discriminate Hres. }
             ++ left. exists 1, g. simpl. rewrite Hg. simpl. rewrite Hgb. simpl. rewrite Hgc. reflexivity.
      + assert (Hfe : far_endpoint A sc_N2 p = None).
        { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hg. reflexivity. }
        simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres.
  Qed.

  (* An [sc_N2] resolution implies an [N] resolution from the same
     start, with the same fuel, under [Hnoho]: the first [sc_N2]
     step is either an [r2] jump (then the [N] resolution terminates
     at the [r2]-wire-bound far endpoint) or a rewired far endpoint
     (then the [N] resolution follows the same step, or terminates
     there), and the induction continues from the [r1] partner. *)
  Local Lemma resolve_N_Some_of_scN2_Some (n : nat) (p t : port_ref)
    (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n p = Some t)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    exists q : port_ref, resolve_wire_endpoint_ho A Ar N a b r1 n p = Some q.
  Proof.
    revert p t Hp Hpc Hpd Hres. induction n as [|n' IH]; intros p t Hp Hpc Hpd Hres.
    - simpl in Hres. discriminate Hres.
    - assert (Hbound_wire : forall e : port_ref,
        is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true ->
        is_wire_bound_pos A Ar c d r2 e = true).
      { intros e Hbnd. unfold is_bound_port in Hbnd.
        destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i|] eqn:Hbp; [|discriminate Hbnd].
        destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc.
        - unfold is_wire_bound_pos. rewrite Hbp, Hcc.
          destruct (handoff_port A cc) as [pr|] eqn:Hho.
          + exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
            rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho.
          + destruct (find_some _ _ Hcc) as [_ Hcont].
            exact (handoff_port_None_wire A cc i Hcont Hho).
        - exfalso.
          destruct (conn_of_bound_Some A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 i
                      (bound_pos_of_Some_range (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i Hbp))
            as [cc' [Hcc' _]]. rewrite Hcc' in Hcc. discriminate Hcc. }
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { assert (Hfe_sc : far_endpoint A sc_N2 p =
          (if is_wire_bound_pos A Ar c d r2 f then r2_jump f else Some (rw2'e f))).
        { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres.
        destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb2.
        - (* [r2] jump: [f] is not [r1]-bound, so the [N] resolution stops at [f]. *)
          exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
          destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbd; [|reflexivity].
          exfalso.
          assert (Hbd2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f = true).
          { exact (wire_bound_implies_bound A Ar c d r2 f Hwb2). }
          destruct (r1bound_ab_port f Hbd) as [Hfa|Hfb]; simpl in *.
          + destruct (r2bound_cd_port f Hbd2) as [Hfc|Hfd]; simpl in *.
            * apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc.
            * apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd.
          + destruct (r2bound_cd_port f Hbd2) as [Hfc|Hfd]; simpl in *.
            * apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc.
            * apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd.
        - (* Plain rewired step. *)
          destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e f)) eqn:Hbd.
          + assert (Hg_eq : f = rw2'e f). { exact (rw2e_r1bound_fixed f Hbd). }
            destruct (wire_partner_of A Ar a b r1 (rw2'e f)) as [f'|] eqn:Hwp.
            * assert (Hwp_f : wire_partner_of A Ar a b r1 f = Some f').
              { rewrite Hg_eq. exact Hwp. }
              assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n' f' = Some t).
              { exact Hres. }
              assert (Hf'_wb : is_wire_bound_pos A Ar a b r1 f' = true).
              { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f'
                  (wire_partner_Some_is_wire_bound A Ar a b r1 f f' Hwp_f) Hwp_f). }
              assert (Hf'_ab : fst f' = a \/ fst f' = b).
              { exact (r1bound_ab_port f' (wire_bound_implies_bound A Ar a b r1 f' Hf'_wb)). }
              assert (Hf'_age : has_agent A N (fst f')).
              { destruct Hf'_ab as [Hq|Hq]; rewrite Hq; [exact Ha | exact Hb]. }
              assert (Hf'_nc : fst f' <> c).
              { destruct Hf'_ab as [Hq|Hq]; rewrite Hq; [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
              assert (Hf'_nd : fst f' <> d).
              { destruct Hf'_ab as [Hq|Hq]; rewrite Hq; [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
              destruct (IH f' t Hf'_age Hf'_nc Hf'_nd Hres') as [q Hq].
              exists q. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
              rewrite <- Hg_eq in Hbd. rewrite Hbd. rewrite Hwp_f. exact Hq.
            * simpl in Hres.
              destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e f)) as [i|] eqn:Hbp; simpl in Hres.
              { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc; simpl in Hres.
                { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                  { exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
                    rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho. }
                  { discriminate Hres. } }
                { discriminate Hres. } }
              { discriminate Hres. }
          + assert (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f = false).
            { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbc; [|reflexivity].
              rewrite (Hbound_wire f Hbc) in Hwb2. discriminate Hwb2. }
            assert (Hrw : rw2'e f = f). { exact (rw2e_id_of_not_bound f Hnb2). }
            exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
            destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbf; [|reflexivity].
            exfalso. rewrite Hrw in Hbd. rewrite Hbf in Hbd. discriminate Hbd. }
      { assert (Hfe_sc : far_endpoint A sc_N2 p = None).
        { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* HO version of [resolve_N_Some_of_scN2_Some]: no [Hnoho] premise.
     The two hand-off subcases that [Hnoho] discharged are handled
     directly: a hand-off [r2]-bound far endpoint is not [r1]-bound, so
     the [N] resolution stops there; and a hand-off [r1] terminal in
     [sc_N2] is matched in [N] by the same hand-off freshening. *)
  Local Lemma resolve_N_Some_of_scN2_Some_ho (n : nat) (p t : port_ref)
      (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d)
      (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n p = Some t) :
    exists q : port_ref, resolve_wire_endpoint_ho A Ar N a b r1 n p = Some q.
  Proof.
    revert p t Hp Hpc Hpd Hres. induction n as [|n' IH]; intros p t Hp Hpc Hpd Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      + assert (Hfe_sc : far_endpoint A sc_N2 p =
          (if is_wire_bound_pos A Ar c d r2 f then r2_jump f else Some (rw2'e f))).
        { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres.
        destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb2.
        * (* r2 jump: f is not r1-bound, so the N resolution stops at f. *)
          exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
          destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbd; [|reflexivity].
          exfalso.
          assert (Hbd2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f = true).
          { exact (wire_bound_implies_bound A Ar c d r2 f Hwb2). }
          destruct (r1bound_ab_port f Hbd) as [Hfa|Hfb]; simpl in *.
          -- destruct (r2bound_cd_port f Hbd2) as [Hfc|Hfd]; simpl in *.
             ++ apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc.
             ++ apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd.
          -- destruct (r2bound_cd_port f Hbd2) as [Hfc|Hfd]; simpl in *.
             ++ apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc.
             ++ apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd.
        * destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e f)) eqn:Hbd.
          -- assert (Hg_eq : f = rw2'e f). { exact (rw2e_r1bound_fixed f Hbd). }
             destruct (wire_partner_of A Ar a b r1 (rw2'e f)) as [f'|] eqn:Hwp.
             ++ assert (Hwp_f : wire_partner_of A Ar a b r1 f = Some f').
                { rewrite Hg_eq. exact Hwp. }
                assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n' f' = Some t).
                { exact Hres. }
                assert (Hf'_wb : is_wire_bound_pos A Ar a b r1 f' = true).
                { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 f f'
                    (wire_partner_Some_is_wire_bound A Ar a b r1 f f' Hwp_f) Hwp_f). }
                assert (Hf'_ab : fst f' = a \/ fst f' = b).
                { exact (r1bound_ab_port f' (wire_bound_implies_bound A Ar a b r1 f' Hf'_wb)). }
                assert (Hf'_age : has_agent A N (fst f')).
                { destruct Hf'_ab as [Hq|Hq]; rewrite Hq; [exact Ha | exact Hb]. }
                assert (Hf'_nc : fst f' <> c).
                { destruct Hf'_ab as [Hq|Hq]; rewrite Hq; [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
                assert (Hf'_nd : fst f' <> d).
                { destruct Hf'_ab as [Hq|Hq]; rewrite Hq; [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
                destruct (IH f' t Hf'_age Hf'_nc Hf'_nd Hres') as [q Hq].
                exists q. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
                rewrite <- Hg_eq in Hbd. rewrite Hbd. rewrite Hwp_f. exact Hq.
             ++ (* hand-off terminal in sc_N2 *)
                destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e f)) as [i|] eqn:Hbp; simpl in Hres.
                { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc; simpl in Hres.
                  - destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                    + exists (freshen_pr A N pr).
                      unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
                      rewrite <- Hg_eq in Hbd. rewrite Hbd.
                      rewrite <- Hg_eq in Hwp. rewrite Hwp.
                      rewrite <- Hg_eq in Hbp. rewrite Hbp.
                      rewrite Hcc. rewrite Hho. reflexivity.
                    + discriminate Hres.
                  - discriminate Hres. }
                { discriminate Hres. }
          -- (* rw2'e f not r1-bound *)
             destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbc.
             ++ (* f is r2-bound, hence not r1-bound: N resolution stops at f *)
                assert (Hnb_r1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f = false).
                { destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbf; [|reflexivity].
                  exfalso.
                  destruct (r1bound_ab_port f Hbf) as [Hfa|Hfb]; simpl in *.
                  - destruct (r2bound_cd_port f Hbc) as [Hfc|Hfd]; simpl in *.
                    + apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc.
                    + apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd.
                  - destruct (r2bound_cd_port f Hbc) as [Hfc|Hfd]; simpl in *.
                    + apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc.
                    + apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. }
                exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl. rewrite Hnb_r1. reflexivity.
             ++ (* f not r2-bound: rw2'e f = f *)
                assert (Hrw : rw2'e f = f). { exact (rw2e_id_of_not_bound f Hbc). }
                exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
                destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hbf; [|reflexivity].
                exfalso. rewrite Hrw in Hbd. rewrite Hbf in Hbd. discriminate Hbd.
      + assert (Hfe_sc : far_endpoint A sc_N2 p = None).
        { rewrite (sc_far_endpoint p Hp Hpc Hpd). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. discriminate Hres.
  Qed.

  (* One-crossing-side bridge: if the [r1]-resolution in [N] of
     the first boundary port of [cc1] terminates at an
     [r2]-wire-bound [jN], then the [r2] wire connection through
     [jN] materializes in [sc_N1] the [canon_rename] of the
     [sc_N2] link of [cc1]. The [jN] endpoint resolves in [sc_N1]
     to the combined terminal of the *other* boundary port (via
     [comb_commonality_r1_jump] at [bj]), and its [r2] partner
     resolves to the combined terminal of the first boundary port
     (via [comb_resolve_r1res_to_r2partner]). *)
  Local Lemma bridge_r2_x_of_one_crossing (cc1 : connection A)
    (p1 p2 qi qj jN : port_ref)
    (Hcc1 : In cc1 (ru_conn r1))
    (Hwp12 : wire_partner_of A Ar a b r1 p1 = Some p2)
    (Hres_sc_1 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p1 = Some qi)
    (Hres_sc_2 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p2 = Some qj)
    (Hres_N_1 : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p1 = Some jN)
    (Hcross : is_wire_bound_pos A Ar c d r2 jN = true)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None)
    (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    exists cc2, In cc2 (ru_conn r2) /\
      wire_link A Ar sc_N1 c d r2 cc2 = Some (canon_rename (mk_link qi qj)).
  Proof.
    set (bi := p1).
    set (bj := p2).
    assert (Hwp_bi : wire_partner_of A Ar a b r1 bi = Some bj).
    { exact Hwp12. }
    assert (Hwp_bj : wire_partner_of A Ar a b r1 bj = Some bi).
    { exact (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ Hwp_bi). }
    assert (Hwb_i : is_wire_bound_pos A Ar a b r1 bi = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_bi). }
    assert (Hwb_j : is_wire_bound_pos A Ar a b r1 bj = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_bj). }
    destruct (scN2_res_eq_comb_of_noho bi qi Hwb_i Hres_sc_1 Hnoho) as [Bi [ei [Hcomb_i Heq_i]]].
    destruct (scN2_res_eq_comb_of_noho bj qj Hwb_j Hres_sc_2 Hnoho) as [Bj [ej [Hcomb_j Heq_j]]].
    rewrite Heq_i, Heq_j.
    pose proof (wire_bound_pos_has_partner A Ar c d r2 jN Hcross) as Hne.
    destruct (wire_partner_of A Ar c d r2 jN) as [g|] eqn:Hwp_g; [|contradiction].
    assert (Hwb_g : is_wire_bound_pos A Ar c d r2 g = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ Hwp_g)). }
    assert (Hcomb_g : exists B', comb_resolve B' g = Some ei).
    { exact (comb_resolve_r1res_to_r2partner _ bi jN g ei Bi Hres_N_1 Hcross Hwp_g Hcomb_i). }
    destruct Hcomb_g as [Bg Hcomb_g].
    assert (Hjump_bj : r1_jump bj = Some jN).
    { unfold r1_jump. rewrite Hwp_bj. unfold r1res. exact Hres_N_1. }
    destruct (comb_commonality_r1_jump bj ej jN Bj Hcomb_j Hjump_bj Hcross) as [Bj' Hcomb_jN].
    assert (Hres1_g : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 g = Some ei).
    { exact (scN1_res_eq_comb_of_noho g ei Bg Hwb_g Hcomb_g Hnoho). }
    assert (Hres1_jN : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 jN = Some ej).
    { exact (scN1_res_eq_comb_of_noho jN ej Bj' Hcross Hcomb_jN Hnoho). }
    (* Extract [cc2] from [jN]'s [r2] wire boundness. *)
    unfold is_wire_bound_pos in Hcross.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d jN) as [i2|] eqn:Hp2; [|discriminate Hcross].
    destruct (conn_of_bound A (ru_conn r2) i2) as [cc2|] eqn:Hcc2; [|discriminate Hcross].
    assert (Hfind : In cc2 (ru_conn r2) /\ conn_contains_bound A cc2 i2 = true).
    { unfold conn_of_bound in Hcc2. exact (find_some _ _ Hcc2). }
    destruct Hfind as [Hcc2_in Hcontains].
    assert (Hi2_lt : i2 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc2 Hcc2_in i2 Hcontains). }
    assert (HjN_eq : jN = bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2).
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d Hcd jN i2 Hi2_lt Hp2). }
    destruct cc2 as [e1 e2].
    destruct e1 as [i'|pr1]; destruct e2 as [j'|pr2]; simpl in Hcross, Hcontains.
    all: try discriminate Hcross.
    (* [cc2 = (EpBound i', EpBound j')] *)
      assert (Hwp2 : wire_positions A (EpBound i', EpBound j') = Some (i', j')). { reflexivity. }
      assert (Hi'_lt : i' < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 _ Hcc2_in i' (proj1 (wire_positions_contains A _ i' j' Hwp2))). }
      assert (Hj'_lt : j' < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 _ Hcc2_in j' (proj2 (wire_positions_contains A _ i' j' Hwp2))). }
      assert (Hpos : i' = i2 \/ j' = i2).
      { apply orb_true_iff in Hcontains. destruct Hcontains as [H|H].
        - apply (proj1 (Nat.eqb_eq i' i2)) in H. left. exact H.
        - apply (proj1 (Nat.eqb_eq j' i2)) in H. right. exact H. }
      destruct Hpos as [Hpos|Hpos].
      - (* [i' = i2]: first boundary is [jN], partner is [g]. *)
        subst i'.
        assert (Hwp_jN : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2)
                         = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j')).
        { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 _ Hcc2_in i2 j' Hwp2 Hi2_lt). }
        rewrite <- HjN_eq in Hwp_jN. rewrite Hwp_g in Hwp_jN. injection Hwp_jN as Hg_eq.
        exists (EpBound i2, EpBound j'). split. { exact Hcc2_in. }
        assert (He_agent_i : has_agent A N (fst ei)).
        { assert (Hbi_agent : has_agent A N (fst bi)).
          { destruct (is_wire_bound_pos_ab bi Hwb_i) as [Hq|Hq]; rewrite Hq; [exact Ha | exact Hb]. }
          exact (comb_resolve_result_in_N Bi bi Hbi_agent ei Hcomb_i). }
        assert (He_agent_j : has_agent A N (fst ej)).
        { assert (Hbj_agent : has_agent A N (fst bj)).
          { destruct (is_wire_bound_pos_ab bj Hwb_j) as [Hq|Hq]; rewrite Hq; [exact Ha | exact Hb]. }
          exact (comb_resolve_result_in_N Bj bj Hbj_agent ej Hcomb_j). }
        assert (Hres1_jN' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) jN = Some ej).
        { exact Hres1_jN. }
        assert (Hres1_g' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) g = Some ei).
        { exact Hres1_g. }
        unfold wire_link. rewrite Hwp2. simpl.
        rewrite <- HjN_eq. rewrite <- Hg_eq.
        rewrite Hres1_jN'. rewrite Hres1_g'.
        rewrite (canon_rename_mk_link ei ej).
        assert (Hei : (comm_map sc_M sc_M1 sc_M2 (fst ei), snd ei) = ei).
        { destruct ei as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_i HabM1). }
        assert (Hej : (comm_map sc_M sc_M1 sc_M2 (fst ej), snd ej) = ej).
        { destruct ej as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_j HabM1). }
        rewrite Hei, Hej. rewrite (mk_link_comm ej ei). reflexivity.
      - (* [j' = i2]: second boundary is [jN], first boundary is [g]. *)
        subst j'.
        assert (Hwp_i' : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i')
                         = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2)).
        { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 _ Hcc2_in i' i2 Hwp2 Hi'_lt). }
        rewrite <- HjN_eq in Hwp_i'. apply (wire_partner_sym A Ar c d r2 Hcd Hc2) in Hwp_i'.
        rewrite Hwp_g in Hwp_i'. injection Hwp_i' as Hg_eq.
        exists (EpBound i', EpBound i2). split. { exact Hcc2_in. }
        assert (He_agent_i : has_agent A N (fst ei)).
        { assert (Hbi_agent : has_agent A N (fst bi)).
          { destruct (is_wire_bound_pos_ab bi Hwb_i) as [Hq|Hq]; rewrite Hq; [exact Ha | exact Hb]. }
          exact (comb_resolve_result_in_N Bi bi Hbi_agent ei Hcomb_i). }
        assert (He_agent_j : has_agent A N (fst ej)).
        { assert (Hbj_agent : has_agent A N (fst bj)).
          { destruct (is_wire_bound_pos_ab bj Hwb_j) as [Hq|Hq]; rewrite Hq; [exact Ha | exact Hb]. }
          exact (comb_resolve_result_in_N Bj bj Hbj_agent ej Hcomb_j). }
        assert (Hres1_jN' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) jN = Some ej).
        { exact Hres1_jN. }
        assert (Hres1_g' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) g = Some ei).
        { exact Hres1_g. }
        unfold wire_link. rewrite Hwp2. simpl.
        rewrite <- HjN_eq. rewrite <- Hg_eq.
        rewrite Hres1_g'. rewrite Hres1_jN'.
        rewrite (canon_rename_mk_link ei ej).
        assert (Hei : (comm_map sc_M sc_M1 sc_M2 (fst ei), snd ei) = ei).
        { destruct ei as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_i HabM1). }
        assert (Hej : (comm_map sc_M sc_M1 sc_M2 (fst ej), snd ej) = ej).
        { destruct ej as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_j HabM1). }
        rewrite Hei, Hej. reflexivity.
  Qed.

  (* The link-level crossing bridge under no hand-off: a crossing
     [r1] connection [cc1] materializing in [sc_N2] is matched by
     an [r2] connection [cc2] materializing in [sc_N1] the
     [canon_rename] of the same link. The main--main case of
     [is_crossing_r1_conn] is impossible
     ([wire_link_N_not_main_main_cd]); the incident case is the
     one-crossing-side bridge, applied to whichever endpoint of
     the [N] link is [r2]-wire-bound. *)
  Local Lemma bridge_r2_x_noho (cc1 : connection A) (l1 : port_ref * port_ref)
    (Hcc1 : In cc1 (ru_conn r1))
    (Hcross1 : is_crossing_r1_conn cc1 = true)
    (Hw1 : wire_link A Ar sc_N2 a b r1 cc1 = Some l1)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None)
    (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    exists cc2, In cc2 (ru_conn r2) /\
      wire_link A Ar sc_N1 c d r2 cc2 = Some (canon_rename l1).
  Proof.
    destruct (wire_link_Some_char A Ar sc_N2 a b r1 cc1 l1 Hw1) as [i [j [qi [qj [Hwp [Hres_sc_i [Hres_sc_j Hl1]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc1 Hcc1 i (proj1 (wire_positions_contains A cc1 i j Hwp))). }
    assert (Hwp_bi : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)).
    { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc1 Hcc1 i j Hwp Hi_lt). }
    assert (Hwp_bj : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)).
    { exact (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ Hwp_bi). }
    unfold is_crossing_r1_conn in Hcross1.
    destruct (wire_link A Ar N a b r1 cc1) as [lN|] eqn:HwN; [|discriminate Hcross1].
    simpl in Hcross1.
    destruct (wire_link_Some_char A Ar N a b r1 cc1 lN HwN) as [iN [jN [qiN [qjN [HwpN [Hres_N_i [Hres_N_j HlN]]]]]]].
    rewrite HwpN in Hwp. injection Hwp as Hi_eq Hj_eq. subst iN. subst jN.
    destruct (is_main_main_link c d lN) eqn:Hmm.
    { exfalso. pose proof (wire_link_N_not_main_main_cd cc1 lN Hcc1 HwN) as Hnot. rewrite Hmm in Hnot. discriminate Hnot. }
    destruct (link_incident_wire_bound A Ar c d r2 lN) eqn:Hinc; [|discriminate Hcross1].
    unfold link_incident_wire_bound in Hinc. rewrite HlN in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qiN qjN); simpl in Hinc.
    - destruct (is_wire_bound_pos A Ar c d r2 qiN) eqn:Hwb_iN.
      + destruct (bridge_r2_x_of_one_crossing cc1 _ _ qi qj qiN Hcc1 Hwp_bi Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN Hnoho HabM1) as [cc2 [Hcc2 Hwl]].
        exists cc2. split. { exact Hcc2. } rewrite Hl1. exact Hwl.
      + destruct (is_wire_bound_pos A Ar c d r2 qjN) eqn:Hwb_jN.
        * destruct (bridge_r2_x_of_one_crossing cc1 _ _ qj qi qjN Hcc1 Hwp_bj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN Hnoho HabM1) as [cc2 [Hcc2 Hwl]].
          exists cc2. split. { exact Hcc2. } rewrite Hl1. rewrite (mk_link_comm qj qi) in Hwl. exact Hwl.
        * discriminate Hinc.
    - destruct (is_wire_bound_pos A Ar c d r2 qiN) eqn:Hwb_iN.
      + destruct (bridge_r2_x_of_one_crossing cc1 _ _ qi qj qiN Hcc1 Hwp_bi Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN Hnoho HabM1) as [cc2 [Hcc2 Hwl]].
        exists cc2. split. { exact Hcc2. } rewrite Hl1. exact Hwl.
      + destruct (is_wire_bound_pos A Ar c d r2 qjN) eqn:Hwb_jN.
        * destruct (bridge_r2_x_of_one_crossing cc1 _ _ qj qi qjN Hcc1 Hwp_bj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN Hnoho HabM1) as [cc2 [Hcc2 Hwl]].
          exists cc2. split. { exact Hcc2. } rewrite Hl1. rewrite (mk_link_comm qj qi) in Hwl. exact Hwl.
        * discriminate Hinc.
  Qed.

  (* Mirror of [bridge_r2_x_of_one_crossing]: if the [r2]-resolution
     in [N] of the first boundary port of [cc2] terminates at an
     [r1]-wire-bound [jN], then the [r1] wire connection through
     [jN] materializes in [sc_N2] the [canon_rename] of the
     [sc_N1] link of [cc2]. *)
  Local Lemma bridge_r1_x_of_one_crossing (cc2 : connection A)
    (p1 p2 qi qj jN : port_ref)
    (Hcc2 : In cc2 (ru_conn r2))
    (Hwp12 : wire_partner_of A Ar c d r2 p1 = Some p2)
    (Hres_sc_1 : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p1 = Some qi)
    (Hres_sc_2 : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p2 = Some qj)
    (Hres_N_1 : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 p1 = Some jN)
    (Hcross : is_wire_bound_pos A Ar a b r1 jN = true)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None)
    (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    exists cc1, In cc1 (ru_conn r1) /\
      wire_link A Ar sc_N2 a b r1 cc1 = Some (canon_rename (mk_link qi qj)).
  Proof.
    set (ci := p1).
    set (cj := p2).
    assert (Hwp_ci : wire_partner_of A Ar c d r2 ci = Some cj).
    { exact Hwp12. }
    assert (Hwp_cj : wire_partner_of A Ar c d r2 cj = Some ci).
    { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ Hwp_ci). }
    assert (Hwb_i : is_wire_bound_pos A Ar c d r2 ci = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_ci). }
    assert (Hwb_j : is_wire_bound_pos A Ar c d r2 cj = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_cj). }
    destruct (scN1_res_comb_of_noho ci qi Hwb_i Hres_sc_1 Hnoho) as [Bi [ei [Hcomb_i Heq_i]]].
    destruct (scN1_res_comb_of_noho cj qj Hwb_j Hres_sc_2 Hnoho) as [Bj [ej [Hcomb_j Heq_j]]].
    rewrite Heq_i, Heq_j.
    pose proof (wire_bound_pos_has_partner A Ar a b r1 jN Hcross) as Hne.
    destruct (wire_partner_of A Ar a b r1 jN) as [g|] eqn:Hwp_g; [|contradiction].
    assert (Hwb_g : is_wire_bound_pos A Ar a b r1 g = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ Hwp_g)). }
    assert (Hcomb_g : exists B', comb_resolve B' g = Some ei).
    { exact (comb_resolve_r2res_to_r1partner _ ci jN g ei Bi Hres_N_1 Hcross Hwp_g Hcomb_i). }
    destruct Hcomb_g as [Bg Hcomb_g].
    assert (Hjump_cj : r2_jump cj = Some jN).
    { unfold r2_jump. rewrite Hwp_cj. unfold r2res. exact Hres_N_1. }
    destruct (comb_commonality_r2_jump cj ej jN Bj Hcomb_j Hjump_cj Hcross) as [Bj' Hcomb_jN].
    assert (Hres2_g : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 g = Some ei).
    { exact (scN2_res_of_comb_of_noho g ei Bg Hwb_g Hcomb_g Hnoho). }
    assert (Hres2_jN : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 jN = Some ej).
    { exact (scN2_res_of_comb_of_noho jN ej Bj' Hcross Hcomb_jN Hnoho). }
    (* Extract [cc1] from [jN]'s [r1] wire boundness. *)
    unfold is_wire_bound_pos in Hcross.
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b jN) as [i1|] eqn:Hp1; [|discriminate Hcross].
    destruct (conn_of_bound A (ru_conn r1) i1) as [cc1|] eqn:Hcc1; [|discriminate Hcross].
    assert (Hfind : In cc1 (ru_conn r1) /\ conn_contains_bound A cc1 i1 = true).
    { unfold conn_of_bound in Hcc1. exact (find_some _ _ Hcc1). }
    destruct Hfind as [Hcc1_in Hcontains].
    assert (Hi1_lt : i1 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc1 Hcc1_in i1 Hcontains). }
    assert (HjN_eq : jN = bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1).
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b Hab jN i1 Hi1_lt Hp1). }
    destruct cc1 as [e1 e2].
    destruct e1 as [i'|pr1]; destruct e2 as [j'|pr2]; simpl in Hcross, Hcontains.
    all: try discriminate Hcross.
    (* [cc1 = (EpBound i', EpBound j')] *)
      assert (Hwp2 : wire_positions A (EpBound i', EpBound j') = Some (i', j')). { reflexivity. }
      assert (Hi'_lt : i' < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
      { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 _ Hcc1_in i' (proj1 (wire_positions_contains A _ i' j' Hwp2))). }
      assert (Hj'_lt : j' < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
      { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 _ Hcc1_in j' (proj2 (wire_positions_contains A _ i' j' Hwp2))). }
      assert (Hpos : i' = i1 \/ j' = i1).
      { apply orb_true_iff in Hcontains. destruct Hcontains as [H|H].
        - apply (proj1 (Nat.eqb_eq i' i1)) in H. left. exact H.
        - apply (proj1 (Nat.eqb_eq j' i1)) in H. right. exact H. }
      destruct Hpos as [Hpos|Hpos].
      - (* [i' = i1]: first boundary is [jN], partner is [g]. *)
        subst i'.
        assert (Hwp_jN : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1)
                         = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j')).
        { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 _ Hcc1_in i1 j' Hwp2 Hi1_lt). }
        rewrite <- HjN_eq in Hwp_jN. rewrite Hwp_g in Hwp_jN. injection Hwp_jN as Hg_eq.
        exists (EpBound i1, EpBound j'). split. { exact Hcc1_in. }
        assert (He_agent_i : has_agent A N (fst ei)).
        { assert (Hci_agent : has_agent A N (fst ci)).
          { destruct (is_wire_bound_pos_cd ci Hwb_i) as [Hq|Hq]; rewrite Hq; [exact Hc | exact Hd]. }
          exact (comb_resolve_result_in_N Bi ci Hci_agent ei Hcomb_i). }
        assert (He_agent_j : has_agent A N (fst ej)).
        { assert (Hcj_agent : has_agent A N (fst cj)).
          { destruct (is_wire_bound_pos_cd cj Hwb_j) as [Hq|Hq]; rewrite Hq; [exact Hc | exact Hd]. }
          exact (comb_resolve_result_in_N Bj cj Hcj_agent ej Hcomb_j). }
        assert (Hres2_jN' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) jN = Some ej).
        { exact Hres2_jN. }
        assert (Hres2_g' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g = Some ei).
        { exact Hres2_g. }
        unfold wire_link. rewrite Hwp2. simpl.
        rewrite <- HjN_eq. rewrite <- Hg_eq.
        rewrite Hres2_jN'. rewrite Hres2_g'.
        rewrite (canon_rename_mk_link ei ej).
        assert (Hei : (comm_map sc_M sc_M1 sc_M2 (fst ei), snd ei) = ei).
        { destruct ei as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_i HabM1). }
        assert (Hej : (comm_map sc_M sc_M1 sc_M2 (fst ej), snd ej) = ej).
        { destruct ej as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_j HabM1). }
        rewrite Hei, Hej. rewrite (mk_link_comm ej ei). reflexivity.
      - (* [j' = i1]: second boundary is [jN], first boundary is [g]. *)
        subst j'.
        assert (Hwp_i' : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i')
                         = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1)).
        { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 _ Hcc1_in i' i1 Hwp2 Hi'_lt). }
        rewrite <- HjN_eq in Hwp_i'. apply (wire_partner_sym A Ar a b r1 Hab Hc1) in Hwp_i'.
        rewrite Hwp_g in Hwp_i'. injection Hwp_i' as Hg_eq.
        exists (EpBound i', EpBound i1). split. { exact Hcc1_in. }
        assert (He_agent_i : has_agent A N (fst ei)).
        { assert (Hci_agent : has_agent A N (fst ci)).
          { destruct (is_wire_bound_pos_cd ci Hwb_i) as [Hq|Hq]; rewrite Hq; [exact Hc | exact Hd]. }
          exact (comb_resolve_result_in_N Bi ci Hci_agent ei Hcomb_i). }
        assert (He_agent_j : has_agent A N (fst ej)).
        { assert (Hcj_agent : has_agent A N (fst cj)).
          { destruct (is_wire_bound_pos_cd cj Hwb_j) as [Hq|Hq]; rewrite Hq; [exact Hc | exact Hd]. }
          exact (comb_resolve_result_in_N Bj cj Hcj_agent ej Hcomb_j). }
        assert (Hres2_jN' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) jN = Some ej).
        { exact Hres2_jN. }
        assert (Hres2_g' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g = Some ei).
        { exact Hres2_g. }
        unfold wire_link. rewrite Hwp2. simpl.
        rewrite <- HjN_eq. rewrite <- Hg_eq.
        rewrite Hres2_g'. rewrite Hres2_jN'.
        rewrite (canon_rename_mk_link ei ej).
        assert (Hei : (comm_map sc_M sc_M1 sc_M2 (fst ei), snd ei) = ei).
        { destruct ei as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_i HabM1). }
        assert (Hej : (comm_map sc_M sc_M1 sc_M2 (fst ej), snd ej) = ej).
        { destruct ej as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent_j HabM1). }
        rewrite Hei, Hej. reflexivity.
  Qed.

  (* Mirror of [bridge_r2_x_noho]: a crossing [r2] connection [cc2]
     materializing in [sc_N1] is matched by an [r1] connection [cc1]
     materializing in [sc_N2] the [canon_rename] of the same link.
     The [a b] main--main case of [is_crossing_r2_conn] is
     impossible ([wire_link_N_not_main_main_ab]); the incident case
     is the one-crossing-side bridge, applied to whichever endpoint
     of the [N] link is [r1]-wire-bound. *)
  Local Lemma bridge_r1_x_noho (cc2 : connection A) (l2 : port_ref * port_ref)
    (Hcc2 : In cc2 (ru_conn r2))
    (Hcross2 : is_crossing_r2_conn cc2 = true)
    (Hw2 : wire_link A Ar sc_N1 c d r2 cc2 = Some l2)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None)
    (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    exists cc1, In cc1 (ru_conn r1) /\
      wire_link A Ar sc_N2 a b r1 cc1 = Some (canon_rename l2).
  Proof.
    destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc2 l2 Hw2) as [i [j [qi [qj [Hwp [Hres_sc_i [Hres_sc_j Hl2]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc2 Hcc2 i (proj1 (wire_positions_contains A cc2 i j Hwp))). }
    assert (Hwp_ci : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)).
    { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc2 Hcc2 i j Hwp Hi_lt). }
    assert (Hwp_cj : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)).
    { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ Hwp_ci). }
    unfold is_crossing_r2_conn in Hcross2.
    destruct (wire_link A Ar N c d r2 cc2) as [lN|] eqn:HwN; [|discriminate Hcross2].
    simpl in Hcross2.
    destruct (wire_link_Some_char A Ar N c d r2 cc2 lN HwN) as [iN [jN [qiN [qjN [HwpN [Hres_N_i [Hres_N_j HlN]]]]]]].
    rewrite HwpN in Hwp. injection Hwp as Hi_eq Hj_eq. subst iN. subst jN.
    destruct (is_main_main_link a b lN) eqn:Hmm.
    { exfalso. pose proof (wire_link_N_not_main_main_ab cc2 lN Hcc2 HwN) as Hnot. rewrite Hmm in Hnot. discriminate Hnot. }
    destruct (link_incident_wire_bound A Ar a b r1 lN) eqn:Hinc; [|discriminate Hcross2].
    unfold link_incident_wire_bound in Hinc. rewrite HlN in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qiN qjN); simpl in Hinc.
    - destruct (is_wire_bound_pos A Ar a b r1 qiN) eqn:Hwb_iN.
      + destruct (bridge_r1_x_of_one_crossing cc2 _ _ qi qj qiN Hcc2 Hwp_ci Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN Hnoho HabM1) as [cc1 [Hcc1 Hwl]].
        exists cc1. split. { exact Hcc1. } rewrite Hl2. exact Hwl.
      + destruct (is_wire_bound_pos A Ar a b r1 qjN) eqn:Hwb_jN.
        * destruct (bridge_r1_x_of_one_crossing cc2 _ _ qj qi qjN Hcc2 Hwp_cj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN Hnoho HabM1) as [cc1 [Hcc1 Hwl]].
          exists cc1. split. { exact Hcc1. } rewrite Hl2. rewrite (mk_link_comm qj qi) in Hwl. exact Hwl.
        * discriminate Hinc.
    - destruct (is_wire_bound_pos A Ar a b r1 qiN) eqn:Hwb_iN.
      + destruct (bridge_r1_x_of_one_crossing cc2 _ _ qi qj qiN Hcc2 Hwp_ci Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN Hnoho HabM1) as [cc1 [Hcc1 Hwl]].
        exists cc1. split. { exact Hcc1. } rewrite Hl2. exact Hwl.
      + destruct (is_wire_bound_pos A Ar a b r1 qjN) eqn:Hwb_jN.
        * destruct (bridge_r1_x_of_one_crossing cc2 _ _ qj qi qjN Hcc2 Hwp_cj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN Hnoho HabM1) as [cc1 [Hcc1 Hwl]].
          exists cc1. split. { exact Hcc1. } rewrite Hl2. rewrite (mk_link_comm qj qi) in Hwl. exact Hwl.
        * discriminate Hinc.
  Qed.

  (* An [r1]-resolution in [N] whose terminal is not
     [r2]-wire-bound is followed identically by [comb_resolve]:
     the combined walk takes the same [r1] steps and terminates
     at the same port. (Hand-off terminals are excluded by
     [Hnoho]: a hand-off branch would return a freshened port
     with no [comb_resolve] counterpart.) *)
  Local Lemma comb_resolve_of_N_resolve_non_r2 (n : nat) (p q : port_ref)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1 n p = Some q)
    (Hnr : is_wire_bound_pos A Ar c d r2 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    exists B : nat, comb_resolve B p = Some q.
  Proof.
    revert p Hres. induction n as [|n' IH]; intros p Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
        destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hb.
        { destruct (wire_partner_of A Ar a b r1 f) as [p'|] eqn:Hwp.
          { assert (Hwb : is_wire_bound_pos A Ar a b r1 f = true).
            { exact (wire_partner_Some_is_wire_bound A Ar a b r1 f p' Hwp). }
            change (resolve_wire_endpoint_ho A Ar N a b r1 n' p' = Some q) in Hres.
            destruct (IH p' Hres) as [B HB].
            exists (S B). simpl. rewrite Hfe. simpl. rewrite Hwb. simpl. rewrite Hwp. exact HB. }
          { destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) as [i|] eqn:Hbp; simpl in Hres.
            { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc; simpl in Hres.
              { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                { exfalso. destruct (find_some _ _ Hcc) as [Hcc_in _]. rewrite (Hnoho r1 (or_introl eq_refl) cc Hcc_in) in Hho. discriminate Hho. }
                { discriminate Hres. } }
              { discriminate Hres. } }
            { discriminate Hres. } } }
        { injection Hres as Hq. subst q.
          exists 1. simpl. rewrite Hfe. simpl.
          destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb.
          { exfalso. apply (wire_bound_implies_bound A Ar a b r1 f) in Hwb. rewrite Hb in Hwb. discriminate Hwb. }
          simpl. rewrite Hnr. reflexivity. } }
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* HO form of [comb_resolve_of_N_resolve_non_r2], with no [Hnoho]:
     the combined terminal [e] is either the [N] terminal itself (and
     then not [r1]-bound) or an [r1]-bound hand-off port whose
     [N]-freshened form is the [N] terminal. *)
  Local Lemma comb_of_N_resolve_non_r2_ho (n : nat) (p q : port_ref)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1 n p = Some q)
    (Hnr : is_wire_bound_pos A Ar c d r2 q = false) :
    exists B : nat, exists e : port_ref, comb_resolve B p = Some e /\
      ((q = e /\ is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false) \/
       (exists pr : port_ref, exists i : nat, exists cc : connection A,
          q = freshen_pr A N pr /\
          is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true /\
          wire_partner_of A Ar a b r1 e = None /\
          bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i /\
          conn_of_bound A (ru_conn r1) i = Some cc /\
          handoff_port A cc = Some pr)).
  Proof.
    revert p Hres. induction n as [|n' IH]; intros p Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
        destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hb.
        { destruct (wire_partner_of A Ar a b r1 f) as [p'|] eqn:Hwp.
          { assert (Hwb : is_wire_bound_pos A Ar a b r1 f = true).
            { exact (wire_partner_Some_is_wire_bound A Ar a b r1 f p' Hwp). }
            change (resolve_wire_endpoint_ho A Ar N a b r1 n' p' = Some q) in Hres.
            destruct (IH p' Hres) as [B [e [HB Hdisj_e]]].
            exists (S B), e. split.
            - simpl. rewrite Hfe. simpl. rewrite Hwb. simpl. rewrite Hwp. exact HB.
            - exact Hdisj_e. }
          { destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) as [i|] eqn:Hbp; simpl in Hres.
            { destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc; simpl in Hres.
              { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                { assert (Hnotwire : is_wire_conn A cc = false).
                  { destruct (is_wire_conn A cc) eqn:Hwic; [|reflexivity].
                    exfalso. rewrite (is_wire_conn_no_handoff A cc Hwic) in Hho. discriminate Hho. }
                  assert (Hwb1 : is_wire_bound_pos A Ar a b r1 f = false).
                  { rewrite (is_wire_bound_pos_of_conn A Ar a b r1 i f Hbp cc Hcc). exact Hnotwire. }
                  assert (Hwb2 : is_wire_bound_pos A Ar c d r2 f = false).
                  { destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb2; [|reflexivity].
                    exfalso.
                    destruct (is_wire_bound_pos_cd f Hwb2) as [Hfc|Hfd].
                    - destruct (r1bound_ab_port f Hb) as [Hfa|Hfb].
                      + apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc.
                      + apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc.
                    - destruct (r1bound_ab_port f Hb) as [Hfa|Hfb].
                      + apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd.
                      + apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. }
                  injection Hres as Hq.
                  exists 1, f. split.
                  - simpl. rewrite Hfe. simpl. rewrite Hwb1. simpl. rewrite Hwb2. reflexivity.
                  - right. exists pr, i, cc. split. { symmetry. exact Hq. }
                    split. { exact Hb. } split. { exact Hwp. } split. { exact Hbp. }
                    split. { exact Hcc. } exact Hho. }
                { discriminate Hres. } }
              { discriminate Hres. } }
            { discriminate Hres. } } }
        { injection Hres as Hq. subst q.
          exists 1, f. split.
          - simpl. rewrite Hfe. simpl.
            destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb.
            { exfalso. apply (wire_bound_implies_bound A Ar a b r1 f) in Hwb. rewrite Hb in Hwb. discriminate Hwb. }
            simpl. rewrite Hnr. reflexivity.
          - left. split. { reflexivity. } exact Hb. } }
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* The [sc_N2] resolution of an [r1]-wire-bound port whose
     [N] resolution terminates at a non-[r2]-wire-bound port is
     that port: the combined terminal is the [N] terminal. *)
  Local Lemma scN2_res_eq_N_resolve_of_non_r2 (p q : port_ref)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (HresN : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p = Some q)
    (Hnr : is_wire_bound_pos A Ar c d r2 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some q.
  Proof.
    destruct (comb_resolve_of_N_resolve_non_r2 sc_bb1 p q HresN Hnr Hnoho) as [B HB].
    destruct (comb_filter_r1_term B p q HB) as [Hnil|Hex].
    { exfalso. destruct B as [|B']. { simpl in HB. discriminate HB. }
      destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
    destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe]]]]]]].
    assert (Hh_p : h = p).
    { destruct B as [|B']. { simpl in HB. discriminate HB. }
      destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
      rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
    subst h.
    assert (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q = false).
    { exact (proj2 (comb_terminal_unbound_of_noho B p q HB Hnoho)). }
    assert (Hnb1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q = false).
    { exact (proj1 (comb_terminal_unbound_of_noho B p q HB Hnoho)). }
    assert (Hrw : rw2'e q = q). { exact (rw2e_id_of_not_bound q Hnb2). }
    rewrite Hrw in Hfe.
    assert (Hlen : length (p :: tl) <= sc_bb1).
    { unfold sc_bb1. exact (t_chain_terminating_len_bound A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) (proj1 Hap_ab) Hc1 p (p :: tl) last Htc Hlast Hstep Hp). }
    exact (t_chain_terminating_resolves_ho A Ar sc_N2 a b r1 sc_bb1 p last (p :: tl) q Htc Hlast Hstep Hfe Hnb1 Hlen).
  Qed.

  (* Non-crossing bridge: a non-crossing [r1] connection materializes
     the same link in [sc_N2] as in [N] (both endpoints resolve
     identically, since neither [N] terminal is [r2]-wire-bound). *)
  Local Lemma bridge_r2_nc (cc : connection A) (lN : port_ref * port_ref)
    (Hcc : In cc (ru_conn r1))
    (HwN : wire_link A Ar N a b r1 cc = Some lN)
    (Hnc : is_crossing_r1_conn cc = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    wire_link A Ar sc_N2 a b r1 cc = Some lN.
  Proof.
    destruct (wire_link_Some_char A Ar N a b r1 cc lN HwN) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hl]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hwb_i : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
        (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hcc i j Hwp Hi_lt)). }
    assert (Hwb_j : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
        (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hcc i j Hwp Hi_lt))). }
    unfold is_crossing_r1_conn in Hnc. rewrite HwN in Hnc. simpl in Hnc.
    apply orb_false_iff in Hnc. destruct Hnc as [_ Hinc].
    unfold link_incident_wire_bound in Hinc. rewrite Hl in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qi qj); simpl in Hinc; apply orb_false_iff in Hinc.
    - destruct Hinc as [Hnr_i Hnr_j].
      assert (Hres_sc_i : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = Some qi).
      { exact (scN2_res_eq_N_resolve_of_non_r2 _ qi Hwb_i Hres_i Hnr_i Hnoho). }
      assert (Hres_sc_j : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = Some qj).
      { exact (scN2_res_eq_N_resolve_of_non_r2 _ qj Hwb_j Hres_j Hnr_j Hnoho). }
      unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j. rewrite <- Hl. reflexivity.
    - destruct Hinc as [Hnr_i Hnr_j].
      assert (Hres_sc_i : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = Some qi).
      { exact (scN2_res_eq_N_resolve_of_non_r2 _ qi Hwb_i Hres_i Hnr_j Hnoho). }
      assert (Hres_sc_j : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = Some qj).
      { exact (scN2_res_eq_N_resolve_of_non_r2 _ qj Hwb_j Hres_j Hnr_i Hnoho). }
      unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j. rewrite <- Hl. reflexivity.
  Qed.



  (* Mirror of [comb_resolve_of_N_resolve_non_r2] for [r2]: an
     [r2]-resolution in [N] whose terminal is not [r1]-wire-bound
     is followed identically by [comb_resolve]. *)
  Local Lemma comb_resolve_of_N_resolve_non_r1 (n : nat) (p q : port_ref)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2 n p = Some q)
    (Hnr : is_wire_bound_pos A Ar a b r1 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    exists B : nat, comb_resolve B p = Some q.
  Proof.
    revert p Hres. induction n as [|n' IH]; intros p Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hb.
        { destruct (wire_partner_of A Ar c d r2 f) as [p'|] eqn:Hwp.
          { assert (Hwb : is_wire_bound_pos A Ar c d r2 f = true).
            { exact (wire_partner_Some_is_wire_bound A Ar c d r2 f p' Hwp). }
            assert (Hnr_f : is_wire_bound_pos A Ar a b r1 f = false). { exact (sc_f_not_r1wb f Hwb). }
            change (resolve_wire_endpoint_ho A Ar N c d r2 n' p' = Some q) in Hres.
            destruct (IH p' Hres) as [B HB].
            exists (S B). simpl. rewrite Hfe. simpl. rewrite Hnr_f. simpl. rewrite Hwb. simpl. rewrite Hwp. exact HB. }
          { destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) as [i|] eqn:Hbp; simpl in Hres.
            { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc; simpl in Hres.
              { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                { exfalso. destruct (find_some _ _ Hcc) as [Hcc_in _]. rewrite (Hnoho r2 (or_intror eq_refl) cc Hcc_in) in Hho. discriminate Hho. }
                { discriminate Hres. } }
              { discriminate Hres. } }
            { discriminate Hres. } } }
        { injection Hres as Hq. subst q.
          exists 1. simpl. rewrite Hfe. simpl.
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb.
          { exfalso. apply (wire_bound_implies_bound A Ar c d r2 f) in Hwb. rewrite Hb in Hwb. discriminate Hwb. }
          simpl. rewrite Hnr. reflexivity. } }
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* HO form of [comb_resolve_of_N_resolve_non_r1], mirror of
     [comb_of_N_resolve_non_r2_ho]. *)
  Local Lemma comb_of_N_resolve_non_r1_ho (n : nat) (p q : port_ref)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2 n p = Some q)
    (Hnr : is_wire_bound_pos A Ar a b r1 q = false) :
    exists B : nat, exists e : port_ref, comb_resolve B p = Some e /\
      ((q = e /\ is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false) \/
       (exists pr : port_ref, exists i : nat, exists cc : connection A,
          q = freshen_pr A N pr /\
          is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true /\
          wire_partner_of A Ar c d r2 e = None /\
          bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i /\
          conn_of_bound A (ru_conn r2) i = Some cc /\
          handoff_port A cc = Some pr)).
  Proof.
    revert p Hres. induction n as [|n' IH]; intros p Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres.
        destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hb.
        { destruct (wire_partner_of A Ar c d r2 f) as [p'|] eqn:Hwp.
          { assert (Hwb : is_wire_bound_pos A Ar c d r2 f = true).
            { exact (wire_partner_Some_is_wire_bound A Ar c d r2 f p' Hwp). }
            assert (Hnr_f : is_wire_bound_pos A Ar a b r1 f = false). { exact (sc_f_not_r1wb f Hwb). }
            change (resolve_wire_endpoint_ho A Ar N c d r2 n' p' = Some q) in Hres.
            destruct (IH p' Hres) as [B [e [HB Hdisj_e]]].
            exists (S B), e. split.
            - simpl. rewrite Hfe. simpl. rewrite Hnr_f. simpl. rewrite Hwb. simpl. rewrite Hwp. exact HB.
            - exact Hdisj_e. }
          { destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) as [i|] eqn:Hbp; simpl in Hres.
            { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc; simpl in Hres.
              { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                { assert (Hnotwire : is_wire_conn A cc = false).
                  { destruct (is_wire_conn A cc) eqn:Hwic; [|reflexivity].
                    exfalso. rewrite (is_wire_conn_no_handoff A cc Hwic) in Hho. discriminate Hho. }
                  assert (Hwb2 : is_wire_bound_pos A Ar c d r2 f = false).
                  { rewrite (is_wire_bound_pos_of_conn A Ar c d r2 i f Hbp cc Hcc). exact Hnotwire. }
                  assert (Hwb1 : is_wire_bound_pos A Ar a b r1 f = false).
                  { destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb1; [|reflexivity].
                    exfalso.
                    destruct (is_wire_bound_pos_ab f Hwb1) as [Hfa|Hfb].
                    - destruct (r2bound_cd_port f Hb) as [Hfc|Hfd].
                      + apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc.
                      + apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd.
                    - destruct (r2bound_cd_port f Hb) as [Hfc|Hfd].
                      + apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc.
                      + apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. }
                  injection Hres as Hq.
                  exists 1, f. split.
                  - simpl. rewrite Hfe. simpl. rewrite Hwb1. simpl. rewrite Hwb2. reflexivity.
                  - right. exists pr, i, cc. split. { symmetry. exact Hq. }
                    split. { exact Hb. } split. { exact Hwp. } split. { exact Hbp. }
                    split. { exact Hcc. } exact Hho. }
                { discriminate Hres. } }
              { discriminate Hres. } }
            { discriminate Hres. } } }
        { injection Hres as Hq. subst q.
          exists 1, f. split.
          - simpl. rewrite Hfe. simpl.
            destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb.
            { exfalso. apply (wire_bound_implies_bound A Ar c d r2 f) in Hwb. rewrite Hb in Hwb. discriminate Hwb. }
            simpl. rewrite Hnr. reflexivity.
          - left. split. { reflexivity. } exact Hb. } }
      { unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. rewrite Hfe in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* Mirror of [scN2_res_eq_N_resolve_of_non_r2]: the [sc_N1]
     resolution of an [r2]-wire-bound port whose [N] resolution
     terminates at a non-[r1]-wire-bound port is that port. *)
  Local Lemma scN1_res_eq_N_resolve_of_non_r1 (p q : port_ref)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (HresN : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 p = Some q)
    (Hnr : is_wire_bound_pos A Ar a b r1 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some q.
  Proof.
    destruct (comb_resolve_of_N_resolve_non_r1 sc_bb2 p q HresN Hnr Hnoho) as [B HB].
    destruct (comb_filter_r2_term B p q HB) as [Hnil|Hex].
    { exfalso. destruct B as [|B']. { simpl in HB. discriminate HB. }
      destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
    destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe]]]]]]].
    assert (Hh_p : h = p).
    { destruct B as [|B']. { simpl in HB. discriminate HB. }
      destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
      rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
    subst h.
    assert (Hnb1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q = false).
    { exact (proj1 (comb_terminal_unbound_of_noho B p q HB Hnoho)). }
    assert (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q = false).
    { exact (proj2 (comb_terminal_unbound_of_noho B p q HB Hnoho)). }
    assert (Hrw : rw1e q = q). { exact (rw1e_id_of_not_bound q Hnb1). }
    rewrite Hrw in Hfe.
    assert (Hlen : length (p :: tl) <= sc_bb2).
    { unfold sc_bb2. exact (t_chain_terminating_len_bound A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) (proj1 Hap_cd) Hc2 p (p :: tl) last Htc Hlast Hstep Hp). }
    exact (t_chain_terminating_resolves_ho A Ar sc_N1 c d r2 sc_bb2 p last (p :: tl) q Htc Hlast Hstep Hfe Hnb2 Hlen).
  Qed.

  Local Lemma bridge_r1_nc (cc : connection A) (lN : port_ref * port_ref)
    (Hcc : In cc (ru_conn r2))
    (HwN : wire_link A Ar N c d r2 cc = Some lN)
    (Hnc : is_crossing_r2_conn cc = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    wire_link A Ar sc_N1 c d r2 cc = Some lN.
  Proof.
    destruct (wire_link_Some_char A Ar N c d r2 cc lN HwN) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hl]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hwb_i : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
        (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hcc i j Hwp Hi_lt)). }
    assert (Hwb_j : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
        (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hcc i j Hwp Hi_lt))). }
    unfold is_crossing_r2_conn in Hnc. rewrite HwN in Hnc. simpl in Hnc.
    apply orb_false_iff in Hnc. destruct Hnc as [_ Hinc].
    unfold link_incident_wire_bound in Hinc. rewrite Hl in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qi qj); simpl in Hinc; apply orb_false_iff in Hinc.
    - destruct Hinc as [Hnr_i Hnr_j].
      assert (Hres_sc_i : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = Some qi).
      { exact (scN1_res_eq_N_resolve_of_non_r1 _ qi Hwb_i Hres_i Hnr_i Hnoho). }
      assert (Hres_sc_j : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = Some qj).
      { exact (scN1_res_eq_N_resolve_of_non_r1 _ qj Hwb_j Hres_j Hnr_j Hnoho). }
      unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j. rewrite <- Hl. reflexivity.
    - destruct Hinc as [Hnr_i Hnr_j].
      assert (Hres_sc_i : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = Some qi).
      { exact (scN1_res_eq_N_resolve_of_non_r1 _ qi Hwb_i Hres_i Hnr_j Hnoho). }
      assert (Hres_sc_j : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = Some qj).
      { exact (scN1_res_eq_N_resolve_of_non_r1 _ qj Hwb_j Hres_j Hnr_i Hnoho). }
      unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j. rewrite <- Hl. reflexivity.
  Qed.

  (* A link endpoint in [N] is a valid port of its agent. *)
  Local Lemma link_end_arity (l : port_ref * port_ref) (Hln : In l (nt_links N))
    (e : port_ref) (Hend : link_end l e) :
    has_agent A N (fst e) /\
    (forall lab : A, agent_label A N (fst e) = Some lab -> snd e <= Ar lab).
  Proof.
    destruct l as [[lx lu] [ly lv]]. simpl in Hend.
    destruct (wf_links Hwf lx ly lu lv Hln) as [Hagx [Hagy Hle]].
    destruct Hend as [Heq|Heq]; subst e.
    - split. { exact Hagx. }
      intros lab Hlab. destruct (agent_label A N ly) eqn:Ely.
      + destruct (Hle lab a0 Hlab eq_refl) as [H1 _]. exact H1.
      + exfalso. apply Hagy. exact Ely.
    - split. { exact Hagy. }
      intros lab Hlab. destruct (agent_label A N lx) eqn:Elx.
      + destruct (Hle a0 lab eq_refl Hlab) as [_ H2]. exact H2.
      + exfalso. apply Hagx. exact Elx.
  Qed.

  (* Comb-terminal exclusion of [a] and [b] from [is_bound_port] alone:
     the [a]/[b] cases of [comb_terminal_not_abcd] (the [c]/[d] cases
     need the [r2]-boundness hypothesis, which a hand-off terminal
     may fail). *)
  Local Lemma comb_terminal_not_ab (B : nat) (p e : port_ref)
      (Hcomb : comb_resolve B p = Some e)
      (Hwb : is_wire_bound_pos A Ar a b r1 p = true \/ is_wire_bound_pos A Ar c d r2 p = true)
      (Hnb1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false) :
    fst e <> a /\ fst e <> b /\ has_agent A N (fst e).
  Proof.
    destruct (comb_walk_reaches_last B p e Hcomb) as [bl [pre [Hwalk [Hfe [He1 He2]]]]].
    assert (Hbl_in : In bl (comb_walk B p)).
    { rewrite Hwalk. apply in_or_app. right. simpl. left. reflexivity. }
    assert (Hbl_wb : is_wire_bound_pos A Ar a b r1 bl = true \/ is_wire_bound_pos A Ar c d r2 bl = true).
    { exact (comb_walk_wb_ports B p Hwb bl Hbl_in). }
    assert (Hport0_r1 : forall x : nat, is_wire_bound_pos A Ar a b r1 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x a); destruct (Nat.eqb x b); reflexivity. }
    assert (Hport0_r2 : forall x : nat, is_wire_bound_pos A Ar c d r2 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x c); destruct (Nat.eqb x d); reflexivity. }
    assert (Hhl : has_link A N bl e).
    { exact (has_link_of_far_Some bl e Hfe). }
    assert (Hq_ar : forall lab : A, agent_label A N (fst e) = Some lab -> snd e <= Ar lab).
    { destruct (far_endpoint_in_Some A (nt_links N) bl e Hfe) as [l [Hln [Hend_bl Hend_e]]].
      exact (proj2 (link_end_arity l Hln e Hend_e)). }
    assert (Hage : has_agent A N (fst e)).
    { destruct (far_endpoint_in_Some A (nt_links N) bl e Hfe) as [l [Hln [Hend_bl Hend_e]]].
      exact (proj1 (link_end_arity l Hln e Hend_e)). }
    split; [|split].
    - intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (b, 0) = bl).
        { exact (link_unique A Ar N Hwf (a, 0) (b, 0) bl Hlink_ab
                   (proj2 (has_link_sym A N (a, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 b) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 b) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (a, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          rewrite (proj2 (Nat.eqb_eq a a) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (fst (ru_lhs r1))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol1). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb1. discriminate Hnb1.
    - intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (a, 0) = bl).
        { exact (link_unique A Ar N Hwf (b, 0) (a, 0) bl
                   (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab)
                   (proj2 (has_link_sym A N (b, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 a) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 a) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (b, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          assert (Hba : (b =? a) = false).
          { apply (proj2 (Nat.eqb_neq b a)). apply not_eq_sym. exact (proj1 Hap_ab). }
          rewrite Hba.
          rewrite (proj2 (Nat.eqb_eq b b) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (snd (ru_lhs r1))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol2). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb1. discriminate Hnb1.
    - exact Hage.
  Qed.

  (* Mirror of [comb_terminal_not_ab] for [c] and [d]. *)
  Local Lemma comb_terminal_not_cd (B : nat) (p e : port_ref)
      (Hcomb : comb_resolve B p = Some e)
      (Hwb : is_wire_bound_pos A Ar a b r1 p = true \/ is_wire_bound_pos A Ar c d r2 p = true)
      (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false) :
    fst e <> c /\ fst e <> d /\ has_agent A N (fst e).
  Proof.
    destruct (comb_walk_reaches_last B p e Hcomb) as [bl [pre [Hwalk [Hfe [He1 He2]]]]].
    assert (Hbl_in : In bl (comb_walk B p)).
    { rewrite Hwalk. apply in_or_app. right. simpl. left. reflexivity. }
    assert (Hbl_wb : is_wire_bound_pos A Ar a b r1 bl = true \/ is_wire_bound_pos A Ar c d r2 bl = true).
    { exact (comb_walk_wb_ports B p Hwb bl Hbl_in). }
    assert (Hport0_r1 : forall x : nat, is_wire_bound_pos A Ar a b r1 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x a); destruct (Nat.eqb x b); reflexivity. }
    assert (Hport0_r2 : forall x : nat, is_wire_bound_pos A Ar c d r2 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x c); destruct (Nat.eqb x d); reflexivity. }
    assert (Hhl : has_link A N bl e).
    { exact (has_link_of_far_Some bl e Hfe). }
    assert (Hq_ar : forall lab : A, agent_label A N (fst e) = Some lab -> snd e <= Ar lab).
    { destruct (far_endpoint_in_Some A (nt_links N) bl e Hfe) as [l [Hln [Hend_bl Hend_e]]].
      exact (proj2 (link_end_arity l Hln e Hend_e)). }
    assert (Hage : has_agent A N (fst e)).
    { destruct (far_endpoint_in_Some A (nt_links N) bl e Hfe) as [l [Hln [Hend_bl Hend_e]]].
      exact (proj1 (link_end_arity l Hln e Hend_e)). }
    split; [|split].
    - intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (d, 0) = bl).
        { exact (link_unique A Ar N Hwf (c, 0) (d, 0) bl Hlink_cd
                   (proj2 (has_link_sym A N (c, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 d) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 d) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (c, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          rewrite (proj2 (Nat.eqb_eq c c) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (fst (ru_lhs r2))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol3). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb2. discriminate Hnb2.
    - intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (c, 0) = bl).
        { exact (link_unique A Ar N Hwf (d, 0) (c, 0) bl
                   (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd)
                   (proj2 (has_link_sym A N (d, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 c) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 c) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (d, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          assert (Hdc : (d =? c) = false).
          { apply (proj2 (Nat.eqb_neq d c)). apply not_eq_sym. exact (proj1 Hap_cd). }
          rewrite Hdc.
          rewrite (proj2 (Nat.eqb_eq d d) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (snd (ru_lhs r2))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol4). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb2. discriminate Hnb2.
    - exact Hage.
  Qed.

  (* Comb-terminal form of [bridge_ep_r1], without [HabM1]: a comb
     terminal with [r2]-unboundness has [r1]-wire-unboundness, [c]/[d]
     exclusion, and [a]/[b] arity, which discharge the [a]/[b] cases
     that [bridge_ep_r1] needed [HabM1] for. *)
  Local Lemma bridge_ep_r1_comb (B : nat) (p e : port_ref)
      (Hcomb : comb_resolve B p = Some e)
      (Hp : is_wire_bound_pos A Ar c d r2 p = true)
      (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false) :
    (comm_map sc_M sc_M1 sc_M2 (fst (rw1e e)), snd (rw1e e)) = rw1'e e.
  Proof.
    destruct (comb_walk_reaches_last B p e Hcomb) as [bl [pre [Hwalk [Hfe [He1 He2]]]]].
    assert (Hbl_in : In bl (comb_walk B p)).
    { rewrite Hwalk. apply in_or_app. right. simpl. left. reflexivity. }
    assert (Hbl_wb : is_wire_bound_pos A Ar a b r1 bl = true \/ is_wire_bound_pos A Ar c d r2 bl = true).
    { exact (comb_walk_wb_ports B p (or_intror Hp) bl Hbl_in). }
    assert (Hport0_r1 : forall x : nat, is_wire_bound_pos A Ar a b r1 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x a); destruct (Nat.eqb x b); reflexivity. }
    assert (Hport0_r2 : forall x : nat, is_wire_bound_pos A Ar c d r2 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x c); destruct (Nat.eqb x d); reflexivity. }
    assert (Hhl : has_link A N bl e).
    { exact (has_link_of_far_Some bl e Hfe). }
    assert (Hq_ar : forall lab : A, agent_label A N (fst e) = Some lab -> snd e <= Ar lab).
    { destruct (far_endpoint_in_Some A (nt_links N) bl e Hfe) as [l [Hln [Hend_bl Hend_e]]].
      exact (proj2 (link_end_arity l Hln e Hend_e)). }
    destruct (comb_terminal_not_cd B p e Hcomb (or_intror Hp) Hnb2) as [Hec [Hed He]].
    destruct e as [x p0]. simpl in He, Hec, Hed, Hq_ar, He1.
    unfold rw1e, rw1'e, rewire_endpoint.
    destruct (Nat.eqb x a) eqn:Hxa.
    - apply (proj1 (Nat.eqb_eq x a)) in Hxa. subst x.
      destruct (Nat.leb 1 p0 && Nat.leb p0 (Ar (fst (ru_lhs r1)))) eqn:Hr.
      + unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r1) (p0 - 1)) as [hc|] eqn:Hcb.
        * destruct (handoff_port A hc) as [pr|] eqn:Hhp.
          -- destruct pr as [ia pa]. unfold freshen_pr.
             change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A N ia), pa)
                    = (fresh_id A sc_N2 ia, pa)).
             f_equal.
             exact (cm_fresh1 ia (handoff_in_rhs (p0 - 1) hc Hcb (ia, pa) Hhp)).
          -- exfalso.
             assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (a, p0) = Some (p0 - 1)).
             { unfold bound_pos_of. rewrite (proj2 (Nat.eqb_eq a a) eq_refl). rewrite Hr. reflexivity. }
             destruct (find_some _ _ Hcb) as [_ Hcont].
             assert (Hwire : is_wire_conn A hc = true).
             { exact (handoff_port_None_wire A hc (p0 - 1) Hcont Hhp). }
             rewrite (is_wire_bound_pos_of_conn A Ar a b r1 (p0 - 1) (a, p0) Hbp hc Hcb) in He1.
             rewrite Hwire in He1. discriminate He1.
        * exfalso.
          apply andb_true_iff in Hr. destruct Hr as [Hlo Hhi].
          apply (proj1 (Nat.leb_le 1 p0)) in Hlo.
          apply (proj1 (Nat.leb_le p0 (Ar (fst (ru_lhs r1))))) in Hhi.
          destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 (p0 - 1)) as [cc' [Hcc' _]].
          { lia. }
          rewrite Hcc' in Hcb. discriminate Hcb.
      + destruct p0 as [|p0'].
        * exfalso. assert (Heq : (b, 0) = bl).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) bl Hlink_ab
                     (proj2 (has_link_sym A N (a, 0) bl) Hhl)). }
          subst bl. destruct Hbl_wb as [Hw|Hw].
          -- rewrite (Hport0_r1 b) in Hw. discriminate Hw.
          -- rewrite (Hport0_r2 b) in Hw. discriminate Hw.
        * exfalso. assert (Hle : S p0' <= Ar (fst (ru_lhs r1))).
          { exact (Hq_ar _ Hol1). }
          destruct (Nat.leb (S p0') (Ar (fst (ru_lhs r1)))) eqn:Hleb.
          -- simpl in Hr. discriminate Hr.
          -- apply Nat.leb_gt in Hleb. lia.
    - destruct (Nat.eqb x b) eqn:Hxb.
      + apply (proj1 (Nat.eqb_eq x b)) in Hxb. subst x.
        destruct (Nat.leb 1 p0 && Nat.leb p0 (Ar (snd (ru_lhs r1)))) eqn:Hr.
        * unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r1) (Ar (fst (ru_lhs r1)) + (p0 - 1))) as [hc|] eqn:Hcb.
          -- destruct (handoff_port A hc) as [pr|] eqn:Hhp.
             ++ destruct pr as [ia pa]. unfold freshen_pr.
                change ((comm_map sc_M sc_M1 sc_M2 (fresh_id A N ia), pa)
                       = (fresh_id A sc_N2 ia, pa)).
                f_equal.
                exact (cm_fresh1 ia (handoff_in_rhs (Ar (fst (ru_lhs r1)) + (p0 - 1)) hc Hcb (ia, pa) Hhp)).
             ++ exfalso.
                assert (Hba : (b =? a) = false).
                { apply (proj2 (Nat.eqb_neq b a)). apply not_eq_sym. exact Hab. }
                assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (b, p0) = Some (Ar (fst (ru_lhs r1)) + (p0 - 1))).
                { unfold bound_pos_of. rewrite Hba.
                  rewrite (proj2 (Nat.eqb_eq b b) eq_refl). rewrite Hr. reflexivity. }
                destruct (find_some _ _ Hcb) as [_ Hcont].
                assert (Hwire : is_wire_conn A hc = true).
                { exact (handoff_port_None_wire A hc (Ar (fst (ru_lhs r1)) + (p0 - 1)) Hcont Hhp). }
                rewrite (is_wire_bound_pos_of_conn A Ar a b r1 (Ar (fst (ru_lhs r1)) + (p0 - 1)) (b, p0) Hbp hc Hcb) in He1.
                rewrite Hwire in He1. discriminate He1.
          -- exfalso.
             apply andb_true_iff in Hr. destruct Hr as [Hlo Hhi].
             apply (proj1 (Nat.leb_le 1 p0)) in Hlo.
             apply (proj1 (Nat.leb_le p0 (Ar (snd (ru_lhs r1))))) in Hhi.
             destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 (Ar (fst (ru_lhs r1)) + (p0 - 1))) as [cc' [Hcc' _]].
             { lia. }
             rewrite Hcc' in Hcb. discriminate Hcb.
        * destruct p0 as [|p0'].
          -- exfalso. assert (Heq : (a, 0) = bl).
             { exact (link_unique A Ar N Hwf (b, 0) (a, 0) bl
                        (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab)
                        (proj2 (has_link_sym A N (b, 0) bl) Hhl)). }
             subst bl. destruct Hbl_wb as [Hw|Hw].
             ++ rewrite (Hport0_r1 a) in Hw. discriminate Hw.
             ++ rewrite (Hport0_r2 a) in Hw. discriminate Hw.
          -- exfalso. assert (Hle : S p0' <= Ar (snd (ru_lhs r1))).
             { exact (Hq_ar _ Hol2). }
             destruct (Nat.leb (S p0') (Ar (snd (ru_lhs r1)))) eqn:Hleb.
             ++ simpl in Hr. discriminate Hr.
             ++ apply Nat.leb_gt in Hleb. lia.
      + assert (Hxan : x <> a).
        { intro Heq. apply (proj2 (Nat.eqb_eq x a)) in Heq.
          rewrite Hxa in Heq. discriminate Heq. }
        assert (Hxbn : x <> b).
        { intro Heq. apply (proj2 (Nat.eqb_eq x b)) in Heq.
          rewrite Hxb in Heq. discriminate Heq. }
        simpl.
        change ((comm_map sc_M sc_M1 sc_M2 x, p0) = (x, p0)).
        f_equal.
        exact (cm_fixes_agent x He Hxan Hxbn Hec Hed).
  Qed.

  (* Per-endpoint form of [bridge_r2_nc_ho]: the [sc_N2] resolution of
     an [r1]-wire-bound port is the [canon_rename] of the [r2]-rewired
     [N] terminal. *)
  Local Lemma bridge_r2_ep_ho (p q : port_ref)
      (Hp : is_wire_bound_pos A Ar a b r1 p = true)
      (Hres : resolve_wire_endpoint_ho A Ar N a b r1
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) p = Some q)
      (Hnr : is_wire_bound_pos A Ar c d r2 q = false) :
    resolve_wire_endpoint_ho A Ar sc_N2 a b r1
      (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) p =
    Some (comm_map sc_M sc_M1 sc_M2 (fst (rw2e q)), snd (rw2e q)).
  Proof.
    destruct (comb_of_N_resolve_non_r2_ho _ p q Hres Hnr) as [B [e [Hcomb Hdisj_e]]].
    destruct (scN2_res_of_comb_ho_strong p e B Hp Hcomb) as [[Hnb_sc Hsc] | Hhand_sc].
    - destruct Hdisj_e as [[Hqe Hnb_e] | Hhand].
      + subst q.
        destruct (comb_terminal_not_ab B p e Hcomb (or_introl Hp) Hnb_sc) as [Hea [Heb He]].
        rewrite (bridge_ep e He Hea Heb). exact Hsc.
      + exfalso. destruct Hhand as [pr Hrest]. destruct Hrest as [i Hrest].
        destruct Hrest as [cc Hrest]. destruct Hrest as [Hq_fresh Hrest].
        destruct Hrest as [He_bound Hrest].
        rewrite He_bound in Hnb_sc. discriminate Hnb_sc.
    - destruct Hhand_sc as [pr_sc Hrest]. destruct Hrest as [i_sc Hrest].
      destruct Hrest as [cc_sc Hrest]. destruct Hrest as [He_bound_sc Hrest].
      destruct Hrest as [Hwp_sc Hrest]. destruct Hrest as [Hbp_sc Hrest].
      destruct Hrest as [Hcc_sc Hrest]. destruct Hrest as [Hccin_sc Hrest].
      destruct Hrest as [Hho_sc Hsc].
      destruct Hdisj_e as [[Hqe Hnb_e] | Hhand].
      + exfalso. rewrite He_bound_sc in Hnb_e. discriminate Hnb_e.
      + destruct Hhand as [pr Hrest]. destruct Hrest as [i Hrest].
        destruct Hrest as [cc Hrest]. destruct Hrest as [Hq_fresh Hrest].
        destruct Hrest as [He_bound Hrest]. destruct Hrest as [Hwp_e Hrest].
        destruct Hrest as [Hbp_e Hrest]. destruct Hrest as [Hcc_e Hho_e].
        assert (Hi_eq : i = i_sc). { congruence. } subst i_sc.
        assert (Hcc_eq : cc = cc_sc). { congruence. } subst cc_sc.
        assert (Hpr_eq : pr = pr_sc). { congruence. } subst pr_sc.
        rewrite Hq_fresh. destruct pr as [ia pa].
        assert (Hrw : rw2e (freshen_pr A N (ia, pa)) = freshen_pr A N (ia, pa)).
        { unfold freshen_pr. simpl.
          apply rewire_endpoint_fixed_net.
          - pose proof (fresh_id_gt_scM ia) as Hgt.
            pose proof (abcd_le_scM c Hc) as Hc_le. lia.
          - pose proof (fresh_id_gt_scM ia) as Hgt.
            pose proof (abcd_le_scM d Hd) as Hd_le. lia. }
        rewrite Hrw. unfold freshen_pr in Hsc |- *. simpl.
        rewrite (cm_fresh1 ia (handoff_in_rhs i cc Hcc_e (ia, pa) Hho_e)).
        exact Hsc.
  Qed.

  (* HO non-crossing bridge: a non-crossing [r1] connection
     materializes in [sc_N2] the [canon_rename] of its [r2]-rewired
     [N] link. *)
  Local Lemma bridge_r2_nc_ho (cc : connection A) (lN : port_ref * port_ref)
    (Hcc : In cc (ru_conn r1))
    (HwN : wire_link A Ar N a b r1 cc = Some lN)
    (Hnc : is_crossing_r1_conn cc = false) :
    wire_link A Ar sc_N2 a b r1 cc = Some (canon_rename (crw2 lN)).
  Proof.
    destruct (wire_link_Some_char A Ar N a b r1 cc lN HwN) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hl]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hwb_i : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
        (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hcc i j Hwp Hi_lt)). }
    assert (Hwb_j : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
        (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc Hcc i j Hwp Hi_lt))). }
    unfold is_crossing_r1_conn in Hnc. rewrite HwN in Hnc. simpl in Hnc.
    apply orb_false_iff in Hnc. destruct Hnc as [_ Hinc].
    unfold link_incident_wire_bound in Hinc. rewrite Hl in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qi qj); simpl in Hinc; apply orb_false_iff in Hinc.
    - destruct Hinc as [Hnr_i Hnr_j].
      assert (Hres_sc_i : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = Some (comm_map sc_M sc_M1 sc_M2 (fst (rw2e qi)), snd (rw2e qi))).
      { exact (bridge_r2_ep_ho _ qi Hwb_i Hres_i Hnr_i). }
      assert (Hres_sc_j : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = Some (comm_map sc_M sc_M1 sc_M2 (fst (rw2e qj)), snd (rw2e qj))).
      { exact (bridge_r2_ep_ho _ qj Hwb_j Hres_j Hnr_j). }
      assert (Hcrw : crw2 (mk_link qi qj) = mk_link (rw2e qi) (rw2e qj)).
      { destruct (PortRefOrder.leb qi qj) eqn:Hleb.
        - assert (Hml : mk_link qi qj = (qi, qj)). { unfold mk_link. rewrite Hleb. reflexivity. }
          rewrite Hml. unfold crw2, rw2, rewire_link, rw2e. simpl. reflexivity.
        - assert (Hml : mk_link qi qj = (qj, qi)). { unfold mk_link. rewrite Hleb. reflexivity. }
          rewrite Hml. unfold crw2, rw2, rewire_link, rw2e. simpl. apply mk_link_comm. }
      unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j.
      rewrite Hl, Hcrw. rewrite (canon_rename_mk_link (rw2e qi) (rw2e qj)). reflexivity.
    - destruct Hinc as [Hnr_i Hnr_j].
      assert (Hres_sc_i : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = Some (comm_map sc_M sc_M1 sc_M2 (fst (rw2e qi)), snd (rw2e qi))).
      { exact (bridge_r2_ep_ho _ qi Hwb_i Hres_i Hnr_j). }
      assert (Hres_sc_j : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = Some (comm_map sc_M sc_M1 sc_M2 (fst (rw2e qj)), snd (rw2e qj))).
      { exact (bridge_r2_ep_ho _ qj Hwb_j Hres_j Hnr_i). }
      assert (Hcrw : crw2 (mk_link qi qj) = mk_link (rw2e qi) (rw2e qj)).
      { destruct (PortRefOrder.leb qi qj) eqn:Hleb.
        - assert (Hml : mk_link qi qj = (qi, qj)). { unfold mk_link. rewrite Hleb. reflexivity. }
          rewrite Hml. unfold crw2, rw2, rewire_link, rw2e. simpl. reflexivity.
        - assert (Hml : mk_link qi qj = (qj, qi)). { unfold mk_link. rewrite Hleb. reflexivity. }
          rewrite Hml. unfold crw2, rw2, rewire_link, rw2e. simpl. apply mk_link_comm. }
      unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j.
      rewrite Hl, Hcrw. rewrite (canon_rename_mk_link (rw2e qi) (rw2e qj)). reflexivity.
  Qed.

  (* Under [Hnoho], a bound port of [r1] (resp. [r2]) is wire-bound. *)
  Local Lemma bound_implies_wire_bound_of_noho_r1 (e : port_ref)
    (Hbnd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    is_wire_bound_pos A Ar a b r1 e = true.
  Proof.
    unfold is_bound_port in Hbnd.
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|] eqn:Hbp; [|discriminate Hbnd].
    destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
    - unfold is_wire_bound_pos. rewrite Hbp, Hcc.
      destruct (handoff_port A cc) as [pr|] eqn:Hho.
      + exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
        rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho.
      + destruct (find_some _ _ Hcc) as [_ Hcont].
        exact (handoff_port_None_wire A cc i Hcont Hho).
    - exfalso.
      destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 i
                  (bound_pos_of_Some_range (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i Hbp))
        as [cc' [Hcc' _]]. rewrite Hcc' in Hcc. discriminate Hcc.
  Qed.

  Local Lemma bound_implies_wire_bound_of_noho_r2 (e : port_ref)
    (Hbnd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    is_wire_bound_pos A Ar c d r2 e = true.
  Proof.
    unfold is_bound_port in Hbnd.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i|] eqn:Hbp; [|discriminate Hbnd].
    destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc.
    - unfold is_wire_bound_pos. rewrite Hbp, Hcc.
      destruct (handoff_port A cc) as [pr|] eqn:Hho.
      + exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
        rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho.
      + destruct (find_some _ _ Hcc) as [_ Hcont].
        exact (handoff_port_None_wire A cc i Hcont Hho).
    - exfalso.
      destruct (conn_of_bound_Some A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 i
                  (bound_pos_of_Some_range (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i Hbp))
        as [cc' [Hcc' _]]. rewrite Hcc' in Hcc. discriminate Hcc.
  Qed.

  (* An [N] resolution terminal that is not [r2]-wire-bound has agent
     id outside {[a;b;c;d]}: a main port would force the chain's last
     port to be the other main port (link uniqueness), contradicting
     its wire-boundness (port 0 is never bound); a port in the LHS
     arity range would be bound, hence wire-bound under [Hnoho]; a
     hand-off terminal is a fresh id, above every agent id of [N]. *)
  Local Lemma resolve_ho_terminal_not_abcd (p q : port_ref)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p = Some q)
    (Hnr : is_wire_bound_pos A Ar c d r2 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    fst q <> a /\ fst q <> b /\ fst q <> c /\ fst q <> d.
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1 sc_bb1 p q Hres) as [tl [last [Htc [Hlast Hfe_or]]]].
    assert (Hlast_wb : is_wire_bound_pos A Ar a b r1 last = true).
    { exact (t_chain_elems_wire_bound A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) Hab Hc1 p (p :: tl) Htc Hp last (t_last_In (p :: tl) last Hlast)). }
    assert (Hlast_bound : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b last = true).
    { exact (wire_bound_implies_bound A Ar a b r1 last Hlast_wb). }
    destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
    - assert (Hhl : has_link A N last q). { exact (has_link_of_far_Some last q Hfe). }
      assert (Hlink : exists l, In l (nt_links N) /\ link_end l last /\ link_end l q).
      { destruct (far_endpoint_in_Some A (nt_links N) last q Hfe) as [l [Hln [Hend1 Hend2]]].
        exists l. split. { exact Hln. } split. { exact Hend1. } { exact Hend2. } }
      destruct Hlink as [l [Hln [Hend_last Hend_q]]].
      assert (Hq_ar : forall lab : A, agent_label A N (fst q) = Some lab -> snd q <= Ar lab).
      { exact (proj2 (link_end_arity l Hln q Hend_q)). }
      assert (Hlast_ne_main : forall x : nat, last = (x, 0) -> is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, 0) = false -> False).
      { intros x Heq Hb0. rewrite Heq in Hlast_bound. rewrite Hb0 in Hlast_bound. discriminate Hlast_bound. }
      assert (Hbound_port0 : forall x : nat, is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (x, 0) = false).
      { intros x. unfold is_bound_port, bound_pos_of. simpl.
        destruct (Nat.eqb x a) eqn:E1; [reflexivity | destruct (Nat.eqb x b) eqn:E2; reflexivity]. }
      split; [|split; [|split]].
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (b, 0) = last).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) last Hlink_ab (proj2 (has_link_sym A N (a, 0) last) Hhl)). }
          symmetry in Heq. apply (Hlast_ne_main b Heq). apply Hbound_port0.
        * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (a, S qp') = true).
          { unfold is_bound_port. unfold bound_pos_of.
            rewrite (proj2 (Nat.eqb_eq a a) eq_refl).
            assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (fst (ru_lhs r1))) = true).
            { apply andb_true_iff. split. { simpl. reflexivity. }
              { apply Nat.leb_le. exact (Hq_ar _ Hol1). } }
            rewrite Hle. reflexivity. }
          rewrite Hpb in Hnb. discriminate Hnb.
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (a, 0) = last).
          { exact (link_unique A Ar N Hwf (b, 0) (a, 0) last (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab) (proj2 (has_link_sym A N (b, 0) last) Hhl)). }
          symmetry in Heq. apply (Hlast_ne_main a Heq). apply Hbound_port0.
        * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (b, S qp') = true).
          { unfold is_bound_port. unfold bound_pos_of.
            assert (Hba : (b =? a) = false).
            { apply (proj2 (Nat.eqb_neq b a)). apply not_eq_sym. exact (proj1 Hap_ab). }
            rewrite Hba.
            rewrite (proj2 (Nat.eqb_eq b b) eq_refl).
            assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (snd (ru_lhs r1))) = true).
            { apply andb_true_iff. split. { simpl. reflexivity. }
              { apply Nat.leb_le. exact (Hq_ar _ Hol2). } }
            rewrite Hle. reflexivity. }
          rewrite Hpb in Hnb. discriminate Hnb.
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (d, 0) = last).
          { exact (link_unique A Ar N Hwf (c, 0) (d, 0) last Hlink_cd (proj2 (has_link_sym A N (c, 0) last) Hhl)). }
          symmetry in Heq. destruct last as [lx lp]. simpl in Heq. injection Heq as Hlxp Hlpp. subst lx. subst lp.
          unfold is_bound_port in Hlast_bound. unfold bound_pos_of in Hlast_bound. simpl in Hlast_bound.
          destruct (Nat.eqb d a) eqn:Eda; [|destruct (Nat.eqb d b) eqn:Edb; [discriminate Hlast_bound | discriminate Hlast_bound]].
          apply (proj1 (Nat.eqb_eq d a)) in Eda. apply (proj1 (proj2 Hdisj)). symmetry. exact Eda.
        * exfalso. assert (Hwb : is_wire_bound_pos A Ar c d r2 (c, S qp') = true).
          { assert (Hbc : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (c, S qp') = true).
            { unfold is_bound_port. unfold bound_pos_of.
              rewrite (proj2 (Nat.eqb_eq c c) eq_refl).
              assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (fst (ru_lhs r2))) = true).
              { apply andb_true_iff. split. { simpl. reflexivity. }
                { apply Nat.leb_le. exact (Hq_ar _ Hol3). } }
              rewrite Hle. reflexivity. }
            exact (bound_implies_wire_bound_of_noho_r2 _ Hbc Hnoho). }
          rewrite Hwb in Hnr. discriminate Hnr.
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (c, 0) = last).
          { exact (link_unique A Ar N Hwf (d, 0) (c, 0) last (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd) (proj2 (has_link_sym A N (d, 0) last) Hhl)). }
          symmetry in Heq. destruct last as [lx lp]. simpl in Heq. injection Heq as Hlxp Hlpp. subst lx. subst lp.
          unfold is_bound_port in Hlast_bound. unfold bound_pos_of in Hlast_bound. simpl in Hlast_bound.
          destruct (Nat.eqb c a) eqn:Eca; [|destruct (Nat.eqb c b) eqn:Ecb; [discriminate Hlast_bound | discriminate Hlast_bound]].
          apply (proj1 (Nat.eqb_eq c a)) in Eca. apply (proj1 Hdisj). symmetry. exact Eca.
        * exfalso. assert (Hwb : is_wire_bound_pos A Ar c d r2 (d, S qp') = true).
          { assert (Hbc : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (d, S qp') = true).
            { unfold is_bound_port. unfold bound_pos_of.
              assert (Hdc : (d =? c) = false).
              { apply (proj2 (Nat.eqb_neq d c)). apply not_eq_sym. exact (proj1 Hap_cd). }
              rewrite Hdc.
              rewrite (proj2 (Nat.eqb_eq d d) eq_refl).
              assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (snd (ru_lhs r2))) = true).
              { apply andb_true_iff. split. { simpl. reflexivity. }
                { apply Nat.leb_le. exact (Hq_ar _ Hol4). } }
              rewrite Hle. reflexivity. }
            exact (bound_implies_wire_bound_of_noho_r2 _ Hbc Hnoho). }
          rewrite Hwb in Hnr. discriminate Hnr.
    - destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
      rewrite Hqe. unfold freshen_pr. simpl.
      pose proof (fresh_id_above_all A N (fst ph) a Ha) as Hgt_a.
      pose proof (fresh_id_above_all A N (fst ph) b Hb) as Hgt_b.
      pose proof (fresh_id_above_all A N (fst ph) c Hc) as Hgt_c.
      pose proof (fresh_id_above_all A N (fst ph) d Hd) as Hgt_d.
      split; [|split; [|split]]; lia.
  Qed.

  Local Lemma comb_terminal_not_abcd (B : nat) (p e : port_ref)
      (Hcomb : comb_resolve B p = Some e)
      (Hwb   : is_wire_bound_pos A Ar a b r1 p = true \/ is_wire_bound_pos A Ar c d r2 p = true)
      (Hnb1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false)
      (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false)
      (Hage : has_agent A N (fst e)) :
  fst e <> a /\ fst e <> b /\ fst e <> c /\ fst e <> d.
  Proof.
    destruct (comb_walk_reaches_last B p e Hcomb) as [bl [pre [Hwalk [Hfe [He1 He2]]]]].
    assert (Hbl_in : In bl (comb_walk B p)).
    { rewrite Hwalk. apply in_or_app. right. simpl. left. reflexivity. }
    assert (Hbl_wb : is_wire_bound_pos A Ar a b r1 bl = true \/ is_wire_bound_pos A Ar c d r2 bl = true).
    { exact (comb_walk_wb_ports B p Hwb bl Hbl_in). }
    assert (Hport0_r1 : forall x : nat, is_wire_bound_pos A Ar a b r1 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x a); destruct (Nat.eqb x b); reflexivity. }
    assert (Hport0_r2 : forall x : nat, is_wire_bound_pos A Ar c d r2 (x, 0) = false).
    { intros x. unfold is_wire_bound_pos, bound_pos_of. simpl.
      destruct (Nat.eqb x c); destruct (Nat.eqb x d); reflexivity. }
    assert (Hhl : has_link A N bl e).
    { exact (has_link_of_far_Some bl e Hfe). }
    assert (Hq_ar : forall lab : A, agent_label A N (fst e) = Some lab -> snd e <= Ar lab).
    { destruct (far_endpoint_in_Some A (nt_links N) bl e Hfe) as [l [Hln [Hend_bl Hend_e]]].
      exact (proj2 (link_end_arity l Hln e Hend_e)). }
    split; [|split; [|split]].
    + intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (b, 0) = bl).
        { exact (link_unique A Ar N Hwf (a, 0) (b, 0) bl Hlink_ab
                   (proj2 (has_link_sym A N (a, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 b) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 b) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (a, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          rewrite (proj2 (Nat.eqb_eq a a) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (fst (ru_lhs r1))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol1). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb1. discriminate Hnb1.
    + intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (a, 0) = bl).
        { exact (link_unique A Ar N Hwf (b, 0) (a, 0) bl
                   (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab)
                   (proj2 (has_link_sym A N (b, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 a) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 a) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (b, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          assert (Hba : (b =? a) = false).
          { apply (proj2 (Nat.eqb_neq b a)). apply not_eq_sym. exact (proj1 Hap_ab). }
          rewrite Hba.
          rewrite (proj2 (Nat.eqb_eq b b) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (snd (ru_lhs r1))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol2). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb1. discriminate Hnb1.
    + intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (d, 0) = bl).
        { exact (link_unique A Ar N Hwf (c, 0) (d, 0) bl Hlink_cd
                   (proj2 (has_link_sym A N (c, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 d) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 d) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (c, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          rewrite (proj2 (Nat.eqb_eq c c) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (fst (ru_lhs r2))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol3). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb2. discriminate Hnb2.
    + intro Hfq. destruct e as [ex ep]. simpl in Hfq. subst ex.
      destruct ep as [|ep'].
      * exfalso. assert (Heq : (c, 0) = bl).
        { exact (link_unique A Ar N Hwf (d, 0) (c, 0) bl
                   (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd)
                   (proj2 (has_link_sym A N (d, 0) bl) Hhl)). }
        subst bl. destruct Hbl_wb as [Hwb_bl|Hwb_bl].
        -- rewrite (Hport0_r1 c) in Hwb_bl. discriminate Hwb_bl.
        -- rewrite (Hport0_r2 c) in Hwb_bl. discriminate Hwb_bl.
      * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (d, S ep') = true).
        { unfold is_bound_port, bound_pos_of.
          assert (Hdc : (d =? c) = false).
          { apply (proj2 (Nat.eqb_neq d c)). apply not_eq_sym. exact (proj1 Hap_cd). }
          rewrite Hdc.
          rewrite (proj2 (Nat.eqb_eq d d) eq_refl).
          assert (Hle : (1 <=? S ep') && (S ep' <=? Ar (snd (ru_lhs r2))) = true).
          { apply andb_true_iff. split. { simpl. reflexivity. }
            { apply Nat.leb_le. exact (Hq_ar _ Hol4). } }
          rewrite Hle. reflexivity. }
        rewrite Hpb in Hnb2. discriminate Hnb2.
  Qed.

  (* Under [Hnoho], [rw2e] (rewiring one endpoint by [r2] on [sc_N1]) is
     the identity: [rewire_at_bound] only freshens hand-off ports. *)
  Local Lemma rw2e_id_of_noho (e : port_ref)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    rw2e e = e.
  Proof.
    unfold rw2e, rewire_endpoint. destruct e as [x p]. cbv zeta.
    destruct (Nat.eqb x c) eqn:Ec.
    - destruct p as [|p'].
      + destruct ((1 <=? 0) && (0 <=? Ar (fst (ru_lhs r2)))) eqn:Hle;
        [exfalso; simpl in Hle; discriminate Hle | reflexivity].
      + destruct ((1 <=? S p') && (S p' <=? Ar (fst (ru_lhs r2)))) eqn:Hle; [|reflexivity].
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r2) (S p' - 1)) as [cc|] eqn:Hcc; [|reflexivity].
        destruct (handoff_port A cc) as [pr|] eqn:Hho; [|reflexivity].
        exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
        rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho.
    - destruct (Nat.eqb x d) eqn:Ed.
      + destruct p as [|p'].
        * destruct ((1 <=? 0) && (0 <=? Ar (snd (ru_lhs r2)))) eqn:Hle;
          [exfalso; simpl in Hle; discriminate Hle | reflexivity].
        * destruct ((1 <=? S p') && (S p' <=? Ar (snd (ru_lhs r2)))) eqn:Hle; [|reflexivity].
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (Ar (fst (ru_lhs r2)) + (S p' - 1))) as [cc|] eqn:Hcc; [|reflexivity].
          destruct (handoff_port A cc) as [pr|] eqn:Hho; [|reflexivity].
          exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
          rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho.
      + reflexivity.
  Qed.

  (* Under [Hnoho], [rw2] is the identity on links. *)
  Local Lemma rw2_id_of_noho (l : port_ref * port_ref)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    rw2 l = l.
  Proof.
    unfold rw2, rewire_link. destruct l as [e1 e2]. simpl.
    f_equal; apply rw2e_id_of_noho; exact Hnoho.
  Qed.

  (* Under [Hnoho], [crw2] fixes canonical links. *)
  Local Lemma crw2_id_of_noho (l : port_ref * port_ref)
    (Hcan : l = mk_link (fst l) (snd l))
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    crw2 l = l.
  Proof.
    unfold crw2. rewrite (rw2_id_of_noho l Hnoho). symmetry. exact Hcan.
  Qed.

  (* An [N] resolution terminal (under [Hnoho], hence via a far endpoint)
     is an agent of [N]. *)
  Local Lemma resolve_ho_terminal_has_agent (p q : port_ref)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p = Some q)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    has_agent A N (fst q).
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1 sc_bb1 p q Hres)
      as [tl [last [Htc [Hlast Hfe_or]]]].
    destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
    - destruct (far_endpoint_in_Some A (nt_links N) last q Hfe)
        as [l [Hln [Hend1 Hend2]]].
      exact (proj1 (link_end_arity l Hln q Hend2)).
    - destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
      exfalso. rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin1) in Hho1.
      discriminate Hho1.
  Qed.

  (* Both bound positions of a wire connection are in range, by
     [conn_valid] (the bound positions permute [seq 0 (aa + ab)]). *)
  Local Lemma wire_pos_lt (cc : connection A) (Hcc : In cc (ru_conn r1))
    (i j : nat) (Hwp : wire_positions A cc = Some (i, j)) :
    i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)) /\
    j < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)).
  Proof.
    assert (Hperm : Permutation (bound_flat A (ru_conn r1))
                  (seq 0 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))))).
    { exact (proj1 Hc1). }
    destruct cc as [e1 e2].
    destruct e1 as [i0|la]; destruct e2 as [j0|lb];
      simpl in Hwp; try discriminate Hwp;
      injection Hwp as Hi Hj; subst i j.
    split.
    - assert (Hin : In i0 (seq 0 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))))).
      { apply (Permutation_in i0 Hperm).
        apply (conn_contains_bound_In_flat A (ru_conn r1) (EpBound i0, EpBound j0) i0 Hcc).
        unfold conn_contains_bound. cbv zeta.
        apply orb_true_iff. left. apply Nat.eqb_refl. }
      apply in_seq in Hin. lia.
    - assert (Hin : In j0 (seq 0 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))))).
      { apply (Permutation_in j0 Hperm).
        apply (conn_contains_bound_In_flat A (ru_conn r1) (EpBound i0, EpBound j0) j0 Hcc).
        unfold conn_contains_bound. cbv zeta.
        apply orb_true_iff. right. apply Nat.eqb_refl. }
      apply in_seq in Hin. lia.
  Qed.

  (* A bound position of [r1] is [r1]-wire-bound under [Hnoho]. *)
  Local Lemma bound_port_wire_bound_r1 (i : nat)
    (Hlt : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    is_wire_bound_pos A Ar a b r1
      (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = true.
  Proof.
    apply (bound_implies_wire_bound_of_noho_r1
             (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)).
    - apply (bound_port_is_bound_port _ _ a b (proj1 Hap_ab) i Hlt).
    - exact Hnoho.
  Qed.

  (* The [sc_N2] [r1]-resolution of a wire-bound port with a non-[r2]-
     wire-bound [N] terminal agrees with the [N] resolution (via
     [comb_resolve]). *)
  Local Lemma resolve_scN2_eq_of_N (p q : port_ref)
    (Hpwb : is_wire_bound_pos A Ar a b r1 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar N a b r1
              (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) p = Some q)
    (Hnr : is_wire_bound_pos A Ar c d r2 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    resolve_wire_endpoint_ho A Ar sc_N2 a b r1
      (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) p = Some q.
  Proof.
    destruct (comb_resolve_of_N_resolve_non_r2 _ p q Hres Hnr Hnoho) as [B HB].
    exact (scN2_res_of_comb_of_noho p q B Hpwb HB Hnoho).
  Qed.

  (* A non-crossing [r1] wire link materializes identically in [sc_N2]
     as in [N]. *)
  Local Lemma wire_link_scN2_eq_of_N (cc : connection A)
    (Hcc : In cc (ru_conn r1)) (l : port_ref * port_ref)
    (Hwl : wire_link A Ar N a b r1 cc = Some l)
    (Hcross : is_crossing_r1_conn cc = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    wire_link A Ar sc_N2 a b r1 cc = Some l.
  Proof.
    destruct (wire_link_Some_char A Ar N a b r1 cc l Hwl)
      as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
    assert (Hnr1 : is_wire_bound_pos A Ar c d r2 qi = false).
    { unfold is_crossing_r1_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H1 | exact H2]. }
    assert (Hnr2 : is_wire_bound_pos A Ar c d r2 qj = false).
    { unfold is_crossing_r1_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H2 | exact H1]. }
    unfold wire_link. rewrite Hwp. simpl.
    rewrite (resolve_scN2_eq_of_N _ _ (bound_port_wire_bound_r1 i (proj1 (wire_pos_lt cc Hcc i j Hwp)) Hnoho) Hres1 Hnr1 Hnoho).
    rewrite (resolve_scN2_eq_of_N _ _ (bound_port_wire_bound_r1 j (proj2 (wire_pos_lt cc Hcc i j Hwp)) Hnoho) Hres2 Hnr2 Hnoho).
    rewrite <- Hlm. reflexivity.
  Qed.

  (* [canon_rename] fixes a non-crossing [r1] wire link: its endpoints
     are resolution terminals, hence agents of [N] outside {[a;b;c;d]}
     (by [resolve_ho_terminal_not_abcd]). *)
  Local Lemma canon_rename_id_of_wire_link (cc : connection A)
    (Hcc : In cc (ru_conn r1)) (l : port_ref * port_ref)
    (Hwl : wire_link A Ar N a b r1 cc = Some l)
    (Hcross : is_crossing_r1_conn cc = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    canon_rename l = l.
  Proof.
    destruct (wire_link_Some_char A Ar N a b r1 cc l Hwl)
      as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
    assert (Hnr1 : is_wire_bound_pos A Ar c d r2 qi = false).
    { unfold is_crossing_r1_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H1 | exact H2]. }
    assert (Hnr2 : is_wire_bound_pos A Ar c d r2 qj = false).
    { unfold is_crossing_r1_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H2 | exact H1]. }
    assert (Hnab1 : fst qi <> a /\ fst qi <> b /\ fst qi <> c /\ fst qi <> d).
    { exact (resolve_ho_terminal_not_abcd _ _
               (bound_port_wire_bound_r1 i (proj1 (wire_pos_lt cc Hcc i j Hwp)) Hnoho)
               Hres1 Hnr1 Hnoho). }
    assert (Hnab2 : fst qj <> a /\ fst qj <> b /\ fst qj <> c /\ fst qj <> d).
    { exact (resolve_ho_terminal_not_abcd _ _
               (bound_port_wire_bound_r1 j (proj2 (wire_pos_lt cc Hcc i j Hwp)) Hnoho)
               Hres2 Hnr2 Hnoho). }
    assert (Hag1 : has_agent A N (fst qi)).
    { apply (resolve_ho_terminal_has_agent _ _ Hres1 Hnoho). }
    assert (Hag2 : has_agent A N (fst qj)).
    { apply (resolve_ho_terminal_has_agent _ _ Hres2 Hnoho). }
    subst l. destruct qi as [xi pi]; destruct qj as [xj pj].
    simpl in Hag1, Hag2, Hnab1, Hnab2.
    unfold canon_rename, cm_pair_link, mk_link.
    destruct (PortRefOrder.leb (xi, pi) (xj, pj)) eqn:Ele.
    - cbn [fst snd].
      rewrite (cm_fixes_agent xi Hag1 (proj1 Hnab1)
                 (proj1 (proj2 Hnab1)) (proj1 (proj2 (proj2 Hnab1)))
                 (proj2 (proj2 (proj2 Hnab1)))).
      rewrite (cm_fixes_agent xj Hag2 (proj1 Hnab2)
                 (proj1 (proj2 Hnab2)) (proj1 (proj2 (proj2 Hnab2)))
                 (proj2 (proj2 (proj2 Hnab2)))).
      rewrite Ele. reflexivity.
    - cbn [fst snd].
      rewrite (cm_fixes_agent xj Hag2 (proj1 Hnab2)
                 (proj1 (proj2 Hnab2)) (proj1 (proj2 (proj2 Hnab2)))
                 (proj2 (proj2 (proj2 Hnab2)))).
      rewrite (cm_fixes_agent xi Hag1 (proj1 Hnab1)
                 (proj1 (proj2 Hnab1)) (proj1 (proj2 (proj2 Hnab1)))
                 (proj2 (proj2 (proj2 Hnab1)))).
      destruct (PortRefOrder.leb_total (xi, pi) (xj, pj)) as [Hlt|Hgt].
      + rewrite Hlt in Ele. discriminate Ele.
      + rewrite Hgt. reflexivity.
  Qed.

  (* The [cwl1s] filter predicate is the negation of crossing. *)
  Local Lemma pred_iff_crossing (cc : connection A) (l : port_ref * port_ref)
    (Hwl : wire_link A Ar N a b r1 cc = Some l) :
    (negb (is_main_main_link c d l) && negb (link_incident_wire_bound A Ar c d r2 l) = true)
    <-> is_crossing_r1_conn cc = false.
  Proof.
    unfold is_crossing_r1_conn. rewrite Hwl. simpl.
    split.
    - intros H. apply andb_true_iff in H as [H1 H2].
      apply negb_true_iff in H1. apply negb_true_iff in H2.
      apply orb_false_iff. split; assumption.
    - intros H. apply orb_false_iff in H as [H1 H2].
      apply andb_true_iff. split; apply negb_true_iff; assumption.
  Qed.

  Local Lemma In_wire_links_of_Some (cc : connection A) (l : port_ref * port_ref)
    (Hcc : In cc (ru_conn r1)) (Hwl : wire_link A Ar N a b r1 cc = Some l) :
    In l wl1.
  Proof.
    unfold wl1, wire_links. apply In_In_remove_dup_links.
    apply in_flat_map. exists cc. split; [exact Hcc|].
    rewrite Hwl. simpl. left. reflexivity.
  Qed.

  Local Lemma wire_link_Some_of_In_wire_links (l : port_ref * port_ref)
    (Hl : In l wl1) :
    exists cc, In cc (ru_conn r1) /\ wire_link A Ar N a b r1 cc = Some l.
  Proof.
    unfold wl1, wire_links in Hl. apply In_remove_dup_links in Hl.
    apply in_flat_map in Hl as [cc [Hcc Hccx]].
    destruct (wire_link A Ar N a b r1 cc) eqn:Hwl.
    - simpl in Hccx. destruct Hccx as [Hlp|Hfalse]; [|destruct Hfalse].
      subst p. exists cc. split; [exact Hcc|exact Hwl].
    - simpl in Hccx. destruct Hccx.
  Qed.

  (* The [cwl1s] side of [sc_wl_block], under [Hnoho]: renaming the
     filtered [r1] wire links of [N] gives exactly the non-crossing
     [r1] wire links of [sc_N2] (as [wl1p_nc]). *)
  Local Lemma sc_wl_A
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    Permutation (map canon_rename cwl1s) wl1p_nc.
  Proof.
    assert (Hmap : map canon_rename cwl1s =
             filter (fun l : port_ref * port_ref =>
               negb (is_main_main_link c d l)
               && negb (link_incident_wire_bound A Ar c d r2 l)) wl1).
    { unfold cwl1s. rewrite map_map.
      transitivity (map (fun l : port_ref * port_ref => l) (filter
        (fun l : port_ref * port_ref =>
           negb (is_main_main_link c d l)
           && negb (link_incident_wire_bound A Ar c d r2 l)) wl1)).
      - apply map_ext_in. intros l Hl.
        apply filter_In in Hl as [Hl_wl1 Hpred].
        destruct (wire_link_Some_of_In_wire_links l Hl_wl1) as [cc [Hcc Hwl]].
        rewrite (crw2_id_of_noho l (wire_link_canonical A Ar N a b r1 cc l Hwl) Hnoho).
        exact (canon_rename_id_of_wire_link cc Hcc l Hwl
                 ((proj1 (pred_iff_crossing cc l Hwl)) Hpred) Hnoho).
      - apply map_id. }
    rewrite Hmap.
    apply NoDup_Permutation.
    - apply NoDup_filter. unfold wl1. apply NoDup_remove_dup_links.
    - unfold wl1p_nc. apply NoDup_remove_dup_links.
    - intros x. split.
      + intros Hx. apply filter_In in Hx as [Hx_wl1 Hpred].
        destruct (wire_link_Some_of_In_wire_links x Hx_wl1) as [cc [Hcc Hwl]].
        assert (Hcross : is_crossing_r1_conn cc = false).
        { apply (proj1 (pred_iff_crossing cc x Hwl)). exact Hpred. }
        assert (Hwl2 : wire_link A Ar sc_N2 a b r1 cc = Some x).
        { exact (wire_link_scN2_eq_of_N cc Hcc x Hwl Hcross Hnoho). }
        unfold wl1p_nc. apply In_In_remove_dup_links.
        unfold wl1p_raw_nc. apply in_flat_map. exists cc. split; [exact Hcc|].
        rewrite Hcross, Hwl2. simpl. left. reflexivity.
      + intros Hx. unfold wl1p_nc in Hx. apply In_remove_dup_links in Hx.
        unfold wl1p_raw_nc in Hx. apply in_flat_map in Hx as [cc [Hcc Hccx]].
        destruct (is_crossing_r1_conn cc) eqn:Hcross; [simpl in Hccx; destruct Hccx|].
        destruct (wire_link A Ar sc_N2 a b r1 cc) eqn:Hwl2;
          [|simpl in Hccx; destruct Hccx].
        simpl in Hccx. destruct Hccx as [Hxp|Hfalse]; [|destruct Hfalse].
        subst p.
        destruct (wire_link A Ar N a b r1 cc) as [l|] eqn:HwlN.
        * assert (Hwl2' : wire_link A Ar sc_N2 a b r1 cc = Some l).
          { exact (wire_link_scN2_eq_of_N cc Hcc l HwlN Hcross Hnoho). }
          rewrite Hwl2 in Hwl2'. injection Hwl2' as Hlx. subst l.
          apply filter_In. split.
          -- apply (In_wire_links_of_Some cc x Hcc HwlN).
          -- apply (proj2 (pred_iff_crossing cc x HwlN)). exact Hcross.
        * exfalso.
          destruct (wire_link_Some_char A Ar sc_N2 a b r1 cc x Hwl2)
            as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
          assert (Hfst_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = a \/
                           fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = b).
          { unfold bound_port_of_pos. destruct (i <? Ar (fst (ru_lhs r1))); simpl; auto. }
          assert (Hfst_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = a \/
                           fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = b).
          { unfold bound_port_of_pos. destruct (j <? Ar (fst (ru_lhs r1))); simpl; auto. }
          assert (Hag_i : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i))).
          { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; unfold has_agent; [rewrite Hol1 | rewrite Hol2]; discriminate. }
          assert (Hag_j : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j))).
          { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; unfold has_agent; [rewrite Hol1 | rewrite Hol2]; discriminate. }
          assert (Hne_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) <> c /\
                          fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) <> d).
          { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; split.
            - exact (proj1 Hdisj). - exact (proj1 (proj2 Hdisj)).
            - exact (proj1 (proj2 (proj2 Hdisj))). - exact (proj2 (proj2 (proj2 Hdisj))). }
          assert (Hne_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) <> c /\
                          fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) <> d).
          { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; split.
            - exact (proj1 Hdisj). - exact (proj1 (proj2 Hdisj)).
            - exact (proj1 (proj2 (proj2 Hdisj))). - exact (proj2 (proj2 (proj2 Hdisj))). }
          destruct (resolve_N_Some_of_scN2_Some _ _ _ Hag_i (proj1 Hne_i) (proj2 Hne_i) Hres1 Hnoho)
            as [q1 Hq1].
          destruct (resolve_N_Some_of_scN2_Some _ _ _ Hag_j (proj1 Hne_j) (proj2 Hne_j) Hres2 Hnoho)
            as [q2 Hq2].
          unfold wire_link in HwlN. rewrite Hwp, Hq1, Hq2 in HwlN.
          discriminate HwlN.
  Qed.

  (* Mirror of [scN2_res_of_comb_of_noho] for [sc_N1]. *)
  Local Lemma scN1_res_of_comb_of_noho (p e : port_ref) (B : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some e.
  Proof.
    assert (Hfab : fst p = c \/ fst p = d). { exact (r2bound_cd_port p (wire_bound_implies_bound A Ar c d r2 p Hp)). }
    assert (Hage_p : has_agent A N (fst p)). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Hc. } { exact Hd. } }
    assert (He_agent : has_agent A N (fst e)). { exact (comb_resolve_result_in_N B p Hage_p e Hcomb). }
    destruct (comb_filter_r2_term B p e Hcomb) as [Hnil|Hex].
    { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
    destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe]]]]]]].
    assert (Hh_p : h = p).
    { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
      rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
    subst h.
    assert (Hnb1_e : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false).
    { exact (proj1 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
    assert (Hnb2_e : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
    { exact (proj2 (comb_terminal_unbound_of_noho B p e Hcomb Hnoho)). }
    assert (Hrwe : rw1e e = e).
    { apply (rw1e_id_of_not_bound e). exact Hnb1_e. }
    rewrite Hrwe in Hfe.
    assert (Hlen : length (p :: tl) <= sc_bb2).
    { unfold sc_bb2. exact (t_chain_terminating_len_bound A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) (proj1 Hap_cd) Hc2 p (p :: tl) last Htc Hlast Hstep Hp). }
    exact (t_chain_terminating_resolves_ho A Ar sc_N1 c d r2 sc_bb2 p last (p :: tl) e Htc Hlast Hstep Hfe Hnb2_e Hlen).
  Qed.

  (* [rw1e] fixes an [r2]-bound port: its agent is [c] or [d], neither
     of which is rewired by [r1]. *)
  Local Lemma rw1e_id_of_r2bound (e : port_ref)
    (Hbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true) :
    rw1e e = e.
  Proof.
    destruct e as [x p].
    destruct (r2bound_cd_port (x, p) Hbd) as [Hq|Hq]; simpl in Hq; subst x.
    - unfold rw1e. apply (rewire_endpoint_fixed_net N a b r1 c p).
      + intro H. apply (proj1 Hdisj). symmetry. exact H.
      + intro H. apply (proj1 (proj2 (proj2 Hdisj))). symmetry. exact H.
    - unfold rw1e. apply (rewire_endpoint_fixed_net N a b r1 d p).
      + intro H. apply (proj1 (proj2 Hdisj)). symmetry. exact H.
      + intro H. apply (proj2 (proj2 (proj2 Hdisj))). symmetry. exact H.
  Qed.

  (* Strong form of [scN1_res_of_comb_ho]: in the hand-off branch the
     witnessing connection facts are retained, so that [rw2'e] can be
     evaluated on the terminal. *)
  Local Lemma scN1_res_of_comb_ho_strong (p e : port_ref) (B : nat)
      (Hp : is_wire_bound_pos A Ar c d r2 p = true)
      (Hcomb : comb_resolve B p = Some e) :
  (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false /\
     resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some (rw1e e))
  \/ (exists pr i cc, is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true /\
                 wire_partner_of A Ar c d r2 e = None /\
                 bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i /\
                 conn_of_bound A (ru_conn r2) i = Some cc /\
                 In cc (ru_conn r2) /\ handoff_port A cc = Some pr /\
                 resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some (freshen_pr A sc_N1 pr)).
  Proof.
    destruct (comb_filter_r2_term B p e Hcomb) as [Hnil|Hex].
    { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
    destruct Hex as [h [tl [last [Hfilt [Htc [Hlast [Hstep Hfe]]]]]]].
    assert (Hh_p : h = p).
    { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
      destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
      rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
    subst h.
    assert (Hlen : length (p :: tl) <= sc_bb2).
    { unfold sc_bb2. exact (t_chain_terminating_len_bound A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) (proj1 Hap_cd) Hc2 p (p :: tl) last Htc Hlast Hstep Hp). }
    destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) eqn:Hbd.
    - right.
      assert (He_not_wire : is_wire_bound_pos A Ar c d r2 e = false).
      { destruct (comb_walk_reaches_last B p e Hcomb) as [bl [pre [Hwalk [Hfe2 [_ He2]]]]]. exact He2. }
      assert (Hwp_none : wire_partner_of A Ar c d r2 e = None).
      { destruct (wire_partner_of A Ar c d r2 e) as [fp|] eqn:Hwp; [|reflexivity].
        pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e fp Hwp) as Hw.
        rewrite He_not_wire in Hw. discriminate Hw. }
      assert (Hrwe : rw1e e = e). { exact (rw1e_id_of_r2bound e Hbd). }
      rewrite Hrwe in Hfe.
      assert (Hbp : exists i, bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i).
      { unfold is_bound_port in Hbd. destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i|].
        - exists i. reflexivity.
        - discriminate Hbd. }
      destruct Hbp as [i Hbp].
      destruct (conn_of_bound_Some A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 i
                  (bound_pos_of_Some_range (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e i Hbp))
        as [cc [Hcc Hccin]].
      assert (Hnot_wire_conn : is_wire_conn A cc = false).
      { destruct (is_wire_conn A cc) eqn:Hwic; [|reflexivity].
        exfalso.
        assert (Hwb : is_wire_bound_pos A Ar c d r2 e = true).
        { unfold is_wire_bound_pos. rewrite Hbp, Hcc, Hwic. reflexivity. }
        rewrite Hwb in He_not_wire. discriminate He_not_wire. }
      assert (Hho : exists pr, handoff_port A cc = Some pr).
      { destruct (handoff_port A cc) as [pr|] eqn:Hh; [exists pr; reflexivity|].
        exfalso.
        assert (Hcin : conn_contains_bound A cc i = true).
        { unfold conn_of_bound in Hcc. exact (proj2 (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r2) Hcc)). }
        rewrite (handoff_port_None_wire A cc i Hcin Hh) in Hnot_wire_conn. discriminate Hnot_wire_conn. }
      destruct Hho as [pr Hho].
      exists pr, i, cc. split. { reflexivity. } split. { exact Hwp_none. }
      split. { exact Hbp. } split. { exact Hcc. } split. { exact Hccin. }
      split. { exact Hho. }
      exact (t_chain_terminating_resolves_ho_handoff A Ar sc_N1 c d r2 sc_bb2 p last (p :: tl) e i cc pr Htc Hlast Hstep Hfe Hbd Hwp_none Hbp Hcc Hccin Hho Hlen).
    - left. split. { reflexivity. }
      assert (Hnb_rw : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e e) = false).
      { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e e)) eqn:Hbr; [|reflexivity].
        exfalso.
        assert (Heq : e = rw1e e). { exact (rw1e_r2bound_fixed e Hbr). }
        rewrite Heq in Hbd. rewrite Hbr in Hbd. discriminate Hbd. }
      exact (t_chain_terminating_resolves_ho A Ar sc_N1 c d r2 sc_bb2 p last (p :: tl) (rw1e e) Htc Hlast Hstep Hfe Hnb_rw Hlen).
  Qed.

  (* Per-endpoint form of [bridge_r1_nc_ho], in [comm_map]-normalized
     form: the [sc_N1] resolution, after [comm_map] on its first
     component, is the [sc_N2]-rewired [N] terminal. This is the form
     that survives hand-offs, where the [sc_N1] endpoint is freshened
     relative to [sc_N1] and [comm_map] sends it back to the
     [N]-freshened terminal. *)
  Local Lemma bridge_r1_ep_ho (p q : port_ref)
      (Hp : is_wire_bound_pos A Ar c d r2 p = true)
      (Hres : resolve_wire_endpoint_ho A Ar N c d r2
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) p = Some q)
      (Hnr : is_wire_bound_pos A Ar a b r1 q = false) :
    exists e1, resolve_wire_endpoint_ho A Ar sc_N1 c d r2
      (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) p = Some e1 /\
      (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1) = rw1'e q.
  Proof.
    destruct (comb_of_N_resolve_non_r1_ho _ p q Hres Hnr) as [B [e [Hcomb Hdisj_e]]].
    destruct (scN1_res_of_comb_ho_strong p e B Hp Hcomb) as [[Hnb_sc Hsc] | Hhand_sc].
    - destruct Hdisj_e as [[Hqe Hnb_e] | Hhand].
      + subst q. exists (rw1e e). split. { exact Hsc. }
        exact (bridge_ep_r1_comb B p e Hcomb Hp Hnb_e).
      + exfalso. destruct Hhand as [pr Hrest]. destruct Hrest as [i Hrest].
        destruct Hrest as [cc Hrest]. destruct Hrest as [Hq_fresh Hrest].
        destruct Hrest as [He_bound Hrest].
        rewrite He_bound in Hnb_sc. discriminate Hnb_sc.
    - destruct Hhand_sc as [pr_sc Hrest]. destruct Hrest as [i_sc Hrest].
      destruct Hrest as [cc_sc Hrest]. destruct Hrest as [He_bound_sc Hrest].
      destruct Hrest as [Hwp_sc Hrest]. destruct Hrest as [Hbp_sc Hrest].
      destruct Hrest as [Hcc_sc Hrest]. destruct Hrest as [Hccin_sc Hrest].
      destruct Hrest as [Hho_sc Hsc].
      destruct Hdisj_e as [[Hqe Hnb_e] | Hhand].
      + exfalso. rewrite He_bound_sc in Hnb_e. discriminate Hnb_e.
      + destruct Hhand as [pr Hrest]. destruct Hrest as [i Hrest].
        destruct Hrest as [cc Hrest]. destruct Hrest as [Hq_fresh Hrest].
        destruct Hrest as [He_bound Hrest]. destruct Hrest as [Hwp_e Hrest].
        destruct Hrest as [Hbp_e Hrest]. destruct Hrest as [Hcc_e Hho_e].
        assert (Hi_eq : i = i_sc). { congruence. } subst i_sc.
        assert (Hcc_eq : cc = cc_sc). { congruence. } subst cc_sc.
        assert (Hpr_eq : pr = pr_sc). { congruence. } subst pr_sc.
        exists (freshen_pr A sc_N1 pr). split. { exact Hsc. }
        rewrite Hq_fresh. destruct pr as [ia pa].
        unfold freshen_pr. simpl.
        rewrite (cm_fresh2p ia).
        unfold rw1'e. symmetry.
        apply rewire_endpoint_fixed_net.
        * pose proof (fresh_id_gt_scM ia) as Hgt.
          pose proof (abcd_le_scM a Ha) as Hle. lia.
        * pose proof (fresh_id_gt_scM ia) as Hgt.
          pose proof (abcd_le_scM b Hb) as Hle. lia.
  Qed.

  (* HO non-crossing bridge for [r2]: a non-crossing [r2] connection
     materializes in [sc_N1] a link whose [canon_rename] is the
     [sc_N2]-rewired [N] link. *)
  Local Lemma bridge_r1_nc_ho (cc : connection A) (lN : port_ref * port_ref)
    (Hcc : In cc (ru_conn r2))
    (HwN : wire_link A Ar N c d r2 cc = Some lN)
    (Hnc : is_crossing_r2_conn cc = false) :
    exists l1, wire_link A Ar sc_N1 c d r2 cc = Some l1 /\ canon_rename l1 = crw1' lN.
  Proof.
    destruct (wire_link_Some_char A Ar N c d r2 cc lN HwN) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hl]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hwb_i : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
        (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hcc i j Hwp Hi_lt)). }
    assert (Hwb_j : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
        (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc Hcc i j Hwp Hi_lt))). }
    assert (Hcrw1' : crw1' (mk_link qi qj) = mk_link (rw1'e qi) (rw1'e qj)).
    { destruct (PortRefOrder.leb qi qj) eqn:Hleb.
      - assert (Hml : mk_link qi qj = (qi, qj)). { unfold mk_link. rewrite Hleb. reflexivity. }
        rewrite Hml. unfold crw1', rw1', rewire_link, rw1'e. simpl. reflexivity.
      - assert (Hml : mk_link qi qj = (qj, qi)). { unfold mk_link. rewrite Hleb. reflexivity. }
        rewrite Hml. unfold crw1', rw1', rewire_link, rw1'e. simpl. apply mk_link_comm. }
    unfold is_crossing_r2_conn in Hnc. rewrite HwN in Hnc. simpl in Hnc.
    apply orb_false_iff in Hnc. destruct Hnc as [_ Hinc].
    unfold link_incident_wire_bound in Hinc. rewrite Hl in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qi qj); simpl in Hinc; apply orb_false_iff in Hinc.
    - destruct Hinc as [Hnr_i Hnr_j].
      destruct (bridge_r1_ep_ho _ qi Hwb_i Hres_i Hnr_i) as [e1 [Hres_sc_i Hnorm_i]].
      destruct (bridge_r1_ep_ho _ qj Hwb_j Hres_j Hnr_j) as [e2 [Hres_sc_j Hnorm_j]].
      exists (mk_link e1 e2). split.
      + unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j. reflexivity.
      + rewrite (canon_rename_mk_link e1 e2). rewrite Hnorm_i, Hnorm_j.
        rewrite <- Hcrw1'. rewrite <- Hl. reflexivity.
    - destruct Hinc as [Hnr_i Hnr_j].
      destruct (bridge_r1_ep_ho _ qi Hwb_i Hres_i Hnr_j) as [e1 [Hres_sc_i Hnorm_i]].
      destruct (bridge_r1_ep_ho _ qj Hwb_j Hres_j Hnr_i) as [e2 [Hres_sc_j Hnorm_j]].
      exists (mk_link e1 e2). split.
      + unfold wire_link. rewrite Hwp. simpl. rewrite Hres_sc_i. rewrite Hres_sc_j. reflexivity.
      + rewrite (canon_rename_mk_link e1 e2). rewrite Hnorm_i, Hnorm_j.
        rewrite <- Hcrw1'. rewrite <- Hl. reflexivity.
  Qed.


  (* Endpoint helper: an [r1]-bound port whose connection is a hand-off
     is rewired by [rw1e] to the [N]-freshened hand-off port. *)
  Local Lemma rw1e_fresh_of_handoff (e : port_ref) (pr : port_ref) (i : nat) (cc : connection A)
      (Hbp : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i)
      (Hcc : conn_of_bound A (ru_conn r1) i = Some cc)
      (Hcin : In cc (ru_conn r1)) (Hho : handoff_port A cc = Some pr)
      (Hwp : wire_partner_of A Ar a b r1 e = None) :
    rw1e e = freshen_pr A N pr.
  Proof.
    destruct e as [x p]. unfold bound_pos_of in Hbp.
    destruct (Nat.eqb x a) eqn:Hxa.
    - destruct ((1 <=? p) && (p <=? Ar (fst (ru_lhs r1)))) eqn:Hr; [|discriminate Hbp].
      injection Hbp as Hi. rewrite <- Hi in Hcc.
      unfold rw1e, rewire_endpoint. rewrite Hxa, Hr. unfold rewire_at_bound.
      rewrite Hcc, Hho. reflexivity.
    - destruct (Nat.eqb x b) eqn:Hxb; [|discriminate Hbp].
      destruct ((1 <=? p) && (p <=? Ar (snd (ru_lhs r1)))) eqn:Hr; [|discriminate Hbp].
      injection Hbp as Hi. rewrite <- Hi in Hcc.
      unfold rw1e, rewire_endpoint. rewrite Hxa, Hxb, Hr. unfold rewire_at_bound.
      rewrite Hcc, Hho. reflexivity.
  Qed.

  (* Mirror endpoint helper for [rw2'e]. *)
  Local Lemma rw2e_fresh_of_handoff (e : port_ref) (pr : port_ref) (i : nat) (cc : connection A)
      (Hbp : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i)
      (Hcc : conn_of_bound A (ru_conn r2) i = Some cc)
      (Hcin : In cc (ru_conn r2)) (Hho : handoff_port A cc = Some pr)
      (Hwp : wire_partner_of A Ar c d r2 e = None) :
    rw2'e e = freshen_pr A N pr.
  Proof.
    destruct e as [x p]. unfold bound_pos_of in Hbp.
    destruct (Nat.eqb x c) eqn:Hxc.
    - destruct ((1 <=? p) && (p <=? Ar (fst (ru_lhs r2)))) eqn:Hr; [|discriminate Hbp].
      injection Hbp as Hi. rewrite <- Hi in Hcc.
      unfold rw2'e, rewire_endpoint. rewrite Hxc, Hr. unfold rewire_at_bound.
      rewrite Hcc, Hho. reflexivity.
    - destruct (Nat.eqb x d) eqn:Hxd; [|discriminate Hbp].
      destruct ((1 <=? p) && (p <=? Ar (snd (ru_lhs r2)))) eqn:Hr; [|discriminate Hbp].
      injection Hbp as Hi. rewrite <- Hi in Hcc.
      unfold rw2'e, rewire_endpoint. rewrite Hxc, Hxd, Hr. unfold rewire_at_bound.
      rewrite Hcc, Hho. reflexivity.
  Qed.

  (* Forward inverse of [scN2_res_of_comb_ho_strong]: from an
     [sc_N2]-level hand-off resolution of an [r1]-wire-bound port,
     the combined walk resolves, and the [sc_N2] terminal is either
     [rw2'e] of the combined terminal or a freshened [r1] hand-off
     of the combined terminal itself. The [ho] form of
     [comb_resolve_exists_of_scN2_resolve] gives the walk facts for
     the hand-off disjuncts (turned back into a [comb_resolve] with
     [comb_resolve_from_walk], and [rw2'e] evaluated with
     [rw2e_fresh_of_handoff]); the combined branch is discharged
     directly with [comb_filter_r1_term] and
     [t_chain_terminal_unique], as in [scN2_res_eq_comb_of_noho],
     without any no-hand-off assumption. *)
  Local Lemma scN2_res_comb_ho_strong (p t : port_ref) (n : nat)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n p = Some t) :
  exists B e, comb_resolve B p = Some e /\
    (t = rw2'e e \/
     exists pr i cc, is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true /\
                 wire_partner_of A Ar a b r1 e = None /\
                 bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i /\
                 conn_of_bound A (ru_conn r1) i = Some cc /\
                 In cc (ru_conn r1) /\ handoff_port A cc = Some pr /\
                 t = freshen_pr A sc_N2 pr).
  Proof.
    assert (Hfab : fst p = a \/ fst p = b). { exact (r1bound_ab_port p (wire_bound_implies_bound A Ar a b r1 p Hp)). }
    assert (Hage_p : has_agent A N (fst p)). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Ha. } { exact Hb. } }
    assert (Hpc_p : fst p <> c). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact (proj1 Hdisj). } { exact (proj1 (proj2 (proj2 Hdisj))). } }
    assert (Hpd_p : fst p <> d). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact (proj1 (proj2 Hdisj)). } { exact (proj2 (proj2 (proj2 Hdisj))). } }
    destruct (comb_resolve_exists_of_scN2_resolve_ho n p t Hage_p Hpc_p Hpd_p Hres) as
      [[B [e Hcomb]]
      | [[pr [B [pre [bl [g [i [cc [Hwalk [Hfe [Hnb1 [Hnb2 [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]]]]]]]]]]
      | [pr [B [pre [bl [g [i [cc [Hwalk [Hfe [Hnb1 [Hnb2 [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]]]]]]]]]]]].
    { exists B, e. split. { exact Hcomb. }
      destruct (comb_filter_r1_term B p e Hcomb) as [Hnil|Hex1].
      { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
        destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
      destruct Hex1 as [h [tl [last [Hfilt [Htc1 [Hlast1 [Hstep1 Hfe1]]]]]]].
      assert (Hh_p : h = p).
      { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
        destruct (filter_comb_walk_head_is_start_r1 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
        rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
      subst h.
      destruct (resolve_ho_gives_t_chain A Ar sc_N2 a b r1 Hc1 n p t Hres) as [tl2 [bterm [Htc2 [Hlast2 Hfe_or]]]].
      destruct Hfe_or as [[Hfe2 Hnb2]|[fh [i [cc [ph Hbody]]]]].
      { assert (Hstep2 : t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) bterm = None).
        { unfold t_step. rewrite Hfe2. rewrite Hnb2. reflexivity. }
        assert (Hlast_eq : last = bterm).
        { exact (t_chain_terminal_unique A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p (p :: tl) (p :: tl2) last bterm Htc1 Htc2 Hlast1 Hstep1 Hlast2 Hstep2). }
        rewrite Hlast_eq in Hfe1. rewrite Hfe1 in Hfe2. injection Hfe2 as Ht. left. symmetry. exact Ht. }
      { destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Ht_fh]]]]]]].
        assert (Hstep2 : t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) bterm = None).
        { unfold t_step. rewrite Hfe_fh. rewrite Hib_fh. rewrite Hwp_fh. reflexivity. }
        assert (Hlast_eq : last = bterm).
        { exact (t_chain_terminal_unique A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) p (p :: tl) (p :: tl2) last bterm Htc1 Htc2 Hlast1 Hstep1 Hlast2 Hstep2). }
        rewrite Hlast_eq in Hfe1.
        assert (Hfh_rw : fh = rw2'e e).
        { rewrite Hfe_fh in Hfe1. injection Hfe1 as Heq. exact Heq. }
        assert (Hib_rw : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (rw2'e e) = true).
        { rewrite <- Hfh_rw. exact Hib_fh. }
        assert (He_rw : e = rw2'e e). { exact (rw2e_r1bound_fixed e Hib_rw). }
        assert (Hfh_e : fh = e). { rewrite Hfh_rw. symmetry. exact He_rw. }
        subst fh.
        rewrite <- He_rw in Hib_fh, Hwp_fh, Hbp_fh.
        right. exists ph, i, cc.
        split. { exact Hib_fh. } split. { exact Hwp_fh. }
        split. { exact Hbp_fh. } split. { exact Hcc_fh. }
        split. { exact Hcin_fh. } split. { exact Hho_fh. } { exact Ht_fh. } } }
    { assert (Hcomb : comb_resolve B p = Some g).
      { apply (proj2 (comb_resolve_from_walk B p g)). exists bl, pre. repeat split; assumption. }
      exists B, g. split. { exact Hcomb. }
      right. exists pr, i, cc.
      split. { unfold is_bound_port. rewrite Hbp. reflexivity. }
      split. { exact Hwp. } split. { exact Hbp. }
      split. { exact Hcc. } split. { exact Hcin. }
      split. { exact Hho. } { exact Ht. } }
    { assert (Hcomb : comb_resolve B p = Some g).
      { apply (proj2 (comb_resolve_from_walk B p g)). exists bl, pre. repeat split; assumption. }
      exists B, g. split. { exact Hcomb. }
      left. rewrite (rw2e_fresh_of_handoff g pr i cc Hbp Hcc Hcin Hho Hwp). exact Ht. }
  Qed.


  (* Mirror of [rw2e_id_of_noho]: under [Hnoho], rewiring one endpoint
     by [r1] on [sc_N2] is the identity. *)
  Local Lemma rw1e_id_of_noho (e : port_ref)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    rewire_endpoint A Ar sc_N2 a b r1 e = e.
  Proof.
    unfold rewire_endpoint. destruct e as [x p]. cbv zeta.
    destruct (Nat.eqb x a) eqn:Ec.
    - destruct p as [|p'].
      + destruct ((1 <=? 0) && (0 <=? Ar (fst (ru_lhs r1)))) eqn:Hle;
        [exfalso; simpl in Hle; discriminate Hle | reflexivity].
      + destruct ((1 <=? S p') && (S p' <=? Ar (fst (ru_lhs r1)))) eqn:Hle; [|reflexivity].
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r1) (S p' - 1)) as [cc|] eqn:Hcc; [|reflexivity].
        destruct (handoff_port A cc) as [pr|] eqn:Hho; [|reflexivity].
        exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
        rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho.
    - destruct (Nat.eqb x b) eqn:Ed.
      + destruct p as [|p'].
        * destruct ((1 <=? 0) && (0 <=? Ar (snd (ru_lhs r1)))) eqn:Hle;
          [exfalso; simpl in Hle; discriminate Hle | reflexivity].
        * destruct ((1 <=? S p') && (S p' <=? Ar (snd (ru_lhs r1)))) eqn:Hle; [|reflexivity].
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r1) (Ar (fst (ru_lhs r1)) + (S p' - 1))) as [cc|] eqn:Hcc; [|reflexivity].
          destruct (handoff_port A cc) as [pr|] eqn:Hho; [|reflexivity].
          exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
          rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho.
      + reflexivity.
  Qed.

  (* Under [Hnoho], [rw1'] is the identity on links. *)
  Local Lemma rw1'_id_of_noho (l : port_ref * port_ref)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    rw1' l = l.
  Proof.
    unfold rw1', rewire_link. destruct l as [e1 e2]. simpl.
    f_equal; apply rw1e_id_of_noho; exact Hnoho.
  Qed.

  (* Under [Hnoho], [crw1'] fixes canonical links. *)
  Local Lemma crw1'_id_of_noho (l : port_ref * port_ref)
    (Hcan : l = mk_link (fst l) (snd l))
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    crw1' l = l.
  Proof.
    unfold crw1'. rewrite (rw1'_id_of_noho l Hnoho). symmetry. exact Hcan.
  Qed.

  (* Mirror of [wire_pos_lt] for [r2] connections. *)
  Local Lemma wire_pos_lt_r2 (cc : connection A) (Hcc : In cc (ru_conn r2))
    (i j : nat) (Hwp : wire_positions A cc = Some (i, j)) :
    i < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)) /\
    j < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)).
  Proof.
    assert (Hperm : Permutation (bound_flat A (ru_conn r2))
                  (seq 0 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))))).
    { exact (proj1 Hc2). }
    destruct cc as [e1 e2].
    destruct e1 as [i0|la]; destruct e2 as [j0|lb];
      simpl in Hwp; try discriminate Hwp;
      injection Hwp as Hi Hj; subst i j.
    split.
    - assert (Hin : In i0 (seq 0 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))))).
      { apply (Permutation_in i0 Hperm).
        apply (conn_contains_bound_In_flat A (ru_conn r2) (EpBound i0, EpBound j0) i0 Hcc).
        unfold conn_contains_bound. cbv zeta.
        apply orb_true_iff. left. apply Nat.eqb_refl. }
      apply in_seq in Hin. lia.
    - assert (Hin : In j0 (seq 0 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))))).
      { apply (Permutation_in j0 Hperm).
        apply (conn_contains_bound_In_flat A (ru_conn r2) (EpBound i0, EpBound j0) j0 Hcc).
        unfold conn_contains_bound. cbv zeta.
        apply orb_true_iff. right. apply Nat.eqb_refl. }
      apply in_seq in Hin. lia.
  Qed.

  (* Mirror of [resolve_scN2_eq_of_N]. *)
  Local Lemma resolve_scN1_eq_of_N (p q : port_ref)
    (Hpwb : is_wire_bound_pos A Ar c d r2 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2
              (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) p = Some q)
    (Hnr : is_wire_bound_pos A Ar a b r1 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    resolve_wire_endpoint_ho A Ar sc_N1 c d r2
      (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) p = Some q.
  Proof.
    destruct (comb_resolve_of_N_resolve_non_r1 _ p q Hres Hnr Hnoho) as [B HB].
    exact (scN1_res_of_comb_of_noho p q B Hpwb HB Hnoho).
  Qed.

  (* Mirror of [wire_link_scN2_eq_of_N]. *)
  Local Lemma wire_link_scN1_eq_of_N (cc : connection A)
    (Hcc : In cc (ru_conn r2)) (l : port_ref * port_ref)
    (Hwl : wire_link A Ar N c d r2 cc = Some l)
    (Hcross : is_crossing_r2_conn cc = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    wire_link A Ar sc_N1 c d r2 cc = Some l.
  Proof.
    destruct (wire_link_Some_char A Ar N c d r2 cc l Hwl)
      as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
    assert (Hnr1 : is_wire_bound_pos A Ar a b r1 qi = false).
    { unfold is_crossing_r2_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H1 | exact H2]. }
    assert (Hnr2 : is_wire_bound_pos A Ar a b r1 qj = false).
    { unfold is_crossing_r2_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H2 | exact H1]. }
    unfold wire_link. rewrite Hwp. simpl.
    rewrite (resolve_scN1_eq_of_N _ _
              (bound_implies_wire_bound_of_noho_r2 _
                 (bound_port_is_bound_port _ _ c d (proj1 Hap_cd) i (proj1 (wire_pos_lt_r2 cc Hcc i j Hwp))) Hnoho)
              Hres1 Hnr1 Hnoho).
    rewrite (resolve_scN1_eq_of_N _ _
              (bound_implies_wire_bound_of_noho_r2 _
                 (bound_port_is_bound_port _ _ c d (proj1 Hap_cd) j (proj2 (wire_pos_lt_r2 cc Hcc i j Hwp))) Hnoho)
              Hres2 Hnr2 Hnoho).
    rewrite <- Hlm. reflexivity.
  Qed.

  (* Mirror of [resolve_ho_terminal_has_agent] for [r2] resolutions. *)
  Local Lemma resolve_ho_terminal_has_agent_r2 (p q : port_ref)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 p = Some q)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    has_agent A N (fst q).
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 sc_bb2 p q Hres)
      as [tl [last [Htc [Hlast Hfe_or]]]].
    destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
    - destruct (far_endpoint_in_Some A (nt_links N) last q Hfe)
        as [l [Hln [Hend1 Hend2]]].
      exact (proj1 (link_end_arity l Hln q Hend2)).
    - destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
      exfalso. rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin1) in Hho1.
      discriminate Hho1.
  Qed.

  (* Mirror of [resolve_ho_terminal_not_abcd] for [r2] resolutions. *)
  Local Lemma resolve_ho_terminal_not_abcd_r2 (p q : port_ref)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 p = Some q)
    (Hnr : is_wire_bound_pos A Ar a b r1 q = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    fst q <> a /\ fst q <> b /\ fst q <> c /\ fst q <> d.
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 sc_bb2 p q Hres)
      as [tl [last [Htc [Hlast Hfe_or]]]].
    assert (Hlast_wb : is_wire_bound_pos A Ar c d r2 last = true).
    { exact (t_chain_elems_wire_bound A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) Hcd Hc2 p (p :: tl) Htc Hp last (t_last_In (p :: tl) last Hlast)). }
    assert (Hlast_bound : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d last = true).
    { exact (wire_bound_implies_bound A Ar c d r2 last Hlast_wb). }
    destruct Hfe_or as [[Hfe Hnb]|[fh [i [cc [ph Hbody]]]]].
    - assert (Hhl : has_link A N last q). { exact (has_link_of_far_Some last q Hfe). }
      assert (Hlink : exists l, In l (nt_links N) /\ link_end l last /\ link_end l q).
      { destruct (far_endpoint_in_Some A (nt_links N) last q Hfe) as [l [Hln [Hend1 Hend2]]].
        exists l. split. { exact Hln. } split. { exact Hend1. } { exact Hend2. } }
      destruct Hlink as [l [Hln [Hend_last Hend_q]]].
      assert (Hq_ar : forall lab : A, agent_label A N (fst q) = Some lab -> snd q <= Ar lab).
      { exact (proj2 (link_end_arity l Hln q Hend_q)). }
      assert (Hlast_ne_main : forall x : nat, last = (x, 0) -> is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (x, 0) = false -> False).
      { intros x Heq Hb0. rewrite Heq in Hlast_bound. rewrite Hb0 in Hlast_bound. discriminate Hlast_bound. }
      assert (Hbound_port0 : forall x : nat, is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (x, 0) = false).
      { intros x. unfold is_bound_port, bound_pos_of. simpl.
        destruct (Nat.eqb x c) eqn:E1; [reflexivity | destruct (Nat.eqb x d) eqn:E2; reflexivity]. }
      split; [|split; [|split]].
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (b, 0) = last).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) last Hlink_ab (proj2 (has_link_sym A N (a, 0) last) Hhl)). }
          symmetry in Heq. destruct last as [lx lp]. simpl in Heq. injection Heq as Hlxp Hlpp. subst lx. subst lp.
          unfold is_bound_port in Hlast_bound. unfold bound_pos_of in Hlast_bound. simpl in Hlast_bound.
          destruct (Nat.eqb b c) eqn:Ebc; [|destruct (Nat.eqb b d) eqn:Ebd; [discriminate Hlast_bound | discriminate Hlast_bound]].
          apply (proj1 (Nat.eqb_eq b c)) in Ebc. apply (proj1 (proj2 (proj2 Hdisj))). exact Ebc.
        * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (a, S qp') = true).
          { unfold is_bound_port. unfold bound_pos_of.
            rewrite (proj2 (Nat.eqb_eq a a) eq_refl).
            assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (fst (ru_lhs r1))) = true).
            { apply andb_true_iff. split. { simpl. reflexivity. }
              { apply Nat.leb_le. exact (Hq_ar _ Hol1). } }
            rewrite Hle. reflexivity. }
          assert (Hwb : is_wire_bound_pos A Ar a b r1 (a, S qp') = true).
          { exact (bound_implies_wire_bound_of_noho_r1 _ Hpb Hnoho). }
          rewrite Hwb in Hnr. discriminate Hnr.
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (a, 0) = last).
          { exact (link_unique A Ar N Hwf (b, 0) (a, 0) last (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab) (proj2 (has_link_sym A N (b, 0) last) Hhl)). }
          symmetry in Heq. destruct last as [lx lp]. simpl in Heq. injection Heq as Hlxp Hlpp. subst lx. subst lp.
          unfold is_bound_port in Hlast_bound. unfold bound_pos_of in Hlast_bound. simpl in Hlast_bound.
          destruct (Nat.eqb a c) eqn:Eac; [|destruct (Nat.eqb a d) eqn:Ead; [discriminate Hlast_bound | discriminate Hlast_bound]].
          apply (proj1 (Nat.eqb_eq a c)) in Eac. apply (proj1 Hdisj). exact Eac.
        * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (b, S qp') = true).
          { unfold is_bound_port. unfold bound_pos_of.
            assert (Hba : (b =? a) = false).
            { apply (proj2 (Nat.eqb_neq b a)). apply not_eq_sym. exact (proj1 Hap_ab). }
            rewrite Hba.
            rewrite (proj2 (Nat.eqb_eq b b) eq_refl).
            assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (snd (ru_lhs r1))) = true).
            { apply andb_true_iff. split. { simpl. reflexivity. }
              { apply Nat.leb_le. exact (Hq_ar _ Hol2). } }
            rewrite Hle. reflexivity. }
          assert (Hwb : is_wire_bound_pos A Ar a b r1 (b, S qp') = true).
          { exact (bound_implies_wire_bound_of_noho_r1 _ Hpb Hnoho). }
          rewrite Hwb in Hnr. discriminate Hnr.
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (d, 0) = last).
          { exact (link_unique A Ar N Hwf (c, 0) (d, 0) last Hlink_cd (proj2 (has_link_sym A N (c, 0) last) Hhl)). }
          symmetry in Heq. apply (Hlast_ne_main d Heq). apply Hbound_port0.
        * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (c, S qp') = true).
          { unfold is_bound_port. unfold bound_pos_of.
            rewrite (proj2 (Nat.eqb_eq c c) eq_refl).
            assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (fst (ru_lhs r2))) = true).
            { apply andb_true_iff. split. { simpl. reflexivity. }
              { apply Nat.leb_le. exact (Hq_ar _ Hol3). } }
            rewrite Hle. reflexivity. }
          rewrite Hpb in Hnb. discriminate Hnb.
      + intro Hfq. destruct q as [qx qp]. simpl in Hfq. subst qx.
        destruct qp as [|qp'].
        * exfalso. assert (Heq : (c, 0) = last).
          { exact (link_unique A Ar N Hwf (d, 0) (c, 0) last (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd) (proj2 (has_link_sym A N (d, 0) last) Hhl)). }
          symmetry in Heq. apply (Hlast_ne_main c Heq). apply Hbound_port0.
        * exfalso. assert (Hpb : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (d, S qp') = true).
          { unfold is_bound_port. unfold bound_pos_of.
            assert (Hdc : (d =? c) = false).
            { apply (proj2 (Nat.eqb_neq d c)). apply not_eq_sym. exact (proj1 Hap_cd). }
            rewrite Hdc.
            rewrite (proj2 (Nat.eqb_eq d d) eq_refl).
            assert (Hle : (1 <=? S qp') && (S qp' <=? Ar (snd (ru_lhs r2))) = true).
            { apply andb_true_iff. split. { simpl. reflexivity. }
              { apply Nat.leb_le. exact (Hq_ar _ Hol4). } }
            rewrite Hle. reflexivity. }
          rewrite Hpb in Hnb. discriminate Hnb.
    - destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hqe]]]]]]].
      rewrite Hqe. unfold freshen_pr. simpl.
      pose proof (fresh_id_above_all A N (fst ph) a Ha) as Hgt_a.
      pose proof (fresh_id_above_all A N (fst ph) b Hb) as Hgt_b.
      pose proof (fresh_id_above_all A N (fst ph) c Hc) as Hgt_c.
      pose proof (fresh_id_above_all A N (fst ph) d Hd) as Hgt_d.
      split; [|split; [|split]]; lia.
  Qed.

  (* Mirror of [canon_rename_id_of_wire_link] for [r2] wire links. *)
  Local Lemma canon_rename_id_of_wire_link_r2 (cc : connection A)
    (Hcc : In cc (ru_conn r2)) (l : port_ref * port_ref)
    (Hwl : wire_link A Ar N c d r2 cc = Some l)
    (Hcross : is_crossing_r2_conn cc = false)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    canon_rename l = l.
  Proof.
    destruct (wire_link_Some_char A Ar N c d r2 cc l Hwl)
      as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
    assert (Hnr1 : is_wire_bound_pos A Ar a b r1 qi = false).
    { unfold is_crossing_r2_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H1 | exact H2]. }
    assert (Hnr2 : is_wire_bound_pos A Ar a b r1 qj = false).
    { unfold is_crossing_r2_conn in Hcross. rewrite Hwl in Hcross.
      apply orb_false_iff in Hcross as [_ Hinc].
      unfold link_incident_wire_bound in Hinc.
      apply orb_false_iff in Hinc as [H1 H2].
      subst l. unfold mk_link in H1, H2. destruct (PortRefOrder.leb qi qj); simpl in H1, H2; [exact H2 | exact H1]. }
    assert (Hnab1 : fst qi <> a /\ fst qi <> b /\ fst qi <> c /\ fst qi <> d).
    { exact (resolve_ho_terminal_not_abcd_r2 _ _
               (bound_implies_wire_bound_of_noho_r2 _
                  (bound_port_is_bound_port _ _ c d (proj1 Hap_cd) i (proj1 (wire_pos_lt_r2 cc Hcc i j Hwp))) Hnoho)
               Hres1 Hnr1 Hnoho). }
    assert (Hnab2 : fst qj <> a /\ fst qj <> b /\ fst qj <> c /\ fst qj <> d).
    { exact (resolve_ho_terminal_not_abcd_r2 _ _
               (bound_implies_wire_bound_of_noho_r2 _
                  (bound_port_is_bound_port _ _ c d (proj1 Hap_cd) j (proj2 (wire_pos_lt_r2 cc Hcc i j Hwp))) Hnoho)
               Hres2 Hnr2 Hnoho). }
    assert (Hag1 : has_agent A N (fst qi)).
    { apply (resolve_ho_terminal_has_agent_r2 _ _ Hres1 Hnoho). }
    assert (Hag2 : has_agent A N (fst qj)).
    { apply (resolve_ho_terminal_has_agent_r2 _ _ Hres2 Hnoho). }
    subst l. destruct qi as [xi pi]; destruct qj as [xj pj].
    simpl in Hag1, Hag2, Hnab1, Hnab2.
    unfold canon_rename, cm_pair_link, mk_link.
    destruct (PortRefOrder.leb (xi, pi) (xj, pj)) eqn:Ele.
    - cbn [fst snd].
      rewrite (cm_fixes_agent xi Hag1 (proj1 Hnab1)
                 (proj1 (proj2 Hnab1)) (proj1 (proj2 (proj2 Hnab1)))
                 (proj2 (proj2 (proj2 Hnab1)))).
      rewrite (cm_fixes_agent xj Hag2 (proj1 Hnab2)
                 (proj1 (proj2 Hnab2)) (proj1 (proj2 (proj2 Hnab2)))
                 (proj2 (proj2 (proj2 Hnab2)))).
      rewrite Ele. reflexivity.
    - cbn [fst snd].
      rewrite (cm_fixes_agent xj Hag2 (proj1 Hnab2)
                 (proj1 (proj2 Hnab2)) (proj1 (proj2 (proj2 Hnab2)))
                 (proj2 (proj2 (proj2 Hnab2)))).
      rewrite (cm_fixes_agent xi Hag1 (proj1 Hnab1)
                 (proj1 (proj2 Hnab1)) (proj1 (proj2 (proj2 Hnab1)))
                 (proj2 (proj2 (proj2 Hnab1)))).
      destruct (PortRefOrder.leb_total (xi, pi) (xj, pj)) as [Hlt|Hgt].
      + rewrite Hlt in Ele. discriminate Ele.
      + rewrite Hgt. reflexivity.
  Qed.

  (* Mirror of [pred_iff_crossing] for [r2]. *)
  Local Lemma pred_iff_crossing_r2 (cc : connection A) (l : port_ref * port_ref)
    (Hwl : wire_link A Ar N c d r2 cc = Some l) :
    (negb (is_main_main_link a b l) && negb (link_incident_wire_bound A Ar a b r1 l) = true)
    <-> is_crossing_r2_conn cc = false.
  Proof.
    unfold is_crossing_r2_conn. rewrite Hwl. simpl.
    split.
    - intros H. apply andb_true_iff in H as [H1 H2].
      apply negb_true_iff in H1. apply negb_true_iff in H2.
      apply orb_false_iff. split; assumption.
    - intros H. apply orb_false_iff in H as [H1 H2].
      apply andb_true_iff. split; apply negb_true_iff; assumption.
  Qed.

  Local Lemma In_wire_links_of_Some_r2 (cc : connection A) (l : port_ref * port_ref)
    (Hcc : In cc (ru_conn r2)) (Hwl : wire_link A Ar N c d r2 cc = Some l) :
    In l wl2.
  Proof.
    unfold wl2, wire_links. apply In_In_remove_dup_links.
    apply in_flat_map. exists cc. split; [exact Hcc|].
    rewrite Hwl. simpl. left. reflexivity.
  Qed.

  Local Lemma wire_link_Some_of_In_wire_links_r2 (l : port_ref * port_ref)
    (Hl : In l wl2) :
    exists cc, In cc (ru_conn r2) /\ wire_link A Ar N c d r2 cc = Some l.
  Proof.
    unfold wl2, wire_links in Hl. apply In_remove_dup_links in Hl.
    apply in_flat_map in Hl as [cc [Hcc Hccx]].
    destruct (wire_link A Ar N c d r2 cc) eqn:Hwl.
    - simpl in Hccx. destruct Hccx as [Hlp|Hfalse]; [|destruct Hfalse].
      subst p. exists cc. split; [exact Hcc|exact Hwl].
    - simpl in Hccx. destruct Hccx.
  Qed.

  (* Mirror of [resolve_N_Some_of_scN2_Some] for [sc_N1]. *)
  Local Lemma resolve_N_Some_of_scN1_Some (n : nat) (p t : port_ref)
    (Hp : has_agent A N (fst p)) (Hpa : fst p <> a) (Hpb : fst p <> b)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n p = Some t)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    exists q : port_ref, resolve_wire_endpoint_ho A Ar N c d r2 n p = Some q.
  Proof.
    revert p t Hp Hpa Hpb Hres. induction n as [|n' IH]; intros p t Hp Hpa Hpb Hres.
    - simpl in Hres. discriminate Hres.
    - assert (Hbound_wire : forall e : port_ref,
        is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true ->
        is_wire_bound_pos A Ar a b r1 e = true).
      { intros e Hbnd. unfold is_bound_port in Hbnd.
        destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|] eqn:Hbp; [|discriminate Hbnd].
        destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
        - unfold is_wire_bound_pos. rewrite Hbp, Hcc.
          destruct (handoff_port A cc) as [pr|] eqn:Hho.
          + exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
            rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho.
          + destruct (find_some _ _ Hcc) as [_ Hcont].
            exact (handoff_port_None_wire A cc i Hcont Hho).
        - exfalso.
          destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 i
                      (bound_pos_of_Some_range (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e i Hbp))
            as [cc' [Hcc' _]]. rewrite Hcc' in Hcc. discriminate Hcc. }
      destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { assert (Hfe_sc : far_endpoint A sc_N1 p =
          (if is_wire_bound_pos A Ar a b r1 f then r1_jump f else Some (rw1e f))).
        { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres.
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb1.
        - (* [r1] jump: [f] is not [r2]-bound, so the [N] resolution stops at [f]. *)
          exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
          destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbd; [|reflexivity].
          exfalso.
          assert (Hbd1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f = true).
          { exact (wire_bound_implies_bound A Ar a b r1 f Hwb1). }
          destruct (r2bound_cd_port f Hbd) as [Hfc|Hfd]; simpl in *.
          + destruct (r1bound_ab_port f Hbd1) as [Hfa|Hfb]; simpl in *.
            * apply (proj1 Hdisj). rewrite <- Hfc. symmetry. exact Hfa.
            * apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfc. symmetry. exact Hfb.
          + destruct (r1bound_ab_port f Hbd1) as [Hfa|Hfb]; simpl in *.
            * apply (proj1 (proj2 Hdisj)). rewrite <- Hfd. symmetry. exact Hfa.
            * apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfd. symmetry. exact Hfb.
        - (* Plain rewired step. *)
          destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e f)) eqn:Hbd.
          + assert (Hg_eq : f = rw1e f). { exact (rw1e_r2bound_fixed f Hbd). }
            destruct (wire_partner_of A Ar c d r2 (rw1e f)) as [f'|] eqn:Hwp.
            * assert (Hwp_f : wire_partner_of A Ar c d r2 f = Some f').
              { rewrite Hg_eq. exact Hwp. }
              assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n' f' = Some t).
              { exact Hres. }
              assert (Hf'_wb : is_wire_bound_pos A Ar c d r2 f' = true).
              { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f'
                  (wire_partner_Some_is_wire_bound A Ar c d r2 f f' Hwp_f) Hwp_f). }
              assert (Hf'_cd : fst f' = c \/ fst f' = d).
              { exact (r2bound_cd_port f' (wire_bound_implies_bound A Ar c d r2 f' Hf'_wb)). }
              assert (Hf'_age : has_agent A N (fst f')).
              { destruct Hf'_cd as [Hq|Hq]; rewrite Hq; [exact Hc | exact Hd]. }
              assert (Hf'_na : fst f' <> a).
              { destruct Hf'_cd as [Hq|Hq]; rewrite Hq; apply not_eq_sym;
                [exact (proj1 Hdisj) | exact (proj1 (proj2 Hdisj))]. }
              assert (Hf'_nb : fst f' <> b).
              { destruct Hf'_cd as [Hq|Hq]; rewrite Hq; apply not_eq_sym;
                [exact (proj1 (proj2 (proj2 Hdisj))) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
              destruct (IH f' t Hf'_age Hf'_na Hf'_nb Hres') as [q Hq].
              exists q. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
              rewrite <- Hg_eq in Hbd. rewrite Hbd. rewrite Hwp_f. exact Hq.
            * simpl in Hres.
              destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e f)) as [i|] eqn:Hbp; simpl in Hres.
              { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc; simpl in Hres.
                { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                  { exfalso. destruct (find_some _ _ Hcc) as [Hcin _].
                    rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho. }
                  { discriminate Hres. } }
                { discriminate Hres. } }
              { discriminate Hres. }
          + assert (Hnb1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f = false).
            { destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f) eqn:Hba; [|reflexivity].
              rewrite (Hbound_wire f Hba) in Hwb1. discriminate Hwb1. }
            assert (Hrw : rw1e f = f). { exact (rw1e_id_of_not_bound f Hnb1). }
            exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
            destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbf; [|reflexivity].
            exfalso. rewrite Hrw in Hbd. rewrite Hbf in Hbd. discriminate Hbd. }
      { assert (Hfe_sc : far_endpoint A sc_N1 p = None).
        { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* HO existence form of [resolve_N_Some_of_scN1_Some], with no
     [Hnoho]: a hand-off in the [r2] step is witnessed in [N] by the
     [N]-freshened hand-off port, and a non-[r1]-wire-bound far
     endpoint [f] cannot be [r2]-bound unless [rw1e f] is, since a
     [c] or [d] port is fixed by [rw1e]. *)
  Local Lemma resolve_N_Some_of_scN1_Some_ho (n : nat) (p t : port_ref)
    (Hp : has_agent A N (fst p)) (Hpa : fst p <> a) (Hpb : fst p <> b)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n p = Some t) :
    exists q : port_ref, resolve_wire_endpoint_ho A Ar N c d r2 n p = Some q.
  Proof.
    revert p t Hp Hpa Hpb Hres. induction n as [|n' IH]; intros p t Hp Hpa Hpb Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [f|] eqn:Hfe.
      { assert (Hfe_sc : far_endpoint A sc_N1 p =
          (if is_wire_bound_pos A Ar a b r1 f then r1_jump f else Some (rw1e f))).
        { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres.
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hwb1.
        - (* [r1] jump: [f] is not [r2]-bound, so the [N] resolution stops at [f]. *)
          exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
          destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbd; [|reflexivity].
          exfalso.
          assert (Hbd1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b f = true).
          { exact (wire_bound_implies_bound A Ar a b r1 f Hwb1). }
          destruct (r2bound_cd_port f Hbd) as [Hfc|Hfd]; simpl in *.
          + destruct (r1bound_ab_port f Hbd1) as [Hfa|Hfb]; simpl in *.
            * apply (proj1 Hdisj). rewrite <- Hfc. symmetry. exact Hfa.
            * apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfc. symmetry. exact Hfb.
          + destruct (r1bound_ab_port f Hbd1) as [Hfa|Hfb]; simpl in *.
            * apply (proj1 (proj2 Hdisj)). rewrite <- Hfd. symmetry. exact Hfa.
            * apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfd. symmetry. exact Hfb.
        - (* Plain rewired step. *)
          destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e f)) eqn:Hbd.
          + assert (Hg_eq : f = rw1e f). { exact (rw1e_r2bound_fixed f Hbd). }
            destruct (wire_partner_of A Ar c d r2 (rw1e f)) as [f'|] eqn:Hwp.
            * assert (Hwp_f : wire_partner_of A Ar c d r2 f = Some f').
              { rewrite Hg_eq. exact Hwp. }
              assert (Hres' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n' f' = Some t).
              { exact Hres. }
              assert (Hf'_wb : is_wire_bound_pos A Ar c d r2 f' = true).
              { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 f f'
                  (wire_partner_Some_is_wire_bound A Ar c d r2 f f' Hwp_f) Hwp_f). }
              assert (Hf'_cd : fst f' = c \/ fst f' = d).
              { exact (r2bound_cd_port f' (wire_bound_implies_bound A Ar c d r2 f' Hf'_wb)). }
              assert (Hf'_age : has_agent A N (fst f')).
              { destruct Hf'_cd as [Hq|Hq]; rewrite Hq; [exact Hc | exact Hd]. }
              assert (Hf'_na : fst f' <> a).
              { destruct Hf'_cd as [Hq|Hq]; rewrite Hq; apply not_eq_sym;
                [exact (proj1 Hdisj) | exact (proj1 (proj2 Hdisj))]. }
              assert (Hf'_nb : fst f' <> b).
              { destruct Hf'_cd as [Hq|Hq]; rewrite Hq; apply not_eq_sym;
                [exact (proj1 (proj2 (proj2 Hdisj))) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
              destruct (IH f' t Hf'_age Hf'_na Hf'_nb Hres') as [q Hq].
              exists q. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
              rewrite <- Hg_eq in Hbd. rewrite Hbd. rewrite Hwp_f. exact Hq.
            * simpl in Hres.
              destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e f)) as [i|] eqn:Hbp; simpl in Hres.
              { destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc; simpl in Hres.
                { destruct (handoff_port A cc) as [pr|] eqn:Hho; simpl in Hres.
                  { exists (freshen_pr A N pr).
                    unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl.
                    rewrite <- Hg_eq in Hbd. rewrite <- Hg_eq in Hwp. rewrite <- Hg_eq in Hbp.
                    rewrite Hbd. rewrite Hwp. rewrite Hbp. rewrite Hcc. rewrite Hho. reflexivity. }
                  { discriminate Hres. } }
                { discriminate Hres. } }
              { discriminate Hres. }
          + assert (Hnb2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f = false).
            { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d f) eqn:Hbf; [|reflexivity].
              exfalso.
              destruct (r2bound_cd_port f Hbf) as [Hfc|Hfd].
              - assert (Hrw : rw1e f = f).
                { destruct f as [fx fp]. simpl in Hfc. subst fx. unfold rw1e.
                  apply rewire_endpoint_fixed; apply not_eq_sym;
                  [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
                rewrite Hrw in Hbd. rewrite Hbf in Hbd. discriminate Hbd.
              - assert (Hrw : rw1e f = f).
                { destruct f as [fx fp]. simpl in Hfd. subst fx. unfold rw1e.
                  apply rewire_endpoint_fixed; apply not_eq_sym;
                  [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
                rewrite Hrw in Hbd. rewrite Hbf in Hbd. discriminate Hbd. }
            exists f. unfold resolve_wire_endpoint_ho. simpl. rewrite Hfe. simpl. rewrite Hnb2. reflexivity. }
      { assert (Hfe_sc : far_endpoint A sc_N1 p = None).
        { rewrite (sc_far_endpoint_sym p Hp Hpa Hpb). rewrite Hfe. reflexivity. }
        simpl in Hres. rewrite Hfe_sc in Hres. simpl in Hres. discriminate Hres. }
  Qed.

  (* The non-crossing part of [wl2p] by [r2] crossing status, mirroring
     [wl1p_nc]. *)
  Local Definition wl2p_raw_nc :=
    flat_map (fun cc : connection A =>
      match is_crossing_r2_conn cc, wire_link A Ar sc_N1 c d r2 cc with
      | false, Some l => l :: nil
      | _, _ => nil
      end) (ru_conn r2).
  Local Definition wl2p_nc := remove_dup_links wl2p_raw_nc.

  (* Mirror of [wl1p_raw_x] for [r2]: the crossing part of [wl2p]. *)
  Local Definition wl2p_raw_x :=
    flat_map (fun cc : connection A =>
      match is_crossing_r2_conn cc, wire_link A Ar sc_N1 c d r2 cc with
      | true, Some l => l :: nil
      | _, _ => nil
      end) (ru_conn r2).
  Local Definition wl2p_x := remove_dup_links wl2p_raw_x.

  (* Raw partition: splitting a [flat_map] by a boolean predicate on the
     connection gives a permutation of the unsplit [flat_map]. *)
  Local Lemma wl_partition_raw
    (pb : connection A -> bool) (pf : connection A -> option (port_ref * port_ref))
    (cs : list (connection A)) :
    Permutation
      (flat_map (fun cc : connection A =>
        match pb cc, pf cc with
        | false, Some l => l :: nil
        | _, _ => nil
        end) cs ++
       flat_map (fun cc : connection A =>
        match pb cc, pf cc with
        | true, Some l => l :: nil
        | _, _ => nil
        end) cs)
      (flat_map (fun cc : connection A =>
        match pf cc with
        | Some l => l :: nil
        | None => nil
        end) cs).
  Proof.
    induction cs as [|cc cs IH]; simpl.
    - apply Permutation_refl.
    - destruct (pb cc) eqn:Hpb; destruct (pf cc) eqn:Hpf; simpl.
      + eapply Permutation_trans.
        * apply (Permutation_sym (Permutation_middle _ _ p)).
        * apply Permutation_cons; [reflexivity | exact IH].
      + exact IH.
      + apply Permutation_cons; [reflexivity | exact IH].
      + exact IH.
  Qed.

  (* Deduplication commutes with [++] on disjoint lists (as sets): the
     deduplicated concatenation is a permutation of the concatenation of
     the deduplications. *)
  Local Lemma remove_dup_links_app_disjoint
    (xs ys : list (port_ref * port_ref)) :
    (forall l : port_ref * port_ref, In l xs -> ~ In l ys) ->
    Permutation (remove_dup_links xs ++ remove_dup_links ys)
                (remove_dup_links (xs ++ ys)).
  Proof.
    intro Hdisj'.
    apply NoDup_Permutation.
    - apply NoDup_app.
      + apply NoDup_remove_dup_links.
      + apply NoDup_remove_dup_links.
      + intros l Hl Hyl. apply (In_remove_dup_links l xs) in Hl.
        apply (In_remove_dup_links l ys) in Hyl. exact (Hdisj' l Hl Hyl).
    - apply NoDup_remove_dup_links.
    - intro l. split.
      + intro Hl. apply in_app_or in Hl. destruct Hl as [Hl|Hl].
        * apply (In_remove_dup_links l xs) in Hl.
          apply (In_In_remove_dup_links l (xs ++ ys)). apply in_or_app. left. exact Hl.
        * apply (In_remove_dup_links l ys) in Hl.
          apply (In_In_remove_dup_links l (xs ++ ys)). apply in_or_app. right. exact Hl.
      + intro Hl. apply (In_remove_dup_links l (xs ++ ys)) in Hl.
        apply in_app_or in Hl. destruct Hl as [Hl|Hl].
        * apply in_or_app. left. apply (In_In_remove_dup_links l xs). exact Hl.
        * apply in_or_app. right. apply (In_In_remove_dup_links l ys). exact Hl.
  Qed.

  (* The non-crossing half of [sc_wl_B], under [Hnoho]: renaming the
     non-crossing [r2] wire links of [sc_N1] gives exactly the filtered
     [r2] wire links of [N] (as [cwl2s]). *)
  Local Lemma sc_wl_B_nc
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None) :
    Permutation (map canon_rename wl2p_nc) cwl2s.
  Proof.
    assert (Hid : forall cc : connection A, In cc (ru_conn r2) ->
             is_crossing_r2_conn cc = false ->
             forall l : port_ref * port_ref,
             wire_link A Ar sc_N1 c d r2 cc = Some l ->
             wire_link A Ar N c d r2 cc = Some l).
    { intros cc Hcc Hcross l Hwl1.
      destruct (wire_link A Ar N c d r2 cc) as [l0|] eqn:HwlN.
      - assert (Hwl1' : wire_link A Ar sc_N1 c d r2 cc = Some l0).
        { exact (wire_link_scN1_eq_of_N cc Hcc l0 HwlN Hcross Hnoho). }
        rewrite Hwl1 in Hwl1'. injection Hwl1' as Hll. subst l. reflexivity.
      - exfalso.
        destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc l Hwl1)
          as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
        assert (Hfst_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = c \/
                         fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = d).
        { unfold bound_port_of_pos. destruct (i <? Ar (fst (ru_lhs r2))); simpl; auto. }
        assert (Hfst_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = c \/
                         fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = d).
        { unfold bound_port_of_pos. destruct (j <? Ar (fst (ru_lhs r2))); simpl; auto. }
        assert (Hag_i : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i))).
        { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; unfold has_agent; [rewrite Hol3 | rewrite Hol4]; discriminate. }
        assert (Hag_j : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j))).
        { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; unfold has_agent; [rewrite Hol3 | rewrite Hol4]; discriminate. }
        assert (Hne_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> a /\
                        fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> b).
        { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; split; apply not_eq_sym.
          - exact (proj1 Hdisj). - exact (proj1 (proj2 (proj2 Hdisj))).
          - exact (proj1 (proj2 Hdisj)). - exact (proj2 (proj2 (proj2 Hdisj))). }
        assert (Hne_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) <> a /\
                        fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) <> b).
        { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; split; apply not_eq_sym.
          - exact (proj1 Hdisj). - exact (proj1 (proj2 (proj2 Hdisj))).
          - exact (proj1 (proj2 Hdisj)). - exact (proj2 (proj2 (proj2 Hdisj))). }
        destruct (resolve_N_Some_of_scN1_Some _ _ _ Hag_i (proj1 Hne_i) (proj2 Hne_i) Hres1 Hnoho)
          as [q1 Hq1].
        destruct (resolve_N_Some_of_scN1_Some _ _ _ Hag_j (proj1 Hne_j) (proj2 Hne_j) Hres2 Hnoho)
          as [q2 Hq2].
        unfold wire_link in HwlN. rewrite Hwp, Hq1, Hq2 in HwlN.
        discriminate HwlN. }
    assert (Hmap : map canon_rename wl2p_nc = wl2p_nc).
    { transitivity (map (fun l : port_ref * port_ref => l) wl2p_nc).
      - apply map_ext_in. intros x Hx.
        unfold wl2p_nc in Hx. apply In_remove_dup_links in Hx.
        unfold wl2p_raw_nc in Hx. apply in_flat_map in Hx as [cc [Hcc Hccx]].
        destruct (is_crossing_r2_conn cc) eqn:Hcross; [simpl in Hccx; destruct Hccx|].
        destruct (wire_link A Ar sc_N1 c d r2 cc) as [l|] eqn:Hwl1;
          [|simpl in Hccx; destruct Hccx].
        simpl in Hccx. destruct Hccx as [Hlx|Hfalse]; [|destruct Hfalse]. subst l.
        exact (canon_rename_id_of_wire_link_r2 cc Hcc x (Hid cc Hcc Hcross x Hwl1) Hcross Hnoho).
      - apply map_id. }
    assert (Hmap2 : cwl2s =
             filter (fun l : port_ref * port_ref =>
               negb (is_main_main_link a b l)
               && negb (link_incident_wire_bound A Ar a b r1 l)) wl2).
    { unfold cwl2s.
      transitivity (map (fun l : port_ref * port_ref => l) (filter
        (fun l : port_ref * port_ref =>
           negb (is_main_main_link a b l)
           && negb (link_incident_wire_bound A Ar a b r1 l)) wl2)).
      - apply map_ext_in. intros l Hl.
        apply filter_In in Hl as [Hl_wl2 Hpred].
        destruct (wire_link_Some_of_In_wire_links_r2 l Hl_wl2) as [cc [Hcc Hwl]].
        exact (crw1'_id_of_noho l (wire_link_canonical A Ar N c d r2 cc l Hwl) Hnoho).
      - apply map_id. }
    rewrite Hmap, Hmap2.
    apply NoDup_Permutation.
    - unfold wl2p_nc. apply NoDup_remove_dup_links.
    - apply NoDup_filter. unfold wl2. apply NoDup_remove_dup_links.
    - intros x. split.
      + intros Hx. unfold wl2p_nc in Hx. apply In_remove_dup_links in Hx.
        unfold wl2p_raw_nc in Hx. apply in_flat_map in Hx as [cc [Hcc Hccx]].
        destruct (is_crossing_r2_conn cc) eqn:Hcross; [simpl in Hccx; destruct Hccx|].
        destruct (wire_link A Ar sc_N1 c d r2 cc) as [l|] eqn:Hwl1;
          [|simpl in Hccx; destruct Hccx].
        simpl in Hccx. destruct Hccx as [Hlx|Hfalse]; [|destruct Hfalse]. subst l.
        apply filter_In. split.
        * apply (In_wire_links_of_Some_r2 cc x Hcc (Hid cc Hcc Hcross x Hwl1)).
        * apply (proj2 (pred_iff_crossing_r2 cc x (Hid cc Hcc Hcross x Hwl1))). exact Hcross.
      + intros Hx. apply filter_In in Hx as [Hx_wl2 Hpred].
        destruct (wire_link_Some_of_In_wire_links_r2 x Hx_wl2) as [cc [Hcc Hwl]].
        assert (Hcross : is_crossing_r2_conn cc = false).
        { apply (proj1 (pred_iff_crossing_r2 cc x Hwl)). exact Hpred. }
        assert (Hwl1 : wire_link A Ar sc_N1 c d r2 cc = Some x).
        { exact (wire_link_scN1_eq_of_N cc Hcc x Hwl Hcross Hnoho). }
        unfold wl2p_nc. apply In_In_remove_dup_links.
        unfold wl2p_raw_nc. apply in_flat_map. exists cc. split; [exact Hcc|].
        rewrite Hcross, Hwl1. simpl. left. reflexivity.
  Qed.

  (* Cross-resolution commutation, under no hand-off in either rule and
     [a,b] in the [comm_map] identity block. The [sc_N2] [r1]-resolution
     of an [r1]-wire-bound [f] whose [r1] jump lands on an [r2]-wire-bound
     [j] agrees, up to [comm_map] on the agent id, with the [sc_N1]
     [r2]-resolution of [j]: both are the combined terminal [e] of [f]
     (via [comb_filter_r1_term] / [comb_filter_r2_term] and the
     commonality lemma [comb_commonality_r1_jump]). *)
  Local Lemma cross_resolve_comm_noho (f t j : port_ref)
    (Hf : is_wire_bound_pos A Ar a b r1 f = true)
    (Hjump : r1_jump f = Some j)
    (Hcross : is_wire_bound_pos A Ar c d r2 j = true)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f = Some t)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None)
    (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 j
      = Some (comm_map sc_M sc_M1 sc_M2 (fst t), snd t).
  Proof.
    assert (Hfab : fst f = a \/ fst f = b). { exact (r1bound_ab_port f (wire_bound_implies_bound A Ar a b r1 f Hf)). }
    assert (Hage_f : has_agent A N (fst f)). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Ha. } { exact Hb. } }
    assert (Hpc_f : fst f <> c). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact (proj1 Hdisj). } { exact (proj1 (proj2 (proj2 Hdisj))). } }
    assert (Hpd_f : fst f <> d). { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact (proj1 (proj2 Hdisj)). } { exact (proj2 (proj2 (proj2 Hdisj))). } }
    destruct (comb_resolve_exists_of_scN2_resolve sc_bb1 f t Hage_f Hpc_f Hpd_f Hres) as [[B [e Hcomb]]|[Hfresh1|Hfresh2]].
    { assert (Hte : t = e).
      { destruct (comb_filter_r1_term B f e Hcomb) as [Hnil|Hex1].
        { exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
          destruct (filter_comb_walk_head_is_start_r1 (S B') f Hf (comb_walk_S_nonnil B' f)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil. discriminate Hnil. }
        destruct Hex1 as [h [tl [last [Hfilt [Htc1 [Hlast1 [Hstep1 Hfe1]]]]]]].
        assert (Hh_f : h = f).
        { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
          destruct (filter_comb_walk_head_is_start_r1 (S B') f Hf (comb_walk_S_nonnil B' f)) as [h0 [tl0 [Hfilt0 Hh0]]].
          rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
        subst h.
        destruct (resolve_ho_gives_t_chain A Ar sc_N2 a b r1 Hc1 sc_bb1 f t Hres) as [tl2 [bterm [Htc2 [Hlast2 Hfe_or]]]].
        destruct Hfe_or as [[Hfe2 Hnb2]|[fh [i [cc [ph Hbody]]]]].
        { assert (Hstep2 : t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) bterm = None).
          { unfold t_step. rewrite Hfe2. rewrite Hnb2. reflexivity. }
          assert (Hlast_eq : last = bterm).
          { exact (t_chain_terminal_unique A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) f (f :: tl) (f :: tl2) last bterm Htc1 Htc2 Hlast1 Hstep1 Hlast2 Hstep2). }
          assert (Htrw : t = rw2'e e).
          { rewrite Hlast_eq in Hfe1. rewrite Hfe1 in Hfe2. injection Hfe2 as Ht. symmetry. exact Ht. }
          rewrite Htrw.
          apply (rw2e_id_of_not_bound e). exact (proj2 (comb_terminal_unbound_of_noho B f e Hcomb Hnoho)). }
        { destruct Hbody as [Hf1 [Hib1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 _]]]]]]].
          exfalso. rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin1) in Hho1. discriminate Hho1. }
      }
      destruct (comb_commonality_r1_jump f e j B Hcomb Hjump Hcross) as [B' Hcomb_j].
      assert (Hjcd : fst j = c \/ fst j = d). { exact (r2bound_cd_port j (wire_bound_implies_bound A Ar c d r2 j Hcross)). }
      assert (Hage_j : has_agent A N (fst j)). { destruct Hjcd as [Hq|Hq]; rewrite Hq. { exact Hc. } { exact Hd. } }
      assert (He_agent : has_agent A N (fst e)). { exact (comb_resolve_result_in_N B' j Hage_j e Hcomb_j). }
      destruct (comb_filter_r2_term B' j e Hcomb_j) as [Hnil2|Hex2].
      { exfalso. destruct B' as [|B'']. { simpl in Hcomb_j. discriminate Hcomb_j. }
        destruct (filter_comb_walk_head_is_start_r2 (S B'') j Hcross (comb_walk_S_nonnil B'' j)) as [h [tl [Hfilt _]]]. rewrite Hfilt in Hnil2. discriminate Hnil2. }
      destruct Hex2 as [h2 [tl2 [last2 [Hfilt2 [Htc2 [Hlast2 [Hstep2 Hfe2]]]]]]].
      assert (Hh2_j : h2 = j).
      { destruct B' as [|B'']. { simpl in Hcomb_j. discriminate Hcomb_j. }
        destruct (filter_comb_walk_head_is_start_r2 (S B'') j Hcross (comb_walk_S_nonnil B'' j)) as [h0 [tl0 [Hfilt0 Hh0]]].
        rewrite Hfilt0 in Hfilt2. injection Hfilt2 as Hh _. symmetry in Hh. rewrite Hh0 in Hh. symmetry. symmetry. exact Hh. }
      subst h2.
      assert (Hnb1_e : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false). { exact (proj1 (comb_terminal_unbound_of_noho B f e Hcomb Hnoho)). }
      assert (Hnb2_e : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false). { exact (proj2 (comb_terminal_unbound_of_noho B f e Hcomb Hnoho)). }
      assert (Hrwe1 : rw1e e = e). { exact (rw1e_id_of_not_bound e Hnb1_e). }
      rewrite Hrwe1 in Hfe2.
      assert (Hlen : length (j :: tl2) <= sc_bb2).
      { unfold sc_bb2. exact (t_chain_terminating_len_bound A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) (proj1 Hap_cd) Hc2 j (j :: tl2) last2 Htc2 Hlast2 Hstep2 Hcross). }
      assert (Hres_j : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 j = Some e).
      { exact (t_chain_terminating_resolves_ho A Ar sc_N1 c d r2 sc_bb2 j last2 (j :: tl2) e Htc2 Hlast2 Hstep2 Hfe2 Hnb2_e Hlen). }
      assert (Hpair : (comm_map sc_M sc_M1 sc_M2 (fst e), snd e) = e).
      { destruct e as [x p]. simpl. f_equal. exact (comm_map_fixes_agent_ab x He_agent HabM1). }
      rewrite Hte. rewrite Hpair. exact Hres_j. }
    unfold is_fresh_handoff_target in Hfresh1. destruct Hfresh1 as [pr [[cc [Hcin Hho]] _]]. rewrite (Hnoho r1 (or_introl eq_refl) cc Hcin) in Hho. discriminate Hho.
    unfold is_fresh_handoff_target in Hfresh2. destruct Hfresh2 as [pr [[cc [Hcin Hho]] _]]. rewrite (Hnoho r2 (or_intror eq_refl) cc Hcin) in Hho. discriminate Hho.
  Qed.

  (* Match form of [cross_resolve_comm_noho], as in the C1 statement of
     tasks/proof_notes/93/S1/proof-plan.md. *)
  Local Lemma cross_resolve_comm_noho_match (f t : port_ref)
    (Hf : is_wire_bound_pos A Ar a b r1 f = true)
    (Hjump : r1_jump f <> None)
    (Hcross : is_wire_bound_pos A Ar c d r2
               (match r1_jump f with Some x => x | None => f end) = true)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f = Some t)
    (Hnoho : forall r : Rule A, (r = r1 \/ r = r2) ->
              forall cc : connection A, In cc (ru_conn r) -> handoff_port A cc = None)
    (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
    resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2
        (match r1_jump f with Some x => x | None => f end)
      = Some (comm_map sc_M sc_M1 sc_M2 (fst t), snd t).
  Proof.
    destruct (r1_jump f) as [j|] eqn:Hjump_eq; simpl in *.
    { exact (cross_resolve_comm_noho f t j Hf Hjump_eq Hcross Hres Hnoho HabM1). }
    { exfalso. apply Hjump. reflexivity. }
  Qed.

  (* Hand-off form of the cross-resolution commutation: the [sc_N2]
     [r1]-resolution of [f] is the [comm_map]-image of the [sc_N1]
     [r2]-resolution of its jump [j]. The combined walk from [j]
     reaches a terminal [e] which is also the combined terminal of
     [f]; the strong converses then evaluate both one-step rewires on
     [e], and [comm_map] either fixes [e] (unbound on both sides) or
     shifts exactly one freshening base (hand-off on one side). *)
  Local Lemma cross_resolve_comm_ho (f j t : port_ref)
    (Hf : is_wire_bound_pos A Ar a b r1 f = true)
    (Hjump : r1_jump f = Some j)
    (Hcross : is_wire_bound_pos A Ar c d r2 j = true)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 j = Some t) :
  resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f
    = Some (comm_map sc_M sc_M1 sc_M2 (fst t), snd t).
  Proof.
    assert (Hjcd : fst j = c \/ fst j = d).
    { exact (r2bound_cd_port j (wire_bound_implies_bound A Ar c d r2 j Hcross)). }
    assert (Hage_j : has_agent A N (fst j)).
    { destruct Hjcd as [Hq|Hq]; rewrite Hq. { exact Hc. } { exact Hd. } }
    assert (Hpc_j : fst j <> a).
    { destruct Hjcd as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 Hdisj).
      - apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
    assert (Hpd_j : fst j <> b).
    { destruct Hjcd as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))).
      - apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
    destruct (comb_resolve_exists_of_scN1_resolve sc_bb2 j t Hage_j Hpc_j Hpd_j Hres)
      as [[B [e Hcomb]] | [Hfresh1 | Hfresh2]].
    - destruct (comb_commonality_r1_jump_rev f e j B Hjump Hcross Hcomb) as [B' Hcomb_f].
      destruct (scN2_res_of_comb_ho_strong f e B' Hf Hcomb_f)
        as [[Hnb1 Hres_f] | [pr1 [i1 [cc1 [Hbd1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hres_f]]]]]]]]]].
      + destruct (scN1_res_of_comb_ho_strong j e B Hcross Hcomb)
          as [[Hnb2 Hres_j] | [pr2 [i2 [cc2 [Hbd2 [Hwp2 [Hbp2 [Hcc2 [Hcin2 [Hho2 Hres_j]]]]]]]]]].
        * (* both unbound: [t = e] and [comm_map] fixes [fst e] *)
          assert (Heq_rw : rw1e e = t).
          { rewrite Hres_j in Hres. injection Hres as Heq. exact Heq. }
          rewrite (rw1e_id_of_not_bound e Hnb1) in Heq_rw.
          assert (Hte : t = e). { symmetry. exact Heq_rw. }
          assert (He_agent : has_agent A N (fst e)).
          { exact (comb_resolve_result_in_N B j Hage_j e Hcomb). }
          destruct (comb_terminal_not_abcd B j e Hcomb (or_intror Hcross) Hnb1 Hnb2 He_agent)
            as [Hna [Hnb [Hnc Hnd]]].
          assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fst e) = fst e).
          { exact (cm_fixes_agent (fst e) He_agent Hna Hnb Hnc Hnd). }
          rewrite Hres_f. rewrite (rw2e_id_of_not_bound e Hnb2). rewrite Hte. rewrite Hcm.
          destruct e as [x p]. reflexivity.
        * (* [r2]-bound hand-off, [r1]-unbound *)
          assert (Hte : t = freshen_pr A sc_N1 pr2).
          { rewrite Hres_j in Hres. injection Hres as Heq. symmetry. exact Heq. }
          assert (Hrw : rw2'e e = freshen_pr A N pr2).
          { exact (rw2e_fresh_of_handoff e pr2 i2 cc2 Hbp2 Hcc2 Hcin2 Hho2 Hwp2). }
          rewrite Hres_f. rewrite Hrw. rewrite Hte. unfold freshen_pr. simpl.
          rewrite (cm_fresh2p (fst pr2)). reflexivity.
      + destruct (scN1_res_of_comb_ho_strong j e B Hcross Hcomb)
          as [[Hnb2 Hres_j] | [pr2 [i2 [cc2 [Hbd2 [Hwp2 [Hbp2 [Hcc2 [Hcin2 [Hho2 Hres_j]]]]]]]]]].
        * (* [r1]-bound hand-off, [r2]-unbound *)
          assert (Hte : t = freshen_pr A N pr1).
          { assert (Heq_rw : rw1e e = t).
            { rewrite Hres_j in Hres. injection Hres as Heq. exact Heq. }
            rewrite (rw1e_fresh_of_handoff e pr1 i1 cc1 Hbp1 Hcc1 Hcin1 Hho1 Hwp1) in Heq_rw.
            symmetry. exact Heq_rw. }
          assert (Hcm1 : comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst pr1))
                         = fresh_id A sc_N2 (fst pr1)).
          { apply cm_fresh1. exact (handoff_in_rhs i1 cc1 Hcc1 pr1 Hho1). }
          rewrite Hres_f. rewrite Hte. unfold freshen_pr. simpl. rewrite Hcm1. reflexivity.
        * (* both bound: impossible by disjointness *)
          exfalso.
          destruct (r1bound_ab_port e Hbd1) as [Hab|Hab];
            destruct (r2bound_cd_port e Hbd2) as [Hcd|Hcd].
          -- apply (proj1 Hdisj). rewrite <- Hab. exact Hcd.
          -- apply (proj1 (proj2 Hdisj)). rewrite <- Hab. exact Hcd.
          -- apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hab. exact Hcd.
          -- apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hab. exact Hcd.
    - destruct Hfresh1 as [pr [B [pre [bl [g [i [cc [Hwalk [Hfar [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]]]]]]]]].
      exfalso. exact (wire_bound_partner_not_None c d r2 g i cc Hwb Hwp Hbp Hcc).
    - destruct Hfresh2 as [pr [B [pre [bl [g [i [cc [Hwalk [Hfar [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]]]]]]]]].
      exfalso. exact (wire_bound_partner_not_None a b r1 g i cc Hwb Hwp Hbp Hcc).
  Qed.

  (* Shared endpoint lemma for the HO crossing bridges: two starts
     [p1] ([r1]-wire-bound) and [p2] ([r2]-wire-bound) with the same
     combined terminal [e] resolve in [sc_N2] / [sc_N1] to endpoints
     related by [comm_map] on the agent component. *)
  Local Lemma scN1_scN2_terminal_comm_map (p1 p2 e : port_ref) (B1 B2 : nat)
      (Hp1 : is_wire_bound_pos A Ar a b r1 p1 = true)
      (Hp2 : is_wire_bound_pos A Ar c d r2 p2 = true)
      (Hcomb1 : comb_resolve B1 p1 = Some e)
      (Hcomb2 : comb_resolve B2 p2 = Some e) :
    exists t1 t2,
      resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p1 = Some t1 /\
      resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p2 = Some t2 /\
      (comm_map sc_M sc_M1 sc_M2 (fst t2), snd t2) = t1.
  Proof.
    destruct (scN2_res_of_comb_ho_strong p1 e B1 Hp1 Hcomb1) as [[Hnb1 Hres1] | [pr1 [i1 [cc1 [Hbd1 [Hwp1 [Hbp1 [Hcc1 [Hcin1 [Hho1 Hres1]]]]]]]]]]; destruct (scN1_res_of_comb_ho_strong p2 e B2 Hp2 Hcomb2) as [[Hnb2 Hres2] | [pr2 [i2 [cc2 [Hbd2 [Hwp2 [Hbp2 [Hcc2 [Hcin2 [Hho2 Hres2]]]]]]]]]].
    - (* both unbound *)
      assert (Hage_p1 : has_agent A N (fst p1)).
      { destruct (r1bound_ab_port p1 (wire_bound_implies_bound A Ar a b r1 p1 Hp1)) as [Hq|Hq]; rewrite Hq; [exact Ha|exact Hb]. }
      assert (He_agent : has_agent A N (fst e)).
      { exact (comb_resolve_result_in_N B1 p1 Hage_p1 e Hcomb1). }
      destruct (comb_terminal_not_abcd B1 p1 e Hcomb1 (or_introl Hp1) Hnb1 Hnb2 He_agent) as [Hna [Hnb [Hnc Hnd]]].
      exists (rw2'e e), (rw1e e). split; [exact Hres1|]. split; [exact Hres2|].
      rewrite (rw2e_id_of_not_bound e Hnb2). rewrite (rw1e_id_of_not_bound e Hnb1).
      assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fst e) = fst e).
      { exact (cm_fixes_agent (fst e) He_agent Hna Hnb Hnc Hnd). }
      destruct e as [x p]. simpl. simpl in Hcm. rewrite Hcm. reflexivity.
    - (* r1-unbound, r2-bound hand-off *)
      exists (rw2'e e), (freshen_pr A sc_N1 pr2). split; [exact Hres1|]. split; [exact Hres2|].
      assert (Hrw : rw2'e e = freshen_pr A N pr2).
      { exact (rw2e_fresh_of_handoff e pr2 i2 cc2 Hbp2 Hcc2 Hcin2 Hho2 Hwp2). }
      rewrite Hrw. unfold freshen_pr. simpl. rewrite (cm_fresh2p (fst pr2)). reflexivity.
    - (* r1-bound hand-off, r2-unbound *)
      exists (freshen_pr A sc_N2 pr1), (rw1e e). split; [exact Hres1|]. split; [exact Hres2|].
      assert (Hrw : rw1e e = freshen_pr A N pr1).
      { exact (rw1e_fresh_of_handoff e pr1 i1 cc1 Hbp1 Hcc1 Hcin1 Hho1 Hwp1). }
      rewrite Hrw. unfold freshen_pr. simpl.
      assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst pr1)) = fresh_id A sc_N2 (fst pr1)).
      { apply cm_fresh1. exact (handoff_in_rhs i1 cc1 Hcc1 pr1 Hho1). }
      rewrite Hcm. reflexivity.
    - (* both bound: impossible by disjointness *)
      exfalso.
      destruct (r1bound_ab_port e Hbd1) as [Hab|Hab];
        destruct (r2bound_cd_port e Hbd2) as [Hcd|Hcd].
      + apply (proj1 Hdisj). rewrite <- Hab. exact Hcd.
      + apply (proj1 (proj2 Hdisj)). rewrite <- Hab. exact Hcd.
      + apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hab. exact Hcd.
      + apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hab. exact Hcd.
  Qed.

  (* Strengthened form of [bridge_r1_x_of_one_crossing_ho]: the
     resulting [cc1] is crossing. Its [N]-link resolves [jN] in one
     step to the [r2]-wire-bound far endpoint [bterm] of the
     [r2]-resolution chain from [p1] (so the link is incident to an
     [r2]-wire-bound port), and [g] via [resolve_N_Some_of_scN2_Some_ho]. *)
  Local Lemma bridge_r1_x_of_one_crossing_ho_crossing (cc2 : connection A)
    (p1 p2 qi qj jN : port_ref)
    (Hcc2 : In cc2 (ru_conn r2))
    (Hwp12 : wire_partner_of A Ar c d r2 p1 = Some p2)
    (Hres_sc_1 : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p1 = Some qi)
    (Hres_sc_2 : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p2 = Some qj)
    (Hres_N_1 : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 p1 = Some jN)
    (Hcross : is_wire_bound_pos A Ar a b r1 jN = true) :
    exists cc1, In cc1 (ru_conn r1) /\ is_crossing_r1_conn cc1 = true /\
      wire_link A Ar sc_N2 a b r1 cc1 = Some (canon_rename (mk_link qi qj)).
  Proof.
    set (ci := p1).
    set (cj := p2).
    assert (Hwp_ci : wire_partner_of A Ar c d r2 ci = Some cj).
    { exact Hwp12. }
    assert (Hwp_cj : wire_partner_of A Ar c d r2 cj = Some ci).
    { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ Hwp_ci). }
    assert (Hwb_i : is_wire_bound_pos A Ar c d r2 ci = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_ci). }
    assert (Hwb_j : is_wire_bound_pos A Ar c d r2 cj = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_cj). }
    assert (Hage_ci : has_agent A N (fst ci)).
    { destruct (is_wire_bound_pos_cd ci Hwb_i) as [Hq|Hq]; rewrite Hq; [exact Hc|exact Hd]. }
    assert (Hcia : fst ci <> a).
    { destruct (is_wire_bound_pos_cd ci Hwb_i) as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 Hdisj).
      - apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
    assert (Hcib : fst ci <> b).
    { destruct (is_wire_bound_pos_cd ci Hwb_i) as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))).
      - apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
    assert (Hage_cj : has_agent A N (fst cj)).
    { destruct (is_wire_bound_pos_cd cj Hwb_j) as [Hq|Hq]; rewrite Hq; [exact Hc|exact Hd]. }
    assert (Hcja : fst cj <> a).
    { destruct (is_wire_bound_pos_cd cj Hwb_j) as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 Hdisj).
      - apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
    assert (Hcjb : fst cj <> b).
    { destruct (is_wire_bound_pos_cd cj Hwb_j) as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))).
      - apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
    assert (Hcomb_ci_ex : exists B e, comb_resolve B ci = Some e).
    { destruct (comb_resolve_exists_of_scN1_resolve sc_bb2 ci qi Hage_ci Hcia Hcib Hres_sc_1) as [[B [e Hcomb]]|[Hf1|Hf2]].
      - exists B, e. exact Hcomb.
      - destruct Hf1 as [pr [B [pre [bl [g [i [cc Hrest]]]]]]].
        destruct Hrest as [Hwalk [Hfar [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]].
        exfalso. exact (wire_bound_partner_not_None c d r2 g i cc Hwb Hwp Hbp Hcc).
      - destruct Hf2 as [pr [B [pre [bl [g [i [cc Hrest]]]]]]].
        destruct Hrest as [Hwalk [Hfar [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]].
        exfalso. exact (wire_bound_partner_not_None a b r1 g i cc Hwb Hwp Hbp Hcc). }
    assert (Hcomb_cj_ex : exists B e, comb_resolve B cj = Some e).
    { destruct (comb_resolve_exists_of_scN1_resolve sc_bb2 cj qj Hage_cj Hcja Hcjb Hres_sc_2) as [[B [e Hcomb]]|[Hf1|Hf2]].
      - exists B, e. exact Hcomb.
      - destruct Hf1 as [pr [B [pre [bl [g [i [cc Hrest]]]]]]].
        destruct Hrest as [Hwalk [Hfar [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]].
        exfalso. exact (wire_bound_partner_not_None c d r2 g i cc Hwb Hwp Hbp Hcc).
      - destruct Hf2 as [pr [B [pre [bl [g [i [cc Hrest]]]]]]].
        destruct Hrest as [Hwalk [Hfar [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]].
        exfalso. exact (wire_bound_partner_not_None a b r1 g i cc Hwb Hwp Hbp Hcc). }
    destruct Hcomb_ci_ex as [Bi [ei Hcomb_i]].
    destruct Hcomb_cj_ex as [Bj [ej Hcomb_j]].
    pose proof (wire_bound_pos_has_partner A Ar a b r1 jN Hcross) as Hne.
    destruct (wire_partner_of A Ar a b r1 jN) as [g|] eqn:Hwp_g; [|contradiction].
    assert (Hwb_g : is_wire_bound_pos A Ar a b r1 g = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ Hwp_g)). }
    assert (Hcomb_g : exists B', comb_resolve B' g = Some ei).
    { exact (comb_resolve_r2res_to_r1partner _ ci jN g ei Bi Hres_N_1 Hcross Hwp_g Hcomb_i). }
    destruct Hcomb_g as [Bg Hcomb_g].
    assert (Hjump_cj : r2_jump cj = Some jN).
    { unfold r2_jump. rewrite Hwp_cj. unfold r2res. exact Hres_N_1. }
    destruct (comb_commonality_r2_jump cj ej jN Bj Hcomb_j Hjump_cj Hcross) as [Bj' Hcomb_jN].
    destruct (scN1_scN2_terminal_comm_map g p1 ei Bg Bi Hwb_g Hwb_i Hcomb_g Hcomb_i) as [tg [tci [Hres_g [Hres_ci Hcomm_g]]]].
    assert (Htci : tci = qi).
    { rewrite Hres_sc_1 in Hres_ci. injection Hres_ci as Htmp. symmetry. exact Htmp. }
    rewrite Htci in Hcomm_g.
    destruct (scN1_scN2_terminal_comm_map jN p2 ej Bj' Bj Hcross Hwb_j Hcomb_jN Hcomb_j) as [tjN [tcj [Hres_jN [Hres_cj Hcomm_j]]]].
    assert (Htcj : tcj = qj).
    { rewrite Hres_sc_2 in Hres_cj. injection Hres_cj as Htmp. symmetry. exact Htmp. }
    rewrite Htcj in Hcomm_j.
    unfold is_wire_bound_pos in Hcross.
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b jN) as [i1|] eqn:Hp1; [|discriminate Hcross].
    destruct (conn_of_bound A (ru_conn r1) i1) as [cc1|] eqn:Hcc1; [|discriminate Hcross].
    assert (Hfind : In cc1 (ru_conn r1) /\ conn_contains_bound A cc1 i1 = true).
    { unfold conn_of_bound in Hcc1. exact (find_some _ _ Hcc1). }
    destruct Hfind as [Hcc1_in Hcontains].
    assert (Hi1_lt : i1 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc1 Hcc1_in i1 Hcontains). }
    assert (HjN_eq : jN = bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1).
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b Hab jN i1 Hi1_lt Hp1). }
    destruct cc1 as [e1 e2].
    destruct e1 as [i'|pr1]; destruct e2 as [j'|pr2]; simpl in Hcross, Hcontains.
    all: try discriminate Hcross.
    assert (Hwp2 : wire_positions A (EpBound i', EpBound j') = Some (i', j')). { reflexivity. }
    assert (Hi'_lt : i' < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 _ Hcc1_in i' (proj1 (wire_positions_contains A _ i' j' Hwp2))). }
    assert (Hj'_lt : j' < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 _ Hcc1_in j' (proj2 (wire_positions_contains A _ i' j' Hwp2))). }
    assert (Hpos : i' = i1 \/ j' = i1).
    { apply orb_true_iff in Hcontains. destruct Hcontains as [H|H].
      - apply (proj1 (Nat.eqb_eq i' i1)) in H. left. exact H.
      - apply (proj1 (Nat.eqb_eq j' i1)) in H. right. exact H. }
    assert (Hcross_wb : is_wire_bound_pos A Ar a b r1 jN = true).
    { unfold is_wire_bound_pos. rewrite Hp1, Hcc1. reflexivity. }
    assert (Hwb_p1 : is_wire_bound_pos A Ar c d r2 p1 = true).
    { exact Hwb_i. }
    assert (Hbterm_ex : exists bterm, far_endpoint A N bterm = Some jN /\ is_wire_bound_pos A Ar c d r2 bterm = true).
    { destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 sc_bb2 p1 jN Hres_N_1) as [tl [bterm [Htc [Hlast Hfe_or]]]].
      destruct Hfe_or as [[Hfe_bterm _] | [f [i [cc [pr [Hf [Hib [Hwp_none [Hbp [Hcc [Hcin [Hho HjN_fresh]]]]]]]]]]]].
      - exists bterm. split; [exact Hfe_bterm|].
        exact (t_chain_elems_wire_bound A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) Hcd Hc2 p1 (p1 :: tl) Htc Hwb_p1 bterm (t_last_In (p1 :: tl) bterm Hlast)).
      - exfalso.
        assert (Hfab : fst jN = a \/ fst jN = b).
        { exact (r1bound_ab_port jN (wire_bound_implies_bound A Ar a b r1 jN Hcross_wb)). }
        rewrite HjN_fresh in Hfab. unfold freshen_pr in Hfab. simpl in Hfab.
        destruct Hfab as [Hfa|Hfb].
        + pose proof (agent_id_le_max_agent_id A N a Ha). unfold fresh_id in Hfa. lia.
        + pose proof (agent_id_le_max_agent_id A N b Hb). unfold fresh_id in Hfb. lia. }
    destruct Hbterm_ex as [bterm [Hfe_bterm Hwb_bterm]].
    assert (Hfe_jN : far_endpoint A N jN = Some bterm).
    { apply (far_endpoint_sym A Ar N Hwf bterm jN). exact Hfe_bterm. }
    assert (Hnb_r1_bterm : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b bterm = false).
    { destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b bterm) eqn:Hbf; [|reflexivity].
      exfalso.
      destruct (r1bound_ab_port bterm Hbf) as [Hfa|Hfb]; simpl in *.
      - destruct (r2bound_cd_port bterm (wire_bound_implies_bound A Ar c d r2 bterm Hwb_bterm)) as [Hfc|Hfd]; simpl in *.
        + apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc.
        + apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd.
      - destruct (r2bound_cd_port bterm (wire_bound_implies_bound A Ar c d r2 bterm Hwb_bterm)) as [Hfc|Hfd]; simpl in *.
        + apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc.
        + apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. }
    assert (Htstep_jN : t_step A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) jN = None).
    { unfold t_step. rewrite Hfe_jN. rewrite Hnb_r1_bterm. reflexivity. }
    assert (Hlen_jN : length (jN :: nil) <= Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { simpl. lia. }
    assert (Hres_N_jN : resolve_wire_endpoint_ho A Ar N a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) jN = Some bterm).
    { exact (t_chain_terminating_resolves_ho A Ar N a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) jN jN (jN :: nil) bterm
        (tc_base A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) jN)
        eq_refl Htstep_jN Hfe_jN Hnb_r1_bterm Hlen_jN). }
    assert (Hg_ab : fst g = a \/ fst g = b).
    { exact (r1bound_ab_port g (wire_bound_implies_bound A Ar a b r1 g Hwb_g)). }
    assert (Hg_age : has_agent A N (fst g)).
    { destruct Hg_ab as [Hq|Hq]; rewrite Hq; [exact Ha|exact Hb]. }
    assert (Hg_nc : fst g <> c).
    { destruct Hg_ab as [Hq|Hq]; rewrite Hq; [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
    assert (Hg_nd : fst g <> d).
    { destruct Hg_ab as [Hq|Hq]; rewrite Hq; [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
    destruct (resolve_N_Some_of_scN2_Some_ho sc_bb1 g tg Hg_age Hg_nc Hg_nd Hres_g) as [qg Hres_N_g_sc].
    assert (Hres_N_g : resolve_wire_endpoint_ho A Ar N a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g = Some qg).
    { exact Hres_N_g_sc. }
    destruct Hpos as [Hpos|Hpos].
    - (* i' = i1: first boundary is jN, partner is g. *)
      subst i'.
      assert (Hwp_jN : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1)
                       = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j')).
      { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 _ Hcc1_in i1 j' Hwp2 Hi1_lt). }
      rewrite <- HjN_eq in Hwp_jN. rewrite Hwp_g in Hwp_jN. injection Hwp_jN as Hg_eq.
      exists (EpBound i1, EpBound j'). split. { exact Hcc1_in. } split.
      + (* crossing: N-link is (bterm, qg), incident to r2-wire-bound bterm *)
        assert (Hwl_N : wire_link A Ar N a b r1 (EpBound i1, EpBound j') = Some (mk_link bterm qg)).
        { unfold wire_link. rewrite Hwp2. simpl.
          rewrite <- HjN_eq. rewrite <- Hg_eq.
          rewrite Hres_N_jN. rewrite Hres_N_g. reflexivity. }
        unfold is_crossing_r1_conn. rewrite Hwl_N.
        unfold link_incident_wire_bound, mk_link.
        destruct (PortRefOrder.leb bterm qg); simpl;
          apply orb_true_iff; right; apply orb_true_iff; auto.
      + assert (Hres_jN' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) jN = Some tjN).
        { exact Hres_jN. }
        assert (Hres_g' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g = Some tg).
        { exact Hres_g. }
        unfold wire_link. rewrite Hwp2. simpl.
        rewrite <- HjN_eq. rewrite <- Hg_eq.
        rewrite Hres_jN'. rewrite Hres_g'.
        rewrite (canon_rename_mk_link qi qj).
        rewrite <- Hcomm_j. rewrite <- Hcomm_g.
        exact (f_equal Some (mk_link_comm _ _)).
    - (* j' = i1: second boundary is jN, first boundary is g. *)
      subst j'.
      assert (Hwp_i' : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i')
                       = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1)).
      { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 _ Hcc1_in i' i1 Hwp2 Hi'_lt). }
      rewrite <- HjN_eq in Hwp_i'. apply (wire_partner_sym A Ar a b r1 Hab Hc1) in Hwp_i'.
      rewrite Hwp_g in Hwp_i'. injection Hwp_i' as Hg_eq.
      exists (EpBound i', EpBound i1). split. { exact Hcc1_in. } split.
      + (* crossing: N-link is (qg, bterm), incident to r2-wire-bound bterm *)
        assert (Hwl_N : wire_link A Ar N a b r1 (EpBound i', EpBound i1) = Some (mk_link qg bterm)).
        { unfold wire_link. rewrite Hwp2. simpl.
          rewrite <- HjN_eq. rewrite <- Hg_eq.
          rewrite Hres_N_g. rewrite Hres_N_jN. reflexivity. }
        unfold is_crossing_r1_conn. rewrite Hwl_N.
        unfold link_incident_wire_bound, mk_link.
        destruct (PortRefOrder.leb qg bterm); simpl;
          apply orb_true_iff; right; apply orb_true_iff; auto.
      + assert (Hres_jN' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) jN = Some tjN).
        { exact Hres_jN. }
        assert (Hres_g' : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) g = Some tg).
        { exact Hres_g. }
        unfold wire_link. rewrite Hwp2. simpl.
        rewrite <- HjN_eq. rewrite <- Hg_eq.
        rewrite Hres_g'. rewrite Hres_jN'.
        rewrite (canon_rename_mk_link qi qj).
        rewrite <- Hcomm_g. rewrite <- Hcomm_j.
        reflexivity.
  Qed.

  (* HO form of [bridge_r1_x_noho]: no [Hnoho]/[HabM1] premises, and the
     resulting [cc1] is crossing (via the strengthened one-crossing
     helper). *)
  Local Lemma bridge_r1_x (cc2 : connection A) (l2 : port_ref * port_ref)
    (Hcc2 : In cc2 (ru_conn r2))
    (Hcross2 : is_crossing_r2_conn cc2 = true)
    (Hw2 : wire_link A Ar sc_N1 c d r2 cc2 = Some l2) :
    exists cc1, In cc1 (ru_conn r1) /\ is_crossing_r1_conn cc1 = true /\
      wire_link A Ar sc_N2 a b r1 cc1 = Some (canon_rename l2).
  Proof.
    destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc2 l2 Hw2) as [i [j [qi [qj [Hwp [Hres_sc_i [Hres_sc_j Hl2]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc2 Hcc2 i (proj1 (wire_positions_contains A cc2 i j Hwp))). }
    assert (Hwp_ci : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)).
    { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc2 Hcc2 i j Hwp Hi_lt). }
    assert (Hwp_cj : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)).
    { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ Hwp_ci). }
    unfold is_crossing_r2_conn in Hcross2.
    destruct (wire_link A Ar N c d r2 cc2) as [lN|] eqn:HwN; [|discriminate Hcross2].
    simpl in Hcross2.
    destruct (wire_link_Some_char A Ar N c d r2 cc2 lN HwN) as [iN [jN [qiN [qjN [HwpN [Hres_N_i [Hres_N_j HlN]]]]]]].
    rewrite HwpN in Hwp. injection Hwp as Hi_eq Hj_eq. subst iN. subst jN.
    destruct (is_main_main_link a b lN) eqn:Hmm.
    { exfalso. pose proof (wire_link_N_not_main_main_ab cc2 lN Hcc2 HwN) as Hnot. rewrite Hmm in Hnot. discriminate Hnot. }
    destruct (link_incident_wire_bound A Ar a b r1 lN) eqn:Hinc; [|discriminate Hcross2].
    unfold link_incident_wire_bound in Hinc. rewrite HlN in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qiN qjN); simpl in Hinc.
    - destruct (is_wire_bound_pos A Ar a b r1 qiN) eqn:Hwb_iN.
      + destruct (bridge_r1_x_of_one_crossing_ho_crossing cc2 _ _ qi qj qiN Hcc2 Hwp_ci Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN) as [cc1 [Hcc1 [Hcross1 Hwl]]].
        exists cc1. split. { exact Hcc1. } split. { exact Hcross1. } rewrite Hl2. exact Hwl.
      + destruct (is_wire_bound_pos A Ar a b r1 qjN) eqn:Hwb_jN.
        * destruct (bridge_r1_x_of_one_crossing_ho_crossing cc2 _ _ qj qi qjN Hcc2 Hwp_cj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN) as [cc1 [Hcc1 [Hcross1 Hwl]]].
          exists cc1. split. { exact Hcc1. } split. { exact Hcross1. } rewrite Hl2. rewrite (mk_link_comm qj qi) in Hwl. exact Hwl.
        * discriminate Hinc.
    - destruct (is_wire_bound_pos A Ar a b r1 qiN) eqn:Hwb_iN.
      + destruct (bridge_r1_x_of_one_crossing_ho_crossing cc2 _ _ qi qj qiN Hcc2 Hwp_ci Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN) as [cc1 [Hcc1 [Hcross1 Hwl]]].
        exists cc1. split. { exact Hcc1. } split. { exact Hcross1. } rewrite Hl2. exact Hwl.
      + destruct (is_wire_bound_pos A Ar a b r1 qjN) eqn:Hwb_jN.
        * destruct (bridge_r1_x_of_one_crossing_ho_crossing cc2 _ _ qj qi qjN Hcc2 Hwp_cj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN) as [cc1 [Hcc1 [Hcross1 Hwl]]].
          exists cc1. split. { exact Hcc1. } split. { exact Hcross1. } rewrite Hl2. rewrite (mk_link_comm qj qi) in Hwl. exact Hwl.
        * discriminate Hinc.
  Qed.

  (* HO version of [bridge_r2_x_of_one_crossing], strengthened: the
     resulting [cc2] is crossing. The combined terminals are obtained
     from [scN2_res_comb_ho_strong] (fresh branches are discharged by
     [scN1_scN2_terminal_comm_map] instead of any no-hand-off
     assumption), and the final endpoint step is discharged by
     [scN1_scN2_terminal_comm_map] instead of
     [comm_map_fixes_agent_ab]. Crossing follows as in the mirror
     [bridge_r1_x_of_one_crossing_ho_crossing]: the [N]-resolution
     chain from [p1] terminates at [bterm] with [far_endpoint] [jN]
     and [bterm] [r1]-wire-bound, so [jN] resolves in one [t_step]
     (in [N], for [r2]) to the [r1]-wire-bound [bterm]. *)
  Local Lemma bridge_r2_x_of_one_crossing_ho_crossing (cc1 : connection A)
    (p1 p2 qi qj jN : port_ref)
    (Hcc1 : In cc1 (ru_conn r1))
    (Hwp12 : wire_partner_of A Ar a b r1 p1 = Some p2)
    (Hres_sc_1 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p1 = Some qi)
    (Hres_sc_2 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p2 = Some qj)
    (Hres_N_1 : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p1 = Some jN)
    (Hcross : is_wire_bound_pos A Ar c d r2 jN = true) :
    exists cc2 l2, In cc2 (ru_conn r2) /\ is_crossing_r2_conn cc2 = true /\
      wire_link A Ar sc_N1 c d r2 cc2 = Some l2 /\
      canon_rename l2 = mk_link qi qj.
  Proof.
    set (bi := p1).
    set (bj := p2).
    assert (Hwp_bi : wire_partner_of A Ar a b r1 bi = Some bj).
    { exact Hwp12. }
    assert (Hwp_bj : wire_partner_of A Ar a b r1 bj = Some bi).
    { exact (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ Hwp_bi). }
    assert (Hwb_i : is_wire_bound_pos A Ar a b r1 bi = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_bi). }
    assert (Hwb_j : is_wire_bound_pos A Ar a b r1 bj = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_bj). }
    destruct (scN2_res_comb_ho_strong bi qi sc_bb1 Hwb_i Hres_sc_1) as [Bi [ei [Hcomb_i _]]].
    destruct (scN2_res_comb_ho_strong bj qj sc_bb1 Hwb_j Hres_sc_2) as [Bj [ej [Hcomb_j _]]].
    pose proof (wire_bound_pos_has_partner A Ar c d r2 jN Hcross) as Hne.
    destruct (wire_partner_of A Ar c d r2 jN) as [g|] eqn:Hwp_g; [|contradiction].
    assert (Hwb_g : is_wire_bound_pos A Ar c d r2 g = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _ Hwp_g)). }
    assert (Hcomb_g : exists B', comb_resolve B' g = Some ei).
    { exact (comb_resolve_r1res_to_r2partner _ bi jN g ei Bi Hres_N_1 Hcross Hwp_g Hcomb_i). }
    destruct Hcomb_g as [Bg Hcomb_g].
    assert (Hjump_bj : r1_jump bj = Some jN).
    { unfold r1_jump. rewrite Hwp_bj. unfold r1res. exact Hres_N_1. }
    destruct (comb_commonality_r1_jump bj ej jN Bj Hcomb_j Hjump_bj Hcross) as [Bj' Hcomb_jN].
    destruct (scN1_scN2_terminal_comm_map p1 g ei Bi Bg Hwb_i Hwb_g Hcomb_i Hcomb_g) as [ti [tg [Hres_i [Hres_g Hcomm_i]]]].
    assert (Hti : ti = qi).
    { rewrite Hres_sc_1 in Hres_i. injection Hres_i as Htmp. symmetry. exact Htmp. }
    rewrite Hti in Hcomm_i.
    destruct (scN1_scN2_terminal_comm_map p2 jN ej Bj Bj' Hwb_j Hcross Hcomb_j Hcomb_jN) as [tj [tjN [Hres_j [Hres_jN Hcomm_j]]]].
    assert (Htj : tj = qj).
    { rewrite Hres_sc_2 in Hres_j. injection Hres_j as Htmp. symmetry. exact Htmp. }
    rewrite Htj in Hcomm_j.
    assert (Hbterm_ex : exists bterm, far_endpoint A N bterm = Some jN /\ is_wire_bound_pos A Ar a b r1 bterm = true).
    { destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1 sc_bb1 p1 jN Hres_N_1) as [tl [bterm [Htc [Hlast Hfe_or]]]].
      destruct Hfe_or as [[Hfe_bterm _] | [f [i [cc [pr [Hf [Hib [Hwp_none [Hbp [Hcc [Hcin [Hho HjN_fresh]]]]]]]]]]]].
      - exists bterm. split; [exact Hfe_bterm|].
        exact (t_chain_elems_wire_bound A Ar N a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) Hab Hc1 p1 (p1 :: tl) Htc Hwb_i bterm (t_last_In (p1 :: tl) bterm Hlast)).
      - exfalso.
        assert (Hfab : fst jN = c \/ fst jN = d).
        { exact (r2bound_cd_port jN (wire_bound_implies_bound A Ar c d r2 jN Hcross)). }
        rewrite HjN_fresh in Hfab. unfold freshen_pr in Hfab. simpl in Hfab.
        destruct Hfab as [Hfc|Hfd].
        + pose proof (agent_id_le_max_agent_id A N c Hc). unfold fresh_id in Hfc. lia.
        + pose proof (agent_id_le_max_agent_id A N d Hd). unfold fresh_id in Hfd. lia. }
    destruct Hbterm_ex as [bterm [Hfe_bterm Hwb_bterm]].
    assert (Hfe_jN : far_endpoint A N jN = Some bterm).
    { apply (far_endpoint_sym A Ar N Hwf bterm jN). exact Hfe_bterm. }
    assert (Hnb_cd_bterm : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d bterm = false).
    { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d bterm) eqn:Hbf; [|reflexivity].
      exfalso.
      destruct (r2bound_cd_port bterm Hbf) as [Hfc|Hfd];
        destruct (r1bound_ab_port bterm (wire_bound_implies_bound A Ar a b r1 bterm Hwb_bterm)) as [Hfa|Hfb].
      - apply (proj1 Hdisj). rewrite <- Hfa. exact Hfc.
      - apply (proj1 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfc.
      - apply (proj1 (proj2 Hdisj)). rewrite <- Hfa. exact Hfd.
      - apply (proj2 (proj2 (proj2 Hdisj))). rewrite <- Hfb. exact Hfd. }
    assert (Htstep_jN : t_step A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) jN = None).
    { unfold t_step. rewrite Hfe_jN. rewrite Hnb_cd_bterm. reflexivity. }
    assert (Hlen_jN : length (jN :: nil) <= Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { assert (Hbp_ex : exists i, bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d jN = Some i).
      { destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d jN) as [i|] eqn:Hp; [exists i; reflexivity|].
        exfalso. unfold is_wire_bound_pos in Hcross. rewrite Hp in Hcross. discriminate. }
      destruct Hbp_ex as [i2tmp Hbp].
      pose proof (bound_pos_of_Some_range _ _ _ _ _ _ Hbp) as Hlt. simpl. lia. }
    assert (Hres_N_jN : resolve_wire_endpoint_ho A Ar N c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) jN = Some bterm).
    { exact (t_chain_terminating_resolves_ho A Ar N c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) jN jN (jN :: nil) bterm
        (tc_base A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) jN)
        eq_refl Htstep_jN Hfe_jN Hnb_cd_bterm Hlen_jN). }
    assert (Hg_cd : fst g = c \/ fst g = d).
    { exact (is_wire_bound_pos_cd g Hwb_g). }
    assert (Hg_age : has_agent A N (fst g)).
    { destruct Hg_cd as [Hq|Hq]; rewrite Hq; [exact Hc | exact Hd]. }
    assert (Hg_na : fst g <> a).
    { destruct Hg_cd as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 Hdisj).
      - apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
    assert (Hg_nb : fst g <> b).
    { destruct Hg_cd as [Hq|Hq]; rewrite Hq.
      - apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))).
      - apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
    destruct (resolve_N_Some_of_scN1_Some_ho sc_bb2 g tg Hg_age Hg_na Hg_nb Hres_g) as [qg Hres_N_g_sc].
    assert (Hres_N_g : resolve_wire_endpoint_ho A Ar N c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) g = Some qg).
    { exact Hres_N_g_sc. }
    (* Extract [cc2] from [jN]'s [r2] wire boundness. *)
    unfold is_wire_bound_pos in Hcross.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d jN) as [i2|] eqn:Hp2; [|discriminate Hcross].
    destruct (conn_of_bound A (ru_conn r2) i2) as [cc2|] eqn:Hcc2; [|discriminate Hcross].
    assert (Hfind : In cc2 (ru_conn r2) /\ conn_contains_bound A cc2 i2 = true).
    { unfold conn_of_bound in Hcc2. exact (find_some _ _ Hcc2). }
    destruct Hfind as [Hcc2_in Hcontains].
    assert (Hi2_lt : i2 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc2 Hcc2_in i2 Hcontains). }
    assert (HjN_eq : jN = bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2).
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d Hcd jN i2 Hi2_lt Hp2). }
    destruct cc2 as [e1 e2].
    destruct e1 as [i'|pr1]; destruct e2 as [j'|pr2]; simpl in Hcross, Hcontains.
    all: try discriminate Hcross.
    (* [cc2 = (EpBound i', EpBound j')] *)
      assert (Hwp2 : wire_positions A (EpBound i', EpBound j') = Some (i', j')). { reflexivity. }
      assert (Hi'_lt : i' < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 _ Hcc2_in i' (proj1 (wire_positions_contains A _ i' j' Hwp2))). }
      assert (Hj'_lt : j' < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
      { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 _ Hcc2_in j' (proj2 (wire_positions_contains A _ i' j' Hwp2))). }
      assert (Hpos : i' = i2 \/ j' = i2).
      { apply orb_true_iff in Hcontains. destruct Hcontains as [H|H].
        - apply (proj1 (Nat.eqb_eq i' i2)) in H. left. exact H.
        - apply (proj1 (Nat.eqb_eq j' i2)) in H. right. exact H. }
      destruct Hpos as [Hpos|Hpos].
      - (* [i' = i2]: first boundary is [jN], partner is [g]. *)
        subst i'.
        assert (Hwp_jN : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2)
                         = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j')).
        { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 _ Hcc2_in i2 j' Hwp2 Hi2_lt). }
        rewrite <- HjN_eq in Hwp_jN. rewrite Hwp_g in Hwp_jN. injection Hwp_jN as Hg_eq.
        exists (EpBound i2, EpBound j'), (mk_link tjN tg).
        split. { exact Hcc2_in. }
        split.
        { (* crossing: N-link is (bterm, qg), incident to r1-wire-bound bterm *)
          assert (Hwl_N : wire_link A Ar N c d r2 (EpBound i2, EpBound j') = Some (mk_link bterm qg)).
          { unfold wire_link. rewrite Hwp2. simpl.
            rewrite <- HjN_eq. rewrite <- Hg_eq.
            rewrite Hres_N_jN. rewrite Hres_N_g. reflexivity. }
          unfold is_crossing_r2_conn. rewrite Hwl_N.
          unfold link_incident_wire_bound, mk_link.
          destruct (PortRefOrder.leb bterm qg); simpl;
            apply orb_true_iff; right; apply orb_true_iff; auto. }
        split.
        { assert (Hres_jN' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) jN = Some tjN).
          { exact Hres_jN. }
          assert (Hres_g' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) g = Some tg).
          { exact Hres_g. }
          unfold wire_link. rewrite Hwp2. simpl.
          rewrite <- HjN_eq. rewrite <- Hg_eq.
          rewrite Hres_jN'. rewrite Hres_g'. reflexivity. }
        rewrite (canon_rename_mk_link tjN tg). rewrite Hcomm_j. rewrite Hcomm_i.
        exact (mk_link_comm qj qi).
      - (* [j' = i2]: second boundary is [jN], first boundary is [g]. *)
        subst j'.
        assert (Hwp_i' : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i')
                         = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2)).
        { exact (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 _ Hcc2_in i' i2 Hwp2 Hi'_lt). }
        rewrite <- HjN_eq in Hwp_i'. apply (wire_partner_sym A Ar c d r2 Hcd Hc2) in Hwp_i'.
        rewrite Hwp_g in Hwp_i'. injection Hwp_i' as Hg_eq.
        exists (EpBound i', EpBound i2), (mk_link tg tjN).
        split. { exact Hcc2_in. }
        split.
        { (* crossing: N-link is (qg, bterm), incident to r1-wire-bound bterm *)
          assert (Hwl_N : wire_link A Ar N c d r2 (EpBound i', EpBound i2) = Some (mk_link qg bterm)).
          { unfold wire_link. rewrite Hwp2. simpl.
            rewrite <- HjN_eq. rewrite <- Hg_eq.
            rewrite Hres_N_g. rewrite Hres_N_jN. reflexivity. }
          unfold is_crossing_r2_conn. rewrite Hwl_N.
          unfold link_incident_wire_bound, mk_link.
          destruct (PortRefOrder.leb qg bterm); simpl;
            apply orb_true_iff; right; apply orb_true_iff; auto. }
        split.
        { assert (Hres_jN' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) jN = Some tjN).
          { exact Hres_jN. }
          assert (Hres_g' : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) g = Some tg).
          { exact Hres_g. }
          unfold wire_link. rewrite Hwp2. simpl.
          rewrite <- HjN_eq. rewrite <- Hg_eq.
          rewrite Hres_g'. rewrite Hres_jN'. reflexivity. }
        rewrite (canon_rename_mk_link tg tjN). rewrite Hcomm_i. rewrite Hcomm_j.
        reflexivity.
  Qed.

  (* HO form of [bridge_r2_x_noho]: no [Hnoho]/[HabM1] premises, and
     the resulting [cc2] is crossing (via the strengthened
     one-crossing helper). *)
  Local Lemma bridge_r2_x_preimage (cc1 : connection A) (l1 : port_ref * port_ref)
    (Hcc1 : In cc1 (ru_conn r1))
    (Hcross1 : is_crossing_r1_conn cc1 = true)
    (Hw1 : wire_link A Ar sc_N2 a b r1 cc1 = Some l1) :
    exists cc2 l2, In cc2 (ru_conn r2) /\ is_crossing_r2_conn cc2 = true /\
      wire_link A Ar sc_N1 c d r2 cc2 = Some l2 /\ canon_rename l2 = l1.
  Proof.
    destruct (wire_link_Some_char A Ar sc_N2 a b r1 cc1 l1 Hw1) as [i [j [qi [qj [Hwp [Hres_sc_i [Hres_sc_j Hl1]]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc1 Hcc1 i (proj1 (wire_positions_contains A cc1 i j Hwp))). }
    assert (Hwp_bi : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)).
    { exact (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc1 Hcc1 i j Hwp Hi_lt). }
    assert (Hwp_bj : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
                     = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)).
    { exact (wire_partner_sym A Ar a b r1 Hab Hc1 _ _ Hwp_bi). }
    unfold is_crossing_r1_conn in Hcross1.
    destruct (wire_link A Ar N a b r1 cc1) as [lN|] eqn:HwN; [|discriminate Hcross1].
    simpl in Hcross1.
    destruct (wire_link_Some_char A Ar N a b r1 cc1 lN HwN) as [iN [jN [qiN [qjN [HwpN [Hres_N_i [Hres_N_j HlN]]]]]]].
    rewrite HwpN in Hwp. injection Hwp as Hi_eq Hj_eq. subst iN. subst jN.
    destruct (is_main_main_link c d lN) eqn:Hmm.
    { exfalso. pose proof (wire_link_N_not_main_main_cd cc1 lN Hcc1 HwN) as Hnot. rewrite Hmm in Hnot. discriminate Hnot. }
    destruct (link_incident_wire_bound A Ar c d r2 lN) eqn:Hinc; [|discriminate Hcross1].
    unfold link_incident_wire_bound in Hinc. rewrite HlN in Hinc. unfold mk_link in Hinc.
    destruct (PortRefOrder.leb qiN qjN); simpl in Hinc.
    - destruct (is_wire_bound_pos A Ar c d r2 qiN) eqn:Hwb_iN.
      + destruct (bridge_r2_x_of_one_crossing_ho_crossing cc1 _ _ qi qj qiN Hcc1 Hwp_bi Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN) as [cc2 [l2 [Hcc2 [Hcross2 [Hwl Hcan]]]]].
        exists cc2, l2. split; [exact Hcc2|]. split; [exact Hcross2|]. split; [exact Hwl|]. rewrite Hl1. exact Hcan.
      + destruct (is_wire_bound_pos A Ar c d r2 qjN) eqn:Hwb_jN.
        * destruct (bridge_r2_x_of_one_crossing_ho_crossing cc1 _ _ qj qi qjN Hcc1 Hwp_bj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN) as [cc2 [l2 [Hcc2 [Hcross2 [Hwl Hcan]]]]].
          exists cc2, l2. split; [exact Hcc2|]. split; [exact Hcross2|]. split; [exact Hwl|]. rewrite Hl1. rewrite (mk_link_comm qj qi) in Hcan. exact Hcan.
        * discriminate Hinc.
    - destruct (is_wire_bound_pos A Ar c d r2 qiN) eqn:Hwb_iN.
      + destruct (bridge_r2_x_of_one_crossing_ho_crossing cc1 _ _ qi qj qiN Hcc1 Hwp_bi Hres_sc_i Hres_sc_j Hres_N_i Hwb_iN) as [cc2 [l2 [Hcc2 [Hcross2 [Hwl Hcan]]]]].
        exists cc2, l2. split; [exact Hcc2|]. split; [exact Hcross2|]. split; [exact Hwl|]. rewrite Hl1. exact Hcan.
      + destruct (is_wire_bound_pos A Ar c d r2 qjN) eqn:Hwb_jN.
        * destruct (bridge_r2_x_of_one_crossing_ho_crossing cc1 _ _ qj qi qjN Hcc1 Hwp_bj Hres_sc_j Hres_sc_i Hres_N_j Hwb_jN) as [cc2 [l2 [Hcc2 [Hcross2 [Hwl Hcan]]]]].
          exists cc2, l2. split; [exact Hcc2|]. split; [exact Hcross2|]. split; [exact Hwl|]. rewrite Hl1. rewrite (mk_link_comm qj qi) in Hcan. exact Hcan.
        * discriminate Hinc.
  Qed.

  (* --- Injectivity infrastructure for the wire-link block --- *)

  (* Forward form of [in_ids_F1]: a freshened [r1]-RHS id is in the [F1] block. *)
  Local Lemma in_ids_F1_of_rhs (pr : port_ref)
      (Hpr : In (fst pr) (map fst (nt_agents (ru_rhs r1)))) :
    In (fresh_id A N (fst pr)) ids_F1.
  Proof.
    apply (proj1 (in_map_iff fst (nt_agents (ru_rhs r1)) (fst pr))) in Hpr.
    destruct Hpr as [p0 [Hp0 Hpin]].
    unfold ids_F1.
    apply (proj2 (in_map_iff fst sc_F1 (fresh_id A N (fst pr)))).
    exists (fresh_id A N (fst p0), snd p0).
    split.
    - simpl. rewrite Hp0. reflexivity.
    - unfold sc_F1.
      apply (proj2 (in_map_iff (fun p : nat * A => (fresh_id A N (fst p), snd p))
                (nt_agents (ru_rhs r1)) (fresh_id A N (fst p0), snd p0))).
      exists p0. split; [reflexivity | exact Hpin].
  Qed.

  (* Forward form of [in_ids_F2p]: a freshened [r2]-RHS id is in the [F2p] block. *)
  Local Lemma in_ids_F2p_of_rhs (pr : port_ref)
      (Hpr : In (fst pr) (map fst (nt_agents (ru_rhs r2)))) :
    In (fresh_id A sc_N1 (fst pr)) ids_F2p.
  Proof.
    apply (proj1 (in_map_iff fst (nt_agents (ru_rhs r2)) (fst pr))) in Hpr.
    destruct Hpr as [p0 [Hp0 Hpin]].
    unfold ids_F2p.
    apply (proj2 (in_map_iff fst sc_F2p (fresh_id A sc_N1 (fst pr)))).
    exists (fresh_id A sc_N1 (fst p0), snd p0).
    split.
    - simpl. rewrite Hp0. reflexivity.
    - unfold sc_F2p.
      apply (proj2 (in_map_iff (fun p : nat * A => (fresh_id A sc_N1 (fst p), snd p))
                (nt_agents (ru_rhs r2)) (fresh_id A sc_N1 (fst p0), snd p0))).
      exists p0. split; [reflexivity | exact Hpin].
  Qed.

  (* An [N] agent other than [a b c d] is in the common block [ids_C]. *)
  Local Lemma in_ids_C_of_not_abcd (x : nat)
      (Hx : has_agent A N x) (Hxa : x <> a) (Hxb : x <> b)
      (Hxc : x <> c) (Hxd : x <> d) :
    In x ids_C.
  Proof.
    apply (proj1 (has_agent_In A N x)) in Hx.
    apply (proj1 (in_map_iff fst (nt_agents N) x)) in Hx.
    destruct Hx as [q [Hqx Hqin]].
    subst x.
    unfold ids_C, sc_C.
    apply (proj2 (in_map_iff fst
      (filter (sc_rem2 a b) (filter (sc_rem2 c d) (nt_agents N))) (fst q))).
    exists q. split; [reflexivity |].
    apply (proj2 (filter_In (sc_rem2 a b) q
      (filter (sc_rem2 c d) (nt_agents N)))).
    split.
    - apply (proj2 (filter_In (sc_rem2 c d) q (nt_agents N))).
      split; [exact Hqin |].
      unfold sc_rem2. simpl.
      assert (Hnc : negb (Nat.eqb (fst q) c) = true).
      { destruct (Nat.eqb (fst q) c) eqn:Hb; [|reflexivity].
        exfalso. apply Hxc. apply (proj1 (Nat.eqb_eq (fst q) c)) in Hb. exact Hb. }
      assert (Hnd : negb (Nat.eqb (fst q) d) = true).
      { destruct (Nat.eqb (fst q) d) eqn:Hb; [|reflexivity].
        exfalso. apply Hxd. apply (proj1 (Nat.eqb_eq (fst q) d)) in Hb. exact Hb. }
      rewrite Hnc, Hnd. simpl. reflexivity.
    - unfold sc_rem2. simpl.
      assert (Hna : negb (Nat.eqb (fst q) a) = true).
      { destruct (Nat.eqb (fst q) a) eqn:Hb; [|reflexivity].
        exfalso. apply Hxa. apply (proj1 (Nat.eqb_eq (fst q) a)) in Hb. exact Hb. }
      assert (Hnb : negb (Nat.eqb (fst q) b) = true).
      { destruct (Nat.eqb (fst q) b) eqn:Hb; [|reflexivity].
        exfalso. apply Hxb. apply (proj1 (Nat.eqb_eq (fst q) b)) in Hb. exact Hb. }
      rewrite Hna, Hnb. simpl. reflexivity.
  Qed.

  (* Block membership gives an agent of [sc_N12]. *)
  Local Lemma has_agent_sc_N12_of_block (x : nat) :
    In x ids_C \/ In x ids_F1 \/ In x ids_F2p -> has_agent A sc_N12 x.
  Proof.
    intros Hx.
    apply (proj2 (has_agent_In A sc_N12 x)).
    rewrite ids_N12_eq.
    unfold ids_N12.
    destruct Hx as [Hx | [Hx | Hx]].
    - apply in_or_app. left. apply in_or_app. left. exact Hx.
    - apply in_or_app. left. apply in_or_app. right. exact Hx.
    - apply in_or_app. right. exact Hx.
  Qed.

  (* [r2] mirror of [handoff_in_rhs]: a hand-off port of an [r2] connection is
     an agent of [ru_rhs r2]. *)
  Local Lemma handoff_in_rhs_r2 (i : nat) (hc : connection A)
          (Hhc : conn_of_bound A (ru_conn r2) i = Some hc)
          (pr : port_ref) (Hhp : handoff_port A hc = Some pr) :
    In (fst pr) (map fst (nt_agents (ru_rhs r2))).
  Proof.
    assert (Hfind : In hc (ru_conn r2) /\ conn_contains_bound A hc i = true).
    { unfold conn_of_bound in Hhc.
      exact (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r2) Hhc). }
    assert (Hflat : In pr (agent_flat A (ru_conn r2))).
    { exact (handoff_port_in_agent_flat A (ru_conn r2) hc pr (proj1 Hfind) Hhp). }
    assert (Hin : In pr (interface A Ar (ru_rhs r2))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2)).
      exact Hflat. }
    assert (Hfree : is_free A Ar (ru_rhs r2) pr).
    { exact (interface_free A Ar (ru_rhs r2) Hr2 pr Hin). }
    destruct Hfree as [la [Hal _]].
    apply (proj2 (in_map_iff fst (nt_agents (ru_rhs r2)) (fst pr))).
    exists (fst pr, la).
    split.
    - reflexivity.
    - exact (agent_label_Some_In A (ru_rhs r2) (fst pr) la Hal).
  Qed.

  (* Extract the witnessing [r2] connection from [In l wl2p]. *)
  Local Lemma wire_link_Some_of_In_wire_links_r2p (l : port_ref * port_ref)
      (Hl : In l wl2p) :
    exists cc, In cc (ru_conn r2) /\ wire_link A Ar sc_N1 c d r2 cc = Some l.
  Proof.
    unfold wl2p, wire_links in Hl. apply In_remove_dup_links in Hl.
    apply in_flat_map in Hl as [cc [Hcc Hccx]].
    destruct (wire_link A Ar sc_N1 c d r2 cc) eqn:Hwl.
    - simpl in Hccx. destruct Hccx as [Hlp | Hfalse]; [|destruct Hfalse].
      subst p. exists cc. split; [exact Hcc | exact Hwl].
    - simpl in Hccx. destruct Hccx.
  Qed.

  (* Every endpoint of an [sc_N1] [r2] resolution is an agent of [sc_N12]:
     the comb terminal is either common, an [r1] hand-off, or an [r2] hand-off. *)
  Local Lemma scN1_endpoint_in_sc_N12 (p q : port_ref)
      (Hp : is_wire_bound_pos A Ar c d r2 p = true)
      (Hage : has_agent A N (fst p)) (Hpa : fst p <> a) (Hpb : fst p <> b)
      (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some q) :
    has_agent A sc_N12 (fst q).
  Proof.
    destruct (comb_resolve_exists_of_scN1_resolve sc_bb2 p q Hage Hpa Hpb Hres)
      as [[B [e Hcomb]] | [Hf1 | Hf2]].
    - destruct (scN1_res_of_comb_ho_strong p e B Hp Hcomb)
        as [[Hnb_cd Hres_sc] |
            [pr [i [cc [Hbd_cd [Hwp_cd [Hbp_cd [Hcc_cd [Hcin_cd [Hho_cd Hres_sc]]]]]]]]]].
      + (* [q = rw1e e]: split on whether [e] is [r1]-bound. *)
        assert (Hq : q = rw1e e) by congruence.
        destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hbd_a.
        * (* [r1]-bound: [e] is an [r1] hand-off, so [q] is fresh over [N]. *)
          destruct (comb_walk_reaches_last B p e Hcomb)
            as [bl [pre [Hwalk [Hfe [He1 He2]]]]].
          assert (Hbp_ex : exists i, bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i).
          { destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i |] eqn:E.
            - exists i. reflexivity.
            - unfold is_bound_port in Hbd_a. rewrite E in Hbd_a. discriminate Hbd_a. }
          destruct Hbp_ex as [i Hbp_a].
          assert (Hi : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
          { exact (bound_pos_of_Some_range _ _ _ _ e i Hbp_a). }
          destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 i Hi)
            as [cc [Hcc_a Hcin_a]].
          destruct (handoff_port A cc) as [pr |] eqn:Hho.
          -- assert (Hwp : wire_partner_of A Ar a b r1 e = None).
             { destruct (wire_partner_of A Ar a b r1 e) as [fp |] eqn:Hwp0; [|reflexivity].
               exfalso.
               assert (Hwb : is_wire_bound_pos A Ar a b r1 e = true).
               { exact (wire_partner_Some_is_wire_bound A Ar a b r1 e fp Hwp0). }
               rewrite Hwb in He1. discriminate He1. }
             assert (Hrw : rw1e e = freshen_pr A N pr).
             { exact (rw1e_fresh_of_handoff e pr i cc Hbp_a Hcc_a Hcin_a Hho Hwp). }
             assert (Hfst : fst q = fresh_id A N (fst pr)).
             { rewrite Hq, Hrw. reflexivity. }
             apply has_agent_sc_N12_of_block. right. left.
             rewrite Hfst. apply in_ids_F1_of_rhs.
             exact (handoff_in_rhs i cc Hcc_a pr Hho).
          -- exfalso.
             destruct (find_some _ _ Hcc_a) as [_ Hcont].
             assert (Hwire : is_wire_conn A cc = true).
             { exact (handoff_port_None_wire A cc i Hcont Hho). }
             unfold is_wire_bound_pos in He1.
             rewrite Hbp_a, Hcc_a, Hwire in He1. discriminate He1.
        * (* [r1]-unbound: [q = e], a common agent. *)
          assert (Hrw : rw1e e = e). { exact (rw1e_id_of_not_bound e Hbd_a). }
          assert (He_agent : has_agent A N (fst e)).
          { exact (comb_resolve_result_in_N B p Hage e Hcomb). }
          destruct (comb_terminal_not_abcd B p e Hcomb (or_intror Hp) Hbd_a Hnb_cd He_agent)
            as [Hna [Hnb [Hnc Hnd]]].
          assert (Hfst : fst q = fst e) by (rewrite Hq, Hrw; reflexivity).
          apply has_agent_sc_N12_of_block. left.
          rewrite Hfst. apply (in_ids_C_of_not_abcd (fst e) He_agent Hna Hnb Hnc Hnd).
      + (* [r2]-bound hand-off: [q] is fresh over [sc_N1]. *)
        assert (Hq : q = freshen_pr A sc_N1 pr) by congruence.
        assert (Hfst : fst q = fresh_id A sc_N1 (fst pr)) by (rewrite Hq; reflexivity).
        apply has_agent_sc_N12_of_block. right. right.
        rewrite Hfst. apply in_ids_F2p_of_rhs.
        exact (handoff_in_rhs_r2 i cc Hcc_cd pr Hho_cd).
    - (* Fresh [sc_N1] disjunct: killed by wire-bound partner existence. *)
      destruct Hf1 as [pr [B [pre [bl [g [i [cc Hrest]]]]]]].
      destruct Hrest as [Hwalk Hrest]. destruct Hrest as [Hfe Hrest].
      destruct Hrest as [Hwb Hrest]. destruct Hrest as [Hwp Hrest].
      destruct Hrest as [Hbp Hrest]. destruct Hrest as [Hcc Hrest].
      destruct Hrest as [Hcin Hrest]. destruct Hrest as [Hho Hqt].
      exfalso.
      exact (wire_bound_partner_not_None c d r2 g i cc Hwb Hwp Hbp Hcc).
    - (* Fresh [N] disjunct: killed likewise. *)
      destruct Hf2 as [pr [B [pre [bl [g [i [cc Hrest]]]]]]].
      destruct Hrest as [Hwalk Hrest]. destruct Hrest as [Hfe Hrest].
      destruct Hrest as [Hwb Hrest]. destruct Hrest as [Hwp Hrest].
      destruct Hrest as [Hbp Hrest]. destruct Hrest as [Hcc Hrest].
      destruct Hrest as [Hcin Hrest]. destruct Hrest as [Hho Hqt].
      exfalso.
      exact (wire_bound_partner_not_None a b r1 g i cc Hwb Hwp Hbp Hcc).
  Qed.

  (* Endpoint form for a [wl2p] link: an endpoint obtained from a wire
     connection is an agent of [sc_N12]. *)
  Local Lemma scN1_wire_endpoint_in_sc_N12 (cc : connection A) (i j : nat) (qi : port_ref)
      (Hcc : In cc (ru_conn r2))
      (Hpartner : wire_partner_of A Ar c d r2
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
                  = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j))
      (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = Some qi) :
    has_agent A sc_N12 (fst qi).
  Proof.
    assert (Hp : is_wire_bound_pos A Ar c d r2
                   (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hpartner). }
    assert (Hfst_cd : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = c
                      \/ fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = d).
    { unfold bound_port_of_pos. destruct (Nat.ltb i (Ar (fst (ru_lhs r2)))); simpl; [left | right]; reflexivity. }
    assert (Hage : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i))).
    { destruct Hfst_cd as [H | H]; rewrite H; [exact Hc | exact Hd]. }
    assert (Hpa : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> a).
    { destruct Hfst_cd as [H | H]; rewrite H.
      - apply not_eq_sym. exact (proj1 Hdisj).
      - apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
    assert (Hpb : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> b).
    { destruct Hfst_cd as [H | H]; rewrite H.
      - apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))).
      - apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
    exact (scN1_endpoint_in_sc_N12 _ qi Hp Hage Hpa Hpb Hres).
  Qed.

  Local Lemma canon_rename_inj_on_wl2p (l1 l2 : port_ref * port_ref) :
    In l1 wl2p -> In l2 wl2p -> canon_rename l1 = canon_rename l2 -> l1 = l2.
  Proof.
    intros H1 H2 Heq.
    destruct (wire_link_Some_of_In_wire_links_r2p l1 H1) as [cc1 [Hcc1 Hwl1]].
    destruct (wire_link_Some_of_In_wire_links_r2p l2 H2) as [cc2 [Hcc2 Hwl2]].
    destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc1 l1 Hwl1)
      as [i1 [j1 [qi1 [qj1 [Hwp1 [Hres_i1 [Hres_j1 Hl1]]]]]]].
    destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc2 l2 Hwl2)
      as [i2 [j2 [qi2 [qj2 [Hwp2 [Hres_i2 [Hres_j2 Hl2]]]]]]].
    assert (Hi1 : i1 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc1 Hcc1 i1
               (proj1 (wire_positions_contains A cc1 i1 j1 Hwp1))). }
    assert (Hi2 : i2 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc2 Hcc2 i2
               (proj1 (wire_positions_contains A cc2 i2 j2 Hwp2))). }
    assert (Hcl_i1 : has_agent A sc_N12 (fst qi1)).
    { apply (scN1_wire_endpoint_in_sc_N12 cc1 i1 j1 qi1 Hcc1
               (wire_partner_of_bound_pos A Ar c d r2 (proj1 Hap_cd) Hc2 cc1 Hcc1 i1 j1 Hwp1 Hi1)).
      unfold sc_bb2. exact Hres_i1. }
    assert (Hcl_j1 : has_agent A sc_N12 (fst qj1)).
    { apply (scN1_wire_endpoint_in_sc_N12 cc1 j1 i1 qj1 Hcc1
               (wire_partner_sym A Ar c d r2 (proj1 Hap_cd) Hc2 _ _
                 (wire_partner_of_bound_pos A Ar c d r2 (proj1 Hap_cd) Hc2 cc1 Hcc1 i1 j1 Hwp1 Hi1))).
      unfold sc_bb2. exact Hres_j1. }
    assert (Hcl_i2 : has_agent A sc_N12 (fst qi2)).
    { apply (scN1_wire_endpoint_in_sc_N12 cc2 i2 j2 qi2 Hcc2
               (wire_partner_of_bound_pos A Ar c d r2 (proj1 Hap_cd) Hc2 cc2 Hcc2 i2 j2 Hwp2 Hi2)).
      unfold sc_bb2. exact Hres_i2. }
    assert (Hcl_j2 : has_agent A sc_N12 (fst qj2)).
    { apply (scN1_wire_endpoint_in_sc_N12 cc2 j2 i2 qj2 Hcc2
               (wire_partner_sym A Ar c d r2 (proj1 Hap_cd) Hc2 _ _
                 (wire_partner_of_bound_pos A Ar c d r2 (proj1 Hap_cd) Hc2 cc2 Hcc2 i2 j2 Hwp2 Hi2))).
      unfold sc_bb2. exact Hres_j2. }
    rewrite Hl1, Hl2 in Heq.
    rewrite (canon_rename_mk_link qi1 qj1), (canon_rename_mk_link qi2 qj2) in Heq.
    destruct (mk_link_eq_cases _ _ _ _ Heq) as [[Hia Hib] | [Hia Hib]].
    - injection Hia as Hf_i Hs_i. injection Hib as Hf_j Hs_j.
      assert (Hqi : qi1 = qi2).
      { destruct qi1 as [x1 p1], qi2 as [x2 p2]; simpl in *.
        assert (Hx : x1 = x2). { exact (sc_ni_inj x1 x2 Hcl_i1 Hcl_i2 Hf_i). }
        subst x2. f_equal. exact Hs_i. }
      assert (Hqj : qj1 = qj2).
      { destruct qj1 as [x1 p1], qj2 as [x2 p2]; simpl in *.
        assert (Hx : x1 = x2). { exact (sc_ni_inj x1 x2 Hcl_j1 Hcl_j2 Hf_j). }
        subst x2. f_equal. exact Hs_j. }
      rewrite Hl1, Hl2, Hqi, Hqj. reflexivity.
    - injection Hia as Hf_i Hs_i. injection Hib as Hf_j Hs_j.
      assert (Hqi : qi1 = qj2).
      { destruct qi1 as [x1 p1], qj2 as [x2 p2]; simpl in *.
        assert (Hx : x1 = x2). { exact (sc_ni_inj x1 x2 Hcl_i1 Hcl_j2 Hf_i). }
        subst x2. f_equal. exact Hs_i. }
      assert (Hqj : qj1 = qi2).
      { destruct qj1 as [x1 p1], qi2 as [x2 p2]; simpl in *.
        assert (Hx : x1 = x2). { exact (sc_ni_inj x1 x2 Hcl_j1 Hcl_i2 Hf_j). }
        subst x2. f_equal. exact Hs_j. }
      rewrite Hl1, Hl2, Hqi, Hqj. apply mk_link_comm.
  Qed.

  (* A hand-off port of an [r1] connection is an agent of [ru_rhs r1]
     (via the agent-flat permutation, without a bound position). *)
  Local Lemma handoff_port_in_rhs_r1 (cc : connection A)
      (Hcin : In cc (ru_conn r1)) (pr : port_ref)
      (Hhp : handoff_port A cc = Some pr) :
    In (fst pr) (map fst (nt_agents (ru_rhs r1))).
  Proof.
    assert (Hflat : In pr (agent_flat A (ru_conn r1))).
    { exact (handoff_port_in_agent_flat A (ru_conn r1) cc pr Hcin Hhp). }
    assert (Hin : In pr (interface A Ar (ru_rhs r1))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1)).
      exact Hflat. }
    assert (Hfree : is_free A Ar (ru_rhs r1) pr).
    { exact (interface_free A Ar (ru_rhs r1) Hr1 pr Hin). }
    destruct Hfree as [la [Hal _]].
    apply (proj2 (in_map_iff fst (nt_agents (ru_rhs r1)) (fst pr))).
    exists (fst pr, la). split; [reflexivity |].
    exact (agent_label_Some_In A (ru_rhs r1) (fst pr) la Hal).
  Qed.

  (* [r2] mirror of [handoff_port_in_rhs_r1]. *)
  Local Lemma handoff_port_in_rhs_r2 (cc : connection A)
      (Hcin : In cc (ru_conn r2)) (pr : port_ref)
      (Hhp : handoff_port A cc = Some pr) :
    In (fst pr) (map fst (nt_agents (ru_rhs r2))).
  Proof.
    assert (Hflat : In pr (agent_flat A (ru_conn r2))).
    { exact (handoff_port_in_agent_flat A (ru_conn r2) cc pr Hcin Hhp). }
    assert (Hin : In pr (interface A Ar (ru_rhs r2))).
    { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2)).
      exact Hflat. }
    assert (Hfree : is_free A Ar (ru_rhs r2) pr).
    { exact (interface_free A Ar (ru_rhs r2) Hr2 pr Hin). }
    destruct Hfree as [la [Hal _]].
    apply (proj2 (in_map_iff fst (nt_agents (ru_rhs r2)) (fst pr))).
    exists (fst pr, la). split; [reflexivity |].
    exact (agent_label_Some_In A (ru_rhs r2) (fst pr) la Hal).
  Qed.

  (* An [N] agent other than [c d], or a freshened [r2]-RHS port, is an
     agent of [sc_N2]. *)
  Local Lemma has_agent_scN2_of_domain (x : port_ref)
      (Hx : has_agent A N (fst x)
            \/ exists pr, x = freshen_pr A N pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r2))))
      (Hxc : fst x <> c) (Hxd : fst x <> d) :
    has_agent A sc_N2 (fst x).
  Proof.
    destruct Hx as [Hx | [pr [Hxe Hpr]]].
    - apply (proj1 (has_agent_In A N (fst x))) in Hx.
      apply (proj1 (in_map_iff fst (nt_agents N) (fst x))) in Hx.
      destruct Hx as [q [Hqx Hqin]].
      rewrite <- Hqx in Hxc, Hxd. rewrite <- Hqx.
      apply (proj2 (has_agent_In A sc_N2 (fst q))).
      rewrite sc_agents_N2. rewrite map_app. apply in_or_app. left.
      apply (proj2 (in_map_iff fst (filter (sc_rem2 c d) (nt_agents N)) (fst q))).
      exists q. split; [reflexivity |].
      apply (proj2 (filter_In (sc_rem2 c d) q (nt_agents N))).
      split; [exact Hqin |].
      unfold sc_rem2. simpl.
      assert (Hnc : negb (Nat.eqb (fst q) c) = true).
      { destruct (Nat.eqb (fst q) c) eqn:Hb; [|reflexivity].
        exfalso. apply Hxc. apply (proj1 (Nat.eqb_eq (fst q) c)) in Hb. exact Hb. }
      assert (Hnd : negb (Nat.eqb (fst q) d) = true).
      { destruct (Nat.eqb (fst q) d) eqn:Hb; [|reflexivity].
        exfalso. apply Hxd. apply (proj1 (Nat.eqb_eq (fst q) d)) in Hb. exact Hb. }
      rewrite Hnc, Hnd. simpl. reflexivity.
    - subst x.
      apply (proj1 (in_map_iff fst (nt_agents (ru_rhs r2)) (fst pr))) in Hpr.
      destruct Hpr as [p0 [Hp0 Hpin]].
      apply (proj2 (has_agent_In A sc_N2 (fresh_id A N (fst pr)))).
      rewrite sc_agents_N2. rewrite map_app. apply in_or_app. right.
      apply (proj2 (in_map_iff fst sc_F2 (fresh_id A N (fst pr)))).
      exists (fresh_id A N (fst p0), snd p0). split; [simpl; rewrite Hp0; reflexivity |].
      unfold sc_F2.
      apply (proj2 (in_map_iff (fun p : nat * A => (fresh_id A N (fst p), snd p))
                (nt_agents (ru_rhs r2)) (fresh_id A N (fst p0), snd p0))).
      exists p0. split; [reflexivity | exact Hpin].
  Qed.

  (* [sc_N1] mirror of [has_agent_scN2_of_domain]. *)
  Local Lemma has_agent_scN1_of_domain (x : port_ref)
      (Hx : has_agent A N (fst x)
            \/ exists pr, x = freshen_pr A N pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r1))))
      (Hxa : fst x <> a) (Hxb : fst x <> b) :
    has_agent A sc_N1 (fst x).
  Proof.
    destruct Hx as [Hx | [pr [Hxe Hpr]]].
    - apply (proj1 (has_agent_In A N (fst x))) in Hx.
      apply (proj1 (in_map_iff fst (nt_agents N) (fst x))) in Hx.
      destruct Hx as [q [Hqx Hqin]].
      rewrite <- Hqx in Hxa, Hxb. rewrite <- Hqx.
      apply (proj2 (has_agent_In A sc_N1 (fst q))).
      rewrite sc_agents_N1. rewrite map_app. apply in_or_app. left.
      apply (proj2 (in_map_iff fst (filter (sc_rem2 a b) (nt_agents N)) (fst q))).
      exists q. split; [reflexivity |].
      apply (proj2 (filter_In (sc_rem2 a b) q (nt_agents N))).
      split; [exact Hqin |].
      unfold sc_rem2. simpl.
      assert (Hna : negb (Nat.eqb (fst q) a) = true).
      { destruct (Nat.eqb (fst q) a) eqn:Hb; [|reflexivity].
        exfalso. apply Hxa. apply (proj1 (Nat.eqb_eq (fst q) a)) in Hb. exact Hb. }
      assert (Hnb : negb (Nat.eqb (fst q) b) = true).
      { destruct (Nat.eqb (fst q) b) eqn:Hb; [|reflexivity].
        exfalso. apply Hxb. apply (proj1 (Nat.eqb_eq (fst q) b)) in Hb. exact Hb. }
      rewrite Hna, Hnb. simpl. reflexivity.
    - subst x.
      apply (proj1 (in_map_iff fst (nt_agents (ru_rhs r1)) (fst pr))) in Hpr.
      destruct Hpr as [p0 [Hp0 Hpin]].
      apply (proj2 (has_agent_In A sc_N1 (fresh_id A N (fst pr)))).
      rewrite sc_agents_N1. rewrite map_app. apply in_or_app. right.
      apply (proj2 (in_map_iff fst sc_F1 (fresh_id A N (fst pr)))).
      exists (fresh_id A N (fst p0), snd p0). split; [simpl; rewrite Hp0; reflexivity |].
      unfold sc_F1.
      apply (proj2 (in_map_iff (fun p : nat * A => (fresh_id A N (fst p), snd p))
                (nt_agents (ru_rhs r1)) (fresh_id A N (fst p0), snd p0))).
      exists p0. split; [reflexivity | exact Hpin].
  Qed.

  (* Endpoint injectivity of the [sc_N2]-relative [r1] rewire on [N] ports
     (and freshened [r2]-RHS ports) whose agent is not [c] or [d]: fixed
     outputs stay at most [sc_M2], freshened outputs exceed it, and two
     freshened outputs share the same hand-off port, hence the same
     boundary position. *)
  Local Lemma rw1'e_inj_on_N_ports (x y : port_ref)
      (Hx : has_agent A N (fst x)
            \/ exists pr, x = freshen_pr A N pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r2))))
      (Hy : has_agent A N (fst y)
            \/ exists pr, y = freshen_pr A N pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r2))))
      (Hxc : fst x <> c) (Hxd : fst x <> d)
      (Hyc : fst y <> c) (Hyd : fst y <> d)
      (Heq : rw1'e x = rw1'e y) :
    x = y.
  Proof.
    unfold rw1'e in Heq.
    destruct (rewire_endpoint_char sc_N2 a b r1 x) as [Hx_id | [prx Hx_fr]];
    destruct (rewire_endpoint_char sc_N2 a b r1 y) as [Hy_id | [pry Hy_fr]].
    - rewrite Hx_id, Hy_id in Heq. exact Heq.
    - exfalso. rewrite Hx_id, Hy_fr in Heq.
      assert (Hx_agent : has_agent A sc_N2 (fst x)).
      { exact (has_agent_scN2_of_domain x Hx Hxc Hxd). }
      assert (Hle : fst x <= sc_M2).
      { unfold sc_M2. exact (agent_id_le_max_agent_id A sc_N2 (fst x) Hx_agent). }
      destruct x as [xa pa]; simpl in Heq.
      injection Heq as Hfst _. simpl in Hle. rewrite Hfst in Hle. unfold sc_M2 in Hle.
      pose proof (fresh_id_gt_max A sc_N2 (fst pry)) as Hgt. lia.
    - exfalso. rewrite Hx_fr, Hy_id in Heq.
      assert (Hy_agent : has_agent A sc_N2 (fst y)).
      { exact (has_agent_scN2_of_domain y Hy Hyc Hyd). }
      assert (Hle : fst y <= sc_M2).
      { unfold sc_M2. exact (agent_id_le_max_agent_id A sc_N2 (fst y) Hy_agent). }
      destruct y as [ya pa]; simpl in Heq.
      injection Heq as Hfst _. simpl in Hle. rewrite <- Hfst in Hle. unfold sc_M2 in Hle.
      pose proof (fresh_id_gt_max A sc_N2 (fst prx)) as Hgt. lia.
    - rewrite Hx_fr, Hy_fr in Heq.
      assert (Hpr : prx = pry).
      { exact (freshen_pr_inj A sc_N2 prx pry Heq). }
      assert (Hx_agent : has_agent A sc_N2 (fst x)).
      { exact (has_agent_scN2_of_domain x Hx Hxc Hxd). }
      assert (Hy_agent : has_agent A sc_N2 (fst y)).
      { exact (has_agent_scN2_of_domain y Hy Hyc Hyd). }
      destruct (rewire_to_freshen_is_handoff_bound A Ar sc_N2 a b r1
                  (proj1 Hap_ab) Hc1 Hr1 x prx Hx_agent Hx_fr)
        as [posx [ccx [Hxpos [Hccx [Hcinx Hhox]]]]].
      destruct (rewire_to_freshen_is_handoff_bound A Ar sc_N2 a b r1
                  (proj1 Hap_ab) Hc1 Hr1 y pry Hy_agent Hy_fr)
        as [posy [ccy [Hypos [Hccy [Hciny Hoy]]]]].
      assert (Hpos : posx = posy).
      { exact (handoff_ports_distinct_positions A Ar r1 Hc1 Hr1 posx posy ccx ccy
                 Hccx Hccy Hcinx Hciny prx pry Hhox Hoy Hpr). }
      rewrite Hpos in Hxpos. rewrite Hxpos, <- Hypos. reflexivity.
  Qed.

  (* [sc_N1]-relative [r2] mirror of [rw1'e_inj_on_N_ports]. *)
  Local Lemma rw2e_inj_on_N_ports (x y : port_ref)
      (Hx : has_agent A N (fst x)
            \/ exists pr, x = freshen_pr A N pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r1))))
      (Hy : has_agent A N (fst y)
            \/ exists pr, y = freshen_pr A N pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r1))))
      (Hxa : fst x <> a) (Hxb : fst x <> b)
      (Hya : fst y <> a) (Hyb : fst y <> b)
      (Heq : rw2e x = rw2e y) :
    x = y.
  Proof.
    unfold rw2e in Heq.
    destruct (rewire_endpoint_char sc_N1 c d r2 x) as [Hx_id | [prx Hx_fr]];
    destruct (rewire_endpoint_char sc_N1 c d r2 y) as [Hy_id | [pry Hy_fr]].
    - rewrite Hx_id, Hy_id in Heq. exact Heq.
    - exfalso. rewrite Hx_id, Hy_fr in Heq.
      assert (Hx_agent : has_agent A sc_N1 (fst x)).
      { exact (has_agent_scN1_of_domain x Hx Hxa Hxb). }
      assert (Hle : fst x <= sc_M1).
      { unfold sc_M1. exact (agent_id_le_max_agent_id A sc_N1 (fst x) Hx_agent). }
      destruct x as [xa pa]; simpl in Heq.
      injection Heq as Hfst _. simpl in Hle. rewrite Hfst in Hle. unfold sc_M1 in Hle.
      pose proof (fresh_id_gt_max A sc_N1 (fst pry)) as Hgt. lia.
    - exfalso. rewrite Hx_fr, Hy_id in Heq.
      assert (Hy_agent : has_agent A sc_N1 (fst y)).
      { exact (has_agent_scN1_of_domain y Hy Hya Hyb). }
      assert (Hle : fst y <= sc_M1).
      { unfold sc_M1. exact (agent_id_le_max_agent_id A sc_N1 (fst y) Hy_agent). }
      destruct y as [ya pa]; simpl in Heq.
      injection Heq as Hfst _. simpl in Hle. rewrite <- Hfst in Hle. unfold sc_M1 in Hle.
      pose proof (fresh_id_gt_max A sc_N1 (fst prx)) as Hgt. lia.
    - rewrite Hx_fr, Hy_fr in Heq.
      assert (Hpr : prx = pry).
      { exact (freshen_pr_inj A sc_N1 prx pry Heq). }
      assert (Hx_agent : has_agent A sc_N1 (fst x)).
      { exact (has_agent_scN1_of_domain x Hx Hxa Hxb). }
      assert (Hy_agent : has_agent A sc_N1 (fst y)).
      { exact (has_agent_scN1_of_domain y Hy Hya Hyb). }
      destruct (rewire_to_freshen_is_handoff_bound A Ar sc_N1 c d r2
                  (proj1 Hap_cd) Hc2 Hr2 x prx Hx_agent Hx_fr)
        as [posx [ccx [Hxpos [Hccx [Hcinx Hhox]]]]].
      destruct (rewire_to_freshen_is_handoff_bound A Ar sc_N1 c d r2
                  (proj1 Hap_cd) Hc2 Hr2 y pry Hy_agent Hy_fr)
        as [posy [ccy [Hypos [Hccy [Hciny Hoy]]]]].
      assert (Hpos : posx = posy).
      { exact (handoff_ports_distinct_positions A Ar r2 Hc2 Hr2 posx posy ccx ccy
                 Hccx Hccy Hcinx Hciny prx pry Hhox Hoy Hpr). }
      rewrite Hpos in Hxpos. rewrite Hxpos, <- Hypos. reflexivity.
  Qed.

  (* An [N] terminal of an [r2] resolution from a [c d] wire-bound port is
     never at [c] or [d] (a bound port of port ≥ 1 contradicts the terminal's
     [is_bound_port] = false; port 0 would force the last chain node to be the
     other main port, which is not wire-bound), and is either an [N] port or
     a freshened [r2]-RHS hand-off port. *)
  Local Lemma N_terminal_not_cd (p q : port_ref)
      (Hp : is_wire_bound_pos A Ar c d r2 p = true)
      (Hres : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 p = Some q) :
    fst q <> c /\ fst q <> d /\
    (has_agent A N (fst q) \/ exists pr, q = freshen_pr A N pr /\
       In (fst pr) (map fst (nt_agents (ru_rhs r2)))).
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 sc_bb2 p q Hres)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    assert (Hbterm_wb : is_wire_bound_pos A Ar c d r2 bterm = true).
    { exact (t_chain_elems_wire_bound A Ar N c d r2 (Ar (fst (ru_lhs r2)))
               (Ar (snd (ru_lhs r2))) Hcd Hc2 p (p :: tl) Htc Hp bterm
               (t_last_In (p :: tl) bterm Hlast)). }
    destruct Hfe_or as [[Hfe Hnb] | [f [i [cc [ph Hbody]]]]].
    - assert (Hhl : has_link A N bterm q).
      { exact (has_link_of_far_Some bterm q Hfe). }
      assert (Hag_q : has_agent A N (fst q)).
      { destruct Hhl as [Hlin | Hlin].
        - exact (proj1 (link_end_arity (bterm, q) Hlin q (or_intror eq_refl))).
        - exact (proj1 (link_end_arity (q, bterm) Hlin q (or_introl eq_refl))). }
      assert (Hle_q : forall lab : A, agent_label A N (fst q) = Some lab -> snd q <= Ar lab).
      { destruct Hhl as [Hlin | Hlin].
        - exact (proj2 (link_end_arity (bterm, q) Hlin q (or_intror eq_refl))).
        - exact (proj2 (link_end_arity (q, bterm) Hlin q (or_introl eq_refl))). }
      assert (Hbp_c0 : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (c, 0) = None).
      { unfold bound_pos_of. simpl. destruct (Nat.eqb c c) eqn:E; [reflexivity | apply Nat.eqb_neq in E; congruence]. }
      assert (Hbp_d0 : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (d, 0) = None).
      { unfold bound_pos_of. simpl. destruct (Nat.eqb d c) eqn:E; [apply Nat.eqb_eq in E; congruence |].
        destruct (Nat.eqb d d) eqn:E2; [reflexivity | apply Nat.eqb_neq in E2; congruence]. }
      split; [|split].
      + intro Hfc. destruct (Nat.eqb (snd q) 0) eqn:E0.
        * apply Nat.eqb_eq in E0.
          assert (Hq : q = (c, 0)).
          { destruct q as [qx px]; simpl in *; subst qx; subst px; reflexivity. }
          subst q.
          assert (Hhlc : has_link A N (c, 0) bterm).
          { exact (proj2 (has_link_sym A N (c, 0) bterm) Hhl). }
          assert (Heq : (d, 0) = bterm).
          { exact (link_unique A Ar N Hwf (c, 0) (d, 0) bterm Hlink_cd Hhlc). }
          subst bterm. unfold is_wire_bound_pos in Hbterm_wb.
          rewrite Hbp_d0 in Hbterm_wb. discriminate Hbterm_wb.
        * apply Nat.eqb_neq in E0. assert (Hge : 1 <= snd q) by lia.
          assert (Hle : snd q <= Ar (fst (ru_lhs r2))).
          { apply (Hle_q (fst (ru_lhs r2))). rewrite Hfc. exact Hol3. }
          assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q = Some (snd q - 1)).
          { destruct q as [qx px]; cbn [fst snd] in *; rewrite Hfc.
            unfold bound_pos_of. cbv zeta.
            rewrite Nat.eqb_refl.
            rewrite (proj2 (Nat.leb_le 1 px) Hge), (proj2 (Nat.leb_le px (Ar (fst (ru_lhs r2)))) Hle).
            reflexivity. }
          unfold is_bound_port in Hnb. rewrite Hbp in Hnb. discriminate Hnb.
      + intro Hfd. destruct (Nat.eqb (snd q) 0) eqn:E0.
        * apply Nat.eqb_eq in E0.
          assert (Hq : q = (d, 0)).
          { destruct q as [qx px]; simpl in *; subst qx; subst px; reflexivity. }
          subst q.
          assert (Hhld : has_link A N (d, 0) bterm).
          { exact (proj2 (has_link_sym A N (d, 0) bterm) Hhl). }
          assert (Heq : (c, 0) = bterm).
          { exact (link_unique A Ar N Hwf (d, 0) (c, 0) bterm
                     (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd) Hhld). }
          subst bterm. unfold is_wire_bound_pos in Hbterm_wb.
          rewrite Hbp_c0 in Hbterm_wb. discriminate Hbterm_wb.
        * apply Nat.eqb_neq in E0. assert (Hge : 1 <= snd q) by lia.
          assert (Hle : snd q <= Ar (snd (ru_lhs r2))).
          { apply (Hle_q (snd (ru_lhs r2))). rewrite Hfd. exact Hol4. }
          assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d q
                        = Some (Ar (fst (ru_lhs r2)) + (snd q - 1))).
          { destruct q as [qx px]; cbn [fst snd] in *; rewrite Hfd.
            unfold bound_pos_of. cbv zeta.
            destruct (Nat.eqb d c) eqn:E; [apply Nat.eqb_eq in E; exfalso; apply Hcd; symmetry; exact E |].
            rewrite Nat.eqb_refl.
            rewrite (proj2 (Nat.leb_le 1 px) Hge), (proj2 (Nat.leb_le px (Ar (snd (ru_lhs r2)))) Hle).
            reflexivity. }
          unfold is_bound_port in Hnb. rewrite Hbp in Hnb. discriminate Hnb.
      + left. exact Hag_q.
    - destruct Hbody as [Hf [Hib [Hwp [Hbp [Hcc [Hcin [Hho Hqe]]]]]]].
      split; [|split].
      + intro Hfc. destruct q as [qx px]. simpl in Hfc.
        unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh _. rewrite Hfc in Hfresh.
        assert (Hc : has_agent A N c).
        { unfold has_agent. rewrite Hol3. discriminate. }
        pose proof (fresh_id_above_all A N (fst ph) c Hc) as Hgt. lia.
      + intro Hfd. destruct q as [qx px]. simpl in Hfd.
        unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh _. rewrite Hfd in Hfresh.
        assert (Hd : has_agent A N d).
        { unfold has_agent. rewrite Hol4. discriminate. }
        pose proof (fresh_id_above_all A N (fst ph) d Hd) as Hgt. lia.
      + right. exists ph. split; [exact Hqe |].
        exact (handoff_port_in_rhs_r2 cc Hcin ph Hho).
  Qed.

  (* [r1] mirror of [N_terminal_not_cd]. *)
  Local Lemma N_terminal_not_ab (p q : port_ref)
      (Hp : is_wire_bound_pos A Ar a b r1 p = true)
      (Hres : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p = Some q) :
    fst q <> a /\ fst q <> b /\
    (has_agent A N (fst q) \/ exists pr, q = freshen_pr A N pr /\
       In (fst pr) (map fst (nt_agents (ru_rhs r1)))).
  Proof.
    destruct (resolve_ho_gives_t_chain A Ar N a b r1 Hc1 sc_bb1 p q Hres)
      as [tl [bterm [Htc [Hlast Hfe_or]]]].
    assert (Hbterm_wb : is_wire_bound_pos A Ar a b r1 bterm = true).
    { exact (t_chain_elems_wire_bound A Ar N a b r1 (Ar (fst (ru_lhs r1)))
               (Ar (snd (ru_lhs r1))) Hab Hc1 p (p :: tl) Htc Hp bterm
               (t_last_In (p :: tl) bterm Hlast)). }
    destruct Hfe_or as [[Hfe Hnb] | [f [i [cc [ph Hbody]]]]].
    - assert (Hhl : has_link A N bterm q).
      { exact (has_link_of_far_Some bterm q Hfe). }
      assert (Hag_q : has_agent A N (fst q)).
      { destruct Hhl as [Hlin | Hlin].
        - exact (proj1 (link_end_arity (bterm, q) Hlin q (or_intror eq_refl))).
        - exact (proj1 (link_end_arity (q, bterm) Hlin q (or_introl eq_refl))). }
      assert (Hle_q : forall lab : A, agent_label A N (fst q) = Some lab -> snd q <= Ar lab).
      { destruct Hhl as [Hlin | Hlin].
        - exact (proj2 (link_end_arity (bterm, q) Hlin q (or_intror eq_refl))).
        - exact (proj2 (link_end_arity (q, bterm) Hlin q (or_introl eq_refl))). }
      assert (Hbp_a0 : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (a, 0) = None).
      { unfold bound_pos_of. simpl. destruct (Nat.eqb a a) eqn:E; [reflexivity | apply Nat.eqb_neq in E; congruence]. }
      assert (Hbp_b0 : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b (b, 0) = None).
      { unfold bound_pos_of. simpl. destruct (Nat.eqb b a) eqn:E; [apply Nat.eqb_eq in E; congruence |].
        destruct (Nat.eqb b b) eqn:E2; [reflexivity | apply Nat.eqb_neq in E2; congruence]. }
      split; [|split].
      + intro Hfa. destruct (Nat.eqb (snd q) 0) eqn:E0.
        * apply Nat.eqb_eq in E0.
          assert (Hq : q = (a, 0)).
          { destruct q as [qx px]; simpl in *; subst qx; subst px; reflexivity. }
          subst q.
          assert (Hhla : has_link A N (a, 0) bterm).
          { exact (proj2 (has_link_sym A N (a, 0) bterm) Hhl). }
          assert (Heq : (b, 0) = bterm).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) bterm Hlink_ab Hhla). }
          subst bterm. unfold is_wire_bound_pos in Hbterm_wb.
          rewrite Hbp_b0 in Hbterm_wb. discriminate Hbterm_wb.
        * apply Nat.eqb_neq in E0. assert (Hge : 1 <= snd q) by lia.
          assert (Hle : snd q <= Ar (fst (ru_lhs r1))).
          { apply (Hle_q (fst (ru_lhs r1))). rewrite Hfa. exact Hol1. }
          assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q = Some (snd q - 1)).
          { destruct q as [qx px]; cbn [fst snd] in *; rewrite Hfa.
            unfold bound_pos_of. cbv zeta.
            rewrite Nat.eqb_refl.
            rewrite (proj2 (Nat.leb_le 1 px) Hge), (proj2 (Nat.leb_le px (Ar (fst (ru_lhs r1)))) Hle).
            reflexivity. }
          unfold is_bound_port in Hnb. rewrite Hbp in Hnb. discriminate Hnb.
      + intro Hfb. destruct (Nat.eqb (snd q) 0) eqn:E0.
        * apply Nat.eqb_eq in E0.
          assert (Hq : q = (b, 0)).
          { destruct q as [qx px]; simpl in *; subst qx; subst px; reflexivity. }
          subst q.
          assert (Hhlb : has_link A N (b, 0) bterm).
          { exact (proj2 (has_link_sym A N (b, 0) bterm) Hhl). }
          assert (Heq : (a, 0) = bterm).
          { exact (link_unique A Ar N Hwf (b, 0) (a, 0) bterm
                     (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab) Hhlb). }
          subst bterm. unfold is_wire_bound_pos in Hbterm_wb.
          rewrite Hbp_a0 in Hbterm_wb. discriminate Hbterm_wb.
        * apply Nat.eqb_neq in E0. assert (Hge : 1 <= snd q) by lia.
          assert (Hle : snd q <= Ar (snd (ru_lhs r1))).
          { apply (Hle_q (snd (ru_lhs r1))). rewrite Hfb. exact Hol2. }
          assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b q
                        = Some (Ar (fst (ru_lhs r1)) + (snd q - 1))).
          { destruct q as [qx px]; cbn [fst snd] in *; rewrite Hfb.
            unfold bound_pos_of. cbv zeta.
            destruct (Nat.eqb b a) eqn:E; [apply Nat.eqb_eq in E; exfalso; apply Hab; symmetry; exact E |].
            rewrite Nat.eqb_refl.
            rewrite (proj2 (Nat.leb_le 1 px) Hge), (proj2 (Nat.leb_le px (Ar (snd (ru_lhs r1)))) Hle).
            reflexivity. }
          unfold is_bound_port in Hnb. rewrite Hbp in Hnb. discriminate Hnb.
      + left. exact Hag_q.
    - destruct Hbody as [Hf [Hib [Hwp [Hbp [Hcc [Hcin [Hho Hqe]]]]]]].
      split; [|split].
      + intro Hfa. destruct q as [qx px]. simpl in Hfa.
        unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh _. rewrite Hfa in Hfresh.
        assert (Ha : has_agent A N a).
        { unfold has_agent. rewrite Hol1. discriminate. }
        pose proof (fresh_id_above_all A N (fst ph) a Ha) as Hgt. lia.
      + intro Hfb. destruct q as [qx px]. simpl in Hfb.
        unfold freshen_pr in Hqe. simpl in Hqe.
        injection Hqe as Hfresh _. rewrite Hfb in Hfresh.
        assert (Hb : has_agent A N b).
        { unfold has_agent. rewrite Hol2. discriminate. }
        pose proof (fresh_id_above_all A N (fst ph) b Hb) as Hgt. lia.
      + right. exists ph. split; [exact Hqe |].
        exact (handoff_port_in_rhs_r1 cc Hcin ph Hho).
  Qed.

  (* Canonical rewire of a canonical link acts endpoint-wise. *)
  Local Lemma crw1'_mk_link (e1 e2 : port_ref) :
    crw1' (mk_link e1 e2) = mk_link (rw1'e e1) (rw1'e e2).
  Proof.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - assert (Hml : mk_link e1 e2 = (e1, e2)). { unfold mk_link. rewrite Hleb. reflexivity. }
      rewrite Hml. unfold crw1', rw1', rewire_link, rw1'e. simpl. reflexivity.
    - assert (Hml : mk_link e1 e2 = (e2, e1)). { unfold mk_link. rewrite Hleb. reflexivity. }
      rewrite Hml. unfold crw1', rw1', rewire_link, rw1'e. simpl. apply mk_link_comm.
  Qed.

  Local Lemma crw2_mk_link (e1 e2 : port_ref) :
    crw2 (mk_link e1 e2) = mk_link (rw2e e1) (rw2e e2).
  Proof.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - assert (Hml : mk_link e1 e2 = (e1, e2)). { unfold mk_link. rewrite Hleb. reflexivity. }
      rewrite Hml. unfold crw2, rw2, rewire_link, rw2e. simpl. reflexivity.
    - assert (Hml : mk_link e1 e2 = (e2, e1)). { unfold mk_link. rewrite Hleb. reflexivity. }
      rewrite Hml. unfold crw2, rw2, rewire_link, rw2e. simpl. apply mk_link_comm.
  Qed.

  (* Link-level injectivity of [crw1'] on [wl2]: every endpoint of an [N]
     wire link is classified by [N_terminal_not_cd], so the endpoint
     injectivity [rw1'e_inj_on_N_ports] applies with no non-crossing
     hypothesis. *)
  Local Lemma crw1'_inj_on_wl2 (l1 l2 : port_ref * port_ref) :
    In l1 wl2 -> In l2 wl2 -> crw1' l1 = crw1' l2 -> l1 = l2.
  Proof.
    intros H1 H2 Heq.
    destruct (wire_link_Some_of_In_wire_links_r2 l1 H1) as [cc1 [Hcc1 Hwl1]].
    destruct (wire_link_Some_of_In_wire_links_r2 l2 H2) as [cc2 [Hcc2 Hwl2]].
    destruct (wire_link_Some_char A Ar N c d r2 cc1 l1 Hwl1)
      as [i1 [j1 [qi1 [qj1 [Hwp1 [Hres_i1 [Hres_j1 Hl1]]]]]]].
    destruct (wire_link_Some_char A Ar N c d r2 cc2 l2 Hwl2)
      as [i2 [j2 [qi2 [qj2 [Hwp2 [Hres_i2 [Hres_j2 Hl2]]]]]]].
    assert (Hi1_lt : i1 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc1 Hcc1 i1
               (proj1 (wire_positions_contains A cc1 i1 j1 Hwp1))). }
    assert (Hj1_lt : j1 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc1 Hcc1 j1
               (proj2 (wire_positions_contains A cc1 i1 j1 Hwp1))). }
    assert (Hi2_lt : i2 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc2 Hcc2 i2
               (proj1 (wire_positions_contains A cc2 i2 j2 Hwp2))). }
    assert (Hj2_lt : j2 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc2 Hcc2 j2
               (proj2 (wire_positions_contains A cc2 i2 j2 Hwp2))). }
    assert (Hwb_i1 : is_wire_bound_pos A Ar c d r2
                       (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i1) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _
               (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j1)
               (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc1 Hcc1 i1 j1 Hwp1 Hi1_lt)). }
    assert (Hwb_j1 : is_wire_bound_pos A Ar c d r2
                       (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j1) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _
               (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i1)
               (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _
                 (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc1 Hcc1 i1 j1 Hwp1 Hi1_lt))). }
    assert (Hwb_i2 : is_wire_bound_pos A Ar c d r2
                       (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _
               (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j2)
               (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc2 Hcc2 i2 j2 Hwp2 Hi2_lt)). }
    assert (Hwb_j2 : is_wire_bound_pos A Ar c d r2
                       (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j2) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _
               (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2)
               (wire_partner_sym A Ar c d r2 Hcd Hc2 _ _
                 (wire_partner_of_bound_pos A Ar c d r2 Hcd Hc2 cc2 Hcc2 i2 j2 Hwp2 Hi2_lt))). }
    assert (Hres_i1' : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2
                         (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i1) = Some qi1).
    { unfold sc_bb2. exact Hres_i1. }
    assert (Hres_j1' : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2
                         (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j1) = Some qj1).
    { unfold sc_bb2. exact Hres_j1. }
    assert (Hres_i2' : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2
                         (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i2) = Some qi2).
    { unfold sc_bb2. exact Hres_i2. }
    assert (Hres_j2' : resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2
                         (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j2) = Some qj2).
    { unfold sc_bb2. exact Hres_j2. }
    destruct (N_terminal_not_cd _ qi1 Hwb_i1 Hres_i1') as [Hqi1_c [Hqi1_d Hdom_i1]].
    destruct (N_terminal_not_cd _ qj1 Hwb_j1 Hres_j1') as [Hqj1_c [Hqj1_d Hdom_j1]].
    destruct (N_terminal_not_cd _ qi2 Hwb_i2 Hres_i2') as [Hqi2_c [Hqi2_d Hdom_i2]].
    destruct (N_terminal_not_cd _ qj2 Hwb_j2 Hres_j2') as [Hqj2_c [Hqj2_d Hdom_j2]].
    rewrite Hl1, Hl2 in Heq.
    rewrite (crw1'_mk_link qi1 qj1), (crw1'_mk_link qi2 qj2) in Heq.
    destruct (mk_link_eq_cases _ _ _ _ Heq) as [[E1 E2] | [E1 E2]].
    - assert (Hqi : qi1 = qi2).
      { exact (rw1'e_inj_on_N_ports qi1 qi2 Hdom_i1 Hdom_i2 Hqi1_c Hqi1_d Hqi2_c Hqi2_d E1). }
      assert (Hqj : qj1 = qj2).
      { exact (rw1'e_inj_on_N_ports qj1 qj2 Hdom_j1 Hdom_j2 Hqj1_c Hqj1_d Hqj2_c Hqj2_d E2). }
      rewrite Hl1, Hl2, Hqi, Hqj. reflexivity.
    - assert (Hqi : qi1 = qj2).
      { exact (rw1'e_inj_on_N_ports qi1 qj2 Hdom_i1 Hdom_j2 Hqi1_c Hqi1_d Hqj2_c Hqj2_d E1). }
      assert (Hqj : qj1 = qi2).
      { exact (rw1'e_inj_on_N_ports qj1 qi2 Hdom_j1 Hdom_i2 Hqj1_c Hqj1_d Hqi2_c Hqi2_d E2). }
      rewrite Hl1, Hl2, Hqi, Hqj. apply mk_link_comm.
  Qed.

  (* [r1] mirror of [crw1'_inj_on_wl2]. *)
  Local Lemma crw2_inj_on_wl1 (l1 l2 : port_ref * port_ref) :
    In l1 wl1 -> In l2 wl1 -> crw2 l1 = crw2 l2 -> l1 = l2.
  Proof.
    intros H1 H2 Heq.
    destruct (wire_link_Some_of_In_wire_links l1 H1) as [cc1 [Hcc1 Hwl1]].
    destruct (wire_link_Some_of_In_wire_links l2 H2) as [cc2 [Hcc2 Hwl2]].
    destruct (wire_link_Some_char A Ar N a b r1 cc1 l1 Hwl1)
      as [i1 [j1 [qi1 [qj1 [Hwp1 [Hres_i1 [Hres_j1 Hl1]]]]]]].
    destruct (wire_link_Some_char A Ar N a b r1 cc2 l2 Hwl2)
      as [i2 [j2 [qi2 [qj2 [Hwp2 [Hres_i2 [Hres_j2 Hl2]]]]]]].
    assert (Hi1_lt : i1 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc1 Hcc1 i1
               (proj1 (wire_positions_contains A cc1 i1 j1 Hwp1))). }
    assert (Hj1_lt : j1 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc1 Hcc1 j1
               (proj2 (wire_positions_contains A cc1 i1 j1 Hwp1))). }
    assert (Hi2_lt : i2 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc2 Hcc2 i2
               (proj1 (wire_positions_contains A cc2 i2 j2 Hwp2))). }
    assert (Hj2_lt : j2 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc2 Hcc2 j2
               (proj2 (wire_positions_contains A cc2 i2 j2 Hwp2))). }
    assert (Hwb_i1 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j1)
               (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc1 Hcc1 i1 j1 Hwp1 Hi1_lt)). }
    assert (Hwb_j1 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j1) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1)
               (wire_partner_sym A Ar a b r1 Hab Hc1 _ _
                 (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc1 Hcc1 i1 j1 Hwp1 Hi1_lt))). }
    assert (Hwb_i2 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i2) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j2)
               (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc2 Hcc2 i2 j2 Hwp2 Hi2_lt)). }
    assert (Hwb_j2 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j2) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i2)
               (wire_partner_sym A Ar a b r1 Hab Hc1 _ _
                 (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc2 Hcc2 i2 j2 Hwp2 Hi2_lt))). }
    assert (Hres_i1' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1) = Some qi1).
    { unfold sc_bb1. exact Hres_i1. }
    assert (Hres_j1' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j1) = Some qj1).
    { unfold sc_bb1. exact Hres_j1. }
    assert (Hres_i2' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i2) = Some qi2).
    { unfold sc_bb1. exact Hres_i2. }
    assert (Hres_j2' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j2) = Some qj2).
    { unfold sc_bb1. exact Hres_j2. }
    destruct (N_terminal_not_ab _ qi1 Hwb_i1 Hres_i1') as [Hqi1_a [Hqi1_b Hdom_i1]].
    destruct (N_terminal_not_ab _ qj1 Hwb_j1 Hres_j1') as [Hqj1_a [Hqj1_b Hdom_j1]].
    destruct (N_terminal_not_ab _ qi2 Hwb_i2 Hres_i2') as [Hqi2_a [Hqi2_b Hdom_i2]].
    destruct (N_terminal_not_ab _ qj2 Hwb_j2 Hres_j2') as [Hqj2_a [Hqj2_b Hdom_j2]].
    rewrite Hl1, Hl2 in Heq.
    rewrite (crw2_mk_link qi1 qj1), (crw2_mk_link qi2 qj2) in Heq.
    destruct (mk_link_eq_cases _ _ _ _ Heq) as [[E1 E2] | [E1 E2]].
    - assert (Hqi : qi1 = qi2).
      { exact (rw2e_inj_on_N_ports qi1 qi2 Hdom_i1 Hdom_i2 Hqi1_a Hqi1_b Hqi2_a Hqi2_b E1). }
      assert (Hqj : qj1 = qj2).
      { exact (rw2e_inj_on_N_ports qj1 qj2 Hdom_j1 Hdom_j2 Hqj1_a Hqj1_b Hqj2_a Hqj2_b E2). }
      rewrite Hl1, Hl2, Hqi, Hqj. reflexivity.
    - assert (Hqi : qi1 = qj2).
      { exact (rw2e_inj_on_N_ports qi1 qj2 Hdom_i1 Hdom_j2 Hqi1_a Hqi1_b Hqj2_a Hqj2_b E1). }
      assert (Hqj : qj1 = qi2).
      { exact (rw2e_inj_on_N_ports qj1 qi2 Hdom_j1 Hdom_i2 Hqj1_a Hqj1_b Hqi2_a Hqi2_b E2). }
      rewrite Hl1, Hl2, Hqi, Hqj. apply mk_link_comm.
  Qed.

  (* An [N] agent outside [a b c d], or a freshened [r1]-RHS port, is an
     agent of [sc_N12] (blocks [sc_C] / [sc_F1]). *)
  Local Lemma has_agent_sc_N12_of_terminal_domain (x : port_ref)
      (Hx : has_agent A N (fst x)
            \/ exists pr, x = freshen_pr A N pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r1))))
      (Hxa : fst x <> a) (Hxb : fst x <> b)
      (Hxc : fst x <> c) (Hxd : fst x <> d) :
    has_agent A sc_N12 (fst x).
  Proof.
    destruct Hx as [Hx | [pr [Hxe Hpr]]].
    - apply has_agent_sc_N12_of_block. left.
      exact (in_ids_C_of_not_abcd (fst x) Hx Hxa Hxb Hxc Hxd).
    - subst x. apply has_agent_sc_N12_of_block. right. left.
      unfold freshen_pr. simpl.
      exact (in_ids_F1_of_rhs pr Hpr).
  Qed.

  (* The [sc_N2]-relative rewire [rw2e] of an [r1] resolution terminal
     whose link is not incident to a [c d] wire-bound port lands in
     [sc_N12]: the identity case stays at an [N] agent outside [a b c d]
     or at a freshened [r1]-RHS port (a [c d] port ≥ 1 would be a hand-off
     by [crux_conn_handoff], hence freshened, and port 0 is excluded by
     [resolve_ho_N_not_cd_main]); the freshen case is a freshened
     [r2]-RHS port ([sc_F2p]). *)
  Local Lemma has_agent_sc_N12_of_rw2e_r1_terminal (l : port_ref * port_ref) (p qi : port_ref)
      (Hp : is_wire_bound_pos A Ar a b r1 p = true)
      (Hres : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p = Some qi)
      (Hlink_end : link_end l qi)
      (Hinc : link_incident_wire_bound A Ar c d r2 l = false) :
    has_agent A sc_N12 (fst (rw2e qi)).
  Proof.
    destruct (N_terminal_not_ab _ qi Hp Hres) as [Hqa [Hqb Hdom]].
    unfold rw2e.
    destruct (rewire_endpoint_char sc_N1 c d r2 qi) as [Hid | [pr Hfr]].
    - rewrite Hid.
      apply (has_agent_sc_N12_of_terminal_domain qi Hdom Hqa Hqb).
      + intro Hfc. destruct (Nat.eqb (snd qi) 0) eqn:E0.
        * apply Nat.eqb_eq in E0.
          assert (Hq : qi = (c, 0)).
          { destruct qi as [qx px]; cbn [fst snd] in *; subst qx; subst px; reflexivity. }
          exact (proj1 (resolve_ho_N_not_cd_main _ qi Hp Hres) Hq).
        * apply Nat.eqb_neq in E0. assert (Hge : 1 <= snd qi) by lia.
          assert (Hle : snd qi <= Ar (fst (ru_lhs r2))).
          { destruct (resolve_ho_split A Ar N a b r1 sc_bb1 p qi Hres) as [Hplain | Hfresh].
            - destruct (resolve_wire_endpoint_Some_in_N A Ar N a b r1 sc_bb1 p qi Hplain)
                as [li [Hlin Hlend]].
              assert (Hlab : agent_label A N (fst qi) = Some (fst (ru_lhs r2))).
              { rewrite Hfc. exact Hol3. }
              exact (proj2 (link_end_arity li Hlin qi Hlend) _ Hlab).
            - destruct Hfresh as [ph [_ Hqe]].
              exfalso. destruct qi as [qx px]. cbn [fst snd] in *.
              unfold freshen_pr in Hqe. simpl in Hqe.
              injection Hqe as Hfresh _. rewrite Hfc in Hfresh.
              assert (Hc : has_agent A N c).
              { unfold has_agent. rewrite Hol3. discriminate. }
              pose proof (fresh_id_above_all A N (fst ph) c Hc) as Hgt. lia. }
          assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d qi
                        = Some (snd qi - 1)).
          { destruct qi as [qx px]; cbn [fst snd] in *; rewrite Hfc.
            unfold bound_pos_of. cbv zeta.
            rewrite Nat.eqb_refl.
            rewrite (proj2 (Nat.leb_le 1 px) Hge), (proj2 (Nat.leb_le px (Ar (fst (ru_lhs r2)))) Hle).
            reflexivity. }
          assert (Hrng : snd qi - 1 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) by lia.
          destruct (crux_conn_handoff l r2 Hc2 Hr2 c d Hinc qi Hlink_end (snd qi - 1) Hrng Hbp)
            as [cc [pr' [Hcb [Hho _]]]].
          assert (Hrw : rewire_endpoint A Ar sc_N1 c d r2 qi = freshen_pr A sc_N1 pr').
          { destruct qi as [qx px]; cbn [fst snd] in *.
            rewrite Hfc. cbn [rewire_endpoint].
            rewrite Nat.eqb_refl.
            destruct ((1 <=? px) && (px <=? Ar (fst (ru_lhs r2)))) eqn:E';
              [|apply andb_false_iff in E'; destruct E' as [E' | E']; apply Nat.leb_gt in E'; lia].
            unfold rewire_at_bound. rewrite Hcb, Hho. reflexivity. }
          rewrite Hrw in Hid.
          assert (Hfst : fst (freshen_pr A sc_N1 pr') = c).
          { rewrite Hid. exact Hfc. }
          unfold freshen_pr in Hfst. simpl in Hfst.
          assert (HcN1 : has_agent A sc_N1 c).
          { apply (has_agent_scN1_of_domain (c, 0)).
            - left. cbn [fst]. unfold has_agent. rewrite Hol3. discriminate.
            - apply not_eq_sym. exact (proj1 Hdisj).
            - apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))). }
          pose proof (fresh_id_above_all A sc_N1 (fst pr') c HcN1) as Hgt. lia.
      + intro Hfd. destruct (Nat.eqb (snd qi) 0) eqn:E0.
        * apply Nat.eqb_eq in E0.
          assert (Hq : qi = (d, 0)).
          { destruct qi as [qx px]; cbn [fst snd] in *; subst qx; subst px; reflexivity. }
          exact (proj2 (resolve_ho_N_not_cd_main _ qi Hp Hres) Hq).
        * apply Nat.eqb_neq in E0. assert (Hge : 1 <= snd qi) by lia.
          assert (Hle : snd qi <= Ar (snd (ru_lhs r2))).
          { destruct (resolve_ho_split A Ar N a b r1 sc_bb1 p qi Hres) as [Hplain | Hfresh].
            - destruct (resolve_wire_endpoint_Some_in_N A Ar N a b r1 sc_bb1 p qi Hplain)
                as [li [Hlin Hlend]].
              assert (Hlab : agent_label A N (fst qi) = Some (snd (ru_lhs r2))).
              { rewrite Hfd. exact Hol4. }
              exact (proj2 (link_end_arity li Hlin qi Hlend) _ Hlab).
            - destruct Hfresh as [ph [_ Hqe]].
              exfalso. destruct qi as [qx px]. cbn [fst snd] in *.
              unfold freshen_pr in Hqe. simpl in Hqe.
              injection Hqe as Hfresh _. rewrite Hfd in Hfresh.
              assert (Hd : has_agent A N d).
              { unfold has_agent. rewrite Hol4. discriminate. }
              pose proof (fresh_id_above_all A N (fst ph) d Hd) as Hgt. lia. }
          assert (Hbp : bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d qi
                        = Some (Ar (fst (ru_lhs r2)) + (snd qi - 1))).
          { destruct qi as [qx px]; cbn [fst snd] in *; rewrite Hfd.
            unfold bound_pos_of. cbv zeta.
            destruct (Nat.eqb d c) eqn:E; [apply Nat.eqb_eq in E; exfalso; apply Hcd; symmetry; exact E |].
            rewrite Nat.eqb_refl.
            rewrite (proj2 (Nat.leb_le 1 px) Hge), (proj2 (Nat.leb_le px (Ar (snd (ru_lhs r2)))) Hle).
            reflexivity. }
          assert (Hrng : Ar (fst (ru_lhs r2)) + (snd qi - 1) < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) by lia.
          destruct (crux_conn_handoff l r2 Hc2 Hr2 c d Hinc qi Hlink_end
                      (Ar (fst (ru_lhs r2)) + (snd qi - 1)) Hrng Hbp)
            as [cc [pr' [Hcb [Hho _]]]].
          assert (Hrw : rewire_endpoint A Ar sc_N1 c d r2 qi = freshen_pr A sc_N1 pr').
          { destruct qi as [qx px]; cbn [fst snd] in *.
            rewrite Hfd. cbn [rewire_endpoint].
            destruct (Nat.eqb d c) eqn:E; [apply Nat.eqb_eq in E; exfalso; apply Hcd; symmetry; exact E |].
            rewrite Nat.eqb_refl.
            destruct ((1 <=? px) && (px <=? Ar (snd (ru_lhs r2)))) eqn:E';
              [|apply andb_false_iff in E'; destruct E' as [E' | E']; apply Nat.leb_gt in E'; lia].
            unfold rewire_at_bound. rewrite Hcb, Hho. reflexivity. }
          rewrite Hrw in Hid.
          assert (Hfst : fst (freshen_pr A sc_N1 pr') = d).
          { rewrite Hid. exact Hfd. }
          unfold freshen_pr in Hfst. simpl in Hfst.
          assert (HdN1 : has_agent A sc_N1 d).
          { apply (has_agent_scN1_of_domain (d, 0)).
            - left. cbn [fst]. unfold has_agent. rewrite Hol4. discriminate.
            - apply not_eq_sym. exact (proj1 (proj2 Hdisj)).
            - apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
          pose proof (fresh_id_above_all A sc_N1 (fst pr') d HdN1) as Hgt. lia.
    - rewrite Hfr.
      assert (Hag : has_agent A sc_N1 (fst qi)).
      { exact (has_agent_scN1_of_domain qi Hdom Hqa Hqb). }
      destruct (rewire_to_freshen_is_handoff_bound A Ar sc_N1 c d r2 (proj1 Hap_cd) Hc2 Hr2 qi pr Hag Hfr)
        as [pos [cc [Hqpos [Hcb [Hcin Hho]]]]].
      apply has_agent_sc_N12_of_block. right. right.
      unfold freshen_pr. simpl.
      exact (in_ids_F2p_of_rhs pr (handoff_port_in_rhs_r2 cc Hcin pr Hho)).
  Qed.

  (* [canon_rename] is injective on [cwl1s]: a [crw2] output's endpoints
     are [sc_N12] agents ([has_agent_sc_N12_of_rw2e_r1_terminal]), so
     [sc_ni_inj] separates them, and [rw2e_inj_on_N_ports] pulls the
     separation back to the [N] endpoints. *)
  Local Lemma canon_rename_inj_on_cwl1s (l1 l2 : port_ref * port_ref) :
    In l1 cwl1s -> In l2 cwl1s -> canon_rename l1 = canon_rename l2 -> l1 = l2.
  Proof.
    intros H1 H2 Heq.
    unfold cwl1s in H1, H2.
    apply in_map_iff in H1 as [l1' [Hcrw1 Hl1']].
    apply in_map_iff in H2 as [l2' [Hcrw2 Hl2']].
    apply filter_In in Hl1' as [Hwl1' Hpred1].
    apply filter_In in Hl2' as [Hwl2' Hpred2].
    assert (Hinc1 : link_incident_wire_bound A Ar c d r2 l1' = false).
    { apply andb_true_iff in Hpred1 as [_ Hinc1]. apply negb_true_iff in Hinc1. exact Hinc1. }
    assert (Hinc2 : link_incident_wire_bound A Ar c d r2 l2' = false).
    { apply andb_true_iff in Hpred2 as [_ Hinc2]. apply negb_true_iff in Hinc2. exact Hinc2. }
    destruct (wire_link_Some_of_In_wire_links l1' Hwl1') as [cc1 [Hcc1 Hw1]].
    destruct (wire_link_Some_of_In_wire_links l2' Hwl2') as [cc2 [Hcc2 Hw2]].
    destruct (wire_link_Some_char A Ar N a b r1 cc1 l1' Hw1)
      as [i1 [j1 [qi1 [qj1 [Hwp1 [Hres_i1 [Hres_j1 Hl1]]]]]]].
    destruct (wire_link_Some_char A Ar N a b r1 cc2 l2' Hw2)
      as [i2 [j2 [qi2 [qj2 [Hwp2 [Hres_i2 [Hres_j2 Hl2]]]]]]].
    assert (Hi1_lt : i1 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc1 Hcc1 i1
               (proj1 (wire_positions_contains A cc1 i1 j1 Hwp1))). }
    assert (Hi2_lt : i2 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc2 Hcc2 i2
               (proj1 (wire_positions_contains A cc2 i2 j2 Hwp2))). }
    assert (Hwb_i1 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j1)
               (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc1 Hcc1 i1 j1 Hwp1 Hi1_lt)). }
    assert (Hwb_j1 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j1) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1)
               (wire_partner_sym A Ar a b r1 Hab Hc1 _ _
                 (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc1 Hcc1 i1 j1 Hwp1 Hi1_lt))). }
    assert (Hwb_i2 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i2) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j2)
               (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc2 Hcc2 i2 j2 Hwp2 Hi2_lt)). }
    assert (Hwb_j2 : is_wire_bound_pos A Ar a b r1
                       (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j2) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _
               (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i2)
               (wire_partner_sym A Ar a b r1 Hab Hc1 _ _
                 (wire_partner_of_bound_pos A Ar a b r1 Hab Hc1 cc2 Hcc2 i2 j2 Hwp2 Hi2_lt))). }
    assert (Hres_i1' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i1) = Some qi1).
    { unfold sc_bb1. exact Hres_i1. }
    assert (Hres_j1' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j1) = Some qj1).
    { unfold sc_bb1. exact Hres_j1. }
    assert (Hres_i2' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i2) = Some qi2).
    { unfold sc_bb1. exact Hres_i2. }
    assert (Hres_j2' : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1
                         (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j2) = Some qj2).
    { unfold sc_bb1. exact Hres_j2. }
    destruct (N_terminal_not_ab _ qi1 Hwb_i1 Hres_i1') as [Hqi1_a [Hqi1_b Hdom_i1]].
    destruct (N_terminal_not_ab _ qj1 Hwb_j1 Hres_j1') as [Hqj1_a [Hqj1_b Hdom_j1]].
    destruct (N_terminal_not_ab _ qi2 Hwb_i2 Hres_i2') as [Hqi2_a [Hqi2_b Hdom_i2]].
    destruct (N_terminal_not_ab _ qj2 Hwb_j2 Hres_j2') as [Hqj2_a [Hqj2_b Hdom_j2]].
    assert (Hend_i1 : link_end l1' qi1).
    { rewrite Hl1. unfold mk_link. destruct (PortRefOrder.leb qi1 qj1); simpl; [left | right]; reflexivity. }
    assert (Hend_j1 : link_end l1' qj1).
    { rewrite Hl1. unfold mk_link. destruct (PortRefOrder.leb qi1 qj1); simpl; [right | left]; reflexivity. }
    assert (Hend_i2 : link_end l2' qi2).
    { rewrite Hl2. unfold mk_link. destruct (PortRefOrder.leb qi2 qj2); simpl; [left | right]; reflexivity. }
    assert (Hend_j2 : link_end l2' qj2).
    { rewrite Hl2. unfold mk_link. destruct (PortRefOrder.leb qi2 qj2); simpl; [right | left]; reflexivity. }
    assert (Hag_i1 : has_agent A sc_N12 (fst (rw2e qi1))).
    { exact (has_agent_sc_N12_of_rw2e_r1_terminal l1' _ qi1 Hwb_i1 Hres_i1' Hend_i1 Hinc1). }
    assert (Hag_j1 : has_agent A sc_N12 (fst (rw2e qj1))).
    { exact (has_agent_sc_N12_of_rw2e_r1_terminal l1' _ qj1 Hwb_j1 Hres_j1' Hend_j1 Hinc1). }
    assert (Hag_i2 : has_agent A sc_N12 (fst (rw2e qi2))).
    { exact (has_agent_sc_N12_of_rw2e_r1_terminal l2' _ qi2 Hwb_i2 Hres_i2' Hend_i2 Hinc2). }
    assert (Hag_j2 : has_agent A sc_N12 (fst (rw2e qj2))).
    { exact (has_agent_sc_N12_of_rw2e_r1_terminal l2' _ qj2 Hwb_j2 Hres_j2' Hend_j2 Hinc2). }
    rewrite <- Hcrw1, <- Hcrw2 in Heq.
    rewrite Hl1, Hl2 in Heq.
    rewrite (crw2_mk_link qi1 qj1), (crw2_mk_link qi2 qj2) in Heq.
    rewrite (canon_rename_mk_link (rw2e qi1) (rw2e qj1)),
            (canon_rename_mk_link (rw2e qi2) (rw2e qj2)) in Heq.
    destruct (mk_link_eq_cases _ _ _ _ Heq) as [[E1 E2] | [E1 E2]].
    - injection E1 as Hcm_i Hsnd_i. injection E2 as Hcm_j Hsnd_j.
      assert (Hfi : fst (rw2e qi1) = fst (rw2e qi2)).
      { exact (sc_ni_inj _ _ Hag_i1 Hag_i2 Hcm_i). }
      assert (Hfj : fst (rw2e qj1) = fst (rw2e qj2)).
      { exact (sc_ni_inj _ _ Hag_j1 Hag_j2 Hcm_j). }
      assert (Hqi : rw2e qi1 = rw2e qi2).
      { destruct (rw2e qi1) as [x1 p1], (rw2e qi2) as [x2 p2]; cbn [fst snd] in *.
        assert (Hx : x1 = x2) by exact Hfi. subst x2. f_equal. exact Hsnd_i. }
      assert (Hqj : rw2e qj1 = rw2e qj2).
      { destruct (rw2e qj1) as [x1 p1], (rw2e qj2) as [x2 p2]; cbn [fst snd] in *.
        assert (Hx : x1 = x2) by exact Hfj. subst x2. f_equal. exact Hsnd_j. }
      assert (Hqi' : qi1 = qi2).
      { exact (rw2e_inj_on_N_ports qi1 qi2 Hdom_i1 Hdom_i2 Hqi1_a Hqi1_b Hqi2_a Hqi2_b Hqi). }
      assert (Hqj' : qj1 = qj2).
      { exact (rw2e_inj_on_N_ports qj1 qj2 Hdom_j1 Hdom_j2 Hqj1_a Hqj1_b Hqj2_a Hqj2_b Hqj). }
      rewrite <- Hcrw1, <- Hcrw2, Hl1, Hl2, Hqi', Hqj'. reflexivity.
    - injection E1 as Hcm_i Hsnd_i. injection E2 as Hcm_j Hsnd_j.
      assert (Hfi : fst (rw2e qi1) = fst (rw2e qj2)).
      { exact (sc_ni_inj _ _ Hag_i1 Hag_j2 Hcm_i). }
      assert (Hfj : fst (rw2e qj1) = fst (rw2e qi2)).
      { exact (sc_ni_inj _ _ Hag_j1 Hag_i2 Hcm_j). }
      assert (Hqi : rw2e qi1 = rw2e qj2).
      { destruct (rw2e qi1) as [x1 p1], (rw2e qj2) as [x2 p2]; cbn [fst snd] in *.
        assert (Hx : x1 = x2) by exact Hfi. subst x2. f_equal. exact Hsnd_i. }
      assert (Hqj : rw2e qj1 = rw2e qi2).
      { destruct (rw2e qj1) as [x1 p1], (rw2e qi2) as [x2 p2]; cbn [fst snd] in *.
        assert (Hx : x1 = x2) by exact Hfj. subst x2. f_equal. exact Hsnd_j. }
      assert (Hqi' : qi1 = qj2).
      { exact (rw2e_inj_on_N_ports qi1 qj2 Hdom_i1 Hdom_j2 Hqi1_a Hqi1_b Hqj2_a Hqj2_b Hqi). }
      assert (Hqj' : qj1 = qi2).
      { exact (rw2e_inj_on_N_ports qj1 qi2 Hdom_j1 Hdom_i2 Hqj1_a Hqj1_b Hqi2_a Hqi2_b Hqj). }
      rewrite <- Hcrw1, <- Hcrw2, Hl1, Hl2, Hqi', Hqj'.
      rewrite (mk_link_comm qj2 qi2). reflexivity.
  Qed.

  (* A [sc_N1] wire link of a connection is an element of [wl2p]. *)
  Local Lemma In_wl2p_of_wire_link (cc : connection A) (l : port_ref * port_ref)
      (Hcc : In cc (ru_conn r2))
      (Hwl : wire_link A Ar sc_N1 c d r2 cc = Some l) :
    In l wl2p.
  Proof.
    unfold wl2p, wire_links. apply In_In_remove_dup_links.
    apply in_flat_map. exists cc. split; [exact Hcc |].
    rewrite Hwl. simpl. left. reflexivity.
  Qed.

  (* Membership in a raw [wl2p] partition part gives a [wl2p] link. *)
  Local Lemma In_wl2p_of_raw_nc (l : port_ref * port_ref) :
    In l wl2p_raw_nc -> In l wl2p.
  Proof.
    intro Hx. unfold wl2p_raw_nc in Hx. apply in_flat_map in Hx as [cc [Hcc Hx]].
    destruct (is_crossing_r2_conn cc) eqn:E; destruct (wire_link A Ar sc_N1 c d r2 cc) eqn:Hwl;
      simpl in Hx; try destruct Hx.
    - subst p. apply (In_wl2p_of_wire_link cc l Hcc). exact Hwl.
    - destruct H.
  Qed.

  Local Lemma In_wl2p_of_raw_x (l : port_ref * port_ref) :
    In l wl2p_raw_x -> In l wl2p.
  Proof.
    intro Hx. unfold wl2p_raw_x in Hx. apply in_flat_map in Hx as [cc [Hcc Hx]].
    destruct (is_crossing_r2_conn cc) eqn:E; destruct (wire_link A Ar sc_N1 c d r2 cc) eqn:Hwl;
      simpl in Hx; try destruct Hx.
    - subst p. apply (In_wl2p_of_wire_link cc l Hcc). exact Hwl.
    - destruct H.
  Qed.

  Local Lemma NoDup_map_canon_rename_wl2p_nc : NoDup (map canon_rename wl2p_nc).
  Proof.
    apply (Injective_map_NoDup_in canon_rename).
    - intros x y Hx Hy Heq.
      unfold wl2p_nc in Hx, Hy. apply In_remove_dup_links in Hx, Hy.
      exact (canon_rename_inj_on_wl2p x y
               (In_wl2p_of_raw_nc x Hx) (In_wl2p_of_raw_nc y Hy) Heq).
    - unfold wl2p_nc. apply NoDup_remove_dup_links.
  Qed.

  Local Lemma NoDup_map_canon_rename_wl2p_x : NoDup (map canon_rename wl2p_x).
  Proof.
    apply (Injective_map_NoDup_in canon_rename).
    - intros x y Hx Hy Heq.
      unfold wl2p_x in Hx, Hy. apply In_remove_dup_links in Hx, Hy.
      exact (canon_rename_inj_on_wl2p x y
               (In_wl2p_of_raw_x x Hx) (In_wl2p_of_raw_x y Hy) Heq).
    - unfold wl2p_x. apply NoDup_remove_dup_links.
  Qed.

  Local Lemma NoDup_cwl2s : NoDup cwl2s.
  Proof.
    unfold cwl2s.
    apply (Injective_map_NoDup_in crw1').
    - intros x y Hx Hy Heq.
      apply filter_In in Hx as [Hx _]. apply filter_In in Hy as [Hy _].
      exact (crw1'_inj_on_wl2 x y Hx Hy Heq).
    - apply NoDup_filter. unfold wl2. apply NoDup_remove_dup_links.
  Qed.

  Local Lemma NoDup_map_canon_rename_cwl1s : NoDup (map canon_rename cwl1s).
  Proof.
    apply (Injective_map_NoDup_in canon_rename).
    - intros x y Hx Hy Heq. exact (canon_rename_inj_on_cwl1s x y Hx Hy Heq).
    - unfold cwl1s.
      apply (Injective_map_NoDup_in crw2).
      + intros x y Hx Hy Heq.
        apply filter_In in Hx as [Hx _]. apply filter_In in Hy as [Hy _].
        exact (crw2_inj_on_wl1 x y Hx Hy Heq).
      + apply NoDup_filter. unfold wl1. apply NoDup_remove_dup_links.
  Qed.

  (* HO version of [sc_wl_A]: no [Hnoho] premise. *)
  Local Lemma sc_wl_A_ho : Permutation (map canon_rename cwl1s) wl1p_nc.
  Proof.
    assert (Hexist : forall cc : connection A, In cc (ru_conn r1) ->
               is_crossing_r1_conn cc = false ->
               forall l : port_ref * port_ref,
               wire_link A Ar sc_N2 a b r1 cc = Some l ->
               exists lN, wire_link A Ar N a b r1 cc = Some lN).
    { intros cc Hcc Hcross l Hwl2.
      destruct (wire_link A Ar N a b r1 cc) as [lN|] eqn:HwlN.
      - exists lN. reflexivity.
      - exfalso.
        destruct (wire_link_Some_char A Ar sc_N2 a b r1 cc l Hwl2)
          as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
        assert (Hfst_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = a \/
                         fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = b).
        { unfold bound_port_of_pos. destruct (i <? Ar (fst (ru_lhs r1))); simpl; auto. }
        assert (Hfst_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = a \/
                         fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = b).
        { unfold bound_port_of_pos. destruct (j <? Ar (fst (ru_lhs r1))); simpl; auto. }
        assert (Hag_i : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i))).
        { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; unfold has_agent; [rewrite Hol1 | rewrite Hol2]; discriminate. }
        assert (Hag_j : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j))).
        { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; unfold has_agent; [rewrite Hol1 | rewrite Hol2]; discriminate. }
        assert (Hne_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) <> c /\
                        fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) <> d).
        { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; split.
          - exact (proj1 Hdisj). - exact (proj1 (proj2 Hdisj)).
          - exact (proj1 (proj2 (proj2 Hdisj))). - exact (proj2 (proj2 (proj2 Hdisj))). }
        assert (Hne_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) <> c /\
                        fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) <> d).
        { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; split.
          - exact (proj1 Hdisj). - exact (proj1 (proj2 Hdisj)).
          - exact (proj1 (proj2 (proj2 Hdisj))). - exact (proj2 (proj2 (proj2 Hdisj))). }
        destruct (resolve_N_Some_of_scN2_Some_ho _ _ _ Hag_i (proj1 Hne_i) (proj2 Hne_i) Hres1)
          as [q1 Hq1].
        destruct (resolve_N_Some_of_scN2_Some_ho _ _ _ Hag_j (proj1 Hne_j) (proj2 Hne_j) Hres2)
          as [q2 Hq2].
        unfold wire_link in HwlN. rewrite Hwp, Hq1, Hq2 in HwlN.
        discriminate HwlN. }
    apply NoDup_Permutation.
    - apply NoDup_map_canon_rename_cwl1s.
    - unfold wl1p_nc. apply NoDup_remove_dup_links.
    - intros x. split.
      + intros Hx. apply in_map_iff in Hx as [y [Hcan Hy]].
        unfold cwl1s in Hy. apply in_map_iff in Hy as [l [Hcrw Hfilt]].
        apply filter_In in Hfilt as [Hl Hpred].
        destruct (wire_link_Some_of_In_wire_links l Hl) as [cc [Hcc Hwl]].
        assert (Hcross : is_crossing_r1_conn cc = false).
        { apply (proj1 (pred_iff_crossing cc l Hwl)). exact Hpred. }
        assert (Hwl_sc : wire_link A Ar sc_N2 a b r1 cc = Some (canon_rename (crw2 l))).
        { exact (bridge_r2_nc_ho cc l Hcc Hwl Hcross). }
        unfold wl1p_nc. apply In_In_remove_dup_links.
        unfold wl1p_raw_nc. apply in_flat_map. exists cc. split; [exact Hcc|].
        rewrite Hcross, Hwl_sc. simpl. left. rewrite Hcrw. exact Hcan.
      + intros Hx. unfold wl1p_nc in Hx. apply In_remove_dup_links in Hx.
        unfold wl1p_raw_nc in Hx. apply in_flat_map in Hx as [cc [Hcc Hccx]].
        destruct (is_crossing_r1_conn cc) eqn:Hcross; [simpl in Hccx; destruct Hccx|].
        destruct (wire_link A Ar sc_N2 a b r1 cc) as [l|] eqn:Hwl2;
          [|simpl in Hccx; destruct Hccx].
        simpl in Hccx. destruct Hccx as [Hlx|Hfalse]; [|destruct Hfalse]. subst l.
        destruct (Hexist cc Hcc Hcross x Hwl2) as [lN HwlN].
        assert (Hwl_sc : wire_link A Ar sc_N2 a b r1 cc = Some (canon_rename (crw2 lN))).
        { exact (bridge_r2_nc_ho cc lN Hcc HwlN Hcross). }
        rewrite Hwl2 in Hwl_sc. injection Hwl_sc as Hx_eq. subst x.
        apply in_map_iff. exists (crw2 lN). split; [reflexivity|].
        unfold cwl1s. apply in_map_iff. exists lN. split; [reflexivity|].
        apply filter_In. split.
        * apply (In_wire_links_of_Some cc lN Hcc HwlN).
        * apply (proj2 (pred_iff_crossing cc lN HwlN)). exact Hcross.
  Qed.

  (* HO version of [sc_wl_B_nc]: no [Hnoho] premise. *)
  Local Lemma sc_wl_B_nc_ho : Permutation (map canon_rename wl2p_nc) cwl2s.
  Proof.
    assert (Hexist : forall cc : connection A, In cc (ru_conn r2) ->
               is_crossing_r2_conn cc = false ->
               forall l : port_ref * port_ref,
               wire_link A Ar sc_N1 c d r2 cc = Some l ->
               exists lN, wire_link A Ar N c d r2 cc = Some lN).
    { intros cc Hcc Hcross l Hwl1.
      destruct (wire_link A Ar N c d r2 cc) as [lN|] eqn:HwlN.
      - exists lN. reflexivity.
      - exfalso.
        destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc l Hwl1)
          as [i [j [qi [qj [Hwp [Hres1 [Hres2 Hlm]]]]]]].
        assert (Hfst_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = c \/
                         fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = d).
        { unfold bound_port_of_pos. destruct (i <? Ar (fst (ru_lhs r2))); simpl; auto. }
        assert (Hfst_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = c \/
                         fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = d).
        { unfold bound_port_of_pos. destruct (j <? Ar (fst (ru_lhs r2))); simpl; auto. }
        assert (Hag_i : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i))).
        { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; unfold has_agent; [rewrite Hol3 | rewrite Hol4]; discriminate. }
        assert (Hag_j : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j))).
        { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; unfold has_agent; [rewrite Hol3 | rewrite Hol4]; discriminate. }
        assert (Hne_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> a /\
                        fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> b).
        { destruct Hfst_i as [Hfi|Hfi]; rewrite Hfi; split; apply not_eq_sym.
          - exact (proj1 Hdisj). - exact (proj1 (proj2 (proj2 Hdisj))).
          - exact (proj1 (proj2 Hdisj)). - exact (proj2 (proj2 (proj2 Hdisj))). }
        assert (Hne_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) <> a /\
                        fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) <> b).
        { destruct Hfst_j as [Hfj|Hfj]; rewrite Hfj; split; apply not_eq_sym.
          - exact (proj1 Hdisj). - exact (proj1 (proj2 (proj2 Hdisj))).
          - exact (proj1 (proj2 Hdisj)). - exact (proj2 (proj2 (proj2 Hdisj))). }
        destruct (resolve_N_Some_of_scN1_Some_ho _ _ _ Hag_i (proj1 Hne_i) (proj2 Hne_i) Hres1)
          as [q1 Hq1].
        destruct (resolve_N_Some_of_scN1_Some_ho _ _ _ Hag_j (proj1 Hne_j) (proj2 Hne_j) Hres2)
          as [q2 Hq2].
        unfold wire_link in HwlN. rewrite Hwp, Hq1, Hq2 in HwlN.
        discriminate HwlN. }
    apply NoDup_Permutation.
    - apply NoDup_map_canon_rename_wl2p_nc.
    - apply NoDup_cwl2s.
    - intros x. split.
      + intros Hx. apply in_map_iff in Hx as [l1 [Hcan Hl1]].
        unfold wl2p_nc in Hl1. apply In_remove_dup_links in Hl1.
        unfold wl2p_raw_nc in Hl1. apply in_flat_map in Hl1 as [cc [Hcc Hccx]].
        destruct (is_crossing_r2_conn cc) eqn:Hcross; [simpl in Hccx; destruct Hccx|].
        destruct (wire_link A Ar sc_N1 c d r2 cc) as [l|] eqn:Hwl1;
          [|simpl in Hccx; destruct Hccx].
        simpl in Hccx. destruct Hccx as [Hlx|Hfalse]; [|destruct Hfalse]. subst l.
        destruct (Hexist cc Hcc Hcross l1 Hwl1) as [lN HwlN].
        destruct (bridge_r1_nc_ho cc lN Hcc HwlN Hcross) as [l1' [Hwl1' Hcan_eq]].
        rewrite Hwl1 in Hwl1'. injection Hwl1' as Hl_eq. subst l1'.
        unfold cwl2s. apply in_map_iff. exists lN. split.
        * rewrite <- Hcan_eq. exact Hcan.
        * apply filter_In. split.
          -- apply (In_wire_links_of_Some_r2 cc lN Hcc HwlN).
          -- apply (proj2 (pred_iff_crossing_r2 cc lN HwlN)). exact Hcross.
      + intros Hx. unfold cwl2s in Hx. apply in_map_iff in Hx as [lN [Hcrw Hfilt]].
        apply filter_In in Hfilt as [Hl Hpred].
        destruct (wire_link_Some_of_In_wire_links_r2 lN Hl) as [cc [Hcc Hwl]].
        assert (Hcross : is_crossing_r2_conn cc = false).
        { apply (proj1 (pred_iff_crossing_r2 cc lN Hwl)). exact Hpred. }
        destruct (bridge_r1_nc_ho cc lN Hcc Hwl Hcross) as [l1 [Hwl1 Hcan_eq]].
        apply in_map_iff. exists l1. split.
        * rewrite Hcan_eq. exact Hcrw.
        * unfold wl2p_nc. apply In_In_remove_dup_links.
          unfold wl2p_raw_nc. apply in_flat_map. exists cc. split; [exact Hcc|].
          rewrite Hcross, Hwl1. simpl. left. reflexivity.
  Qed.

  (* HO crossing permutation: renaming the crossing [r2] wire links
     of [sc_N1] gives exactly the crossing [r1] wire links of [sc_N2]. *)
  Local Lemma sc_wl_X_ho : Permutation (map canon_rename wl2p_x) wl1p_x.
  Proof.
    apply NoDup_Permutation.
    - apply NoDup_map_canon_rename_wl2p_x.
    - unfold wl1p_x. apply NoDup_remove_dup_links.
    - intros x. split.
      + intros Hx. apply in_map_iff in Hx as [l2 [Hcan Hl2]].
        unfold wl2p_x in Hl2. apply In_remove_dup_links in Hl2.
        unfold wl2p_raw_x in Hl2. apply in_flat_map in Hl2 as [cc2 [Hcc2 Hcc2x]].
        destruct (is_crossing_r2_conn cc2) eqn:Hcross2; [|simpl in Hcc2x; destruct Hcc2x].
        destruct (wire_link A Ar sc_N1 c d r2 cc2) as [l|] eqn:Hwl2;
          [|simpl in Hcc2x; destruct Hcc2x].
        simpl in Hcc2x. destruct Hcc2x as [Hlx|Hfalse]; [|destruct Hfalse]. subst l.
        destruct (bridge_r1_x cc2 l2 Hcc2 Hcross2 Hwl2) as [cc1 [Hcc1 [Hcross1 Hwl1]]].
        unfold wl1p_x. apply In_In_remove_dup_links.
        unfold wl1p_raw_x. apply in_flat_map. exists cc1. split; [exact Hcc1|].
        rewrite Hcross1, Hwl1. simpl. left. rewrite <- Hcan. reflexivity.
      + intros Hx. unfold wl1p_x in Hx. apply In_remove_dup_links in Hx.
        unfold wl1p_raw_x in Hx. apply in_flat_map in Hx as [cc1 [Hcc1 Hcc1x]].
        destruct (is_crossing_r1_conn cc1) eqn:Hcross1; [|simpl in Hcc1x; destruct Hcc1x].
        destruct (wire_link A Ar sc_N2 a b r1 cc1) as [l|] eqn:Hwl1;
          [|simpl in Hcc1x; destruct Hcc1x].
        simpl in Hcc1x. destruct Hcc1x as [Hlx|Hfalse]; [|destruct Hfalse]. subst l.
        destruct (bridge_r2_x_preimage cc1 x Hcc1 Hcross1 Hwl1)
          as [cc2 [l2 [Hcc2 [Hcross2 [Hwl2 Hcan]]]]].
        apply in_map_iff. exists l2. split; [exact Hcan|].
        unfold wl2p_x. apply In_In_remove_dup_links.
        unfold wl2p_raw_x. apply in_flat_map. exists cc2. split; [exact Hcc2|].
        rewrite Hcross2, Hwl2. simpl. left. reflexivity.
  Qed.

  (* #94 S3 Step 1: [comb_next] is injective. *)
  Local Lemma comb_next_Some_char (x z : port_ref) :
    comb_next x = Some z ->
    exists e, far_endpoint A N x = Some e /\
      ((is_wire_bound_pos A Ar a b r1 e = true /\ wire_partner_of A Ar a b r1 e = Some z) \/
       (is_wire_bound_pos A Ar a b r1 e = false /\
        is_wire_bound_pos A Ar c d r2 e = true /\ wire_partner_of A Ar c d r2 e = Some z)).
  Proof.
    intros H. unfold comb_next in H.
    destruct (far_endpoint A N x) as [e|] eqn:Hfe; [|discriminate].
    destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hb1.
    - destruct (wire_partner_of A Ar a b r1 e) as [z'|] eqn:Hwp; [|discriminate].
      injection H as Hz. subst z.
      exists e. split; [reflexivity|]. left. split; assumption.
    - destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hb2; [|discriminate].
      destruct (wire_partner_of A Ar c d r2 e) as [z'|] eqn:Hwp; [|discriminate].
      injection H as Hz. subst z.
      exists e. split; [reflexivity|]. right. repeat split; assumption.
  Qed.

  Local Lemma comb_walk_cons_of_S (n : nat) (x : port_ref) :
    exists rest, comb_walk (S n) x = x :: rest.
  Proof.
    rewrite (comb_walk_step n x). destruct (comb_next x) as [e'|] eqn:Hnext.
    - exists (comb_walk n e'). reflexivity.
    - exists nil. reflexivity.
  Qed.

  Local Lemma comb_walk_succ_walk (B : nat) (p : port_ref) :
    forall (pre : list port_ref) (q r : port_ref) (rest : list port_ref),
      comb_walk B p = pre ++ q :: r :: rest -> comb_next q = Some r.
  Proof.
    intros pre q r rest H.
    pose proof (comb_walk_suffix B p q pre (r :: rest) H) as Hq.
    destruct (B - length pre) as [|n'] eqn:Hlen.
    - simpl in Hq. discriminate Hq.
    - rewrite (comb_walk_step n' q) in Hq.
      destruct (comb_next q) as [e'|] eqn:Hnext.
      + injection Hq as Htail. destruct n' as [|n''].
        * simpl in Htail. discriminate Htail.
        * rewrite (comb_walk_step n'' e') in Htail.
          destruct (comb_next e') as [e2|] eqn:Hnext2.
          -- injection Htail as Hr _. rewrite Hr. reflexivity.
          -- injection Htail as Hr Hrest. destruct rest as [|p0 rest'].
             ++ rewrite Hr. reflexivity.
             ++ discriminate Hrest.
      + discriminate Hq.
  Qed.

  Local Lemma comb_next_inj (x y z : port_ref) :
    comb_next x = Some z -> comb_next y = Some z -> x = y.
  Proof.
    intros Hx Hy.
    destruct (comb_next_Some_char x z Hx) as [ex [Hfx [[Hb1 Hwp1]|[Hb1f [Hb2 Hwp1]]]]];
    destruct (comb_next_Some_char y z Hy) as [ey [Hfy [[Hb1y Hwp1y]|[Hb1fy [Hb2y Hwp1y]]]]].
    - assert (Hexy : ex = ey). { exact (wire_partner_inj A Ar a b r1 (proj1 Hap_ab) Hc1 z ex ey Hwp1 Hwp1y). }
      rewrite Hexy in Hfx. exact (far_endpoint_same_far_eq A Ar N Hwf x y ey Hfx Hfy).
    - exfalso. assert (Hz1 : is_wire_bound_pos A Ar a b r1 z = true). { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 ex z Hb1 Hwp1). }
      assert (Hz2 : is_wire_bound_pos A Ar c d r2 z = true). { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 ey z Hb2y Hwp1y). }
      pose proof (r1wb_not_r2wb z Hz1) as Hfalse. rewrite Hfalse in Hz2. discriminate Hz2.
    - exfalso. assert (Hz2 : is_wire_bound_pos A Ar c d r2 z = true). { exact (wire_partner_preserves_wire_bound A Ar c d r2 (proj1 Hap_cd) Hc2 ex z Hb2 Hwp1). }
      assert (Hz1 : is_wire_bound_pos A Ar a b r1 z = true). { exact (wire_partner_preserves_wire_bound A Ar a b r1 (proj1 Hap_ab) Hc1 ey z Hb1y Hwp1y). }
      pose proof (r1wb_not_r2wb z Hz1) as Hfalse. rewrite Hfalse in Hz2. discriminate Hz2.
    - assert (Hexy : ex = ey). { exact (wire_partner_inj A Ar c d r2 (proj1 Hap_cd) Hc2 z ex ey Hwp1 Hwp1y). }
      rewrite Hexy in Hfx. exact (far_endpoint_same_far_eq A Ar N Hwf x y ey Hfx Hfy).
  Qed.

  Local Lemma comb_walk_suffix_compat :
    forall (B B' : nat) (p q bl : port_ref) (pre pre' : list port_ref),
      comb_walk B p = pre ++ bl :: nil ->
      comb_walk B' q = pre' ++ bl :: nil ->
      comb_next bl = None ->
      (exists K, comb_walk B' q = K ++ comb_walk B p) \/
      (exists K, comb_walk B p = K ++ comb_walk B' q).
  Proof.
    intros B. induction B as [|B0 IH].
    - intros B' p q bl pre pre' Hp Hq Hbl. simpl in Hp. exfalso.
      apply (app_cons_ne_nil pre nil bl). symmetry. exact Hp.
    - intros B' p q bl pre pre' Hp Hq Hbl.
      destruct B' as [|B0'].
      + simpl in Hq. exfalso. apply (app_cons_ne_nil pre' nil bl). symmetry. exact Hq.
      + destruct (comb_next p) as [p'|] eqn:Hnp.
        * destruct (comb_next q) as [q'|] eqn:Hnq.
          -- rewrite (comb_walk_step_Some B0 p p' Hnp) in Hp.
             rewrite (comb_walk_step_Some B0' q q' Hnq) in Hq.
             destruct pre as [|x pre0]; destruct pre' as [|y pre0'].
             ++ injection Hp as Hpb _. rewrite Hpb in Hnp. rewrite Hbl in Hnp. discriminate Hnp.
             ++ injection Hp as Hpb _. rewrite Hpb in Hnp. rewrite Hbl in Hnp. discriminate Hnp.
             ++ injection Hq as Hqb _. rewrite Hqb in Hnq. rewrite Hbl in Hnq. discriminate Hnq.
             ++ injection Hp as Hxp Hptail. subst x. injection Hq as Hyq Hqtail. subst y.
                pose proof (IH B0' p' q' bl pre0 pre0' Hptail Hqtail Hbl) as IHres.
                destruct IHres as [[K HK]|[K HK]].
                destruct K as [|k0 K0].
                ** destruct B0 as [|B00].
                   --- simpl in Hptail. exfalso. apply (app_cons_ne_nil pre0 nil bl). symmetry. exact Hptail.
                   --- destruct B0' as [|B00'].
                       ++++ simpl in Hqtail. exfalso. apply (app_cons_ne_nil pre0' nil bl). symmetry. exact Hqtail.
                       ++++ destruct (comb_walk_cons_of_S B00 p') as [restp Hrestp].
                            destruct (comb_walk_cons_of_S B00' q') as [restq Hrestq].
                            assert (Hqpp : q' = p').
                            { rewrite Hrestq in HK. rewrite Hrestp in HK. simpl in HK. injection HK as Heq _. exact Heq. }
                            assert (Hpq : p = q).
                            { apply (comb_next_inj p q p'). exact Hnp. rewrite <- Hqpp. exact Hnq. }
                            left. exists nil. rewrite app_nil_l.
                            rewrite (comb_walk_step_Some (S B00') q q' Hnq).
                            rewrite (comb_walk_step_Some (S B00) p p' Hnp).
                            rewrite Hpq. rewrite HK. rewrite app_nil_l. reflexivity.
                ** assert (HKnon : k0 :: K0 <> nil). { discriminate. }
                   destruct (exists_last HKnon) as [Kpre [prev Hkdecomp]].
                   rewrite Hkdecomp in HK.
                   destruct B0 as [|B00].
                   --- simpl in Hptail. exfalso. apply (app_cons_ne_nil pre0 nil bl). symmetry. exact Hptail.
                   --- destruct (comb_walk_cons_of_S B00 p') as [restp Hrestp].
                       assert (HKform : comb_walk B0' q' = Kpre ++ prev :: p' :: restp).
                       { rewrite HK. rewrite <- app_assoc. cbn [app]. rewrite Hrestp. reflexivity. }
                       assert (Hqform : comb_walk (S B0') q = (q :: Kpre) ++ prev :: p' :: restp).
                       { rewrite (comb_walk_step_Some B0' q q' Hnq). rewrite HKform. cbn [app]. reflexivity. }
                       assert (Hprev : comb_next prev = Some p').
                       { exact (comb_walk_succ_walk (S B0') q (q :: Kpre) prev p' restp Hqform). }
                       assert (Hprevp : prev = p).
                       { exact (comb_next_inj prev p p' Hprev Hnp). }
                       left. exists (q :: Kpre).
                       rewrite (comb_walk_step_Some B0' q q' Hnq). rewrite HKform. rewrite Hprevp.
                       rewrite (comb_walk_step_Some (S B00) p p' Hnp). rewrite Hrestp. reflexivity.
                ** destruct K as [|k0 K0].
                --- destruct B0' as [|B00'].
                    ++++ simpl in Hqtail. exfalso. apply (app_cons_ne_nil pre0' nil bl). symmetry. exact Hqtail.
                    ++++ destruct B0 as [|B00].
                         ***** simpl in Hptail. exfalso. apply (app_cons_ne_nil pre0 nil bl). symmetry. exact Hptail.
                         ***** destruct (comb_walk_cons_of_S B00' q') as [restq Hrestq].
                               destruct (comb_walk_cons_of_S B00 p') as [restp Hrestp].
                               assert (Hpqp : p' = q').
                               { rewrite Hrestp in HK. rewrite Hrestq in HK. simpl in HK. injection HK as Heq _. exact Heq. }
                               assert (Hpq : p = q).
                               { apply (comb_next_inj p q q'). rewrite <- Hpqp. exact Hnp. exact Hnq. }
                               right. exists nil. rewrite app_nil_l.
                               rewrite (comb_walk_step_Some (S B00) p p' Hnp).
                               rewrite (comb_walk_step_Some (S B00') q q' Hnq).
                               rewrite Hpq. rewrite HK. rewrite app_nil_l. reflexivity.
                --- assert (HKnon : k0 :: K0 <> nil). { discriminate. }
                    destruct (exists_last HKnon) as [Kpre [prev Hkdecomp]].
                    rewrite Hkdecomp in HK.
                    destruct B0' as [|B00'].
                    ++++ simpl in Hqtail. exfalso. apply (app_cons_ne_nil pre0' nil bl). symmetry. exact Hqtail.
                    ++++ destruct (comb_walk_cons_of_S B00' q') as [restq Hrestq].
                         assert (HKform : comb_walk B0 p' = Kpre ++ prev :: q' :: restq).
                         { rewrite HK. rewrite <- app_assoc. cbn [app]. rewrite Hrestq. reflexivity. }
                         assert (Hpform : comb_walk (S B0) p = (p :: Kpre) ++ prev :: q' :: restq).
                         { rewrite (comb_walk_step_Some B0 p p' Hnp). rewrite HKform. cbn [app]. reflexivity. }
                         assert (Hprev : comb_next prev = Some q').
                         { exact (comb_walk_succ_walk (S B0) p (p :: Kpre) prev q' restq Hpform). }
                         assert (Hprevq : prev = q).
                         { exact (comb_next_inj prev q q' Hprev Hnq). }
                         right. exists (p :: Kpre).
                         rewrite (comb_walk_step_Some B0 p p' Hnp). rewrite HKform. rewrite Hprevq.
                         rewrite (comb_walk_step_Some (S B00') q q' Hnq). rewrite Hrestq. reflexivity.
          -- rewrite (comb_walk_step_None B0' q Hnq) in Hq.
             destruct pre' as [|y pre0'].
             ++ cbn [app] in Hq. injection Hq as Hqb.
                right. exists pre. rewrite (comb_walk_step_None B0' q Hnq). rewrite Hp. rewrite Hqb. reflexivity.
             ++ cbn [app] in Hq. injection Hq as Hqy Htail. exfalso. apply (app_cons_ne_nil pre0' nil bl). symmetry. exact Htail.
        * rewrite (comb_walk_step_None B0 p Hnp) in Hp.
          destruct pre as [|x pre0].
          -- cbn [app] in Hp. injection Hp as Hpb.
             left. exists pre'. rewrite (comb_walk_step_None B0 p Hnp). rewrite Hq. rewrite Hpb. reflexivity.
          -- cbn [app] in Hp. injection Hp as Hxp Htail. exfalso. apply (app_cons_ne_nil pre0 nil bl). symmetry. exact Htail.
  Qed.

  Local Definition comb_jump_is_r2 (x : port_ref) : bool :=
    match far_endpoint A N x with
    | Some e => negb (is_wire_bound_pos A Ar a b r1 e)
                && is_wire_bound_pos A Ar c d r2 e
    | None => false
    end.


  Local Lemma crossing_ep_iff_walk_r2 (n : nat) (p qN : port_ref) :
    resolve_wire_endpoint_ho A Ar N a b r1 n p = Some qN ->
    (is_wire_bound_pos A Ar c d r2 qN = true <->
     exists x, In x (comb_walk n p) /\ comb_jump_is_r2 x = true).
  Proof.
    revert p qN. induction n as [|n' IH]; intros p qN Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [e|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hb1.
        * assert (Hbound : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true).
          { exact (wire_bound_implies_bound A Ar a b r1 e Hb1). }
          destruct (wire_partner_of A Ar a b r1 e) as [e'|] eqn:Hwp.
          -- assert (Hres' : resolve_wire_endpoint_ho A Ar N a b r1 n' e' = Some qN).
             { simpl in Hres. rewrite Hfe, Hbound, Hwp in Hres. exact Hres. }
             assert (Hnext : comb_next p = Some e').
             { unfold comb_next. rewrite Hfe. rewrite Hb1. rewrite Hwp. reflexivity. }
             rewrite (comb_walk_step_Some n' p e' Hnext).
             pose proof (IH e' qN Hres') as IHiff.
             assert (Hjump_p : comb_jump_is_r2 p = false).
             { unfold comb_jump_is_r2. rewrite Hfe. rewrite Hb1. simpl. reflexivity. }
             split.
             --- intro Hwb. destruct (proj1 IHiff Hwb) as [x [Hx_in Hx_jump]].
                 exists x. split; [right; exact Hx_in|exact Hx_jump].
             --- intros [x [Hx_in Hx_jump]].
                 destruct Hx_in as [Hpx|Hx_in]; [subst x|].
                 +++ rewrite Hjump_p in Hx_jump. discriminate Hx_jump.
                 +++ apply (proj2 IHiff). exists x. split; assumption.
          -- exfalso. pose proof (wire_bound_pos_has_partner A Ar a b r1 e Hb1) as Hhas.
             rewrite Hwp in Hhas. exact (Hhas eq_refl).
        * destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hbound.
          -- assert (HwpNone : wire_partner_of A Ar a b r1 e = None).
             { destruct (wire_partner_of A Ar a b r1 e) as [e'|] eqn:Hwp; [|reflexivity].
               pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e e' Hwp) as Hwb.
               rewrite Hb1 in Hwb. discriminate Hwb. }
             assert (Hnotr2 : is_wire_bound_pos A Ar c d r2 e = false).
             { destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hb2; [|reflexivity].
               pose proof (is_wire_bound_pos_cd e Hb2) as Hcd.
               pose proof (r1bound_ab_port e Hbound) as Hab.
               destruct Hcd as [Hc|Hd]; destruct Hab as [Ha|Hbb]; destruct Hdisj as [Hac [Had [Hbc Hbd]]]; congruence. }
             assert (Hres2 : match bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e with
                | Some i => match conn_of_bound A (ru_conn r1) i with
                            | Some cc => match handoff_port A cc with
                                         | Some pr => Some (freshen_pr A N pr)
                                         | None => None end
                            | None => None end
                | None => None end = Some qN).
             { simpl in Hres. rewrite Hfe, Hbound, HwpNone in Hres. exact Hres. }
             destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|] eqn:Hbp.
             ++ destruct (conn_of_bound A (ru_conn r1) i) as [cc|] eqn:Hcc.
                ** destruct (handoff_port A cc) as [pr|] eqn:Hho.
                   --- injection Hres2 as Hq. subst qN.
                       assert (Hfresh : is_wire_bound_pos A Ar c d r2 (freshen_pr A N pr) = false).
                       { destruct (is_wire_bound_pos A Ar c d r2 (freshen_pr A N pr)) eqn:Hwb; [|reflexivity].
                         pose proof (wire_bound_implies_bound A Ar c d r2 (freshen_pr A N pr) Hwb) as Hbd.
                         pose proof (fresh_port_not_r2bound pr) as Hnb.
                         rewrite Hnb in Hbd. discriminate Hbd. }
                       assert (Hnext : comb_next p = None).
                       { unfold comb_next. rewrite Hfe. rewrite Hb1. rewrite Hnotr2. reflexivity. }
                       rewrite (comb_walk_step_None n' p Hnext).
                       assert (Hjump_p : comb_jump_is_r2 p = false).
                       { unfold comb_jump_is_r2. rewrite Hfe. rewrite Hb1. rewrite Hnotr2. simpl. reflexivity. }
                       split.
                       ++++ rewrite Hfresh. intro Hcon. discriminate Hcon.
                       ++++ intros [x [Hx_in Hx_jump]].
                            destruct Hx_in as [Hpx|Hfalse]; [subst x; rewrite Hjump_p in Hx_jump; discriminate Hx_jump | destruct Hfalse].
                   --- discriminate Hres2.
                ** discriminate Hres2.
             ++ discriminate Hres2.
          -- simpl in Hres. rewrite Hfe, Hbound in Hres.
             injection Hres as Hq. subst qN.
             destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hb2.
             ++ destruct (wire_partner_of A Ar c d r2 e) as [e'|] eqn:Hwp.
                ** assert (Hnext : comb_next p = Some e').
                   { unfold comb_next. rewrite Hfe. rewrite Hb1. rewrite Hb2. rewrite Hwp. reflexivity. }
                   rewrite (comb_walk_step_Some n' p e' Hnext).
                   split.
                   --- intros _. exists p. split; [left; reflexivity|].
                       unfold comb_jump_is_r2. rewrite Hfe. rewrite Hb1. rewrite Hb2. simpl. reflexivity.
                   --- intros _. reflexivity.
                ** assert (Hhas : wire_partner_of A Ar c d r2 e <> None).
                   { exact (wire_bound_pos_has_partner A Ar c d r2 e Hb2). }
                   rewrite Hwp in Hhas. exfalso. exact (Hhas eq_refl).
             ++ assert (Hnext : comb_next p = None).
                { unfold comb_next. rewrite Hfe. rewrite Hb1. rewrite Hb2. reflexivity. }
                rewrite (comb_walk_step_None n' p Hnext).
                assert (Hjump_p : comb_jump_is_r2 p = false).
                { unfold comb_jump_is_r2. rewrite Hfe. rewrite Hb1. rewrite Hb2. simpl. reflexivity. }
                split.
                ** intro Hcon. discriminate Hcon.
                ** intros [x [Hx_in Hx_jump]].
                   destruct Hx_in as [Hpx|Hfalse]; [subst x; rewrite Hjump_p in Hx_jump; discriminate Hx_jump | destruct Hfalse].
      + simpl in Hres. rewrite Hfe in Hres. discriminate Hres.
  Qed.

  Local Lemma comb_next_Some_rule (u v : port_ref) :
    comb_next u = Some v ->
    (exists e, far_endpoint A N u = Some e /\
       is_wire_bound_pos A Ar a b r1 e = true /\
       wire_partner_of A Ar a b r1 e = Some v) \/
    (exists e, far_endpoint A N u = Some e /\
       is_wire_bound_pos A Ar c d r2 e = true /\
       wire_partner_of A Ar c d r2 e = Some v).
  Proof.
    intro H. unfold comb_next in H.
    destruct (far_endpoint A N u) as [e|] eqn:Hfe; [|discriminate H].
    destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hb1.
    - destruct (wire_partner_of A Ar a b r1 e) as [v'|] eqn:Hwp; [|discriminate H].
      injection H as Hv. subst v'. left. exists e. auto.
    - destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hb2.
      + destruct (wire_partner_of A Ar c d r2 e) as [v'|] eqn:Hwp; [|discriminate H].
        injection H as Hv. subst v'. right. exists e. auto.
      + discriminate H.
  Qed.

  Local Lemma wire_partner_bound_partner (e fp : port_ref) :
    wire_partner_of A Ar a b r1 e = Some fp ->
    is_wire_bound_pos A Ar a b r1 fp = true.
  Proof.
    intro H. pose proof (wire_partner_sym A Ar a b r1 Hab Hc1 e fp H) as Hsym.
    exact (wire_partner_Some_is_wire_bound A Ar a b r1 fp e Hsym).
  Qed.

  Local Lemma wire_partner_bound_partner_r2 (e fp : port_ref) :
    wire_partner_of A Ar c d r2 e = Some fp ->
    is_wire_bound_pos A Ar c d r2 fp = true.
  Proof.
    intro H. pose proof (wire_partner_sym A Ar c d r2 Hcd Hc2 e fp H) as Hsym.
    exact (wire_partner_Some_is_wire_bound A Ar c d r2 fp e Hsym).
  Qed.

  Local Lemma not_both_wire_bound (x : port_ref) :
    is_wire_bound_pos A Ar a b r1 x = true ->
    is_wire_bound_pos A Ar c d r2 x = true -> False.
  Proof.
    intros H1 H2.
    pose proof (wire_bound_implies_bound A Ar a b r1 x H1) as Hb1.
    pose proof (wire_bound_implies_bound A Ar c d r2 x H2) as Hb2.
    pose proof (r1bound_ab_port x Hb1) as Habx.
    pose proof (r2bound_cd_port x Hb2) as Hcdx.
    destruct Hdisj as [Hac [Had [Hbc Hbd]]].
    destruct Habx as [Ha|Hbb]; destruct Hcdx as [Hc|Hd]; congruence.
  Qed.

  Local Lemma comb_next_Some_target_bound_r1 (u v : port_ref) :
    is_wire_bound_pos A Ar a b r1 v = true ->
    comb_next u = Some v ->
    exists e, far_endpoint A N u = Some e /\
      wire_partner_of A Ar a b r1 e = Some v /\
      wire_partner_of A Ar a b r1 v = Some e.
  Proof.
    intros Hv1 H. destruct (comb_next_Some_rule u v H) as [[e [Hfe [Hb1 Hwp]]]|[e [Hfe [Hb2 Hwp]]]].
    - exists e. split; [exact Hfe|split; [exact Hwp|]].
      exact (wire_partner_sym A Ar a b r1 Hab Hc1 e v Hwp).
    - exfalso. pose proof (wire_partner_bound_partner_r2 e v Hwp) as Hv2.
      exact (not_both_wire_bound v Hv1 Hv2).
  Qed.

  Local Lemma comb_next_Some_target_bound_r2 (u v : port_ref) :
    is_wire_bound_pos A Ar c d r2 v = true ->
    comb_next u = Some v ->
    exists e, far_endpoint A N u = Some e /\
      wire_partner_of A Ar c d r2 e = Some v /\
      wire_partner_of A Ar c d r2 v = Some e.
  Proof.
    intros Hv1 H. destruct (comb_next_Some_rule u v H) as [[e [Hfe [Hb1 Hwp]]]|[e [Hfe [Hb2 Hwp]]]].
    - exfalso. pose proof (wire_partner_bound_partner e v Hwp) as Hv2.
      exact (not_both_wire_bound v Hv2 Hv1).
    - exists e. split; [exact Hfe|split; [exact Hwp|]].
      exact (wire_partner_sym A Ar c d r2 Hcd Hc2 e v Hwp).
  Qed.

  Local Lemma walk_partner_prefix_far_aux (n : nat) :
    (forall B p q q' pre rest,
       length pre <= n ->
       comb_walk B p = pre ++ q :: rest ->
       is_wire_bound_pos A Ar a b r1 q = true ->
       wire_partner_of A Ar a b r1 q = Some q' ->
       exists B', forall x, In x pre ->
         exists y, In y (comb_walk B' q') /\ far_endpoint A N y = Some x) /\
    (forall B p q q' pre rest,
       length pre <= n ->
       comb_walk B p = pre ++ q :: rest ->
       is_wire_bound_pos A Ar c d r2 q = true ->
       wire_partner_of A Ar c d r2 q = Some q' ->
       exists B', forall x, In x pre ->
         exists y, In y (comb_walk B' q') /\ far_endpoint A N y = Some x).
  Proof.
    induction n as [|n' IH].
    - split.
      + intros B p q q' pre rest Hlen Hwalk Hbq Hwp. destruct pre as [|x pre].
        * exists 0. intros x0 Hx0. destruct Hx0.
        * simpl in Hlen. inversion Hlen.
      + intros B p q q' pre rest Hlen Hwalk Hbq Hwp. destruct pre as [|x pre].
        * exists 0. intros x0 Hx0. destruct Hx0.
        * simpl in Hlen. inversion Hlen.
    - destruct IH as [IH1 IH2]. split.
      + intros B p q q' pre rest Hlen Hwalk Hbq Hwp.
        destruct pre as [|x0 pre0].
        * exists 0. intros x Hx. destruct Hx.
        * assert (Hnon : x0 :: pre0 <> nil). { discriminate. }
          destruct (exists_last Hnon) as [pre00 [prev Hdecomp]].
          rewrite Hdecomp in Hwalk. rewrite <- app_assoc in Hwalk. cbn [app] in Hwalk.
          assert (Hnext_prev : comb_next prev = Some q).
          { exact (comb_walk_succ_walk B p pre00 prev q rest Hwalk). }
          destruct (comb_next_Some_target_bound_r1 prev q Hbq Hnext_prev) as [e [Hfe [Hwp_e Hwp_q]]].
          assert (Hqpe : q' = e). { rewrite Hwp_q in Hwp. injection Hwp as Heq. symmetry. exact Heq. }
          subst q'.
          assert (Hfeq : far_endpoint A N e = Some prev).
          { exact (far_endpoint_sym A Ar N Hwf prev e Hfe). }
          destruct pre00 as [|x1 pre01].
          -- exists 1. rewrite Hdecomp. cbn [app]. intros x [Hx|[]]. subst x. exists e. split.
             ++ rewrite (comb_walk_step 0 e). destruct (comb_next e); simpl; left; reflexivity.
             ++ exact Hfeq.
          -- assert (Hnon2 : x1 :: pre01 <> nil). { discriminate. }
             destruct (exists_last Hnon2) as [pre01' [prev2 Hdecomp2]].
             rewrite Hdecomp2 in Hwalk. rewrite <- app_assoc in Hwalk. cbn [app] in Hwalk.
             assert (Hnext_prev2 : comb_next prev2 = Some prev).
             { exact (comb_walk_succ_walk B p pre01' prev2 prev (q :: rest) Hwalk). }
             assert (Hlen0 : length (pre01' ++ prev2 :: nil) <= n').
             { assert (Heq : length (x0 :: pre0) = S (length (pre01' ++ prev2 :: nil))).
               { rewrite Hdecomp, Hdecomp2. rewrite length_app. simpl. lia. }
               rewrite Heq in Hlen. lia. }
             assert (Hwalk_pre00 : comb_walk B p = (pre01' ++ prev2 :: nil) ++ prev :: q :: rest).
             { rewrite Hwalk. rewrite <- app_assoc. cbn [app]. reflexivity. }
             destruct (comb_next_Some_rule prev2 prev Hnext_prev2) as [[e2 [Hfe2 [Hb2 Hwp2]]]|[e2 [Hfe2 [Hb2 Hwp2]]]].
             ++ assert (Hprev_bound : is_wire_bound_pos A Ar a b r1 prev = true).
                { exact (wire_partner_bound_partner e2 prev Hwp2). }
                assert (Hpartner_prev : wire_partner_of A Ar a b r1 prev = Some e2).
                { exact (wire_partner_sym A Ar a b r1 Hab Hc1 e2 prev Hwp2). }
                destruct (IH1 B p prev e2 (pre01' ++ prev2 :: nil) (q :: rest) Hlen0 Hwalk_pre00 Hprev_bound Hpartner_prev) as [B0' Hcov].
                assert (Hnext_e : comb_next e = Some e2).
                { unfold comb_next. rewrite Hfeq.
                  destruct (is_wire_bound_pos A Ar a b r1 prev) eqn:Hbp.
                  - rewrite Hpartner_prev. reflexivity.
                  - discriminate Hprev_bound. }
                exists (S B0'). intros x Hx. rewrite Hdecomp in Hx. rewrite Hdecomp2 in Hx.
                apply in_app_iff in Hx. destruct Hx as [Hx_pre00|[Hx|[]]].
                ** destruct (Hcov x Hx_pre00) as [y [Hyin Hyfe]]. exists y. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). right. exact Hyin.
                   --- exact Hyfe.
                ** subst x. exists e. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). left. reflexivity.
                   --- exact Hfeq.
             ++ assert (Hprev_bound : is_wire_bound_pos A Ar c d r2 prev = true).
                { exact (wire_partner_bound_partner_r2 e2 prev Hwp2). }
                assert (Hpartner_prev : wire_partner_of A Ar c d r2 prev = Some e2).
                { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 e2 prev Hwp2). }
                destruct (IH2 B p prev e2 (pre01' ++ prev2 :: nil) (q :: rest) Hlen0 Hwalk_pre00 Hprev_bound Hpartner_prev) as [B0' Hcov].
                assert (Hnext_e : comb_next e = Some e2).
                { unfold comb_next. rewrite Hfeq.
                  destruct (is_wire_bound_pos A Ar a b r1 prev) eqn:Hbp1.
                  - exfalso. exact (not_both_wire_bound prev Hbp1 Hprev_bound).
                  - destruct (is_wire_bound_pos A Ar c d r2 prev) eqn:Hbp2.
                    + rewrite Hpartner_prev. reflexivity.
                    + discriminate Hprev_bound. }
                exists (S B0'). intros x Hx. rewrite Hdecomp in Hx. rewrite Hdecomp2 in Hx.
                apply in_app_iff in Hx. destruct Hx as [Hx_pre00|[Hx|[]]].
                ** destruct (Hcov x Hx_pre00) as [y [Hyin Hyfe]]. exists y. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). right. exact Hyin.
                   --- exact Hyfe.
                ** subst x. exists e. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). left. reflexivity.
                   --- exact Hfeq.
      + intros B p q q' pre rest Hlen Hwalk Hbq Hwp.
        destruct pre as [|x0 pre0].
        * exists 0. intros x Hx. destruct Hx.
        * assert (Hnon : x0 :: pre0 <> nil). { discriminate. }
          destruct (exists_last Hnon) as [pre00 [prev Hdecomp]].
          rewrite Hdecomp in Hwalk. rewrite <- app_assoc in Hwalk. cbn [app] in Hwalk.
          assert (Hnext_prev : comb_next prev = Some q).
          { exact (comb_walk_succ_walk B p pre00 prev q rest Hwalk). }
          destruct (comb_next_Some_target_bound_r2 prev q Hbq Hnext_prev) as [e [Hfe [Hwp_e Hwp_q]]].
          assert (Hqpe : q' = e). { rewrite Hwp_q in Hwp. injection Hwp as Heq. symmetry. exact Heq. }
          subst q'.
          assert (Hfeq : far_endpoint A N e = Some prev).
          { exact (far_endpoint_sym A Ar N Hwf prev e Hfe). }
          destruct pre00 as [|x1 pre01].
          -- exists 1. rewrite Hdecomp. cbn [app]. intros x [Hx|[]]. subst x. exists e. split.
             ++ rewrite (comb_walk_step 0 e). destruct (comb_next e); simpl; left; reflexivity.
             ++ exact Hfeq.
          -- assert (Hnon2 : x1 :: pre01 <> nil). { discriminate. }
             destruct (exists_last Hnon2) as [pre01' [prev2 Hdecomp2]].
             rewrite Hdecomp2 in Hwalk. rewrite <- app_assoc in Hwalk. cbn [app] in Hwalk.
             assert (Hnext_prev2 : comb_next prev2 = Some prev).
             { exact (comb_walk_succ_walk B p pre01' prev2 prev (q :: rest) Hwalk). }
             assert (Hlen0 : length (pre01' ++ prev2 :: nil) <= n').
             { assert (Heq : length (x0 :: pre0) = S (length (pre01' ++ prev2 :: nil))).
               { rewrite Hdecomp, Hdecomp2. rewrite length_app. simpl. lia. }
               rewrite Heq in Hlen. lia. }
             assert (Hwalk_pre00 : comb_walk B p = (pre01' ++ prev2 :: nil) ++ prev :: q :: rest).
             { rewrite Hwalk. rewrite <- app_assoc. cbn [app]. reflexivity. }
             destruct (comb_next_Some_rule prev2 prev Hnext_prev2) as [[e2 [Hfe2 [Hb2 Hwp2]]]|[e2 [Hfe2 [Hb2 Hwp2]]]].
             ++ assert (Hprev_bound : is_wire_bound_pos A Ar a b r1 prev = true).
                { exact (wire_partner_bound_partner e2 prev Hwp2). }
                assert (Hpartner_prev : wire_partner_of A Ar a b r1 prev = Some e2).
                { exact (wire_partner_sym A Ar a b r1 Hab Hc1 e2 prev Hwp2). }
                destruct (IH1 B p prev e2 (pre01' ++ prev2 :: nil) (q :: rest) Hlen0 Hwalk_pre00 Hprev_bound Hpartner_prev) as [B0' Hcov].
                assert (Hnext_e : comb_next e = Some e2).
                { unfold comb_next. rewrite Hfeq.
                  destruct (is_wire_bound_pos A Ar a b r1 prev) eqn:Hbp.
                  - rewrite Hpartner_prev. reflexivity.
                  - discriminate Hprev_bound. }
                exists (S B0'). intros x Hx. rewrite Hdecomp in Hx. rewrite Hdecomp2 in Hx.
                apply in_app_iff in Hx. destruct Hx as [Hx_pre00|[Hx|[]]].
                ** destruct (Hcov x Hx_pre00) as [y [Hyin Hyfe]]. exists y. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). right. exact Hyin.
                   --- exact Hyfe.
                ** subst x. exists e. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). left. reflexivity.
                   --- exact Hfeq.
             ++ assert (Hprev_bound : is_wire_bound_pos A Ar c d r2 prev = true).
                { exact (wire_partner_bound_partner_r2 e2 prev Hwp2). }
                assert (Hpartner_prev : wire_partner_of A Ar c d r2 prev = Some e2).
                { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 e2 prev Hwp2). }
                destruct (IH2 B p prev e2 (pre01' ++ prev2 :: nil) (q :: rest) Hlen0 Hwalk_pre00 Hprev_bound Hpartner_prev) as [B0' Hcov].
                assert (Hnext_e : comb_next e = Some e2).
                { unfold comb_next. rewrite Hfeq.
                  destruct (is_wire_bound_pos A Ar a b r1 prev) eqn:Hbp1.
                  - exfalso. exact (not_both_wire_bound prev Hbp1 Hprev_bound).
                  - destruct (is_wire_bound_pos A Ar c d r2 prev) eqn:Hbp2.
                    + rewrite Hpartner_prev. reflexivity.
                    + discriminate Hprev_bound. }
                exists (S B0'). intros x Hx. rewrite Hdecomp in Hx. rewrite Hdecomp2 in Hx.
                apply in_app_iff in Hx. destruct Hx as [Hx_pre00|[Hx|[]]].
                ** destruct (Hcov x Hx_pre00) as [y [Hyin Hyfe]]. exists y. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). right. exact Hyin.
                   --- exact Hyfe.
                ** subst x. exists e. split.
                   --- rewrite (comb_walk_step_Some B0' e e2 Hnext_e). left. reflexivity.
                   --- exact Hfeq.
  Qed.

  Local Lemma walk_partner_prefix_far (B : nat) (p q q' : port_ref)
      (pre rest : list port_ref) :
    comb_walk B p = pre ++ q :: rest ->
    is_wire_bound_pos A Ar a b r1 q = true ->
    wire_partner_of A Ar a b r1 q = Some q' ->
    exists B', forall x, In x pre ->
      exists y, In y (comb_walk B' q') /\ far_endpoint A N y = Some x.
  Proof.
    intros Hwalk Hbq Hwp.
    destruct (walk_partner_prefix_far_aux (length pre)) as [Haux _].
    exact (Haux B p q q' pre rest (le_n (length pre)) Hwalk Hbq Hwp).
  Qed.

  Local Lemma walk_partner_prefix_far_r2 (B : nat) (p q q' : port_ref)
      (pre rest : list port_ref) :
    comb_walk B p = pre ++ q :: rest ->
    is_wire_bound_pos A Ar c d r2 q = true ->
    wire_partner_of A Ar c d r2 q = Some q' ->
    exists B', forall x, In x pre ->
      exists y, In y (comb_walk B' q') /\ far_endpoint A N y = Some x.
  Proof.
    intros Hwalk Hbq Hwp.
    destruct (walk_partner_prefix_far_aux (length pre)) as [_ Haux].
    exact (Haux B p q q' pre rest (le_n (length pre)) Hwalk Hbq Hwp).
  Qed.

  Local Lemma jump_transfer (B B' B2 : nat) (s s' t bl bl2 : port_ref)
      (pre pre' pre2 : list port_ref) :
    comb_walk B s = pre ++ bl :: nil ->
    comb_walk B' s' = pre' ++ bl :: nil ->
    comb_next bl = None ->
    comb_walk B2 t = pre2 ++ bl2 :: nil ->
    comb_next bl2 = None ->
    is_wire_bound_pos A Ar a b r1 s' = true ->
    wire_partner_of A Ar a b r1 s' = Some t ->
    (exists x, In x (comb_walk B s) /\ comb_jump_is_r2 x = true) ->
    (exists x, In x (comb_walk B' s') /\ comb_jump_is_r2 x = true) \/
    (exists x, In x (comb_walk B2 t) /\ comb_jump_is_r2 x = true).
  Proof.
    intros Hwalk Hwalk' Hbl Hwalk2 Hbl2 Hbs' Hwp [x [Hx Hxj]].
    destruct (comb_walk_suffix_compat B B' s s' bl pre pre' Hwalk Hwalk' Hbl) as [[K HK]|[K HK]].
    - left. exists x. split.
      + rewrite HK. apply in_app_iff. right. exact Hx.
      + exact Hxj.
    - destruct B' as [|B'0].
      + simpl in Hwalk'. exfalso. apply (app_cons_ne_nil pre' nil bl). symmetry. exact Hwalk'.
      + destruct (comb_walk_cons_of_S B'0 s') as [rest' Hrest'].
        rewrite Hrest' in HK.
        assert (HwalkK : comb_walk B s = K ++ s' :: rest'). { exact HK. }
        rewrite HwalkK in Hx. apply in_app_iff in Hx. destruct Hx as [HxK|[Hx|Hxrest]].
        * destruct (in_split x K HxK) as [K1 [K2 Hsplit]].
          rewrite Hsplit in HwalkK.
          assert (Hwalk2' : comb_walk B s = K1 ++ x :: (K2 ++ s' :: rest')).
          { rewrite HwalkK. rewrite <- app_assoc. reflexivity. }
          destruct K2 as [|y K2'].
          -- exfalso.
             assert (Hnext : comb_next x = Some s').
             { exact (comb_walk_succ_walk B s K1 x s' rest' Hwalk2'). }
             destruct (comb_next_Some_target_bound_r1 x s' Hbs' Hnext) as [e [Hfe [Hwp_e _]]].
             pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e s' Hwp_e) as Hbe.
             unfold comb_jump_is_r2 in Hxj. rewrite Hfe in Hxj.
             rewrite Hbe in Hxj. simpl in Hxj. discriminate Hxj.
          -- assert (Hnext : comb_next x = Some y).
             { exact (comb_walk_succ_walk B s K1 x y (K2' ++ s' :: rest') Hwalk2'). }
             destruct (comb_next_Some_rule x y Hnext) as [[e [Hfe [Hb1 Hwp_e]]]|[e [Hfe [Hb2 Hwp_e]]]].
             ++ exfalso. unfold comb_jump_is_r2 in Hxj. rewrite Hfe in Hxj. rewrite Hb1 in Hxj. discriminate Hxj.
             ++ assert (Hy_bound : is_wire_bound_pos A Ar c d r2 y = true).
                { exact (wire_partner_bound_partner_r2 e y Hwp_e). }
                assert (Hy_in_K : In y K).
                { rewrite Hsplit. apply in_app_iff. right. simpl. right. left. reflexivity. }
                destruct (walk_partner_prefix_far B s s' t K rest' HK Hbs' Hwp) as [Bstar Hcov].
                destruct (Hcov y Hy_in_K) as [y0 [Hy0in Hy0fe]].
                assert (Hy0jump : comb_jump_is_r2 y0 = true).
                { unfold comb_jump_is_r2. rewrite Hy0fe.
                  destruct (is_wire_bound_pos A Ar a b r1 y) eqn:Hbp.
                  - exfalso. exact (not_both_wire_bound y Hbp Hy_bound).
                  - simpl. rewrite Hy_bound. reflexivity. }
                right. exists y0. split; [|exact Hy0jump].
                destruct (comb_walk_prefix_of_terminated B2 Bstar t bl2 pre2 Hwalk2 Hbl2) as [Kt HKt].
                rewrite Hwalk2. rewrite HKt. apply in_app_iff. left. exact Hy0in.
        * subst x. left. exists s'. split.
          -- rewrite Hrest'. left. reflexivity.
          -- exact Hxj.
        * left. exists x. split.
          -- rewrite Hrest'. right. exact Hxrest.
          -- exact Hxj.
  Qed.

  Local Definition comb_jump_is_r1 (x : port_ref) : bool :=
    match far_endpoint A N x with
    | Some e => negb (is_wire_bound_pos A Ar c d r2 e)
                && is_wire_bound_pos A Ar a b r1 e
    | None => false
    end.

  (* Mirror of [jump_transfer] for [r1]-jumps and [r2]-wire partners. *)
  Local Lemma jump_transfer_r1 (B B' B2 : nat) (s s' t bl bl2 : port_ref)
      (pre pre' pre2 : list port_ref) :
    comb_walk B s = pre ++ bl :: nil ->
    comb_walk B' s' = pre' ++ bl :: nil ->
    comb_next bl = None ->
    comb_walk B2 t = pre2 ++ bl2 :: nil ->
    comb_next bl2 = None ->
    is_wire_bound_pos A Ar c d r2 s' = true ->
    wire_partner_of A Ar c d r2 s' = Some t ->
    (exists x, In x (comb_walk B s) /\ comb_jump_is_r1 x = true) ->
    (exists x, In x (comb_walk B' s') /\ comb_jump_is_r1 x = true) \/
    (exists x, In x (comb_walk B2 t) /\ comb_jump_is_r1 x = true).
  Proof.
    intros Hwalk Hwalk' Hbl Hwalk2 Hbl2 Hbs' Hwp [x [Hx Hxj]].
    destruct (comb_walk_suffix_compat B B' s s' bl pre pre' Hwalk Hwalk' Hbl) as [[K HK]|[K HK]].
    - left. exists x. split.
      + rewrite HK. apply in_app_iff. right. exact Hx.
      + exact Hxj.
    - destruct B' as [|B'0].
      + simpl in Hwalk'. exfalso. apply (app_cons_ne_nil pre' nil bl). symmetry. exact Hwalk'.
      + destruct (comb_walk_cons_of_S B'0 s') as [rest' Hrest'].
        rewrite Hrest' in HK.
        assert (HwalkK : comb_walk B s = K ++ s' :: rest'). { exact HK. }
        rewrite HwalkK in Hx. apply in_app_iff in Hx. destruct Hx as [HxK|[Hx|Hxrest]].
        * destruct (in_split x K HxK) as [K1 [K2 Hsplit]].
          rewrite Hsplit in HwalkK.
          assert (Hwalk2' : comb_walk B s = K1 ++ x :: (K2 ++ s' :: rest')).
          { rewrite HwalkK. rewrite <- app_assoc. reflexivity. }
          destruct K2 as [|y K2'].
          -- exfalso.
             assert (Hnext : comb_next x = Some s').
             { exact (comb_walk_succ_walk B s K1 x s' rest' Hwalk2'). }
             destruct (comb_next_Some_target_bound_r2 x s' Hbs' Hnext) as [e [Hfe [Hwp_e _]]].
             pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e s' Hwp_e) as Hbe.
             unfold comb_jump_is_r1 in Hxj. rewrite Hfe in Hxj.
             rewrite Hbe in Hxj. simpl in Hxj. discriminate Hxj.
          -- assert (Hnext : comb_next x = Some y).
             { exact (comb_walk_succ_walk B s K1 x y (K2' ++ s' :: rest') Hwalk2'). }
             destruct (comb_next_Some_rule x y Hnext) as [[e [Hfe [Hb1 Hwp_e]]]|[e [Hfe [Hb2 Hwp_e]]]].
             ++ assert (Hy_bound : is_wire_bound_pos A Ar a b r1 y = true).
                { exact (wire_partner_bound_partner e y Hwp_e). }
                assert (Hy_in_K : In y K).
                { rewrite Hsplit. apply in_app_iff. right. simpl. right. left. reflexivity. }
                destruct (walk_partner_prefix_far_r2 B s s' t K rest' HK Hbs' Hwp) as [Bstar Hcov].
                destruct (Hcov y Hy_in_K) as [y0 [Hy0in Hy0fe]].
                assert (Hy0jump : comb_jump_is_r1 y0 = true).
                { unfold comb_jump_is_r1. rewrite Hy0fe.
                  destruct (is_wire_bound_pos A Ar c d r2 y) eqn:Hbp.
                  - exfalso. exact (not_both_wire_bound y Hy_bound Hbp).
                  - simpl. rewrite Hy_bound. reflexivity. }
                right. exists y0. split; [|exact Hy0jump].
                destruct (comb_walk_prefix_of_terminated B2 Bstar t bl2 pre2 Hwalk2 Hbl2) as [Kt HKt].
                rewrite Hwalk2. rewrite HKt. apply in_app_iff. left. exact Hy0in.
             ++ exfalso. unfold comb_jump_is_r1 in Hxj. rewrite Hfe in Hxj. rewrite Hb2 in Hxj. discriminate Hxj.
        * subst x. left. exists s'. split.
          -- rewrite Hrest'. left. reflexivity.
          -- exact Hxj.
        * left. exists x. split.
          -- rewrite Hrest'. right. exact Hxrest.
          -- exact Hxj.
  Qed.

  (* Mirror of [comb_terminal_pair_has_r2_unique] for [r2]-bound
     starts and [r1]-jumps. *)
  Local Lemma comb_terminal_pair_has_r1_unique (bi bj bi' bj' ei ej : port_ref)
      (B1 B2 B1' B2' : nat) :
    is_wire_bound_pos A Ar c d r2 bi = true ->
    is_wire_bound_pos A Ar c d r2 bj = true ->
    wire_partner_of A Ar c d r2 bi = Some bj ->
    is_wire_bound_pos A Ar c d r2 bi' = true ->
    is_wire_bound_pos A Ar c d r2 bj' = true ->
    wire_partner_of A Ar c d r2 bi' = Some bj' ->
    comb_resolve B1 bi = Some ei ->
    comb_resolve B2 bj = Some ej ->
    comb_resolve B1' bi' = Some ei ->
    comb_resolve B2' bj' = Some ej ->
    ((exists x, In x (comb_walk B1 bi) /\ comb_jump_is_r1 x = true) \/
     (exists x, In x (comb_walk B2 bj) /\ comb_jump_is_r1 x = true)) <->
    ((exists x, In x (comb_walk B1' bi') /\ comb_jump_is_r1 x = true) \/
     (exists x, In x (comb_walk B2' bj') /\ comb_jump_is_r1 x = true)).
  Proof.
    intros Hbi Hbj Hwp Hbi' Hbj' Hwp' Hres1 Hres2 Hres1' Hres2'.
    destruct (proj1 (comb_resolve_from_walk B1 bi ei) Hres1) as [bl1 [pre1 [Hw1 [Hfe1 [Hnb1 Hnb2]]]]].
    destruct (proj1 (comb_resolve_from_walk B2 bj ej) Hres2) as [bl2 [pre2 [Hw2 [Hfe2 [Hnb2' Hnb2'']]]]].
    destruct (proj1 (comb_resolve_from_walk B1' bi' ei) Hres1') as [bl1' [pre1' [Hw1' [Hfe1' [Hne1' Hne2']]]]].
    destruct (proj1 (comb_resolve_from_walk B2' bj' ej) Hres2') as [bl2' [pre2' [Hw2' [Hfe2' [Hne3' Hne4']]]]].
    assert (Hbl_eq : bl1 = bl1').
    { exact (far_endpoint_same_far_eq A Ar N Hwf bl1 bl1' ei Hfe1 Hfe1'). }
    assert (Hbl2_eq : bl2 = bl2').
    { exact (far_endpoint_same_far_eq A Ar N Hwf bl2 bl2' ej Hfe2 Hfe2'). }
    subst bl1'. subst bl2'.
    assert (Hbl1_none : comb_next bl1 = None).
    { unfold comb_next. rewrite Hfe1. rewrite Hnb1. rewrite Hnb2. reflexivity. }
    assert (Hbl2_none : comb_next bl2 = None).
    { unfold comb_next. rewrite Hfe2. rewrite Hnb2'. rewrite Hnb2''. reflexivity. }
    assert (Hwp_rev : wire_partner_of A Ar c d r2 bj = Some bi).
    { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 bi bj Hwp). }
    assert (Hwp_rev' : wire_partner_of A Ar c d r2 bj' = Some bi').
    { exact (wire_partner_sym A Ar c d r2 Hcd Hc2 bi' bj' Hwp'). }
    split.
    - intros [Hj|Hj].
      + destruct (jump_transfer_r1 B1 B1' B2' bi bi' bj' bl1 bl2 pre1 pre1' pre2' Hw1 Hw1' Hbl1_none Hw2' Hbl2_none Hbi' Hwp' Hj) as [Hj'|Hj'].
        * left. exact Hj'.
        * right. exact Hj'.
      + destruct (jump_transfer_r1 B2 B2' B1' bj bj' bi' bl2 bl1 pre2 pre2' pre1' Hw2 Hw2' Hbl2_none Hw1' Hbl1_none Hbj' Hwp_rev' Hj) as [Hj'|Hj'].
        * right. exact Hj'.
        * left. exact Hj'.
    - intros [Hj|Hj].
      + destruct (jump_transfer_r1 B1' B1 B2 bi' bi bj bl1 bl2 pre1' pre1 pre2 Hw1' Hw1 Hbl1_none Hw2 Hbl2_none Hbi Hwp Hj) as [Hj'|Hj'].
        * left. exact Hj'.
        * right. exact Hj'.
      + destruct (jump_transfer_r1 B2' B2 B1 bj' bj bi bl2 bl1 pre2' pre2 pre1 Hw2' Hw2 Hbl2_none Hw1 Hbl1_none Hbj Hwp_rev Hj) as [Hj'|Hj'].
        * right. exact Hj'.
        * left. exact Hj'.
  Qed.

  Local Lemma comb_terminal_pair_has_r2_unique (bi bj bi' bj' ei ej : port_ref)
      (B1 B2 B1' B2' : nat) :
    is_wire_bound_pos A Ar a b r1 bi = true ->
    is_wire_bound_pos A Ar a b r1 bj = true ->
    wire_partner_of A Ar a b r1 bi = Some bj ->
    is_wire_bound_pos A Ar a b r1 bi' = true ->
    is_wire_bound_pos A Ar a b r1 bj' = true ->
    wire_partner_of A Ar a b r1 bi' = Some bj' ->
    comb_resolve B1 bi = Some ei ->
    comb_resolve B2 bj = Some ej ->
    comb_resolve B1' bi' = Some ei ->
    comb_resolve B2' bj' = Some ej ->
    ((exists x, In x (comb_walk B1 bi) /\ comb_jump_is_r2 x = true) \/
     (exists x, In x (comb_walk B2 bj) /\ comb_jump_is_r2 x = true)) <->
    ((exists x, In x (comb_walk B1' bi') /\ comb_jump_is_r2 x = true) \/
     (exists x, In x (comb_walk B2' bj') /\ comb_jump_is_r2 x = true)).
  Proof.
    intros Hbi Hbj Hwp Hbi' Hbj' Hwp' Hres1 Hres2 Hres1' Hres2'.
    destruct (proj1 (comb_resolve_from_walk B1 bi ei) Hres1) as [bl1 [pre1 [Hw1 [Hfe1 [Hnb1 Hnb2]]]]].
    destruct (proj1 (comb_resolve_from_walk B2 bj ej) Hres2) as [bl2 [pre2 [Hw2 [Hfe2 [Hnb2' Hnb2'']]]]].
    destruct (proj1 (comb_resolve_from_walk B1' bi' ei) Hres1') as [bl1' [pre1' [Hw1' [Hfe1' [Hne1' Hne2']]]]].
    destruct (proj1 (comb_resolve_from_walk B2' bj' ej) Hres2') as [bl2' [pre2' [Hw2' [Hfe2' [Hne3' Hne4']]]]].
    assert (Hbl_eq : bl1 = bl1').
    { exact (far_endpoint_same_far_eq A Ar N Hwf bl1 bl1' ei Hfe1 Hfe1'). }
    assert (Hbl2_eq : bl2 = bl2').
    { exact (far_endpoint_same_far_eq A Ar N Hwf bl2 bl2' ej Hfe2 Hfe2'). }
    subst bl1'. subst bl2'.
    assert (Hbl1_none : comb_next bl1 = None).
    { unfold comb_next. rewrite Hfe1. rewrite Hnb1. rewrite Hnb2. reflexivity. }
    assert (Hbl2_none : comb_next bl2 = None).
    { unfold comb_next. rewrite Hfe2. rewrite Hnb2'. rewrite Hnb2''. reflexivity. }
    assert (Hwp_rev : wire_partner_of A Ar a b r1 bj = Some bi).
    { exact (wire_partner_sym A Ar a b r1 Hab Hc1 bi bj Hwp). }
    assert (Hwp_rev' : wire_partner_of A Ar a b r1 bj' = Some bi').
    { exact (wire_partner_sym A Ar a b r1 Hab Hc1 bi' bj' Hwp'). }
    split.
    - intros [Hj|[Hj]].
      + destruct (jump_transfer B1 B1' B2' bi bi' bj' bl1 bl2 pre1 pre1' pre2' Hw1 Hw1' Hbl1_none Hw2' Hbl2_none Hbi' Hwp' Hj) as [Hj'|Hj'].
        * left. exact Hj'.
        * right. exact Hj'.
      + destruct (jump_transfer B2 B2' B1' bj bj' bi' bl2 bl1 pre2 pre2' pre1' Hw2 Hw2' Hbl2_none Hw1' Hbl1_none Hbj' Hwp_rev' (ex_intro _ Hj H)) as [Hj'|Hj'].
        * right. exact Hj'.
        * left. exact Hj'.
    - intros [Hj|Hj].
      + destruct (jump_transfer B1' B1 B2 bi' bi bj bl1 bl2 pre1' pre1 pre2 Hw1' Hw1 Hbl1_none Hw2 Hbl2_none Hbi Hwp Hj) as [Hj'|Hj'].
        * left. exact Hj'.
        * right. exact Hj'.
      + destruct (jump_transfer B2' B2 B1 bj' bj bi bl2 bl1 pre2' pre2 pre1 Hw2' Hw2 Hbl2_none Hw1 Hbl1_none Hbj Hwp_rev Hj) as [Hj'|Hj'].
        * right. exact Hj'.
        * left. exact Hj'.
  Qed.

  (* Mirror of [surv_scN1] for [sc_N2]: an agent of [N] other than
     [c d] survives in [sc_N2], hence is bounded by [sc_M2]. *)
  Local Lemma surv_scN2 (x : nat) (Hx : has_agent A N x) (Hxc : x <> c) (Hxd : x <> d) :
    x <= sc_M2.
  Proof.
    apply (proj1 (has_agent_In A N x)) in Hx.
    apply (proj1 (in_map_iff fst (nt_agents N) x)) in Hx.
    destruct Hx as [q [Hqx Hqin]].
    subst x.
    assert (Hqf : In q (filter (fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d)) (nt_agents N))).
    { apply (proj2 (filter_In (fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d)) q (nt_agents N))).
      split.
      - exact Hqin.
      - assert (Hnc : negb (Nat.eqb (fst q) c) = true).
        { destruct (Nat.eqb (fst q) c) eqn:Hb.
          + exfalso. apply (proj1 (Nat.eqb_eq (fst q) c)) in Hb. apply Hxc. exact Hb.
          + reflexivity. }
        assert (Hnd : negb (Nat.eqb (fst q) d) = true).
        { destruct (Nat.eqb (fst q) d) eqn:Hb.
          + exfalso. apply (proj1 (Nat.eqb_eq (fst q) d)) in Hb. apply Hxd. exact Hb.
          + reflexivity. }
        rewrite Hnc, Hnd. simpl. reflexivity. }
    assert (HxN2 : In (fst q) (map fst (nt_agents sc_N2))).
    { change (In (fst q) (map fst (filter (fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d)) (nt_agents N)
                                     ++ map (fun p : nat * A => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r2))))).
      rewrite map_app.
      apply in_or_app. left.
      apply (proj2 (in_map_iff fst (filter (fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d)) (nt_agents N)) (fst q))).
      exists q. split. - reflexivity. - exact Hqf. }
    apply (agent_id_le_max_agent_id A sc_N2 (fst q)).
    apply (proj2 (has_agent_In A sc_N2 (fst q))).
    exact HxN2.
  Qed.

  (* Mirror of [sc_M1_ge_fresh1] for [sc_N2]: a freshened id of [N]
     (relative to the [r2] RHS) is an agent of [sc_N2], hence bounded
     by [sc_M2]. *)
  Local Lemma sc_M2_ge_fresh2 (q : nat * A) (Hq : In q (nt_agents (ru_rhs r2))) :
    fresh_id A N (fst q) <= sc_M2.
  Proof.
    assert (Hag : In (fresh_id A N (fst q), snd q) (nt_agents sc_N2)).
    { unfold sc_N2, raw_splice, splice_agents.
      apply in_or_app. right.
      apply (proj2 (in_map_iff (fun p : nat * A => (fresh_id A N (fst p), snd p))
             (nt_agents (ru_rhs r2)) (fresh_id A N (fst q), snd q))).
      exists q. split. - reflexivity. - exact Hq. }
    apply (agent_id_le_max_agent_id A sc_N2 (fresh_id A N (fst q))).
    apply (proj2 (has_agent_In A sc_N2 (fresh_id A N (fst q)))).
    exact (In_map fst (nt_agents sc_N2) (fresh_id A N (fst q), snd q) Hag).
  Qed.

  (* A comb terminal from an [r1]-wire-bound start has an [N] agent id. *)
  Local Lemma comb_terminal_has_agent_r1 (p e : port_ref) (B : nat)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hcomb : comb_resolve B p = Some e) :
    has_agent A N (fst e).
  Proof.
    assert (Hage_p : has_agent A N (fst p)).
    { assert (Hfab : fst p = a \/ fst p = b).
      { exact (r1bound_ab_port p (wire_bound_implies_bound A Ar a b r1 p Hp)). }
      destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Ha. } { exact Hb. } }
    exact (comb_resolve_result_in_N B p Hage_p e Hcomb).
  Qed.

  (* If [rw2'e e = e] and [e] is not [r2]-wire-bound, then [e] is
     not [r2]-bound at all: a bound port would be either a wire
     (contradicting non-wire-boundness) or a hand-off (making
     [rw2'e e] a freshening relative to [N], above [max_agent_id]). *)
  Local Lemma is_bound_port_r2_false_of_rw2e_id (e : port_ref)
    (Hid : rw2'e e = e)
    (Hnb : is_wire_bound_pos A Ar c d r2 e = false)
    (Hage : has_agent A N (fst e)) :
    is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false.
  Proof.
    assert (Hle : fst e <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e) Hage). }
    destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) eqn:Hbd; [|reflexivity].
    exfalso.
    unfold is_bound_port in Hbd.
    destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i|] eqn:Hbp; [|discriminate Hbd].
    destruct (conn_of_bound_Some A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 i
                (bound_pos_of_Some_range _ _ _ _ _ _ Hbp)) as [cc [Hcc Hccin]].
    destruct (handoff_port A cc) as [pho0|] eqn:Hho.
    - assert (Hwp_none : wire_partner_of A Ar c d r2 e = None).
      { destruct (wire_partner_of A Ar c d r2 e) as [fp|] eqn:Hwp; [|reflexivity].
        pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e fp Hwp) as Hw.
        rewrite Hnb in Hw. discriminate Hw. }
      assert (Hrw : rw2'e e = freshen_pr A N pho0).
      { exact (rw2e_fresh_of_handoff e pho0 i cc Hbp Hcc Hccin Hho Hwp_none). }
      rewrite Hid in Hrw.
      assert (HgtN : max_agent_id A N < fst e).
      { unfold freshen_pr in Hrw. assert (Hfst : fst e = fresh_id A N (fst pho0)).
        { rewrite Hrw. reflexivity. } rewrite Hfst.
        exact (fresh_id_gt_max A N (fst pho0)). }
      lia.
    - assert (Hwic : is_wire_conn A cc = true).
      { assert (Hcin : conn_contains_bound A cc i = true).
        { unfold conn_of_bound in Hcc. exact (proj2 (find_some _ _ Hcc)). }
        exact (handoff_port_None_wire A cc i Hcin Hho). }
      assert (Hwb : is_wire_bound_pos A Ar c d r2 e = true).
      { rewrite (is_wire_bound_pos_of_conn A Ar c d r2 i e Hbp cc Hcc). exact Hwic. }
      rewrite Hnb in Hwb. discriminate Hwb.
  Qed.

  (* A comb terminal [e] (from an [r1]-wire-bound start) is never
     [rw2'e]-mapped to a port freshened relative to [sc_N2]: the
     [rw2'e]-identity case puts [fst e] above [sc_M2], impossible for
     a terminal (survival / [comb_terminal_not_abcd]), and the
     [rw2'e]-freshen case puts a freshening relative to [N] equal to
     one relative to [sc_N2], impossible by the [sc_M2] bounds. *)
  Local Lemma rw2e_not_freshen_scN2 (p e pr : port_ref) (B : nat)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hcomb : comb_resolve B p = Some e) :
    rw2'e e <> freshen_pr A sc_N2 pr.
  Proof.
    intros Heq.
    assert (Hage_e : has_agent A N (fst e)).
    { exact (comb_terminal_has_agent_r1 p e B Hp Hcomb). }
    assert (Hle_e : fst e <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e) Hage_e). }
    destruct (proj1 (comb_resolve_from_walk B p e) Hcomb)
      as [bl [pre [Hwalk [Hfe [Hnb1 Hnb2]]]]].
    destruct (rewire_endpoint_char N c d r2 e) as [Hid | [pho Hfresh]].
    - unfold rw2'e in Heq. rewrite Hid in Heq.
      assert (Hgt : sc_M2 < fst e).
      { unfold freshen_pr in Heq.
        assert (Hfst : fst e = fresh_id A sc_N2 (fst pr)). { rewrite Heq. reflexivity. }
        rewrite Hfst. unfold sc_M2. exact (fresh_id_gt_max A sc_N2 (fst pr)). }
      assert (Hbd2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
      { exact (is_bound_port_r2_false_of_rw2e_id e Hid Hnb2 Hage_e). }
      destruct (Nat.eq_dec (fst e) c) as [Hfc|Hfc].
      + exfalso.
        assert (Hbd1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false).
        { destruct e as [x p0]. simpl in Hfc. subst x.
          unfold is_bound_port, bound_pos_of. simpl.
          assert (Hxa : Nat.eqb c a = false).
          { apply (proj2 (Nat.eqb_neq c a)). apply not_eq_sym. exact (proj1 Hdisj). }
          assert (Hxb : Nat.eqb c b = false).
          { apply (proj2 (Nat.eqb_neq c b)). apply not_eq_sym. exact (proj1 (proj2 (proj2 Hdisj))). }
          rewrite Hxa, Hxb. reflexivity. }
        destruct (comb_terminal_not_abcd B p e Hcomb (or_introl Hp) Hbd1 Hbd2 Hage_e) as [_ [_ [Hnc _]]].
        rewrite Hfc in Hnc. exact (Hnc eq_refl).
      + destruct (Nat.eq_dec (fst e) d) as [Hfd|Hfd].
        * exfalso.
          assert (Hbd1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false).
          { destruct e as [x p0]. simpl in Hfd. subst x.
            unfold is_bound_port, bound_pos_of. simpl.
            assert (Hxa : Nat.eqb d a = false).
            { apply (proj2 (Nat.eqb_neq d a)). apply not_eq_sym. exact (proj1 (proj2 Hdisj)). }
            assert (Hxb : Nat.eqb d b = false).
            { apply (proj2 (Nat.eqb_neq d b)). apply not_eq_sym. exact (proj2 (proj2 (proj2 Hdisj))). }
            rewrite Hxa, Hxb. reflexivity. }
          destruct (comb_terminal_not_abcd B p e Hcomb (or_introl Hp) Hbd1 Hbd2 Hage_e) as [_ [_ [_ Hnd]]].
          rewrite Hfd in Hnd. exact (Hnd eq_refl).
        * assert (Hle : fst e <= sc_M2).
          { exact (surv_scN2 (fst e) Hage_e Hfc Hfd). }
          lia.
    - unfold rw2'e in Heq. rewrite Hfresh in Heq.
      assert (Hho : exists pos cc0, e = bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d pos
                      /\ conn_of_bound A (ru_conn r2) pos = Some cc0 /\ In cc0 (ru_conn r2)
                      /\ handoff_port A cc0 = Some pho).
      { exact (rewire_to_freshen_is_handoff_bound A Ar N c d r2 (proj1 Hap_cd) Hc2 Hr2 e pho Hage_e Hfresh). }
      destruct Hho as [pos [cc0 [He_bp [Hcc0 [Hcin0 Hho0]]]]].
      assert (Hpho_rhs : In (fst pho) (map fst (nt_agents (ru_rhs r2)))).
      { exact (handoff_port_in_rhs_r2 cc0 Hcin0 pho Hho0). }
      destruct (proj1 (in_map_iff fst (nt_agents (ru_rhs r2)) (fst pho)) Hpho_rhs) as [q [Hqeq Hqin]].
      assert (Hle : fresh_id A N (fst pho) <= sc_M2).
      { rewrite <- Hqeq. exact (sc_M2_ge_fresh2 q Hqin). }
      assert (Hgt : sc_M2 < fresh_id A sc_N2 (fst pr)).
      { unfold sc_M2. exact (fresh_id_gt_max A sc_N2 (fst pr)). }
      unfold freshen_pr in Heq.
      assert (Hfst : fresh_id A N (fst pho) = fresh_id A sc_N2 (fst pr)).
      { injection Heq as Hfst _. exact Hfst. }
      lia.
  Qed.

  (* If two comb terminals from [r1]-wire-bound starts have the same
     [rw2'e]-image, they are equal: the identity/fresh mix is excluded
     by the [max_agent_id] bound, and the fresh/fresh case by distinct
     hand-off positions. *)
  Local Lemma rw2e_eq_of_comb_terminals (p p' e e' : port_ref) (B B' : nat)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hp' : is_wire_bound_pos A Ar a b r1 p' = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hcomb' : comb_resolve B' p' = Some e') :
    rw2'e e = rw2'e e' -> e = e'.
  Proof.
    intros Heq.
    assert (Hage_e : has_agent A N (fst e)).
    { exact (comb_terminal_has_agent_r1 p e B Hp Hcomb). }
    assert (Hage_e' : has_agent A N (fst e')).
    { exact (comb_terminal_has_agent_r1 p' e' B' Hp' Hcomb'). }
    assert (Hle_e : fst e <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e) Hage_e). }
    assert (Hle_e' : fst e' <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e') Hage_e'). }
    destruct (rewire_endpoint_char N c d r2 e) as [Hid | [pho Hf]].
    - destruct (rewire_endpoint_char N c d r2 e') as [Hid' | [pho' Hf']].
      + unfold rw2'e in Heq. rewrite Hid, Hid' in Heq. exact Heq.
      + unfold rw2'e in Heq. rewrite Hid, Hf' in Heq.
        assert (Hgt : max_agent_id A N < fst e).
        { unfold freshen_pr in Heq.
          assert (Hfst : fst e = fresh_id A N (fst pho')). { rewrite Heq. reflexivity. }
          rewrite Hfst. exact (fresh_id_gt_max A N (fst pho')). }
        lia.
    - destruct (rewire_endpoint_char N c d r2 e') as [Hid' | [pho' Hf']].
      + unfold rw2'e in Heq. rewrite Hf, Hid' in Heq.
        assert (Hgt : max_agent_id A N < fst e').
        { unfold freshen_pr in Heq.
          assert (Hfst : fst e' = fresh_id A N (fst pho)). { rewrite <- Heq. reflexivity. }
          rewrite Hfst. exact (fresh_id_gt_max A N (fst pho)). }
        lia.
      + unfold rw2'e in Heq. rewrite Hf, Hf' in Heq.
        assert (Hpho_eq : pho = pho').
        { exact (freshen_pr_inj A N pho pho' Heq). }
        destruct (rewire_to_freshen_is_handoff_bound A Ar N c d r2 (proj1 Hap_cd) Hc2 Hr2
                    e pho Hage_e Hf) as [pos [cc [He_bp [Hcc [Hcin Hho]]]]].
        destruct (rewire_to_freshen_is_handoff_bound A Ar N c d r2 (proj1 Hap_cd) Hc2 Hr2
                    e' pho' Hage_e' Hf') as [pos' [cc' [He'_bp [Hcc' [Hcin' Hho']]]]].
        assert (Hpos_eq : pos = pos').
        { exact (handoff_ports_distinct_positions A Ar r2 Hc2 Hr2 pos pos' cc cc'
                   Hcc Hcc' Hcin Hcin' pho pho' Hho Hho' Hpho_eq). }
        rewrite He_bp, He'_bp, Hpos_eq. reflexivity.
  Qed.

  (* Fuel invariance of [r2]-jumps in [comb_walk]: if [comb_resolve]
     terminates at [e] from [p] with fuel [B] and the [r1] resolution
     in [N] terminates at [q] with fuel [n], then [r2]-jump existence
     in [comb_walk] is the same for fuels [B] and [n]. *)
  Local Lemma r2jump_walk_invariant (p q e : port_ref) (B n : nat) :
    comb_resolve B p = Some e ->
    resolve_wire_endpoint_ho A Ar N a b r1 n p = Some q ->
    (exists x, In x (comb_walk B p) /\ comb_jump_is_r2 x = true) <->
    (exists x, In x (comb_walk n p) /\ comb_jump_is_r2 x = true).
  Proof.
    revert p q e n. induction B as [|B' IH]; intros p q e n Hcomb Hres.
    - simpl in Hcomb. discriminate Hcomb.
    - destruct n as [|n'].
      + simpl in Hres. discriminate Hres.
      + destruct (far_endpoint A N p) as [e0|] eqn:Hfe.
        * simpl in Hcomb. rewrite Hfe in Hcomb.
          destruct (is_wire_bound_pos A Ar a b r1 e0) eqn:Hb1.
          -- destruct (wire_partner_of A Ar a b r1 e0) as [e'|] eqn:Hwp.
             ++ assert (Hres' : resolve_wire_endpoint_ho A Ar N a b r1 n' e' = Some q).
                { simpl in Hres. rewrite Hfe in Hres.
                  assert (Hbd : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e0 = true).
                  { exact (wire_bound_implies_bound A Ar a b r1 e0 Hb1). }
                  rewrite Hbd, Hwp in Hres. exact Hres. }
                assert (Hnext : comb_next p = Some e').
                { unfold comb_next. rewrite Hfe, Hb1, Hwp. reflexivity. }
                rewrite (comb_walk_step_Some B' p e' Hnext).
                rewrite (comb_walk_step_Some n' p e' Hnext).
                assert (Hjp : comb_jump_is_r2 p = false).
                { unfold comb_jump_is_r2. rewrite Hfe, Hb1. simpl. reflexivity. }
                pose proof (IH e' q e n' Hcomb Hres') as IHiff.
                split.
                --- intros [x [Hx Hxj]]. destruct Hx as [Hpx|Hx]; [subst x; rewrite Hjp in Hxj; discriminate Hxj|].
                    destruct (proj1 IHiff (ex_intro _ x (conj Hx Hxj))) as [x' [Hx' Hxj']].
                    exists x'. split. { right. exact Hx'. } { exact Hxj'. }
                --- intros [x [Hx Hxj]]. destruct Hx as [Hpx|Hx]; [subst x; rewrite Hjp in Hxj; discriminate Hxj|].
                    destruct (proj2 IHiff (ex_intro _ x (conj Hx Hxj))) as [x' [Hx' Hxj']].
                    exists x'. split. { right. exact Hx'. } { exact Hxj'. }
             ++ discriminate Hcomb.
          -- destruct (is_wire_bound_pos A Ar c d r2 e0) eqn:Hb2.
             ++ destruct (wire_partner_of A Ar c d r2 e0) as [e'|] eqn:Hwp2.
                ** assert (Hjp : comb_jump_is_r2 p = true).
                   { unfold comb_jump_is_r2. rewrite Hfe, Hb1, Hb2. reflexivity. }
                   assert (Hnext : comb_next p = Some e').
                   { unfold comb_next. rewrite Hfe, Hb1, Hb2, Hwp2. reflexivity. }
                   rewrite (comb_walk_step_Some B' p e' Hnext).
                   rewrite (comb_walk_step_Some n' p e' Hnext).
                   split; intros [x [Hx Hxj]]; exists p; split;
                     [left; reflexivity | exact Hjp | left; reflexivity | exact Hjp].
                ** discriminate Hcomb.
             ++ assert (Hnext : comb_next p = None).
                { unfold comb_next. rewrite Hfe, Hb1, Hb2. reflexivity. }
                rewrite (comb_walk_step_None B' p Hnext).
                rewrite (comb_walk_step_None n' p Hnext).
                assert (Hjp : comb_jump_is_r2 p = false).
                { unfold comb_jump_is_r2. rewrite Hfe, Hb1, Hb2. reflexivity. }
                split; intros [x [Hx Hxj]]; destruct Hx as [Hpx|Hx];
                  [subst x; rewrite Hjp in Hxj; discriminate Hxj | destruct Hx
                  | subst x; rewrite Hjp in Hxj; discriminate Hxj | destruct Hx].
        * simpl in Hcomb. rewrite Hfe in Hcomb. discriminate Hcomb.
  Qed.

  (* Hand-off/hand-off terminal coincidence: two comb terminals whose
     [sc_N2] resolutions freshen the same target are equal — the
     freshened ports coincide, hence the hand-off positions coincide,
     hence the bound ports coincide. *)
  Local Lemma comb_terminal_eq_of_scN2_ho (p p' e e' t : port_ref) (B B' : nat)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hp' : is_wire_bound_pos A Ar a b r1 p' = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hcomb' : comb_resolve B' p' = Some e')
    (Hho : exists pr i cc, is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true /\
                wire_partner_of A Ar a b r1 e = None /\
                bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i /\
                conn_of_bound A (ru_conn r1) i = Some cc /\
                In cc (ru_conn r1) /\ handoff_port A cc = Some pr /\
                t = freshen_pr A sc_N2 pr)
    (Hho' : exists pr' i' cc', is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e' = true /\
                wire_partner_of A Ar a b r1 e' = None /\
                bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e' = Some i' /\
                conn_of_bound A (ru_conn r1) i' = Some cc' /\
                In cc' (ru_conn r1) /\ handoff_port A cc' = Some pr' /\
                t = freshen_pr A sc_N2 pr') :
    e = e'.
  Proof.
    destruct Hho as [pr [i [cc [Hib [Hwp [Hbp [Hcc [Hcin [Hhoport Ht]]]]]]]]].
    destruct Hho' as [pr' [i' [cc' [Hib' [Hwp' [Hbp' [Hcc' [Hcin' [Hhoport' Ht']]]]]]]]].
    assert (Hpr : pr = pr').
    { apply (freshen_pr_inj A sc_N2 pr pr'). rewrite <- Ht, <- Ht'. reflexivity. }
    assert (Hi : i = i').
    { exact (handoff_ports_distinct_positions A Ar r1 Hc1 Hr1 i i' cc cc'
               Hcc Hcc' Hcin Hcin' pr pr' Hhoport Hhoport' Hpr). }
    assert (He : e = bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i).
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b
               (proj1 Hap_ab) e i (bound_pos_of_Some_range _ _ _ _ _ _ Hbp) Hbp). }
    assert (He' : e' = bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i').
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b
               (proj1 Hap_ab) e' i' (bound_pos_of_Some_range _ _ _ _ _ _ Hbp') Hbp'). }
    rewrite He, He', Hi. reflexivity.
  Qed.

  (* Terminal coincidence for a shared [sc_N2] endpoint: if two
     comb terminals (from [r1]-wire-bound starts) have the same
     [sc_N2] resolution value, they are equal. The rewire/rewire
     case is [rw2e_eq_of_comb_terminals], the hand-off/hand-off case
     is [comb_terminal_eq_of_scN2_ho], and the mixed cases are
     impossible by [rw2e_not_freshen_scN2]. *)
  Local Lemma comb_terminal_eq_of_scN2_endpoint (p p' e e' t : port_ref) (B B' : nat)
    (Hp : is_wire_bound_pos A Ar a b r1 p = true)
    (Hp' : is_wire_bound_pos A Ar a b r1 p' = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hcomb' : comb_resolve B' p' = Some e')
    (Ht : t = rw2'e e \/
          exists pr i cc, is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true /\
                wire_partner_of A Ar a b r1 e = None /\
                bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i /\
                conn_of_bound A (ru_conn r1) i = Some cc /\
                In cc (ru_conn r1) /\ handoff_port A cc = Some pr /\
                t = freshen_pr A sc_N2 pr)
    (Ht' : t = rw2'e e' \/
          exists pr' i' cc', is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e' = true /\
                wire_partner_of A Ar a b r1 e' = None /\
                bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e' = Some i' /\
                conn_of_bound A (ru_conn r1) i' = Some cc' /\
                In cc' (ru_conn r1) /\ handoff_port A cc' = Some pr' /\
                t = freshen_pr A sc_N2 pr') :
    e = e'.
  Proof.
    destruct Ht as [Ht|Ht]; destruct Ht' as [Ht'|Ht'].
    - apply (rw2e_eq_of_comb_terminals p p' e e' B B' Hp Hp' Hcomb Hcomb').
      rewrite <- Ht, <- Ht'. reflexivity.
    - destruct Ht' as [pr' [i' [cc' [Hib' [Hwp' [Hbp' [Hcc' [Hcin' [Hhoport' Ht'f]]]]]]]]].
      exfalso. apply (rw2e_not_freshen_scN2 p e pr' B Hp Hcomb).
      rewrite <- Ht, <- Ht'f. reflexivity.
    - destruct Ht as [pr [i [cc [Hib [Hwp [Hbp [Hcc [Hcin [Hhoport Ht'f]]]]]]]]].
      exfalso. apply (rw2e_not_freshen_scN2 p' e' pr B' Hp' Hcomb').
      rewrite <- Ht', <- Ht'f. reflexivity.
    - exact (comb_terminal_eq_of_scN2_ho p p' e e' t B B' Hp Hp' Hcomb Hcomb' Ht Ht').
  Qed.

  (* Mirror of [crossing_ep_iff_walk_r2]: an [r2] resolution endpoint
     is [r1]-wire-bound iff the comb walk from the start takes an
     [r1] jump. *)
  Local Lemma crossing_ep_iff_walk_r1 (n : nat) (p qN : port_ref) :
    resolve_wire_endpoint_ho A Ar N c d r2 n p = Some qN ->
    (is_wire_bound_pos A Ar a b r1 qN = true <->
     exists x, In x (comb_walk n p) /\ comb_jump_is_r1 x = true).
  Proof.
    revert p qN. induction n as [|n' IH]; intros p qN Hres.
    - simpl in Hres. discriminate Hres.
    - destruct (far_endpoint A N p) as [e|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hb1.
        * destruct (wire_partner_of A Ar a b r1 e) as [e'|] eqn:Hwp.
          -- assert (Hbound2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
             { destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) eqn:Hb; [|reflexivity].
               exfalso.
               pose proof (r2bound_cd_port e Hb) as Hcd.
               pose proof (is_wire_bound_pos_ab e Hb1) as Hab.
               destruct Hcd as [Hc|Hd]; destruct Hab as [Ha|Hbb]; destruct Hdisj as [Hac [Had [Hbc Hbd]]]; congruence. }
             simpl in Hres. rewrite Hfe, Hbound2 in Hres. injection Hres as Hq. subst qN.
             assert (Hnb2 : is_wire_bound_pos A Ar c d r2 e = false).
             { destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hb; [|reflexivity].
               pose proof (wire_bound_implies_bound A Ar c d r2 e Hb) as Hbd.
               rewrite Hbound2 in Hbd. discriminate Hbd. }
             assert (Hnext : comb_next p = Some e').
             { unfold comb_next. rewrite Hfe, Hb1, Hwp. reflexivity. }
             rewrite (comb_walk_step_Some n' p e' Hnext).
             split.
             --- intros _. exists p. split; [left; reflexivity|].
                 unfold comb_jump_is_r1. rewrite Hfe. rewrite Hnb2. rewrite Hb1. simpl. reflexivity.
             --- intros _. exact Hb1.
          -- exfalso. pose proof (wire_bound_pos_has_partner A Ar a b r1 e Hb1) as Hhas.
             rewrite Hwp in Hhas. exact (Hhas eq_refl).
        * destruct (is_wire_bound_pos A Ar c d r2 e) eqn:Hb2.
          -- destruct (wire_partner_of A Ar c d r2 e) as [e'|] eqn:Hwp.
             ++ assert (Hbound : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true).
                { exact (wire_bound_implies_bound A Ar c d r2 e Hb2). }
                assert (Hres' : resolve_wire_endpoint_ho A Ar N c d r2 n' e' = Some qN).
                { simpl in Hres. rewrite Hfe, Hbound, Hwp in Hres. exact Hres. }
                assert (Hnext : comb_next p = Some e').
                { unfold comb_next. rewrite Hfe, Hb1, Hb2, Hwp. reflexivity. }
                rewrite (comb_walk_step_Some n' p e' Hnext).
                pose proof (IH e' qN Hres') as IHiff.
                assert (Hjump_p : comb_jump_is_r1 p = false).
                { unfold comb_jump_is_r1. rewrite Hfe, Hb2. simpl. reflexivity. }
                split.
                --- intro Hwb. destruct (proj1 IHiff Hwb) as [x [Hx_in Hx_jump]].
                    exists x. split; [right; exact Hx_in|exact Hx_jump].
                --- intros [x [Hx_in Hx_jump]].
                    destruct Hx_in as [Hpx|Hx_in]; [subst x|].
                    +++ rewrite Hjump_p in Hx_jump. discriminate Hx_jump.
                    +++ apply (proj2 IHiff). exists x. split; assumption.
             ++ exfalso. pose proof (wire_bound_pos_has_partner A Ar c d r2 e Hb2) as Hhas.
                rewrite Hwp in Hhas. exact (Hhas eq_refl).
          -- destruct (is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) eqn:Hbound.
             ++ assert (HwpNone : wire_partner_of A Ar c d r2 e = None).
                { destruct (wire_partner_of A Ar c d r2 e) as [e'|] eqn:Hwp; [|reflexivity].
                  pose proof (wire_partner_Some_is_wire_bound A Ar c d r2 e e' Hwp) as Hwb.
                  rewrite Hb2 in Hwb. discriminate Hwb. }
                assert (Hres2 : match bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e with
                   | Some i => match conn_of_bound A (ru_conn r2) i with
                               | Some cc => match handoff_port A cc with
                                            | Some pr => Some (freshen_pr A N pr)
                                            | None => None end
                               | None => None end
                   | None => None end = Some qN).
                { simpl in Hres. rewrite Hfe, Hbound, HwpNone in Hres. exact Hres. }
                destruct (bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e) as [i|] eqn:Hbp.
                ** destruct (conn_of_bound A (ru_conn r2) i) as [cc|] eqn:Hcc.
                   --- destruct (handoff_port A cc) as [pr|] eqn:Hho.
                       +++ injection Hres2 as Hq. subst qN.
                           assert (Hfresh : is_wire_bound_pos A Ar a b r1 (freshen_pr A N pr) = false).
                           { destruct (is_wire_bound_pos A Ar a b r1 (freshen_pr A N pr)) eqn:Hwb; [|reflexivity].
                             pose proof (wire_bound_implies_bound A Ar a b r1 (freshen_pr A N pr) Hwb) as Hbd.
                             pose proof (fresh_port_not_r1bound pr) as Hnb.
                             rewrite Hnb in Hbd. discriminate Hbd. }
                           assert (Hnext : comb_next p = None).
                           { unfold comb_next. rewrite Hfe, Hb1, Hb2. reflexivity. }
                           rewrite (comb_walk_step_None n' p Hnext).
                           assert (Hjump_p : comb_jump_is_r1 p = false).
                           { unfold comb_jump_is_r1. rewrite Hfe, Hb1, Hb2. reflexivity. }
                           split.
                           ++++ rewrite Hfresh. intro Hcon. discriminate Hcon.
                           ++++ intros [x [Hx_in Hx_jump]].
                                destruct Hx_in as [Hpx|Hfalse]; [subst x; rewrite Hjump_p in Hx_jump; discriminate Hx_jump | destruct Hfalse].
                       +++ discriminate Hres2.
                   --- discriminate Hres2.
                ** discriminate Hres2.
             ++ simpl in Hres. rewrite Hfe, Hbound in Hres.
                injection Hres as Hq. subst qN.
                assert (Hnext : comb_next p = None).
                { unfold comb_next. rewrite Hfe, Hb1, Hb2. reflexivity. }
                rewrite (comb_walk_step_None n' p Hnext).
                assert (Hjump_p : comb_jump_is_r1 p = false).
                { unfold comb_jump_is_r1. rewrite Hfe, Hb1, Hb2. reflexivity. }
                split.
                ** intro Hcon. rewrite Hb1 in Hcon. discriminate Hcon.
                ** intros [x [Hx_in Hx_jump]].
                   destruct Hx_in as [Hpx|Hfalse]; [subst x; rewrite Hjump_p in Hx_jump; discriminate Hx_jump | destruct Hfalse].
      + simpl in Hres. rewrite Hfe in Hres. discriminate Hres.
  Qed.

  (* Mirror of [r2jump_walk_invariant] for [r1]-jumps and the [r2]
     resolution in [N]. *)
  (* A comb terminal from an [r2]-wire-bound start has an [N] agent id. *)
  Local Lemma comb_terminal_has_agent_r2 (p e : port_ref) (B : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hcomb : comb_resolve B p = Some e) :
    has_agent A N (fst e).
  Proof.
    assert (Hage_p : has_agent A N (fst p)).
    { assert (Hfab : fst p = c \/ fst p = d).
      { exact (r2bound_cd_port p (wire_bound_implies_bound A Ar c d r2 p Hp)). }
      destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Hc. } { exact Hd. } }
    exact (comb_resolve_result_in_N B p Hage_p e Hcomb).
  Qed.

  (* If [rw1e e = e] and [e] is not [r1]-wire-bound, then [e] is
     not [r1]-bound at all. Mirror of [is_bound_port_r2_false_of_rw2e_id]. *)
  Local Lemma is_bound_port_r1_false_of_rw1e_id (e : port_ref)
    (Hid : rw1e e = e)
    (Hnb : is_wire_bound_pos A Ar a b r1 e = false)
    (Hage : has_agent A N (fst e)) :
    is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false.
  Proof.
    assert (Hle : fst e <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e) Hage). }
    destruct (is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) eqn:Hbd; [|reflexivity].
    exfalso.
    unfold is_bound_port in Hbd.
    destruct (bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e) as [i|] eqn:Hbp; [|discriminate Hbd].
    destruct (conn_of_bound_Some A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 i
                (bound_pos_of_Some_range _ _ _ _ _ _ Hbp)) as [cc [Hcc Hccin]].
    destruct (handoff_port A cc) as [pho0|] eqn:Hho.
    - assert (Hwp_none : wire_partner_of A Ar a b r1 e = None).
      { destruct (wire_partner_of A Ar a b r1 e) as [fp|] eqn:Hwp; [|reflexivity].
        pose proof (wire_partner_Some_is_wire_bound A Ar a b r1 e fp Hwp) as Hw.
        rewrite Hnb in Hw. discriminate Hw. }
      assert (Hrw : rw1e e = freshen_pr A N pho0).
      { exact (rw1e_fresh_of_handoff e pho0 i cc Hbp Hcc Hccin Hho Hwp_none). }
      rewrite Hid in Hrw.
      assert (HgtN : max_agent_id A N < fst e).
      { unfold freshen_pr in Hrw. assert (Hfst : fst e = fresh_id A N (fst pho0)).
        { rewrite Hrw. reflexivity. } rewrite Hfst.
        exact (fresh_id_gt_max A N (fst pho0)). }
      lia.
    - assert (Hwic : is_wire_conn A cc = true).
      { assert (Hcin : conn_contains_bound A cc i = true).
        { unfold conn_of_bound in Hcc. exact (proj2 (find_some _ _ Hcc)). }
        exact (handoff_port_None_wire A cc i Hcin Hho). }
      assert (Hwb : is_wire_bound_pos A Ar a b r1 e = true).
      { rewrite (is_wire_bound_pos_of_conn A Ar a b r1 i e Hbp cc Hcc). exact Hwic. }
      rewrite Hnb in Hwb. discriminate Hwb.
  Qed.

  (* Mirror of [rw2e_not_freshen_scN2] for [rw1e]/[sc_N1]. *)
  Local Lemma rw1e_not_freshen_scN1 (p e pr : port_ref) (B : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hcomb : comb_resolve B p = Some e) :
    rw1e e <> freshen_pr A sc_N1 pr.
  Proof.
    intros Heq.
    assert (Hage_e : has_agent A N (fst e)).
    { exact (comb_terminal_has_agent_r2 p e B Hp Hcomb). }
    assert (Hle_e : fst e <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e) Hage_e). }
    destruct (proj1 (comb_resolve_from_walk B p e) Hcomb)
      as [bl [pre [Hwalk [Hfe [Hnb1 Hnb2]]]]].
    destruct (rewire_endpoint_char N a b r1 e) as [Hid | [pho Hfresh]].
    - unfold rw1e in Heq. rewrite Hid in Heq.
      assert (Hgt : sc_M1 < fst e).
      { unfold freshen_pr in Heq.
        assert (Hfst : fst e = fresh_id A sc_N1 (fst pr)). { rewrite Heq. reflexivity. }
        rewrite Hfst. unfold sc_M1. exact (fresh_id_gt_max A sc_N1 (fst pr)). }
      assert (Hid' : rw1e e = e). { unfold rw1e. exact Hid. }
      assert (Hbd1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false).
      { exact (is_bound_port_r1_false_of_rw1e_id e Hid' Hnb1 Hage_e). }
      destruct (Nat.eq_dec (fst e) a) as [Hfa|Hfa].
      + exfalso.
        assert (Hbd2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
        { destruct e as [x p0]. simpl in Hfa. subst x.
          unfold is_bound_port, bound_pos_of. simpl.
          assert (Hxa : Nat.eqb a c = false).
          { apply (proj2 (Nat.eqb_neq a c)). exact (proj1 Hdisj). }
          assert (Hxb : Nat.eqb a d = false).
          { apply (proj2 (Nat.eqb_neq a d)). exact (proj1 (proj2 Hdisj)). }
          rewrite Hxa, Hxb. reflexivity. }
        destruct (comb_terminal_not_abcd B p e Hcomb (or_intror Hp) Hbd1 Hbd2 Hage_e) as [Hna _].
        rewrite Hfa in Hna. exact (Hna eq_refl).
      + destruct (Nat.eq_dec (fst e) b) as [Hfb|Hfb].
        * exfalso.
          assert (Hbd2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = false).
          { destruct e as [x p0]. simpl in Hfb. subst x.
            unfold is_bound_port, bound_pos_of. simpl.
            assert (Hxa : Nat.eqb b c = false).
            { apply (proj2 (Nat.eqb_neq b c)). exact (proj1 (proj2 (proj2 Hdisj))). }
            assert (Hxb : Nat.eqb b d = false).
            { apply (proj2 (Nat.eqb_neq b d)). exact (proj2 (proj2 (proj2 Hdisj))). }
            rewrite Hxa, Hxb. reflexivity. }
          destruct (comb_terminal_not_abcd B p e Hcomb (or_intror Hp) Hbd1 Hbd2 Hage_e) as [_ [Hnb _]].
          rewrite Hfb in Hnb. exact (Hnb eq_refl).
        * assert (Hle : fst e <= sc_M1).
          { exact (surv_scN1 (fst e) Hage_e Hfa Hfb). }
          lia.
    - unfold rw1e in Heq. rewrite Hfresh in Heq.
      assert (Hho : exists pos cc0, e = bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b pos
                      /\ conn_of_bound A (ru_conn r1) pos = Some cc0 /\ In cc0 (ru_conn r1)
                      /\ handoff_port A cc0 = Some pho).
      { exact (rewire_to_freshen_is_handoff_bound A Ar N a b r1 (proj1 Hap_ab) Hc1 Hr1 e pho Hage_e Hfresh). }
      destruct Hho as [pos [cc0 [He_bp [Hcc0 [Hcin0 Hho0]]]]].
      assert (Hpho_rhs : In (fst pho) (map fst (nt_agents (ru_rhs r1)))).
      { exact (handoff_port_in_rhs_r1 cc0 Hcin0 pho Hho0). }
      destruct (proj1 (in_map_iff fst (nt_agents (ru_rhs r1)) (fst pho)) Hpho_rhs) as [q [Hqeq Hqin]].
      assert (Hle : fresh_id A N (fst pho) <= sc_M1).
      { rewrite <- Hqeq. exact (sc_M1_ge_fresh1 q Hqin). }
      assert (Hgt : sc_M1 < fresh_id A sc_N1 (fst pr)).
      { unfold sc_M1. exact (fresh_id_gt_max A sc_N1 (fst pr)). }
      unfold freshen_pr in Heq.
      assert (Hfst : fresh_id A N (fst pho) = fresh_id A sc_N1 (fst pr)).
      { injection Heq as Hfst _. exact Hfst. }
      lia.
  Qed.

  (* Mirror of [rw2e_eq_of_comb_terminals] for [rw1e]. *)
  Local Lemma rw1e_eq_of_comb_terminals (p p' e e' : port_ref) (B B' : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hp' : is_wire_bound_pos A Ar c d r2 p' = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hcomb' : comb_resolve B' p' = Some e') :
    rw1e e = rw1e e' -> e = e'.
  Proof.
    intros Heq.
    assert (Hage_e : has_agent A N (fst e)).
    { exact (comb_terminal_has_agent_r2 p e B Hp Hcomb). }
    assert (Hage_e' : has_agent A N (fst e')).
    { exact (comb_terminal_has_agent_r2 p' e' B' Hp' Hcomb'). }
    assert (Hle_e : fst e <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e) Hage_e). }
    assert (Hle_e' : fst e' <= max_agent_id A N).
    { exact (agent_id_le_max_agent_id A N (fst e') Hage_e'). }
    destruct (rewire_endpoint_char N a b r1 e) as [Hid | [pho Hf]].
    - destruct (rewire_endpoint_char N a b r1 e') as [Hid' | [pho' Hf']].
      + unfold rw1e in Heq. rewrite Hid, Hid' in Heq. exact Heq.
      + unfold rw1e in Heq. rewrite Hid, Hf' in Heq.
        assert (Hgt : max_agent_id A N < fst e).
        { unfold freshen_pr in Heq.
          assert (Hfst : fst e = fresh_id A N (fst pho')). { rewrite Heq. reflexivity. }
          rewrite Hfst. exact (fresh_id_gt_max A N (fst pho')). }
        lia.
    - destruct (rewire_endpoint_char N a b r1 e') as [Hid' | [pho' Hf']].
      + unfold rw1e in Heq. rewrite Hf, Hid' in Heq.
        assert (Hgt : max_agent_id A N < fst e').
        { unfold freshen_pr in Heq.
          assert (Hfst : fst e' = fresh_id A N (fst pho)). { rewrite <- Heq. reflexivity. }
          rewrite Hfst. exact (fresh_id_gt_max A N (fst pho)). }
        lia.
      + unfold rw1e in Heq. rewrite Hf, Hf' in Heq.
        assert (Hpho_eq : pho = pho').
        { exact (freshen_pr_inj A N pho pho' Heq). }
        destruct (rewire_to_freshen_is_handoff_bound A Ar N a b r1 (proj1 Hap_ab) Hc1 Hr1
                    e pho Hage_e Hf) as [pos [cc [He_bp [Hcc [Hcin Hho]]]]].
        destruct (rewire_to_freshen_is_handoff_bound A Ar N a b r1 (proj1 Hap_ab) Hc1 Hr1
                    e' pho' Hage_e' Hf') as [pos' [cc' [He'_bp [Hcc' [Hcin' Hho']]]]].
        assert (Hpos_eq : pos = pos').
        { exact (handoff_ports_distinct_positions A Ar r1 Hc1 Hr1 pos pos' cc cc'
                   Hcc Hcc' Hcin Hcin' pho pho' Hho Hho' Hpho_eq). }
        rewrite He_bp, He'_bp, Hpos_eq. reflexivity.
  Qed.

  (* Mirror of [comb_terminal_eq_of_scN2_ho] for [sc_N1]/[r2]. *)
  Local Lemma comb_terminal_eq_of_scN1_ho (p p' e e' t : port_ref) (B B' : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hp' : is_wire_bound_pos A Ar c d r2 p' = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hcomb' : comb_resolve B' p' = Some e')
    (Hho : exists pr i cc, is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true /\
                wire_partner_of A Ar c d r2 e = None /\
                bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i /\
                conn_of_bound A (ru_conn r2) i = Some cc /\
                In cc (ru_conn r2) /\ handoff_port A cc = Some pr /\
                t = freshen_pr A sc_N1 pr)
    (Hho' : exists pr' i' cc', is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e' = true /\
                wire_partner_of A Ar c d r2 e' = None /\
                bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e' = Some i' /\
                conn_of_bound A (ru_conn r2) i' = Some cc' /\
                In cc' (ru_conn r2) /\ handoff_port A cc' = Some pr' /\
                t = freshen_pr A sc_N1 pr') :
    e = e'.
  Proof.
    destruct Hho as [pr [i [cc [Hib [Hwp [Hbp [Hcc [Hcin [Hhoport Ht]]]]]]]]].
    destruct Hho' as [pr' [i' [cc' [Hib' [Hwp' [Hbp' [Hcc' [Hcin' [Hhoport' Ht']]]]]]]]].
    assert (Hpr : pr = pr').
    { apply (freshen_pr_inj A sc_N1 pr pr'). rewrite <- Ht, <- Ht'. reflexivity. }
    assert (Hi : i = i').
    { exact (handoff_ports_distinct_positions A Ar r2 Hc2 Hr2 i i' cc cc'
               Hcc Hcc' Hcin Hcin' pr pr' Hhoport Hhoport' Hpr). }
    assert (He : e = bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i).
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d
               (proj1 Hap_cd) e i (bound_pos_of_Some_range _ _ _ _ _ _ Hbp) Hbp). }
    assert (He' : e' = bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i').
    { exact (bound_pos_of_Some_inv (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d
               (proj1 Hap_cd) e' i' (bound_pos_of_Some_range _ _ _ _ _ _ Hbp') Hbp'). }
    rewrite He, He', Hi. reflexivity.
  Qed.

  (* Mirror of [comb_terminal_eq_of_scN2_endpoint] for [sc_N1]/[r2]. *)
  Local Lemma comb_terminal_eq_of_scN1_endpoint (p p' e e' t : port_ref) (B B' : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hp' : is_wire_bound_pos A Ar c d r2 p' = true)
    (Hcomb : comb_resolve B p = Some e)
    (Hcomb' : comb_resolve B' p' = Some e')
    (Ht : t = rw1e e \/
          exists pr i cc, is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true /\
                wire_partner_of A Ar c d r2 e = None /\
                bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i /\
                conn_of_bound A (ru_conn r2) i = Some cc /\
                In cc (ru_conn r2) /\ handoff_port A cc = Some pr /\
                t = freshen_pr A sc_N1 pr)
    (Ht' : t = rw1e e' \/
          exists pr' i' cc', is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e' = true /\
                wire_partner_of A Ar c d r2 e' = None /\
                bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e' = Some i' /\
                conn_of_bound A (ru_conn r2) i' = Some cc' /\
                In cc' (ru_conn r2) /\ handoff_port A cc' = Some pr' /\
                t = freshen_pr A sc_N1 pr') :
    e = e'.
  Proof.
    destruct Ht as [Ht|Ht]; destruct Ht' as [Ht'|Ht'].
    - apply (rw1e_eq_of_comb_terminals p p' e e' B B' Hp Hp' Hcomb Hcomb').
      rewrite <- Ht, <- Ht'. reflexivity.
    - destruct Ht' as [pr' [i' [cc' [Hib' [Hwp' [Hbp' [Hcc' [Hcin' [Hhoport' Ht'f]]]]]]]]].
      exfalso. apply (rw1e_not_freshen_scN1 p e pr' B Hp Hcomb).
      rewrite <- Ht, <- Ht'f. reflexivity.
    - destruct Ht as [pr [i [cc [Hib [Hwp [Hbp [Hcc [Hcin [Hhoport Ht'f]]]]]]]]].
      exfalso. apply (rw1e_not_freshen_scN1 p' e' pr B' Hp' Hcomb').
      rewrite <- Ht', <- Ht'f. reflexivity.
    - exact (comb_terminal_eq_of_scN1_ho p p' e e' t B B' Hp Hp' Hcomb Hcomb' Ht Ht').
  Qed.

  (* Mirror of [scN2_res_comb_ho_strong] for [sc_N1]/[r2]: a
     resolution in [sc_N1] is either the [rw1e]-rewiring of a comb
     terminal or a hand-off freshening at an [r2]-bound comb
     terminal. The fresh branches of
     [comb_resolve_exists_of_scN1_resolve] are vacuous
     ([wire_bound_pos_has_partner]). *)
  Local Lemma scN1_res_comb_ho_strong (p t : port_ref) (n : nat)
    (Hp : is_wire_bound_pos A Ar c d r2 p = true)
    (Hres : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 n p = Some t) :
    exists B e, comb_resolve B p = Some e /\
      (t = rw1e e \/
       exists pr i cc, is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = true /\
                   wire_partner_of A Ar c d r2 e = None /\
                   bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e = Some i /\
                   conn_of_bound A (ru_conn r2) i = Some cc /\
                   In cc (ru_conn r2) /\ handoff_port A cc = Some pr /\
                   t = freshen_pr A sc_N1 pr).
  Proof.
    assert (Hfab : fst p = c \/ fst p = d).
    { exact (r2bound_cd_port p (wire_bound_implies_bound A Ar c d r2 p Hp)). }
    assert (Hage_p : has_agent A N (fst p)).
    { destruct Hfab as [Hq|Hq]; rewrite Hq. { exact Hc. } { exact Hd. } }
    assert (Hpa_p : fst p <> a).
    { destruct Hfab as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 Hdisj) | apply not_eq_sym; exact (proj1 (proj2 Hdisj))]. }
    assert (Hpb_p : fst p <> b).
    { destruct Hfab as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 (proj2 (proj2 Hdisj))) | apply not_eq_sym; exact (proj2 (proj2 (proj2 Hdisj)))]. }
    destruct (comb_resolve_exists_of_scN1_resolve n p t Hage_p Hpa_p Hpb_p Hres) as
      [[B [e Hcomb]] | [[pr [B [pre [bl [g [i [cc [Hwalk [Hfe [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]]]]]]]]] | [pr [B [pre [bl [g [i [cc [Hwalk [Hfe [Hwb [Hwp [Hbp [Hcc [Hcin [Hho Ht]]]]]]]]]]]]]]]]].
    - exists B, e. split. { exact Hcomb. }
      destruct (comb_filter_r2_term B p e Hcomb) as [Hnil|Hex1].
      + exfalso. destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
        destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h [tl [Hfilt _]]].
        rewrite Hfilt in Hnil. discriminate Hnil.
      + destruct Hex1 as [h [tl [last [Hfilt [Htc1 [Hlast1 [Hstep1 Hfe1]]]]]]].
        assert (Hh_p : h = p).
        { destruct B as [|B']. { simpl in Hcomb. discriminate Hcomb. }
          destruct (filter_comb_walk_head_is_start_r2 (S B') p Hp (comb_walk_S_nonnil B' p)) as [h0 [tl0 [Hfilt0 Hh0]]].
          rewrite Hfilt0 in Hfilt. injection Hfilt as Hh _. rewrite Hh0 in Hh. symmetry. exact Hh. }
        subst h.
        destruct (resolve_ho_gives_t_chain A Ar sc_N1 c d r2 Hc2 n p t Hres) as [tl2 [bterm [Htc2 [Hlast2 Hfe_or]]]].
        destruct Hfe_or as [[Hfe2 Hnb2]|[fh [i [cc [ph Hbody]]]]].
        * assert (Hstep2 : t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bterm = None).
          { unfold t_step. rewrite Hfe2. rewrite Hnb2. reflexivity. }
          assert (Hlast_eq : last = bterm).
          { exact (t_chain_terminal_unique A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p (p :: tl) (p :: tl2) last bterm Htc1 Htc2 Hlast1 Hstep1 Hlast2 Hstep2). }
          rewrite Hlast_eq in Hfe1. rewrite Hfe1 in Hfe2. injection Hfe2 as Ht. left. symmetry. exact Ht.
        * destruct Hbody as [Hfe_fh [Hib_fh [Hwp_fh [Hbp_fh [Hcc_fh [Hcin_fh [Hho_fh Ht_fh]]]]]]].
          assert (Hstep2 : t_step A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) bterm = None).
          { unfold t_step. rewrite Hfe_fh. rewrite Hib_fh. rewrite Hwp_fh. reflexivity. }
          assert (Hlast_eq : last = bterm).
          { exact (t_chain_terminal_unique A Ar sc_N1 c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) p (p :: tl) (p :: tl2) last bterm Htc1 Htc2 Hlast1 Hstep1 Hlast2 Hstep2). }
          rewrite Hlast_eq in Hfe1.
          assert (Hfh_rw : fh = rw1e e).
          { rewrite Hfe_fh in Hfe1. injection Hfe1 as Heq. exact Heq. }
          assert (Hib_rw : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d (rw1e e) = true).
          { rewrite <- Hfh_rw. exact Hib_fh. }
          assert (He_rw : e = rw1e e). { exact (rw1e_r2bound_fixed e Hib_rw). }
          assert (Hfh_e : fh = e). { rewrite Hfh_rw. symmetry. exact He_rw. }
          subst fh.
          rewrite <- He_rw in Hib_fh, Hwp_fh, Hbp_fh.
          right. exists ph, i, cc.
          split. { exact Hib_fh. } split. { exact Hwp_fh. }
          split. { exact Hbp_fh. } split. { exact Hcc_fh. }
          split. { exact Hcin_fh. } split. { exact Hho_fh. } { exact Ht_fh. }
    - exfalso. pose proof (wire_bound_pos_has_partner A Ar c d r2 g Hwb) as Hhas.
      rewrite Hwp in Hhas. exact (Hhas eq_refl).
    - exfalso. pose proof (wire_bound_pos_has_partner A Ar a b r1 g Hwb) as Hhas.
      rewrite Hwp in Hhas. exact (Hhas eq_refl).
  Qed.

  Local Lemma r1jump_walk_invariant (p q e : port_ref) (B n : nat) :
    comb_resolve B p = Some e ->
    resolve_wire_endpoint_ho A Ar N c d r2 n p = Some q ->
    (exists x, In x (comb_walk B p) /\ comb_jump_is_r1 x = true) <->
    (exists x, In x (comb_walk n p) /\ comb_jump_is_r1 x = true).
  Proof.
    revert p q e n. induction B as [|B' IH]; intros p q e n Hcomb Hres.
    - simpl in Hcomb. discriminate Hcomb.
    - destruct n as [|n'].
      + simpl in Hres. discriminate Hres.
      + destruct (far_endpoint A N p) as [e0|] eqn:Hfe.
        * simpl in Hcomb. rewrite Hfe in Hcomb.
          destruct (is_wire_bound_pos A Ar a b r1 e0) eqn:Hb1.
          -- destruct (wire_partner_of A Ar a b r1 e0) as [e'|] eqn:Hwp.
             ++ assert (Hnb2 : is_wire_bound_pos A Ar c d r2 e0 = false).
                { destruct (is_wire_bound_pos A Ar c d r2 e0) eqn:Hb; [|reflexivity].
                  exfalso.
                  pose proof (wire_bound_implies_bound A Ar c d r2 e0 Hb) as Hbd.
                  pose proof (r2bound_cd_port e0 Hbd) as Hcd.
                  pose proof (is_wire_bound_pos_ab e0 Hb1) as Hab.
                  destruct Hcd as [Hc|Hd]; destruct Hab as [Ha|Hbb];
                    destruct Hdisj as [Hac [Had [Hbc Hbd2]]]; congruence. }
                assert (Hjp : comb_jump_is_r1 p = true).
                { unfold comb_jump_is_r1. rewrite Hfe, Hnb2, Hb1. reflexivity. }
                assert (Hnext : comb_next p = Some e').
                { unfold comb_next. rewrite Hfe, Hb1, Hwp. reflexivity. }
                rewrite (comb_walk_step_Some B' p e' Hnext).
                rewrite (comb_walk_step_Some n' p e' Hnext).
                split; intros [x [Hx Hxj]]; exists p; split;
                  [left; reflexivity | exact Hjp | left; reflexivity | exact Hjp].
             ++ discriminate Hcomb.
          -- destruct (is_wire_bound_pos A Ar c d r2 e0) eqn:Hb2.
             ++ destruct (wire_partner_of A Ar c d r2 e0) as [e'|] eqn:Hwp2.
                ** assert (Hres' : resolve_wire_endpoint_ho A Ar N c d r2 n' e' = Some q).
                   { simpl in Hres. rewrite Hfe in Hres.
                     assert (Hbd : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d e0 = true).
                     { exact (wire_bound_implies_bound A Ar c d r2 e0 Hb2). }
                     rewrite Hbd, Hwp2 in Hres. exact Hres. }
                   assert (Hnext : comb_next p = Some e').
                   { unfold comb_next. rewrite Hfe, Hb1, Hb2, Hwp2. reflexivity. }
                   rewrite (comb_walk_step_Some B' p e' Hnext).
                   rewrite (comb_walk_step_Some n' p e' Hnext).
                   assert (Hjp : comb_jump_is_r1 p = false).
                   { unfold comb_jump_is_r1. rewrite Hfe, Hb2. simpl. reflexivity. }
                   pose proof (IH e' q e n' Hcomb Hres') as IHiff.
                   split.
                   --- intros [x [Hx Hxj]]. destruct Hx as [Hpx|Hx]; [subst x; rewrite Hjp in Hxj; discriminate Hxj|].
                       destruct (proj1 IHiff (ex_intro _ x (conj Hx Hxj))) as [x' [Hx' Hxj']].
                       exists x'. split. { right. exact Hx'. } { exact Hxj'. }
                   --- intros [x [Hx Hxj]]. destruct Hx as [Hpx|Hx]; [subst x; rewrite Hjp in Hxj; discriminate Hxj|].
                       destruct (proj2 IHiff (ex_intro _ x (conj Hx Hxj))) as [x' [Hx' Hxj']].
                       exists x'. split. { right. exact Hx'. } { exact Hxj'. }
                ** discriminate Hcomb.
             ++ assert (Hnext : comb_next p = None).
                { unfold comb_next. rewrite Hfe, Hb1, Hb2. reflexivity. }
                rewrite (comb_walk_step_None B' p Hnext).
                rewrite (comb_walk_step_None n' p Hnext).
                assert (Hjp : comb_jump_is_r1 p = false).
                { unfold comb_jump_is_r1. rewrite Hfe, Hb1, Hb2. reflexivity. }
                split; intros [x [Hx Hxj]]; destruct Hx as [Hpx|Hx];
                  [subst x; rewrite Hjp in Hxj; discriminate Hxj | destruct Hx
                  | subst x; rewrite Hjp in Hxj; discriminate Hxj | destruct Hx].
        * simpl in Hcomb. rewrite Hfe in Hcomb. discriminate Hcomb.
  Qed.

  (* [link_incident_wire_bound] of a [mk_link] is the disjunction of
     the two endpoint predicates, independent of the chosen order. *)
  Local Lemma link_incident_wire_bound_mk_link (a1 a2 : nat) (r : Rule A) (x y : port_ref) :
    link_incident_wire_bound A Ar a1 a2 r (mk_link x y) =
    (is_wire_bound_pos A Ar a1 a2 r x || is_wire_bound_pos A Ar a1 a2 r y).
  Proof.
    unfold link_incident_wire_bound, mk_link.
    destruct (PortRefOrder.leb x y); simpl; [reflexivity | apply orb_comm].
  Qed.

  (* Boolean disjunction equality from a disjunction-level iff. *)
  Local Lemma orb_eq_of_disj_iff (x y x' y' : bool) :
    (x = true \/ y = true) <-> (x' = true \/ y' = true) ->
    x || y = x' || y'.
  Proof.
    destruct x, y, x', y'; simpl; intros H; try reflexivity.
    - exfalso. destruct (proj1 H (or_introl eq_refl)) as [?|?]; discriminate.
    - exfalso. destruct (proj1 H (or_introl eq_refl)) as [?|?]; discriminate.
    - exfalso. destruct (proj1 H (or_intror eq_refl)) as [?|?]; discriminate.
    - exfalso. destruct (proj2 H (or_introl eq_refl)) as [?|?]; discriminate.
    - exfalso. destruct (proj2 H (or_introl eq_refl)) as [?|?]; discriminate.
    - exfalso. destruct (proj2 H (or_intror eq_refl)) as [?|?]; discriminate.
  Qed.

  (* Crossing equality for a shared [sc_N2] wire link: two
     connections of [r1] whose [sc_N2] materialized links coincide
     have the same crossing status. The [N] endpoints are related to
     the [sc_N2] endpoints through common comb terminals (terminal
     coincidence), and crossing is an [r2]-jump property of the comb
     walks ([crossing_ep_iff_walk_r2] + [r2jump_walk_invariant]),
     whose disjunction is shared by the two pairs
     ([comb_terminal_pair_has_r2_unique]). *)
  Local Lemma is_crossing_r1_conn_eq_of_wire_link_scN2 (cc cc' : connection A) (l : port_ref * port_ref)
    (Hcc : In cc (ru_conn r1)) (Hcc' : In cc' (ru_conn r1))
    (Hl : wire_link A Ar sc_N2 a b r1 cc = Some l)
    (Hl' : wire_link A Ar sc_N2 a b r1 cc' = Some l) :
    is_crossing_r1_conn cc = is_crossing_r1_conn cc'.
  Proof.
    destruct (wire_link_Some_char A Ar sc_N2 a b r1 cc l Hl) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hlmk]]]]]]].
    destruct (wire_link_Some_char A Ar sc_N2 a b r1 cc' l Hl') as [i' [j' [qi' [qj' [Hwp' [Hres_i' [Hres_j' Hlmk']]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hi'_lt : i' < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc' Hcc' i' (proj1 (wire_positions_contains A cc' i' j' Hwp'))). }
    assert (Hj'_lt : j' < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
    { exact (conn_pos_in_range A Ar (ru_lhs r1) (ru_rhs r1) (ru_conn r1) Hc1 cc' Hcc' j' (proj2 (wire_positions_contains A cc' i' j' Hwp'))). }
    assert (Hwp_i : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)).
    { exact (wire_partner_of_bound_pos A Ar a b r1 (proj1 Hap_ab) Hc1 cc Hcc i j Hwp Hi_lt). }
    assert (Hwp_j : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)).
    { exact (wire_partner_sym A Ar a b r1 (proj1 Hap_ab) Hc1 _ _ Hwp_i). }
    assert (Hwp_i' : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i')
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j')).
    { exact (wire_partner_of_bound_pos A Ar a b r1 (proj1 Hap_ab) Hc1 cc' Hcc' i' j' Hwp' Hi'_lt). }
    assert (Hwp_j' : wire_partner_of A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j')
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i')).
    { exact (wire_partner_sym A Ar a b r1 (proj1 Hap_ab) Hc1 _ _ Hwp_i'). }
    assert (Hwb_i : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_i). }
    assert (Hwb_j : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_j). }
    assert (Hwb_i' : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_i'). }
    assert (Hwb_j' : is_wire_bound_pos A Ar a b r1 (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') = true).
    { exact (wire_partner_Some_is_wire_bound A Ar a b r1 _ _ Hwp_j'). }
    (* [N] resolutions at the same fuel. *)
    assert (Hfab_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = a \/
                     fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) = b).
    { exact (r1bound_ab_port _ (wire_bound_implies_bound A Ar a b r1 _ Hwb_i)). }
    assert (Hage_i : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i))).
    { destruct Hfab_i as [Hq|Hq]; rewrite Hq; [exact Ha|exact Hb]. }
    assert (Hnc_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) <> c).
    { destruct Hfab_i as [Hq|Hq]; rewrite Hq; [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
    assert (Hnd_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) <> d).
    { destruct Hfab_i as [Hq|Hq]; rewrite Hq; [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
    assert (Hfab_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = a \/
                     fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) = b).
    { exact (r1bound_ab_port _ (wire_bound_implies_bound A Ar a b r1 _ Hwb_j)). }
    assert (Hage_j : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j))).
    { destruct Hfab_j as [Hq|Hq]; rewrite Hq; [exact Ha|exact Hb]. }
    assert (Hnc_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) <> c).
    { destruct Hfab_j as [Hq|Hq]; rewrite Hq; [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
    assert (Hnd_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) <> d).
    { destruct Hfab_j as [Hq|Hq]; rewrite Hq; [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
    assert (Hfab_i' : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') = a \/
                      fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') = b).
    { exact (r1bound_ab_port _ (wire_bound_implies_bound A Ar a b r1 _ Hwb_i')). }
    assert (Hage_i' : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i'))).
    { destruct Hfab_i' as [Hq|Hq]; rewrite Hq; [exact Ha|exact Hb]. }
    assert (Hnc_i' : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') <> c).
    { destruct Hfab_i' as [Hq|Hq]; rewrite Hq; [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
    assert (Hnd_i' : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') <> d).
    { destruct Hfab_i' as [Hq|Hq]; rewrite Hq; [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
    assert (Hfab_j' : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') = a \/
                      fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') = b).
    { exact (r1bound_ab_port _ (wire_bound_implies_bound A Ar a b r1 _ Hwb_j')). }
    assert (Hage_j' : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j'))).
    { destruct Hfab_j' as [Hq|Hq]; rewrite Hq; [exact Ha|exact Hb]. }
    assert (Hnc_j' : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') <> c).
    { destruct Hfab_j' as [Hq|Hq]; rewrite Hq; [exact (proj1 Hdisj) | exact (proj1 (proj2 (proj2 Hdisj)))]. }
    assert (Hnd_j' : fst (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') <> d).
    { destruct Hfab_j' as [Hq|Hq]; rewrite Hq; [exact (proj1 (proj2 Hdisj)) | exact (proj2 (proj2 (proj2 Hdisj)))]. }
    destruct (resolve_N_Some_of_scN2_Some_ho (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) qi Hage_i Hnc_i Hnd_i Hres_i)
      as [qiN HresN_i].
    destruct (resolve_N_Some_of_scN2_Some_ho (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) qj Hage_j Hnc_j Hnd_j Hres_j)
      as [qjN HresN_j].
    destruct (resolve_N_Some_of_scN2_Some_ho (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') qi' Hage_i' Hnc_i' Hnd_i' Hres_i')
      as [qi'N HresN_i'].
    destruct (resolve_N_Some_of_scN2_Some_ho (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') qj' Hage_j' Hnc_j' Hnd_j' Hres_j')
      as [qj'N HresN_j'].
    assert (HwlN : wire_link A Ar N a b r1 cc = Some (mk_link qiN qjN)).
    { unfold wire_link. rewrite Hwp. simpl. rewrite HresN_i, HresN_j. reflexivity. }
    assert (HwlN' : wire_link A Ar N a b r1 cc' = Some (mk_link qi'N qj'N)).
    { unfold wire_link. rewrite Hwp'. simpl. rewrite HresN_i', HresN_j'. reflexivity. }
    (* Comb terminals from the [sc_N2] resolutions. *)
    destruct (scN2_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) qi
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hwb_i Hres_i) as [Bi [ei [Hcomb_i Hcase_i]]].
    destruct (scN2_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) qj
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hwb_j Hres_j) as [Bj [ej [Hcomb_j Hcase_j]]].
    destruct (scN2_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') qi'
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hwb_i' Hres_i') as [Bi' [ei' [Hcomb_i' Hcase_i']]].
    destruct (scN2_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') qj'
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hwb_j' Hres_j') as [Bj' [ej' [Hcomb_j' Hcase_j']]].
    (* Per-endpoint: [r2]-boundness of the [N] endpoint is an [r2]-jump
       property of the comb walk at the comb fuel. *)
    assert (Hij_i : (is_wire_bound_pos A Ar c d r2 qiN = true) <->
                    (exists x, In x (comb_walk Bi (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)) /\ comb_jump_is_r2 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r2 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) qiN HresN_i)).
      symmetry. exact (r2jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i) qiN ei Bi
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hcomb_i HresN_i). }
    assert (Hij_j : (is_wire_bound_pos A Ar c d r2 qjN = true) <->
                    (exists x, In x (comb_walk Bj (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)) /\ comb_jump_is_r2 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r2 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) qjN HresN_j)).
      symmetry. exact (r2jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j) qjN ej Bj
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hcomb_j HresN_j). }
    assert (Hij_i' : (is_wire_bound_pos A Ar c d r2 qi'N = true) <->
                    (exists x, In x (comb_walk Bi' (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i')) /\ comb_jump_is_r2 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r2 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') qi'N HresN_i')).
      symmetry. exact (r2jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i') qi'N ei' Bi'
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hcomb_i' HresN_i'). }
    assert (Hij_j' : (is_wire_bound_pos A Ar c d r2 qj'N = true) <->
                    (exists x, In x (comb_walk Bj' (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j')) /\ comb_jump_is_r2 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r2 (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)))
                (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') qj'N HresN_j')).
      symmetry. exact (r2jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j') qj'N ej' Bj'
                (Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))) Hcomb_j' HresN_j'). }
    (* Crossing is the [r2]-incident disjunction of the [N] link. *)
    assert (Hcr : is_crossing_r1_conn cc = (is_wire_bound_pos A Ar c d r2 qiN || is_wire_bound_pos A Ar c d r2 qjN)).
    { unfold is_crossing_r1_conn. rewrite HwlN.
      rewrite (wire_link_N_not_main_main_cd cc (mk_link qiN qjN) Hcc HwlN). simpl.
      exact (link_incident_wire_bound_mk_link c d r2 qiN qjN). }
    assert (Hcr' : is_crossing_r1_conn cc' = (is_wire_bound_pos A Ar c d r2 qi'N || is_wire_bound_pos A Ar c d r2 qj'N)).
    { unfold is_crossing_r1_conn. rewrite HwlN'.
      rewrite (wire_link_N_not_main_main_cd cc' (mk_link qi'N qj'N) Hcc' HwlN'). simpl.
      exact (link_incident_wire_bound_mk_link c d r2 qi'N qj'N). }
    assert (Hmk : mk_link qi qj = mk_link qi' qj').
    { rewrite <- Hlmk, <- Hlmk'. reflexivity. }
    rewrite Hcr, Hcr'.
    destruct (mk_link_eq_cases qi qj qi' qj' Hmk) as [[Heq_i Heq_j]|[Heq_i Heq_j]].
    - (* Straight pairing. *)
      rewrite <- Heq_i in Hcase_i'. rewrite <- Heq_j in Hcase_j'.
      assert (Hei : ei = ei').
      { exact (comb_terminal_eq_of_scN2_endpoint _ _ ei ei' qi Bi Bi' Hwb_i Hwb_i' Hcomb_i Hcomb_i' Hcase_i Hcase_i'). }
      assert (Hej : ej = ej').
      { exact (comb_terminal_eq_of_scN2_endpoint _ _ ej ej' qj Bj Bj' Hwb_j Hwb_j' Hcomb_j Hcomb_j' Hcase_j Hcase_j'). }
      rewrite <- Hei in Hcomb_i'. rewrite <- Hej in Hcomb_j'.
      pose proof (comb_terminal_pair_has_r2_unique
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i')
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j')
                    ei ej Bi Bj Bi' Bj' Hwb_i Hwb_j Hwp_i Hwb_i' Hwb_j' Hwp_i'
                    Hcomb_i Hcomb_j Hcomb_i' Hcomb_j') as Hpair.
      apply (orb_eq_of_disj_iff (is_wire_bound_pos A Ar c d r2 qiN) (is_wire_bound_pos A Ar c d r2 qjN)
              (is_wire_bound_pos A Ar c d r2 qi'N) (is_wire_bound_pos A Ar c d r2 qj'N)).
      rewrite Hij_i, Hij_j, Hij_i', Hij_j'. exact Hpair.
    - (* Swapped pairing. *)
      rewrite <- Heq_i in Hcase_j'. rewrite <- Heq_j in Hcase_i'.
      assert (Hei : ei = ej').
      { exact (comb_terminal_eq_of_scN2_endpoint _ _ ei ej' qi Bi Bj' Hwb_i Hwb_j' Hcomb_i Hcomb_j' Hcase_i Hcase_j'). }
      assert (Hej : ej = ei').
      { exact (comb_terminal_eq_of_scN2_endpoint _ _ ej ei' qj Bj Bi' Hwb_j Hwb_i' Hcomb_j Hcomb_i' Hcase_j Hcase_i'). }
      rewrite <- Hei in Hcomb_j'. rewrite <- Hej in Hcomb_i'.
      pose proof (comb_terminal_pair_has_r2_unique
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i)
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j)
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b j')
                    (bound_port_of_pos (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b i')
                    ei ej Bi Bj Bj' Bi' Hwb_i Hwb_j Hwp_i Hwb_j' Hwb_i' Hwp_j'
                    Hcomb_i Hcomb_j Hcomb_j' Hcomb_i') as Hpair.
      apply (orb_eq_of_disj_iff (is_wire_bound_pos A Ar c d r2 qiN) (is_wire_bound_pos A Ar c d r2 qjN)
              (is_wire_bound_pos A Ar c d r2 qi'N) (is_wire_bound_pos A Ar c d r2 qj'N)).
      rewrite Hij_i, Hij_j, Hij_i', Hij_j'.
      exact (iff_trans Hpair (or_comm _ _)).
  Qed.

  (* Membership in the raw non-crossing part of [wl1p]. *)
  Local Lemma in_wl1p_raw_nc_iff (l : port_ref * port_ref) :
    In l wl1p_raw_nc <->
    exists cc : connection A, In cc (ru_conn r1) /\
      is_crossing_r1_conn cc = false /\ wire_link A Ar sc_N2 a b r1 cc = Some l.
  Proof.
    unfold wl1p_raw_nc. rewrite in_flat_map. split.
    - intros [cc [Hcc Hinc]].
      destruct (is_crossing_r1_conn cc) eqn:Hcr; simpl in Hinc.
      + destruct Hinc.
      + destruct (wire_link A Ar sc_N2 a b r1 cc) as [l0|] eqn:Hwl; simpl in Hinc.
        * destruct Hinc as [H|H]; [|destruct H].
          exists cc. repeat split; try assumption. rewrite <- H. exact Hwl.
        * destruct Hinc.
    - intros [cc [Hcc [Hcr Hwl]]]. exists cc. split. { exact Hcc. }
      rewrite Hcr, Hwl. simpl. left. reflexivity.
  Qed.

  (* Membership in the raw crossing part of [wl1p]. *)
  Local Lemma in_wl1p_raw_x_iff (l : port_ref * port_ref) :
    In l wl1p_raw_x <->
    exists cc : connection A, In cc (ru_conn r1) /\
      is_crossing_r1_conn cc = true /\ wire_link A Ar sc_N2 a b r1 cc = Some l.
  Proof.
    unfold wl1p_raw_x. rewrite in_flat_map. split.
    - intros [cc [Hcc Hinc]].
      destruct (is_crossing_r1_conn cc) eqn:Hcr; simpl in Hinc.
      + destruct (wire_link A Ar sc_N2 a b r1 cc) as [l0|] eqn:Hwl; simpl in Hinc.
        * destruct Hinc as [H|H]; [|destruct H].
          exists cc. repeat split; try assumption. rewrite <- H. exact Hwl.
        * destruct Hinc.
      + destruct Hinc.
    - intros [cc [Hcc [Hcr Hwl]]]. exists cc. split. { exact Hcc. }
      rewrite Hcr, Hwl. simpl. left. reflexivity.
  Qed.

  (* The non-crossing and crossing raw parts of [wl1p] are disjoint:
     a link in both would give two connections of [r1] with the same
     [sc_N2] link but opposite crossing status. *)
  Local Lemma wl1p_raw_disjoint (l : port_ref * port_ref) :
    In l wl1p_raw_nc -> ~ In l wl1p_raw_x.
  Proof.
    intros Hnc Hx.
    destruct (proj1 (in_wl1p_raw_nc_iff l) Hnc) as [cc [Hcc [Hcr Hwl]]].
    destruct (proj1 (in_wl1p_raw_x_iff l) Hx) as [cc' [Hcc' [Hcr' Hwl']]].
    pose proof (is_crossing_r1_conn_eq_of_wire_link_scN2 cc cc' l Hcc Hcc' Hwl Hwl') as Heq.
    rewrite Hcr, Hcr' in Heq. discriminate Heq.
  Qed.

  (* Partition of [wl1p] into its non-crossing and crossing parts
     (up to permutation): split the raw [flat_map] by the crossing
     predicate, then deduplicate the disjoint parts separately. *)
  Local Lemma wl1p_partition :
    Permutation (wl1p_nc ++ wl1p_x) wl1p.
  Proof.
    unfold wl1p_nc, wl1p_x, wl1p, wire_links.
    eapply Permutation_trans.
    - exact (remove_dup_links_app_disjoint _ _ (fun l Hl Hxl => (wl1p_raw_disjoint l Hl Hxl))).
    - apply remove_dup_links_permutation.
      unfold wl1p_raw_nc, wl1p_raw_x.
      exact (wl_partition_raw is_crossing_r1_conn (fun cc : connection A => wire_link A Ar sc_N2 a b r1 cc) (ru_conn r1)).
  Qed.

  (* Mirror of [is_crossing_r1_conn_eq_of_wire_link_scN2] for [r2] and
     [sc_N1]: two [ru_conn r2] connections with the same [sc_N1] wire
     link have the same crossing status. *)
  Local Lemma is_crossing_r2_conn_eq_of_wire_link_scN1 (cc cc' : connection A) (l : port_ref * port_ref)
    (Hcc : In cc (ru_conn r2)) (Hcc' : In cc' (ru_conn r2))
    (Hl : wire_link A Ar sc_N1 c d r2 cc = Some l)
    (Hl' : wire_link A Ar sc_N1 c d r2 cc' = Some l) :
    is_crossing_r2_conn cc = is_crossing_r2_conn cc'.
  Proof.
    destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc l Hl) as [i [j [qi [qj [Hwp [Hres_i [Hres_j Hlmk]]]]]]].
    destruct (wire_link_Some_char A Ar sc_N1 c d r2 cc' l Hl') as [i' [j' [qi' [qj' [Hwp' [Hres_i' [Hres_j' Hlmk']]]]]]].
    assert (Hi_lt : i < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc i (proj1 (wire_positions_contains A cc i j Hwp))). }
    assert (Hj_lt : j < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc Hcc j (proj2 (wire_positions_contains A cc i j Hwp))). }
    assert (Hi'_lt : i' < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc' Hcc' i' (proj1 (wire_positions_contains A cc' i' j' Hwp'))). }
    assert (Hj'_lt : j' < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
    { exact (conn_pos_in_range A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2) Hc2 cc' Hcc' j' (proj2 (wire_positions_contains A cc' i' j' Hwp'))). }
    assert (Hwp_i : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)).
    { exact (wire_partner_of_bound_pos A Ar c d r2 (proj1 Hap_cd) Hc2 cc Hcc i j Hwp Hi_lt). }
    assert (Hwp_j : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)).
    { exact (wire_partner_sym A Ar c d r2 (proj1 Hap_cd) Hc2 _ _ Hwp_i). }
    assert (Hwp_i' : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i')
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j')).
    { exact (wire_partner_of_bound_pos A Ar c d r2 (proj1 Hap_cd) Hc2 cc' Hcc' i' j' Hwp' Hi'_lt). }
    assert (Hwp_j' : wire_partner_of A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j')
                    = Some (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i')).
    { exact (wire_partner_sym A Ar c d r2 (proj1 Hap_cd) Hc2 _ _ Hwp_i'). }
    assert (Hwb_i : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_i). }
    assert (Hwb_j : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_j). }
    assert (Hwb_i' : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_i'). }
    assert (Hwb_j' : is_wire_bound_pos A Ar c d r2 (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') = true).
    { exact (wire_partner_Some_is_wire_bound A Ar c d r2 _ _ Hwp_j'). }
    (* [N] resolutions at the same fuel. *)
    assert (Hfab_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = c \/
                     fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) = d).
    { exact (r2bound_cd_port _ (wire_bound_implies_bound A Ar c d r2 _ Hwb_i)). }
    assert (Hage_i : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i))).
    { destruct Hfab_i as [Hq|Hq]; rewrite Hq; [exact Hc|exact Hd]. }
    assert (Hna_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> a).
    { destruct Hfab_i as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 Hdisj) | apply not_eq_sym; exact (proj1 (proj2 Hdisj))]. }
    assert (Hnb_i : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) <> b).
    { destruct Hfab_i as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 (proj2 (proj2 Hdisj))) | apply not_eq_sym; exact (proj2 (proj2 (proj2 Hdisj)))]. }
    assert (Hfab_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = c \/
                     fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) = d).
    { exact (r2bound_cd_port _ (wire_bound_implies_bound A Ar c d r2 _ Hwb_j)). }
    assert (Hage_j : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j))).
    { destruct Hfab_j as [Hq|Hq]; rewrite Hq; [exact Hc|exact Hd]. }
    assert (Hna_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) <> a).
    { destruct Hfab_j as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 Hdisj) | apply not_eq_sym; exact (proj1 (proj2 Hdisj))]. }
    assert (Hnb_j : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) <> b).
    { destruct Hfab_j as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 (proj2 (proj2 Hdisj))) | apply not_eq_sym; exact (proj2 (proj2 (proj2 Hdisj)))]. }
    assert (Hfab_i' : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') = c \/
                      fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') = d).
    { exact (r2bound_cd_port _ (wire_bound_implies_bound A Ar c d r2 _ Hwb_i')). }
    assert (Hage_i' : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i'))).
    { destruct Hfab_i' as [Hq|Hq]; rewrite Hq; [exact Hc|exact Hd]. }
    assert (Hna_i' : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') <> a).
    { destruct Hfab_i' as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 Hdisj) | apply not_eq_sym; exact (proj1 (proj2 Hdisj))]. }
    assert (Hnb_i' : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') <> b).
    { destruct Hfab_i' as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 (proj2 (proj2 Hdisj))) | apply not_eq_sym; exact (proj2 (proj2 (proj2 Hdisj)))]. }
    assert (Hfab_j' : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') = c \/
                      fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') = d).
    { exact (r2bound_cd_port _ (wire_bound_implies_bound A Ar c d r2 _ Hwb_j')). }
    assert (Hage_j' : has_agent A N (fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j'))).
    { destruct Hfab_j' as [Hq|Hq]; rewrite Hq; [exact Hc|exact Hd]. }
    assert (Hna_j' : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') <> a).
    { destruct Hfab_j' as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 Hdisj) | apply not_eq_sym; exact (proj1 (proj2 Hdisj))]. }
    assert (Hnb_j' : fst (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') <> b).
    { destruct Hfab_j' as [Hq|Hq]; rewrite Hq; [apply not_eq_sym; exact (proj1 (proj2 (proj2 Hdisj))) | apply not_eq_sym; exact (proj2 (proj2 (proj2 Hdisj)))]. }
    destruct (resolve_N_Some_of_scN1_Some_ho (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) qi Hage_i Hna_i Hnb_i Hres_i)
      as [qiN HresN_i].
    destruct (resolve_N_Some_of_scN1_Some_ho (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) qj Hage_j Hna_j Hnb_j Hres_j)
      as [qjN HresN_j].
    destruct (resolve_N_Some_of_scN1_Some_ho (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') qi' Hage_i' Hna_i' Hnb_i' Hres_i')
      as [qi'N HresN_i'].
    destruct (resolve_N_Some_of_scN1_Some_ho (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') qj' Hage_j' Hna_j' Hnb_j' Hres_j')
      as [qj'N HresN_j'].
    assert (HwlN : wire_link A Ar N c d r2 cc = Some (mk_link qiN qjN)).
    { unfold wire_link. rewrite Hwp. simpl. rewrite HresN_i, HresN_j. reflexivity. }
    assert (HwlN' : wire_link A Ar N c d r2 cc' = Some (mk_link qi'N qj'N)).
    { unfold wire_link. rewrite Hwp'. simpl. rewrite HresN_i', HresN_j'. reflexivity. }
    (* Comb terminals from the [sc_N1] resolutions. *)
    destruct (scN1_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) qi
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hwb_i Hres_i) as [Bi [ei [Hcomb_i Hcase_i]]].
    destruct (scN1_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) qj
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hwb_j Hres_j) as [Bj [ej [Hcomb_j Hcase_j]]].
    destruct (scN1_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') qi'
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hwb_i' Hres_i') as [Bi' [ei' [Hcomb_i' Hcase_i']]].
    destruct (scN1_res_comb_ho_strong (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') qj'
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hwb_j' Hres_j') as [Bj' [ej' [Hcomb_j' Hcase_j']]].
    (* Per-endpoint: [r1]-boundness of the [N] endpoint is an [r1]-jump
       property of the comb walk at the comb fuel. *)
    assert (Hij_i : (is_wire_bound_pos A Ar a b r1 qiN = true) <->
                    (exists x, In x (comb_walk Bi (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)) /\ comb_jump_is_r1 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r1 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) qiN HresN_i)).
      symmetry. exact (r1jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i) qiN ei Bi
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hcomb_i HresN_i). }
    assert (Hij_j : (is_wire_bound_pos A Ar a b r1 qjN = true) <->
                    (exists x, In x (comb_walk Bj (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)) /\ comb_jump_is_r1 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r1 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) qjN HresN_j)).
      symmetry. exact (r1jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j) qjN ej Bj
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hcomb_j HresN_j). }
    assert (Hij_i' : (is_wire_bound_pos A Ar a b r1 qi'N = true) <->
                    (exists x, In x (comb_walk Bi' (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i')) /\ comb_jump_is_r1 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r1 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') qi'N HresN_i')).
      symmetry. exact (r1jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i') qi'N ei' Bi'
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hcomb_i' HresN_i'). }
    assert (Hij_j' : (is_wire_bound_pos A Ar a b r1 qj'N = true) <->
                    (exists x, In x (comb_walk Bj' (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j')) /\ comb_jump_is_r1 x = true)).
    { apply (iff_trans (crossing_ep_iff_walk_r1 (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)))
                (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') qj'N HresN_j')).
      symmetry. exact (r1jump_walk_invariant (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j') qj'N ej' Bj'
                (Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))) Hcomb_j' HresN_j'). }
    (* Crossing is the [r1]-incident disjunction of the [N] link. *)
    assert (Hcr : is_crossing_r2_conn cc = (is_wire_bound_pos A Ar a b r1 qiN || is_wire_bound_pos A Ar a b r1 qjN)).
    { unfold is_crossing_r2_conn. rewrite HwlN.
      rewrite (wire_link_N_not_main_main_ab cc (mk_link qiN qjN) Hcc HwlN). simpl.
      exact (link_incident_wire_bound_mk_link a b r1 qiN qjN). }
    assert (Hcr' : is_crossing_r2_conn cc' = (is_wire_bound_pos A Ar a b r1 qi'N || is_wire_bound_pos A Ar a b r1 qj'N)).
    { unfold is_crossing_r2_conn. rewrite HwlN'.
      rewrite (wire_link_N_not_main_main_ab cc' (mk_link qi'N qj'N) Hcc' HwlN'). simpl.
      exact (link_incident_wire_bound_mk_link a b r1 qi'N qj'N). }
    assert (Hmk : mk_link qi qj = mk_link qi' qj').
    { rewrite <- Hlmk, <- Hlmk'. reflexivity. }
    rewrite Hcr, Hcr'.
    destruct (mk_link_eq_cases qi qj qi' qj' Hmk) as [[Heq_i Heq_j]|[Heq_i Heq_j]].
    - (* Straight pairing. *)
      rewrite <- Heq_i in Hcase_i'. rewrite <- Heq_j in Hcase_j'.
      assert (Hei : ei = ei').
      { exact (comb_terminal_eq_of_scN1_endpoint _ _ ei ei' qi Bi Bi' Hwb_i Hwb_i' Hcomb_i Hcomb_i' Hcase_i Hcase_i'). }
      assert (Hej : ej = ej').
      { exact (comb_terminal_eq_of_scN1_endpoint _ _ ej ej' qj Bj Bj' Hwb_j Hwb_j' Hcomb_j Hcomb_j' Hcase_j Hcase_j'). }
      rewrite <- Hei in Hcomb_i'. rewrite <- Hej in Hcomb_j'.
      pose proof (comb_terminal_pair_has_r1_unique
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i')
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j')
                    ei ej Bi Bj Bi' Bj' Hwb_i Hwb_j Hwp_i Hwb_i' Hwb_j' Hwp_i'
                    Hcomb_i Hcomb_j Hcomb_i' Hcomb_j') as Hpair.
      apply (orb_eq_of_disj_iff (is_wire_bound_pos A Ar a b r1 qiN) (is_wire_bound_pos A Ar a b r1 qjN)
              (is_wire_bound_pos A Ar a b r1 qi'N) (is_wire_bound_pos A Ar a b r1 qj'N)).
      rewrite Hij_i, Hij_j, Hij_i', Hij_j'. exact Hpair.
    - (* Swapped pairing. *)
      rewrite <- Heq_i in Hcase_j'. rewrite <- Heq_j in Hcase_i'.
      assert (Hei : ei = ej').
      { exact (comb_terminal_eq_of_scN1_endpoint _ _ ei ej' qi Bi Bj' Hwb_i Hwb_j' Hcomb_i Hcomb_j' Hcase_i Hcase_j'). }
      assert (Hej : ej = ei').
      { exact (comb_terminal_eq_of_scN1_endpoint _ _ ej ei' qj Bj Bi' Hwb_j Hwb_i' Hcomb_j Hcomb_i' Hcase_j Hcase_i'). }
      rewrite <- Hei in Hcomb_j'. rewrite <- Hej in Hcomb_i'.
      pose proof (comb_terminal_pair_has_r1_unique
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i)
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j)
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d j')
                    (bound_port_of_pos (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d i')
                    ei ej Bi Bj Bj' Bi' Hwb_i Hwb_j Hwp_i Hwb_j' Hwb_i' Hwp_j'
                    Hcomb_i Hcomb_j Hcomb_j' Hcomb_i') as Hpair.
      apply (orb_eq_of_disj_iff (is_wire_bound_pos A Ar a b r1 qiN) (is_wire_bound_pos A Ar a b r1 qjN)
              (is_wire_bound_pos A Ar a b r1 qi'N) (is_wire_bound_pos A Ar a b r1 qj'N)).
      rewrite Hij_i, Hij_j, Hij_i', Hij_j'.
      exact (iff_trans Hpair (or_comm _ _)).
  Qed.

  (* Membership in the raw non-crossing part of [wl2p]. *)
  Local Lemma in_wl2p_raw_nc_iff (l : port_ref * port_ref) :
    In l wl2p_raw_nc <->
    exists cc : connection A, In cc (ru_conn r2) /\
      is_crossing_r2_conn cc = false /\ wire_link A Ar sc_N1 c d r2 cc = Some l.
  Proof.
    unfold wl2p_raw_nc. rewrite in_flat_map. split.
    - intros [cc [Hcc Hinc]].
      destruct (is_crossing_r2_conn cc) eqn:Hcr; simpl in Hinc.
      + destruct Hinc.
      + destruct (wire_link A Ar sc_N1 c d r2 cc) as [l0|] eqn:Hwl; simpl in Hinc.
        * destruct Hinc as [H|H]; [|destruct H].
          exists cc. repeat split; try assumption. rewrite <- H. exact Hwl.
        * destruct Hinc.
    - intros [cc [Hcc [Hcr Hwl]]]. exists cc. split. { exact Hcc. }
      rewrite Hcr, Hwl. simpl. left. reflexivity.
  Qed.

  (* Membership in the raw crossing part of [wl2p]. *)
  Local Lemma in_wl2p_raw_x_iff (l : port_ref * port_ref) :
    In l wl2p_raw_x <->
    exists cc : connection A, In cc (ru_conn r2) /\
      is_crossing_r2_conn cc = true /\ wire_link A Ar sc_N1 c d r2 cc = Some l.
  Proof.
    unfold wl2p_raw_x. rewrite in_flat_map. split.
    - intros [cc [Hcc Hinc]].
      destruct (is_crossing_r2_conn cc) eqn:Hcr; simpl in Hinc.
      + destruct (wire_link A Ar sc_N1 c d r2 cc) as [l0|] eqn:Hwl; simpl in Hinc.
        * destruct Hinc as [H|H]; [|destruct H].
          exists cc. repeat split; try assumption. rewrite <- H. exact Hwl.
        * destruct Hinc.
      + destruct Hinc.
    - intros [cc [Hcc [Hcr Hwl]]]. exists cc. split. { exact Hcc. }
      rewrite Hcr, Hwl. simpl. left. reflexivity.
  Qed.

  (* The non-crossing and crossing raw parts of [wl2p] are disjoint:
     a link in both would give two connections of [r2] with the same
     [sc_N1] link but opposite crossing status. *)
  Local Lemma wl2p_raw_disjoint (l : port_ref * port_ref) :
    In l wl2p_raw_nc -> ~ In l wl2p_raw_x.
  Proof.
    intros Hnc Hx.
    destruct (proj1 (in_wl2p_raw_nc_iff l) Hnc) as [cc [Hcc [Hcr Hwl]]].
    destruct (proj1 (in_wl2p_raw_x_iff l) Hx) as [cc' [Hcc' [Hcr' Hwl']]].
    pose proof (is_crossing_r2_conn_eq_of_wire_link_scN1 cc cc' l Hcc Hcc' Hwl Hwl') as Heq.
    rewrite Hcr, Hcr' in Heq. discriminate Heq.
  Qed.

  (* Partition of [wl2p] into its non-crossing and crossing parts
     (up to permutation): split the raw [flat_map] by the crossing
     predicate, then deduplicate the disjoint parts separately. *)
  Local Lemma wl2p_partition :
    Permutation (wl2p_nc ++ wl2p_x) wl2p.
  Proof.
    unfold wl2p_nc, wl2p_x, wl2p, wire_links.
    eapply Permutation_trans.
    - exact (remove_dup_links_app_disjoint _ _ (fun l Hl Hxl => (wl2p_raw_disjoint l Hl Hxl))).
    - apply remove_dup_links_permutation.
      unfold wl2p_raw_nc, wl2p_raw_x.
      exact (wl_partition_raw is_crossing_r2_conn (fun cc : connection A => wire_link A Ar sc_N1 c d r2 cc) (ru_conn r2)).
  Qed.

  (* The wire-link commutation block (#94 S3): renaming the [cwl1s]
     links and the [wl2p] links by [canon_rename] permutes to the
     [cwl2s] and [wl1p] links. Assembled from the non-crossing pair
     [sc_wl_A_ho] / [sc_wl_B_nc_ho], the crossing pair [sc_wl_X_ho]
     (via the preimage bridge [bridge_r2_x_preimage] and
     [bridge_r1_x]), and the partitions [wl1p_partition] /
     [wl2p_partition]. *)
  Local Lemma sc_wl_block :
    Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
  Proof.
    rewrite map_app.
    apply Permutation_trans with (l' := map canon_rename cwl1s ++ (map canon_rename wl2p_nc ++ map canon_rename wl2p_x)).
    - apply Permutation_app. apply Permutation_refl.
      rewrite <- map_app. apply Permutation_map. symmetry. apply wl2p_partition.
    - apply Permutation_trans with (l' := wl1p_nc ++ (cwl2s ++ wl1p_x)).
      + apply Permutation_app. apply sc_wl_A_ho.
        apply Permutation_app. apply sc_wl_B_nc_ho. apply sc_wl_X_ho.
      + rewrite app_assoc.
        apply Permutation_trans with (l' := (cwl2s ++ wl1p_nc) ++ wl1p_x).
        * apply Permutation_app. apply Permutation_app_comm. apply Permutation_refl.
        * rewrite <- app_assoc. apply Permutation_app. apply Permutation_refl. apply wl1p_partition.
  Qed.

  (* --- The [ni_links] field --- *)

  (* If [l1 ~ l1'] and [l2 ~ l2'], then [(x ++ l1 ++ y ++ l2) ~ (y ++ l1' ++ x ++ l2')]:
     the two "passenger" blocks [x] and [y] swap places while the two "active"
     blocks [l1] and [l2] permute to [l1'] and [l2']. *)
  Local Lemma perm_interleave (x y l1 l2 l1' l2' : list (port_ref * port_ref)) :
    Permutation (l1 ++ l2) (l1' ++ l2') ->
    Permutation (x ++ l1 ++ y ++ l2) (y ++ l1' ++ x ++ l2').
  Proof.
    intros H.
    induction x as [| z x' IH].
    - apply (Permutation_trans (Permutation_app_comm l1 (y ++ l2))).
      rewrite <- app_assoc.
      apply (Permutation_app_head y).
      rewrite (app_nil_l l2').
      apply (Permutation_trans (Permutation_app_comm l2 l1)).
      exact H.
    - assert (IH' : Permutation (x' ++ l1 ++ y ++ l2) ((y ++ l1') ++ (x' ++ l2'))).
      { rewrite <- (app_assoc y l1' (x' ++ l2')). exact IH. }
      apply (Permutation_trans (Permutation_cons_app (y ++ l1') (x' ++ l2') z IH')).
      rewrite <- (app_assoc y l1' (z :: (x' ++ l2'))).
      apply Permutation_refl.
  Qed.

  Local Lemma sc_ni_links :
    Permutation (map canon_rename (nt_links sc_N12)) (nt_links sc_N21).
  Proof.
    rewrite sc_links_N12, sc_links_N21.
    rewrite map_app, map_app, map_app, map_app.
    assert (Hkept : map canon_rename (map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12)
                   = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12).
    { rewrite map_map.
      apply map_ptw_link. intros l Hl. exact (canon_kept l Hl). }
    rewrite Hkept.
    rewrite canon_cfl1.
    rewrite canon_cfl2p.
    assert (Hwl : Permutation (map canon_rename cwl1s ++ map canon_rename wl2p) (cwl2s ++ wl1p)).
    { rewrite <- map_app. exact sc_wl_block. }
    apply (Permutation_trans (Permutation_app_head
           (map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12)
           (perm_interleave cfl1p cfl2 (map canon_rename cwl1s) (map canon_rename wl2p) cwl2s wl1p Hwl))).
    apply Permutation_refl.
  Qed.

  (* --- The one-step commutation isomorphism --- *)

  (* Splicing [r1] then [r2] is isomorphic to splicing [r2] then [r1]: the
     witnessing renaming is [comm_map] on the surviving ids, and the link
     correspondence is [canon_rename] (the [ni_links] field). *)
  Definition step_commuting : net_iso A Ar sc_N12 sc_N21 :=
    mkNetIso (comm_map sc_M sc_M1 sc_M2) sc_ni_agents sc_ni_inj sc_ni_links.

End CommutationAssemble.
