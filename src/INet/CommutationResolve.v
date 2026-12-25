(**
 * CommutationResolve — the combined-resolution machinery for
 * disjoint-pair commutation.
 *
 * The fourth layer: the combined-resolution / resolution-walk machinery
 * ([comb_resolve], [comb_walk]), the far-endpoint characterization
 * ([sc_far_endpoint]), and the wire-partner congruence lemmas. Uses the
 * AGENT + LINK + CRUX layers.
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
   Rocq 9.3 the notation [/\\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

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
