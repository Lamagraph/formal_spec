(**
 * CommutationCrux — the endpoint-level characterization for
 * disjoint-pair commutation.
 *
 * The third layer: renaming commutes with the two rewirings on kept
 * links ([crux_ep], [sc_crux]). Uses the AGENT + LINK layers.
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
(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

Section CommutationCrux.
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

  (**************************************************************************)
  (* CLUSTER 3/5 — CRUX: the endpoint-level characterization — renaming
     commutes with the two rewirings on kept links ([crux_ep], [sc_crux]).
     Uses the AGENT + LINK clusters. *)
  (**************************************************************************)

  (* Endpoint-level versions of the four rewire maps. *)
  Definition rw1e  (e : port_ref) : port_ref := rewire_endpoint A Ar N a b r1 e.
  Definition rw2e  (e : port_ref) : port_ref := rewire_endpoint A Ar sc_N1 c d r2 e.
  Definition rw1'e (e : port_ref) : port_ref := rewire_endpoint A Ar sc_N2 a b r1 e.
  Definition rw2'e (e : port_ref) : port_ref := rewire_endpoint A Ar N c d r2 e.

  (* [rewire_endpoint] is the identity off its two agents, for any net. *)
  Lemma rewire_endpoint_fixed_net (M : Net A) (a1 a2 : nat) (r : Rule A) (x : nat) (p : nat)
        (Hx1 : x <> a1) (Hx2 : x <> a2) :
    rewire_endpoint A Ar M a1 a2 r (x, p) = (x, p).
  Proof.
    unfold rewire_endpoint.
    destruct (Nat.eqb x a1) eqn:H1.
    - exfalso. apply (proj1 (Nat.eqb_eq x a1)) in H1. apply Hx1. exact H1.
    - destruct (Nat.eqb x a2) eqn:H2.
      + exfalso. apply (proj1 (Nat.eqb_eq x a2)) in H2. apply Hx2. exact H2.
      + reflexivity.
  Qed.

  (* The agent of an endpoint of a link of [N] is an agent of [N]. *)
  Local Lemma kept_ep_agent (l : port_ref * port_ref) (Hln : In l (nt_links N)) (e : port_ref)
        (He : link_end l e) :
    has_agent A N (fst e).
  Proof.
    destruct l as [[lx lu] [ly lv]].
    destruct e as [x p].
    destruct He as [He1 | He2].
    - injection He1 as Hlx Hlu. subst lx. subst lu.
      exact (proj1 (wf_links Hwf x ly p lv Hln)).
    - injection He2 as Hly Hlv. subst ly. subst lv.
      exact (proj1 (proj2 (wf_links Hwf lx x lu p Hln))).
  Qed.

  (* The port of an endpoint of a link of [N] is bounded by the arity of the
     label of its agent. *)
  Local Lemma kept_ep_port (l : port_ref * port_ref) (Hln : In l (nt_links N)) (e : port_ref)
        (He : link_end l e) (la : A) (Hla : agent_label A N (fst e) = Some la) :
    snd e <= Ar la.
  Proof.
    destruct l as [[lx lu] [ly lv]].
    destruct e as [x p].
    destruct He as [He1 | He2].
    - injection He1 as Hlx Hlu. subst lx. subst lu.
      destruct (wf_links Hwf x ly p lv Hln) as [_ Hrest].
      destruct Hrest as [Hly Hw].
      destruct (agent_label A N ly) as [lb |] eqn:Hlbl.
      + exact (proj1 (Hw la lb Hla (eq_refl (Some lb)))).
      + exfalso. apply Hly. exact Hlbl.
    - injection He2 as Hly Hlv. subst ly. subst lv.
      destruct (wf_links Hwf lx x lu p Hln) as [Hlx Hrest].
      destruct Hrest as [_ Hw].
      destruct (agent_label A N lx) as [lb |] eqn:Hlbl.
      + exact (proj2 (Hw lb la (eq_refl (Some lb)) Hla)).
      + exfalso. apply Hlx. exact Hlbl.
  Qed.

  (* An agent of [N] other than [a b] survives in [sc_N1], hence is bounded
     by [sc_M1]. *)
  Lemma surv_scN1 (x : nat) (Hx : has_agent A N x) (Hxa : x <> a) (Hxb : x <> b) :
    x <= sc_M1.
  Proof.
    apply (proj1 (has_agent_In A N x)) in Hx.
    apply (proj1 (in_map_iff fst (nt_agents N) x)) in Hx.
    destruct Hx as [q [Hqx Hqin]].
    subst x.
    assert (Hqf : In q (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N))).
    { apply (proj2 (filter_In (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) q (nt_agents N))).
      split.
      - exact Hqin.
      - assert (Hna : negb (Nat.eqb (fst q) a) = true).
        { destruct (Nat.eqb (fst q) a) eqn:Hb.
          + exfalso. apply (proj1 (Nat.eqb_eq (fst q) a)) in Hb. apply Hxa. exact Hb.
          + reflexivity. }
        assert (Hnb : negb (Nat.eqb (fst q) b) = true).
        { destruct (Nat.eqb (fst q) b) eqn:Hb.
          + exfalso. apply (proj1 (Nat.eqb_eq (fst q) b)) in Hb. apply Hxb. exact Hb.
          + reflexivity. }
        rewrite Hna, Hnb.
        simpl.
        reflexivity. }
    assert (HxN1 : In (fst q) (map fst (nt_agents sc_N1))).
    { change (In (fst q) (map fst (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)
                                     ++ map (fun p : nat * A => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r1))))).
      rewrite map_app.
      apply in_or_app. left.
      apply (proj2 (in_map_iff fst (filter (fun p : nat * A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)) (fst q))).
      exists q.
      split.
      - reflexivity.
      - exact Hqf. }
    apply (agent_id_le_max_agent_id A sc_N1 (fst q)).
    apply (proj2 (has_agent_In A sc_N1 (fst q))).
    exact HxN1.
  Qed.

  (* The connection at an in-range boundary position [i] of [r] that is
     incident to a kept link [l] (one that survives both splices, hence not
     wire-bound for [r]) is a **hand-off**, not a wire: a wire would make [l]
     incident to a wire-boundary port of [r], contradicting [Hwb]. The
     hand-off port is a free port of the RHS (it occurs in [agent_flat], a
     permutation of the RHS interface). This is the per-endpoint ingredient of
     [crux_ep] for boundary endpoints. *)
  Lemma crux_conn_handoff (l : port_ref * port_ref)
        (r : Rule A) (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
        (Hrhs : well_formed A Ar (ru_rhs r))
        (a1 a2 : nat) (Hwb : link_incident_wire_bound A Ar a1 a2 r l = false)
        (e : port_ref) (He : link_end l e)
        (i : nat) (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))
        (Hpos : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = Some i) :
    exists cc pr, conn_of_bound A (ru_conn r) i = Some cc
                /\ handoff_port A cc = Some pr
                /\ In (fst pr) (map fst (nt_agents (ru_rhs r))).
  Proof.
    destruct (conn_of_bound A (ru_conn r) i) as [cc|] eqn:Hcb.
    - (* The connection at [i] is a hand-off, not a wire. *)
      assert (Hfind : In cc (ru_conn r) /\ conn_contains_bound A cc i = true).
      { unfold conn_of_bound in Hcb.
        exact (find_some (fun c' : connection A => conn_contains_bound A c' i) (ru_conn r) Hcb). }
      assert (Hnotwire : is_wire_conn A cc = false).
      { apply (not_true_is_false (is_wire_conn A cc)).
        intro Hw.
        assert (Hwbp : is_wire_bound_pos A Ar a1 a2 r e = true).
        { rewrite (is_wire_bound_pos_of_conn A Ar a1 a2 r i e Hpos cc Hcb).
          exact Hw. }
        assert (Hwb' : link_incident_wire_bound A Ar a1 a2 r l = true).
        { exact (link_incident_wire_bound_end A Ar a1 a2 r l e He Hwbp). }
        rewrite Hwb' in Hwb.
        simpl in Hwb.
        discriminate Hwb. }
      destruct (handoff_port A cc) as [pr|] eqn:Hhp.
      + (* hand-off: [cc] carries the hand-off port [pr]. *)
        exists cc, pr.
        split; [reflexivity | ].
        split; [exact Hhp | ].
        assert (Hflat : In pr (agent_flat A (ru_conn r))).
        { exact (handoff_port_in_agent_flat A (ru_conn r) cc pr (proj1 Hfind) Hhp). }
        assert (Hin : In pr (interface A Ar (ru_rhs r))).
        { apply (Permutation_in pr (conn_valid_agent A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)).
          exact Hflat. }
        assert (Hfree : is_free A Ar (ru_rhs r) pr).
        { exact (interface_free A Ar (ru_rhs r) Hrhs pr Hin). }
        destruct Hfree as [la [Hal _]].
        apply (proj2 (in_map_iff fst (nt_agents (ru_rhs r)) (fst pr))).
        exists (fst pr, la).
        split.
        * reflexivity.
        * exact (agent_label_Some_In A (ru_rhs r) (fst pr) la Hal).
      + (* wire: contradicts [Hnotwire]. *)
        exfalso.
        assert (Hw : is_wire_conn A cc = true).
        { exact (handoff_port_None_wire A cc i (proj2 Hfind) Hhp). }
        rewrite Hw in Hnotwire.
        simpl in Hnotwire.
        discriminate Hnotwire.
    - (* No connection at an in-range position: impossible under [conn_valid]. *)
      exfalso.
      pose proof (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi) as [c' Hc'].
      destruct Hc' as [Hcb' _].
      rewrite Hcb' in Hcb.
      simpl in Hcb.
      discriminate Hcb.
  Qed.

  (* The crux, endpoint form: for a kept link [l] (one that survives both
     splices, [l] in [Lk12]) and one of its endpoints [e], renaming the agent
     of [rw2 (rw1 e)] yields the agent of [rw1' (rw2' e)], with the port
     unchanged on both sides. A boundary endpoint of a kept link is
     necessarily a hand-off (never a wire): a wire-boundary endpoint would
     make [l] incident to a wire-boundary port and drop it from [Lk12]. *)
  Local Lemma crux_ep (l : port_ref * port_ref) (Hl : In l Lk12) (e : port_ref) (He : link_end l e) :
    (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e))), snd (rw2e (rw1e e))) = rw1'e (rw2'e e).
  Proof.
    destruct e as [x p].
    (* Kept-link facts: [l] is a link of [N], not either fired main--main link,
       and incident to neither rule's wire-boundary ports. *)
    apply (proj1 (filter_In (fun k : port_ref * port_ref =>
           (negb (is_main_main_link a b k)
            && negb (link_incident_wire_bound A Ar a b r1 k))
           && (negb (is_main_main_link c d k)
            && negb (link_incident_wire_bound A Ar c d r2 k))) l (nt_links N))) in Hl.
    destruct Hl as [Hln HPl].
    apply (proj1 (andb_true_iff (negb (is_main_main_link a b l) && negb (link_incident_wire_bound A Ar a b r1 l))
                                (negb (is_main_main_link c d l) && negb (link_incident_wire_bound A Ar c d r2 l)))) in HPl.
    destruct HPl as [HP12 HP34].
    apply (proj1 (andb_true_iff (negb (is_main_main_link a b l)) (negb (link_incident_wire_bound A Ar a b r1 l)))) in HP12.
    destruct HP12 as [Hmab Hwb1].
    apply (proj1 (andb_true_iff (negb (is_main_main_link c d l)) (negb (link_incident_wire_bound A Ar c d r2 l)))) in HP34.
    destruct HP34 as [Hmcd Hwb2].
    apply (proj1 (negb_true_iff (is_main_main_link a b l))) in Hmab.
    apply (proj1 (negb_true_iff (is_main_main_link c d l))) in Hmcd.
    apply (proj1 (negb_true_iff (link_incident_wire_bound A Ar a b r1 l))) in Hwb1.
    apply (proj1 (negb_true_iff (link_incident_wire_bound A Ar c d r2 l))) in Hwb2.
    (* Case split on the agent of the endpoint. *)
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa.
      subst x.
      destruct (Nat.eqb p 0) eqn:Hpz.
      + (* p = 0: [l] touches (a, 0), hence [l] is the [a b] main--main link. *)
        exfalso.
        apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
        subst p.
        destruct l as [[lx lu] [ly lv]].
        destruct He as [He1 | He2].
        * injection He1 as Hlx Hlu. subst lx. subst lu.
          assert (Hhl : has_link A N (a, 0) (ly, lv)).
          { left. exact Hln. }
          assert (Heq : (b, 0) = (ly, lv)).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) (ly, lv) Hlink_ab Hhl). }
          injection Heq as Hly Hlv. subst ly. subst lv.
          simpl in Hmab.
          assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          assert (Hab_f : Nat.eqb a b = false).
          { destruct (Nat.eqb a b) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
            - reflexivity. }
          assert (Hba_f : Nat.eqb b a = false).
          { destruct (Nat.eqb b a) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
            - reflexivity. }
          rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
          simpl in Hmab.
          discriminate Hmab.
        * injection He2 as Hly Hlv. subst ly. subst lv.
          assert (Hhl : has_link A N (a, 0) (lx, lu)).
          { right. exact Hln. }
          assert (Heq : (b, 0) = (lx, lu)).
          { exact (link_unique A Ar N Hwf (a, 0) (b, 0) (lx, lu) Hlink_ab Hhl). }
          injection Heq as Hlx Hlu. subst lx. subst lu.
          simpl in Hmab.
          assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          assert (Hab_f : Nat.eqb a b = false).
          { destruct (Nat.eqb a b) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
            - reflexivity. }
          assert (Hba_f : Nat.eqb b a = false).
          { destruct (Nat.eqb b a) eqn:Hb.
            - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
            - reflexivity. }
          rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
          simpl in Hmab.
          discriminate Hmab.
      + (* 1 <= p *)
        assert (Hnz : p <> 0).
        { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
        assert (H1 : (1 <=? p) = true).
        { apply (proj2 (Nat.leb_le 1 p)). lia. }
        destruct (Nat.leb p (Ar (fst (ru_lhs r1)))) eqn:H2.
        * (* 1 <= p <= Ar (fst (ru_lhs r1)): in range. The connection at
             position [p - 1] is a hand-off (not a wire, else [l] would be
             wire-bound for [r1] and not in [Lk12]). *)
          assert (Hi : p - 1 < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
          { apply (proj1 (Nat.leb_le 1 p)) in H1.
            apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r1))))) in H2.
            lia. }
          pose proof (crux_conn_handoff l r1 Hc1 Hr1 a b Hwb1 (a, p) He (p - 1) Hi
                      (bound_pos_of_a1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b p H1 H2))
               as [c1 [pra Hcha]].
          destruct Hcha as [Hlka [Hhoa Hia]].
          set (ia := fst pra).
          set (ipp := snd pra).
          assert (Hr1e : rw1e (a, p) = (fresh_id A N ia, ipp)).
          { unfold rw1e, rewire_endpoint.
            assert (Heqa : Nat.eqb a a = true).
            { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            rewrite Heqa, H1, H2.
            simpl.
            unfold rewire_at_bound.
            rewrite Hlka.
            simpl.
            rewrite Hhoa.
            simpl.
            unfold freshen_pr.
            reflexivity. }
          assert (Hr2e : rw2e (fresh_id A N ia, ipp) = (fresh_id A N ia, ipp)).
          { unfold rw2e.
            apply rewire_endpoint_fixed_net.
            - intro Heq.
              assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
              rewrite <- Heq in HcM.
              assert (Hgt : fresh_id A N ia > sc_M). { exact (fresh_id_gt_scM ia). }
              lia.
            - intro Heq.
              assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
              rewrite <- Heq in HdM.
              assert (Hgt : fresh_id A N ia > sc_M). { exact (fresh_id_gt_scM ia). }
              lia. }
          assert (Hr2'e : rw2'e (a, p) = (a, p)).
          { unfold rw2'e.
            apply rewire_endpoint_fixed.
            - exact Hac.
            - exact Had. }
          assert (Hr1'e : rw1'e (a, p) = (fresh_id A sc_N2 ia, ipp)).
          { unfold rw1'e, rewire_endpoint.
            assert (Heqa : Nat.eqb a a = true).
            { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            rewrite Heqa, H1, H2.
            simpl.
            unfold rewire_at_bound.
            rewrite Hlka.
            simpl.
            rewrite Hhoa.
            simpl.
            unfold freshen_pr.
            reflexivity. }
          assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N ia) = fresh_id A sc_N2 ia).
          { apply cm_fresh1. exact Hia. }
          rewrite Hr1e.
          rewrite Hr2e.
          rewrite Hr2'e.
          rewrite Hr1'e.
          exact (f_equal (fun q : nat => (q, ipp)) Hcm).
        * (* p > Ar (fst (ru_lhs r1)): contradicts the well-formedness bound. *)
          exfalso.
          assert (Hnot : ~ (p <= Ar (fst (ru_lhs r1)))).
          { intro Hle.
            assert (Ht : (p <=? Ar (fst (ru_lhs r1))) = true).
            { apply (proj2 (Nat.leb_le p (Ar (fst (ru_lhs r1))))). exact Hle. }
            assert (Hcontra : false = true).
            { exact (eq_trans (eq_sym H2) Ht). }
            discriminate Hcontra. }
          assert (Hle : p <= Ar (fst (ru_lhs r1))).
          { exact (kept_ep_port l Hln (a, p) He (fst (ru_lhs r1)) Hol1). }
          apply Hnot. exact Hle.
    - (* x <> a *)
      destruct (Nat.eqb x b) eqn:Hxb.
      + (* x = b *)
        apply (proj1 (Nat.eqb_eq x b)) in Hxb.
        subst x.
        destruct (Nat.eqb p 0) eqn:Hpz.
        * (* p = 0: [l] touches (b, 0), hence [l] is the [a b] main--main link. *)
          exfalso.
          apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
          subst p.
          destruct l as [[lx lu] [ly lv]].
          destruct He as [He1 | He2].
          { injection He1 as Hlx Hlu. subst lx. subst lu.
            assert (Hhl : has_link A N (b, 0) (ly, lv)).
            { left. exact Hln. }
            assert (Hhl0 : has_link A N (b, 0) (a, 0)).
            { exact (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab). }
            assert (Heq : (a, 0) = (ly, lv)).
            { exact (link_unique A Ar N Hwf (b, 0) (a, 0) (ly, lv) Hhl0 Hhl). }
            injection Heq as Hly Hlv. subst ly. subst lv.
            simpl in Hmab.
            assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
            assert (Hab_f : Nat.eqb a b = false).
            { destruct (Nat.eqb a b) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
              - reflexivity. }
            assert (Hba_f : Nat.eqb b a = false).
            { destruct (Nat.eqb b a) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
              - reflexivity. }
            rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
            simpl in Hmab.
            discriminate Hmab. }
          { injection He2 as Hly Hlv. subst ly. subst lv.
            assert (Hhl : has_link A N (b, 0) (lx, lu)).
            { right. exact Hln. }
            assert (Hhl0 : has_link A N (b, 0) (a, 0)).
            { exact (proj1 (has_link_sym A N (a, 0) (b, 0)) Hlink_ab). }
            assert (Heq : (a, 0) = (lx, lu)).
            { exact (link_unique A Ar N Hwf (b, 0) (a, 0) (lx, lu) Hhl0 Hhl). }
            injection Heq as Hlx Hlu. subst lx. subst lu.
            simpl in Hmab.
            assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
            assert (Hab_f : Nat.eqb a b = false).
            { destruct (Nat.eqb a b) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb. apply Hab. exact Hb.
              - reflexivity. }
            assert (Hba_f : Nat.eqb b a = false).
            { destruct (Nat.eqb b a) eqn:Hb.
              - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
              - reflexivity. }
            rewrite Haa, Hbb, Hab_f, Hba_f in Hmab.
            simpl in Hmab.
            discriminate Hmab. }
        * (* 1 <= p *)
          assert (Hnz : p <> 0).
          { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
          assert (H1 : (1 <=? p) = true).
          { apply (proj2 (Nat.leb_le 1 p)). lia. }
          destruct (Nat.leb p (Ar (snd (ru_lhs r1)))) eqn:H2.
          { (* 1 <= p <= Ar (snd (ru_lhs r1)): in range. The connection at
               position [Ar (fst (ru_lhs r1)) + (p - 1)] is a hand-off. *)
            assert (Hi : Ar (fst (ru_lhs r1)) + (p - 1) < Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1))).
            { apply (proj1 (Nat.leb_le 1 p)) in H1.
              apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r1))))) in H2.
              lia. }
            pose proof (crux_conn_handoff l r1 Hc1 Hr1 a b Hwb1 (b, p) He (Ar (fst (ru_lhs r1)) + (p - 1)) Hi
                        (bound_pos_of_a2 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b Hab p H1 H2))
                 as [c1 [prb Hchb]].
            destruct Hchb as [Hlkb [Hhob Hib]].
            set (ib := fst prb).
            set (ipp := snd prb).
            assert (Hr1e : rw1e (b, p) = (fresh_id A N ib, ipp)).
            { unfold rw1e, rewire_endpoint.
              assert (Heqb : Nat.eqb b b = true).
              { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
              assert (Heqba : Nat.eqb b a = false).
              { destruct (Nat.eqb b a) eqn:Hb.
                + exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
                + reflexivity. }
              rewrite Heqb, Heqba, H1, H2.
              simpl.
              unfold rewire_at_bound.
              rewrite Hlkb.
              simpl.
              rewrite Hhob.
              simpl.
              unfold freshen_pr.
              reflexivity. }
            assert (Hr2e : rw2e (fresh_id A N ib, ipp) = (fresh_id A N ib, ipp)).
            { unfold rw2e.
              apply rewire_endpoint_fixed_net.
              - intro Heq.
                assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
                rewrite <- Heq in HcM.
                assert (Hgt : fresh_id A N ib > sc_M). { exact (fresh_id_gt_scM ib). }
                lia.
              - intro Heq.
                assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
                rewrite <- Heq in HdM.
                assert (Hgt : fresh_id A N ib > sc_M). { exact (fresh_id_gt_scM ib). }
                lia. }
            assert (Hr2'e : rw2'e (b, p) = (b, p)).
            { unfold rw2'e.
              apply rewire_endpoint_fixed.
              - exact Hbc.
              - exact Hbd. }
            assert (Hr1'e : rw1'e (b, p) = (fresh_id A sc_N2 ib, ipp)).
            { unfold rw1'e, rewire_endpoint.
              assert (Heqb : Nat.eqb b b = true).
              { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
              assert (Heqba : Nat.eqb b a = false).
              { destruct (Nat.eqb b a) eqn:Hb.
                + exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb. apply Hba. exact Hb.
                + reflexivity. }
              rewrite Heqb, Heqba, H1, H2.
              simpl.
              unfold rewire_at_bound.
              rewrite Hlkb.
              simpl.
              rewrite Hhob.
              simpl.
              unfold freshen_pr.
              reflexivity. }
            assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N ib) = fresh_id A sc_N2 ib).
            { apply cm_fresh1. exact Hib. }
            rewrite Hr1e.
            rewrite Hr2e.
            rewrite Hr2'e.
            rewrite Hr1'e.
            exact (f_equal (fun q : nat => (q, ipp)) Hcm). }
          { (* p > Ar (snd (ru_lhs r1)): contradicts the well-formedness bound. *)
            exfalso.
            assert (Hnot : ~ (p <= Ar (snd (ru_lhs r1)))).
            { intro Hle.
              assert (Ht : (p <=? Ar (snd (ru_lhs r1))) = true).
              { apply (proj2 (Nat.leb_le p (Ar (snd (ru_lhs r1))))). exact Hle. }
              rewrite Ht in H2.
              discriminate H2. }
            assert (Hle : p <= Ar (snd (ru_lhs r1))).
            { exact (kept_ep_port l Hln (b, p) He (snd (ru_lhs r1)) Hol2). }
            apply Hnot. exact Hle. }
      + (* x <> b *)
        destruct (Nat.eqb x c) eqn:Hxc.
        * (* x = c *)
          apply (proj1 (Nat.eqb_eq x c)) in Hxc.
          subst x.
          destruct (Nat.eqb p 0) eqn:Hpz.
          { (* p = 0: [l] touches (c, 0), hence [l] is the [c d] main--main link. *)
            exfalso.
            apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
            subst p.
            destruct l as [[lx lu] [ly lv]].
            destruct He as [He1 | He2].
            { injection He1 as Hlx Hlu. subst lx. subst lu.
              assert (Hhl : has_link A N (c, 0) (ly, lv)).
              { left. exact Hln. }
              assert (Heq : (d, 0) = (ly, lv)).
              { exact (link_unique A Ar N Hwf (c, 0) (d, 0) (ly, lv) Hlink_cd Hhl). }
              injection Heq as Hly Hlv. subst ly. subst lv.
              simpl in Hmcd.
              assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
              assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
              assert (Hcd_f : Nat.eqb c d = false).
              { destruct (Nat.eqb c d) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                - reflexivity. }
              assert (Hdc_f : Nat.eqb d c = false).
              { destruct (Nat.eqb d c) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                - reflexivity. }
              rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
              simpl in Hmcd.
              discriminate Hmcd. }
            { injection He2 as Hly Hlv. subst ly. subst lv.
              assert (Hhl : has_link A N (c, 0) (lx, lu)).
              { right. exact Hln. }
              assert (Heq : (d, 0) = (lx, lu)).
              { exact (link_unique A Ar N Hwf (c, 0) (d, 0) (lx, lu) Hlink_cd Hhl). }
              injection Heq as Hlx Hlu. subst lx. subst lu.
              simpl in Hmcd.
              assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
              assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
              assert (Hcd_f : Nat.eqb c d = false).
              { destruct (Nat.eqb c d) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                - reflexivity. }
              assert (Hdc_f : Nat.eqb d c = false).
              { destruct (Nat.eqb d c) eqn:Hb.
                - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                - reflexivity. }
              rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
              simpl in Hmcd.
              discriminate Hmcd. } }
          { (* 1 <= p *)
            assert (Hnz : p <> 0).
            { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
            assert (H1 : (1 <=? p) = true).
            { apply (proj2 (Nat.leb_le 1 p)). lia. }
            destruct (Nat.leb p (Ar (fst (ru_lhs r2)))) eqn:H2.
            { (* 1 <= p <= Ar (fst (ru_lhs r2)): in range. The connection at
                 position [p - 1] is a hand-off. *)
              assert (Hi : p - 1 < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
              { apply (proj1 (Nat.leb_le 1 p)) in H1.
                apply (proj1 (Nat.leb_le p (Ar (fst (ru_lhs r2))))) in H2.
                lia. }
              pose proof (crux_conn_handoff l r2 Hc2 Hr2 c d Hwb2 (c, p) He (p - 1) Hi
                          (bound_pos_of_a1 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d p H1 H2))
                   as [c2 [prc Hchc]].
              destruct Hchc as [Hlkc [Hhoc _]].
              set (ic := fst prc).
              set (ipc := snd prc).
              assert (Hr1e : rw1e (c, p) = (c, p)).
              { unfold rw1e.
                apply rewire_endpoint_fixed.
                - exact Hca.
                - exact Hcb. }
              assert (Hr2e : rw2e (c, p) = (fresh_id A sc_N1 ic, ipc)).
              { unfold rw2e, rewire_endpoint.
                assert (Heqc : Nat.eqb c c = true).
                { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                rewrite Heqc, H1, H2.
                simpl.
                unfold rewire_at_bound.
                rewrite Hlkc.
                simpl.
                rewrite Hhoc.
                simpl.
                unfold freshen_pr.
                reflexivity. }
              assert (Hr2'e : rw2'e (c, p) = (fresh_id A N ic, ipc)).
              { unfold rw2'e, rewire_endpoint.
                assert (Heqc : Nat.eqb c c = true).
                { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                rewrite Heqc, H1, H2.
                simpl.
                unfold rewire_at_bound.
                rewrite Hlkc.
                simpl.
                rewrite Hhoc.
                simpl.
                unfold freshen_pr.
                reflexivity. }
              assert (Hr1'e : rw1'e (fresh_id A N ic, ipc) = (fresh_id A N ic, ipc)).
              { unfold rw1'e.
                apply rewire_endpoint_fixed_net.
                - intro Heq.
                  assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
                  rewrite <- Heq in HaM.
                  assert (Hgt : fresh_id A N ic > sc_M). { exact (fresh_id_gt_scM ic). }
                  lia.
                - intro Heq.
                  assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
                  rewrite <- Heq in HbM.
                  assert (Hgt : fresh_id A N ic > sc_M). { exact (fresh_id_gt_scM ic). }
                  lia. }
              rewrite Hr1e.
              rewrite Hr2e.
              rewrite Hr2'e.
              rewrite Hr1'e.
              exact (f_equal (fun q : nat => (q, ipc)) (cm_fresh2p ic)). }
            { (* p > Ar (fst (ru_lhs r2)): contradicts the well-formedness bound. *)
              exfalso.
              assert (Hnot : ~ (p <= Ar (fst (ru_lhs r2)))).
              { intro Hle.
                assert (Ht : (p <=? Ar (fst (ru_lhs r2))) = true).
                { apply (proj2 (Nat.leb_le p (Ar (fst (ru_lhs r2))))). exact Hle. }
                rewrite Ht in H2.
                discriminate H2. }
              assert (Hle : p <= Ar (fst (ru_lhs r2))).
              { exact (kept_ep_port l Hln (c, p) He (fst (ru_lhs r2)) Hol3). }
              apply Hnot. exact Hle. } }
        * (* x <> c *)
          destruct (Nat.eqb x d) eqn:Hxd.
          { (* x = d *)
            apply (proj1 (Nat.eqb_eq x d)) in Hxd.
            subst x.
            destruct (Nat.eqb p 0) eqn:Hpz.
            { (* p = 0: [l] touches (d, 0), hence [l] is the [c d] main--main link. *)
              exfalso.
              apply (proj1 (Nat.eqb_eq p 0)) in Hpz.
              subst p.
              destruct l as [[lx lu] [ly lv]].
              destruct He as [He1 | He2].
              { injection He1 as Hlx Hlu. subst lx. subst lu.
                assert (Hhl : has_link A N (d, 0) (ly, lv)).
                { left. exact Hln. }
                assert (Hhl0 : has_link A N (d, 0) (c, 0)).
                { exact (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd). }
                assert (Heq : (c, 0) = (ly, lv)).
                { exact (link_unique A Ar N Hwf (d, 0) (c, 0) (ly, lv) Hhl0 Hhl). }
                injection Heq as Hly Hlv. subst ly. subst lv.
                simpl in Hmcd.
                assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                assert (Hcd_f : Nat.eqb c d = false).
                { destruct (Nat.eqb c d) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                  - reflexivity. }
                assert (Hdc_f : Nat.eqb d c = false).
                { destruct (Nat.eqb d c) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                  - reflexivity. }
                rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
                simpl in Hmcd.
                discriminate Hmcd. }
              { injection He2 as Hly Hlv. subst ly. subst lv.
                assert (Hhl : has_link A N (d, 0) (lx, lu)).
                { right. exact Hln. }
                assert (Hhl0 : has_link A N (d, 0) (c, 0)).
                { exact (proj1 (has_link_sym A N (c, 0) (d, 0)) Hlink_cd). }
                assert (Heq : (c, 0) = (lx, lu)).
                { exact (link_unique A Ar N Hwf (d, 0) (c, 0) (lx, lu) Hhl0 Hhl). }
                injection Heq as Hlx Hlu. subst lx. subst lu.
                simpl in Hmcd.
                assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
                assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                assert (Hcd_f : Nat.eqb c d = false).
                { destruct (Nat.eqb c d) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb. apply Hcd. exact Hb.
                  - reflexivity. }
                assert (Hdc_f : Nat.eqb d c = false).
                { destruct (Nat.eqb d c) eqn:Hb.
                  - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                  - reflexivity. }
                rewrite Hcc, Hdd, Hcd_f, Hdc_f in Hmcd.
                simpl in Hmcd.
                discriminate Hmcd. } }
            { (* 1 <= p *)
              assert (Hnz : p <> 0).
              { intro Heq. rewrite Heq in Hpz. simpl in Hpz. discriminate Hpz. }
              assert (H1 : (1 <=? p) = true).
              { apply (proj2 (Nat.leb_le 1 p)). lia. }
              destruct (Nat.leb p (Ar (snd (ru_lhs r2)))) eqn:H2.
              { (* 1 <= p <= Ar (snd (ru_lhs r2)): in range. The connection at
                   position [Ar (fst (ru_lhs r2)) + (p - 1)] is a hand-off. *)
                assert (Hi : Ar (fst (ru_lhs r2)) + (p - 1) < Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))).
                { apply (proj1 (Nat.leb_le 1 p)) in H1.
                  apply (proj1 (Nat.leb_le p (Ar (snd (ru_lhs r2))))) in H2.
                  lia. }
                pose proof (crux_conn_handoff l r2 Hc2 Hr2 c d Hwb2 (d, p) He (Ar (fst (ru_lhs r2)) + (p - 1)) Hi
                            (bound_pos_of_a2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d Hcd p H1 H2))
                     as [c2 [prd Hchd]].
                destruct Hchd as [Hlkd [Hhod _]].
                set (id := fst prd).
                set (ipd := snd prd).
                assert (Hr1e : rw1e (d, p) = (d, p)).
                { unfold rw1e.
                  apply rewire_endpoint_fixed.
                  - exact Hda.
                  - exact Hdb. }
                assert (Hr2e : rw2e (d, p) = (fresh_id A sc_N1 id, ipd)).
                { unfold rw2e, rewire_endpoint.
                  assert (Heqd : Nat.eqb d d = true).
                  { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                  assert (Heqdc : Nat.eqb d c = false).
                  { destruct (Nat.eqb d c) eqn:Hb.
                    + exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                    + reflexivity. }
                  rewrite Heqd, Heqdc, H1, H2.
                  simpl.
                  unfold rewire_at_bound.
                  rewrite Hlkd.
                  simpl.
                  rewrite Hhod.
                  simpl.
                  unfold freshen_pr.
                  reflexivity. }
                assert (Hr2'e : rw2'e (d, p) = (fresh_id A N id, ipd)).
                { unfold rw2'e, rewire_endpoint.
                  assert (Heqd : Nat.eqb d d = true).
                  { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
                  assert (Heqdc : Nat.eqb d c = false).
                  { destruct (Nat.eqb d c) eqn:Hb.
                    + exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb. apply Hdc. exact Hb.
                    + reflexivity. }
                  rewrite Heqd, Heqdc, H1, H2.
                  simpl.
                  unfold rewire_at_bound.
                  rewrite Hlkd.
                  simpl.
                  rewrite Hhod.
                  simpl.
                  unfold freshen_pr.
                  reflexivity. }
                assert (Hr1'e : rw1'e (fresh_id A N id, ipd) = (fresh_id A N id, ipd)).
                { unfold rw1'e.
                  apply rewire_endpoint_fixed_net.
                  - intro Heq.
                    assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
                    rewrite <- Heq in HaM.
                    assert (Hgt : fresh_id A N id > sc_M). { exact (fresh_id_gt_scM id). }
                    lia.
                  - intro Heq.
                    assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
                    rewrite <- Heq in HbM.
                    assert (Hgt : fresh_id A N id > sc_M). { exact (fresh_id_gt_scM id). }
                    lia. }
                rewrite Hr1e.
                rewrite Hr2e.
                rewrite Hr2'e.
                rewrite Hr1'e.
                exact (f_equal (fun q : nat => (q, ipd)) (cm_fresh2p id)). }
              { (* p > Ar (snd (ru_lhs r2)): contradicts the well-formedness bound. *)
                exfalso.
                assert (Hnot : ~ (p <= Ar (snd (ru_lhs r2)))).
                { intro Hle.
                  assert (Ht : (p <=? Ar (snd (ru_lhs r2))) = true).
                  { apply (proj2 (Nat.leb_le p (Ar (snd (ru_lhs r2))))). exact Hle. }
                  rewrite Ht in H2.
                  discriminate H2. }
                assert (Hle : p <= Ar (snd (ru_lhs r2))).
                { exact (kept_ep_port l Hln (d, p) He (snd (ru_lhs r2)) Hol4). }
                apply Hnot. exact Hle. } } }
          { (* x is none of [a b c d]: all four rewirings fix the endpoint. *)
            assert (Hne1 : x <> a).
            { intro Heq.
              assert (Ht : (x =? a) = true).
              { apply (proj2 (Nat.eqb_eq x a)). exact Heq. }
              rewrite Ht in Hxa.
              discriminate Hxa. }
            assert (Hne2 : x <> b).
            { intro Heq.
              assert (Ht : (x =? b) = true).
              { apply (proj2 (Nat.eqb_eq x b)). exact Heq. }
              rewrite Ht in Hxb.
              discriminate Hxb. }
            assert (Hne3 : x <> c).
            { intro Heq.
              assert (Ht : (x =? c) = true).
              { apply (proj2 (Nat.eqb_eq x c)). exact Heq. }
              rewrite Ht in Hxc.
              discriminate Hxc. }
            assert (Hne4 : x <> d).
            { intro Heq.
              assert (Ht : (x =? d) = true).
              { apply (proj2 (Nat.eqb_eq x d)). exact Heq. }
              rewrite Ht in Hxd.
              discriminate Hxd. }
            assert (Hr1e : rw1e (x, p) = (x, p)).
            { unfold rw1e.
              apply rewire_endpoint_fixed.
              - exact Hne1.
              - exact Hne2. }
            assert (Hr2e : rw2e (x, p) = (x, p)).
            { unfold rw2e.
              apply rewire_endpoint_fixed_net.
              - exact Hne3.
              - exact Hne4. }
            assert (Hr2'e : rw2'e (x, p) = (x, p)).
            { unfold rw2'e.
              apply rewire_endpoint_fixed.
              - exact Hne3.
              - exact Hne4. }
            assert (Hr1'e : rw1'e (x, p) = (x, p)).
            { unfold rw1'e.
              apply rewire_endpoint_fixed_net.
              - exact Hne1.
              - exact Hne2. }
            rewrite Hr1e.
            rewrite Hr2e.
            rewrite Hr2'e.
            rewrite Hr1'e.
            assert (HxM : x <= sc_M).
            { apply abcd_le_scM. exact (kept_ep_agent l Hln (x, p) He). }
            assert (HxM1 : x <= sc_M1).
            { apply surv_scN1.
              - exact (kept_ep_agent l Hln (x, p) He).
              - exact Hne1.
              - exact Hne2. }
            assert (Hcm : comm_map sc_M sc_M1 sc_M2 x = x).
            { apply cm_id. apply nat_le_min. exact HxM. exact HxM1. }
            exact (f_equal (fun q : nat => (q, p)) Hcm). }
  Qed.

  (* The link-level crux: a kept link, rewired by [r1] then [r2] and renamed by
     [comm_map], equals the same kept link rewired by [r2] then [r1]. This is
     the endpoint crux ([crux_ep]) applied to both endpoints and paired. *)
  Lemma sc_crux (l : port_ref * port_ref) (Hl : In l Lk12) :
    cm_pair_link (rw2 (rw1 l)) = rw1' (rw2' l).
  Proof.
    destruct l as [[x u] [y v]].
    set (e1 := (x, u)).
    set (e2 := (y, v)).
    unfold cm_pair_link, rw1, rw2, rw1', rw2', rewire_link.
    assert (H1 : (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e1))), snd (rw2e (rw1e e1))) = rw1'e (rw2'e e1)).
    { apply (crux_ep ((x, u), (y, v)) Hl e1). left. reflexivity. }
    assert (H2 : (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e2))), snd (rw2e (rw1e e2))) = rw1'e (rw2'e e2)).
    { apply (crux_ep ((x, u), (y, v)) Hl e2). right. reflexivity. }
    exact (eq_trans
             (f_equal (fun q : port_ref => (q, (comm_map sc_M sc_M1 sc_M2 (fst (rw2e (rw1e e2))), snd (rw2e (rw1e e2))))) H1)
             (f_equal (fun r : port_ref => (rw1'e (rw2'e e1), r)) H2)).
  Qed.

  (* --- Wire-link characterization --- *)

End CommutationCrux.
