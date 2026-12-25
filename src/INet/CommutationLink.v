(**
 * CommutationLink — the link-side setup for disjoint-pair commutation.
 *
 * The second layer: the rewire maps [rw1]/[rw2'], the fresh and wire link
 * blocks, the rewire-preservation lemmas, and the [ni_links] block
 * decompositions [sc_links_N1]/[N2]/[N12]/[N21]. Uses the AGENT layer.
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
(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

Section CommutationLink.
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

  (**************************************************************************)
  (* CLUSTER 2/5 — LINK: the link-side setup (rewire maps [rw1]/[rw2'], fresh
     and wire link blocks), the rewire-preservation lemmas, and the [ni_links]
     block decompositions [sc_links_N1/N2/N12/N21]. Uses the AGENT cluster. *)
  (**************************************************************************)

  (* Rename both endpoints of a link by [comm_map]. *)
  Definition cm_pair_link (l : port_ref * port_ref) : port_ref * port_ref :=
    ((comm_map sc_M sc_M1 sc_M2 (fst (fst l)), snd (fst l)),
     (comm_map sc_M sc_M1 sc_M2 (fst (snd l)), snd (snd l))).

  (* Rename both endpoints of a link by [comm_map] and re-canonicalize: this is
     exactly the [ni_links] renaming applied to a link of [sc_N12]. *)
  Definition canon_rename (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (cm_pair_link l)) (snd (cm_pair_link l)).

  (* The four rewire maps (by [r1] or [r2], relative to [N], [sc_N1], or [sc_N2]). *)
  Definition rw1  (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar N a b r1 l.
  Definition rw2' (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar N c d r2 l.
  Definition rw2  (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar sc_N1 c d r2 l.
  Definition rw1' (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar sc_N2 a b r1 l.

  (* The fresh-link blocks (RHS links, freshened relative to the indicated net). *)
  Local Definition fl1  := map (fun l : port_ref * port_ref => (freshen_pr A N (fst l), freshen_pr A N (snd l))) (nt_links (ru_rhs r1)).
  Local Definition fl2  := map (fun l : port_ref * port_ref => (freshen_pr A N (fst l), freshen_pr A N (snd l))) (nt_links (ru_rhs r2)).
  Local Definition fl1p := map (fun l : port_ref * port_ref => (freshen_pr A sc_N2 (fst l), freshen_pr A sc_N2 (snd l))) (nt_links (ru_rhs r1)).
  Local Definition fl2p := map (fun l : port_ref * port_ref => (freshen_pr A sc_N1 (fst l), freshen_pr A sc_N1 (snd l))) (nt_links (ru_rhs r2)).

  (* The wire-link blocks: the links **materialized** by the wires of the
     indicated rule, relative to the indicated net (one per [(EpBound, EpBound)]
     connection, joining the far endpoints of the incident net links). *)
  Definition wl1  := wire_links A Ar N a b r1.
  Definition wl2  := wire_links A Ar N c d r2.
  Definition wl1p := wire_links A Ar sc_N2 a b r1.
  Definition wl2p := wire_links A Ar sc_N1 c d r2.

  (* The kept links of each single splice: links of [N] that are neither the
     fired main–main link nor incident to a wire-boundary port of the rule
     (such links are dropped and rejoined by the wire materialization). *)
  Definition Lk1 :=
    filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l)
             && negb (link_incident_wire_bound A Ar a b r1 l)) (nt_links N).
  Definition Lk2 :=
    filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)) (nt_links N).

  (* The kept links: links of [N] that are neither of the two fired main–main links. *)
  Local Definition Lk :=
    filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l) && negb (is_main_main_link c d l)) (nt_links N).

  (* The links of [N] that survive **both** splices: neither fired main–main link
     and incident to neither rule's wire-boundary ports. Grouped as the two
     single-splice kept-predicates conjoined, so that [filter_fusion_link] lands
     on it directly. *)
  Definition Lk12 :=
    filter (fun l : port_ref * port_ref =>
             (negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l))
             && (negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l))) (nt_links N).

  (* The [r1] wire links that survive the [c d] splice (kept and rewired by
     [rw2]) and the [r2] wire links that survive the [a b] splice (kept and
     rewired by [rw1']). These are the "old" wire links that the second splice
     does not drop; the dropped ones are rejoined by the second splice's own
     wire materialization ([wl2p] / [wl1p]). *)
  Local Definition wl1s :=
    map rw2 (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)) wl1).
  Local Definition wl2s :=
    map rw1' (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l)
             && negb (link_incident_wire_bound A Ar a b r1 l)) wl2).


  (* Canonicalized counterparts of the rewire and freshen maps: [splice_links]
     stores every link in its [mk_link] orientation, so the link blocks of the
     [sc_N*] nets are the images of the kept / fresh / wire blocks under these
     canonicalizing maps (the wire blocks [wl*] are already canonical). *)
  Definition crw1  (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw1 l)) (snd (rw1 l)).
  Definition crw2' (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw2' l)) (snd (rw2' l)).
  Definition crw2  (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw2 l)) (snd (rw2 l)).
  Definition crw1' (l : port_ref * port_ref) : port_ref * port_ref := mk_link (fst (rw1' l)) (snd (rw1' l)).
  Definition cfl1  := map (fun l : port_ref * port_ref => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r1)).
  Definition cfl2  := map (fun l : port_ref * port_ref => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r2)).
  Definition cfl1p := map (fun l : port_ref * port_ref => mk_link (freshen_pr A sc_N2 (fst l)) (freshen_pr A sc_N2 (snd l))) (nt_links (ru_rhs r1)).
  Definition cfl2p := map (fun l : port_ref * port_ref => mk_link (freshen_pr A sc_N1 (fst l)) (freshen_pr A sc_N1 (snd l))) (nt_links (ru_rhs r2)).
  Definition cwl1s :=
    map crw2 (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link c d l)
             && negb (link_incident_wire_bound A Ar c d r2 l)) wl1).
  Definition cwl2s :=
    map crw1' (filter (fun l : port_ref * port_ref =>
             negb (is_main_main_link a b l)
             && negb (link_incident_wire_bound A Ar a b r1 l)) wl2).

  (* The **combined** wire resolution in [N]: follow the identification chain
     through the wire graphs of **both** [r1] and [r2]. At each step, take the
     far endpoint in [N]; if it is a wire-bound port of [r1], jump to its [r1]
     wire partner; if it is a wire-bound port of [r2], jump to its [r2] wire
     partner; otherwise terminate. [n] bounds the number of steps. This is the
     order-independent resolution that both single-splice resolutions
     ([resolve_wire_endpoint] over [sc_N2] for [r1], over [sc_N1] for [r2])
     simulate: the [sc_N2] resolution of an [r1] wire-bound port equals
     [comb_resolve] rewired by [rw2'], and the [sc_N1] resolution of an [r2]
     wire-bound port equals [comb_resolve] rewired by [rw1]. *)
  Fixpoint comb_resolve (n : nat) (p : port_ref) : option port_ref :=
    match n with
    | 0 => None
    | S n' =>
        match far_endpoint A N p with
        | None => None
        | Some e =>
            if is_wire_bound_pos A Ar a b r1 e then
              match wire_partner_of A Ar a b r1 e with
              | None => None
              | Some e' => comb_resolve n' e'
              end
            else if is_wire_bound_pos A Ar c d r2 e then
              match wire_partner_of A Ar c d r2 e with
              | None => None
              | Some e' => comb_resolve n' e'
              end
            else Some e
        end
    end.

  (* The step bounds for the combined resolution and the single-splice
     resolutions. [sc_bb1] / [sc_bb2] are the boundary counts of [r1] / [r2];
     [sc_cb] is the combined bound (the sum), which suffices for
     [comb_resolve] to traverse the full identification chain. *)
  Definition sc_bb1 := Ar (fst (ru_lhs r1)) + Ar (snd (ru_lhs r1)).
  Definition sc_bb2 := Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2)).
  Definition sc_cb  := sc_bb1 + sc_bb2.

  (* The combined (r1 ∨ r2) resolution walk as a **list** of boundary ports:
     the direction-independent counterpart of [comb_resolve]. Starting from [b],
     repeatedly take the far endpoint in [N]; if it is a wire-bound port of
     [r1] (resp. [r2]), jump to its [r1] (resp. [r2]) wire partner and continue;
     otherwise stop. The list records every port visited, starting at [b] and
     ending at the terminal port; the far endpoint of the terminal port is the
     resolved external port (when the walk stops on a non-wire-bound endpoint).
     [n] bounds the number of steps. *)
  Fixpoint comb_walk (n : nat) (bs : port_ref) : list port_ref :=
    match n with
    | 0 => nil
    | S n' =>
        match far_endpoint A N bs with
        | None => bs :: nil
        | Some e =>
            if is_wire_bound_pos A Ar a b r1 e then
              match wire_partner_of A Ar a b r1 e with
              | None => bs :: nil
              | Some e' => bs :: comb_walk n' e'
              end
            else if is_wire_bound_pos A Ar c d r2 e then
              match wire_partner_of A Ar c d r2 e with
              | None => bs :: nil
              | Some e' => bs :: comb_walk n' e'
              end
            else bs :: nil
        end
    end.

  (* A [Some] result of the combined resolution means the walk list ends at a
     position [bl] whose far endpoint is [e] (non-wire-bound by both [r1] and
     [r2]): the walk stopped at [bl] because [e] is not a wire-bound port of
     either rule. *)
  Lemma comb_walk_reaches_last (n : nat) :
    forall bs e : port_ref,
    comb_resolve n bs = Some e ->
    exists bl pre, comb_walk n bs = pre ++ bl :: nil
    /\ far_endpoint A N bl = Some e
    /\ is_wire_bound_pos A Ar a b r1 e = false
    /\ is_wire_bound_pos A Ar c d r2 e = false.
  Proof.
    induction n as [|n' IHn']; intros bs e H.
    - simpl in H. inversion H.
    - simpl in H.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      + destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        * (* f r1-wire-bound: the walk continues to the r1 wire partner *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* Some fp *)
            apply IHn' in H as [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
            exists bl, (bs :: pre).
            split.
            { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hwp1. simpl.
              rewrite Hwalk. reflexivity. }
            { exact (conj Hfe_bl (conj Hnb1 Hnb2)). } }
          { (* None *)
            inversion H. }
        * (* f not r1-wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* f r2-wire-bound: the walk continues to the r2 wire partner *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* Some fp *)
              apply IHn' in H as [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
              exists bl, (bs :: pre).
              split.
              { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
                rewrite Hwp2. simpl. rewrite Hwalk. reflexivity. }
              { exact (conj Hfe_bl (conj Hnb1 Hnb2)). } }
            { (* None *)
              inversion H. } }
          { (* f non-wire-bound by both: the walk stops at [bs], returning [f] *)
            change (Some f = Some e) in H.
            injection H as He. subst e.
            exists bs, nil.
            split.
            { simpl. rewrite Hfe. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
              reflexivity. }
            { exact (conj Hfe (conj Hib1 Hib2)). } }
      + inversion H.
  Qed.

  (* A non-empty [comb_walk] list starts at its start port. *)
  Lemma comb_walk_head (n : nat) :
    forall (bs : port_ref) (l : list port_ref) (H : comb_walk n bs = l)
           (Hnl : l <> nil) (x : port_ref) (rest : list port_ref),
      l = x :: rest -> x = bs.
  Proof.
    induction n as [|n' IHn']; intros bs l H Hnl x rest Hlr.
    - (* [n = 0]: [comb_walk 0 bs = nil] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold comb_walk in Hcomb. simpl in Hcomb.
      inversion Hcomb.
    - (* [n = S n'] *)
      pose proof (eq_trans H Hlr) as Hcomb.
      unfold comb_walk in Hcomb. cbn in Hcomb.
      destruct (far_endpoint A N bs) as [f|] eqn:Hfe.
      { (* far endpoint present: [Some f] *)
        destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
        { (* r1 wire-bound *)
          destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
          { (* walk continues via r1: [Hcomb : bs :: comb_walk n' fp = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. }
          { (* no r1 wire partner: [Hcomb : bs :: nil = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. } }
        { (* r1 not wire-bound *)
          destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
          { (* r2 wire-bound *)
            destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
            { (* walk continues via r2: [Hcomb : bs :: comb_walk n' fp = x :: rest] *)
              injection Hcomb as Hx Hrest. subst x. reflexivity. }
            { (* no r2 wire partner: [Hcomb : bs :: nil = x :: rest] *)
              injection Hcomb as Hx Hrest. subst x. reflexivity. } }
          { (* far endpoint not wire-bound by either: [Hcomb : bs :: nil = x :: rest] *)
            injection Hcomb as Hx Hrest. subst x. reflexivity. } } }
      { (* no far endpoint: [Hcomb : bs :: nil = x :: rest] *)
        injection Hcomb as Hx Hrest. subst x. reflexivity. }
  Qed.

  (* The bridge between the combined resolution and its walk: [comb_resolve n p]
     is [Some e] exactly when the walk from [p] ends at a port [bl] whose far
     endpoint is [e] and [e] is non-wire-bound by both [r1] and [r2]. The forward
     direction is [comb_walk_reaches_last]; the backward direction is a direct
     induction on [n] unfolding both fixpoints in lockstep. *)
  Lemma comb_resolve_from_walk (n : nat) (p : port_ref) :
    forall e : port_ref, comb_resolve n p = Some e <->
      exists bl pre, comb_walk n p = pre ++ bl :: nil
      /\ far_endpoint A N bl = Some e
      /\ is_wire_bound_pos A Ar a b r1 e = false
      /\ is_wire_bound_pos A Ar c d r2 e = false.
  Proof.
    revert p.
    induction n as [|n' IHn'].
    - (* [n = 0]: both sides are empty *)
      intros p e. split.
      + intros H. simpl in H. inversion H.
      + intros [bl [pre [Hwalk [Hfe [Hnb1 Hnb2]]]]].
        unfold comb_walk in Hwalk. simpl in Hwalk.
        destruct pre.
        { inversion Hwalk. }
        { inversion Hwalk. }
    - (* [n = S n'] *)
      intros p e. split.
      + (* forward: [comb_walk_reaches_last] *)
        intros H. exact (comb_walk_reaches_last (S n') p e H).
      + (* backward: direct induction unfolding both fixpoints *)
        intros [bl [pre [Hwalk [Hfe_bl [Hnb1 Hnb2]]]]].
        unfold comb_walk in Hwalk. cbn beta iota in Hwalk.
        destruct (far_endpoint A N p) as [f|] eqn:Hfe_p.
        { (* far endpoint [f]: [comb_walk (S n') p] continues or stops at [f] *)
          destruct (is_wire_bound_pos A Ar a b r1 f) eqn:Hib1.
          { (* r1 wire-bound *)
            destruct (wire_partner_of A Ar a b r1 f) as [fp|] eqn:Hwp1.
            { (* r1 partner [fp]: [comb_walk (S n') p = p :: comb_walk n' fp] *)
              destruct pre as [|x pre'].
              { (* [pre = nil]: [bl = p], so [e = f] is r1-wire-bound, contradicting [Hnb1] *)
                rewrite app_nil_l in Hwalk.
                injection Hwalk as Hpb Hnil2. subst bl.
                pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                injection Hef as He. subst e.
                rewrite Hib1 in Hnb1. inversion Hnb1. }
              { (* [pre = x :: pre']: apply the IH to [fp] *)
                injection Hwalk as Hpx Hrest. subst x.
                simpl. rewrite Hfe_p. simpl. rewrite Hib1. simpl. rewrite Hwp1. simpl.
                apply (proj2 (IHn' fp e)).
                exists bl, pre'.
                exact (conj Hrest (conj Hfe_bl (conj Hnb1 Hnb2))). } }
            { (* r1 partner absent: [comb_walk (S n') p = p :: nil] *)
              destruct pre as [|x pre'].
              { rewrite app_nil_l in Hwalk.
                injection Hwalk as Hbl. subst bl.
                pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                injection Hef as He. subst e.
                rewrite Hib1 in Hnb1. inversion Hnb1. }
              { injection Hwalk as Hpx Htail. subst x.
                destruct pre'.
                { rewrite app_nil_l in Htail. inversion Htail. }
                { inversion Htail. } } } }
          { (* r1 not wire-bound *)
            destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hib2.
            { (* r2 wire-bound *)
              destruct (wire_partner_of A Ar c d r2 f) as [fp|] eqn:Hwp2.
              { (* r2 partner [fp]: [comb_walk (S n') p = p :: comb_walk n' fp] *)
                destruct pre as [|x pre'].
                { (* [pre = nil]: [bl = p], so [e = f] is r2-wire-bound, contradicting [Hnb2] *)
                  rewrite app_nil_l in Hwalk.
                  injection Hwalk as Hpb Hnil2. subst bl.
                  pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                  injection Hef as He. subst e.
                  rewrite Hib2 in Hnb2. inversion Hnb2. }
                { (* [pre = x :: pre']: apply the IH to [fp] *)
                  injection Hwalk as Hpx Hrest. subst x.
                  simpl. rewrite Hfe_p. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
                  rewrite Hwp2. simpl.
                  apply (proj2 (IHn' fp e)).
                  exists bl, pre'.
                  exact (conj Hrest (conj Hfe_bl (conj Hnb1 Hnb2))). } }
              { (* r2 partner absent: [comb_walk (S n') p = p :: nil] *)
                destruct pre as [|x pre'].
                { rewrite app_nil_l in Hwalk.
                  injection Hwalk as Hbl. subst bl.
                  pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                  injection Hef as He. subst e.
                  rewrite Hib2 in Hnb2. inversion Hnb2. }
                { injection Hwalk as Hpx Htail. subst x.
                  destruct pre'.
                  { rewrite app_nil_l in Htail. inversion Htail. }
                  { inversion Htail. } } } }
            { (* neither wire-bound: [comb_walk (S n') p = p :: nil] *)
              destruct pre as [|x pre'].
              { (* [pre = nil]: [bl = p], so [e = f] *)
                rewrite app_nil_l in Hwalk.
                injection Hwalk as Hbl. subst bl.
                pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
                injection Hef as He. subst e.
                simpl. rewrite Hfe_p. simpl. rewrite Hib1. simpl. rewrite Hib2. simpl.
                reflexivity. }
              { (* [pre = x :: pre']: impossible ([comb_walk (S n') p = p :: nil]) *)
                injection Hwalk as Hpx Htail. subst x.
                destruct pre'.
                { rewrite app_nil_l in Htail. inversion Htail. }
                { inversion Htail. } } } } }
        { (* far endpoint absent: [comb_walk (S n') p = p :: nil] *)
          destruct pre as [|x pre'].
          { (* [pre = nil]: [p :: nil = bl :: nil], so [bl = p], contradicting [Hfe_bl] *)
            rewrite app_nil_l in Hwalk.
            injection Hwalk as Hbl. subst bl.
            pose proof (eq_trans (eq_sym Hfe_bl) Hfe_p) as Hef.
            inversion Hef. }
          { (* [pre = x :: pre']: [p :: nil = x :: _], so [nil = pre' ++ bl :: nil] *)
            injection Hwalk as Hpx Htail. subst x.
            destruct pre'.
            { rewrite app_nil_l in Htail. inversion Htail. }
            { inversion Htail. } } }
  Qed.

  (* --- Foundational facts --- *)

  (* A fresh id of [N] is strictly above [sc_M], hence distinct from [a b c d]. *)
  Lemma fresh_id_gt_scM (x : nat) : fresh_id A N x > sc_M.
  Proof.
    unfold fresh_id, sc_M. lia.
  Qed.

  (* [a b c d] are agents of [N], hence bounded by [sc_M]. *)
  Lemma abcd_le_scM (x : nat) (Hx : has_agent A N x) : x <= sc_M.
  Proof.
    exact (agent_id_le_max_agent_id A N x Hx).
  Qed.

  (* [rewire_endpoint ... a1 a2 r] leaves [(x, p)] unchanged when [x] is neither [a1] nor [a2]. *)
  Lemma rewire_endpoint_fixed (a1 a2 : nat) (r : Rule A) (x : nat) (p : nat)
        (Hx1 : x <> a1) (Hx2 : x <> a2) :
    rewire_endpoint A Ar N a1 a2 r (x, p) = (x, p).
  Proof.
    unfold rewire_endpoint.
    destruct (Nat.eqb x a1) eqn:H1.
    - exfalso. apply (proj1 (Nat.eqb_eq x a1)) in H1. apply Hx1. exact H1.
    - destruct (Nat.eqb x a2) eqn:H2.
      + exfalso. apply (proj1 (Nat.eqb_eq x a2)) in H2. apply Hx2. exact H2.
      + reflexivity.
  Qed.

  (* [rewire_endpoint ... a1 a2 r] cannot produce a main port [(t, 0)] with [t <= sc_M]
     unless the input already was [(t, 0)]: a rewired endpoint is a fresh id (> [sc_M]). *)
  Local Lemma rewire_endpoint_t0 (a1 a2 : nat) (r : Rule A) (e : port_ref) (t : nat) (Ht : t <= sc_M) :
    rewire_endpoint A Ar N a1 a2 r e = (t, 0) -> e = (t, 0).
  Proof.
    intros H.
    destruct e as [x p].
    unfold rewire_endpoint in H.
    destruct (Nat.eqb x a1) eqn:Hxa.
    - destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hr.
      + (* in range: [rewire_at_bound] yields either the freshened hand-off
           port or [e] itself (a wire / no connection). *)
        simpl in H.
        unfold rewire_at_bound in H.
        destruct (conn_of_bound A (ru_conn r) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { simpl in H.
            destruct pr as [ia pa].
            change ((fresh_id A N ia, pa) = (t, 0)) in H.
            injection H as Ht0 Hp0.
            unfold fresh_id in Ht0.
            unfold sc_M in Ht.
            lia. }
          { simpl in H. exact H. } }
        { simpl in H. exact H. }
      + simpl in H.
        injection H as Hx Hp0.
        subst x. subst p.
        reflexivity.
    - destruct (Nat.eqb x a2) eqn:Hxb.
      + destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hr.
        * simpl in H.
          unfold rewire_at_bound in H.
          destruct (conn_of_bound A (ru_conn r) (Ar (fst (ru_lhs r)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { simpl in H.
              destruct pr as [ib pb].
              change ((fresh_id A N ib, pb) = (t, 0)) in H.
              injection H as Ht0 Hp0.
              unfold fresh_id in Ht0.
              unfold sc_M in Ht.
              lia. }
            { simpl in H. exact H. } }
          { simpl in H. exact H. }
        * simpl in H.
          injection H as Hx Hp0.
          subst x. subst p.
          reflexivity.
      + simpl in H.
        injection H as Hx Hp0.
        subst x. subst p.
        reflexivity.
  Qed.


  (* Rewiring an endpoint by [r1] (at [a b]) preserves the [r2] (at [c d])
     wire-boundary test: a rewired endpoint is either unchanged or a fresh id
     (strictly above [sc_M] ≥ [c d]), so it is never a [c d] port; a [c d]
     endpoint is fixed. The [cd_ab] variant is symmetric. *)
  Local Lemma rewire_endpoint_pres_wb_ab_cd (e : port_ref) :
    is_wire_bound_pos A Ar c d r2 (rewire_endpoint A Ar N a b r1 e)
      = is_wire_bound_pos A Ar c d r2 e.
  Proof.
    destruct e as [x p].
    unfold rewire_endpoint.
    destruct (Nat.eqb x a) eqn:H1.
    - apply (proj1 (Nat.eqb_eq x a)) in H1. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r1)))) eqn:Hr.
      + simpl.
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r1) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { simpl.
            change (is_wire_bound_pos A Ar c d r2 (fresh_id A N (fst pr), snd pr)
                   = is_wire_bound_pos A Ar c d r2 (a, p)).
            unfold is_wire_bound_pos, bound_pos_of.
            assert (Hfc : Nat.eqb (fresh_id A N (fst pr)) c = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) c)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) c)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
              lia. }
            assert (Hfd : Nat.eqb (fresh_id A N (fst pr)) d = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) d)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) d)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
              lia. }
            assert (Hac_f : Nat.eqb a c = false).
            { apply (not_true_is_false (Nat.eqb a c)).
              intro Heq. apply (proj1 (Nat.eqb_eq a c)) in Heq.
              apply Hca. symmetry. exact Heq. }
            assert (Had_f : Nat.eqb a d = false).
            { apply (not_true_is_false (Nat.eqb a d)).
              intro Heq. apply (proj1 (Nat.eqb_eq a d)) in Heq.
              apply Hda. symmetry. exact Heq. }
            rewrite Hfc, Hfd, Hac_f, Had_f.
            simpl.
            reflexivity. }
          { simpl. reflexivity. } }
        { simpl. reflexivity. }
      + simpl. reflexivity.
    - destruct (Nat.eqb x b) eqn:H2.
      + apply (proj1 (Nat.eqb_eq x b)) in H2. subst x.
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r1)))) eqn:Hr.
        * simpl.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r1) (Ar (fst (ru_lhs r1)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { simpl.
              change (is_wire_bound_pos A Ar c d r2 (fresh_id A N (fst pr), snd pr)
                     = is_wire_bound_pos A Ar c d r2 (b, p)).
              unfold is_wire_bound_pos, bound_pos_of.
              assert (Hfc : Nat.eqb (fresh_id A N (fst pr)) c = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) c)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) c)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
                lia. }
              assert (Hfd : Nat.eqb (fresh_id A N (fst pr)) d = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) d)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) d)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
                lia. }
              assert (Hbc_f : Nat.eqb b c = false).
              { apply (not_true_is_false (Nat.eqb b c)).
                intro Heq. apply (proj1 (Nat.eqb_eq b c)) in Heq.
                apply Hcb. symmetry. exact Heq. }
              assert (Hbd_f : Nat.eqb b d = false).
              { apply (not_true_is_false (Nat.eqb b d)).
                intro Heq. apply (proj1 (Nat.eqb_eq b d)) in Heq.
                apply Hdb. symmetry. exact Heq. }
              rewrite Hfc, Hfd, Hbc_f, Hbd_f.
              simpl.
              reflexivity. }
            { simpl. reflexivity. } }
          { simpl. reflexivity. }
        * simpl. reflexivity.
      + simpl. reflexivity.
  Qed.
  Local Lemma rewire_endpoint_pres_wb_cd_ab (e : port_ref) :
    is_wire_bound_pos A Ar a b r1 (rewire_endpoint A Ar N c d r2 e)
      = is_wire_bound_pos A Ar a b r1 e.
  Proof.
    destruct e as [x p].
    unfold rewire_endpoint.
    destruct (Nat.eqb x c) eqn:H1.
    - apply (proj1 (Nat.eqb_eq x c)) in H1. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r2)))) eqn:Hr.
      + simpl.
        unfold rewire_at_bound.
        destruct (conn_of_bound A (ru_conn r2) (p - 1)) as [hc|].
        { destruct (handoff_port A hc) as [pr|].
          { simpl.
            change (is_wire_bound_pos A Ar a b r1 (fresh_id A N (fst pr), snd pr)
                   = is_wire_bound_pos A Ar a b r1 (c, p)).
            unfold is_wire_bound_pos, bound_pos_of.
            assert (Hfa : Nat.eqb (fresh_id A N (fst pr)) a = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) a)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) a)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
              lia. }
            assert (Hfb : Nat.eqb (fresh_id A N (fst pr)) b = false).
            { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) b)).
              intro Heq.
              apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) b)) in Heq.
              assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
              assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
              lia. }
            assert (Hca_f : Nat.eqb c a = false).
            { apply (not_true_is_false (Nat.eqb c a)).
              intro Heq. apply (proj1 (Nat.eqb_eq c a)) in Heq.
              apply Hac. symmetry. exact Heq. }
            assert (Hcb_f : Nat.eqb c b = false).
            { apply (not_true_is_false (Nat.eqb c b)).
              intro Heq. apply (proj1 (Nat.eqb_eq c b)) in Heq.
              apply Hbc. symmetry. exact Heq. }
            rewrite Hfa, Hfb, Hca_f, Hcb_f.
            simpl.
            reflexivity. }
          { simpl. reflexivity. } }
        { simpl. reflexivity. }
      + simpl. reflexivity.
    - destruct (Nat.eqb x d) eqn:H2.
      + apply (proj1 (Nat.eqb_eq x d)) in H2. subst x.
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r2)))) eqn:Hr.
        * simpl.
          unfold rewire_at_bound.
          destruct (conn_of_bound A (ru_conn r2) (Ar (fst (ru_lhs r2)) + (p - 1))) as [hc|].
          { destruct (handoff_port A hc) as [pr|].
            { simpl.
              change (is_wire_bound_pos A Ar a b r1 (fresh_id A N (fst pr), snd pr)
                     = is_wire_bound_pos A Ar a b r1 (d, p)).
              unfold is_wire_bound_pos, bound_pos_of.
              assert (Hfa : Nat.eqb (fresh_id A N (fst pr)) a = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) a)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) a)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
                lia. }
              assert (Hfb : Nat.eqb (fresh_id A N (fst pr)) b = false).
              { apply (not_true_is_false (Nat.eqb (fresh_id A N (fst pr)) b)).
                intro Heq.
                apply (proj1 (Nat.eqb_eq (fresh_id A N (fst pr)) b)) in Heq.
                assert (Hgt : fresh_id A N (fst pr) > sc_M). { exact (fresh_id_gt_scM (fst pr)). }
                assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
                lia. }
              assert (Hda_f : Nat.eqb d a = false).
              { apply (not_true_is_false (Nat.eqb d a)).
                intro Heq. apply (proj1 (Nat.eqb_eq d a)) in Heq.
                apply Had. symmetry. exact Heq. }
              assert (Hdb_f : Nat.eqb d b = false).
              { apply (not_true_is_false (Nat.eqb d b)).
                intro Heq. apply (proj1 (Nat.eqb_eq d b)) in Heq.
                apply Hbd. symmetry. exact Heq. }
              rewrite Hfa, Hfb, Hda_f, Hdb_f.
              simpl.
              reflexivity. }
            { simpl. reflexivity. } }
          { simpl. reflexivity. }
        * simpl. reflexivity.
      + simpl. reflexivity.
  Qed.

  (* [rw1] preserves the [r2] wire-boundary test (and [rw2'] the [r1] one). *)
  Local Lemma rw1_pres_wb2 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar c d r2 (rw1 l) = link_incident_wire_bound A Ar c d r2 l.
  Proof.
    unfold rw1, rewire_link, link_incident_wire_bound.
    f_equal.
    - exact (rewire_endpoint_pres_wb_ab_cd (fst l)).
    - exact (rewire_endpoint_pres_wb_ab_cd (snd l)).
  Qed.
  Local Lemma rw2'_pres_wb1 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar a b r1 (rw2' l) = link_incident_wire_bound A Ar a b r1 l.
  Proof.
    unfold rw2', rewire_link, link_incident_wire_bound.
    f_equal.
    - exact (rewire_endpoint_pres_wb_cd_ab (fst l)).
    - exact (rewire_endpoint_pres_wb_cd_ab (snd l)).
  Qed.

  (* [rewire_endpoint ... a b r1] cannot produce [(c, 0)] or [(d, 0)] unless the
     input already was that port: a rewired endpoint carries a fresh id (> [sc_M]),
     while [c] and [d] are bounded by [sc_M]. *)
  Local Lemma rw1_fixes_c0 (e : port_ref) :
    rewire_endpoint A Ar N a b r1 e = (c, 0) -> e = (c, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 a b r1 e c (abcd_le_scM c Hc)) in H.
    exact H.
  Qed.
  Local Lemma rw1_fixes_d0 (e : port_ref) :
    rewire_endpoint A Ar N a b r1 e = (d, 0) -> e = (d, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 a b r1 e d (abcd_le_scM d Hd)) in H.
    exact H.
  Qed.

  (* A link with [is_main_main_link c d l = true] has both [(c, 0)] and [(d, 0)] as endpoints. *)
  Lemma mm_cd_endpoints (l : port_ref * port_ref) (H : is_main_main_link c d l = true) :
    link_end l (c, 0) /\ link_end l (d, 0).
  Proof.
    destruct l as [[x u] [y v]].
    unfold is_main_main_link in H.
    simpl in H.
    destruct (Nat.eqb x c) eqn:Hxc.
    - (* x = c: the first disjunct holds *)
      apply (proj1 (Nat.eqb_eq x c)) in Hxc.
      assert (Hxd : Nat.eqb x d = false).
      { destruct (Nat.eqb x d) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq x d)) in Hb.
          change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
          apply (proj1 Hap_cd).
          rewrite Hxc in Hb.
          exact Hb.
        - reflexivity. }
      rewrite Hxd in H.
      simpl in H.
      { destruct (Nat.eqb u 0) eqn:Hu0.
        - destruct (Nat.eqb y d) eqn:Hyd.
          + destruct (Nat.eqb v 0) eqn:Hv0.
            * { split.
                - left.
                  apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                  subst x. subst u.
                  reflexivity.
                - right.
                  apply (proj1 (Nat.eqb_eq y d)) in Hyd.
                  apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                  subst y. subst v.
                  reflexivity. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
    - (* x <> c: the second disjunct holds *)
      simpl in H.
      { destruct (Nat.eqb x d) eqn:Hxd.
        - destruct (Nat.eqb u 0) eqn:Hu0.
          + destruct (Nat.eqb y c) eqn:HyC.
            * { destruct (Nat.eqb v 0) eqn:Hv0.
                + split.
                  - right.
                    apply (proj1 (Nat.eqb_eq y c)) in HyC.
                    apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                    subst y. subst v.
                    reflexivity.
                  - left.
                    apply (proj1 (Nat.eqb_eq x d)) in Hxd.
                    apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                    subst x. subst u.
                    reflexivity.
                + exfalso. simpl in H. discriminate H. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
  Qed.

  (* [rewire_endpoint ... c d r2] cannot produce [(a, 0)] or [(b, 0)] unless the
     input already was that port (symmetric to [rw1_fixes_c0]/[rw1_fixes_d0]). *)
  Local Lemma rw2'_fixes_a0 (e : port_ref) :
    rewire_endpoint A Ar N c d r2 e = (a, 0) -> e = (a, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 c d r2 e a (abcd_le_scM a Ha)) in H.
    exact H.
  Qed.
  Local Lemma rw2'_fixes_b0 (e : port_ref) :
    rewire_endpoint A Ar N c d r2 e = (b, 0) -> e = (b, 0).
  Proof.
    intro H.
    apply (rewire_endpoint_t0 c d r2 e b (abcd_le_scM b Hb)) in H.
    exact H.
  Qed.

  (* A link with [is_main_main_link a b l = true] has both [(a, 0)] and [(b, 0)]
     as endpoints (symmetric to [mm_cd_endpoints]). *)
  Lemma mm_ab_endpoints (l : port_ref * port_ref) (H : is_main_main_link a b l = true) :
    link_end l (a, 0) /\ link_end l (b, 0).
  Proof.
    destruct l as [[x u] [y v]].
    unfold is_main_main_link in H.
    simpl in H.
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a: the first disjunct holds *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa.
      assert (Hxb : Nat.eqb x b = false).
      { destruct (Nat.eqb x b) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq x b)) in Hb.
          change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
          apply (proj1 Hap_ab).
          rewrite Hxa in Hb.
          exact Hb.
        - reflexivity. }
      rewrite Hxb in H.
      simpl in H.
      { destruct (Nat.eqb u 0) eqn:Hu0.
        - destruct (Nat.eqb y b) eqn:Hyb.
          + destruct (Nat.eqb v 0) eqn:Hv0.
            * { split.
                - left.
                  apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                  subst x. subst u.
                  reflexivity.
                - right.
                  apply (proj1 (Nat.eqb_eq y b)) in Hyb.
                  apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                  subst y. subst v.
                  reflexivity. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
    - (* x <> a: the second disjunct holds *)
      simpl in H.
      { destruct (Nat.eqb x b) eqn:Hxb.
        - destruct (Nat.eqb u 0) eqn:Hu0.
          + destruct (Nat.eqb y a) eqn:HyA.
            * { destruct (Nat.eqb v 0) eqn:Hv0.
                + split.
                  - right.
                    apply (proj1 (Nat.eqb_eq y a)) in HyA.
                    apply (proj1 (Nat.eqb_eq v 0)) in Hv0.
                    subst y. subst v.
                    reflexivity.
                  - left.
                    apply (proj1 (Nat.eqb_eq x b)) in Hxb.
                    apply (proj1 (Nat.eqb_eq u 0)) in Hu0.
                    subst x. subst u.
                    reflexivity.
                + exfalso. simpl in H. discriminate H. }
            * exfalso. simpl in H. discriminate H.
          + exfalso. simpl in H. discriminate H.
        - exfalso. simpl in H. discriminate H. }
  Qed.

  (* The main–main tests compute to [true] on the two concrete orientations
     (the [eqb]s on the variable agents [c d] / [a b] do not compute, so the
     equalities are proved by [Nat.eqb_eq] and the disjointness). *)
  Local Lemma mm_cd_true_concrete :
    is_main_main_link c d ((c, 0), (d, 0)) = true
    /\ is_main_main_link c d ((d, 0), (c, 0)) = true.
  Proof.
    split.
    - unfold is_main_main_link. simpl.
      assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
      assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
      assert (Hcd_f : Nat.eqb c d = false).
      { destruct (Nat.eqb c d) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq c d)) in Hb.
          change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
          apply (proj1 Hap_cd). exact Hb.
        - reflexivity. }
      rewrite Hcc, Hdd, Hcd_f.
      simpl.
      reflexivity.
    - unfold is_main_main_link. simpl.
      assert (Hcc : Nat.eqb c c = true). { apply (proj2 (Nat.eqb_eq c c)). reflexivity. }
      assert (Hdd : Nat.eqb d d = true). { apply (proj2 (Nat.eqb_eq d d)). reflexivity. }
      assert (Hdc_f : Nat.eqb d c = false).
      { destruct (Nat.eqb d c) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq d c)) in Hb.
          change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
          apply (proj1 Hap_cd). symmetry. exact Hb.
        - reflexivity. }
      rewrite Hcc, Hdd, Hdc_f.
      simpl.
      reflexivity.
  Qed.

  Local Lemma mm_ab_true_concrete :
    is_main_main_link a b ((a, 0), (b, 0)) = true
    /\ is_main_main_link a b ((b, 0), (a, 0)) = true.
  Proof.
    split.
    - unfold is_main_main_link. simpl.
      assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
      assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
      assert (Hab_f : Nat.eqb a b = false).
      { destruct (Nat.eqb a b) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq a b)) in Hb.
          change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
          apply (proj1 Hap_ab). exact Hb.
        - reflexivity. }
      rewrite Haa, Hbb, Hab_f.
      simpl.
      reflexivity.
    - unfold is_main_main_link. simpl.
      assert (Haa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
      assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
      assert (Hba_f : Nat.eqb b a = false).
      { destruct (Nat.eqb b a) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hb.
          change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
          apply (proj1 Hap_ab). symmetry. exact Hb.
        - reflexivity. }
      rewrite Haa, Hbb, Hba_f.
      simpl.
      reflexivity.
  Qed.

  (* --- [rw1] preserves the [c d] main–main test --- *)

  (* If [rw1 l] is the [c d] main–main link, so is [l]: each endpoint of [rw1 l]
     is either the original endpoint or a fresh id (> [sc_M]), and [c d] are
     bounded by [sc_M]. *)
  Local Lemma rw1_mm_cd_true (l : port_ref * port_ref) :
    is_main_main_link c d (rw1 l) = true -> is_main_main_link c d l = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    set (e1 := rewire_endpoint A Ar N a b r1 (x, u)).
    set (e2 := rewire_endpoint A Ar N a b r1 (y, v)).
    change (is_main_main_link c d (e1, e2) = true) in H.
    assert (Hep : link_end (e1, e2) (c, 0) /\ link_end (e1, e2) (d, 0)).
    { exact (mm_cd_endpoints (e1, e2) H). }
    destruct Hep as [Hc0 Hd0].
    destruct Hc0 as [Hcf|Hcs].
    - (* e1 = (c, 0) *)
      assert (Hxf : (x, u) = (c, 0)).
      { exact (rw1_fixes_c0 (x, u) Hcf). }
      destruct Hd0 as [Hdf|Hds].
      + (* e1 = (d, 0) as well: forces [c = d]. *)
        assert (Hxd : (x, u) = (d, 0)).
        { exact (rw1_fixes_d0 (x, u) Hdf). }
        exfalso.
        rewrite Hxf in Hxd.
        injection Hxd as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
      + (* e2 = (d, 0): [l] is the [c d] main–main link. *)
        assert (Hys : (y, v) = (d, 0)).
        { exact (rw1_fixes_d0 (y, v) Hds). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj1 mm_cd_true_concrete).
    - (* e2 = (c, 0) *)
      assert (Hys : (y, v) = (c, 0)).
      { exact (rw1_fixes_c0 (y, v) Hcs). }
      destruct Hd0 as [Hdf|Hds].
      + (* e1 = (d, 0): [l] is the [c d] main–main link (swapped). *)
        assert (Hxf : (x, u) = (d, 0)).
        { exact (rw1_fixes_d0 (x, u) Hdf). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj2 mm_cd_true_concrete).
      + (* e2 = (d, 0) as well: forces [c = d]. *)
        assert (Hyd : (y, v) = (d, 0)).
        { exact (rw1_fixes_d0 (y, v) Hds). }
        exfalso.
        rewrite Hys in Hyd.
        injection Hyd as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
  Qed.

  (* If [l] is the [c d] main–main link, so is [rw1 l]: [c d] are neither [a]
     nor [b], so [rw1] fixes both endpoints. *)
  Local Lemma rw1_mm_cd_false (l : port_ref * port_ref) :
    is_main_main_link c d l = true -> is_main_main_link c d (rw1 l) = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    assert (Hep : link_end ((x, u), (y, v)) (c, 0) /\ link_end ((x, u), (y, v)) (d, 0)).
    { exact (mm_cd_endpoints ((x, u), (y, v)) H). }
    destruct Hep as [Hc0 Hd0].
    destruct Hc0 as [Hcf|Hcs].
    - (* (x, u) = (c, 0) *)
      injection Hcf as Hx Hu.
      subst x. subst u.
      destruct Hd0 as [Hdf|Hds].
      + (* (c, 0) = (d, 0): impossible. *)
        exfalso.
        injection Hdf as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
      + (* (y, v) = (d, 0): [rw1] fixes both endpoints, so [rw1 l = l]. *)
        injection Hds as Hy Hv.
        subst y. subst v.
        assert (Hrw : rw1 ((c, 0), (d, 0)) = ((c, 0), (d, 0))).
        { unfold rw1, rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed a b r1 c 0 Hca Hcb).
          - exact (rewire_endpoint_fixed a b r1 d 0 Hda Hdb). }
        exact (eq_trans (f_equal (is_main_main_link c d) Hrw)
                        (proj1 mm_cd_true_concrete)).
    - (* (y, v) = (c, 0) *)
      injection Hcs as Hy Hv.
      subst y. subst v.
      destruct Hd0 as [Hdf|Hds].
      + (* (x, u) = (d, 0): [rw1] fixes both endpoints, so [rw1 l = l]. *)
        injection Hdf as Hx Hu.
        subst x. subst u.
        assert (Hrw : rw1 ((d, 0), (c, 0)) = ((d, 0), (c, 0))).
        { unfold rw1, rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed a b r1 d 0 Hda Hdb).
          - exact (rewire_endpoint_fixed a b r1 c 0 Hca Hcb). }
        exact (eq_trans (f_equal (is_main_main_link c d) Hrw)
                        (proj2 mm_cd_true_concrete)).
      + (* (c, 0) = (d, 0): impossible. *)
        exfalso.
        injection Hds as Hcd.
        change (c <> d /\ has_agent A N c /\ has_agent A N d /\ has_link A N (c, 0) (d, 0)) in Hap_cd.
        apply (proj1 Hap_cd).
        exact Hcd.
  Qed.

  Local Lemma rw1_pres_mm_cd (l : port_ref * port_ref) :
    is_main_main_link c d (rw1 l) = is_main_main_link c d l.
  Proof.
    destruct (is_main_main_link c d (rw1 l)) eqn:H1.
    - destruct (is_main_main_link c d l) eqn:H2.
      + reflexivity.
      + exfalso.
        apply (rw1_mm_cd_true l) in H1.
        rewrite H1 in H2.
        discriminate H2.
    - destruct (is_main_main_link c d l) eqn:H2.
      + exfalso.
        apply (rw1_mm_cd_false l) in H2.
        rewrite H2 in H1.
        discriminate H1.
      + reflexivity.
  Qed.

  (* The symmetric facts for [rw2'] and the [a b] main–main test. *)

  Local Lemma rw2'_mm_ab_true (l : port_ref * port_ref) :
    is_main_main_link a b (rw2' l) = true -> is_main_main_link a b l = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    set (e1 := rewire_endpoint A Ar N c d r2 (x, u)).
    set (e2 := rewire_endpoint A Ar N c d r2 (y, v)).
    change (is_main_main_link a b (e1, e2) = true) in H.
    assert (Hep : link_end (e1, e2) (a, 0) /\ link_end (e1, e2) (b, 0)).
    { exact (mm_ab_endpoints (e1, e2) H). }
    destruct Hep as [Ha0 Hb0].
    destruct Ha0 as [Haf|Has].
    - (* e1 = (a, 0) *)
      assert (Hxf : (x, u) = (a, 0)).
      { exact (rw2'_fixes_a0 (x, u) Haf). }
      destruct Hb0 as [Hbf|Hbs].
      + (* e1 = (b, 0) as well: forces [a = b]. *)
        assert (Hxb : (x, u) = (b, 0)).
        { exact (rw2'_fixes_b0 (x, u) Hbf). }
        exfalso.
        rewrite Hxf in Hxb.
        injection Hxb as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
      + (* e2 = (b, 0): [l] is the [a b] main–main link. *)
        assert (Hys : (y, v) = (b, 0)).
        { exact (rw2'_fixes_b0 (y, v) Hbs). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj1 mm_ab_true_concrete).
    - (* e2 = (a, 0) *)
      assert (Hys : (y, v) = (a, 0)).
      { exact (rw2'_fixes_a0 (y, v) Has). }
      destruct Hb0 as [Hbf|Hbs].
      + (* e1 = (b, 0): [l] is the [a b] main–main link (swapped). *)
        assert (Hxf : (x, u) = (b, 0)).
        { exact (rw2'_fixes_b0 (x, u) Hbf). }
        injection Hxf as Hx Hu.
        subst x. subst u.
        injection Hys as Hy Hv.
        subst y. subst v.
        exact (proj2 mm_ab_true_concrete).
      + (* e2 = (b, 0) as well: forces [a = b]. *)
        assert (Hyb : (y, v) = (b, 0)).
        { exact (rw2'_fixes_b0 (y, v) Hbs). }
        exfalso.
        rewrite Hys in Hyb.
        injection Hyb as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
  Qed.

  Local Lemma rw2'_mm_ab_false (l : port_ref * port_ref) :
    is_main_main_link a b l = true -> is_main_main_link a b (rw2' l) = true.
  Proof.
    intro H.
    destruct l as [[x u] [y v]].
    assert (Hep : link_end ((x, u), (y, v)) (a, 0) /\ link_end ((x, u), (y, v)) (b, 0)).
    { exact (mm_ab_endpoints ((x, u), (y, v)) H). }
    destruct Hep as [Ha0 Hb0].
    destruct Ha0 as [Haf|Has].
    - (* (x, u) = (a, 0) *)
      injection Haf as Hx Hu.
      subst x. subst u.
      destruct Hb0 as [Hbf|Hbs].
      + (* (a, 0) = (b, 0): impossible. *)
        exfalso.
        injection Hbf as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
      + (* (y, v) = (b, 0): [rw2'] fixes both endpoints, so [rw2' l = l]. *)
        injection Hbs as Hy Hv.
        subst y. subst v.
        assert (Hrw : rw2' ((a, 0), (b, 0)) = ((a, 0), (b, 0))).
        { unfold rw2', rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed c d r2 a 0 Hac Had).
          - exact (rewire_endpoint_fixed c d r2 b 0 Hbc Hbd). }
        exact (eq_trans (f_equal (is_main_main_link a b) Hrw)
                        (proj1 mm_ab_true_concrete)).
    - (* (y, v) = (a, 0) *)
      injection Has as Hy Hv.
      subst y. subst v.
      destruct Hb0 as [Hbf|Hbs].
      + (* (x, u) = (b, 0): [rw2'] fixes both endpoints, so [rw2' l = l]. *)
        injection Hbf as Hx Hu.
        subst x. subst u.
        assert (Hrw : rw2' ((b, 0), (a, 0)) = ((b, 0), (a, 0))).
        { unfold rw2', rewire_link.
          f_equal.
          - exact (rewire_endpoint_fixed c d r2 b 0 Hbc Hbd).
          - exact (rewire_endpoint_fixed c d r2 a 0 Hac Had). }
        exact (eq_trans (f_equal (is_main_main_link a b) Hrw)
                        (proj2 mm_ab_true_concrete)).
      + (* (a, 0) = (b, 0): impossible. *)
        exfalso.
        injection Hbs as Hab.
        change (a <> b /\ has_agent A N a /\ has_agent A N b /\ has_link A N (a, 0) (b, 0)) in Hap_ab.
        apply (proj1 Hap_ab).
        exact Hab.
  Qed.

  Local Lemma rw2'_pres_mm_ab (l : port_ref * port_ref) :
    is_main_main_link a b (rw2' l) = is_main_main_link a b l.
  Proof.
    destruct (is_main_main_link a b (rw2' l)) eqn:H1.
    - destruct (is_main_main_link a b l) eqn:H2.
      + reflexivity.
      + exfalso.
        apply (rw2'_mm_ab_true l) in H1.
        rewrite H1 in H2.
        discriminate H2.
    - destruct (is_main_main_link a b l) eqn:H2.
      + exfalso.
        apply (rw2'_mm_ab_false l) in H2.
        rewrite H2 in H1.
        discriminate H1.
      + reflexivity.
  Qed.

  (* ========================================================================== *)
  (* Stage 5 (cont.): fresh-link facts and filter machinery.                    *)
  (* ========================================================================== *)

  (* Pointwise equality on the elements of [l] implies equality of the maps
     (the [port_ref * port_ref] analogue of [map_ptw]). *)
  Lemma map_ptw_link
      (f g : port_ref * port_ref -> port_ref * port_ref) (l : list (port_ref * port_ref)) :
    (forall x, In x l -> f x = g x) -> map f l = map g l.
  Proof.
    induction l as [|h t IH]; intros Hpt; simpl.
    - reflexivity.
    - assert (Hh : f h = g h). { exact (Hpt h (in_eq h t)). }
      rewrite Hh.
      assert (Ht : forall x, In x t -> f x = g x).
      { intros x Hx. exact (Hpt x (in_cons h x t Hx)). }
      rewrite (IH Ht). reflexivity.
  Qed.

  (* [rw2] fixes the fresh links of [r1] (relative to [N]): their agent ids are
     fresh ids of [N] (> [sc_M]), hence distinct from [c d]. *)
  Local Lemma rw2_fresh_fixed (x p : nat) :
    rewire_endpoint A Ar sc_N1 c d r2 (fresh_id A N x, p) = (fresh_id A N x, p).
  Proof.
    assert (Hc_le : c <= sc_M). { exact (abcd_le_scM c Hc). }
    assert (Hd_le : d <= sc_M). { exact (abcd_le_scM d Hd). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold rewire_endpoint.
    destruct (Nat.eqb (fresh_id A N x) c) eqn:H1.
    - exfalso.
      apply (proj1 (Nat.eqb_eq (fresh_id A N x) c)) in H1.
      unfold fresh_id, sc_M in H1, Hgt, Hc_le.
      lia.
    - destruct (Nat.eqb (fresh_id A N x) d) eqn:H2.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N x) d)) in H2.
        unfold fresh_id, sc_M in H2, Hgt, Hd_le.
        lia.
      + reflexivity.
  Qed.

  (* [rw1'] fixes the fresh links of [r2] (relative to [N]): their agent ids are
     fresh ids of [N] (> [sc_M]), hence distinct from [a b]. *)
  Local Lemma rw1'_fresh_fixed (x p : nat) :
    rewire_endpoint A Ar sc_N2 a b r1 (fresh_id A N x, p) = (fresh_id A N x, p).
  Proof.
    assert (Ha_le : a <= sc_M). { exact (abcd_le_scM a Ha). }
    assert (Hb_le : b <= sc_M). { exact (abcd_le_scM b Hb). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold rewire_endpoint.
    destruct (Nat.eqb (fresh_id A N x) a) eqn:H1.
    - exfalso.
      apply (proj1 (Nat.eqb_eq (fresh_id A N x) a)) in H1.
      unfold fresh_id, sc_M in H1, Hgt, Ha_le.
      lia.
    - destruct (Nat.eqb (fresh_id A N x) b) eqn:H2.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N x) b)) in H2.
        unfold fresh_id, sc_M in H2, Hgt, Hb_le.
        lia.
      + reflexivity.
  Qed.

  (* [rw2] is the identity on the fresh links of [r1] (elementwise). *)
  Local Lemma rw2_fixes_fl1_elem (l : port_ref * port_ref) :
    rw2 ((freshen_pr A N (fst l), freshen_pr A N (snd l)))
      = (freshen_pr A N (fst l), freshen_pr A N (snd l)).
  Proof.
    unfold rw2, rewire_link.
    destruct l as [[x u] [y v]].
    simpl.
    f_equal.
    - exact (rw2_fresh_fixed x u).
    - exact (rw2_fresh_fixed y v).
  Qed.

  Local Lemma map_rw2_fl1_gen (L : list (port_ref * port_ref)) :
    map rw2 (map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : rw2 ((freshen_pr A N (fst h), freshen_pr A N (snd h)))
               = (freshen_pr A N (fst h), freshen_pr A N (snd h))).
      { exact (rw2_fixes_fl1_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_rw2_fl1 : map rw2 fl1 = fl1.
  Proof.
    unfold fl1.
    exact (map_rw2_fl1_gen (nt_links (ru_rhs r1))).
  Qed.

  (* [rw1'] is the identity on the fresh links of [r2] (elementwise). *)
  Local Lemma rw1'_fixes_fl2_elem (l : port_ref * port_ref) :
    rw1' ((freshen_pr A N (fst l), freshen_pr A N (snd l)))
      = (freshen_pr A N (fst l), freshen_pr A N (snd l)).
  Proof.
    unfold rw1', rewire_link.
    destruct l as [[x u] [y v]].
    simpl.
    f_equal.
    - exact (rw1'_fresh_fixed x u).
    - exact (rw1'_fresh_fixed y v).
  Qed.

  Local Lemma map_rw1'_fl2_gen (L : list (port_ref * port_ref)) :
    map rw1' (map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             (freshen_pr A N (fst l), freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : rw1' ((freshen_pr A N (fst h), freshen_pr A N (snd h)))
               = (freshen_pr A N (fst h), freshen_pr A N (snd h))).
      { exact (rw1'_fixes_fl2_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_rw1'_fl2 : map rw1' fl2 = fl2.
  Proof.
    unfold fl2.
    exact (map_rw1'_fl2_gen (nt_links (ru_rhs r2))).
  Qed.

  (* A fresh link of [r1] is never the [c d] main–main link: both endpoint agent
     ids are fresh ids of [N] (> [sc_M]), while [c d] are bounded by [sc_M]. *)
  Local Lemma fl1_mm_cd_false (x y p q : nat) :
    is_main_main_link c d ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    assert (Hc_le : c <= sc_M). { exact (abcd_le_scM c Hc). }
    assert (Hd_le : d <= sc_M). { exact (abcd_le_scM d Hd). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold is_main_main_link. simpl.
    assert (Hxc : Nat.eqb (fresh_id A N x) c = false).
    { destruct (Nat.eqb (fresh_id A N x) c) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) c)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Hc_le. lia.
      - reflexivity. }
    assert (Hxd : Nat.eqb (fresh_id A N x) d = false).
    { destruct (Nat.eqb (fresh_id A N x) d) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) d)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Hd_le. lia.
      - reflexivity. }
    rewrite Hxc, Hxd.
    simpl.
    reflexivity.
  Qed.

  (* A fresh link of [r2] is never the [a b] main–main link (symmetric). *)
  Local Lemma fl2_mm_ab_false (x y p q : nat) :
    is_main_main_link a b ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    assert (Ha_le : a <= sc_M). { exact (abcd_le_scM a Ha). }
    assert (Hb_le : b <= sc_M). { exact (abcd_le_scM b Hb). }
    assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
    unfold is_main_main_link. simpl.
    assert (Hxa : Nat.eqb (fresh_id A N x) a = false).
    { destruct (Nat.eqb (fresh_id A N x) a) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) a)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Ha_le. lia.
      - reflexivity. }
    assert (Hxb : Nat.eqb (fresh_id A N x) b = false).
    { destruct (Nat.eqb (fresh_id A N x) b) eqn:Hb.
      - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) b)) in Hb.
        unfold fresh_id, sc_M in Hb, Hgt, Hb_le. lia.
      - reflexivity. }
    rewrite Hxa, Hxb.
    simpl.
    reflexivity.
  Qed.

  (* A fresh link of [r1] is never incident to a [c d] wire-boundary port: both
     endpoint agent ids are fresh ids of [N] (> [sc_M]), while [c d] are bounded
     by [sc_M], so neither endpoint is a [c d] boundary port. *)
  Local Lemma fl1_wb2_false (x y p q : nat) :
    link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    unfold link_incident_wire_bound.
    change (is_wire_bound_pos A Ar c d r2 (fresh_id A N x, p)
            || is_wire_bound_pos A Ar c d r2 (fresh_id A N y, q) = false).
    assert (H1 : is_wire_bound_pos A Ar c d r2 (fresh_id A N x, p) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hxc : Nat.eqb (fresh_id A N x) c = false).
      { destruct (Nat.eqb (fresh_id A N x) c) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) c)) in Hb.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
          lia.
        - reflexivity. }
      assert (Hxd : Nat.eqb (fresh_id A N x) d = false).
      { destruct (Nat.eqb (fresh_id A N x) d) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) d)) in Hb.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
          lia.
        - reflexivity. }
      rewrite Hxc, Hxd. simpl. reflexivity. }
    assert (H2 : is_wire_bound_pos A Ar c d r2 (fresh_id A N y, q) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hyc : Nat.eqb (fresh_id A N y) c = false).
      { destruct (Nat.eqb (fresh_id A N y) c) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) c)) in Hb.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HcM : c <= sc_M). { exact (abcd_le_scM c Hc). }
          lia.
        - reflexivity. }
      assert (Hyd : Nat.eqb (fresh_id A N y) d = false).
      { destruct (Nat.eqb (fresh_id A N y) d) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) d)) in Hb.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HdM : d <= sc_M). { exact (abcd_le_scM d Hd). }
          lia.
        - reflexivity. }
      rewrite Hyc, Hyd. simpl. reflexivity. }
    rewrite H1, H2. simpl. reflexivity.
  Qed.

  (* A fresh link of [r2] is never incident to an [a b] wire-boundary port
     (symmetric). *)
  Local Lemma fl2_wb1_false (x y p q : nat) :
    link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, p), (fresh_id A N y, q)) = false.
  Proof.
    unfold link_incident_wire_bound.
    change (is_wire_bound_pos A Ar a b r1 (fresh_id A N x, p)
            || is_wire_bound_pos A Ar a b r1 (fresh_id A N y, q) = false).
    assert (H1 : is_wire_bound_pos A Ar a b r1 (fresh_id A N x, p) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hxa : Nat.eqb (fresh_id A N x) a = false).
      { destruct (Nat.eqb (fresh_id A N x) a) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) a)) in Hb.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
          lia.
        - reflexivity. }
      assert (Hxb : Nat.eqb (fresh_id A N x) b = false).
      { destruct (Nat.eqb (fresh_id A N x) b) eqn:Hbe.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N x) b)) in Hbe.
          assert (Hgt : fresh_id A N x > sc_M). { exact (fresh_id_gt_scM x). }
          assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
          lia.
        - reflexivity. }
      rewrite Hxa, Hxb. simpl. reflexivity. }
    assert (H2 : is_wire_bound_pos A Ar a b r1 (fresh_id A N y, q) = false).
    { unfold is_wire_bound_pos, bound_pos_of.
      assert (Hya : Nat.eqb (fresh_id A N y) a = false).
      { destruct (Nat.eqb (fresh_id A N y) a) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) a)) in Hb.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HaM : a <= sc_M). { exact (abcd_le_scM a Ha). }
          lia.
        - reflexivity. }
      assert (Hyb : Nat.eqb (fresh_id A N y) b = false).
      { destruct (Nat.eqb (fresh_id A N y) b) eqn:Hbe.
        - exfalso. apply (proj1 (Nat.eqb_eq (fresh_id A N y) b)) in Hbe.
          assert (Hgt : fresh_id A N y > sc_M). { exact (fresh_id_gt_scM y). }
          assert (HbM : b <= sc_M). { exact (abcd_le_scM b Hb). }
          lia.
        - reflexivity. }
      rewrite Hya, Hyb. simpl. reflexivity. }
    rewrite H1, H2. simpl. reflexivity.
  Qed.

  (* The [c d] main–main filter keeps all of [fl1] (and the [a b] filter keeps
     all of [fl2]). *)
  Local Lemma filter_fl1_mm_cd :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) fl1 = fl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (is_main_main_link c d ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_mm_cd_false x y u v)).
  Qed.

  Local Lemma filter_fl2_mm_ab :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) fl2 = fl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (is_main_main_link a b ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_mm_ab_false x y u v)).
  Qed.

  (* The [c d] wire-boundary filter keeps all of [fl1] (and the [a b] filter
     keeps all of [fl2]): fresh links are never incident to the other rule's
     wire-boundary ports. *)
  Local Lemma filter_fl1_wb2 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar c d r2 l)) fl1 = fl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_wb2_false x y u v)).
  Qed.

  Local Lemma filter_fl2_wb1 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar a b r1 l)) fl2 = fl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             (freshen_pr A N (fst l'), freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_wb1_false x y u v)).
  Qed.

  (* --- Filter machinery --- *)

  (* Filtering twice is filtering with the conjunction (the [port_ref * port_ref]
     analogue of [filter_fusion]). *)
  Local Lemma filter_fusion_link (f g : (port_ref * port_ref) -> bool)
      (l : list (port_ref * port_ref)) :
    filter g (filter f l) = filter (fun x => f x && g x) l.
  Proof.
    induction l as [|h t IH]; simpl.
    - reflexivity.
    - destruct (f h) eqn:Hf.
      + destruct (g h) eqn:Hg.
        * change ((if g h then h :: filter g (filter f t) else filter g (filter f t))
                  = h :: filter (fun x : port_ref * port_ref => f x && g x) t).
          rewrite Hg. rewrite IH. reflexivity.
        * change ((if g h then h :: filter g (filter f t) else filter g (filter f t))
                  = filter (fun x : port_ref * port_ref => f x && g x) t).
          rewrite Hg. rewrite IH. reflexivity.
      + change (filter g (filter f t)
                = filter (fun x : port_ref * port_ref => f x && g x) t).
        rewrite IH. reflexivity.
  Qed.

  (* [rw1] commutes with the [c d] main–main filter: [rw1] preserves the test
     ([rw1_pres_mm_cd]), so a link survives the filter after [rw1] iff it did
     before. *)
  Local Lemma filter_map_rw1 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) (map rw1 L)
      = map rw1 (filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw1 h) then rw1 h :: filter P (map rw1 t) else filter P (map rw1 t))
              = map rw1 (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw1 h) = P h).
      { unfold P. exact (f_equal negb (rw1_pres_mm_cd h)). }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [rw2'] commutes with the [a b] main–main filter (symmetric). *)
  Local Lemma filter_map_rw2' (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) (map rw2' L)
      = map rw2' (filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw2' h) then rw2' h :: filter P (map rw2' t) else filter P (map rw2' t))
              = map rw2' (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw2' h) = P h).
      { unfold P. exact (f_equal negb (rw2'_pres_mm_ab h)). }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [rw1] commutes with the combined [c d] main–main + wire-boundary filter:
     [rw1] preserves both tests ([rw1_pres_mm_cd], [rw1_pres_wb2]). *)
  Local Lemma filter_map_rw1_wb2 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)) (map rw1 L)
      = map rw1 (filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw1 h) then rw1 h :: filter P (map rw1 t) else filter P (map rw1 t))
              = map rw1 (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw1 h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link c d (rw1 h)) = negb (is_main_main_link c d h)).
        { exact (f_equal negb (rw1_pres_mm_cd h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar c d r2 (rw1 h))
                    = negb (link_incident_wire_bound A Ar c d r2 h)).
        { exact (f_equal negb (rw1_pres_wb2 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [rw2'] commutes with the combined [a b] main–main + wire-boundary filter
     (symmetric). *)
  Local Lemma filter_map_rw2'_wb1 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)) (map rw2' L)
      = map rw2' (filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (rw2' h) then rw2' h :: filter P (map rw2' t) else filter P (map rw2' t))
              = map rw2' (if P h then h :: filter P t else filter P t)).
      assert (HP : P (rw2' h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link a b (rw2' h)) = negb (is_main_main_link a b h)).
        { exact (f_equal negb (rw2'_pres_mm_ab h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar a b r1 (rw2' h))
                    = negb (link_incident_wire_bound A Ar a b r1 h)).
        { exact (f_equal negb (rw2'_pres_wb1 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* [filter P (filter Q l)] commutes (the [port_ref * port_ref] analogue of
     [filter_comm]). *)
  Local Lemma filter_comm_link (P Q : (port_ref * port_ref) -> bool)
      (l : list (port_ref * port_ref)) :
    filter P (filter Q l) = filter Q (filter P l).
  Proof.
    rewrite (filter_fusion_link P Q l), (filter_fusion_link Q P l).
    apply (filter_ext_in (fun x => Q x && P x) (fun x => P x && Q x) l).
    intros x Hx.
    change ((Q x && P x) = (P x && Q x)).
    destruct (P x) eqn:Hp; destruct (Q x) eqn:Hq; simpl; reflexivity.
  Qed.

  (* ========================================================================== *)
  (* Canonical bridge lemmas.                                                   *)
  (*                                                                            *)
  (* [splice_links] stores every link in its [mk_link] orientation, so the link *)
  (* blocks of the [sc_N*] nets are the images of the kept / fresh / wire       *)
  (* blocks under the canonicalizing maps [crw*] / [cfl*] / [cwl*]. These       *)
  (* lemmas connect the canonical blocks back to the raw rewire / freshen maps  *)
  (* so the [sc_links_N*] decompositions (and the [ni_links] field) go through. *)
  (* ========================================================================== *)

  (* The main–main and wire-boundary tests are invariant under canonicalizing a
     link's orientation ([mk_link] only swaps the two endpoints). *)
  Local Lemma mm_mk_link (a1 a2 : nat) (p : port_ref * port_ref) :
    is_main_main_link a1 a2 (mk_link (fst p) (snd p)) = is_main_main_link a1 a2 p.
  Proof.
    destruct p as [[x u] [y v]].
    change (is_main_main_link a1 a2 (mk_link (x, u) (y, v))
            = is_main_main_link a1 a2 ((x, u), (y, v))).
    destruct (PortRefOrder.leb (x, u) (y, v)) eqn:Hleb.
    - rewrite (mk_link_leb_true (x, u) (y, v) Hleb).
      reflexivity.
    - rewrite (mk_link_leb_false (x, u) (y, v) Hleb).
      unfold is_main_main_link.
      simpl.
      destruct (Nat.eqb x a1); destruct (Nat.eqb x a2);
      destruct (Nat.eqb y a1); destruct (Nat.eqb y a2);
      destruct (Nat.eqb u 0); destruct (Nat.eqb v 0);
      simpl; reflexivity.
  Qed.

  Local Lemma wb_mk_link (a1 a2 : nat) (r : Rule A) (p : port_ref * port_ref) :
    link_incident_wire_bound A Ar a1 a2 r (mk_link (fst p) (snd p)) = link_incident_wire_bound A Ar a1 a2 r p.
  Proof.
    destruct p as [[x u] [y v]].
    change (link_incident_wire_bound A Ar a1 a2 r (mk_link (x, u) (y, v))
            = link_incident_wire_bound A Ar a1 a2 r ((x, u), (y, v))).
    destruct (PortRefOrder.leb (x, u) (y, v)) eqn:Hleb.
    - rewrite (mk_link_leb_true (x, u) (y, v) Hleb).
      reflexivity.
    - rewrite (mk_link_leb_false (x, u) (y, v) Hleb).
      unfold link_incident_wire_bound.
      simpl.
      rewrite orb_comm.
      reflexivity.
  Qed.

  (* Rewiring both endpoints of a link and then canonicalizing is the same as
     canonicalizing first and then rewiring: [f] distributes over the two
     endpoints of [mk_link (fst p) (snd p)]. *)
  Local Lemma mk_link_endpoint_map (f : port_ref -> port_ref) (p : port_ref * port_ref) :
    mk_link (f (fst (mk_link (fst p) (snd p)))) (f (snd (mk_link (fst p) (snd p))))
      = mk_link (f (fst p)) (f (snd p)).
  Proof.
    destruct p as [[x u] [y v]].
    set (e1 := (x, u)).
    set (e2 := (y, v)).
    change (mk_link (f (fst (mk_link e1 e2))) (f (snd (mk_link e1 e2))) = mk_link (f e1) (f e2)).
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - rewrite ! (mk_link_leb_true e1 e2 Hleb).
      simpl.
      reflexivity.
    - rewrite ! (mk_link_leb_false e1 e2 Hleb).
      simpl.
      change (mk_link (f e2) (f e1) = mk_link (f e1) (f e2)).
      rewrite (mk_link_comm (f e1) (f e2)).
      reflexivity.
  Qed.

  (* The canonicalizing rewire maps preserve the main–main / wire-boundary tests
     (they compose the raw rewire map, which preserves them, with [mk_link],
     which is test-invariant). *)
  Local Lemma crw1_pres_mm_cd (l : port_ref * port_ref) :
    is_main_main_link c d (crw1 l) = is_main_main_link c d l.
  Proof.
    unfold crw1.
    rewrite (mm_mk_link c d (rw1 l)).
    exact (rw1_pres_mm_cd l).
  Qed.

  Local Lemma crw1_pres_wb2 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar c d r2 (crw1 l) = link_incident_wire_bound A Ar c d r2 l.
  Proof.
    unfold crw1.
    rewrite (wb_mk_link c d r2 (rw1 l)).
    exact (rw1_pres_wb2 l).
  Qed.

  Local Lemma crw2'_pres_mm_ab (l : port_ref * port_ref) :
    is_main_main_link a b (crw2' l) = is_main_main_link a b l.
  Proof.
    unfold crw2'.
    rewrite (mm_mk_link a b (rw2' l)).
    exact (rw2'_pres_mm_ab l).
  Qed.

  Local Lemma crw2'_pres_wb1 (l : port_ref * port_ref) :
    link_incident_wire_bound A Ar a b r1 (crw2' l) = link_incident_wire_bound A Ar a b r1 l.
  Proof.
    unfold crw2'.
    rewrite (wb_mk_link a b r1 (rw2' l)).
    exact (rw2'_pres_wb1 l).
  Qed.

  (* Canonicalizing commutes with the rewire maps: [crw2 (crw1 l)] is the
     canonical form of [rw2 (rw1 l)], which is [crw2 (rw1 l)]. (The endpoint
     crux [mk_link_endpoint_map] carries the rewire through the canonicalization.) *)
  Local Lemma crw2_crw1_eq (l : port_ref * port_ref) :
    crw2 (crw1 l) = crw2 (rw1 l).
  Proof.
    set (rw2e := rewire_endpoint A Ar sc_N1 c d r2).
    set (rw1e := rewire_endpoint A Ar N a b r1).
    unfold crw2, crw1, rw2, rw1, rewire_link.
    destruct l as [[x u] [y v]].
    change (mk_link (rw2e (fst (mk_link (rw1e (x, u)) (rw1e (y, v)))))
                   (rw2e (snd (mk_link (rw1e (x, u)) (rw1e (y, v)))))
           = mk_link (rw2e (rw1e (x, u))) (rw2e (rw1e (y, v)))).
    exact (mk_link_endpoint_map rw2e (rw1e (x, u), rw1e (y, v))).
  Qed.

  Local Lemma crw1'_crw2'_eq (l : port_ref * port_ref) :
    crw1' (crw2' l) = crw1' (rw2' l).
  Proof.
    set (rw1'e := rewire_endpoint A Ar sc_N2 a b r1).
    set (rw2'e := rewire_endpoint A Ar N c d r2).
    unfold crw1', crw2', rw1', rw2', rewire_link.
    destruct l as [[x u] [y v]].
    change (mk_link (rw1'e (fst (mk_link (rw2'e (x, u)) (rw2'e (y, v)))))
                   (rw1'e (snd (mk_link (rw2'e (x, u)) (rw2'e (y, v)))))
           = mk_link (rw1'e (rw2'e (x, u))) (rw1'e (rw2'e (y, v)))).
    exact (mk_link_endpoint_map rw1'e (rw2'e (x, u), rw2'e (y, v))).
  Qed.

  (* The canonicalizing rewire maps commute with the combined main–main +
     wire-boundary filters (they preserve both tests). *)
  Local Lemma filter_map_crw1_wb2 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)) (map crw1 L)
      = map crw1 (filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (crw1 h) then crw1 h :: filter P (map crw1 t) else filter P (map crw1 t))
              = map crw1 (if P h then h :: filter P t else filter P t)).
      assert (HP : P (crw1 h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link c d (crw1 h)) = negb (is_main_main_link c d h)).
        { exact (f_equal negb (crw1_pres_mm_cd h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar c d r2 (crw1 h))
                    = negb (link_incident_wire_bound A Ar c d r2 h)).
        { exact (f_equal negb (crw1_pres_wb2 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  Local Lemma filter_map_crw2'_wb1 (L : list (port_ref * port_ref)) :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)) (map crw2' L)
      = map crw2' (filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l)) L).
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)).
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - change ((if P (crw2' h) then crw2' h :: filter P (map crw2' t) else filter P (map crw2' t))
              = map crw2' (if P h then h :: filter P t else filter P t)).
      assert (HP : P (crw2' h) = P h).
      { unfold P.
        assert (H1 : negb (is_main_main_link a b (crw2' h)) = negb (is_main_main_link a b h)).
        { exact (f_equal negb (crw2'_pres_mm_ab h)). }
        assert (H2 : negb (link_incident_wire_bound A Ar a b r1 (crw2' h))
                    = negb (link_incident_wire_bound A Ar a b r1 h)).
        { exact (f_equal negb (crw2'_pres_wb1 h)). }
        rewrite H1, H2. reflexivity. }
      rewrite HP.
      destruct (P h) eqn:HpH.
      + simpl. rewrite IH. reflexivity.
      + simpl. rewrite IH. reflexivity.
  Qed.

  (* The main–main / wire-boundary filters keep all of the canonical fresh blocks
     (the raw fresh blocks are test-negative, and the tests are canonical-invariant). *)
  Local Lemma filter_cfl1_mm_cd :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link c d l)) cfl1 = cfl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (is_main_main_link c d (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : is_main_main_link c d (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = is_main_main_link c d ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (mm_mk_link c d ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (is_main_main_link c d ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_mm_cd_false x y u v)).
  Qed.

  Local Lemma filter_cfl2_mm_ab :
    filter (fun l : port_ref * port_ref => negb (is_main_main_link a b l)) cfl2 = cfl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (is_main_main_link a b (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : is_main_main_link a b (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = is_main_main_link a b ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (mm_mk_link a b ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (is_main_main_link a b ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_mm_ab_false x y u v)).
  Qed.

  Local Lemma filter_cfl1_wb2 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar c d r2 l)) cfl1 = cfl1.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r1)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (link_incident_wire_bound A Ar c d r2 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : link_incident_wire_bound A Ar c d r2 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (wb_mk_link c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar c d r2 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl1_wb2_false x y u v)).
  Qed.

  Local Lemma filter_cfl2_wb1 :
    filter (fun l : port_ref * port_ref => negb (link_incident_wire_bound A Ar a b r1 l)) cfl2 = cfl2.
  Proof.
    rewrite <- filter_true.
    apply filter_ext_in.
    intros l Hl.
    apply (proj1 (in_map_iff (fun l' : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l')))
           (nt_links (ru_rhs r2)) l)) in Hl.
    destruct Hl as [l' [Hleq Hlin]].
    subst l.
    destruct l' as [[x u] [y v]].
    simpl.
    change (negb (link_incident_wire_bound A Ar a b r1 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))) = true).
    assert (H : link_incident_wire_bound A Ar a b r1 (mk_link (fresh_id A N x, u) (fresh_id A N y, v))
                = link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))).
    { exact (wb_mk_link a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))). }
    rewrite H.
    exact (proj2 (negb_true_iff
             (link_incident_wire_bound A Ar a b r1 ((fresh_id A N x, u), (fresh_id A N y, v))))
             (fl2_wb1_false x y u v)).
  Qed.

  (* The canonicalizing rewire maps fix the canonical fresh blocks: [rw2] fixes
     the [r1] fresh ids (and [rw1'] the [r2] fresh ids), and [mk_link] is
     idempotent, so canonicalizing after the (identity) rewire is a no-op. *)
  (* [crw2] fixes the canonical [r1] fresh links: [rw2] fixes their fresh
     endpoints ([rw2_fresh_fixed]), so [rw2] fixes the whole link, and
     [mk_link] is idempotent. *)
  Local Lemma crw2_fixes_cfl1_elem (l : port_ref * port_ref) :
    crw2 (mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)))
      = mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)).
  Proof.
    destruct l as [[x u] [y v]].
    set (e1 := (fresh_id A N x, u)).
    set (e2 := (fresh_id A N y, v)).
    change (crw2 (mk_link e1 e2) = mk_link e1 e2).
    unfold crw2.
    assert (Hrw : rw2 (mk_link e1 e2) = mk_link e1 e2).
    { unfold rw2, rewire_link.
      set (rw2e := rewire_endpoint A Ar sc_N1 c d r2).
      change ((rw2e (fst (mk_link e1 e2)), rw2e (snd (mk_link e1 e2))) = mk_link e1 e2).
      destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
      + rewrite ! (mk_link_leb_true e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw2_fresh_fixed x u).
        * exact (rw2_fresh_fixed y v).
      + rewrite ! (mk_link_leb_false e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw2_fresh_fixed y v).
        * exact (rw2_fresh_fixed x u). }
    rewrite Hrw.
    exact (mk_link_idempotent e1 e2).
  Qed.

  Local Lemma map_crw2_cfl1_gen (L : list (port_ref * port_ref)) :
    map crw2 (map (fun l : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : crw2 (mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h)))
                = mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h))).
      { exact (crw2_fixes_cfl1_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_crw2_cfl1 : map crw2 cfl1 = cfl1.
  Proof.
    unfold cfl1.
    exact (map_crw2_cfl1_gen (nt_links (ru_rhs r1))).
  Qed.

  (* Symmetric for [crw1'] on the canonical [r2] fresh links. *)
  Local Lemma crw1'_fixes_cfl2_elem (l : port_ref * port_ref) :
    crw1' (mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)))
      = mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l)).
  Proof.
    destruct l as [[x u] [y v]].
    set (e1 := (fresh_id A N x, u)).
    set (e2 := (fresh_id A N y, v)).
    change (crw1' (mk_link e1 e2) = mk_link e1 e2).
    unfold crw1'.
    assert (Hrw : rw1' (mk_link e1 e2) = mk_link e1 e2).
    { unfold rw1', rewire_link.
      set (rw1'e := rewire_endpoint A Ar sc_N2 a b r1).
      change ((rw1'e (fst (mk_link e1 e2)), rw1'e (snd (mk_link e1 e2))) = mk_link e1 e2).
      destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
      + rewrite ! (mk_link_leb_true e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw1'_fresh_fixed x u).
        * exact (rw1'_fresh_fixed y v).
      + rewrite ! (mk_link_leb_false e1 e2 Hleb).
        simpl. f_equal.
        * exact (rw1'_fresh_fixed y v).
        * exact (rw1'_fresh_fixed x u). }
    rewrite Hrw.
    exact (mk_link_idempotent e1 e2).
  Qed.

  Local Lemma map_crw1'_cfl2_gen (L : list (port_ref * port_ref)) :
    map crw1' (map (fun l : port_ref * port_ref =>
              mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L)
      = map (fun l : port_ref * port_ref =>
             mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) L.
  Proof.
    induction L as [|h t IH]; simpl.
    - reflexivity.
    - assert (Hh : crw1' (mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h)))
                = mk_link (freshen_pr A N (fst h)) (freshen_pr A N (snd h))).
      { exact (crw1'_fixes_cfl2_elem h). }
      rewrite Hh.
      rewrite IH.
      reflexivity.
  Qed.

  Local Lemma map_crw1'_cfl2 : map crw1' cfl2 = cfl2.
  Proof.
    unfold cfl2.
    exact (map_crw1'_cfl2_gen (nt_links (ru_rhs r2))).
  Qed.

  (* --- Link block decompositions --- *)

  (* The links of [sc_N1]: the rewired kept links of [N] (minus the [a b]
     main–main link and the links incident to a [r1] wire-boundary port),
     followed by the fresh links of the [r1] RHS and the links materialized by
     the [r1] wires. *)
  Lemma sc_links_N1 :
    nt_links sc_N1 = map crw1 Lk1 ++ cfl1 ++ wl1.
  Proof.
    change (map crw1 (filter (fun l : port_ref * port_ref =>
              negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l)) (nt_links N))
           ++ cfl1 ++ wl1
           = map crw1 Lk1 ++ cfl1 ++ wl1).
    unfold Lk1.
    reflexivity.
  Qed.

  (* Symmetric for [sc_N2]. *)
  Lemma sc_links_N2 :
    nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2.
  Proof.
    change (map crw2' (filter (fun l : port_ref * port_ref =>
              negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l)) (nt_links N))
           ++ cfl2 ++ wl2
           = map crw2' Lk2 ++ cfl2 ++ wl2).
    unfold Lk2.
    reflexivity.
  Qed.

  (* The links of [sc_N12] (= splice [r2] over [sc_N1]): the links of [N] that
     survive both splices, rewired by [rw1] then [rw2]; the [r1] fresh links
     (untouched by [rw2]); the [r1] wire links that survive the [c d] splice
     (rewired by [rw2]); the [r2] fresh links (freshened relative to [sc_N1]);
     and the links materialized by the [r2] wires. *)
  Lemma sc_links_N12 :
    nt_links sc_N12
      = map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12 ++ cfl1 ++ cwl1s ++ cfl2p ++ wl2p.
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link c d l)
            && negb (link_incident_wire_bound A Ar c d r2 l)).
    change (map crw2 (filter P (nt_links sc_N1)) ++ cfl2p ++ wl2p
           = map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12 ++ cfl1 ++ cwl1s ++ cfl2p ++ wl2p).
    rewrite sc_links_N1.
    rewrite filter_app.
    rewrite filter_app.
    rewrite map_app.
    rewrite map_app.
    (* LHS: map crw2 (filter P (map crw1 Lk1)) ++ map crw2 (filter P cfl1)
              ++ map crw2 (filter P wl1) ++ cfl2p ++ wl2p *)
    assert (Ht1 : map crw2 (filter P (map crw1 Lk1))
                  = map (fun l : port_ref * port_ref => crw2 (rw1 l)) Lk12).
    { rewrite filter_map_crw1_wb2.
      rewrite map_map.
      unfold Lk1.
      rewrite filter_fusion_link.
      unfold Lk12, P.
      apply map_ptw_link.
      intros l Hl.
      exact (crw2_crw1_eq l). }
    rewrite Ht1.
    assert (Ht2 : map crw2 (filter P cfl1) = cfl1).
    { unfold P.
      rewrite <- filter_fusion_link.
      rewrite filter_cfl1_mm_cd.
      rewrite filter_cfl1_wb2.
      rewrite map_crw2_cfl1.
      reflexivity. }
    rewrite Ht2.
    assert (Ht3 : map crw2 (filter P wl1) = cwl1s).
    { unfold P, cwl1s. reflexivity. }
    rewrite Ht3.
    (* The [filter_app]/[map_app] rewrites left the LHS grouped as
       [(M ++ (cfl1 ++ cwl1s)) ++ (cfl2p ++ wl2p)]; regroup to the right-leaning
       spine of the RHS. *)
    rewrite <- app_assoc.
    rewrite <- app_assoc.
    reflexivity.
  Qed.

  (* Symmetric for [sc_N21] (= splice [r1] over [sc_N2]). *)
  Lemma sc_links_N21 :
    nt_links sc_N21
      = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12 ++ cfl2 ++ cwl2s ++ cfl1p ++ wl1p.
  Proof.
    set (P := fun l : port_ref * port_ref => negb (is_main_main_link a b l)
            && negb (link_incident_wire_bound A Ar a b r1 l)).
    change (map crw1' (filter P (nt_links sc_N2)) ++ cfl1p ++ wl1p
           = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12 ++ cfl2 ++ cwl2s ++ cfl1p ++ wl1p).
    rewrite sc_links_N2.
    rewrite filter_app.
    rewrite filter_app.
    rewrite map_app.
    rewrite map_app.
    (* LHS: map crw1' (filter P (map crw2' Lk2)) ++ map crw1' (filter P cfl2)
              ++ map crw1' (filter P wl2) ++ cfl1p ++ wl1p *)
    assert (Ht1 : map crw1' (filter P (map crw2' Lk2))
                  = map (fun l : port_ref * port_ref => crw1' (rw2' l)) Lk12).
    { rewrite filter_map_crw2'_wb1.
      rewrite map_map.
      unfold Lk2.
      rewrite filter_comm_link.
      rewrite filter_fusion_link.
      unfold Lk12, P.
      apply map_ptw_link.
      intros l Hl.
      exact (crw1'_crw2'_eq l). }
    rewrite Ht1.
    assert (Ht2 : map crw1' (filter P cfl2) = cfl2).
    { unfold P.
      rewrite <- filter_fusion_link.
      rewrite filter_cfl2_mm_ab.
      rewrite filter_cfl2_wb1.
      rewrite map_crw1'_cfl2.
      reflexivity. }
    rewrite Ht2.
    assert (Ht3 : map crw1' (filter P wl2) = cwl2s).
    { unfold P, cwl2s. reflexivity. }
    rewrite Ht3.
    (* Regroup the LHS to the right-leaning spine of the RHS (as in
       [sc_links_N12]). *)
    rewrite <- app_assoc.
    rewrite <- app_assoc.
    reflexivity.
  Qed.

  (* --- Fresh-block map equalities --- *)

  (* A fresh id of [N] (relative to the [r1] RHS) is mapped by [comm_map] to
     the corresponding fresh id of [sc_N2] (relative to the [r1] RHS). *)
  Lemma cm_fresh1 (x : nat) (Hx : In x (map fst (nt_agents (ru_rhs r1)))) :
    comm_map sc_M sc_M1 sc_M2 (fresh_id A N x) = fresh_id A sc_N2 x.
  Proof.
    apply (proj1 (in_map_iff fst (nt_agents (ru_rhs r1)) x)) in Hx.
    destruct Hx as [q [Hqx Hqin]].
    subst x.
    assert (Hle : fresh_id A N (fst q) <= sc_M1). { exact (sc_M1_ge_fresh1 q Hqin). }
    assert (Hgt : sc_M < fresh_id A N (fst q)). { exact (fresh_id_gt_scM (fst q)). }
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A N (fst q))
               = shift sc_M2 sc_M (fresh_id A N (fst q))).
    { apply cm_r1. exact Hgt. exact Hle. }
    rewrite Hcm.
    unfold fresh_id, sc_M, sc_M2.
    assert (Harg : max_agent_id A N + 1 + fst q = fst q + max_agent_id A N + 1). { lia. }
    rewrite Harg.
    change (shift sc_M2 sc_M (fst q + sc_M + 1) = sc_M2 + 1 + fst q).
    rewrite (shift_r1 (fst q)).
    unfold sc_M2.
    lia.
  Qed.

  (* [cm_pair_link] sends the [r1] fresh links (freshened rel. [N]) to the
     [r1] fresh links freshened rel. [sc_N2] (= [fl1p]). *)
  Local Lemma map_cm_fl1 : map cm_pair_link fl1 = fl1p.
  Proof.
    unfold fl1, fl1p.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    assert (Hx : In x (map fst (nt_agents (ru_rhs r1)))).
    { apply (proj1 (has_agent_In A (ru_rhs r1) x)).
      exact (proj1 (wf_links Hr1 x y u v Hl)). }
    assert (Hy : In y (map fst (nt_agents (ru_rhs r1)))).
    { apply (proj1 (has_agent_In A (ru_rhs r1) y)).
      exact (proj1 (proj2 (wf_links Hr1 x y u v Hl))). }
    assert (Hcx : cm_pair_link ((fresh_id A N x, u), (fresh_id A N y, v))
             = ((fresh_id A sc_N2 x, u), (fresh_id A sc_N2 y, v))).
    { unfold cm_pair_link.
      simpl.
      assert (H1 : comm_map sc_M sc_M1 sc_M2 (fresh_id A N x) = fresh_id A sc_N2 x).
      { apply cm_fresh1. exact Hx. }
      assert (H2 : comm_map sc_M sc_M1 sc_M2 (fresh_id A N y) = fresh_id A sc_N2 y).
      { apply cm_fresh1. exact Hy. }
      rewrite H1, H2.
      reflexivity. }
    exact Hcx.
  Qed.

  (* A fresh id of [sc_N1] is strictly above [sc_M1]. *)
  Local Lemma fresh_id_scN1_gt_scM1 (x : nat) : fresh_id A sc_N1 x > sc_M1.
  Proof.
    unfold fresh_id, sc_M1. lia.
  Qed.

  (* A fresh id of [sc_N1] (relative to the [r2] RHS) is mapped by [comm_map]
     to the corresponding fresh id of [N] (relative to the [r2] RHS). No
     premise is needed: such ids are above [sc_M1] by construction. *)
  Lemma cm_fresh2p (x : nat) :
    comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 x) = fresh_id A N x.
  Proof.
    assert (Hgt : fresh_id A sc_N1 x > sc_M1). { exact (fresh_id_scN1_gt_scM1 x). }
    assert (Hcm : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 x)
               = shift sc_M sc_M1 (fresh_id A sc_N1 x)).
    { apply cm_r2. exact Hgt. }
    rewrite Hcm.
    unfold fresh_id, sc_M, sc_M1.
    assert (Harg : max_agent_id A sc_N1 + 1 + x = x + max_agent_id A sc_N1 + 1). { lia. }
    rewrite Harg.
    change (shift sc_M sc_M1 (x + sc_M1 + 1) = sc_M + 1 + x).
    rewrite (shift_r2 x).
    unfold sc_M.
    lia.
  Qed.

  (* [cm_pair_link] sends the [r2] fresh links (freshened rel. [sc_N1]) back
     to the [r2] fresh links freshened rel. [N] (= [fl2]). *)
  Local Lemma map_cm_fl2p : map cm_pair_link fl2p = fl2.
  Proof.
    unfold fl2p, fl2.
    rewrite map_map.
    apply map_ptw_link.
    intros l Hl.
    destruct l as [[x u] [y v]].
    assert (Hcx : cm_pair_link ((fresh_id A sc_N1 x, u), (fresh_id A sc_N1 y, v))
             = ((fresh_id A N x, u), (fresh_id A N y, v))).
    { unfold cm_pair_link.
      simpl.
      assert (H1 : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 x) = fresh_id A N x).
      { exact (cm_fresh2p x). }
      assert (H2 : comm_map sc_M sc_M1 sc_M2 (fresh_id A sc_N1 y) = fresh_id A N y).
      { exact (cm_fresh2p y). }
      rewrite H1, H2.
      reflexivity. }
    exact Hcx.
  Qed.

End CommutationLink.
