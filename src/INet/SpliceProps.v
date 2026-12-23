(**
 * SpliceProps — the splice preservation laws.
 *
 * One concern: the laws about what [raw_splice] (in [RawSplice]) preserves —
 * link-keeping ([raw_splice_link_kept]), and the preservation of active
 * pairs, labels, and agents ([raw_splice_pres_pair],
 * [raw_splice_pres_label], [raw_splice_pres_agent]) — together with the
 * step-level form ([step_preserves_pair]). The well-formedness law
 * ([raw_splice_wf]) lives in [SpliceWf] and is re-[Export]ed here.
 *
 * These are the concrete proofs of the splice-preservation laws that the
 * [NetSig] interface will require (task #69, B.1).
 *
 * This module sits between [Splice] and [Rewrite] in the
 * {@ docs/design.md} layout: it depends on [Splice] and [SpliceWf] (and
 * through them on [Net], [NetIso], [Freshen] and [Agent]) and is depended
 * on by [Rewrite].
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
Require Import SpliceWf.

(* [raw_splice_wf] now lives in [SpliceWf]; re-[Export] it so that
   modules that [Require Import SpliceProps] (e.g. [Step],
   [Commutation], [Rewrite] and [ListNet]) can still use it
   unqualified — [Require Import] does not transitively expose a
   module's imports. *)
Export SpliceWf.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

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
Local Lemma filter_lookup_kept (A : Type) (p : nat) (l : list (nat * A)) (P : (nat * A) -> bool)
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
