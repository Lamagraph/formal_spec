(**
 * ListNet — the concrete list instance of NetSig.
 *
 * This module is the concrete LIST instance of the representation-independent
 * net interface [NetSig]: it assembles the split concrete modules (Net, Agent,
 * NetIso, Freshen, Splice, SpliceProps, Commutation, Step) and discharges each
 * [NetSig] law by [exact]-ing (or deriving) the concrete lemma it is lifted
 * from. It is the LEAF of the INet stack: it depends on all the concrete
 * modules and on [NetSig], but nothing depends on it except [ListMath].
 *
 * The instance is a FUNCTOR over a PARAMETER MODULE [NetParam] packaging
 * [(A, S)]: Coq modules cannot be parameterized by values ([Module ListNet
 * (A : Type) (S : System A)] is ill-formed — [Type] / [System A] are not
 * module types) and cannot live in a Section. So the concrete parameters are
 * packaged in [NetParam] ([Parameter A : Type; Parameter S : System A]) and
 * [ListNet] is a functor over it: [Module ListNet (P : NetParam) : NetSig],
 * with [Ar := sys_arity P.S]. [System] is a [Record] (Agent.v), so it packages
 * cleanly as a module parameter.
 *
 * Two abstractions of [NetSig] are instantiated concretely here:
 * - [fires N a b r] is the concrete rule-structure + orientation + TABLE
 *   conjunction: [well_formed (ru_rhs r) /\ conn_valid ... (ru_conn r) /\
 *   agent_label N a = Some (fst (ru_lhs r)) /\ agent_label N b = Some
 *   (snd (ru_lhs r)) /\ sys_rules S (fst (ru_lhs r)) (snd (ru_lhs r)) = Some
 *   r]. The final conjunct (the rule is the system's table entry for the
 *   pair's labels) is what makes [fires_deterministic] and [step_intro]
 *   dischargeable: the rule fired at a physical pair is unique (it is looked
 *   up by the labels), and a step can be formed from a firing rule.
 * - [iso_map N1 N2 Hiso x] is the concrete iso's renaming [ni_map Hiso x]
 *   (definitionally equal, so the law discharges [exact] directly).
 *
 * [orientation_symmetric] is the REAL condition (not a placeholder): a rule is
 * orientation-symmetric when its two LHS agents are the same label ([fst
 * (ru_lhs r) = snd (ru_lhs r)]). The confluence theorems (B.2b) use it via
 * [fires_swapped_symmetric] + [orientation_symmetric_swap], so the instance
 * defines it concretely and discharges those two axioms.
 *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.Bool.Bool.
Require Import Coq.Logic.FunctionalExtensionality.
Require Import Net.
Require Import NetIso.
Require Import Freshen.
Require Import Splice.
Require Import SpliceProps.
Require Import LamaGraph.INet.Agent.
Require Import Step.
Require Import Commutation.
Require Import Rewrite.
Require Import NetSig.
Require Import MakeMath.

Module Type NetParam.
  Parameter A : Type.
  Parameter S : System A.
End NetParam.

Module ListNet (P : NetParam) : NetSig.

  (* ---- Parameters (the representation) ---- *)

  Definition A := P.A.
  Definition Ar := sys_arity P.S.
  Definition Net := Net P.A.
  Definition id := nat.
  Definition port := port_ref.
  Definition Rule := Rule P.A.

  (* ---- Structural predicates ---- *)

  Definition well_formed (N : Net) : Prop := well_formed P.A Ar N.
  Definition is_active_pair (N : Net) (a b : id) : Prop :=
    is_active_pair P.A Ar N a b.
  Definition net_iso (N1 N2 : Net) : Type := net_iso P.A Ar N1 N2.
  Definition iso_map (N1 N2 : Net) (Hiso : net_iso N1 N2) (x : id) : id :=
    ni_map Hiso x.
  Definition fires (N : Net) (a b : id) (r : Rule) : Prop :=
    well_formed (ru_rhs r)
    /\ conn_valid P.A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)
    /\ agent_label P.A N a = Some (fst (ru_lhs r))
    /\ agent_label P.A N b = Some (snd (ru_lhs r))
    /\ sys_rules P.S (fst (ru_lhs r)) (snd (ru_lhs r)) = Some r.

  (* Gates the swapped-orientation subcase of the confluence theorems: a rule
     is orientation-symmetric when its two LHS agents are the same label, its
     interface is a valid unified interface ([conn_valid] — needed for the
     splice's boundary lookup to be well-defined), and its interface is
     half-swap-symmetric ([conn_half_sym] — the meta-level law that makes the
     two splices, opposite orientation, isomorphic). All three conjuncts are
     supplied by [fires_swapped_symmetric] below (the first two from [fires],
     the third from the system's [sys_half_sym]). *)
  Definition orientation_symmetric (r : Rule) : Prop :=
    fst (ru_lhs r) = snd (ru_lhs r)
    /\ conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)
    /\ conn_half_sym A Ar r.

  (* ---- Operations ---- *)

  Definition splice (N : Net) (a b : id) (r : Rule) : Net :=
    raw_splice P.A Ar N a b r.
  Definition step (N N' : Net) : Type := Step.step P.A P.S N N'.

  (* ---- Law discharges (each [exact]-s / derives the concrete lemma) ---- *)

  (** Two active pairs in a well-formed net that share an agent are the same
      pair. Discharged by [LamaGraph.INet.Net.pair_disjoint]. *)
  Lemma pair_disjoint :
    forall (N : Net) (H : well_formed N) (a b c d : id),
      is_active_pair N a b -> is_active_pair N c d -> a = c -> b = d.
  Proof.
    intros N H a b c d Hap Hacd Heq.
    exact (LamaGraph.INet.Net.pair_disjoint P.A Ar N H a b c d Hap Hacd Heq).
  Qed.

  (** An active pair is symmetric in its two agents. Discharged by
      [LamaGraph.INet.Step.is_active_pair_sym]. *)
  Lemma is_active_pair_sym :
    forall (N : Net) (a b : id),
      is_active_pair N a b -> is_active_pair N b a.
  Proof.
    intros N a b Hap.
    exact (LamaGraph.INet.Step.is_active_pair_sym P.A Ar N a b Hap).
  Qed.

  (** Firing a rule on a well-formed net yields a well-formed net. Discharged
      by [LamaGraph.INet.Step.step_pres_wf]. *)
  Lemma step_pres_wf :
    forall (N N' : Net), step N N' -> well_formed N'.
  Proof.
    intros N N' H.
    exact (LamaGraph.INet.Step.step_pres_wf P.A P.S N N' H).
  Qed.

  (** Reducing an active pair leaves every other active pair intact, at the
      concrete ids (no isomorphism needed). Discharged by
      [LamaGraph.INet.SpliceProps.raw_splice_pres_pair]. *)
  Lemma splice_pres_pair :
    forall (N : Net) (a b c d : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d),
      is_active_pair (splice N a b r) c d.
  Proof.
    intros N a b c d r Hwf Hap_ab Hap_cd Hdisj.
    exact (LamaGraph.INet.SpliceProps.raw_splice_pres_pair P.A Ar N a b c d r
           Hwf Hap_ab Hap_cd Hdisj).
  Qed.

  (** Splicing a rule that [fires] at ([a], [b]) on a well-formed net yields a
      well-formed net. [fires N a b r] is unpacked into its conjuncts
      ([well_formed (ru_rhs r)], [conn_valid ...], the two [agent_label]
      equalities, the [sys_rules] lookup) to supply the concrete lemma's
      premises; [ru_lhs r] is destructed to witness [ru_lhs r = (alpha, beta)].
      Discharged by [LamaGraph.INet.SpliceWf.raw_splice_wf]. *)
  Lemma splice_wf :
    forall (N : Net) (a b : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap : is_active_pair N a b)
      (Hf : fires N a b r),
      well_formed (splice N a b r).
  Proof.
    intros N a b r Hwf Hap Hf.
    destruct Hf as [Hrhs [Hconn [Hol_a [Hol_b Hsys]]]].
    refine (LamaGraph.INet.SpliceWf.raw_splice_wf P.A Ar N a b r
           (fst (ru_lhs r)) (snd (ru_lhs r)) Hol_a Hol_b _ Hwf Hap Hrhs Hconn).
    destruct (ru_lhs r). reflexivity.
  Qed.

  (** The two double-splices of disjoint pairs are isomorphic. [fires N a b
      r1] is unpacked into ([Hr1], [Hc1], [Hol1], [Hol2], [Hs1]) and [fires N
      c d r2] into ([Hr2], [Hc2], [Hol3], [Hol4], [Hs2]); the concrete
      witness's conclusion is definitionally the interface's double-[splice]
      iso. Discharged by [LamaGraph.INet.Commutation.step_commuting]. *)
  Lemma step_commuting :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d)
      (Hf1 : fires N a b r1)
      (Hf2 : fires N c d r2),
      net_iso (splice (splice N a b r1) c d r2)
              (splice (splice N c d r2) a b r1).
  Proof.
    intros N a b c d r1 r2 Hwf Hap_ab Hap_cd Hdisj Hf1 Hf2.
    destruct Hf1 as [Hr1 [Hc1 [Hol1 [Hol2 Hs1]]]].
    destruct Hf2 as [Hr2 [Hc2 [Hol3 [Hol4 Hs2]]]].
    exact (LamaGraph.INet.Commutation.step_commuting P.A Ar N a b c d r1 r2
           Hwf Hap_ab Hap_cd Hdisj Hr1 Hr2 Hc1 Hc2 Hol1 Hol2 Hol3 Hol4).
  Qed.

  (** The two active pairs are the same, swapped, or disjoint — as a
      TYPE-SORTED [pair_case] witness. Re-derived computably from the
      [Prop]-sorted [active_pairs_trichotomy] via [Nat.eqb]. *)
  Lemma pair_case_exists :
    forall (N : Net) (H : well_formed N) (a b c d : id),
      is_active_pair N a b -> is_active_pair N c d ->
      pair_case id a b c d.
  Proof.
    intros N H a b c d Hap Hacd.
    destruct (Nat.eqb a c) eqn:Hac.
    - assert (Hac' : a = c). { exact (proj1 (PeanoNat.Nat.eqb_eq a c) Hac). }
      assert (Hbd : b = d). { apply (LamaGraph.INet.Net.pair_disjoint P.A Ar N H a b c d Hap Hacd). exact Hac'. }
      exact (@pc_same id a b c d Hac' Hbd).
    - destruct (Nat.eqb a d) eqn:Had.
      + assert (Had' : a = d). { exact (proj1 (PeanoNat.Nat.eqb_eq a d) Had). }
        assert (Hbc : b = c). { apply (LamaGraph.INet.Net.pair_disjoint P.A Ar N H a b d c Hap (LamaGraph.INet.Step.is_active_pair_sym P.A Ar N c d Hacd)). exact Had'. }
        exact (@pc_swapped id a b c d Had' Hbc).
      + assert (Hac_ne : a <> c). { exact (eqb_false_is_ne a c Hac). }
        assert (Had_ne : a <> d). { exact (eqb_false_is_ne a d Had). }
        assert (Hfull : a <> c /\ a <> d /\ b <> c /\ b <> d).
        { apply (LamaGraph.INet.Step.pair_disjoint_full P.A Ar N H a b c d Hap Hacd).
          intro Hsame.
          destruct Hsame as [H1|H1].
          - destruct H1 as [Hac'' Hbd]. apply Hac_ne. exact Hac''.
          - destruct H1 as [Had'' Hbc]. apply Had_ne. exact Had''. }
        destruct Hfull as [Hac_ne2 [Had_ne2 [Hbc_ne Hbd_ne]]].
        exact (@pc_disjoint id a b c d Hac_ne2 Had_ne2 Hbc_ne Hbd_ne).
  Qed.

  (** A step decomposes into the fired rule, the active pair, the source's
      well-formedness, the pair's activity, the rule's firing, and the iso by
      which the target represents the splice. Discharged by destructing the
      concrete [Step.step] and reconstructing. *)
  Lemma step_decomp : forall (N N' : Net), step N N' ->
    { r : Rule & { a : id & { b : id &
      { H : net_iso (splice N a b r) N' &
        well_formed N /\ is_active_pair N a b /\ fires N a b r } } } }.
  Proof.
    intros N N' H.
    destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso].
    refine (existT _ r (existT _ a (existT _ b (existT _ Hiso _)))).
    refine (conj Hwf (conj Hap _)).
    assert (Hfa : α = fst (ru_lhs r)). { rewrite Hlhs. simpl. reflexivity. }
    assert (Hsb : β = snd (ru_lhs r)). { rewrite Hlhs. simpl. reflexivity. }
    refine (conj (LamaGraph.INet.Agent.sys_valid_wf P.A P.S α β r Hr)
           (conj (LamaGraph.INet.Agent.sys_valid_conn P.A P.S α β r Hr)
                 (conj _ (conj _ _)))).
    - rewrite Hfa in Hla. exact Hla.
    - rewrite Hsb in Hlb. exact Hlb.
    - rewrite Hfa, Hsb in Hr. exact Hr.
  Qed.

  (** A step can be FORMED by splicing a firing rule at an active pair.
      Discharged by the concrete [Step.step_intro] constructor. *)
  Lemma step_intro :
    forall (N N' : Net) (a b : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap : is_active_pair N a b)
      (Hf : fires N a b r)
      (Hiso : net_iso (splice N a b r) N'),
      step N N'.
  Proof.
    intros N N' a b r Hwf Hap Hf Hiso.
    destruct Hf as [Hrhs [Hconn [Hol_a [Hol_b Hsys]]]].
    refine (Step.step_intro P.A P.S N N' a b (fst (ru_lhs r)) (snd (ru_lhs r)) r
           Hwf Hap Hol_a Hol_b Hsys _ Hiso).
    destruct (ru_lhs r). reflexivity.
  Qed.

  (** A step is compatible with isomorphism of the SOURCE. Discharged by
      [LamaGraph.INet.Rewrite.step_iso_compat_l]. *)
  Lemma step_iso_compat_l :
    forall (N1 N2 M : Net),
      net_iso N1 N2 -> step N1 M -> step N2 M.
  Proof.
    intros N1 N2 M Hiso H.
    exact (LamaGraph.INet.Rewrite.step_iso_compat_l P.A P.S N1 N2 M Hiso H).
  Qed.

  (** [net_iso] is an equivalence on well-formed nets. Discharged by
      [LamaGraph.INet.NetIso.net_iso_reflexive / net_iso_symmetric /
      net_iso_transitive]. *)
  Lemma net_iso_refl :
    forall (N : Net), well_formed N -> net_iso N N.
  Proof.
    intros N Hwf.
    exact (LamaGraph.INet.NetIso.net_iso_reflexive P.A Ar N Hwf).
  Qed.

  Lemma net_iso_sym :
    forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> net_iso N2 N1.
  Proof.
    intros N1 N2 Hiso Hwf.
    exact (LamaGraph.INet.NetIso.net_iso_symmetric P.A Ar N1 N2 Hiso Hwf).
  Qed.

  Lemma net_iso_trans :
    forall (N1 N2 N3 : Net), net_iso N1 N2 -> net_iso N2 N3 -> net_iso N1 N3.
  Proof.
    intros N1 N2 N3 H12 H23.
    exact (LamaGraph.INet.NetIso.net_iso_transitive P.A Ar N1 N2 N3 H12 H23).
  Qed.

  (** [net_iso] preserves well-formedness. Discharged by
      [LamaGraph.INet.NetIso.net_iso_pres_wf]. *)
  Lemma net_iso_pres_wf :
    forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> well_formed N2.
  Proof.
    intros N1 N2 Hiso Hwf.
    exact (LamaGraph.INet.NetIso.net_iso_pres_wf P.A Ar N1 N2 Hiso Hwf).
  Qed.

  (** Determinism: the rule fired at a physical pair (in either orientation)
      is unique. Follows from [fires]'s [sys_rules] conjunct: the rule is
      looked up by the pair's labels, and [sys_rules] is a function. *)
  Lemma fires_deterministic :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule),
      ((a = c /\ b = d) \/ (a = d /\ b = c)) ->
      fires N a b r1 -> fires N c d r2 -> r1 = r2.
  Proof.
    intros N a b c d r1 r2 Heq Hf1 Hf2.
    destruct Hf1 as [Hr1 [Hc1 [Hol1a [Hol1b Hs1]]]].
    destruct Hf2 as [Hr2 [Hc2 [Hol2a [Hol2b Hs2]]]].
    destruct Heq as [Hsame | Hswap].
    - (* same physical pair: (a,b) = (c,d) *)
      destruct Hsame as [Hac Hbd]. subst.
      assert (Hfa : fst (ru_lhs r1) = fst (ru_lhs r2)).
      { rewrite Hol1a in Hol2a. injection Hol2a; intros; assumption. }
      assert (Hsb : snd (ru_lhs r1) = snd (ru_lhs r2)).
      { rewrite Hol1b in Hol2b. injection Hol2b; intros; assumption. }
      rewrite <- Hfa, <- Hsb in Hs2.
      rewrite Hs1 in Hs2. injection Hs2; intros; subst; reflexivity.
    - (* swapped: (a,b) = (d,c) *)
      destruct Hswap as [Had Hbc].
      assert (Hfa : fst (ru_lhs r1) = snd (ru_lhs r2)).
      { rewrite <- Had in Hol2b. rewrite Hol1a in Hol2b. injection Hol2b; intros; assumption. }
      assert (Hsb : snd (ru_lhs r1) = fst (ru_lhs r2)).
      { rewrite <- Hbc in Hol2a. rewrite Hol1b in Hol2a. injection Hol2a; intros; assumption. }
      rewrite Hfa, Hsb in Hs1.
      rewrite <- (sys_sym P.S (fst (ru_lhs r2)) (snd (ru_lhs r2))) in Hs1.
      rewrite Hs1 in Hs2. injection Hs2; intros; subst; reflexivity.
  Qed.

  (** A rule that fires at BOTH orientations of a pair is orientation-symmetric
      (its LHS is symmetric AND its interface is half-swap-symmetric). The
      label symmetry is read off the two [agent_label] equalities; the
      [conn_half_sym] conjunct comes from the system's [sys_half_sym] (the
      [sys_rules … = Some r] conjunct of [fires] supplies its premise). *)
  Lemma fires_swapped_symmetric :
    forall (N : Net) (a b : id) (r : Rule),
      fires N a b r -> fires N b a r -> orientation_symmetric r.
  Proof.
    intros N a b r Hf1 Hf2.
    unfold orientation_symmetric.
    destruct Hf1 as [Hwf1 [Hc1 [Hol1a [Hol1b Hs1]]]].
    destruct Hf2 as [Hwf2 [Hc2 [Hol2a [Hol2b Hs2]]]].
    assert (Hlabel : fst (ru_lhs r) = snd (ru_lhs r)).
    { rewrite Hol1a in Hol2b. injection Hol2b; intros; assumption. }
    split.
    - exact Hlabel.
    - split.
      + exact Hc1.
      + exact (sys_half_sym P.S (fst (ru_lhs r)) (snd (ru_lhs r)) r Hs1 Hlabel).
  Qed.

  (** Splicing an orientation-symmetric rule at ([a], [b]) is isomorphic to
      splicing it at ([b], [a]). *)
  Lemma orientation_symmetric_swap :
    forall (N : Net) (a b : id) (r : Rule),
      orientation_symmetric r ->
      net_iso (splice N a b r) (splice N b a r).
  Proof.
    intros N a b r Hsym.
    unfold orientation_symmetric in Hsym.
    unfold splice.
    refine (@NetIso.mkNetIso P.A Ar (raw_splice P.A Ar N a b r) (raw_splice P.A Ar N b a r) (fun x => x) _ (fun a1 a2 _ _ Heq => Heq) _).
    - (* agents: the filter drops [a] and [b] regardless of order (andb_comm). *)
      assert (Heq : LamaGraph.INet.RawSplice.splice_agents P.A N a b r = LamaGraph.INet.RawSplice.splice_agents P.A N b a r).
      { unfold LamaGraph.INet.RawSplice.splice_agents.
        f_equal.
        f_equal.
        apply functional_extensionality. intros p. rewrite andb_comm. reflexivity. }
      change (nt_agents (raw_splice P.A Ar N a b r)) with (LamaGraph.INet.RawSplice.splice_agents P.A N a b r).
      change (nt_agents (raw_splice P.A Ar N b a r)) with (LamaGraph.INet.RawSplice.splice_agents P.A N b a r).
      (* [map (fun p => (fst p, snd p))] is pointwise the identity. *)
      assert (Hmap : forall L : list (nat * P.A),
                 map (fun p : nat * P.A => (fst p, snd p)) L = L).
      { intro L. induction L as [| x L' IH];
        [ simpl; reflexivity
        | simpl; rewrite IH; f_equal; destruct x; reflexivity ]. }
      rewrite (Hmap (LamaGraph.INet.RawSplice.splice_agents P.A N a b r)).
      rewrite <- Heq.
      exact (Permutation_refl _).
    - (* links: the goal's canonicalizing map [M] is pointwise the
         identity-on-canonical [mk_link (fst l) (snd l)] (pair-eta on each
         endpoint), and [splice_links] is canonical (splice_links_canonical),
         so [map M] is the identity on both sides; the crux is that P1 is equal
         (splice_links_P1_half_swap), P2 is identical, and P3 is permuted
         (wire_links_half_swap). *)
      destruct Hsym as [Hlabel [Hvalid Hsym2]].
      set (M := fun l : nat * nat * (nat * nat) => mk_link (fst (fst l), snd (fst l)) (fst (snd l), snd (snd l))).
      change (nt_links (raw_splice P.A Ar N a b r)) with (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r).
      change (nt_links (raw_splice P.A Ar N b a r)) with (LamaGraph.INet.RawSplice.splice_links P.A Ar N b a r).
      change (map (fun l : nat * nat * (nat * nat) => mk_link (fst (fst l), snd (fst l)) (fst (snd l), snd (snd l))) (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r)) with (map M (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r)).
      (* [M] is pointwise [mk_link (fst l) (snd l)] (pair-eta on each endpoint). *)
      assert (Hmap_eq : forall l : nat * nat * (nat * nat), M l = mk_link (fst l) (snd l)).
      { intro l. unfold M.
        assert (H1 : (fst (fst l), snd (fst l)) = fst l). { destruct (fst l) as [x y]. reflexivity. }
        assert (H2 : (fst (snd l), snd (snd l)) = snd l). { destruct (snd l) as [z w]. reflexivity. }
        rewrite H1, H2. reflexivity. }
      assert (Hcrux : Permutation (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r) (LamaGraph.INet.RawSplice.splice_links P.A Ar N b a r)).
      { unfold LamaGraph.INet.RawSplice.splice_links.
        rewrite (LamaGraph.INet.HalfSwap.splice_links_P1_half_swap P.A Ar N a b r Hlabel Hvalid Hsym2).
        set (P1ba := map (fun l => mk_link (fst (rewire_link P.A Ar N b a r l)) (snd (rewire_link P.A Ar N b a r l))) (filter (fun l => negb (is_main_main_link b a l) && negb (link_incident_wire_bound P.A Ar b a r l)) (nt_links N))).
        set (P2 := map (fun l => mk_link (freshen_pr P.A N (fst l)) (freshen_pr P.A N (snd l))) (nt_links (ru_rhs r))).
        set (P3ab := wire_links P.A Ar N a b r).
        set (P3ba := wire_links P.A Ar N b a r).
        change (Permutation (P1ba ++ P2 ++ P3ab) (P1ba ++ P2 ++ P3ba)).
        refine (@Permutation_app _ P1ba (P2 ++ P3ab) P1ba (P2 ++ P3ba) _ _).
        - exact (Permutation_refl _).
        - refine (@Permutation_app _ P2 P3ab P2 P3ba _ _).
          + exact (Permutation_refl _).
          + exact (LamaGraph.INet.HalfSwap.wire_links_half_swap P.A Ar N a b r Hlabel Hvalid Hsym2). }
      (* [map M] is the identity on the LHS splice_links list (it is canonical). *)
      assert (Hcanon_ab : map M (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r) = LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r).
      { rewrite (map_ext M (fun l => mk_link (fst l) (snd l)) Hmap_eq (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r)).
        exact (LamaGraph.INet.HalfSwap.splice_links_canonical P.A Ar N a b r). }
      rewrite Hcanon_ab.
      exact Hcrux.
   Qed.

  (** Splicing at ([a], [b]) with [r1] preserves the firing of a DISJOINT pair
      ([c], [d]) with [r2]. *)
  Lemma splice_pres_fires :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d)
      (Hf1 : fires N a b r1)
      (Hf2 : fires N c d r2),
      fires (splice N a b r1) c d r2.
  Proof.
    intros N a b c d r1 r2 Hwf Hap_ab Hap_cd Hdisj Hf1 Hf2.
    destruct Hf2 as [Hr2 [Hc2 [Hol_c [Hol_d Hs2]]]].
    destruct Hdisj as [Hac [Had [Hbc Hbd]]].
    refine (conj Hr2 (conj Hc2 (conj _ (conj _ Hs2)))).
    - assert (Hac2 : has_agent P.A N c).
      { unfold has_agent. rewrite Hol_c. discriminate. }
      assert (Hlab : agent_label P.A (splice N a b r1) c = agent_label P.A N c).
      { change (splice N a b r1) with (raw_splice P.A Ar N a b r1).
        exact (LamaGraph.INet.SpliceProps.raw_splice_pres_label P.A Ar N a b r1 c
               (fun H => Hac (eq_sym H)) (fun H => Hbc (eq_sym H)) Hac2). }
      rewrite Hlab. exact Hol_c.
    - assert (Had2 : has_agent P.A N d).
      { unfold has_agent. rewrite Hol_d. discriminate. }
      assert (Hlab : agent_label P.A (splice N a b r1) d = agent_label P.A N d).
      { change (splice N a b r1) with (raw_splice P.A Ar N a b r1).
        exact (LamaGraph.INet.SpliceProps.raw_splice_pres_label P.A Ar N a b r1 d
               (fun H => Had (eq_sym H)) (fun H => Hbd (eq_sym H)) Had2). }
      rewrite Hlab. exact Hol_d.
  Qed.

  (**************************************************************************)
  (** ** Option B: the concrete splice-block decomposition *)

  (* An id is an agent of the net. *)
  Definition has_agent (N : Net) (x : id) : Prop := has_agent P.A N x.

  (* A concrete block: the agents and links of one part of a splice. *)
  Definition Block := list (nat * P.A) * list (port_ref * port_ref).

  (* The three blocks of [raw_splice N a b r]: kept, fresh, wire. These are
     exactly the three components of [splice_agents] / [splice_links] (see
     [LamaGraph.INet.RawSplice]). *)
  Definition blk_kept_agents (N : Net) (a b : id) : list (nat * P.A) :=
    filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N).
  Definition blk_fresh_agents (N : Net) (r : Rule) : list (nat * P.A) :=
    map (fun p => (fresh_id P.A N (fst p), snd p)) (nt_agents (ru_rhs r)).
  Definition blk_kept_links (N : Net) (a b : id) (r : Rule) : list (port_ref * port_ref) :=
    map (fun l => mk_link (fst (rewire_link P.A Ar N a b r l))
                          (snd (rewire_link P.A Ar N a b r l)))
        (filter (fun l => negb (is_main_main_link a b l)
                          && negb (link_incident_wire_bound P.A Ar a b r l))
                (nt_links N)).
  Definition blk_fresh_links (N : Net) (r : Rule) : list (port_ref * port_ref) :=
    map (fun l => mk_link (freshen_pr P.A N (fst l)) (freshen_pr P.A N (snd l)))
        (nt_links (ru_rhs r)).
  Definition blk_wire_links (N : Net) (a b : id) (r : Rule) : list (port_ref * port_ref) :=
    wire_links P.A Ar N a b r.

  Definition splice_decomp (N : Net) (a b : id) (r : Rule) : Block * (Block * Block) :=
    ((blk_kept_agents N a b, blk_kept_links N a b r),
     ((blk_fresh_agents N r, blk_fresh_links N r),
      (nil, blk_wire_links N a b r))).

  Definition splice_combine (kb : Block) (fb : Block) (wb : Block) : Net :=
    mkNet P.A (fst kb ++ fst fb ++ fst wb) (snd kb ++ snd fb ++ snd wb).

  Lemma splice_is_decomp :
    forall (N : Net) (a b : id) (r : Rule),
      splice N a b r =
      splice_combine (fst (splice_decomp N a b r))
                     (fst (snd (splice_decomp N a b r)))
                     (snd (snd (splice_decomp N a b r))).
  Proof.
    intros N a b r.
    change (splice N a b r) with (raw_splice P.A Ar N a b r).
    change (raw_splice P.A Ar N a b r) with
           (mkNet P.A (LamaGraph.INet.RawSplice.splice_agents P.A N a b r)
                      (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r)).
    unfold splice_decomp, splice_combine.
    (* agents: splice_agents = kept ++ fresh ++ nil *)
    assert (Hag : LamaGraph.INet.RawSplice.splice_agents P.A N a b r
                  = blk_kept_agents N a b ++ blk_fresh_agents N r ++ nil).
    { unfold blk_kept_agents, blk_fresh_agents.
      rewrite app_nil_r.
      change (filter (fun p : nat * P.A => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N)
              ++ map (fun p : nat * P.A => (fresh_id P.A N (fst p), snd p)) (nt_agents (ru_rhs r)))
           with (LamaGraph.INet.RawSplice.splice_agents P.A N a b r).
      reflexivity. }
    (* links: splice_links = kept ++ fresh ++ wire *)
    assert (Hlk : LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r
                  = blk_kept_links N a b r ++ blk_fresh_links N r ++ blk_wire_links N a b r).
    { unfold blk_kept_links, blk_fresh_links, blk_wire_links.
      change (map (fun l : port_ref * port_ref =>
                    mk_link (fst (rewire_link P.A Ar N a b r l))
                            (snd (rewire_link P.A Ar N a b r l)))
                (filter (fun l : port_ref * port_ref =>
                          negb (is_main_main_link a b l)
                          && negb (link_incident_wire_bound P.A Ar a b r l))
                        (nt_links N))
              ++ map (fun l : port_ref * port_ref =>
                       mk_link (freshen_pr P.A N (fst l)) (freshen_pr P.A N (snd l)))
                     (nt_links (ru_rhs r))
              ++ wire_links P.A Ar N a b r)
           with (LamaGraph.INet.RawSplice.splice_links P.A Ar N a b r).
      reflexivity. }
    rewrite Hag, Hlk.
    reflexivity.
  Qed.

  (* A renaming [f] carries a block [B1] to a block [B2]: the agents and links
     of [B1], renamed by [f] (links canonicalized), are Permutations of those
     of [B2]. *)
  Definition carries (f : id -> id) (B1 B2 : Block) : Prop :=
    Permutation (map (fun p : nat * P.A => (f (fst p), snd p)) (fst B1)) (fst B2)
    /\ Permutation (map (fun l : port_ref * port_ref =>
                          mk_link (f (fst (fst l)), snd (fst l))
                                  (f (fst (snd l)), snd (snd l))) (snd B1)) (snd B2).

  (* The block-correspondence -> isomorphism principle: a renaming that carries
     the three blocks of one splice to the three of another (and is injective on
     the source's agents) witnesses an isomorphism between the two splices. The
     agent and link Permutations follow by concatenating the per-block
     Permutations ([Permutation_app] + [map_app]). *)
  Lemma splice_block_iso :
    forall (N1 N2 : Net) (a1 b1 a2 b2 : id) (r1 r2 : Rule) (f : id -> id),
      carries f (fst (splice_decomp N1 a1 b1 r1)) (fst (splice_decomp N2 a2 b2 r2)) ->
      carries f (fst (snd (splice_decomp N1 a1 b1 r1))) (fst (snd (splice_decomp N2 a2 b2 r2))) ->
      carries f (snd (snd (splice_decomp N1 a1 b1 r1))) (snd (snd (splice_decomp N2 a2 b2 r2))) ->
      (forall x y, has_agent (splice N1 a1 b1 r1) x -> has_agent (splice N1 a1 b1 r1) y -> f x = f y -> x = y) ->
      net_iso (splice N1 a1 b1 r1) (splice N2 a2 b2 r2).
  Proof.
    intros N1 N2 a1 b1 a2 b2 r1 r2 f Hk Hf Hw Hinj.
    change (splice N1 a1 b1 r1) with (raw_splice P.A Ar N1 a1 b1 r1).
    change (splice N2 a2 b2 r2) with (raw_splice P.A Ar N2 a2 b2 r2).
    set (N1' := raw_splice P.A Ar N1 a1 b1 r1).
    set (N2' := raw_splice P.A Ar N2 a2 b2 r2).
    set (amap := fun p : nat * P.A => (f (fst p), snd p)).
    set (lmap := fun l : port_ref * port_ref =>
                  mk_link (f (fst (fst l)), snd (fst l)) (f (fst (snd l)), snd (snd l))).
    refine (mkNetIso f _ _ _).
    - (* ni_agents: the agents of each splice are kept ++ fresh (no wire agents). *)
      change (Permutation (map amap (nt_agents N1')) (nt_agents N2')).
      change (nt_agents N1') with (blk_kept_agents N1 a1 b1 ++ blk_fresh_agents N1 r1).
      change (nt_agents N2') with (blk_kept_agents N2 a2 b2 ++ blk_fresh_agents N2 r2).
      rewrite map_app.
      apply Permutation_app.
      + exact (proj1 Hk).
      + exact (proj1 Hf).
    - (* ni_inj *)
      exact Hinj.
    - (* ni_links: the links of each splice are kept ++ fresh ++ wire. *)
      change (Permutation (map lmap (nt_links N1')) (nt_links N2')).
      simpl.
      change (splice_links P.A Ar N1 a1 b1 r1) with
             (blk_kept_links N1 a1 b1 r1 ++ blk_fresh_links N1 r1 ++ blk_wire_links N1 a1 b1 r1).
      change (splice_links P.A Ar N2 a2 b2 r2) with
             (blk_kept_links N2 a2 b2 r2 ++ blk_fresh_links N2 r2 ++ blk_wire_links N2 a2 b2 r2).
      (* [map lmap (k ++ f ++ w)] = [map lmap k ++ map lmap (f ++ w)] by [map_app]. *)
      rewrite map_app.
      apply Permutation_app.
      + exact (proj2 Hk).
      + rewrite map_app.
        apply Permutation_app.
        * exact (proj2 Hf).
        * exact (proj2 Hw).
  Qed.

  (* The [NetSig.step_commuting] law is discharged by the [step_commuting]
     lemma above, lifted from [LamaGraph.INet.Commutation.step_commuting].
     The earlier blockwise [commutation_blocks_correspond] axiom here was
     false as stated: the kept-block lengths of the two double-splices
     differ by |rhs r1| - |rhs r2|. *)
  (* An active pair consists of two agents present in the net. *)
  Lemma is_active_pair_has_agents :
    forall (N : Net) (a b : id),
      is_active_pair N a b -> has_agent N a /\ has_agent N b.
  Proof.
    intros N a b H.
    unfold is_active_pair in H.
    destruct H as [_ [Ha [Hb _]]].
    split; assumption.
  Qed.

  (* Iso-preservation lifts from the concrete [LamaGraph.INet.NetIso] and
     [LamaGraph.INet.Rewrite] lemmas; [net_iso], [iso_map] and [splice] are
     definitionally the concrete [net_iso]/[ni_map]/[raw_splice].
     [net_iso_pres_active_pair] is lifted from
     [LamaGraph.INet.NetIso.net_iso_pres_active_pair]. *)
  Lemma net_iso_pres_active_pair :
    forall (N1 N2 : Net) (a b : id) (Hiso : net_iso N1 N2),
      is_active_pair N1 a b
      -> is_active_pair N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b).
  Proof.
    intros N1 N2 a b Hiso H.
    exact (net_iso_pres_active_pair P.A Ar N1 N2 Hiso a b H).
  Qed.

  (* Fires is preserved across an isomorphism: the source must be
     well-formed, since label preservation ([net_iso_label]) needs it.
     Lifted from [LamaGraph.INet.NetIso.net_iso_label]. *)
  Lemma net_iso_pres_fires :
    forall (N1 N2 : Net) (a b : id) (r : Rule)
      (Hiso : net_iso N1 N2) (Hwf : well_formed N1),
      fires N1 a b r -> fires N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b) r.
  Proof.
    intros N1 N2 a b r Hiso Hwf Hf.
    destruct Hf as [Hrhs [Hconn [Hla [Hlb Hsys]]]].
    assert (Haa : has_agent N1 a).
    { unfold has_agent, Net.has_agent. rewrite Hla. discriminate. }
    assert (Hba : has_agent N1 b).
    { unfold has_agent, Net.has_agent. rewrite Hlb. discriminate. }
    refine (conj Hrhs (conj Hconn (conj _ (conj _ Hsys)))).
    - change (agent_label P.A N2 (ni_map Hiso a) = Some (fst (ru_lhs r))).
      rewrite (net_iso_label P.A Ar N1 N2 Hiso Hwf a Haa).
      exact Hla.
    - change (agent_label P.A N2 (ni_map Hiso b) = Some (snd (ru_lhs r))).
      rewrite (net_iso_label P.A Ar N1 N2 Hiso Hwf b Hba).
      exact Hlb.
  Qed.

  (* Splicing commutes with a source isomorphism: the source must be
     well-formed, as required by [raw_splice_iso_compat]. Lifted from
     [LamaGraph.INet.Rewrite.raw_splice_iso_compat]. *)
  Lemma splice_iso_compat :
    forall (N1 N2 : Net) (a b : id) (r : Rule)
      (Hiso : net_iso N1 N2)
      (Hwf : well_formed N1)
      (Haa : has_agent N1 a)
      (Hba : has_agent N1 b),
      net_iso (splice N1 a b r) (splice N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b) r).
  Proof.
    intros N1 N2 a b r Hiso Hwf Haa Hba.
    exact (raw_splice_iso_compat P.A Ar N1 N2 Hiso a b r Haa Hba Hwf).
  Qed.

End ListNet.

(** [ListMath] instantiates the representation-independent math functor
    [MakeMath] over the concrete list instance [ListNet]: the math theorems
    (trichotomy, diamond, confluence, nf_unique) are inherited by the concrete
    net by this single instantiation. *)
Module ListMath (P : NetParam).
  Module LN := ListNet P.
  Include MakeMath LN.
End ListMath.
