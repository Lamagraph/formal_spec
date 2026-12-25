(**
 * MakeMath — the representation-independent math core.
 *
 * This module is the math FUNCTOR of the INet stack: it takes a [NetSig]
 * instance [M] and proves the math theorems using ONLY the [M] laws. It is
 * representation-independent — it never references lists, [Nat.eqb],
 * [comm_map], or any concrete INet module (LamaGraph.INet.Net,
 * LamaGraph.INet.Agent, LamaGraph.INet.Splice, ...). The theorems are proved
 * ONCE over the interface, and every concrete instance inherits them by
 * instantiation ([Module ListMath := MakeMath ListNet.]).
 *
 * Contents:
 * - [step_star] / [step_star_iso] / [is_normal_form] — the interface versions
 *   of the concrete reachability / normal-form notions (defined locally from
 *   the interface components).
 * - [pair_disjoint_full] — DERIVED from [M.pair_disjoint] alone (plus
 *   [M.is_active_pair_sym] and classical logic): the four-inequality form of
 *   disjointness.
 * - [step_pres_wf], [pair_case_exists], [step_iso_compat_l] — DERIVED laws
 *   (see their sections): [M] needs only the 18 irreducible laws (all Parameters).
 * - [active_pairs_trichotomy] — PROVED over the interface (the one real proof
 *   of this module): two active pairs in a well-formed net are either the same
 *   pair (in either orientation) or fully disjoint.
 * - [diamond] — PROVED over the interface: the one-step diamond (two steps
 *   from [N] land on nets with a common reduct up to isomorphism). Case-splits
 *   on the [Type]-sorted [pair_case_exists] (same / swapped / disjoint pair).
  * - [nf_unique] — PROVED over the interface (from [confluence] + the normal-
  *   form property): two normal forms reachable from [N] are isomorphic.
   * - [diamond_bounded] — the one-step diamond with a BOUND on the witness:
   *   the common reduct is reached from each side by at most one step (up to
   *   isomorphism). This bound is what makes the strong-confluence induction
   *   go through.
   * - [strong_confluence] — PROVED over the interface (the SN-free route): if
   *   [N1] is reachable from [N] (up to isomorphism) and [N2] is one step from
   *   [N], then [N1] and [N2] have a common reduct (up to isomorphism). Proved
   *   by induction on the [step_star] derivation, applying [diamond_bounded]
   *   to the peak and case-splitting on the bounded (0-or-1-step) witness.
   * - [confluence] — PROVED over the interface (Church-Rosser): two nets
   *   reachable from [N] (up to isomorphism) have a common reduct (up to
   *   isomorphism). Proved from [strong_confluence] via [confluence_one_step]
   *   (an induction on the second derivation, polymorphic in the first): the
   *   standard SN-free route, strong confluence (one star, one step) implies
   *   confluence (two stars) without needing strong normalization.
   * - Helper lemmas for the confluence proofs: [step_star_pres_wf],
   *   [star_iso_source], [step_star_iso_compat_source], [step_star_trans],
   *   [step_star_iso_trans], [nf_no_step], [nf_reachable_is_self],
   *   [star_len], [star_len_zero_is_refl], [confluence_one_step].
 *
 * Dependency: [NetSig] only (plus [Stdlib.Logic.Classical] for [classic]).
 *)

Require Import NetSig.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.micromega.Lia.

(* [type_scope] makes [*] the dependent-pair (sigT) constructor throughout the
   module, matching the [step_star_iso] / [dia_side] notation. *)
Open Scope type_scope.

Module MakeMath (M : NetSig).

  (* [*] is the dependent-pair (sigT) constructor throughout the module. *)
  Open Scope type_scope.

  (**************************************************************************)
  (** ** Reachability and normal forms (interface versions) *)

  (** [step_star] is the reflexive-transitive closure of [M.step]. It is
      [Type]-sorted (not [Prop]) to match the concrete
      [LamaGraph.INet.Step.step_star]: the confluence proof inducts on a
      [step_star] hypothesis into a [Type]-sorted sig goal, which a [Prop]
      inductive cannot support. *)
  Inductive step_star : M.Net -> M.Net -> Type :=
  | step_star_refl : forall (N : M.Net), step_star N N
  | step_star_cons : forall (N N' P : M.Net),
      M.step N N' -> step_star N' P -> step_star N P.

  (** [step_star_iso N1 N2] holds when [N2] is reachable from [N1] by a
      finite (possibly empty) sequence of steps, up to renaming: some concrete
      net [P] with [N1 ->* P] is isomorphic to [N2]. This is the reachability
      notion appropriate for the "nets up to renaming" model: the concrete
      [step_star] is not closed under isomorphism of its target in the
      zero-step case, so a diamond stated with [step_star] alone is false when
      two steps fire the same pair and yield distinct representatives of one
      isomorphism class. [step_star_iso] fixes this by allowing the target to
      be matched up to [M.net_iso]. (Interface version of
      [LamaGraph.INet.Step.step_star_iso].) *)
  Definition step_star_iso (N1 N2 : M.Net) : Type :=
    { P : M.Net & step_star N1 P * M.net_iso P N2 }.

  (** [is_normal_form N] holds when [N] contains no active (reducible) pair:
      no rule can fire on it. (Interface version of
      [LamaGraph.INet.Step.is_normal_form].) *)
  Definition is_normal_form (N : M.Net) : Prop :=
    forall a b : M.id, ~ M.is_active_pair N a b.

  (**************************************************************************)
  (** ** Derived law: step_pres_wf *)

  (** A step preserves well-formedness. DERIVED from [M.step_decomp],
      [M.splice_wf], and [M.net_iso_pres_wf]: the step's target is
      isomorphic to the splice of a firing rule at an active pair of a
      well-formed net, and that splice is well-formed. This replaces the
      former [step_pres_wf] law in the interface. *)
  Lemma step_pres_wf (N N' : M.Net) (H : M.step N N') : M.well_formed N'.
  Proof.
    destruct (M.step_decomp N N' H) as [r [a [b [Hiso [Hwf [Hap Hf]]]]]].
    exact (M.net_iso_pres_wf (M.splice N a b r) N' Hiso
             (M.splice_wf N a b r Hwf Hap Hf)).
  Qed.

  (**************************************************************************)
  (** ** Derived law: step_iso_compat_l *)

  (** A step is compatible with isomorphism of the SOURCE: if [N1] steps to
      [M] and [N2] is isomorphic to [N1], then [N2] steps to [M]. DERIVED from
      the basic iso-preservation laws ([M.net_iso_pres_wf],
      [M.net_iso_pres_active_pair], [M.net_iso_pres_fires]) and the
      splice-iso-compatibility ([M.splice_iso_compat]). This replaces the
      former [step_iso_compat_l] law in the interface. *)
  Lemma step_iso_compat_l (N1 N2 M : M.Net)
      (Hiso : M.net_iso N1 N2) (H : M.step N1 M) :
    M.step N2 M.
  Proof.
    destruct (M.step_decomp N1 M H) as [r [a [b [Hiso0 [Hwf [Hap Hf]]]]]].
    set (a' := M.iso_map N1 N2 Hiso a).
    set (b' := M.iso_map N1 N2 Hiso b).
    assert (Hwf2 : M.well_formed N2).
    { exact (M.net_iso_pres_wf N1 N2 Hiso Hwf). }
    assert (Hap2 : M.is_active_pair N2 a' b').
    { exact (M.net_iso_pres_active_pair N1 N2 a b Hiso Hap). }
    assert (Hf2 : M.fires N2 a' b' r).
    { exact (M.net_iso_pres_fires N1 N2 a b r Hiso Hwf Hf). }
    assert (Hhelper : M.net_iso (M.splice N1 a b r) (M.splice N2 a' b' r)).
    { exact (M.splice_iso_compat N1 N2 a b r Hiso Hwf Hap). }
    assert (HwfS1 : M.well_formed (M.splice N1 a b r)).
    { exact (M.splice_wf N1 a b r Hwf Hap Hf). }
    refine (M.step_intro N2 M a' b' r Hwf2 Hap2 Hf2 _).
    exact (M.net_iso_trans (M.splice N2 a' b' r) (M.splice N1 a b r) M
           (M.net_iso_sym (M.splice N1 a b r) (M.splice N2 a' b' r)
                          Hhelper HwfS1)
           Hiso0).
  Qed.

  (**************************************************************************)
  (** ** Derived law: pair_disjoint_full *)

  (** Two DISTINCT active pairs in a well-formed net share no agents at all:
      they are pairwise disjoint. This is the four-inequality form of
      [M.pair_disjoint], derived from it alone (plus [M.is_active_pair_sym]
      and classical logic). The premise [Hdist] says the two pairs are not the
      same pair in either orientation. (Interface version of
      [LamaGraph.INet.Step.pair_disjoint_full].) *)
  Lemma pair_disjoint_full (N : M.Net) (H : M.well_formed N)
        (a b c d : M.id)
        (Hab : M.is_active_pair N a b)
        (Hcd : M.is_active_pair N c d)
        (Hdist : ~ ((a = c /\ b = d) \/ (a = d /\ b = c))) :
    a <> c /\ a <> d /\ b <> c /\ b <> d.
  Proof.
    split; [ | split; [ | split; [ | ]]].
    - (* a <> c *)
      intro Hac.
      apply Hdist. left. split; [exact Hac | ].
      apply (M.pair_disjoint N H a b c d Hab Hcd). exact Hac.
    - (* a <> d *)
      intro Had.
      apply Hdist. right. split; [exact Had | ].
      apply (M.pair_disjoint N H a b d c Hab (M.is_active_pair_sym N c d Hcd)).
      exact Had.
    - (* b <> c *)
      intro Hbc.
      apply Hdist. right. split.
      + apply (M.pair_disjoint N H b a c d (M.is_active_pair_sym N a b Hab) Hcd).
        exact Hbc.
      + exact Hbc.
    - (* b <> d *)
      intro Hbd.
      apply Hdist. left. split.
      + apply (M.pair_disjoint N H b a d c
           (M.is_active_pair_sym N a b Hab) (M.is_active_pair_sym N c d Hcd)).
        exact Hbd.
      + exact Hbd.
  Qed.

  (**************************************************************************)
  (** ** Derived law: pair_case_exists *)

  (** The two active pairs are the same, swapped, or disjoint — as a
      [Type]-sorted [pair_case] witness. DERIVED from [M.pair_disjoint],
      [M.is_active_pair_sym], the derived [pair_disjoint_full], and the
      decidable-equality data [M.id_dec]: case-splitting on [id_dec]
      eliminates a [Type] to build a [Type], so no [Prop]-to-[Type]
      elimination is needed. This replaces the former [pair_case_exists]
      law in the interface. *)
  Lemma pair_case_exists (N : M.Net) (H : M.well_formed N)
        (a b c d : M.id)
        (Hab : M.is_active_pair N a b)
        (Hcd : M.is_active_pair N c d) :
    pair_case M.id a b c d.
  Proof.
    destruct (M.id_dec a c) as [Hac | Hac].
    - exact (@pc_same M.id a b c d Hac
              (M.pair_disjoint N H a b c d Hab Hcd Hac)).
    - destruct (M.id_dec a d) as [Had | Had].
      + exact (@pc_swapped M.id a b c d Had
              (M.pair_disjoint N H a b d c Hab (M.is_active_pair_sym N c d Hcd) Had)).
      + assert (Hdist : ~ ((a = c /\ b = d) \/ (a = d /\ b = c))).
        { intros Hsame. destruct Hsame as [[Hac' _] | [Had' _]].
          - exact (Hac Hac').
          - exact (Had Had'). }
        destruct (pair_disjoint_full N H a b c d Hab Hcd Hdist)
          as [Hac' [Had' [Hbc' Hbd']]].
        exact (@pc_disjoint M.id a b c d Hac' Had' Hbc' Hbd').
  Qed.

  (**************************************************************************)
  (** ** The trichotomy (PROVED over the interface) *)

  (** Two active pairs in a well-formed net are either the same pair (in either
      orientation) or fully disjoint (sharing no agent). This trichotomy is the
      case split used by the confluence proof. PROVED over the interface from
      [M.pair_disjoint] + [M.is_active_pair_sym] + the derived
      [pair_disjoint_full] + [classic]. It does NOT use [M.splice_pres_pair]
      (that is for the diamond, not the trichotomy).
      (Interface version of [LamaGraph.INet.Step.active_pairs_trichotomy].) *)
  Lemma active_pairs_trichotomy (N : M.Net) (H : M.well_formed N)
        (a b c d : M.id)
        (Hab : M.is_active_pair N a b)
        (Hcd : M.is_active_pair N c d) :
    (a = c /\ b = d) \/ (a = d /\ b = c) \/ (a <> c /\ a <> d /\ b <> c /\ b <> d).
  Proof.
    destruct (classic (a = c)) as [Hac|Hac].
    - (* a = c: then b = d by pair_disjoint. *)
      left. split; [exact Hac | ].
      apply (M.pair_disjoint N H a b c d Hab Hcd). exact Hac.
    - (* a <> c *)
      destruct (classic (a = d)) as [Had|Had].
      + (* a = d: then b = c by pair_disjoint (second pair swapped). *)
        right. left. split; [exact Had | ].
        apply (M.pair_disjoint N H a b d c Hab (M.is_active_pair_sym N c d Hcd)). exact Had.
      + (* a <> c and a <> d: the pairs are distinct in both orientations, hence
           fully disjoint. *)
        right. right.
        apply (pair_disjoint_full N H a b c d Hab Hcd).
        { intro Hsame.
          destruct Hsame as [H1|H1].
          - destruct H1 as [Hac' Hbd]. apply Hac. exact Hac'.
          - destruct H1 as [Had' Hbc]. apply Had. exact Had'. }
  Qed.

  (**************************************************************************)
  (** ** Helper lemmas for the confluence theorems *)

  (** [step_star] preserves well-formedness: a net reachable from a
      well-formed net is well-formed. Derived from [step_pres_wf]. *)
  Lemma step_star_pres_wf (N P : M.Net) (Hwf : M.well_formed N)
        (Hss : step_star N P) : M.well_formed P.
  Proof.
    induction Hss as [N0 | N0 N' P0 Hstep Hss2 IH].
    - exact Hwf.
    - exact (IH (step_pres_wf N0 N' Hstep)).
  Qed.

  (** [step_star_iso] carries well-formedness from source to target: if [N2]
      is reachable from [N1] up to renaming and [N1] is well-formed, so is
      [N2]. Derived from [step_star_pres_wf] + [M.net_iso_pres_wf]. *)
  Lemma star_iso_source (N1 N2 : M.Net) (H : step_star_iso N1 N2)
        (Hwf : M.well_formed N1) : M.well_formed N2.
  Proof.
    simpl in H.
    destruct H as [P Hrest].
    destruct Hrest as [Hss Hiso].
    exact (M.net_iso_pres_wf P N2 Hiso (step_star_pres_wf N1 P Hwf Hss)).
  Qed.

  (** [step_star] is compatible with isomorphism of the SOURCE, up to
      renaming: if [N] is isomorphic to [N1] and [N] reaches [P], then [N1]
      reaches [P] up to renaming. The zero-step case lands on [N1] itself
      (isomorphic to [P = N]); the positive case transfers the first step by
      [step_iso_compat_l] and appends the rest. The source [N] must be
      well-formed. *)
  Lemma step_star_iso_compat_source (N N1 P : M.Net)
        (HwfN : M.well_formed N)
        (Hiso : M.net_iso N N1) (Hss : step_star N P) : step_star_iso N1 P.
  Proof.
    induction Hss as [N0 | N0 N' P0 Hstep Hss2 _].
    - (* zero steps: P = N0; land on N1 itself (iso to P). *)
      refine (existT _ N1 _).
      refine (_, _).
      { exact (step_star_refl N1). }
      { exact (M.net_iso_sym N0 N1 Hiso HwfN). }
    - (* positive: transfer first step, append the rest; land on P0. *)
      assert (Hstep' : M.step N1 N').
      { exact (step_iso_compat_l N0 N1 N' Hiso Hstep). }
      assert (Hss' : step_star N1 P0).
      { exact (step_star_cons N1 N' P0 Hstep' Hss2). }
      refine (existT _ P0 _).
      refine (_, _).
      { exact Hss'. }
      { exact (M.net_iso_refl P0 (step_star_pres_wf N' P0 (step_pres_wf N0 N' Hstep) Hss2)). }
  Qed.

  (** [step_star] is transitive: if [N1] reaches [N2] and [N2] reaches [N3],
      then [N1] reaches [N3]. *)
  Lemma step_star_trans (N1 N2 N3 : M.Net)
        (H12 : step_star N1 N2) (H23 : step_star N2 N3) : step_star N1 N3.
  Proof.
    induction H12 as [N0 | N0 N' P0 Hstep Hss2 IH].
    - subst. exact H23.
    - exact (step_star_cons N0 N' N3 Hstep (IH H23)).
  Qed.

  (** [step_star_iso] is transitive: if [N1] reaches [N2] up to renaming and
      [N2] reaches [N3] up to renaming, then [N1] reaches [N3] up to renaming.
      The source [N1] must be well-formed (to propagate well-formedness to the
      middle net [N2] and invert the first iso). *)
  Lemma step_star_iso_trans (N1 N2 N3 : M.Net)
        (Hwf1 : M.well_formed N1)
        (H12 : step_star_iso N1 N2) (H23 : step_star_iso N2 N3) :
    step_star_iso N1 N3.
  Proof.
    simpl in H12, H23.
    destruct H12 as [P Hrest12].
    destruct Hrest12 as [Hss12 Hiso12].
    destruct H23 as [Q Hrest23].
    destruct Hrest23 as [Hss23 Hiso23].
    assert (HwfP : M.well_formed P).
    { exact (step_star_pres_wf N1 P Hwf1 Hss12). }
    assert (HwfN2 : M.well_formed N2).
    { exact (M.net_iso_pres_wf P N2 Hiso12 HwfP). }
    assert (HisoNP : M.net_iso N2 P).
    { exact (M.net_iso_sym P N2 Hiso12 HwfP). }
    assert (HPQ : step_star_iso P Q).
    { exact (step_star_iso_compat_source N2 P Q HwfN2 HisoNP Hss23). }
    simpl in HPQ.
    destruct HPQ as [R' HrestPQ].
    destruct HrestPQ as [HssPR' HisoR'Q].
    assert (HssNR' : step_star N1 R').
    { exact (step_star_trans N1 P R' Hss12 HssPR'). }
    assert (HisoR'N3 : M.net_iso R' N3).
    { exact (M.net_iso_trans R' Q N3 HisoR'Q Hiso23). }
    refine (existT _ R' _).
    refine (_, _).
    { exact HssNR'. }
    { exact HisoR'N3. }
  Qed.

  (** A normal form has no outgoing step: if [Nf] is a normal form, no rule
      can fire on it, so no step leaves it. Derived from [M.step_decomp]. *)
  Lemma nf_no_step (Nf N' : M.Net) (Hnf : is_normal_form Nf)
        (Hstep : M.step Nf N') : False.
  Proof.
    destruct (M.step_decomp Nf N' Hstep) as [r [a [b [Hiso [Hwf [Hab Hf]]]]]].
    exact (Hnf a b Hab).
  Qed.

  (** The only net reachable from a normal form is itself: if [Nf] is a normal
      form and [Nf] reaches [Q], then [Q = Nf] (the derivation must be the
      zero-step one). Derived from [nf_no_step]. *)
  Lemma nf_reachable_is_self (Nf Q : M.Net) (Hnf : is_normal_form Nf)
        (Hss : step_star Nf Q) : Q = Nf.
  Proof.
    induction Hss as [Nf0 | Nf0 N' Q0 Hstep Hss2 IH].
    - reflexivity.
    - exfalso. exact (nf_no_step Nf0 N' Hnf Hstep).
  Qed.

  (**************************************************************************)
  (** ** The confluence theorems *)

  (** [diamond] — the one-step diamond: two steps from [N] land on nets that
      have a common reduct up to isomorphism. PROVED over the interface:
      decompose both steps ([M.step_decomp]), case-split on the [Type]-sorted
      [pair_case_exists] (same / swapped / disjoint pair), and build the
      common reduct in each case. *)
  Theorem diamond (N N1 N2 : M.Net)
      (H1 : M.step N N1) (H2 : M.step N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  Proof.
    Open Scope type_scope.
    destruct (M.step_decomp N N1 H1) as [r1 [a [b [Hiso1 [Hwf1 [Hab1 Hf1]]]]]].
    destruct (M.step_decomp N N2 H2) as [r2 [c [d [Hiso2 [Hwf2 [Hcd2 Hf2]]]]]].
    destruct (pair_case_exists N Hwf1 a b c d Hab1 Hcd2) as [Hac Hbd | Had Hbc | Hac' Had' Hbc' Hbd'].
    - (* same pair: a = c, b = d *)
      assert (Hr : r1 = r2).
      { apply (M.fires_deterministic N a b c d r1 r2). left. split; [exact Hac | exact Hbd]. exact Hf1. exact Hf2. }
      subst.
      refine (existT (fun P => step_star_iso N1 P * step_star_iso N2 P) N1 _).
      refine (_, _).
      { refine (existT (fun Q => step_star N1 Q * M.net_iso Q N1) N1 _).
        refine (_, _).
        { exact (step_star_refl N1). }
        { exact (M.net_iso_refl N1 (step_pres_wf N N1 H1)). } }
      { refine (existT (fun Q => step_star N2 Q * M.net_iso Q N1) N2 _).
        refine (_, _).
        { exact (step_star_refl N2). }
        { exact (M.net_iso_trans N2 (M.splice N c d r2) N1
                   (M.net_iso_sym (M.splice N c d r2) N2 Hiso2 (M.splice_wf N c d r2 Hwf1 Hab1 Hf1))
                   Hiso1). } }
    - (* swapped pair: a = d, b = c *)
      assert (Hr : r1 = r2).
      { apply (M.fires_deterministic N a b c d r1 r2). right. split; [exact Had | exact Hbc]. exact Hf1. exact Hf2. }
      assert (Hos : M.orientation_symmetric r1).
      { apply (M.fires_swapped_symmetric N a b r1). exact Hf1.
        rewrite <- Hbc, <- Had, <- Hr in Hf2. exact Hf2. }
      assert (Hswap_iso : M.net_iso (M.splice N a b r1) (M.splice N b a r1)).
      { exact (M.orientation_symmetric_swap N a b r1 Hos). }
      assert (Hiso2' : M.net_iso (M.splice N b a r1) N2).
      { rewrite <- Hbc, <- Had, <- Hr in Hiso2. exact Hiso2. }
      assert (HN1N2 : M.net_iso N1 N2).
      { exact (M.net_iso_trans N1 (M.splice N b a r1) N2
                 (M.net_iso_trans N1 (M.splice N a b r1) (M.splice N b a r1)
                   (M.net_iso_sym (M.splice N a b r1) N1 Hiso1 (M.splice_wf N a b r1 Hwf1 Hab1 Hf1))
                   Hswap_iso)
                 Hiso2'). }
      refine (existT (fun P => step_star_iso N1 P * step_star_iso N2 P) N1 _).
      refine (_, _).
      { refine (existT (fun Q => step_star N1 Q * M.net_iso Q N1) N1 _).
        refine (_, _).
        { exact (step_star_refl N1). }
        { exact (M.net_iso_refl N1 (step_pres_wf N N1 H1)). } }
      { refine (existT (fun Q => step_star N2 Q * M.net_iso Q N1) N2 _).
        refine (_, _).
        { exact (step_star_refl N2). }
        { exact (M.net_iso_sym N1 N2 HN1N2 (step_pres_wf N N1 H1)). } }
    - (* disjoint: a<>c, a<>d, b<>c, b<>d *)
      assert (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d).
      { split; [ | split; [ | split; [ | ]]]. exact Hac'. exact Had'. exact Hbc'. exact Hbd'. }
      assert (Hdisj2 : c <> a /\ c <> b /\ d <> a /\ d <> b).
      { split; [ | split; [ | split; [ | ]]].
        - intros Hca. apply Hac'. exact (eq_sym Hca).
        - intros Hcb. apply Hbc'. exact (eq_sym Hcb).
        - intros Hda. apply Had'. exact (eq_sym Hda).
        - intros Hdb. apply Hbd'. exact (eq_sym Hdb). }
      assert (HwfS1 : M.well_formed (M.splice N a b r1)).
      { exact (M.splice_wf N a b r1 Hwf1 Hab1 Hf1). }
      assert (HwfS2 : M.well_formed (M.splice N c d r2)).
      { exact (M.splice_wf N c d r2 Hwf2 Hcd2 Hf2). }
      assert (HapS1 : M.is_active_pair (M.splice N a b r1) c d).
      { exact (M.splice_pres_pair N a b c d r1 Hwf1 Hab1 Hcd2 Hdisj). }
      assert (HapS2 : M.is_active_pair (M.splice N c d r2) a b).
      { exact (M.splice_pres_pair N c d a b r2 Hwf2 Hcd2 Hab1 Hdisj2). }
      assert (HfS1 : M.fires (M.splice N a b r1) c d r2).
      { exact (M.splice_pres_fires N a b c d r1 r2 Hwf1 Hab1 Hcd2 Hdisj Hf1 Hf2). }
      assert (HfS2 : M.fires (M.splice N c d r2) a b r1).
      { exact (M.splice_pres_fires N c d a b r2 r1 Hwf2 Hcd2 Hab1 Hdisj2 Hf2 Hf1). }
      assert (HwfD1 : M.well_formed (M.splice (M.splice N a b r1) c d r2)).
      { exact (M.splice_wf (M.splice N a b r1) c d r2 HwfS1 HapS1 HfS1). }
      assert (HwfD2 : M.well_formed (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.splice_wf (M.splice N c d r2) a b r1 HwfS2 HapS2 HfS2). }
      assert (Hst1 : M.step (M.splice N a b r1) (M.splice (M.splice N a b r1) c d r2)).
      { exact (M.step_intro (M.splice N a b r1) (M.splice (M.splice N a b r1) c d r2) c d r2
                 HwfS1 HapS1 HfS1 (M.net_iso_refl (M.splice (M.splice N a b r1) c d r2) HwfD1)). }
      assert (Hst2 : M.step (M.splice N c d r2) (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.step_intro (M.splice N c d r2) (M.splice (M.splice N c d r2) a b r1) a b r1
                 HwfS2 HapS2 HfS2 (M.net_iso_refl (M.splice (M.splice N c d r2) a b r1) HwfD2)). }
      assert (Hcomm : M.net_iso (M.splice (M.splice N a b r1) c d r2)
                                  (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.step_commuting N a b c d r1 r2 Hwf1 Hab1 Hcd2 Hdisj Hf1 Hf2). }
      assert (HstN1 : M.step N1 (M.splice (M.splice N a b r1) c d r2)).
      { exact (step_iso_compat_l (M.splice N a b r1) N1 (M.splice (M.splice N a b r1) c d r2)
                 Hiso1 Hst1). }
      assert (HstN2 : M.step N2 (M.splice (M.splice N c d r2) a b r1)).
      { exact (step_iso_compat_l (M.splice N c d r2) N2 (M.splice (M.splice N c d r2) a b r1)
                 Hiso2 Hst2). }
      refine (existT (fun P => step_star_iso N1 P * step_star_iso N2 P)
                     (M.splice (M.splice N a b r1) c d r2) _).
      refine (_, _).
      { refine (existT (fun Q => step_star N1 Q * M.net_iso Q (M.splice (M.splice N a b r1) c d r2))
                       (M.splice (M.splice N a b r1) c d r2) _).
        refine (_, _).
        { exact (step_star_cons N1 (M.splice (M.splice N a b r1) c d r2)
                          (M.splice (M.splice N a b r1) c d r2) HstN1 (step_star_refl _)). }
        { exact (M.net_iso_refl (M.splice (M.splice N a b r1) c d r2) HwfD1). } }
      { refine (existT (fun Q => step_star N2 Q * M.net_iso Q (M.splice (M.splice N a b r1) c d r2))
                       (M.splice (M.splice N c d r2) a b r1) _).
        refine (_, _).
        { exact (step_star_cons N2 (M.splice (M.splice N c d r2) a b r1)
                          (M.splice (M.splice N c d r2) a b r1) HstN2 (step_star_refl _)). }
        { exact (M.net_iso_sym (M.splice (M.splice N a b r1) c d r2)
                                (M.splice (M.splice N c d r2) a b r1) Hcomm HwfD1). } }
  Qed.

  (** [star_len] is the number of steps in a [step_star] derivation. It is the
      well-founded measure for the confluence double induction: the cons/cons
      case recurses on strictly shorter derivations because the [diamond]
      witness is bounded by one step (see [diamond_bounded]). *)
  Fixpoint star_len (N P : M.Net) (H : step_star N P) : nat :=
    match H with
    | step_star_refl _ => 0
    | step_star_cons N0 N' P0 _ Hss2 => S (star_len N' P0 Hss2)
    end.

  (** One side of the bounded diamond: [N1] reaches [U] by at most one step,
      up to isomorphism. A record so the witness and its bound are easy to
      build and to project in the confluence proof. *)
  Record dia_side (N1 U : M.Net) := mkDiaSide {
    ds_Q    : M.Net;
    ds_Hs   : step_star N1 (ds_Q);
    ds_iso  : M.net_iso (ds_Q) U;
    ds_bound: star_len N1 (ds_Q) (ds_Hs) <= 1;
  }.

  (** [diamond_bounded] — the one-step diamond with a BOUND on the witness:
      the common reduct [U] is reached from [N1] and [N2] by at most one step
      each (up to isomorphism). This bound is what makes the confluence double
      induction on the sum of the two [step_star] lengths go through: in the
      cons/cons case the diamond's bounded witnesses keep the measure strictly
      decreasing. It is the [diamond] with the witness length made explicit. *)
  Lemma diamond_bounded (N N1 N2 : M.Net) (H1 : M.step N N1) (H2 : M.step N N2) :
    { U : M.Net & sigT (fun _ : dia_side N1 U => dia_side N2 U) }.
  Proof.
    destruct (M.step_decomp N N1 H1) as [r1 [a [b [Hiso1 [Hwf1 [Hab1 Hf1]]]]]].
    destruct (M.step_decomp N N2 H2) as [r2 [c [d [Hiso2 [Hwf2 [Hcd2 Hf2]]]]]].
    destruct (pair_case_exists N Hwf1 a b c d Hab1 Hcd2) as [Hac Hbd | Had Hbc | Hac' Had' Hbc' Hbd'].
    - (* same pair: a = c, b = d. Common reduct U = N1; both sides 0 steps. *)
      assert (Hr : r1 = r2).
      { apply (M.fires_deterministic N a b c d r1 r2). left. split; [exact Hac | exact Hbd]. exact Hf1. exact Hf2. }
      subst.
      refine (existT (fun U => sigT (fun _ : dia_side N1 U => dia_side N2 U)) N1 _).
      refine (existT (fun _ : dia_side N1 N1 => dia_side N2 N1) _ _).
      { refine (mkDiaSide N1 N1 N1 (step_star_refl N1)
                         (M.net_iso_refl N1 (step_pres_wf N N1 H1)) _).
        simpl; lia. }
      { refine (mkDiaSide N2 N1 N2 (step_star_refl N2)
                         (M.net_iso_trans N2 (M.splice N c d r2) N1
                          (M.net_iso_sym (M.splice N c d r2) N2 Hiso2 (M.splice_wf N c d r2 Hwf1 Hab1 Hf1))
                          Hiso1) _).
        simpl; lia. }
    - (* swapped pair: a = d, b = c. Common reduct U = N1; both sides 0 steps. *)
      assert (Hr : r1 = r2).
      { apply (M.fires_deterministic N a b c d r1 r2). right. split; [exact Had | exact Hbc]. exact Hf1. exact Hf2. }
      assert (Hos : M.orientation_symmetric r1).
      { apply (M.fires_swapped_symmetric N a b r1). exact Hf1.
        rewrite <- Hbc, <- Had, <- Hr in Hf2. exact Hf2. }
      assert (Hswap_iso : M.net_iso (M.splice N a b r1) (M.splice N b a r1)).
      { exact (M.orientation_symmetric_swap N a b r1 Hos). }
      assert (Hiso2' : M.net_iso (M.splice N b a r1) N2).
      { rewrite <- Hbc, <- Had, <- Hr in Hiso2. exact Hiso2. }
      assert (HN1N2 : M.net_iso N1 N2).
      { exact (M.net_iso_trans N1 (M.splice N b a r1) N2
                 (M.net_iso_trans N1 (M.splice N a b r1) (M.splice N b a r1)
                   (M.net_iso_sym (M.splice N a b r1) N1 Hiso1 (M.splice_wf N a b r1 Hwf1 Hab1 Hf1))
                   Hswap_iso)
                 Hiso2'). }
      refine (existT (fun U => sigT (fun _ : dia_side N1 U => dia_side N2 U)) N1 _).
      refine (existT (fun _ : dia_side N1 N1 => dia_side N2 N1) _ _).
      { refine (mkDiaSide N1 N1 N1 (step_star_refl N1)
                         (M.net_iso_refl N1 (step_pres_wf N N1 H1)) _).
        simpl; lia. }
      { refine (mkDiaSide N2 N1 N2 (step_star_refl N2)
                         (M.net_iso_sym N1 N2 HN1N2 (step_pres_wf N N1 H1)) _).
        simpl; lia. }
    - (* disjoint: a<>c, a<>d, b<>c, b<>d. Common reduct U = splice(splice N a b r1) c d r2;
          each side 1 step. *)
      assert (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d).
      { split; [ | split; [ | split; [ | ]]]. exact Hac'. exact Had'. exact Hbc'. exact Hbd'. }
      assert (Hdisj2 : c <> a /\ c <> b /\ d <> a /\ d <> b).
      { split; [ | split; [ | split; [ | ]]].
        - intros Hca. apply Hac'. exact (eq_sym Hca).
        - intros Hcb. apply Hbc'. exact (eq_sym Hcb).
        - intros Hda. apply Had'. exact (eq_sym Hda).
        - intros Hdb. apply Hbd'. exact (eq_sym Hdb). }
      assert (HwfS1 : M.well_formed (M.splice N a b r1)).
      { exact (M.splice_wf N a b r1 Hwf1 Hab1 Hf1). }
      assert (HwfS2 : M.well_formed (M.splice N c d r2)).
      { exact (M.splice_wf N c d r2 Hwf2 Hcd2 Hf2). }
      assert (HapS1 : M.is_active_pair (M.splice N a b r1) c d).
      { exact (M.splice_pres_pair N a b c d r1 Hwf1 Hab1 Hcd2 Hdisj). }
      assert (HapS2 : M.is_active_pair (M.splice N c d r2) a b).
      { exact (M.splice_pres_pair N c d a b r2 Hwf2 Hcd2 Hab1 Hdisj2). }
      assert (HfS1 : M.fires (M.splice N a b r1) c d r2).
      { exact (M.splice_pres_fires N a b c d r1 r2 Hwf1 Hab1 Hcd2 Hdisj Hf1 Hf2). }
      assert (HfS2 : M.fires (M.splice N c d r2) a b r1).
      { exact (M.splice_pres_fires N c d a b r2 r1 Hwf2 Hcd2 Hab1 Hdisj2 Hf2 Hf1). }
      assert (HwfD1 : M.well_formed (M.splice (M.splice N a b r1) c d r2)).
      { exact (M.splice_wf (M.splice N a b r1) c d r2 HwfS1 HapS1 HfS1). }
      assert (HwfD2 : M.well_formed (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.splice_wf (M.splice N c d r2) a b r1 HwfS2 HapS2 HfS2). }
      assert (Hst1 : M.step (M.splice N a b r1) (M.splice (M.splice N a b r1) c d r2)).
      { exact (M.step_intro (M.splice N a b r1) (M.splice (M.splice N a b r1) c d r2) c d r2
                 HwfS1 HapS1 HfS1 (M.net_iso_refl (M.splice (M.splice N a b r1) c d r2) HwfD1)). }
      assert (Hst2 : M.step (M.splice N c d r2) (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.step_intro (M.splice N c d r2) (M.splice (M.splice N c d r2) a b r1) a b r1
                 HwfS2 HapS2 HfS2 (M.net_iso_refl (M.splice (M.splice N c d r2) a b r1) HwfD2)). }
      assert (Hcomm : M.net_iso (M.splice (M.splice N a b r1) c d r2)
                                  (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.step_commuting N a b c d r1 r2 Hwf1 Hab1 Hcd2 Hdisj Hf1 Hf2). }
      assert (HstN1 : M.step N1 (M.splice (M.splice N a b r1) c d r2)).
      { exact (step_iso_compat_l (M.splice N a b r1) N1 (M.splice (M.splice N a b r1) c d r2)
                 Hiso1 Hst1). }
      assert (HstN2 : M.step N2 (M.splice (M.splice N c d r2) a b r1)).
      { exact (step_iso_compat_l (M.splice N c d r2) N2 (M.splice (M.splice N c d r2) a b r1)
                 Hiso2 Hst2). }
      set (Ud  := M.splice (M.splice N a b r1) c d r2).
      set (Ud2 := M.splice (M.splice N c d r2) a b r1).
      refine (existT (fun U => sigT (fun _ : dia_side N1 U => dia_side N2 U)) Ud _).
      refine (existT (fun _ : dia_side N1 Ud => dia_side N2 Ud) _ _).
      { refine (mkDiaSide N1 Ud Ud (step_star_cons N1 Ud Ud HstN1 (step_star_refl _))
                         (M.net_iso_refl Ud HwfD1) _).
        simpl; lia. }
      { refine (mkDiaSide N2 Ud Ud2 (step_star_cons N2 Ud2 Ud2 HstN2 (step_star_refl _))
                         (M.net_iso_sym Ud Ud2 Hcomm HwfD1) _).
        simpl; lia. }
  Qed.


  (**************************************************************************)
  (** ** Strong confluence (the SN-free route) *)

  Lemma star_len_zero_is_refl (N P : M.Net) (H : step_star N P) :
    star_len N P H = 0 -> P = N.
  Proof.
    intros Hc.
    refine (match H in step_star N0 P' return star_len N0 P' H = 0 -> P' = N0 with
      | step_star_refl N0 => fun _ => eq_refl
      | step_star_cons N0' N' P0' Hstep Hss2 => fun Hc' => _
      end Hc).
    simpl in Hc'. exfalso. lia.
  Qed.

  Lemma strong_confluence (N N1 : M.Net) (Hwf : M.well_formed N)
      (H1 : step_star_iso N N1) :
    forall N2, M.step N N2 ->
      { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  Proof.
    destruct H1 as [P1 [Hss1 Hiso1]].
    induction Hss1 as [| N0 N' P0 Hstep Hss1 IH]; intros N2 H2; simpl.
    - refine (existT _ N2 _).
      refine (_, _).
      { exact (step_star_iso_compat_source N N1 N2 Hwf Hiso1
             (step_star_cons N N2 N2 H2 (step_star_refl N2))). }
      { refine (existT _ N2 _).
        refine (_, _).
        { exact (step_star_refl N2). }
        { exact (M.net_iso_refl N2 (step_pres_wf N N2 H2)). } }
    - (* cons: N0 -> N' ->* P0 ~= N1, N0 -> N2 *)
      assert (HwfN' : M.well_formed N').
      { exact (step_pres_wf N0 N' Hstep). }
      assert (HwfN2 : M.well_formed N2).
      { exact (step_pres_wf N0 N2 H2). }
      (* Diamond on the peak (N0 -> N', N0 -> N2). *)
      destruct (diamond_bounded N0 N' N2 Hstep H2) as [U Hrest].
      destruct Hrest as [D1 D2].
      destruct D1 as [Q1 Hs1 iso1 bound1].
      destruct D2 as [Q2 Hs2 iso2 bound2].
      (* Q1 is well-formed (reachable from the well-formed N'). *)
      assert (HwfQ1 : M.well_formed Q1).
      { exact (step_star_pres_wf N' Q1 HwfN' Hs1). }
      (* N2 ->* U (up to iso), via the diamond's N2 side. *)
      assert (HssN2U : step_star_iso N2 U).
      { refine (existT _ Q2 _). refine (_, _). { exact Hs2. } { exact iso2. } }
      (* U ~= Q1 (0 steps), via the diamond's N' side iso. *)
      assert (HssUQ1 : step_star_iso U Q1).
      { refine (existT _ U _). refine (_, _).
        { exact (step_star_refl U). }
        { exact (M.net_iso_sym Q1 U iso1 HwfQ1). } }
      (* N2 ->* Q1 (up to iso). *)
      assert (HssN2Q1 : step_star_iso N2 Q1).
      { exact (step_star_iso_trans N2 U Q1 HwfN2 HssN2U HssUQ1). }
      (* Case split on Hs1 (0 or 1 step, by bound1). [destruct] replaces Hs1
          with its constructor in every hypothesis (incl. bound1), so the
          length reduces. *)
      destruct Hs1 as [Q1' | N'0 Q1' Q1'' Hstep1 Hs1']; simpl in *.
      + (* 0 steps: N' = Q1'. Tail: Q1' ->* P0 ~= N1. Take P = N1. *)
        refine (existT _ N1 _).
        refine (_, _).
        { (* step_star_iso N1 N1 *)
          refine (existT _ N1 _).
          refine (_, _).
          { exact (step_star_refl N1). }
          { exact (M.net_iso_refl N1 (star_iso_source Q1' N1 (existT _ P0 (Hss1, Hiso1)) HwfN')). } }
        { (* step_star_iso N2 N1: N2 ->*~= Q1' ->*~= N1. *)
          assert (HssQ1N1 : step_star_iso Q1' N1).
          { refine (existT _ P0 _). refine (_, _). { exact Hss1. } { exact Hiso1. } }
          exact (step_star_iso_trans N2 Q1' N1 HwfN2 HssN2Q1 HssQ1N1). }
      + (* 1 step: N'0 -> Q1' ->* Q1''; the bound forces Q1' = Q1'', leaving a
           single step N'0 -> Q1'' to feed the IH. *)
        assert (Hlen0 : star_len Q1' Q1'' Hs1' = 0).
        { lia. }
        assert (HQ1'Q1'' : Q1' = Q1'').
        { exact (eq_sym (star_len_zero_is_refl Q1' Q1'' Hs1' Hlen0)). }
        subst Q1'.
        (* Hstep1 : M.step N'0 Q1''. Apply the IH to the single step. *)
        destruct (IH HwfN' Hiso1 Q1'' Hstep1) as [P [HssN1P HssQ1P]].
        refine (existT _ P _).
        refine (_, _).
        { exact HssN1P. }
        { exact (step_star_iso_trans N2 Q1'' P HwfN2 HssN2Q1 HssQ1P). }
  Qed.

  (** [confluence_one_step] — the induction core of [confluence]: for a fixed
      source [N] and a fixed target [P2] reachable from [N], EVERY net [N1']
      reachable from [N] (up to isomorphism) has a common reduct (up to
      isomorphism) with [P2]. The statement is polymorphic in the FIRST
      derivation ([N1'] / [step_star_iso N N1']), which is what makes the
      induction on the SECOND derivation ([step_star N P2]) go through: in the
      cons case [strong_confluence] is applied to the first step, and the
      induction hypothesis (polymorphic in the first derivation) is applied to
      the resulting one-step reduct. This is the standard SN-free route:
      strong confluence (one star, one step) implies confluence (two stars)
      without needing strong normalization. *)
  Lemma confluence_one_step (N P2 : M.Net) (Hwf : M.well_formed N)
      (Hss2 : step_star N P2) :
    forall N1', step_star_iso N N1' ->
      { P : M.Net & step_star_iso N1' P * step_star_iso P2 P }.
  Proof.
    induction Hss2 as [| N0 N' P2 Hstep Hss2 IH]; intros N1' H1; simpl.
    - (* base: P2 = N. Take P = N1'. *)
      refine (existT _ N1' _).
      refine (_, _).
      { refine (existT _ N1' _).
        refine (_, _).
        { exact (step_star_refl N1'). }
        { exact (M.net_iso_refl N1' (star_iso_source N N1' H1 Hwf)). } }
      { exact H1. }
    - (* cons: N0 -> N' ->* P2. *)
      assert (HwfN' : M.well_formed N').
      { exact (step_pres_wf N0 N' Hstep). }
      (* strong_confluence on the first step N0 -> N'. *)
      destruct (strong_confluence N0 N1' Hwf H1 N' Hstep) as [P [HssN1P HssN'P]].
      (* IH on the one-step reduct N' ->*~= P. *)
      destruct (IH HwfN' P HssN'P) as [P' [HssPP' HssP2P']].
      refine (existT _ P' _).
      refine (_, _).
      { exact (step_star_iso_trans N1' P P' (star_iso_source N0 N1' H1 Hwf) HssN1P HssPP'). }
      { exact HssP2P'. }
  Qed.

  (** [confluence] — the full confluence (Church-Rosser): two nets reachable
      from [N] (up to isomorphism) have a common reduct (up to isomorphism).
      PROVED from [confluence_one_step] (the SN-free induction core, built on
      [strong_confluence]): destruct the second [step_star_iso] into its
      concrete target [P2] and isomorphism, apply [confluence_one_step] to get
      a common reduct of [N1] and [P2], then transport across the isomorphism
      to [N2]. *)
  Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
      (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  Proof.
    destruct H2 as [P2 [Hss2 Hiso2]].
    destruct (confluence_one_step N P2 Hwf Hss2 N1 H1) as [P [HssN1P HssP2P]].
    (* [N2] is isomorphic to [P2] (Hiso2), so [N2] reaches [P2] in 0 steps
          (up to iso). Rebuild [step_star_iso N N2] from [Hss2] + [Hiso2] to
          get the well-formedness of [N2]. *)
    set (HssNN2 := existT (fun P' => step_star N P' * M.net_iso P' N2) P2 (Hss2, Hiso2)).
    assert (HssN2P2 : step_star_iso N2 P2).
    { refine (existT _ N2 _). refine (_, _).
      { exact (step_star_refl N2). }
      { exact (M.net_iso_sym P2 N2 Hiso2 (step_star_pres_wf N P2 Hwf Hss2)). } }
    refine (existT _ P _).
    refine (_, _).
    { exact HssN1P. }
    { exact (step_star_iso_trans N2 P2 P (star_iso_source N N2 HssNN2 Hwf) HssN2P2 HssP2P). }
  Qed.

  (** [nf_unique] — unique normal forms up to isomorphism: two normal forms
      reachable from [N] (up to isomorphism) are isomorphic. PROVED from
      [confluence] + [nf_reachable_is_self]: the common reduct of the two
      normal forms must be each normal form itself (a normal form has no
      outgoing step), so the two normal forms are isomorphic. *)
  Theorem nf_unique (N Nf1 Nf2 : M.Net) (Hwf : M.well_formed N)
      (Hnf1 : is_normal_form Nf1) (Hnf2 : is_normal_form Nf2)
      (H1 : step_star_iso N Nf1) (H2 : step_star_iso N Nf2) :
    M.net_iso Nf1 Nf2.
  Proof.
    destruct (confluence N Nf1 Nf2 Hwf H1 H2) as [P Hrest].
    simpl in Hrest.
    destruct Hrest as [HssP1 HssP2].
    simpl in HssP1, HssP2.
    destruct HssP1 as [Q1 Hrest1].
    destruct Hrest1 as [HssQ1 HisoQ1].
    destruct HssP2 as [Q2 Hrest2].
    destruct Hrest2 as [HssQ2 HisoQ2].
    assert (HQ1 : Q1 = Nf1). { exact (nf_reachable_is_self Nf1 Q1 Hnf1 HssQ1). }
    assert (HQ2 : Q2 = Nf2). { exact (nf_reachable_is_self Nf2 Q2 Hnf2 HssQ2). }
    subst.
    assert (HwfNf2 : M.well_formed Nf2).
    { exact (star_iso_source N Nf2 H2 Hwf). }
    exact (M.net_iso_trans Nf1 P Nf2 HisoQ1 (M.net_iso_sym Nf2 P HisoQ2 HwfNf2)).
  Qed.

End MakeMath.
