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
 * - [active_pairs_trichotomy] — PROVED over the interface (the one real proof
 *   of this module): two active pairs in a well-formed net are either the same
 *   pair (in either orientation) or fully disjoint.
 * - [diamond] — PROVED over the interface: the one-step diamond (two steps
 *   from [N] land on nets with a common reduct up to isomorphism). Case-splits
 *   on the [Type]-sorted [M.pair_case_exists] (same / swapped / disjoint pair).
  * - [nf_unique] — PROVED over the interface (from [confluence] + the normal-
  *   form property): two normal forms reachable from [N] are isomorphic.
  * - [confluence] — PROVED over the interface (Church-Rosser): two nets
  *   reachable from [N] (up to isomorphism) have a common reduct (up to
  *   isomorphism). The proof is the parallel-moves / standardization
  *   argument: lift each [step_star_iso] to a [par_move] from [N]
  *   ([step_star_to_par_move]), merge the two parallel moves to a common
  *   reduct ([par_move_merge], the SN-free Church-Rosser core, Lamping 1990),
  *   and repack via [step_star_iso_compat_source]. The non-circular route:
  *   a naive peak-lemma double induction is circular, whereas the merge
  *   interleaves the two derivations using commutation of disjoint pairs.
  * - Parallel-moves machinery: [par_move] (an ordered list of pairwise-
  *   disjoint active pairs fired in sequence), [par_move_to_star],
  *   [par_move_nil] / [par_move_cons], [par_move_step_slide] (one step
  *   commutes past a parallel move), [par_move_iso_transport] (transport a
  *   parallel move across an isomorphism), [par_move_disjoint_from_spliced]
  *   (the killing invariant), and [par_move_merge] (the merge lemma).
  * - Helper lemmas for the confluence proofs: [step_star_pres_wf],
  *   [star_iso_source], [step_star_iso_compat_source], [step_star_trans],
  *   [step_star_iso_trans], [nf_no_step], [nf_reachable_is_self].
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

  (* [*] is the dependent-pair (sigT) constructor throughout the module;
     [::] / [[]] are the list constructors (for the [par_move] mark). *)
  Open Scope type_scope.
  Open Scope list_scope.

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
  (** ** The trichotomy (PROVED over the interface) *)

  (** Two active pairs in a well-formed net are either the same pair (in either
      orientation) or fully disjoint (sharing no agent). This trichotomy is the
      case split used by the confluence proof. PROVED over the interface from
      [M.pair_disjoint] + [M.is_active_pair_sym] + the derived
      [pair_disjoint_full] + [classic]. It does NOT use [M.splice_pres_pair] /
      [M.step_preserves_pair] (those are for the diamond, not the trichotomy).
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
      well-formed net is well-formed. Derived from [M.step_pres_wf]. *)
  Lemma step_star_pres_wf (N P : M.Net) (Hwf : M.well_formed N)
        (Hss : step_star N P) : M.well_formed P.
  Proof.
    induction Hss as [N0 | N0 N' P0 Hstep Hss2 IH].
    - exact Hwf.
    - exact (IH (M.step_pres_wf N0 N' Hstep)).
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
      [M.step_iso_compat_l] and appends the rest. The source [N] must be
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
      { exact (M.step_iso_compat_l N0 N1 N' Hiso Hstep). }
      assert (Hss' : step_star N1 P0).
      { exact (step_star_cons N1 N' P0 Hstep' Hss2). }
      refine (existT _ P0 _).
      refine (_, _).
      { exact Hss'. }
      { exact (M.net_iso_refl P0 (step_star_pres_wf N' P0 (M.step_pres_wf N0 N' Hstep) Hss2)). }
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
      [M.pair_case_exists] (same / swapped / disjoint pair), and build the
      common reduct in each case. *)
  Theorem diamond (N N1 N2 : M.Net)
      (H1 : M.step N N1) (H2 : M.step N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  Proof.
    Open Scope type_scope.
    destruct (M.step_decomp N N1 H1) as [r1 [a [b [Hiso1 [Hwf1 [Hab1 Hf1]]]]]].
    destruct (M.step_decomp N N2 H2) as [r2 [c [d [Hiso2 [Hwf2 [Hcd2 Hf2]]]]]].
    destruct (M.pair_case_exists N Hwf1 a b c d Hab1 Hcd2) as [Hac Hbd | Had Hbc | Hac' Had' Hbc' Hbd'].
    - (* same pair: a = c, b = d *)
      assert (Hr : r1 = r2).
      { apply (M.fires_deterministic N a b c d r1 r2). left. split; [exact Hac | exact Hbd]. exact Hf1. exact Hf2. }
      subst.
      refine (existT (fun P => step_star_iso N1 P * step_star_iso N2 P) N1 _).
      refine (_, _).
      { refine (existT (fun Q => step_star N1 Q * M.net_iso Q N1) N1 _).
        refine (_, _).
        { exact (step_star_refl N1). }
        { exact (M.net_iso_refl N1 (M.step_pres_wf N N1 H1)). } }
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
        { exact (M.net_iso_refl N1 (M.step_pres_wf N N1 H1)). } }
      { refine (existT (fun Q => step_star N2 Q * M.net_iso Q N1) N2 _).
        refine (_, _).
        { exact (step_star_refl N2). }
        { exact (M.net_iso_sym N1 N2 HN1N2 (M.step_pres_wf N N1 H1)). } }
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
      { exact (M.step_iso_compat_l (M.splice N a b r1) N1 (M.splice (M.splice N a b r1) c d r2)
                 Hiso1 Hst1). }
      assert (HstN2 : M.step N2 (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.step_iso_compat_l (M.splice N c d r2) N2 (M.splice (M.splice N c d r2) a b r1)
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
    destruct (M.pair_case_exists N Hwf1 a b c d Hab1 Hcd2) as [Hac Hbd | Had Hbc | Hac' Had' Hbc' Hbd'].
    - (* same pair: a = c, b = d. Common reduct U = N1; both sides 0 steps. *)
      assert (Hr : r1 = r2).
      { apply (M.fires_deterministic N a b c d r1 r2). left. split; [exact Hac | exact Hbd]. exact Hf1. exact Hf2. }
      subst.
      refine (existT (fun U => sigT (fun _ : dia_side N1 U => dia_side N2 U)) N1 _).
      refine (existT (fun _ : dia_side N1 N1 => dia_side N2 N1) _ _).
      { refine (mkDiaSide N1 N1 N1 (step_star_refl N1)
                         (M.net_iso_refl N1 (M.step_pres_wf N N1 H1)) _).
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
                         (M.net_iso_refl N1 (M.step_pres_wf N N1 H1)) _).
        simpl; lia. }
      { refine (mkDiaSide N2 N1 N2 (step_star_refl N2)
                         (M.net_iso_sym N1 N2 HN1N2 (M.step_pres_wf N N1 H1)) _).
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
      { exact (M.step_iso_compat_l (M.splice N a b r1) N1 (M.splice (M.splice N a b r1) c d r2)
                 Hiso1 Hst1). }
      assert (HstN2 : M.step N2 (M.splice (M.splice N c d r2) a b r1)).
      { exact (M.step_iso_compat_l (M.splice N c d r2) N2 (M.splice (M.splice N c d r2) a b r1)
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
  (** ** Parallel moves (the standardization core) *)

  (** [pair_disjoint_from_list a b S] holds when the pair ([a],[b]) shares no
      agent with any pair in the list [S]. This is the side-condition for the
      parallel-move inductive: a pair may be fired only if it is disjoint from
      every pair still to be fired. *)
  Fixpoint pair_disjoint_from_list (a b : M.id) (S : list (M.id * M.id)) : Prop :=
    match S with
    | nil => True
    | (c,d) :: S' => (a <> c /\ a <> d /\ b <> c /\ b <> d)
                     /\ pair_disjoint_from_list a b S'
    end.

  (** [par_move S N P] holds when [P] is obtained from [N] by firing the pairs
      in the list [S] (a list of pairwise-disjoint active pairs of [N]) in the
      order given. [S] is the "mark" (Huet's marking, adapted to nets): the set
      of pairs fired simultaneously. The inductive step fires the head pair
      ([a],[b]) with rule [r] — the intermediate net is the EXACT splice
      [M.splice N a b r] (no isomorphism witness is carried) — and recurses on
      the tail [S'] from that splice; the disjointness side-condition checks
      ([a],[b]) against [S'] (all in [N]). Because [M.splice] preserves disjoint
      pairs at their ids ([M.splice_pres_pair]), [S'] remains a valid mark in the
      spliced net. Using the exact splice (rather than an iso-target) keeps the
      parallel-moves transport free of any iso-composition law. A single
      [M.step] is a 1-element parallel move (up to the step's iso); a
      [step_star] sequence is a sequence of 1-element parallel moves. *)
  Inductive par_move : list (M.id * M.id) -> M.Net -> M.Net -> Type :=
  | par_move_nil : forall (N : M.Net), par_move nil N N
  | par_move_cons : forall (S' : list (M.id * M.id)) (N P : M.Net)
      (a b : M.id) (r : M.Rule)
      (Hwf : M.well_formed N)
      (Hap : M.is_active_pair N a b)
      (Hf : M.fires N a b r)
      (Hdisj : pair_disjoint_from_list a b S')
      (Htail : par_move S' (M.splice N a b r) P),
      par_move ((a,b) :: S') N P.

  (** A single [M.step] is a 1-element parallel move: the fired pair (extracted
      by [M.step_decomp]) is trivially disjoint from the empty tail. The
      parallel move lands on the EXACT splice; the step's target [N'] is
      isomorphic to it (the step's iso). *)
  Lemma step_is_par_move (N N' : M.Net) (Hstep : M.step N N') :
    { S : list (M.id * M.id) & { P : M.Net & par_move S N P * M.net_iso P N' } }.
  Proof.
    destruct (M.step_decomp N N' Hstep) as [r [a [b [Hiso [Hwf [Hab Hf]]]]]].
    refine (existT _ ((a,b) :: nil) _).
    refine (existT _ (M.splice N a b r) _).
    refine (par_move_cons nil N (M.splice N a b r) a b r Hwf Hab Hf _ _, Hiso).
    - simpl. exact I.
    - exact (par_move_nil (M.splice N a b r)).
  Qed.

  (** A parallel move is a [step_star] derivation: firing the marked pairs one
      at a time is a sequence of steps. *)
  Lemma par_move_to_star (S : list (M.id * M.id)) (N P : M.Net)
      (Hpm : par_move S N P) : step_star N P.
  Proof.
    induction Hpm as [| S' N P a b r Hwf Hap Hf Hdisj Htail IH].
    - exact (step_star_refl N).
    - assert (Hstep : M.step N (M.splice N a b r)).
      { exact (M.step_intro N (M.splice N a b r) a b r Hwf Hap Hf
                 (M.net_iso_refl (M.splice N a b r)
                    (M.splice_wf N a b r Hwf Hap Hf))). }
      exact (step_star_cons N (M.splice N a b r) P Hstep IH).
  Qed.

  (** [par_move_disjoint_from_spliced] — if [S''] is a mark fired from the exact
      splice [M.splice N' a' b' r'], then every pair of [S''] is disjoint from
      ([a'],[b']): the splice kills ([a'],[b']) ([M.splice_kills_pair]), and each
      mark pair is active at its firing point (the head in the splice, the tail
      by the induction hypothesis). This verifies the disjointness
      side-condition when a step is slid past a parallel move or a move is
      carried across an iso. *)
  Lemma par_move_disjoint_from_spliced (Nmid P'' : M.Net)
      (S'' : list (M.id * M.id)) (a' b' : M.id)
      (Hkill : forall (c d : M.id), M.is_active_pair Nmid c d ->
                c <> a' /\ c <> b' /\ d <> a' /\ d <> b')
      (Hpm'' : par_move S'' Nmid P'') :
    pair_disjoint_from_list a' b' S''.
  Proof.
    induction Hpm'' as [| S''' N Pcons e f r'' Hwf'' Hap'' Hf'' Hdisj'' Htail IH].
    - simpl. exact I.
    - assert (Hhead : e <> a' /\ e <> b' /\ f <> a' /\ f <> b').
      { exact (Hkill e f Hap''). }
      assert (Hkill_tail : forall (c d : M.id),
               M.is_active_pair (M.splice N e f r'') c d ->
               c <> a' /\ c <> b' /\ d <> a' /\ d <> b').
      { intros c d Hap_cd.
        exact (M.splice_preserves_killing N a' b' e f r'' Hwf'' Hkill Hap'' Hf'' c d Hap_cd). }
      destruct Hhead as [Hea [Heb [Hfa Hfb]]].
      split.
      split; [exact (fun H => Hea (eq_sym H))
            | split; [exact (fun H => Hfa (eq_sym H))
                   | split; [exact (fun H => Heb (eq_sym H))
                           | exact (fun H => Hfb (eq_sym H))]]].
      apply IH. exact Hkill_tail.
  Qed.

  (** [par_move_iso_transport] — carrying a marked move across an
      isomorphism: if [P] is obtained from [N] by firing the mark [S], then a
      net [P'] isomorphic to [P] is obtained from [N'] (≅ [N]) by firing some
      mark [S'] (the fired pairs renamed across the iso). The mark [S'] is
      EXISTENTIAL: the proof constructs the transported [par_move] directly and
      checks its disjointness side-conditions internally (via
      [M.splice_kills_pair]), so no iso-map composition law is needed. This is
      the set-sized analogue of [M.splice_iso_compat] and is what lets a single
      step be slid past a whole parallel move. *)
  Lemma par_move_iso_transport (N N' P : M.Net) (S : list (M.id * M.id))
      (Hiso : M.net_iso N N') :
    par_move S N P ->
    { P' : M.Net & { S' : list (M.id * M.id) &
        par_move S' N' P' * M.net_iso P P' } }.
  Proof.
    intro Hpm.
    revert N' Hiso.
    induction Hpm as [| S' N P a b r Hwf Hap Hf Hdisj Htail IH].
    - intros N' Hiso.
      refine (existT _ N' (existT _ nil (par_move_nil N', Hiso))).
    - intros N' Hiso.
      set (a' := M.iso_map N N' Hiso a).
      set (b' := M.iso_map N N' Hiso b).
      set (Nmid' := M.splice N' a' b' r).
      assert (Hwf' : M.well_formed N').
        { exact (M.net_iso_pres_wf N N' Hiso Hwf). }
      assert (Hap' : M.is_active_pair N' a' b').
        { exact (M.net_iso_pres_active_pair N N' Hiso a b Hap). }
      assert (Hf' : M.fires N' a' b' r).
        { exact (M.net_iso_pres_fires N N' Hiso a b r Hf). }
      assert (Hmid : M.net_iso (M.splice N a b r) Nmid').
        { exact (M.splice_iso_compat N N' Hiso a b r Hwf Hap). }
      destruct (IH Nmid' Hmid) as [P'' [S'' [Hpm'' Hiso'']]].
      refine (existT _ P'' (existT _ ((a',b') :: S'')
                 (par_move_cons S'' N' P'' a' b' r Hwf' Hap' Hf' _ Hpm'',
                  Hiso''))).
      exact (par_move_disjoint_from_spliced Nmid' P'' S'' a' b'
             (fun c d Hap_cd =>
                M.splice_kills_pair N' a' b' c d r Hwf' Hap' Hf' Hap_cd)
             Hpm'').
  Qed.

  (** [par_move_step_slide] — one step commutes past a parallel move (the
      "paving" step of standardization): if [N] steps to the exact splice
      [M.splice N a b r] by firing ([a],[b]) with [r], and [P] is obtained from
      [N] by the parallel move [S], then there is a net [P'] obtained from
      [M.splice N a b r] by a parallel move [S'] such that [P] reaches [P'] up
      to isomorphism. The step is slid to the FRONT of the parallel move. NO
      disjointness side-condition is required: if ([a],[b]) is already a member
      of the mark [S] (the "tail-collision"), it is simply dropped from [S'],
      since it has already been fired. The head pair of [S] is trichotomous w.r.t.
      ([a],[b]) ([M.pair_case_exists]): *same* — the head IS the slid pair, so
      the adjusted mark is just the tail; *swapped* — the tail is carried across
      the orientation-swap iso; *disjoint* — the head is fired in the splice
      (still active, by [M.splice_pres_pair]/[M.splice_pres_fires]), the tail is
      slid by the induction hypothesis, and the two orders of double-splicing are
      reconciled by [M.step_commuting] + the iso-transport. This generalizes the
      disjoint-only version and is the workhorse for [par_move_merge]. *)
  Lemma par_move_step_slide (N P : M.Net) (S : list (M.id * M.id))
      (a b : M.id) (r : M.Rule)
      (Hwf : M.well_formed N)
      (Hap : M.is_active_pair N a b)
      (Hf : M.fires N a b r)
      (Hpm : par_move S N P) :
    { P' : M.Net & { S' : list (M.id * M.id) &
        par_move S' (M.splice N a b r) P' * step_star_iso P P' } }.
  Proof.
    induction Hpm as [| S' N P c d s Hwf_c Hap_c Hf_c Hdisj_c Htail IH]; simpl in *.
    - (* nil: the step lands on the exact splice; zero parallel moves. *)
      set (Nab := M.splice N a b r).
      set (Hwf_Nab := M.splice_wf N a b r Hwf Hap Hf).
      refine (existT _ Nab _).
      refine (existT _ nil _).
      split.
      + exact (par_move_nil Nab).
      + refine (existT _ Nab _).
        split.
        * exact (step_star_cons N Nab Nab
                 (M.step_intro N Nab a b r Hwf Hap Hf (M.net_iso_refl Nab Hwf_Nab))
                 (step_star_refl Nab)).
        * exact (M.net_iso_refl Nab Hwf_Nab).
    - (* cons: trichotomy on the head pair w.r.t. the slid pair. *)
      destruct (M.pair_case_exists N Hwf a b c d Hap Hap_c)
        as [Hac Hbd | Had Hbc | Hac' Had' Hbc' Hbd'].
      + (* same pair: (a,b) = (c,d); the head IS the slid pair, so the
            adjusted mark is just the tail. *)
        subst.
        assert (Hr : r = s) by
          (exact (M.fires_deterministic N c d c d r s
                 (or_introl (conj eq_refl eq_refl)) Hf Hf_c)).
        subst.
        refine (existT _ P _).
        refine (existT _ S' _).
        split.
        * exact Htail.
        * refine (existT _ P _).
          split.
          ** exact (step_star_refl P).
          ** exact (M.net_iso_refl P (step_star_pres_wf N P Hwf
                 (par_move_to_star ((c,d) :: S') N P
                   (par_move_cons S' N P c d s Hwf_c Hap_c Hf_c Hdisj_c Htail)))).
      + (* swapped pair: (a,b) = (d,c); carry the tail across the
            orientation-swap iso. *)
        subst.
        assert (Hr : r = s) by
          (exact (M.fires_deterministic N d c c d r s
                 (or_intror (conj eq_refl eq_refl)) Hf Hf_c)).
        subst.
        assert (Hos : M.orientation_symmetric s) by
          (exact (M.fires_swapped_symmetric N c d s Hf_c Hf)).
        assert (Hswap_iso : M.net_iso (M.splice N c d s) (M.splice N d c s)) by
          (exact (M.orientation_symmetric_swap N c d s Hos)).
        destruct (par_move_iso_transport (M.splice N c d s) (M.splice N d c s)
                   P S' Hswap_iso Htail) as [P' [S'0 [Hpm' Hiso']]].
        refine (existT _ P' _).
        refine (existT _ S'0 _).
        split.
        * exact Hpm'.
        * refine (existT _ P _).
          split.
          ** exact (step_star_refl P).
          ** exact Hiso'.
      + (* disjoint: (a,b) ⊥ (c,d); fire (c,d) in the splice, slide the tail
            by the IH, reconcile the double-splice orders, transport. *)
        set (Ncd := M.splice N c d s).
        set (Nmid := M.splice N a b r).
        set (Nmid_cd := M.splice Nmid c d s).
        set (Ncd_ab := M.splice Ncd a b r).
        set (Hdisj_ac := (conj Hac' (conj Had' (conj Hbc' Hbd')))).
        assert (Hwf_Nmid : M.well_formed Nmid) by
          (exact (M.splice_wf N a b r Hwf Hap Hf)).
        assert (Hap_cd_mid : M.is_active_pair Nmid c d) by
          (exact (M.splice_pres_pair N a b c d r Hwf Hap Hap_c Hdisj_ac)).
        assert (Hf_cd_mid : M.fires Nmid c d s) by
          (exact (M.splice_pres_fires N a b c d r s Hwf Hap Hap_c Hdisj_ac Hf Hf_c)).
        assert (Hwf_Nmid_cd : M.well_formed Nmid_cd) by
          (exact (M.splice_wf Nmid c d s Hwf_Nmid Hap_cd_mid Hf_cd_mid)).
        assert (Hdisj_ca : c <> a /\ c <> b /\ d <> a /\ d <> b) by
          (exact (conj (fun H => Hac' (eq_sym H))
                 (conj (fun H => Hbc' (eq_sym H))
                   (conj (fun H => Had' (eq_sym H)) (fun H => Hbd' (eq_sym H)))))).
        assert (Hwf_ncd : M.well_formed Ncd) by
          (exact (M.splice_wf N c d s Hwf_c Hap_c Hf_c)).
        assert (Hap_ab_ncd : M.is_active_pair Ncd a b) by
          (exact (M.splice_pres_pair N c d a b s Hwf_c Hap_c Hap Hdisj_ca)).
        assert (Hf_ab_ncd : M.fires Ncd a b r) by
          (exact (M.splice_pres_fires N c d a b s r Hwf_c Hap_c Hap Hdisj_ca Hf_c Hf)).
        destruct (IH Hwf_ncd Hap_ab_ncd Hf_ab_ncd) as [P'' [S'' [Hpm'' Hssi]]].
        assert (Hcomm : M.net_iso Nmid_cd Ncd_ab) by
          (exact (M.step_commuting N a b c d r s Hwf Hap Hap_c Hdisj_ac Hf Hf_c)).
        assert (Hinv : M.net_iso Ncd_ab Nmid_cd) by
          (exact (M.net_iso_sym Nmid_cd Ncd_ab Hcomm Hwf_Nmid_cd)).
        destruct (par_move_iso_transport Ncd_ab Nmid_cd P'' S'' Hinv Hpm'')
          as [P' [S''' [Hpm' Hiso']]].
        assert (Hwf_P : M.well_formed P) by
          (exact (step_star_pres_wf N P Hwf
                 (par_move_to_star ((c,d) :: S') N P
                   (par_move_cons S' N P c d s Hwf_c Hap_c Hf_c Hdisj_c Htail)))).
        assert (Hdisj_cd_S''' : pair_disjoint_from_list c d S''') by
          (exact (par_move_disjoint_from_spliced Nmid_cd P' S''' c d
                 (fun e f Hap_ef =>
                    M.splice_kills_pair Nmid c d e f s Hwf_Nmid Hap_cd_mid Hf_cd_mid Hap_ef)
                 Hpm')).
        refine (existT _ P' (existT _ ((c,d) :: S''')
                   (par_move_cons S''' Nmid P' c d s Hwf_Nmid Hap_cd_mid Hf_cd_mid
                      Hdisj_cd_S''' Hpm',
                     _))).
        exact (step_star_iso_trans P P'' P' Hwf_P Hssi
               (existT _ P'' (step_star_refl P'', Hiso'))).
  Qed.

  (** [par_move_merge] — the parallel-moves lemma (the KEY lemma): two parallel
      moves from [N] (firing the marks [S1] and [S2]) have a common reduct up to
      isomorphism. The common reduct is obtained by firing the union of the two
      marks. This is the SN-free Church-Rosser core for interaction nets
      (Lamping 1990); it is the set-sized generalization of [diamond]. *)
  Lemma par_move_merge (N P1 : M.Net) (Hwf : M.well_formed N)
      (S1 : list (M.id * M.id)) (H1 : par_move S1 N P1) :
    forall (P2 : M.Net) (S2 : list (M.id * M.id)) (H2 : par_move S2 N P2),
      { P : M.Net & step_star_iso P1 P * step_star_iso P2 P }.
  Proof.
    induction H1 as [| S1' N P1 a b r Hwf_a Hap_a Hf_a Hdisj_a Htail1 IH1].
    - (* S1 = nil: P1 = N; the common reduct is P2 itself. *)
      intros P2 S2 H2.
      set (HwfP2 := step_star_pres_wf N P2 Hwf (par_move_to_star S2 N P2 H2)).
      refine (existT _ P2 _).
      refine (_, _).
      refine (existT _ P2 _).
      refine (_, _).
      exact (par_move_to_star S2 N P2 H2).
      exact (M.net_iso_refl P2 HwfP2).
      refine (existT _ P2 _).
      refine (_, _).
      exact (step_star_refl P2).
      exact (M.net_iso_refl P2 HwfP2).
    - (* S1 = (a,b) :: S1'. *)
      intros P2 S2 H2.
      set (Nmid := M.splice N a b r).
      set (Hwf_Nmid := M.splice_wf N a b r Hwf_a Hap_a Hf_a).
      destruct H2 as [| S2' N P2 c d s Hwf_c Hap_c Hf_c Hdisj_c Htail2].
      + (* S2 = nil: P2 = N; the common reduct is P1 itself. *)
        set (H1rec := par_move_cons S1' N P1 a b r Hwf_a Hap_a Hf_a Hdisj_a Htail1).
        set (HwfP1 := step_star_pres_wf N P1 Hwf (par_move_to_star ((a,b) :: S1') N P1 H1rec)).
        refine (existT _ P1 _).
        refine (_, _).
        refine (existT _ P1 _).
        refine (_, _).
        exact (step_star_refl P1).
        exact (M.net_iso_refl P1 HwfP1).
        refine (existT _ P1 _).
        refine (_, _).
        exact (par_move_to_star ((a,b) :: S1') N P1 H1rec).
        exact (M.net_iso_refl P1 HwfP1).
      + (* S2 = (c,d) :: S2': trichotomy on the heads. *)
        set (Ncd := M.splice N c d s).
        destruct (M.pair_case_exists N Hwf a b c d Hap_a Hap_c)
          as [Hac Hbd | Had Hbc | Hac' Had' Hbc' Hbd'].
        * (* same pair: (a,b) = (c,d); Nmid = Ncd, so IH1 applies directly. *)
          subst.
          assert (Hr : r = s) by
            (exact (M.fires_deterministic N c d c d r s
                   (or_introl (conj eq_refl eq_refl)) Hf_a Hf_c)).
          subst.
          destruct (IH1 Hwf_Nmid P2 S2' Htail2) as [P Hrest].
          exact (existT _ P Hrest).
        * (* swapped pair: (a,b) = (d,c); Nmid and Ncd are related by the
              orientation-swap iso; transport the S2 tail across, then IH1. *)
          subst.
          assert (Hr : r = s) by
            (exact (M.fires_deterministic N d c c d r s
                   (or_intror (conj eq_refl eq_refl)) Hf_a Hf_c)).
          subst.
          assert (Hos : M.orientation_symmetric s) by
            (exact (M.fires_swapped_symmetric N c d s Hf_c Hf_a)).
          assert (Hswap_iso : M.net_iso Ncd Nmid) by
            (exact (M.orientation_symmetric_swap N c d s Hos)).
          destruct (par_move_iso_transport Ncd Nmid P2 S2' Hswap_iso Htail2)
            as [P2' [S2'' [Hpm' Hiso']]].
          destruct (IH1 Hwf_Nmid P2' S2'' Hpm') as [P Hrest].
          refine (existT _ P _).
          split.
          exact (fst Hrest).
          exact (step_star_iso_trans P2 P2' P
                 (step_star_pres_wf N P2 Hwf
                   (par_move_to_star ((c,d) :: S2') N P2
                     (par_move_cons S2' N P2 c d s Hwf_c Hap_c Hf_c Hdisj_c Htail2)))
                 (existT _ P2 (step_star_refl P2, Hiso'))
                 (snd Hrest)).
        * (* disjoint: (a,b) ⊥ (c,d). Slide (a,b) past the S2 tail (weak
              step-slide), transport the result to Nmid_cd, prepend (c,d) to
              form a mark from Nmid, apply IH1, and repack. *)
          set (Nmid_cd := M.splice Nmid c d s).
          set (Ncd_ab := M.splice Ncd a b r).
          set (Hdisj_ac := (conj Hac' (conj Had' (conj Hbc' Hbd')))).
          set (Hdisj_ca := (conj (fun H => Hac' (eq_sym H))
                 (conj (fun H => Hbc' (eq_sym H))
                   (conj (fun H => Had' (eq_sym H)) (fun H => Hbd' (eq_sym H)))))).
          assert (Hap_cd_mid : M.is_active_pair Nmid c d) by
            (exact (M.splice_pres_pair N a b c d r Hwf_a Hap_a Hap_c Hdisj_ac)).
          assert (Hf_cd_mid : M.fires Nmid c d s) by
            (exact (M.splice_pres_fires N a b c d r s Hwf_a Hap_a Hap_c Hdisj_ac Hf_a Hf_c)).
          assert (Hwf_Nmid_cd : M.well_formed Nmid_cd) by
            (exact (M.splice_wf Nmid c d s Hwf_Nmid Hap_cd_mid Hf_cd_mid)).
          assert (Hwf_ncd : M.well_formed Ncd) by
            (exact (M.splice_wf N c d s Hwf_c Hap_c Hf_c)).
          assert (Hap_ab_ncd : M.is_active_pair Ncd a b) by
            (exact (M.splice_pres_pair N c d a b s Hwf_c Hap_c Hap_a Hdisj_ca)).
          assert (Hf_ab_ncd : M.fires Ncd a b r) by
            (exact (M.splice_pres_fires N c d a b s r Hwf_c Hap_c Hap_a Hdisj_ca Hf_c Hf_a)).
          destruct (par_move_step_slide Ncd P2 S2' a b r Hwf_ncd Hap_ab_ncd Hf_ab_ncd Htail2)
            as [P2' [S2'' [Hpm'' Hssi2]]].
          assert (Hcomm : M.net_iso Nmid_cd Ncd_ab) by
            (exact (M.step_commuting N a b c d r s Hwf Hap_a Hap_c Hdisj_ac Hf_a Hf_c)).
          assert (Hinv : M.net_iso Ncd_ab Nmid_cd) by
            (exact (M.net_iso_sym Nmid_cd Ncd_ab Hcomm Hwf_Nmid_cd)).
          destruct (par_move_iso_transport Ncd_ab Nmid_cd P2' S2'' Hinv Hpm'')
            as [P2'' [S2''' [Hpm''' Hiso'']]].
          assert (Hdisj_cd_S2''' : pair_disjoint_from_list c d S2''') by
            (exact (par_move_disjoint_from_spliced Nmid_cd P2'' S2''' c d
                   (fun e f Hap_ef =>
                      M.splice_kills_pair Nmid c d e f s Hwf_Nmid Hap_cd_mid Hf_cd_mid Hap_ef)
                   Hpm''')).
          assert (H2mark : par_move ((c,d) :: S2''') Nmid P2'') by
            (exact (par_move_cons S2''' Nmid P2'' c d s Hwf_Nmid Hap_cd_mid Hf_cd_mid
                   Hdisj_cd_S2''' Hpm''')).
          destruct (IH1 Hwf_Nmid P2'' ((c,d) :: S2''') H2mark) as [P Hrest].
          refine (existT _ P _).
          split.
          exact (fst Hrest).
          set (Hwf_P2 := step_star_pres_wf N P2 Hwf
                 (par_move_to_star ((c,d) :: S2') N P2
                   (par_move_cons S2' N P2 c d s Hwf_c Hap_c Hf_c Hdisj_c Htail2))).
          set (Hssi22 := step_star_iso_trans P2 P2' P2'' Hwf_P2 Hssi2
                 (existT _ P2' (step_star_refl P2', Hiso''))).
          exact (step_star_iso_trans P2 P2'' P Hwf_P2 Hssi22 (snd Hrest)).
  Qed.

  (** [step_star_to_par_move] — standardization: any [step_star] derivation
      from [N] to [P] can be reorganized as a [par_move] (an ordered list of
      pairwise-disjoint active pairs fired in sequence) from [N] to some net
      [P'] isomorphic to [P]. This is the converse of [par_move_to_star] and
      the bridge that lets [confluence] reduce to the parallel-moves lemma
      [par_move_merge]. The induction absorbs one step at a time: the step's
      fired pair is prepended to the mark reorganized from the remainder,
      transported across the step's isomorphism, with the head-disjointness
      guaranteed by the killing invariant ([par_move_disjoint_from_spliced]
      + [M.splice_kills_pair]). *)
  Lemma step_star_to_par_move (N P : M.Net) (Hwf : M.well_formed N)
      (Hss : step_star N P) :
    { S : list (M.id * M.id) &
      { P' : M.Net & par_move S N P' * M.net_iso P P' } }.
  Proof.
    induction Hss as [| N0 N' P0 Hstep Hss2 IH].
    - (* [step_star_refl]: the empty mark, [P' = N]. *)
      refine (existT _ nil _).
      refine (existT _ N _).
      refine (_, _).
      exact (par_move_nil N).
      exact (M.net_iso_refl N Hwf).
    - (* [step_star_cons]: absorb the step [N0 -> N'] (firing ([a],[b]) with
          [r]) by prepending ([a],[b]) to the mark reorganized from the
          remainder [N' ~> P0]. *)
      destruct (M.step_decomp N0 N' Hstep) as [r [a [b [Hiso Hprops]]]].
      destruct Hprops as [HwfN Hap0].
      destruct Hap0 as [Hap Hf].
      set (Nsp := M.splice N0 a b r).
      set (Hwf_Nsp := M.splice_wf N0 a b r HwfN Hap Hf).
      set (Hwf_N' := M.net_iso_pres_wf Nsp N' Hiso Hwf_Nsp).
      destruct (IH Hwf_N') as [S [P' [Hpm HisoP]]].
      set (Hiso_rev := M.net_iso_sym Nsp N' Hiso Hwf_Nsp).
      destruct (par_move_iso_transport N' Nsp P' S Hiso_rev Hpm)
        as [P'' [S' [Hpm' Hiso']]].
      set (Hdisj := par_move_disjoint_from_spliced Nsp P'' S' a b
             (fun c d Hap_cd =>
                M.splice_kills_pair N0 a b c d r HwfN Hap Hf Hap_cd)
             Hpm').
      refine (existT _ ((a,b) :: S') _).
      refine (existT _ P'' _).
      refine (_, _).
      exact (par_move_cons S' N0 P'' a b r HwfN Hap Hf Hdisj Hpm').
      exact (M.net_iso_trans P0 P' P'' HisoP Hiso').
  Qed.

  (** [confluence] — the full confluence (Church-Rosser): two nets reachable
      from [N] (up to isomorphism) have a common reduct (up to isomorphism).
      PROVED by the parallel-moves / standardization argument: each
      [step_star_iso] is lifted to a [par_move] from [N] via
      [step_star_to_par_move] (standardization), the two parallel moves are
      merged to a common reduct [Q] by [par_move_merge] (the SN-free
      Church-Rosser core, Lamping 1990), and the result is repacked back to
      "up to isomorphism" via [step_star_iso_compat_source]. This is the
      non-circular route: a naive peak-lemma induction on the two star
      derivations is circular (after inducting on one derivation its source
      diverges from the other's, and re-aligning them is itself a confluence
      instance), whereas the parallel-moves merge interleaves the two
      derivations using the commutation of disjoint pairs. *)
  Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
      (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  Proof.
    destruct H1 as [P1s [Hss1 Hiso1]].
    destruct H2 as [P2s [Hss2 Hiso2]].
    (* Standardize both stars into par_moves from [N]. *)
    destruct (step_star_to_par_move N P1s Hwf Hss1) as [S1 [P1p [Hpm1 Hiso1s]]].
    destruct (step_star_to_par_move N P2s Hwf Hss2) as [S2 [P2p [Hpm2 Hiso2s]]].
    (* Merge the two par_moves: a common reduct [Q]. *)
    destruct (par_move_merge N P1p Hwf S1 Hpm1 P2p S2 Hpm2) as [Q [Hmq1 Hmq2]].
    (* [Hmq1 : step_star_iso P1p Q], [Hmq2 : step_star_iso P2p Q]. *)
    destruct Hmq1 as [X1 [Hss1p HisoQ1]].
    destruct Hmq2 as [X2 [Hss2p HisoQ2]].
    (* Well-formedness of the intermediate nets (for the iso symmetries and
          the source-compatibility bridge). *)
    set (Hwf_P1s := step_star_pres_wf N P1s Hwf Hss1).
    set (Hwf_P1p := M.net_iso_pres_wf P1s P1p Hiso1s Hwf_P1s).
    set (Hwf_P2s := step_star_pres_wf N P2s Hwf Hss2).
    set (Hwf_P2p := M.net_iso_pres_wf P2s P2p Hiso2s Hwf_P2s).
    (* [P1p] is isomorphic to [N1] (via [P1s]); transport the step_star to
          [N1]. Similarly for [P2p] / [N2]. *)
    set (Hiso_p1_n1 := M.net_iso_trans P1p P1s N1
           (M.net_iso_sym P1s P1p Hiso1s Hwf_P1s) Hiso1).
    set (Hiso_p2_n2 := M.net_iso_trans P2p P2s N2
           (M.net_iso_sym P2s P2p Hiso2s Hwf_P2s) Hiso2).
    destruct (step_star_iso_compat_source P1p N1 X1 Hwf_P1p Hiso_p1_n1 Hss1p)
      as [Y1 [Hss1N HisoX1N]].
    destruct (step_star_iso_compat_source P2p N2 X2 Hwf_P2p Hiso_p2_n2 Hss2p)
      as [Y2 [Hss2N HisoX2N]].
    (* Repack: [step_star_iso N1 Q] = [step_star N1 Y1] + [net_iso Y1 Q]. *)
    refine (existT _ Q _).
    refine (_, _).
    refine (existT _ Y1 (Hss1N, M.net_iso_trans Y1 X1 Q HisoX1N HisoQ1)).
    refine (existT _ Y2 (Hss2N, M.net_iso_trans Y2 X2 Q HisoX2N HisoQ2)).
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
