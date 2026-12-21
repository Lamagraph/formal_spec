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
 * - [confluence] / [nf_unique] — STATED and [Admitted]: the full confluence
 *   (Church-Rosser) and unique-normal-form theorems. Their proofs are the
 *   user-approved #59 S4 deferral (blocked on the [sc_wl_block] hand-off-
 *   terminal wire defect). They are stated over the interface so that filling
 *   them in later (#59 S4) is a single, representation-independent effort.
 *
 * Dependency: [NetSig] only (plus [Stdlib.Logic.Classical] for [classic]).
 *)

Require Import NetSig.
Require Import Stdlib.Logic.Classical.

Module MakeMath (M : NetSig).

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

  (** [confluence] — the full confluence (Church-Rosser): two nets reachable
      from [N] (up to isomorphism) have a common reduct (up to isomorphism).
      DEFERRED (#59 S4): the proof is blocked on the [sc_wl_block] hand-off-
      terminal wire defect. Stated over the interface so the fill-in is a
      single representation-independent effort. *)
  Theorem confluence (N N1 N2 : M.Net)
      (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  Proof.
  Admitted.

  (** [nf_unique] — unique normal forms up to isomorphism: two normal forms
      reachable from [N] (up to isomorphism) are isomorphic.
      DEFERRED (#59 S4): the proof is blocked on the [sc_wl_block] hand-off-
      terminal wire defect. Stated over the interface so the fill-in is a
      single representation-independent effort. *)
  Theorem nf_unique (N Nf1 Nf2 : M.Net)
      (Hnf1 : is_normal_form Nf1) (Hnf2 : is_normal_form Nf2)
      (H1 : step_star_iso N Nf1) (H2 : step_star_iso N Nf2) :
    M.net_iso Nf1 Nf2.
  Proof.
  Admitted.

End MakeMath.
