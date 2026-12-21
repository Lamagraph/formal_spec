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
 * - [diamond] / [confluence] / [nf_unique] — STATED and [Admitted]: the
 *   confluence theorems. Their proofs are the user-approved #59 S4 deferral
 *   (blocked on the [sc_wl_block] hand-off-terminal wire defect). They are
 *   stated over the interface so that filling them in later (#59 S4) is a
 *   single, representation-independent effort.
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
  (** ** The confluence theorems (STATED, Admitted — #59 S4 deferral) *)

  (** [diamond] — the one-step diamond: two steps from [N] land on nets that
      have a common reduct up to isomorphism.
      DEFERRED (#59 S4): the proof is blocked on the [sc_wl_block] hand-off-
      terminal wire defect. Stated over the interface so the fill-in is a
      single representation-independent effort. *)
  Theorem diamond (N N1 N2 : M.Net)
      (H1 : M.step N N1) (H2 : M.step N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  Proof.
  Admitted.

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
