(**
 * CtlStarTacSelfTest — synthetic self-tests for the [CtlStarTac] skeleton
 * tactics.
 *
 * One self-test module per tactics module (the [TacticsSelfTest] pattern,
 * P5). The goals are **synthetic** (a generic transition system: a [State]
 * type, a [step] relation, a state [s], and predicates [P]/[Q]) — they pin
 * the tactic **contracts** (recognition, skeleton, residuals) without
 * depending on any specific transition system. The statements use the
 * **CTL*-operator form** (not the pre-unfolded [forall] form) so the
 * self-tests exercise the full [ctlstar_simpl] unfolding pipeline, matching
 * the real targets. The operators carry [State] / [step] as leading binders
 * (from [CtlStar]'s [CtlStarCore] section), so the statements thread them
 * explicitly: [A State step ψ s], [pG State ψ], …. (The path quantifiers
 * [A]/[E] carry [step]; the path-formula operators carry only [State].)
 *
 * The **two-level** structure is exercised end-to-end: a level-1 tactic
 * ([ctlstar_a] / [ctlstar_e]) discharges the path quantifier, then a
 * level-2 tactic ([ctlstar_g] / [ctlstar_pbalways] / [ctlstar_eexists])
 * discharges the path formula. The universal-operator tests use **trivial**
 * path formulas (e.g. [fun f k => f k = f k], [fun f k => True]) so the
 * residuals are trivial — these pin the skeleton contracts. The
 * existential-path-quantifier test ([t_ctlstar_e]) takes the path witness as
 * a hypothesis (the witness is content) and closes with [exact H] — this
 * pins the "recognize and leave" contract.
 *
 * Negative behavior (a tactic fails on a non-matching shape) is verified
 * interactively during development, not committed as a test (Rocq has no
 * "assert this tactic fails" idiom).
 *)

Require Import LamaGraph.Arch.CtlStar.
Require Import LamaGraph.Arch.Ctl.
Require Import LamaGraph.Arch.CtlStarTac.

Section CtlStarTacSelfTest.
  Variable (State : Type) (step : State -> State -> Prop) (s : State).
  Variable (P Q : State -> Prop).

  (** [ctlstar_simpl] unfolds [A] to [forall f, path s f -> f 0 = f 0];
      [intros] + [reflexivity] close it. *)
  Lemma t_ctlstar_simpl : A State step (fun f k => f k = f k) s.
  Proof.
    ctlstar_simpl.
    intros f _. reflexivity.
  Qed.

  (** [ctlstar_a] on [A State step (fun f k => f k = f k) s]: the skeleton
      [intros f Hpath] leaves [f 0 = f 0]; [reflexivity] closes it. *)
  Lemma t_ctlstar_a : A State step (fun f k => f k = f k) s.
  Proof.
    ctlstar_a.
    reflexivity.
  Qed.

  (** [ctlstar_e] on [E State step (fun f k => P (f k)) s] from a context
      witness: the tactic recognizes the unfolded shape and leaves the goal;
      [exact H] closes it (the path witness is content). *)
  Lemma t_ctlstar_e (H : exists f, path State step s f /\ P (f 0)) :
    E State step (fun f k => P (f k)) s.
  Proof.
    ctlstar_e.
    exact H.
  Qed.

  (** [ctlstar_a] + [ctlstar_g] on [A State step (pG State (fun f k =>
      f k = f k)) s]: [ctlstar_a] (intros f Hpath) leaves the [pG] residual;
      [ctlstar_g] (intros j Hj) leaves [f j = f j]; [reflexivity] closes it.
      Exercises the full two-level pipeline. *)
  Lemma t_ctlstar_ag : A State step (pG State (fun f k => f k = f k)) s.
  Proof.
    ctlstar_a.
    ctlstar_g.
    reflexivity.
  Qed.

  (** [ctlstar_a] + [ctlstar_eexists] on [A State step (pF State (fun f
      k => True)) s]: [ctlstar_a] (intros f Hpath) leaves [exists j, 0 <= j
      /\ True]; [ctlstar_eexists] tries [j = 0] and [eauto] closes [0 <= 0
      /\ True]. Exercises the full two-level pipeline. *)
  Lemma t_ctlstar_af : A State step (pF State (fun f k => True)) s.
  Proof.
    ctlstar_a.
    ctlstar_eexists.
  Qed.

  (** [ctlstar_a] + [ctlstar_eexists] on [A State step (pU State (fun f
      k => True) (fun f k => True)) s]: [ctlstar_a] (intros f Hpath) leaves
      the [pU] residual [exists j, 0 <= j /\ True /\ forall i, 0 <= i < j ->
      True]; [ctlstar_eexists] tries [j = 0] and [eauto] closes it (the
      [forall] is vacuous). Exercises the full two-level pipeline. *)
  Lemma t_ctlstar_au : A State step (pU State (fun f k => True) (fun f k => True)) s.
  Proof.
    ctlstar_a.
    ctlstar_eexists.
  Qed.

  (** [ctlstar_a] on [A State step (pX State (fun f k => f k = f k)) s]:
      [ctlstar_a] (intros f Hpath, post-[ctlstar_simpl]) leaves [f 1 = f 1];
      [reflexivity] closes it. Exercises the full two-level pipeline. *)
  Lemma t_ctlstar_ax : A State step (pX State (fun f k => f k = f k)) s.
  Proof.
    ctlstar_a.
    reflexivity.
  Qed.

  (** [ctlstar_a] + [ctlstar_pbalways] on [A State step (pBAlways State
      0 (fun f k => f k = f k)) s]: [ctlstar_a] (intros f Hpath) leaves the
      [pBAlways] residual [forall j, 0 <= j /\ j <= 0 -> f j = f j];
      [ctlstar_pbalways] (intros j Hj) leaves [f j = f j]; [reflexivity]
      closes it. Exercises the full two-level pipeline. *)
  Lemma t_ctlstar_apbalways : A State step (pBAlways State 0 (fun f k => f k = f k)) s.
  Proof.
    ctlstar_a.
    ctlstar_pbalways.
    reflexivity.
  Qed.

  (** [ctlstar_a] + [ctlstar_eexists] on [A State step (pBEven State 0
      (fun f k => True)) s]: [ctlstar_a] (intros f Hpath) leaves [exists j,
      0 <= j /\ j <= 0 /\ True]; [ctlstar_eexists] tries [j = 0] and [eauto]
      closes it. Exercises the full two-level pipeline. *)
  Lemma t_ctlstar_apeven : A State step (pBEven State 0 (fun f k => True)) s.
  Proof.
    ctlstar_a.
    ctlstar_eexists.
  Qed.

  (** [ctlstar_a] + [ctlstar_eexists] on [A State step (pBUntil State 0
      (fun f k => True) (fun f k => True)) s]: [ctlstar_a] (intros f Hpath)
      leaves the [pBUntil] residual; [ctlstar_eexists] tries [j = 0] and
      [eauto] closes it. Exercises the full two-level pipeline. *)
  Lemma t_ctlstar_apbuntil : A State step (pBUntil State 0 (fun f k => True) (fun f k => True)) s.
  Proof.
    ctlstar_a.
    ctlstar_eexists.
  Qed.

End CtlStarTacSelfTest.
