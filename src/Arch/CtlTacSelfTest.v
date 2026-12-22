(**
 * CtlTacSelfTest — synthetic self-tests for the [CtlTac] skeleton tactics.
 *
 * One self-test module per tactics module (the [TacticsSelfTest] pattern,
 * P5). The goals are **synthetic** (a generic transition system: a [State]
 * type, a [step] relation, a state [s], and predicates [P]/[Q]) — they pin
 * the tactic **contracts** (recognition, skeleton, residuals) without
 * depending on any specific transition system. The statements use the
 * **CTL-operator form** (not the pre-unfolded [forall] form) so the
 * self-tests exercise the full [ctl_simpl] unfolding pipeline, matching the
 * real targets. The operators carry [State] / [step] as leading binders
 * (from [Ctl]'s [CtlCore] section), so the statements thread them
 * explicitly: [AX State step φ s].
 *
 * The universal-operator tests ([t_ctl_ax], [t_ctl_ag], [t_ctl_af],
 * [t_ctl_au]) use **trivial** residuals (e.g. [fun s' => s' = s'],
 * [fun s' => True]) so the skeleton + [reflexivity] / [trivial] closes them
 * — these pin the skeleton contracts. The existential-operator tests
 * ([t_ctl_ex], [t_ctl_ef], …) take the witness as a hypothesis (the witness
 * is content) and close with [exact H] — these pin the "recognize and leave"
 * contract.
 *
 * Negative behavior (a tactic fails on a non-matching shape) is verified
 * interactively during development, not committed as a test (Coq has no
 * "assert this tactic fails" idiom).
 *)

Require Import LamaGraph.Arch.Ctl.
Require Import LamaGraph.Arch.CtlTac.
Require Import Stdlib.micromega.Lia.

Section CtlTacSelfTest.
  Variable (State : Type) (step : State -> State -> Prop) (s : State).
  Variable (P Q : State -> Prop).

  (** [ctl_simpl] unfolds [AX] to [forall s', step s s' -> s' = s'];
      [intros] + [reflexivity] close it. *)
  Lemma t_ctl_simpl : AX State step (fun s' => s' = s') s.
  Proof.
    ctl_simpl.
    intros s' _. reflexivity.
  Qed.

  (** [ctl_ax] on [AX State step (fun s' => s' = s') s]: the skeleton
      [intros s' Hstep] leaves [s' = s']; [reflexivity] closes it. *)
  Lemma t_ctl_ax : AX State step (fun s' => s' = s') s.
  Proof.
    ctl_ax.
    reflexivity.
  Qed.

  (** [ctl_ag] on [AG State step (fun s' => s' = s') s]: the skeleton
      [intros f Hpath n] leaves [f n = f n]; [reflexivity] closes it. *)
  Lemma t_ctl_ag : AG State step (fun s' => s' = s') s.
  Proof.
    ctl_ag.
    reflexivity.
  Qed.

  (** [ctl_af] on [AF State step (fun s' => True) s]: the skeleton
      [intros f Hpath] leaves [exists n, True]; [eexists 0; trivial] closes
      it. *)
  Lemma t_ctl_af : AF State step (fun s' => True) s.
  Proof.
    ctl_af.
    eexists 0. trivial.
  Qed.

  (** [ctl_au] on [AU State step (fun s' => True) (fun s' => True) s]: the
      skeleton [intros f Hpath] leaves [exists n, True /\ forall m, m < n ->
      True]; [eexists 0; split; [trivial | intros m _; trivial]] closes it. *)
  Lemma t_ctl_au : AU State step (fun s' => True) (fun s' => True) s.
  Proof.
    ctl_au.
    eexists 0. split. trivial. intros m _. trivial.
  Qed.

  (** [ctl_ex] on [EX State step (fun s' => P s') s] from a context witness:
      the tactic recognizes the unfolded shape and leaves the goal; [exact H]
      closes it (the witness is content). *)
  Lemma t_ctl_ex (H : exists s', step s s' /\ P s') :
    EX State step (fun s' => P s') s.
  Proof.
    ctl_ex.
    exact H.
  Qed.

  (** [ctl_eg] on [EG State step (fun s' => P s') s] from a context witness:
      the tactic recognizes the unfolded shape and leaves the goal; [exact H]
      closes it (the path witness is content). *)
  Lemma t_ctl_eg (H : exists f, path State step s f /\ forall n, P (f n)) :
    EG State step (fun s' => P s') s.
  Proof.
    ctl_eg.
    exact H.
  Qed.

  (** [ctl_ef] on [EF State step (fun s' => P s') s] from a context witness:
      the tactic recognizes the unfolded shape and leaves the goal; [exact H]
      closes it (the path witness is content). *)
  Lemma t_ctl_ef (H : exists f, path State step s f /\ exists n, P (f n)) :
    EF State step (fun s' => P s') s.
  Proof.
    ctl_ef.
    exact H.
  Qed.

  (** [ctl_eu] on [EU State step (fun s' => P s') (fun s' => Q s') s] from a
      context witness: the tactic recognizes the unfolded shape and leaves the
      goal; [exact H] closes it (the path witness is content). *)
  Lemma t_ctl_eu
      (H : exists f, path State step s f /\ exists n, Q (f n) /\ forall m, m < n -> P (f m)) :
    EU State step (fun s' => P s') (fun s' => Q s') s.
  Proof.
    ctl_eu.
    exact H.
  Qed.

  (**************************************************************************)
  (** ** The [ctl_auto] cascade suite (S2) *)

  (** The [ctl_auto] driver (S2) closes each of the universal-operator shapes
      end-to-end (the [intros] skeleton + the trivial residual via [eauto]),
      plus a law-consequence goal and an assumption-closed edge case. Each
      statement is the same shape as the corresponding skeleton self-test
      above, but is closed by [ctl_auto] alone. *)

  (** [ctl_auto] on [AX State step (fun s' => s' = s') s]: the cascade runs
      [ctl_ax] (intros skeleton), then [eauto] closes [s' = s']. Fully closed
      by [ctl_auto]. *)
  Lemma t_auto_ax : AX State step (fun s' => s' = s') s.
  Proof.
    ctl_auto.
  Qed.

  (** [ctl_auto] on [AG State step (fun s' => s' = s') s]: the cascade runs
      [ctl_ag] (intros f Hpath n skeleton), then [eauto] closes [f n = f n].
      Fully closed by [ctl_auto]. *)
  Lemma t_auto_ag : AG State step (fun s' => s' = s') s.
  Proof.
    ctl_auto.
  Qed.

  (** [ctl_auto] on [AF State step (fun s' => True) s]: the cascade runs
      [ctl_af] (intros f Hpath skeleton), then [eauto] closes [exists n,
      True]. Fully closed by [ctl_auto]. *)
  Lemma t_auto_af : AF State step (fun s' => True) s.
  Proof.
    ctl_auto.
  Qed.

  (** [ctl_auto] on [AU State step (fun s' => True) (fun s' => True) s]: the
      cascade runs [ctl_au] (intros f Hpath skeleton), then [eauto] closes
      [exists n, True /\ forall m, m < n -> True]. Fully closed by
      [ctl_auto]. *)
  Lemma t_auto_au : AU State step (fun s' => True) (fun s' => True) s.
  Proof.
    ctl_auto.
  Qed.

  (** [ctl_auto] on [AF State step P s] from [H : AG State step P s]: the
      cascade runs [ctl_af] (intros f Hpath skeleton), leaving [exists n, P
      (f n)]; [ctl_eexists] tries [n = 0], and [eauto with ctl_db] closes
      [P (f 0)] by applying [H] (which gives [forall n, P (f n)]) at [n = 0].
      Fully closed by [ctl_auto]. *)
  Lemma t_auto_ag_impl_af (H : AG State step P s) : AF State step P s.
  Proof.
    ctl_auto.
  Qed.

  (** Edge case: [ctl_auto] on a goal already in the context — the
      [assumption] branch (first in the [repeat]) closes it before any
      skeleton work. Fully closed by [ctl_auto]. *)
  Lemma t_edge_assumption (H : AX State step (fun s' => s' = s') s) :
    AX State step (fun s' => s' = s') s.
  Proof.
    ctl_auto.
  Qed.
End CtlTacSelfTest.
