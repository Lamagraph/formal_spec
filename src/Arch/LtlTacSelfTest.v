(**
 * LtlTacSelfTest — synthetic self-tests for the [LtlTac] skeleton tactics.
 *
 * One self-test module per tactics module (the [TacticsSelfTest] pattern,
 * P5). The goals are **synthetic** (a generic trace [tr k := iter step k s]
 * over an arbitrary state type [t]) — they pin the tactic **contracts**
 * (recognition, skeleton, residuals) without depending on the compute unit.
 * The statements use the **LTL-operator form** (not the pre-unfolded
 * [forall] form) so the self-tests exercise the full [ltl_simpl] unfolding
 * pipeline, matching the real [LtlCu] targets.
 *
 * Negative behavior (a tactic fails on a non-matching shape) is verified
 * interactively during development, not committed as a test (Coq has no
 * "assert this tactic fails" idiom).
 *)

Require Import LamaGraph.Arch.Ltl.
Require Import LamaGraph.Arch.LtlTac.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.Tactics.

Section LtlTacSelfTest.
  Variable (t : Type) (step : t -> t) (s : t).
  Definition tr (k : nat) : t := iter step k s.
  Variable (P : t -> Prop).
  Hypothesis H0 : P s.
  Hypothesis Hpres : forall x, P x -> P (step x).

  (** [ltl_simpl] unfolds [Always] to [forall k, k = k]; [reflexivity]
      closes it. *)
  Lemma t_ltl_simpl : Always (fun k => k = k).
  Proof.
    ltl_simpl.
    intros k. reflexivity.
  Qed.

  (** [ltl_always] on [Always (fun k => P (tr k))]: the base residual [P (tr
      0)] is [P s] (definitionally) = [H0]; the step residual [P (tr (S k))]
      (with [IH : P (tr k)]) is closed by exposing the [iter] form
      ([unfold tr; cbn] — [rewrite] does not match modulo conversion),
      rewriting with [iter_comm] to [P (step (tr k))], and applying [Hpres].
      (Per D6: the step residual is closed by the caller via an explicit
      rewrite — [eauto] does not rewrite via [Resolve] equality hints.) *)
  Lemma t_ltl_always : Always (fun k => P (tr k)).
  Proof.
    ltl_always.
    - exact H0.
    - unfold tr; cbn.
      rewrite (iter_comm step k s).
      exact (Hpres (tr k) IH).
  Qed.

  (** [ltl_balways] on [BAlways 3 (fun k => P (tr k) -> P (tr k))]: the
      residual [P (tr k) -> P (tr k)] (with [Hk : k <= 3]) is a trivial
      implication. *)
  Lemma t_ltl_balways : BAlways 3 (fun k => P (tr k) -> P (tr k)).
  Proof.
    ltl_balways.
    intros. assumption.
  Qed.
End LtlTacSelfTest.
