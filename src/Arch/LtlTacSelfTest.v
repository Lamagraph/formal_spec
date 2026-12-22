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
Require Import Stdlib.micromega.Lia.

Section LtlTacSelfTest.
  Variable (t : Type) (step : t -> t) (s : t).
  Definition tr (k : nat) : t := iter step k s.
  Variable (P : t -> Prop) (Q : t -> Prop).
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

  (** [ltl_beven] on [BEven 5 (fun k => P (tr k))] from a context [BEven 3 (fun
      k => P (tr k))] hypothesis: the monotonicity attempt applies
      [BEven_monotone] (3 <= 5 by [lia]). *)
  Lemma t_ltl_beven (H : BEven 3 (fun k => P (tr k))) :
    BEven 5 (fun k => P (tr k)).
  Proof.
    ltl_beven.
  Qed.

  (** [ltl_buntil] on [BUntil 2 (fun i => P (tr i)) (fun i => Q (tr i)) k]
      from [Q (tr k)]: the [BUntil_S] rewrite gives the disjunction
      [Q (tr k) \/ (P (tr k) /\ BUntil 1 … (S k))]; [left] selects the
      immediate branch. *)
  Lemma t_ltl_buntil_immediate (k : nat) (HQk : Q (tr k)) :
    BUntil 2 (fun i => P (tr i)) (fun i => Q (tr i)) k.
  Proof.
    ltl_buntil.
    left.
    exact HQk.
  Qed.

  (** [ltl_buntil] on [BUntil 2 (fun i => P (tr i)) (fun i => Q (tr i)) k]
      from [P (tr k) /\ BUntil 1 … (S k)]: the [BUntil_S] rewrite gives the
      disjunction; [right] selects the deferred branch. *)
  Lemma t_ltl_buntil_deferred (k : nat)
      (Hdef : P (tr k) /\ BUntil 1 (fun i => P (tr i)) (fun i => Q (tr i)) (S k)) :
    BUntil 2 (fun i => P (tr i)) (fun i => Q (tr i)) k.
  Proof.
    ltl_buntil.
    right.
    exact Hdef.
  Qed.

  (** [ltl_leadsto] on [LeadsTo 3 (fun k => P (tr k)) (fun k => P (tr k))]:
      the skeleton [intros k Hphi; cbn] leaves [exists j, k <= j <= k + 3 /\ P
      (tr j)] with [Hphi : P (tr k)]; the reflexive witness [j = k] closes it
      ([eexists k; split; [ lia | exact Hphi ]]). *)
  Lemma t_ltl_leadsto :
    LeadsTo 3 (fun k => P (tr k)) (fun k => P (tr k)).
  Proof.
    ltl_leadsto.
    eexists k.
    split.
    - lia.
    - exact Hphi.
  Qed.
End LtlTacSelfTest.
