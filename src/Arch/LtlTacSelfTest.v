(**
 * LtlTacSelfTest — synthetic self-tests for the [LtlTac] skeleton tactics.
 *
 * One self-test module per tactics module (the [TacticsSelfTest] pattern,
 * P5). The goals are **synthetic** (a generic trace [tr k := iter step k s]
 * over an arbitrary state type [t]) — they pin the tactic **contracts**
 * (recognition, skeleton, residuals) without depending on the compute unit.
 * The statements use the **LTL-operator form** (not the pre-unfolded
 * [forall] form) so the self-tests exercise the full [ltl_simpl] unfolding
 * pipeline, matching the shape of the compute-unit targets (the compute-unit
 * application is deferred — not yet in the tree).
 *
 * Negative behavior (a tactic fails on a non-matching shape) is verified
 * interactively during development, not committed as a test (Coq has no
 * "assert this tactic fails" idiom).
 *)

Require Import LamaGraph.Arch.Ltl.
Require Import LamaGraph.Arch.Rtl.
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
      rewrite (iter_comm _ step k s).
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
  (**************************************************************************)
  (** ** The [ltl_auto] cascade suite (S3) *)

  (** The [ltl_auto] driver (S3) closes each of the five temporal shapes
      end-to-end, plus two edge cases (bound 0, assumption-closed). Each
      statement is the same shape as the corresponding skeleton self-test
      above, but is closed by [ltl_auto] alone (plus the one residual the
      cascade leaves for the caller, where noted). *)

  (** [ltl_auto] on [Always (fun k => P (tr k))]: the cascade runs
      [ltl_always] (induction skeleton), then the base residual [P (tr 0)] =
      [P s] is closed by [assumption] ([H0]); the step residual [P (tr (S k))]
      (with [IH : P (tr k)]) is left for the caller — closed by exposing the
      [iter] form and rewriting with [iter_comm] (per D6). *)
  Lemma t_auto_always : Always (fun k => P (tr k)).
  Proof.
    ltl_auto.
    - rewrite (iter_comm _ step k s).
      exact (Hpres (tr k) IH).
  Qed.

  (** [ltl_auto] on [BAlways 3 (fun k => P (tr k) -> P (tr k))]: the cascade
      runs [ltl_balways] (intros skeleton), then the residual [P (tr k) -> P
      (tr k)] is closed by [assumption]. Fully closed by [ltl_auto]. *)
  Lemma t_auto_balways : BAlways 3 (fun k => P (tr k) -> P (tr k)).
  Proof.
    ltl_auto.
  Qed.

  (** [ltl_auto] on [BEven 5 (fun k => P (tr k))] from a context [BEven 3 (fun
      k => P (tr k))] hypothesis: the cascade runs [ltl_beven_try] (the
      folded-form tactic, before any [ltl_simpl]), whose monotonicity attempt
      applies [BEven_monotone] (3 <= 5 by [lia]). Fully closed by [ltl_auto]. *)
  Lemma t_auto_beven (H : BEven 3 (fun k => P (tr k))) :
    BEven 5 (fun k => P (tr k)).
  Proof.
    ltl_auto.
  Qed.

  (** [ltl_auto] on [BUntil 2 (fun i => P (tr i)) (fun i => Q (tr i)) k] from
      [Q (tr k)]: the cascade runs [ltl_buntil_try] (the folded-form tactic),
      whose [BUntil_S] rewrite gives the disjunction; [eauto] closes the
      immediate branch via [assumption] on [HQk]. Fully closed by [ltl_auto]. *)
  Lemma t_auto_buntil (k : nat) (HQk : Q (tr k)) :
    BUntil 2 (fun i => P (tr i)) (fun i => Q (tr i)) k.
  Proof.
    ltl_auto.
  Qed.

  (** [ltl_auto] on [LeadsTo 3 (fun k => P (tr k)) (fun k => P (tr k))]: the
      cascade runs [ltl_leadsto] (intros skeleton), leaving [exists j, k <= j
      <= k + 3 /\ P (tr j)] with [Hphi : P (tr k)]; the reflexive witness
      [j = k] is supplied by the caller ([eexists k; split; [ lia | exact Hphi
      ]]). *)
  Lemma t_auto_leadsto :
    LeadsTo 3 (fun k => P (tr k)) (fun k => P (tr k)).
  Proof.
    ltl_auto.
    eexists k.
    split.
    - lia.
    - exact Hphi.
  Qed.

  (** Edge case: [ltl_auto] on [BUntil 0 (fun i => P (tr i)) (fun i => Q (tr
      i)) k] from [Q (tr k)]: the bound is 0, so [ltl_buntil_try]'s [BUntil_S]
      rewrite fails and [BUntil_0] succeeds (the goal becomes [Q (tr k)]);
      [eauto] closes it via [assumption] on [HQk]. Fully closed by
      [ltl_auto]. *)
  Lemma t_edge_buntil0 (k : nat) (HQk : Q (tr k)) :
    BUntil 0 (fun i => P (tr i)) (fun i => Q (tr i)) k.
  Proof.
    ltl_auto.
  Qed.

  (** Edge case: [ltl_auto] on a goal already in the context — the [assumption]
      branch (first in the [repeat]) closes it before any skeleton work. Fully
      closed by [ltl_auto]. *)
  Lemma t_edge_assumption (H : Always (fun k => P (tr k))) :
    Always (fun k => P (tr k)).
  Proof.
    ltl_auto.
  Qed.

  (** [ltl_enable] (take): with [en k = true] in context, [reg_en _ _ _ (S k)]
      rewrites to the input [sig_in k]. *)
  Lemma t_ltl_enable_take (a0 : t) (en : Rtl.sig bool) (sig_in : Rtl.sig t)
      (k : nat) (Hen : en k = true) :
    reg_en a0 en sig_in (S k) = sig_in k.
  Proof. ltl_enable. reflexivity. Qed.

  (** [ltl_enable] (hold): with [en k = false] in context, [reg_en _ _ _
      (S k)] rewrites to the previous value. *)
  Lemma t_ltl_enable_hold (a0 : t) (en : Rtl.sig bool) (sig_in : Rtl.sig t)
      (k : nat) (Hen : en k = false) :
    reg_en a0 en sig_in (S k) = reg_en a0 en sig_in k.
  Proof. ltl_enable. reflexivity. Qed.

  (** [ltl_sticky]: from [Hk : P (iter step k s)] and [Hkj : k <= j],
      [P (iter step j s)] follows via [sticky_iter] + [Hpres]. *)
  Lemma t_ltl_sticky (k j : nat) (Hkj : k <= j) (Hk : P (iter step k s)) :
    P (iter step j s).
  Proof. ltl_sticky. Qed.

  (** [ltl_first]: a [BEven] hit destructs into the first witness with all
      earlier cycles [false]. *)
  Lemma t_ltl_first (B : nat -> bool) (n : nat)
      (H : BEven n (fun k => B k = true)) :
    exists m, m <= n /\ B m = true /\ (forall j, j < m -> B j = false).
  Proof.
    ltl_first. exists m. split; [exact Hm|]. split; [exact Hpm|]. exact Hfirst.
  Qed.

End LtlTacSelfTest.
