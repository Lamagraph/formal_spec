(**
 * TacticsSelfTest — self-tests for the [LamaGraph.Arch.Tactics] custom tactics.
 *
 * Kept in a *separate* module from [Tactics] because a [Tactic Notation]
 * whose body invokes an [ltac2:(…)] quotation is not usable from the same
 * file in which it is defined (a parser-registration quirk), but is fully
 * available to modules that [Require Import] [Tactics] — which is exactly how
 * the hot modules (e.g. [ComputeUnitProto]) consume these
 * tactics. Each lemma below exercises one tactic so the build verifies it
 * works end-to-end.
 *)
Require Import LamaGraph.Arch.Tactics.
Require Import LamaGraph.Arch.Util.

Section SelfTest.

(* reduce_def: unfold a definition in the conclusion and simplify. *)
Definition sq (n : nat) : nat := n * n.
Lemma t_reduce_def : forall n : nat, sq n = n * n.
Proof.
  intros n.
  reduce_def sq.
  reflexivity.
Qed.

(* decide_eqb: assert Nat.eqb n n = true. *)
Lemma t_decide_eqb : forall n : nat, Nat.eqb n n = true.
Proof.
  intros n.
  decide_eqb n n Hn.
  exact Hn.
Qed.

(* pair_proj_eq: from (a, b) = (c, d), derive a = c and b = d. *)
Lemma t_pair_proj_eq_f :
  forall (a b c d : nat), (a, b) = (c, d) -> a = c.
Proof.
  intros a b c d h.
  pair_proj_eq h Hf Hs.
  simpl in Hf.
  exact Hf.
Qed.
Lemma t_pair_proj_eq_s :
  forall (a b c d : nat), (a, b) = (c, d) -> b = d.
Proof.
  intros a b c d h.
  pair_proj_eq h Hf Hs.
  simpl in Hs.
  exact Hs.
Qed.

(* iter_comm: exercise the shared lemma. *)
Variable (n : nat).
Lemma t_iter_comm :
  iter (fun x : nat => x + 1) n ((fun x : nat => x + 1) n)
    = (fun x : nat => x + 1) (iter (fun x : nat => x + 1) n n).
Proof.
  exact (iter_comm _ (fun x : nat => x + 1) n n).
Qed.

(* wc_close: close ONE open conjunct — [assumption], then the preservation
   facts applied one at a time in any order (chained rewrites handled;
   [assumption] re-checked at every step), with an [unfold s1] fallback.
   Together the four lemmas below exercise every branch:
   [t_wc_close] — single goal, one [rewrite] then [assumption] (the goal is
   in [s1] set-binding form; [Hpres] rewrites it to match [HX]).
   [t_wc_close_multi] — multi-goal driver: after [repeat split],
   [all: wc_close s …] closes every conjunct; conjunct 1 is closed by the
   [assumption] branch ([HX] matches exactly) and conjunct 2 by [rewrite
   Hpres] then [assumption] ([HY]).
   [t_wc_close_unfold] — the [unfold s1] fallback: the goal is in [s1]
   set-binding form while [Hpres] is stated with the UNFOLDED LHS, so neither
   [assumption] nor [rewrite Hpres] matches until [s1] is unfolded (verified:
   the lemma fails without the fallback branch).
   [t_wc_close_chain] — CHAINED rewrites: [H1]'s LHS is in the goal but
   [H2]'s LHS only appears AFTER [H1] is applied, so the closer must apply
   the facts in sequence (the chained-rewrite family). *)
Definition f_id (n : nat) : nat := n.
Lemma t_wc_close :
  forall (s X : nat) (Hpres : f_id s = s) (HX : X = s), X = f_id s.
Proof.
  intros s X Hpres HX.
  set (s1 := f_id s).
  wc_close s1 Hpres.
Qed.

Lemma t_wc_close_multi :
  forall (s X Y : nat) (Hpres : f_id (s + 1) = f_id s) (HX : X = f_id s) (HY : Y = f_id s),
    (X = f_id s) /\ (Y = f_id (s + 1)).
Proof.
  intros s X Y Hpres HX HY.
  repeat split.
  all: wc_close s Hpres HX HY.
Qed.

Lemma t_wc_close_unfold :
  forall (s X : nat) (Hpres : (s + s) * 3 = s * 3) (HX : X = s * 3), X = (s + s) * 3.
Proof.
  intros s X Hpres HX.
  set (s1 := s + s).
  change (X = s1 * 3).
  wc_close s1 Hpres.
Qed.

Lemma t_wc_close_chain :
  forall (s X : nat) (H1 : (s + s) * 3 = (s + s) * 2) (H2 : (s + s) * 2 = s * 2) (HX : X = s * 2),
    X = (s + s) * 3.
Proof.
  intros s X H1 H2 HX.
  wc_close s H1 H2.
Qed.

End SelfTest.
