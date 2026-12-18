(***
  Shared lemmas for the Arch layer.

  Home for the recurring *mechanical* proof facts in [MakeComputeUnit]
  (task #68, partially applied via #71). Stdlib + [LamaGraph.Arch.Util] only;
  layering-correct (required BY [MakeComputeUnit], never the reverse).

  NOTE: the planned Ltac2 custom tactics ([reduce_def] / [decide_eqb] /
  [pair_proj_eq] / [pq_unfold]) are deferred — the [Ltac2] library is not
  wired into the dune build (the [rocq.theory] stanza has no [depends] field,
  and the legacy [Tactic] keyword is removed in Rocq 9.3). Wiring [Ltac2]
  into dune is a separate follow-up; this module ships the shared [iter_comm]
  lemma now (it was re-proved inline >=3 times in [MakeComputeUnit]).
***)
Require Import LamaGraph.Arch.Util.

(* ------------------------------------------------------------------ *)
(* The shared iter_comm lemma (was re-proved inline >=3 times).       *)
(* ------------------------------------------------------------------ *)
Lemma iter_comm {A : Type} (g : A -> A) (k : nat) (a : A) :
  iter g k (g a) = g (iter g k a).
Proof.
  revert a. induction k; intros a; cbn; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Self-test: exercise iter_comm so the build verifies it works.      *)
(* ------------------------------------------------------------------ *)
Section SelfTest.
Variable (n : nat).
Lemma t_iter_comm :
  iter (fun x : nat => x + 1) n ((fun x : nat => x + 1) n)
    = (fun x : nat => x + 1) (iter (fun x : nat => x + 1) n n).
Proof.
  exact (iter_comm (fun x : nat => x + 1) n n).
Qed.
End SelfTest.
