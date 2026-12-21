(**
  Self-tests for the [LamaGraph.Arch.Tactics] custom tactics.

  Kept in a *separate* module from [Tactics] because a [Tactic Notation]
  whose body invokes an [ltac2:(…)] quotation is not usable from the same
  file in which it is defined (a parser-registration quirk), but is fully
  available to modules that [Require Import] [Tactics] — which is exactly how
  the hot modules ([Memory], [ComputeUnitProto], [Channel]) consume these
  tactics. Each lemma below exercises one tactic so the build verifies it
  works end-to-end.
***)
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
  exact (iter_comm (fun x : nat => x + 1) n n).
Qed.

End SelfTest.
