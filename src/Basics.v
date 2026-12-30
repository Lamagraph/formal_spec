(**
 * Basics — root module of the LamaGraph formal specification.
 *
 * Holds shared imports, notations, and foundational lemmas that every other
 * theory imports. Keep this dependency-light: it sits at the bottom of the
 * module DAG, so it must not depend on {@ INet} or {@ Arch}.
 *
 * See {@ docs/design.md} for the target module layout.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Classical.

(**
 * Sanity check: the toolchain type-checks and verifies proofs.
 *
 * A proof that compiles under [rocq] is, in this project, the unit of
 * verification — there is no separate "test run" for a theorem.
 *)
Example sanity_check : 1 + 1 = 2.
Proof.
  reflexivity.
Qed.

(** [let_pair_eq X U]: a [let]-binding that destructures a pair
    ([let (a, b) := X in U a b]) is equal to applying [U] to the pair's
    components ([U (fst X) (snd X)]). This lets a proof "see through" a
    pair-[let] whose right-hand side is opaque (and so cannot be [cbn]-reduced):
    a projection of the [let]-bound record is equal to the same projection of
    the [let]-free record, which does reduce. (A plain [let x := X in U x]
    beta-reduces directly; a pair-[let] does not, because its reduction is
    blocked by the match on the opaque pair.) *)
Lemma let_pair_eq {A B C : Type} (X : A * B) (U : A -> B -> C) :
  (let (a, b) := X in U a b) = U (fst X) (snd X).
Proof.
  destruct X as [a b].
  simpl.
  reflexivity.
Qed.
