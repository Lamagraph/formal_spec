(**
 * INetTactics — shared proof tactics for the [INet] layer.
 *
 * One tactic so far, discharging the boilerplate that recurs
 * throughout the development: case-splitting on a [Nat.eqb] test and
 * converting the boolean equation into the corresponding equality /
 * inequality. This module holds no definitions or lemmas.
 *)

Require Import Stdlib.Arith.PeanoNat.

(** [eqb_cases x y H] destructs [Nat.eqb x y] as [H], converting the
    boolean equation into a Prop fact in each branch: [x = y] when the
    test is [true], [x <> y] when it is [false]. Use it when the proof
    needs the equality/inequality (e.g. to [rewrite] or [subst]);
    keep a plain [destruct (Nat.eqb x y) eqn:H] when the proof needs
    the boolean equation itself (e.g. to [rewrite H]). *)
Ltac eqb_cases x y H :=
  destruct (Nat.eqb x y) eqn:H;
  [ apply (Nat.eqb_eq x y) in H | apply (Nat.eqb_neq x y) in H ].
