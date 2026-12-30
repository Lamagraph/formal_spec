(* This program is free software; you can redistribute it and/or      *)
(* modify it under the terms of the GNU Lesser General Public License *)
(* as published by the Free Software Foundation; either version 2.1   *)
(* of the License, or (at your option) any later version.             *)
(*                                                                    *)
(* This program is distributed in the hope that it will be useful,    *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of     *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the      *)
(* GNU General Public License for more details.                       *)
(*                                                                    *)
(* You should have received a copy of the GNU Lesser General Public   *)
(* License along with this program; if not, write to the Free         *)
(* Software Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA *)
(* 02110-1301 USA                                                     *)


(* Contribution to the Coq Library   V6.3 (July 1999)                    *)

(****************************************************************************)
(*                 The Calculus of Inductive Constructions                  *)
(*                                                                          *)
(*                                Projet Coq                                *)
(*                                                                          *)
(*                     INRIA                        ENS-CNRS                *)
(*              Rocquencourt                        Lyon                    *)
(*                                                                          *)
(*                                Coq V5.10                                 *)
(*                              Nov 25th 1994                               *)
(*                                                                          *)
(****************************************************************************)
(*                                  Test.v                                  *)
(****************************************************************************)

(* Arithmetic tests *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.

(* Pattern-matching lemmas for comparing 2 naturals 
   Similar to lemmas in Compare_dec *)

(*
 * Decision procedures for comparing two naturals.
 *
 * NOTE (Rocq 9.3 adaptation): the original used nested sumbools
 * ({n < m} + {n = m} + {n > m}). In modern Rocq, sumbool lives in Set, so
 * nested sumbools are ill-typed (the inner sumbool is in Set, not Prop).
 * We therefore use sum (in Type) with its inl/inr constructors, which nests
 * freely. The observable behaviour (the three-way comparison) is unchanged.
 *)

Definition test : forall n m : nat, sum (n <= m) (n > m).
Proof.
intros n m; destruct (Nat.leb n m) eqn:H.
- apply inl; apply (proj1 (Nat.leb_le n m)); exact H.
- apply inr; apply (proj1 (Nat.leb_gt n m)); exact H.
Defined.
(* Transparent test. *)

Definition le_lt : forall n m : nat, n <= m -> sum (n < m) (n = m).
Proof.
intros n m H; destruct (Nat.eq_dec n m) as [e | n0].
- apply inr; exact e.
- apply inl; apply (proj2 (Nat.lt_nge n m)); intros Hmn;
  apply n0; lia.
Defined.
(* Transparent le_lt. *)

Definition compare : forall n m : nat, sum (sum (n < m) (n = m)) (n > m).
Proof.
intros n m; destruct (test n m) as [l | g].
- apply inl; apply le_lt; exact l.
- apply inr; exact g.
Defined.

(* Transparent compare. *)


