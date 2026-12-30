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

(****************************************************************************)
(*                               Residuals.v                                *)
(*                                                                          *)
(*                                Gerard Huet                               *)
(*                                                                          *)
(* Developed in V5.8  January 1993                                          *)
(* Ported    to V5.10 January 1995                                          *)
(****************************************************************************)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Terms.
Require Import Reduction.
Require Import Redexes.
Require Import Test.
Require Import Substitution.

(*************************************************)
(* Parallel beta reduction with residual tracing *)
(*************************************************)

(* (residuals U V W) means W are residuals of redexes U by step V *)

Inductive residuals : redexes -> redexes -> redexes -> Prop :=
  | Res_Var : forall n : nat, residuals (Var n) (Var n) (Var n)
  | Res_Fun :
      forall U V W : redexes,
      residuals U V W -> residuals (Fun U) (Fun V) (Fun W)
  | Res_Ap :
      forall U1 V1 W1 : redexes,
      residuals U1 V1 W1 ->
      forall U2 V2 W2 : redexes,
      residuals U2 V2 W2 ->
      forall b : bool, residuals (Ap b U1 U2) (Ap false V1 V2) (Ap b W1 W2)
  | Res_redex :
      forall U1 V1 W1 : redexes,
      residuals U1 V1 W1 ->
      forall U2 V2 W2 : redexes,
      residuals U2 V2 W2 ->
      forall b : bool,
      residuals (Ap b (Fun U1) U2) (Ap true (Fun V1) V2) (subst_r W2 W1).


Hint Resolve Res_Var Res_Fun Res_Ap Res_redex.

Lemma residuals_function :
 forall U V W : redexes,
 residuals U V W -> forall (W' : redexes) (R : residuals U V W'), W' = W.
Proof.
(* Remark use of name R necessary for uniform expression of next line *)
induction 1; intros; inversion R; auto.
f_equal; apply IHresiduals; exact H2.
rewrite <- (IHresiduals1 W0 H7); rewrite <- (IHresiduals2 W3 H8); trivial.
rewrite <- (IHresiduals1 W0 H7); rewrite <- (IHresiduals2 W3 H8); trivial.
Qed.

(* Commutation theorem *)

Lemma residuals_lift_rec :
 forall U1 U2 U3 : redexes,
 residuals U1 U2 U3 ->
 forall k n : nat,
 residuals (lift_rec_r U1 n k) (lift_rec_r U2 n k) (lift_rec_r U3 n k).
Proof.
induction 1; simpl in |- *; intros; auto.
rewrite lift_subst; auto.
Qed.

Lemma residuals_lift :
 forall U1 U2 U3 : redexes,
 residuals U1 U2 U3 ->
 forall k : nat, residuals (lift_r k U1) (lift_r k U2) (lift_r k U3).
Proof.
unfold lift_r in |- *; intros; apply residuals_lift_rec; trivial; lia.
Qed.
Hint Resolve residuals_lift.

Lemma residuals_subst_rec :
 forall U1 U2 U3 V1 V2 V3 : redexes,
 residuals U1 U2 U3 ->
 residuals V1 V2 V3 ->
 forall k : nat,
 residuals (subst_rec_r U1 V1 k) (subst_rec_r U2 V2 k) (subst_rec_r U3 V3 k).
Proof.
induction 1; simpl in |- *; auto.
intros R k; unfold insert_Var in |- *; case (compare k n) as [[Hlt | Heq] | Hgt]; auto.
intros R k.
rewrite substitution.
apply Res_redex; [exact (IHresiduals1 R (S k)) | exact (IHresiduals2 R k)].
Qed.
Hint Resolve residuals_subst_rec.

(***************************)
(* The Commutation Theorem *)
(***************************)

Theorem commutation :
 forall U1 U2 U3 V1 V2 V3 : redexes,
 residuals U1 U2 U3 ->
 residuals V1 V2 V3 ->
 residuals (subst_r V1 U1) (subst_r V2 U2) (subst_r V3 U3).
Proof.
unfold subst_r in |- *; auto; lia.
Qed.

Lemma residuals_comp : forall U V W : redexes, residuals U V W -> comp U V.
Proof.
induction 1; simpl in |- *; auto; lia.
Qed.

Lemma preservation1 :
 forall U V UV : redexes,
 residuals U V UV ->
 forall (T : redexes) (UVT : union U V T), residuals T V UV.
Proof.
(* Remark use of name UVT for uniform command below *)
induction 1; induction T; intros; inversion UVT; auto.
rewrite (max_false b); auto.
assert (Hmax : bool_max b true = true) by (induction b; simpl; trivial).
rewrite Hmax.
inversion H3.
apply Res_redex; [apply IHresiduals1; trivial | apply IHresiduals2; trivial].
Qed.

Lemma preservation :
 forall U V W UV : redexes,
 union U V W -> residuals U V UV -> residuals W V UV.
Proof.
intros; apply preservation1 with U; auto; lia.
Qed.

Lemma mutual_residuals_comp :
 forall (W U UW : redexes) (RU : residuals U W UW) 
   (V VW : redexes) (RV : residuals V W VW), comp UW VW.
Proof.
induction W.
intros; inversion_clear RU; inversion_clear RV; trivial.
intros; inversion_clear RU; inversion_clear RV; apply Comp_Fun;
 apply IHW with U0 U1; auto.
induction b.
(* b=true *)
intros; generalize RU IHW1 IHW2; inversion_clear RV.
intro RU1; inversion_clear RU1; intros.
apply subst_preserve_comp.
assert (Hcf : comp (Fun W4) (Fun W0)).
{ apply IHW0 with (Fun U0) (Fun U1); [apply Res_Fun; exact H1 | apply Res_Fun; exact H]. }
inversion_clear Hcf; trivial.
apply IHW3 with U3 U2; [exact H2 | exact H0].
(* b=false *)
intros; inversion_clear RU; inversion_clear RV; apply Comp_Ap.
apply IHW1 with U1 U0; [exact H | exact H1].
apply IHW2 with U2 U3; [exact H0 | exact H2].
Qed.

(* We take residuals only by regular redexes *)

Lemma residuals_regular :
 forall U V W : redexes, residuals U V W -> regular V.
Proof.
induction 1; simpl in |- *; auto.
Qed.

(* Conversely, residuals by compatible regular redexes always exist
   (and are unique by residuals_function lemma above) *)

Lemma residuals_intro :
 forall U V : redexes,
 comp U V -> regular V -> exists W : redexes, residuals U V W.
Proof.
induction 1; simpl in |- *.
exists (Var n); trivial.
intros E.
elim (IHcomp E); intros W0 R.
exists (Fun W0).
apply Res_Fun; exact R.
induction b2.
{ intros E.
  destruct V1 as [| V1' | b' V1a V1b].
  - inversion E.
  - destruct E as [EV1 EV2].
    inversion H.
    destruct (IHcomp1 EV1) as [W1 R1].
    inversion R1.
    rewrite <- H2 in H5.
    injection H5 as HU0U.
    rewrite HU0U in H6.
    destruct (IHcomp2 EV2) as [W2 R2].
    exists (subst_r W2 W).
    apply Res_redex; [exact H6 | exact R2].
  - inversion E. }
intros [EV1 EV2].
destruct (IHcomp1 EV1) as [W1 R1].
destruct (IHcomp2 EV2) as [W2 R2].
exists (Ap b1 W1 W2).
apply Res_Ap; [exact R1 | exact R2].
Qed.

(* Residuals preserve regularity *)

Lemma residuals_preserve_regular :
 forall U V W : redexes, residuals U V W -> regular U -> regular W.
Proof.
induction 1; simpl in |- *; auto.
- induction b.
  { intros E.
    destruct U1 as [| U1' | b' U1a U1b].
    + inversion E.
    + destruct E as [EU1 EU2].
      inversion H.
      split.
      * rewrite H4. apply IHresiduals1; exact EU1.
      * apply IHresiduals2; exact EU2.
    + inversion E. }
  { intros [EU1 EU2].
    split.
    + apply IHresiduals1; exact EU1.
    + apply IHresiduals2; exact EU2. }
- induction b.
  { intros [EU1 EU2].
    apply subst_preserve_regular.
    + apply IHresiduals2; exact EU2.
    + apply IHresiduals1; exact EU1. }
  { intros [EU1 EU2].
    apply subst_preserve_regular.
    + apply IHresiduals2; exact EU2.
    + apply IHresiduals1; exact EU1. }
Qed.
