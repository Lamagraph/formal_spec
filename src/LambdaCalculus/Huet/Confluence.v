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
(*                               Confluence.v                               *)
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
Require Import Marks.
Require Import Substitution.
Require Import Residuals.
Require Import Simulation.
Require Import Cube.

(* Confluence *)

Definition confluence (A : Set) (R : A -> A -> Prop) :=
  forall x y : A,
  R x y -> forall z : A, R x z -> exists u : A, R y u /\ R z u.


Lemma lemma1 : confluence lambda par_red -> confluence lambda red.
Proof.
unfold confluence in |- *; intros.
cut (exists u : lambda, par_red y u /\ par_red z u).
intros E; destruct E as [u C]; exists u; destruct C as [Cy Cz];
 split; apply par_red_red; assumption.
apply H with x; apply red_par_red; assumption.
Qed.


(* Strip lemmas *)

Definition strip :=
  forall x y : lambda,
  par_red x y ->
  forall z : lambda,
  par_red1 x z -> exists u : lambda, par_red1 y u /\ par_red z u.

Lemma strip_lemma_r : confluence lambda par_red1 -> strip.
Proof.
unfold strip in |- *; induction 2 as [H0a | M N P H0a H0b IH1 IH2]; intros.
- unfold confluence in H.
  assert (E : exists u, par_red1 N u /\ par_red1 z u).
  apply (H H0a). assumption. assumption.
  destruct E as [u C]. destruct C as [CN Cz].
  exists u. split.
  + exact CN.
  + apply one_step_par_red; exact Cz.
- destruct (H0b z H0) as [u C]. destruct C as [CN Cz].
  destruct (IH2 u CN) as [w D]. destruct D as [DP Du].
  exists w. split.
  + exact DP.
  + apply trans_par_red with u; assumption.
Qed.

Lemma strip_lemma_l : strip -> confluence lambda par_red.
Proof.
unfold confluence in |- *; induction 2 as [H0a | M N P H0a H0b IH1 IH2]; intros.
- destruct (H H0a z H1 N H0) as [u C]. destruct C as [Cz Cy].
  exists u. split.
  exact Cy.
  apply one_step_par_red; exact Cz.
- destruct (H0b z H0) as [u C]. destruct C as [CN Cz].
  destruct (IH2 u CN) as [w D]. destruct D as [DP Du].
  exists w. split.
  exact DP.
  apply trans_par_red with u; assumption.
Qed.

Lemma lemma2 : confluence lambda par_red1 -> confluence lambda par_red.
Proof.
intro C; unfold confluence in |- *; intros.
apply (strip_lemma_l (strip_lemma_r C) x); trivial.
Qed.

(***************************************)
(* Parallel moves lemma and confluence *)
(***************************************)

Lemma parallel_moves : confluence lambda par_red1.
Proof.
red in |- *; intros M N R1 P R2.
elim (simulation M N); trivial.
elim (simulation M P); trivial.
intros V RV U RU.  
elim (paving U V (mark M) (mark N) (mark P)); trivial.
intros UV C1; elim C1.
intros VU C2; elim C2.
intros UVW C3; elim C3; intros P1 P2.
exists (unmark UVW); split.
rewrite (inverse N).
apply Simulation.completeness with VU; trivial.
rewrite (inverse P).
apply Simulation.completeness with UV; trivial.
Qed.

Lemma confluence_parallel_reduction : confluence lambda par_red.
Proof.
apply lemma2; exact parallel_moves.
Qed.

Theorem confluence_beta_reduction : confluence lambda red.
Proof.
apply lemma1; exact confluence_parallel_reduction.
Qed.