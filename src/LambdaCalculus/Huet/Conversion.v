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
(*                               Conversion.v                               *)
(*                                                                          *)
(*                                Gerard Huet                               *)
(*                                                                          *)
(* Developed in V5.8  January 1993                                          *)
(* Ported    to V5.10 January 1995                                          *)
(****************************************************************************)

Require Import Terms.
Require Import Reduction.
Require Import Confluence.

Inductive conv1 : lambda -> lambda -> Prop :=
  | red1_conv : forall M N : lambda, red1 M N -> conv1 M N
  | exp1_conv : forall M N : lambda, red1 N M -> conv1 M N.

(* Beta conversion *)
Inductive conv : lambda -> lambda -> Prop :=
  | one_step_conv : forall M N : lambda, conv1 M N -> conv M N
  | refl_conv : forall M : lambda, conv M M
  | trans_conv : forall M N P : lambda, conv M N -> conv N P -> conv M P.

Lemma sym_conv : forall M N : lambda, conv M N -> conv N M.
Proof.
intros M N H.
induction H; intros.
induction H; intros; apply one_step_conv.
apply exp1_conv; trivial.
apply red1_conv; trivial.
apply refl_conv.
apply trans_conv with N; trivial.
Qed.

Require Import Confluence.

Theorem Church_Rosser :
 forall M N : lambda, conv M N -> exists P : lambda, red M P /\ red N P.
Proof.
intros M N H.
induction H; intros.
induction H; intros.
exists N; split; [ apply one_step_red; trivial | apply refl_red; trivial ].
exists M; split; [ apply refl_red; trivial | apply one_step_red; trivial ].
exists M; split; apply refl_red; trivial.
destruct IHconv1 as [P1 C1].
destruct IHconv2 as [P2 C2].
destruct C1 as [RM_P1 RN_P1].
destruct C2 as [RN_P2 RP_P2].
pose proof (confluence_beta_reduction N P1 RN_P1 P2 RN_P2) as CQ.
destruct CQ as [Q CQ'].
exists Q.
destruct CQ' as [RP1Q RP2Q].
split.
apply trans_red with P1; trivial.
apply trans_red with P2; trivial.
Qed.
