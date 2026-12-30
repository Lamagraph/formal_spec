(**
 * Lambda — vendored Huet untyped lambda calculus (de Bruijn indices).
 *
 * This theory vendors Gérard Huet's formalization of the untyped lambda
 * calculus from the Rocq archive ([rocq-archive/lambda]), adapted to build
 * under Rocq 9.3. It is the **untyped tier** of the specification: a
 * self-contained development of the syntax, reduction, and meta-theory
 * (confluence / Church–Rosser) of the lambda calculus, independent of the
 * interaction-net model.
 *
 * **Source and license.** Original by Gérard Huet (INRIA / ENS-CNRS),
 * developed in Coq V5.8 (1993) and ported to V5.10 (1995). Distributed under
 * the GNU Lesser General Public License, version 2.1 or later — see the
 * per-file license banners.
 *
 * **Source of truth.** As with the rest of this repository, the [.v] sources
 * *are* the specification: the rendered (rocqdoc) code is self-contained, and
 * no external document carries specification content.
 *
 * **API.** The public items live in the sub-modules, referenced by qualified
 * name:
 * - [LamaGraph.LambdaCalculus.Huet.Terms] — [lambda] (de Bruijn terms),
 *   [lift], [subst].
 * - [LamaGraph.LambdaCalculus.Huet.Reduction] — [red1] / [red] (beta
 *   reduction, one step / reflexive-transitive) and [par_red1] / [par_red]
 *   (parallel reduction).
 * - [LamaGraph.LambdaCalculus.Huet.Confluence] — [confluence_beta_reduction],
 *   the Church–Rosser property for beta reduction.
 * - [LamaGraph.LambdaCalculus.Huet.Conversion] — [conv] (beta conversion),
 *   [sym_conv], [Church_Rosser].
 *
 * This module ([LamaGraph.LambdaCalculus.Huet.Lambda]) imports the whole
 * development and re-exports it as a single unit.
 *)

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
(*                                 Lambda.v                                 *)
(*                                                                          *)
(*                                Gerard Huet                               *)
(*                                                                          *)
(* Developed in V5.8  January 1993                                          *)
(* Ported    to V5.10 January 1995                                          *)
(****************************************************************************)

Require Import Terms.
Require Import Reduction.
Require Import Redexes.
Require Import Residuals.
Require Import Cube.
Require Import Simulation.
Require Import Confluence.
Require Import Conversion.
