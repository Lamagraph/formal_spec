(**
 * Examples — concrete round-trip tests from the lambda/IN investigation.
 *
 * This module pins down, as checked computations, the concrete nets and
 * reductions explored while investigating the lambda-calculus / interaction-net
 * correspondence (see {@ tasks/proof_notes/67/two-splice-example.md}). Each
 * example:
 *   1. names a closed de Bruijn term,
 *   2. reduces its encoded net by firing the active pairs (via [raw_splice]),
 *   3. checks the round trip: [decode] of the resulting normal-form net is the
 *      expected beta-normal form, and
 *   4. where two active pairs can fire in either order, checks the two orders
 *      give the same net (a concrete instance of the commutation that
 *      [sc_wl_block] generalizes).
 *
 * These are the "real net examples" the round-trip development is built on:
 * they witness that the (a,d,e) system's reduction faithfully implements beta
 * reduction, including the two-splice (and crossing) cases.
 *)

Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.Encode.
Require Import LamaGraph.LambdaCalculus.Decode.
Require Import LamaGraph.LambdaCalculus.Agents.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.Net.

(**************************************************************************)
(** ** Example 1: [(\x.x) (\x.x)] -> [\x.x] (one beta-redex) *)

(** The identity applied to itself. The encoded net has three [A] agents; the
    active pair is the application (agent 2) and the function abstraction
    (agent 0), fired by [rule_a_a]. *)
Definition t_id_id := App (Abs (Ref 0)) (Abs (Ref 0)).

(** Firing the single active pair eliminates the application and the function
    abstraction, leaving the argument abstraction — the encoding of [\x.x]. *)
Definition nf_id_id :=
  raw_splice lam_agent lam_arity (encode t_id_id) 2 0 rule_a_a.

(** Round trip: decoding the normal-form net gives the beta-normal form. *)
Lemma rt_id_id : decode nf_id_id = Abs (Ref 0).
Proof. vm_compute; reflexivity. Qed.

(**************************************************************************)
(** ** Example 2: [(\x.xx)(\x.x)] -> [\x.x] (two active pairs, wire-free) *)

(** The function [\x.xx] (body uses [x] twice, hence a duplicator) applied to
    the identity. After two steps the net has two *disjoint* active pairs —
    two constructors ([rule_a_a]) and two duplicators ([rule_d_d]) — that can
    fire in either order. *)
Definition t_xx_x := App (Abs (App (Ref 0) (Ref 0))) (Abs (Ref 0)).

(* Step 1: the outer beta-redex (application agent 4, abstraction agent 0). *)
Definition xx_x_1 := raw_splice lam_agent lam_arity (encode t_xx_x) 4 0 rule_a_a.
(* Step 2: the constructor/duplicator pair (agent 3, agent 1). *)
Definition xx_x_2 := raw_splice lam_agent lam_arity xx_x_1 3 1 rule_a_d.

(* The two remaining active pairs, fired in the two possible orders. *)
Definition xx_x_o1 := raw_splice lam_agent lam_arity xx_x_2 4 5 rule_d_d.
Definition xx_x_o1f := raw_splice lam_agent lam_arity xx_x_o1 2 6 rule_a_a.
Definition xx_x_o2 := raw_splice lam_agent lam_arity xx_x_2 2 6 rule_a_a.
Definition xx_x_o2f := raw_splice lam_agent lam_arity xx_x_o2 4 5 rule_d_d.

(** Confluence: the two orders of firing the disjoint active pairs give the
    same net. *)
Lemma xx_x_conf : xx_x_o1f = xx_x_o2f.
Proof. vm_compute; reflexivity. Qed.

(** Round trip: the common normal form decodes to [\x.x]. *)
Lemma rt_xx_x : decode xx_x_o1f = Abs (Ref 0).
Proof. vm_compute; reflexivity. Qed.

(**************************************************************************)
(** ** Example 3: [(\x. x x) ((\y. y) (\z. z))] -> [\z.z] (crossing) *)

(** The function [\x. x x] (body uses [x] twice, hence a duplicator) applied
    to the redex [(\y. y) (\z. z)]. Firing the *outer* redex first connects the
    duplicator's main port to the *inner* redex's result port — the duplicator's
    wire-resolution runs through the inner redex's boundary (a "crossing"
    component). The two redexes still commute. *)
Definition t_cross :=
  App (Abs (App (Ref 0) (Ref 0))) (App (Abs (Ref 0)) (Abs (Ref 0))).

(* The two redexes, fired in the two possible orders. *)
Definition cross_o1_1 := raw_splice lam_agent lam_arity (encode t_cross) 6 0 rule_a_a.
Definition cross_o1_2 := raw_splice lam_agent lam_arity cross_o1_1 5 3 rule_a_a.
Definition cross_o2_1 := raw_splice lam_agent lam_arity (encode t_cross) 5 3 rule_a_a.
Definition cross_o2_2 := raw_splice lam_agent lam_arity cross_o2_1 6 0 rule_a_a.

(** Confluence with the crossing: the two orders give the same net (the
    duplicator connected to the inner redex's result and the inner
    application). *)
Lemma cross_conf : cross_o1_2 = cross_o2_2.
Proof. vm_compute; reflexivity. Qed.

(* Continue reducing the common net to the normal form. *)
Definition cross_3 := raw_splice lam_agent lam_arity cross_o1_2 4 1 rule_a_d.
Definition cross_4 := raw_splice lam_agent lam_arity cross_3 5 6 rule_d_d.
Definition cross_nf := raw_splice lam_agent lam_arity cross_4 2 7 rule_a_a.

(** Round trip: the normal form decodes to [\z.z]. *)
Lemma rt_cross : decode cross_nf = Abs (Ref 0).
Proof. vm_compute; reflexivity. Qed.
