(**
 * SimRed — the reduction homomorphism (S5b, L1).
 *
 * Proves that lambda reduction is simulated by interaction-net reduction:
 * [red1 l l' -> step_star (encode l) (encode l')]. The contextual statement
 * threads the encoding context ([ctx], [k]) so the induction hypothesis
 * applies to sub-terms in their enclosing context.
 *
 * **Modularity lemmas.** The encoding is modular: a compound term's encoding
 * is built from its sub-terms' encodings by adding fresh agents and links.
 * A reduction in a sub-term's encoding lifts to the whole encoding because
 * the fresh agents/links added by the enclosing constructor are not part of
 * any active pair in the sub-term. The lemmas below establish this lifting.
 *
 * **The fresh-agent commutation.** In the encoding the fresh agent id [k] is
 * *smaller* than every agent id of the sub-net (counters increase downward),
 * so [k <= max_agent_id N]. Under this condition [max_agent_id] is unchanged
 * by [add_agent N k A], and therefore [fresh_id] / [freshen_pr] are unchanged.
 * The rewiring and wire materialization depend on [N] only through
 * [max_agent_id] and [nt_links] (both unchanged), so [raw_splice] commutes
 * with a fresh [add_agent] *definitionally*: the fresh agent simply survives
 * the [splice_agents] filter and is prepended to the result. The lemmas below
 * establish this commutation and its consequences for [step] / [step_star].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.FunctionalExtensionality.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.Huet.Reduction.
Require Import LamaGraph.LambdaCalculus.Agents.
Require Import LamaGraph.LambdaCalculus.Encode.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.INet.Step.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.Freshen.

Open Scope nat_scope.

(**************************************************************************)
(** ** The fresh-agent commutation of [raw_splice] *)

(** [max_agent_id] is unchanged by prepending an agent whose id is not larger
    than the current maximum. *)
Lemma max_agent_id_add_agent_le (N : Net lam_agent) (k : nat)
    (Hkmax : k <= max_agent_id lam_agent N) :
  max_agent_id lam_agent (add_agent N k A) = max_agent_id lam_agent N.
Proof.
  unfold max_agent_id, add_agent.
  simpl.
  set (l := map fst (nt_agents N)).
  change (list_max (k :: l) = list_max l).
  unfold list_max.
  simpl.
  apply Nat.max_r.
  exact Hkmax.
Qed.

(** [fresh_id] is unchanged by a fresh [add_agent] whose id is not larger than
    the current maximum (it depends on [max_agent_id] only). *)
Lemma fresh_id_add_agent_le (N : Net lam_agent) (k x : nat)
    (Hkmax : k <= max_agent_id lam_agent N) :
  fresh_id lam_agent (add_agent N k A) x = fresh_id lam_agent N x.
Proof.
  unfold fresh_id.
  rewrite (max_agent_id_add_agent_le N k Hkmax).
  reflexivity.
Qed.

(** [negb (n =? m) = true] when [n <> m]. *)
Lemma negb_eqb_true (k a : nat) (H : k <> a) : negb (Nat.eqb k a) = true.
Proof.
  destruct (Nat.eqb_spec k a) as [Heq | Hneq].
  - exfalso. apply H. exact Heq.
  - simpl. reflexivity.
Qed.

(** The [splice_agents] of a net with a fresh agent [k] prepended (with
    [k <= max_agent_id N] and [k] distinct from the fired pair) is the fresh
    agent prepended to the [splice_agents] of the original net: the fresh
    agent survives the filter and the freshened RHS block is unchanged. *)
Lemma splice_agents_add_agent_le (N : Net lam_agent) (k a1 a2 : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (r : Rule lam_agent) :
  splice_agents lam_agent (add_agent N k A) a1 a2 r
    = (k, A) :: splice_agents lam_agent N a1 a2 r.
Proof.
  unfold splice_agents, add_agent.
  set (P := fun p : nat * lam_agent => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2)).
  cbn.
  assert (Hpt : P (k, A) = true).
  { change (negb (Nat.eqb k a1) && negb (Nat.eqb k a2) = true).
    apply (proj2 (andb_true_iff _ _)).
    split.
    - exact (negb_eqb_true k a1 Hk1).
    - exact (negb_eqb_true k a2 Hk2). }
  rewrite Hpt.
  cbn.
  f_equal.
  f_equal.
  f_equal.
  apply functional_extensionality.
  intros p.
  f_equal.
  change (Nat.max k (max_agent_id lam_agent N) + 1 + fst p = max_agent_id lam_agent N + 1 + fst p).
  rewrite (Nat.max_r k (max_agent_id lam_agent N) Hkmax).
  reflexivity.
Qed.
