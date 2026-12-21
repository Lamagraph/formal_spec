(**
 * Freshen — fresh-id minting.
 *
 * Holds the freshening scheme used by splicing: [fresh_id] and [freshen_pr]
 * mint fresh agent ids (and freshened port references) that are disjoint
 * from a given net's agent ids, [port_ref_eqb] decides equality of port
 * references, and the facts [fresh_id_gt_max], [fresh_id_notin_N],
 * [fresh_id_inj], and [freshen_pr_inj] establish their basic properties.
 *
 * This module sits between [NetIso] and [Rewrite] in the
 * {@ docs/design.md} layout: it depends on [Net] and [NetIso] and is depended
 * on by [Rewrite].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import NetIso.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the freshening arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Freshening *)

(** [fresh_id A N a] shifts an id [a] of the RHS above every agent id of [N]:
    the result is strictly greater than [max_agent_id A N], so the freshened
    ids are disjoint from [N]'s agent ids. This is the freshening scheme used
    by [raw_splice]. *)
Definition fresh_id (A : Type) (N : Net A) (a : nat) : nat :=
  max_agent_id A N + 1 + a.

(** [freshen_pr A N pr] freshens the agent component of a port reference,
    leaving the port number unchanged. *)
Definition freshen_pr (A : Type) (N : Net A) (pr : port_ref) : port_ref :=
  (fresh_id A N (fst pr), snd pr).

(** Boolean equality on port references: [true] exactly when the two port
    references are equal (same agent id and same port number). *)
Definition port_ref_eqb (p1 p2 : port_ref) : bool :=
  match p1, p2 with
  | (a1, p), (a2, q) => Nat.eqb a1 a2 && Nat.eqb p q
  end.

(**************************************************************************)
(** ** Freshening facts *)

(** A freshened id is strictly above every agent id of [N]: it is
    [max_agent_id A N + 1 + a]. *)
Lemma fresh_id_gt_max (A : Type) (N : Net A) (a : nat) :
  max_agent_id A N < fresh_id A N a.
Proof.
  unfold fresh_id. lia.
Qed.

(** A freshened id is not an agent id of [N]. *)
Lemma fresh_id_notin_N (A : Type) (N : Net A) (a : nat) :
  ~ In (fresh_id A N a) (map fst (nt_agents N)).
Proof.
  intros H.
  specialize (list_max_upper_bound (map fst (nt_agents N)) (fresh_id A N a) H) as Hle.
  assert (Hgt : max_agent_id A N < fresh_id A N a). { exact (fresh_id_gt_max A N a). }
  change (max_agent_id A N) with (list_max (map fst (nt_agents N))) in Hgt.
  apply (Nat.lt_irrefl (fresh_id A N a)).
  exact (Nat.le_lt_trans (fresh_id A N a) (list_max (map fst (nt_agents N))) (fresh_id A N a) Hle Hgt).
Qed.

(** The freshening shift is injective. *)
Lemma fresh_id_inj (A : Type) (N : Net A) (a b : nat) :
  fresh_id A N a = fresh_id A N b -> a = b.
Proof.
  intros H. unfold fresh_id in H. lia.
Qed.

(** Freshening a port reference is injective. *)
Lemma freshen_pr_inj (A : Type) (N : Net A) (pr1 pr2 : port_ref) :
  freshen_pr A N pr1 = freshen_pr A N pr2 -> pr1 = pr2.
Proof.
  intros H.
  destruct pr1 as [x p]; destruct pr2 as [y q].
  unfold freshen_pr in H.
  injection H as H1 H2.
  subst q.
  apply (fresh_id_inj A N x y) in H1.
  subst y.
  reflexivity.
Qed.
