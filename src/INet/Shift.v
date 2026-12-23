(**
 * Shift — the block-wise renaming machinery for disjoint-pair commutation.
 *
 * This module holds the top-level (pre-Section) definitions and lemmas that
 * underpin the [step_commuting] witness developed in [Commutation]: the signed
 * translation [shift], the witnessing renaming [comm_map], and the two fresh-id
 * facts they rely on. It is the first of the split [Commutation] modules
 * (task #91, S8b); [Commutation] now [Require]s and [Export]s it.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Disjoint-pair commutation *)

(** [shift a b x] is the signed translation [x + (a - b)] computed in [nat]:
    it adds [a - b] when [a >= b] and subtracts [b - a] otherwise. The two
    double-splices in [step_commuting] freshen the same RHS relative to
    different base maxima, so the corresponding agents differ by a possibly
    negative shift; [shift] makes that translation total. *)
Definition shift (a b x : nat) : nat :=
  if Nat.leb b a then x + (a - b) else x - (b - a).

(** The renaming witnessing [step_commuting]. With
    [M = max_agent_id N], [M1 = max_agent_id (raw_splice N a b r1)],
    [M2 = max_agent_id (raw_splice N c d r2)] (the maxima range over the agent
    ids, so the identity block covers every agent id of the relevant net), the
    agents of
    [raw_splice (raw_splice N a b r1) c d r2] split into three id-disjoint
    blocks: the common agents of [N] (ids [<= min M M1]), the freshened
    [r1]-RHS agents (ids in [(min M M1, M1]], present only when [M1 > M]),
    and the freshened [r2]-RHS agents (ids [> M1]). The map is the identity
    on the common block, shifts the [r1]-RHS block by [M2 - M] (landing it on
    the [r1]-RHS block of the other order), and shifts the [r2]-RHS block by
    [M - M1] (landing it on the [r2]-RHS block of the other order). *)
Definition comm_map (M M1 M2 : nat) (x : nat) : nat :=
  if Nat.leb x (Nat.min M M1) then x
  else if Nat.leb x M1 then shift M2 M x
  else shift M M1 x.

(** A freshened id of [N] is strictly greater than every agent id of [N]
    (each agent id is [<= max_agent_id A N < fresh_id A N x]). *)
Lemma fresh_id_above_all (A : Type) (N : Net A) (x y : nat) :
  has_agent A N y -> fresh_id A N x > y.
Proof.
  intros Hy.
  specialize (agent_id_le_max_agent_id A N y Hy) as Hle.
  unfold fresh_id.
  lia.
Qed.

(** Filtering the freshened RHS agents of [r] (relative to [N]) by "id not in
    {[c, d]}" keeps them all: every freshened id is above every agent id of
    [N], in particular above [c] and [d]. *)
Lemma splice_keep_keeps_fresh (A : Type) (N : Net A) (c d : nat) (r : Rule A)
      (Hc : has_agent A N c) (Hd : has_agent A N d) :
  filter (fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d))
      (map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)))
  = map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)).
Proof.
  set (P := fun p : nat * A => negb (Nat.eqb (fst p) c) && negb (Nat.eqb (fst p) d)).
  set (L := map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r))).
  assert (Hext : filter P L = filter (fun _ : nat * A => true) L).
  { apply (filter_ext_in P (fun _ : nat * A => true) L).
    intros p Hp.
    apply (proj1 (in_map_iff (fun q : nat * A => (fresh_id A N (fst q), snd q))
           (nt_agents (ru_rhs r)) p)) in Hp.
    destruct Hp as [q [Hpq Hq]].
    subst p.
    change (negb (Nat.eqb (fresh_id A N (fst q)) c) && negb (Nat.eqb (fresh_id A N (fst q)) d) = true).
    apply (proj2 (andb_true_iff _ _)); split.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb (fresh_id A N (fst q)) c) eqn:Hb.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N (fst q)) c)) in Hb.
        assert (Hgt : fresh_id A N (fst q) > c).
        { exact (fresh_id_above_all A N (fst q) c Hc). }
        rewrite <- Hb in Hgt. lia.
      + reflexivity.
    - apply (proj2 (negb_true_iff _)).
      destruct (Nat.eqb (fresh_id A N (fst q)) d) eqn:Hb.
      + exfalso.
        apply (proj1 (Nat.eqb_eq (fresh_id A N (fst q)) d)) in Hb.
        assert (Hgt : fresh_id A N (fst q) > d).
        { exact (fresh_id_above_all A N (fst q) d Hd). }
        rewrite <- Hb in Hgt. lia.
      + reflexivity. }
  rewrite Hext.
  apply filter_true.
Qed.
