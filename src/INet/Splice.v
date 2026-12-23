(**
 * Splice — the splice property sections.
 *
 * The core definitions of the splice machinery have been split out into four
 * focused modules, which this module [Require]s and re-[Export]s: [Boundary]
 * (connection/boundary lookup), [WireResolve] (wire-endpoint resolution and
 * link canonicalization/dedup), [Rewire] (endpoint rewiring) and [RawSplice]
 * (the [raw_splice] construction). The lookup / validity / injectivity
 * property sections have likewise been split out into three focused modules,
 * also [Require]d and re-[Export]ed here: [SpliceLookup] (lookup-on-a-
 * concatenation, agent-label, main-port and rewire-characterization facts),
 * [RewireValid] (connection-lookup, hand-off-port-uniqueness and
 * rewire-validity facts) and [RewireInj] (distinct-links and
 * rewire-injectivity facts). The wire-property / separation / resolve-walk
 * property sections have likewise been split out into three focused modules,
 * also [Require]d and re-[Export]ed here: [WireResolveProps] (wire-component
 * facts and reverse-resolution-chain lemmas), [WireSeparation] (wire-link
 * endpoint-separation lemmas and counting helpers) and [ResolveWalk] (the
 * [t_chain]/[t_nodup]/[t_step]/[t_last] resolution-walk machinery).
 *
 * This module holds the remaining property section built on them: the
 * orientation-symmetry / half-swap invariance.
 *
 * This module sits between [Freshen] and [Rewrite] in the
 * {@ docs/design.md} layout: it depends on [Net], [NetIso], [Freshen],
 * [Agent], the four core splice modules and the six property-section modules
 * and is depended on by [Rewrite].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Lists.Finite.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import NetIso.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import WireResolve.
Require Import Rewire.
Require Import RawSplice.
Require Import SpliceLookup.
Require Import RewireValid.
Require Import RewireInj.
Require Import WireResolveProps.
Require Import WireSeparation.
Require Import ResolveWalk.

(* Re-export the core splice modules and the property-section modules so that
   modules that [Require Import Splice] (e.g. [SpliceProps], [Step],
   [Commutation], [Rewrite], [ListNet]) can use their definitions unqualified:
   [Require Import] does not transitively expose a module's imports, so the
   explicit [Export] is needed. *)
Export Boundary.
Export WireResolve.
Export Rewire.
Export RawSplice.
Export SpliceLookup.
Export RewireValid.
Export RewireInj.
Export WireResolveProps.
Export WireSeparation.
Export ResolveWalk.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   freshening arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Orientation-symmetry (half-swap) lemmas *)

(* These lemmas support [orientation_symmetric_swap] (ListNet.v): under a
   half-swap-symmetric interface ([Agent.conn_half_sym]), splicing a rule at
   ([a],[b]) and at ([b],[a]) yields isomorphic nets. The core fact is that the
   boundary position of a port in one order is the half-swap of its position in
   the other order. *)

(** The core half-swap fact: the boundary port at position [half_swap K i] in
    the ([a2],[a1]) order is the same physical port as the one at position [i]
    in the ([a1],[a2]) order. Holds for [i] in the boundary range [0 .. 2*K-1]. *)
Lemma bound_port_of_pos_half_swap (K a1 a2 : nat) (i : nat) (Hi : i < 2 * K) :
  bound_port_of_pos K K a2 a1 (half_swap K i) = bound_port_of_pos K K a1 a2 i.
Proof.
  destruct (Nat.ltb i K) eqn:Hlt.
  - (* i < K: half_swap K i = K + i; both sides = (a1, i + 1). *)
    unfold half_swap, bound_port_of_pos.
    rewrite Hlt. simpl.
    destruct (K + i <? K) eqn:Hb.
    + exfalso. apply (Nat.ltb_lt (K + i) K) in Hb. lia.
    + f_equal. rewrite Nat.add_simpl_l. reflexivity.
  - (* i >= K: half_swap K i = i - K; both sides = (a2, i - K + 1). *)
    unfold half_swap, bound_port_of_pos.
    rewrite Hlt. simpl.
    destruct (i - K <? K) eqn:Hb.
    + simpl. reflexivity.
    + exfalso. rewrite (Nat.ltb_ge (i - K) K) in Hb. lia.
Qed.

(**************************************************************************)
(** ** Half-swap invariance of the splice (the orientation-symmetry crux) *)

(** Swapping the orientation of a rule whose two LHS agents share arity [K]
    exchanges the two halves of the boundary: position [i] goes to
    [half_swap K i]. The lemmas below show that, under [conn_half_sym] (the
    interface is unchanged up to permutation when reindexed by the half-swap),
    the splice's rewiring and wire materialization are invariant under this
    exchange — which is what makes [splice_links a b r] and [splice_links b a r]
    permutations of each other. *)

(** [half_swap] is an involution on the boundary range [0 .. 2*K-1]. *)
Lemma half_swap_involution (K i : nat) (Hi : i < 2 * K) :
  half_swap K (half_swap K i) = i.
Proof.
  unfold half_swap.
  destruct (Nat.ltb i K) eqn:Hlt.
  - (* i < K: half_swap K i = K + i; then (K + i) - K = i. *)
    destruct (K + i <? K) eqn:Hb.
    + exfalso. apply (Nat.ltb_lt (K + i) K) in Hb. lia.
    + exact (Nat.add_simpl_l K i).
  - (* i >= K: half_swap K i = i - K; then K + (i - K) = i. *)
    destruct (i - K <? K) eqn:Hb.
    + assert (Hle : K <= i). { exact (proj1 (Nat.ltb_ge i K) Hlt). } lia.
    + exfalso. rewrite (Nat.ltb_ge (i - K) K) in Hb. lia.
Qed.

(** Reindexing a connection by the half-swap carries its [EpBound i] endpoint to
    [EpBound (half_swap K i)]: containment of [i] implies containment of
    [half_swap K i]. *)
Lemma sigma_conn_maps_bound (A : Type) (K : nat) (c : connection A) (i : nat) :
  conn_contains_bound A c i = true ->
  conn_contains_bound A (sigma_conn A K c) (half_swap K i) = true.
Proof.
  intro Hcont.
  unfold sigma_conn, sigma_endpoint, conn_contains_bound.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hcont; try discriminate Hcont.
  - (* (EpBound n, EpBound n0): the matching endpoint is carried to half_swap K i. *)
    destruct (n =? i) eqn:Hn; destruct (n0 =? i) eqn:Hn0; simpl in Hcont; try discriminate Hcont.
    + apply (Nat.eqb_eq n i) in Hn. subst n.
      assert (Ht : half_swap K i =? half_swap K i = true).
      { apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity. }
      rewrite Ht. simpl. reflexivity.
    + apply (Nat.eqb_eq n i) in Hn. subst n.
      assert (Ht : half_swap K i =? half_swap K i = true).
      { apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity. }
      rewrite Ht. simpl. reflexivity.
    + apply (Nat.eqb_eq n0 i) in Hn0. subst n0.
      assert (Ht : half_swap K i =? half_swap K i = true).
      { apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity. }
      rewrite Ht. destruct (half_swap K n =? half_swap K i); simpl; reflexivity.
  - (* (EpBound n, EpAgent p) *)
    apply (Nat.eqb_eq n i) in Hcont. subst n.
    apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity.
  - (* (EpAgent p, EpBound n) *)
    apply (Nat.eqb_eq n i) in Hcont. subst n.
    apply (proj2 (Nat.eqb_eq (half_swap K i) (half_swap K i))). reflexivity.
Qed.

(** Canonical form preserves which boundary positions a connection occupies. *)
Lemma canon_conn_preserves_bound (A : Type) (c : connection A) (j : nat) :
  conn_contains_bound A (canon_conn A c) j = true ->
  conn_contains_bound A c j = true.
Proof.
  intro Hj.
  unfold canon_conn, conn_contains_bound.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hj; try discriminate Hj.
  - (* (EpBound n, EpBound n0): a wire; canonical form only reorders the two. *)
    destruct (n <=? n0) eqn:Hleb; simpl in Hj;
    destruct (n =? j) eqn:Hn; destruct (n0 =? j) eqn:Hn0; simpl in Hj;
    try discriminate Hj; simpl; reflexivity.
  - (* (EpBound n, EpAgent p): unchanged by canon. *)
    exact Hj.
  - (* (EpAgent p, EpBound n): rewritten EpBound-first; same position. *)
    exact Hj.
Qed.

(** Canonical form preserves the hand-off port. *)
Lemma canon_conn_handoff (A : Type) (c : connection A) :
  handoff_port A (canon_conn A c) = handoff_port A c.
Proof.
  unfold canon_conn, handoff_port.
  destruct c as [e1 e2]; destruct e1 as [i|p1]; destruct e2 as [j|p2]; simpl.
  - (* (EpBound i, EpBound j): a wire, no hand-off port in either order. *)
    destruct (Nat.leb i j); simpl; reflexivity.
  - (* (EpBound i, EpAgent p2): unchanged by canon. *)
    reflexivity.
  - (* (EpAgent p1, EpBound j): rewritten EpBound-first; same port. *)
    reflexivity.
  - (* (EpAgent p1, EpAgent p2): unchanged. *)
    reflexivity.
Qed.

(** Reindexing by the half-swap preserves the hand-off port (port numbers are
    untouched). *)
Lemma sigma_conn_handoff (A : Type) (K : nat) (c : connection A) :
  handoff_port A (sigma_conn A K c) = handoff_port A c.
Proof.
  unfold sigma_conn, sigma_endpoint, handoff_port.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl; reflexivity.
Qed.

(** Converse of [canon_conn_preserves_bound]: canonical form also reflects the
    boundary positions a connection occupies (it only reorders endpoints). *)
Lemma canon_conn_reflects_bound (A : Type) (c : connection A) (j : nat) :
  conn_contains_bound A c j = true ->
  conn_contains_bound A (canon_conn A c) j = true.
Proof.
  intro Hj.
  unfold canon_conn, conn_contains_bound.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hj; try discriminate Hj.
  - (* (EpBound n, EpBound n0): a wire; canonical form only reorders the two. *)
    destruct (n <=? n0) eqn:Hleb; simpl;
    [ exact Hj
    | destruct (n =? j); destruct (n0 =? j); simpl in Hj;
      try discriminate Hj; simpl; reflexivity ].
  - (* (EpBound n, EpAgent p): unchanged by canon. *)
    exact Hj.
  - (* (EpAgent p, EpBound n): rewritten EpBound-first; same position. *)
    exact Hj.
Qed.

(** The half-swap maps the boundary range [0 .. 2*K-1] to itself. *)
Lemma half_swap_range (K i : nat) (Hi : i < 2 * K) : half_swap K i < 2 * K.
Proof.
  unfold half_swap.
  destruct (Nat.ltb i K) eqn:Hlt.
  - apply (Nat.ltb_lt i K) in Hlt. lia.
  - assert (Hle : K <= i). { exact (proj1 (Nat.ltb_ge i K) Hlt). } lia.
Qed.

(** The crux bridge: under a half-swap-symmetric, valid, label-symmetric
    interface, redirecting an endpoint from boundary position [i] gives the same
    result as redirecting it from [half_swap K i] (the position the same physical
    port occupies in the swapped orientation). This is what makes the splice's
    rewiring invariant under the orientation swap. *)
Lemma rewire_at_bound_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (i : nat) (Hi : i < 2 * Ar (fst (ru_lhs r)))
      (e : port_ref) :
  rewire_at_bound A Ar N r i e
    = rewire_at_bound A Ar N r (half_swap (Ar (fst (ru_lhs r))) i) e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  (* Both [i] and [half_swap K i] are in the boundary range, so the lookups succeed. *)
  assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { rewrite Haa. unfold K. lia. }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hrange)
    as [ci [Hci Hcini]].
  assert (Heq : 2 * K = Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { rewrite Haa. lia. }
  assert (Hrange2 : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
  { rewrite <- Heq. exact (half_swap_range K i Hi). }
  destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hrange2)
    as [cj [Hcj Hcjn]].
  (* [ci] carries [EpBound i]; reindexing carries it to [EpBound (half_swap K i)]. *)
  assert (Hcii : conn_contains_bound A ci i = true).
  { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
  assert (Hsig : conn_contains_bound A (sigma_conn A K ci) (half_swap K i) = true).
  { exact (sigma_conn_maps_bound A K ci i Hcii). }
  (* [canon (sigma ci)] is in the LHS multiset; by [conn_half_sym] it is in the RHS. *)
  set (F := fun c : connection A => canon_conn A (sigma_conn A K c)).
  assert (HinL : In (F ci) (map F (ru_conn r))).
  { exact (In_map F (ru_conn r) ci Hcini). }
  assert (HinR : In (F ci) (map (canon_conn A) (ru_conn r))).
  { exact (Permutation_in (F ci) Hsym HinL). }
  destruct (In_map_inv (canon_conn A) (ru_conn r) (F ci) HinR) as [cj' [Hcj'n Hcj'e]].
  (* [canon (sigma ci)] carries [EpBound (half_swap K i)], so does [canon cj'] = [canon (sigma ci)]. *)
  assert (Hcanon : conn_contains_bound A (canon_conn A (sigma_conn A K ci)) (half_swap K i) = true).
  { exact (canon_conn_reflects_bound A (sigma_conn A K ci) (half_swap K i) Hsig). }
  unfold F in Hcj'e. rewrite <- Hcj'e in Hcanon.
  assert (Hcj'b : conn_contains_bound A cj' (half_swap K i) = true).
  { exact (canon_conn_preserves_bound A cj' (half_swap K i) Hcanon). }
  (* [cj'] and [cj] both carry [EpBound (half_swap K i)]; under [conn_valid] they coincide. *)
  assert (Hseg1 : In (half_swap K i) (bound_seg A cj')).
  { exact (conn_contains_bound_In_seg A cj' (half_swap K i) Hcj'b). }
  assert (Hcjb : conn_contains_bound A cj (half_swap K i) = true).
  { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
  assert (Hseg2 : In (half_swap K i) (bound_seg A cj)).
  { exact (conn_contains_bound_In_seg A cj (half_swap K i) Hcjb). }
  assert (Hcj'eq : cj' = cj).
  { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
           cj' cj Hcj'n Hcjn (half_swap K i) Hseg1 Hseg2). }
  subst cj'.
  (* The hand-off port is invariant along the chain ci -> sigma ci -> canon (sigma ci) = canon cj. *)
  assert (Hhp : handoff_port A ci = handoff_port A cj).
  { rewrite <- (sigma_conn_handoff A K ci), <- (canon_conn_handoff A (sigma_conn A K ci)),
            <- Hcj'e, (canon_conn_handoff A cj). reflexivity. }
  unfold rewire_at_bound. rewrite Hci, Hcj. rewrite Hhp. reflexivity.
Qed.

(** Pointwise form of the bridge: under a label-symmetric, valid, half-swap-
    symmetric interface, rewiring an endpoint is invariant under swapping the
    orientation ([a1,a2] -> [a2,a1]). Trivial when [a1 = a2]; otherwise each
    boundary port of [a1] (resp. [a2]) sits at the half-swap of its position in
    the other order, so the bridge applies. *)
Lemma rewire_endpoint_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  rewire_endpoint A Ar N a1 a2 r e = rewire_endpoint A Ar N a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    destruct e as [x p].
    destruct (Nat.eqb x a1) eqn:Hx1.
    + (* x = a1 *)
      apply (Nat.eqb_eq x a1) in Hx1. subst x.
      destruct (Nat.leb 1 p) eqn:Hlo; destruct (Nat.leb p K) eqn:Hhi.
      * (* 1 <= p <= K: in range; the bridge applies. *)
        rewrite (rewire_endpoint_a1 A Ar N a1 a2 r p Hlo Hhi).
        simpl. rewrite Heq. simpl.
        assert (Heq1 : a1 =? a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
        rewrite Heq1. simpl.
        destruct p as [|p'] eqn:Hp.
        -- exfalso. simpl in Hlo. discriminate Hlo.
        -- assert (Hsp : S p' <= K). { exact (proj1 (Nat.leb_le (S p') K) Hhi). }
           assert (Hprange : p' < 2 * K). { lia. }
           rewrite Haa. rewrite Hhi. simpl.
           rewrite Nat.sub_0_r.
           change (rewire_at_bound A Ar N r p' (a1, S p') = rewire_at_bound A Ar N r (K + p') (a1, S p')).
           rewrite (rewire_at_bound_half_swap A Ar N r Hlabel Hvalid Hsym p' Hprange (a1, S p')).
           f_equal. change (half_swap K p' = K + p').
           unfold half_swap. destruct (Nat.ltb p' K) eqn:Hlt.
           { reflexivity. }
           exfalso. rewrite (Nat.ltb_ge p' K) in Hlt. lia.
      * (* p > K: out of range; both orders keep (a1, p). *)
        simpl. destruct p as [|p'] eqn:Hp.
        -- exfalso. simpl in Hlo. discriminate Hlo.
        -- rewrite Heq.
           assert (Heq1 : a1 =? a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
           rewrite Heq1.
           assert (Hlf : S p' <=? Ar (fst (ru_lhs r)) = false). { unfold K in Hhi. exact Hhi. }
           rewrite Hlf.
           assert (Hrs : S p' <=? Ar (snd (ru_lhs r)) = false). { rewrite Haa. exact Hhi. }
           rewrite Hrs.
           simpl. reflexivity.
      * (* p < 1: out of range; both orders keep (a1, p). *)
        simpl. destruct p as [|p'] eqn:Hp.
        -- rewrite Heq.
           assert (Heq1 : a1 =? a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
           rewrite Heq1. simpl. reflexivity.
        -- exfalso. simpl in Hlo. discriminate Hlo.
      * (* p < 1 and p > K: contradictory. *)
        destruct p as [|p'] eqn:Hp.
        -- simpl in Hhi. discriminate Hhi.
        -- simpl in Hlo. discriminate Hlo.
    + (* x <> a1 *)
      destruct (Nat.eqb x a2) eqn:Hx2.
      * (* x = a2: symmetric to x = a1. *)
        apply (Nat.eqb_eq x a2) in Hx2. subst x.
        destruct (Nat.leb 1 p) eqn:Hlo; destruct (Nat.leb p K) eqn:Hhi.
        -- (* 1 <= p <= K: in range; the bridge applies. *)
          assert (Hneq : a1 <> a2).
          { intro H.
            apply (proj2 (Nat.eqb_eq a1 a2)) in H.
            rewrite H in Heq.
            discriminate Heq. }
          assert (Hhis : p <=? Ar (snd (ru_lhs r)) = true). { rewrite Haa. exact Hhi. }
          rewrite (rewire_endpoint_a2 A Ar N a1 a2 r Hneq p Hlo Hhis).
          simpl.
          assert (Heq2 : a2 =? a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
          rewrite Heq2. simpl.
          destruct p as [|p'] eqn:Hp.
          --- exfalso. simpl in Hlo. discriminate Hlo.
          --- assert (Hhi' : S p' <=? Ar (fst (ru_lhs r)) = true). { unfold K in Hhi. exact Hhi. }
             rewrite Hhi'.
             simpl.
             rewrite Nat.sub_0_r.
             change (rewire_at_bound A Ar N r (K + p') (a2, S p') = rewire_at_bound A Ar N r p' (a2, S p')).
             assert (Hsp : S p' <= K). { exact (proj1 (Nat.leb_le (S p') K) Hhi). }
             assert (Hprange : K + p' < 2 * K). { lia. }
             rewrite (rewire_at_bound_half_swap A Ar N r Hlabel Hvalid Hsym (K + p') Hprange (a2, S p')).
             f_equal. change (half_swap K (K + p') = p').
             unfold half_swap. destruct (Nat.ltb (K + p') K) eqn:Hlt.
             { exfalso. apply (Nat.ltb_lt (K + p') K) in Hlt. lia. }
             rewrite Nat.add_simpl_l. reflexivity.
        -- (* p > K: out of range; both orders keep (a2, p). *)
          simpl. destruct p as [|p'] eqn:Hp.
          --- exfalso. simpl in Hlo. discriminate Hlo.
          --- assert (Hneq : a2 =? a1 = false). { rewrite Nat.eqb_sym. exact Heq. }
             rewrite Hneq.
             assert (Heq2 : a2 =? a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
             rewrite Heq2.
             assert (Hlf : S p' <=? Ar (fst (ru_lhs r)) = false). { unfold K in Hhi. exact Hhi. }
             rewrite Hlf.
             assert (Hrs : S p' <=? Ar (snd (ru_lhs r)) = false). { rewrite Haa. exact Hhi. }
             rewrite Hrs.
             simpl. reflexivity.
        -- (* p < 1: out of range; both orders keep (a2, p). *)
          simpl. destruct p as [|p'] eqn:Hp.
          --- assert (Hneq : a2 =? a1 = false). { rewrite Nat.eqb_sym. exact Heq. }
             rewrite Hneq.
             assert (Heq2 : a2 =? a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
             rewrite Heq2. simpl. reflexivity.
          --- exfalso. simpl in Hlo. discriminate Hlo.
        -- (* p < 1 and p > K: contradictory. *)
          destruct p as [|p'] eqn:Hp.
          --- simpl in Hhi. discriminate Hhi.
          --- simpl in Hlo. discriminate Hlo.
      * (* x <> a1 and x <> a2: both orders keep (x, p). *)
        simpl. rewrite Hx1. rewrite Hx2. simpl. reflexivity.
  Qed.

(** The main–main-link test is symmetric in the orientation: swapping
    ([a1],[a2]) leaves [is_main_main_link] unchanged (the two disjuncts are
    exchanged). *)
Lemma is_main_main_link_sym (a1 a2 : nat) (l : port_ref * port_ref) :
  is_main_main_link a1 a2 l = is_main_main_link a2 a1 l.
Proof.
  unfold is_main_main_link.
  destruct l as [[x u] [y v]]; simpl.
  destruct (Nat.eqb x a1) eqn:H1; destruct (Nat.eqb u 0) eqn:H2;
    destruct (Nat.eqb y a2) eqn:H3; destruct (Nat.eqb v 0) eqn:H4;
    destruct (Nat.eqb x a2) eqn:H5; destruct (Nat.eqb y a1) eqn:H6;
    simpl; reflexivity.
Qed.

(** Reindexing a connection by the half-swap preserves whether it is a wire
    (both endpoints stay [EpBound]). *)
Lemma is_wire_conn_sigma (A : Type) (K : nat) (c : connection A) :
  is_wire_conn A (sigma_conn A K c) = is_wire_conn A c.
Proof.
  unfold is_wire_conn, sigma_conn, sigma_endpoint.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl; reflexivity.
Qed.

(** Canonical form preserves whether a connection is a wire (it only reorders
    the two endpoints). *)
Lemma is_wire_conn_canon (A : Type) (c : connection A) :
  is_wire_conn A (canon_conn A c) = is_wire_conn A c.
Proof.
  unfold is_wire_conn, canon_conn.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl.
  - (* (EpBound n, EpBound n0): a wire; canon only reorders the two. *)
    destruct (Nat.leb n n0); simpl; reflexivity.
  - (* (EpBound n, EpAgent p): unchanged by canon. *)
    reflexivity.
  - (* (EpAgent p, EpBound n0): rewritten EpBound-first; not a wire either way. *)
    reflexivity.
  - (* (EpAgent p, EpAgent p0): unchanged. *)
    reflexivity.
Qed.

(** Swapping the orientation ([a1],[a2]) -> ([a2],[a1]) with [a1 <> a2]
    reindexes the boundary position of a port by the half-swap: a port at
    position [i] in the ([a1],[a2]) order sits at position [half_swap K i] in
    the ([a2],[a1]) order, and a non-boundary port stays non-boundary. *)
Lemma bound_pos_of_swap_neq (K a1 a2 : nat) (Hneq : a1 <> a2) (e : port_ref) :
  (forall i, bound_pos_of K K a1 a2 e = Some i ->
            bound_pos_of K K a2 a1 e = Some (half_swap K i)) /\
  (bound_pos_of K K a1 a2 e = None -> bound_pos_of K K a2 a1 e = None).
Proof.
  split.
  - (* Some i -> Some (half_swap K i) *)
    intros i Hi.
    destruct e as [x p].
    unfold bound_pos_of in Hi.
    destruct (Nat.eqb x a1) eqn:Hx1.
    + (* x = a1 (hence x <> a2): position p - 1, half-swap to K + (p - 1). *)
      apply (proj1 (Nat.eqb_eq x a1)) in Hx1. subst x.
      change ((if Nat.leb 1 p && Nat.leb p K then Some (p - 1) else None) = Some i) in Hi.
      destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
      * apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p K))) in Hrange.
        destruct Hrange as [Hlo Hhi].
        injection Hi as Hip. subst i.
        assert (Hneqb : Nat.eqb a1 a2 = false).
        { apply (not_true_is_false (Nat.eqb a1 a2)).
          intro H. apply (proj1 (Nat.eqb_eq a1 a2)) in H. apply Hneq. exact H. }
        unfold bound_pos_of.
        rewrite Hneqb.
        assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
        rewrite Heq.
        rewrite Hlo, Hhi.
        simpl.
        assert (Hipr : p - 1 < K).
        { pose proof (proj1 (Nat.leb_le 1 p) Hlo) as H1le.
          pose proof (proj1 (Nat.leb_le p K) Hhi) as Hple.
          lia. }
        unfold half_swap.
        destruct (Nat.ltb (p - 1) K) eqn:Hlt.
        { reflexivity. }
        exfalso. rewrite (Nat.ltb_ge (p - 1) K) in Hlt. lia.
      * inversion Hi.
    + (* x <> a1 *)
      destruct (Nat.eqb x a2) eqn:Hx2.
      * (* x = a2 (hence x <> a1): position K + (p - 1), half-swap to p - 1. *)
        apply (proj1 (Nat.eqb_eq x a2)) in Hx2. subst x.
        change ((if Nat.leb 1 p && Nat.leb p K then Some (K + (p - 1)) else None) = Some i) in Hi.
        destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
        ** apply (proj1 (andb_true_iff (Nat.leb 1 p) (Nat.leb p K))) in Hrange.
           destruct Hrange as [Hlo Hhi].
           injection Hi as Hip. subst i.
           unfold bound_pos_of.
           assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
           rewrite Heq.
           rewrite Hlo, Hhi.
           simpl.
           unfold half_swap.
           destruct (Nat.ltb (K + (p - 1)) K) eqn:Hlt.
           { exfalso. apply (Nat.ltb_lt (K + (p - 1)) K) in Hlt. lia. }
           rewrite Nat.add_simpl_l. reflexivity.
        ** inversion Hi.
      * (* x <> a1 and x <> a2: not a boundary port in either order. *)
        inversion Hi.
  - (* None -> None *)
    intro Hnone.
    destruct e as [x p].
    unfold bound_pos_of in Hnone.
    destruct (Nat.eqb x a1) eqn:Hx1.
    + (* x = a1 (hence x <> a2) *)
      apply (proj1 (Nat.eqb_eq x a1)) in Hx1. subst x.
      change ((if Nat.leb 1 p && Nat.leb p K then Some (p - 1) else None) = None) in Hnone.
      destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
      * inversion Hnone.
      * unfold bound_pos_of.
        assert (Hneqb : Nat.eqb a1 a2 = false).
        { apply (not_true_is_false (Nat.eqb a1 a2)).
          intro H. apply (proj1 (Nat.eqb_eq a1 a2)) in H. apply Hneq. exact H. }
        rewrite Hneqb.
        assert (Heq : Nat.eqb a1 a1 = true). { apply (proj2 (Nat.eqb_eq a1 a1)). reflexivity. }
        rewrite Heq.
        rewrite Hrange.
        simpl.
        reflexivity.
    + (* x <> a1 *)
      destruct (Nat.eqb x a2) eqn:Hx2.
      * (* x = a2 (hence x <> a1) *)
        apply (proj1 (Nat.eqb_eq x a2)) in Hx2. subst x.
        change ((if Nat.leb 1 p && Nat.leb p K then Some (K + (p - 1)) else None) = None) in Hnone.
        destruct (Nat.leb 1 p && Nat.leb p K) eqn:Hrange.
        ** inversion Hnone.
        ** unfold bound_pos_of.
           assert (Heq : Nat.eqb a2 a2 = true). { apply (proj2 (Nat.eqb_eq a2 a2)). reflexivity. }
           rewrite Heq.
           rewrite Hrange.
           simpl.
           reflexivity.
      * (* x <> a1 and x <> a2: not a boundary port in either order. *)
        unfold bound_pos_of.
        rewrite Hx2.
        rewrite Hx1.
        simpl.
        reflexivity.
Qed.

Lemma is_wire_bound_pos_half_swap (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  is_wire_bound_pos A Ar a1 a2 r e = is_wire_bound_pos A Ar a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  unfold is_wire_bound_pos.
  rewrite Haa.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    destruct (bound_pos_of (Ar (fst (ru_lhs r))) K a1 a2 e) as [i|] eqn:Hbp.
    + (* e is a boundary port at position i in the (a1,a2) order. *)
      assert (Hswap : bound_pos_of (Ar (fst (ru_lhs r))) K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap.
      assert (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
      { apply (bound_pos_of_Some_range (Ar (fst (ru_lhs r))) K a1 a2 e i) in Hbp.
        rewrite <- Haa in Hbp.
        exact Hbp. }
      assert (Hi2 : i < 2 * K). { lia. }
      assert (Hhs2 : half_swap K i < 2 * K). { exact (half_swap_range K i Hi2). }
      assert (Hhs : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
      { lia. }
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hi)
        as [ci [Hci Hcini]].
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hhs)
        as [cj [Hcj Hcjn]].
      rewrite Hci, Hcj.
      simpl.
      (* ci carries EpBound i; reindexing carries it to EpBound (half_swap K i). *)
      assert (Hcii : conn_contains_bound A ci i = true).
      { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
      assert (Hsig : conn_contains_bound A (sigma_conn A K ci) (half_swap K i) = true).
      { exact (sigma_conn_maps_bound A K ci i Hcii). }
      set (F := fun c : connection A => canon_conn A (sigma_conn A K c)).
      assert (HinL : In (F ci) (map F (ru_conn r))).
      { exact (In_map F (ru_conn r) ci Hcini). }
      assert (HinR : In (F ci) (map (canon_conn A) (ru_conn r))).
      { exact (Permutation_in (F ci) Hsym HinL). }
      destruct (In_map_inv (canon_conn A) (ru_conn r) (F ci) HinR) as [cj' [Hcj'n Hcj'e]].
      assert (Hcanon : conn_contains_bound A (canon_conn A (sigma_conn A K ci)) (half_swap K i) = true).
      { exact (canon_conn_reflects_bound A (sigma_conn A K ci) (half_swap K i) Hsig). }
      unfold F in Hcj'e. rewrite <- Hcj'e in Hcanon.
      assert (Hcj'b : conn_contains_bound A cj' (half_swap K i) = true).
      { exact (canon_conn_preserves_bound A cj' (half_swap K i) Hcanon). }
      assert (Hseg1 : In (half_swap K i) (bound_seg A cj')).
      { exact (conn_contains_bound_In_seg A cj' (half_swap K i) Hcj'b). }
      assert (Hcjb : conn_contains_bound A cj (half_swap K i) = true).
      { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
      assert (Hseg2 : In (half_swap K i) (bound_seg A cj)).
      { exact (conn_contains_bound_In_seg A cj (half_swap K i) Hcjb). }
      assert (Hcj'eq : cj' = cj).
      { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
               cj' cj Hcj'n Hcjn (half_swap K i) Hseg1 Hseg2). }
      subst cj'.
      assert (Hwc : is_wire_conn A ci = is_wire_conn A cj).
      { rewrite <- (is_wire_conn_canon A cj).
        rewrite Hcj'e.
        rewrite (is_wire_conn_canon A (sigma_conn A K ci)).
        rewrite (is_wire_conn_sigma A K ci).
        reflexivity. }
      exact Hwc.
    + (* e is not a boundary port in the (a1,a2) order. *)
      assert (Hnone : bound_pos_of (Ar (fst (ru_lhs r))) K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone.
      simpl.
      reflexivity.
Qed.
(** The P1 filter predicate of [splice_links] — "not the main–main link and not
    incident to a wire boundary" — is orientation-independent under a
    label-symmetric, valid, half-swap-symmetric interface. This is what lets the
    filtered (and rewired) original links of [splice_links a b r] and
    [splice_links b a r] coincide. *)
Lemma splice_filter_half_swap (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (l : port_ref * port_ref) :
  negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound A Ar a1 a2 r l)
  = negb (is_main_main_link a2 a1 l) && negb (link_incident_wire_bound A Ar a2 a1 r l).
Proof.
  assert (Hmm : is_main_main_link a1 a2 l = is_main_main_link a2 a1 l).
  { exact (is_main_main_link_sym a1 a2 l). }
  assert (Hw1 : is_wire_bound_pos A Ar a1 a2 r (fst l) = is_wire_bound_pos A Ar a2 a1 r (fst l)).
  { exact (is_wire_bound_pos_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym (fst l)). }
  assert (Hw2 : is_wire_bound_pos A Ar a1 a2 r (snd l) = is_wire_bound_pos A Ar a2 a1 r (snd l)).
  { exact (is_wire_bound_pos_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym (snd l)). }
  unfold link_incident_wire_bound.
  rewrite Hw1, Hw2.
  rewrite Hmm.
  reflexivity.
Qed.

(** The first segment of [splice_links] — the rewired, filtered original links —
    is orientation-independent under a label-symmetric, valid, half-swap-symmetric
    interface: the filter predicate coincides ([splice_filter_half_swap]) and each
    rewired link coincides endpoint-wise ([rewire_endpoint_half_swap]), so the
    whole segment is *equal*, not merely permuted. *)
Lemma splice_links_P1_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r) :
  map (fun l => mk_link (fst (rewire_link A Ar N a1 a2 r l))
                        (snd (rewire_link A Ar N a1 a2 r l)))
      (filter (fun l => negb (is_main_main_link a1 a2 l)
                    && negb (link_incident_wire_bound A Ar a1 a2 r l))
              (nt_links N))
  =
  map (fun l => mk_link (fst (rewire_link A Ar N a2 a1 r l))
                        (snd (rewire_link A Ar N a2 a1 r l)))
      (filter (fun l => negb (is_main_main_link a2 a1 l)
                    && negb (link_incident_wire_bound A Ar a2 a1 r l))
              (nt_links N)).
Proof.
  rewrite <- (filter_ext
                (fun l => negb (is_main_main_link a1 a2 l)
                     && negb (link_incident_wire_bound A Ar a1 a2 r l))
                (fun l => negb (is_main_main_link a2 a1 l)
                     && negb (link_incident_wire_bound A Ar a2 a1 r l))
                (fun l => splice_filter_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym l)
                (nt_links N)).
  apply map_ext.
  intros l.
  unfold rewire_link.
  f_equal.
  - exact (rewire_endpoint_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (fst l)).
  - exact (rewire_endpoint_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (snd l)).
Qed.

(**************************************************************************)
(** ** Wire materialization under the half-swap (helper 5) *)

(** [wire_links a1 a2 r] and [wire_links a2 a1 r] are permutations of each other
    under a label-symmetric, valid, half-swap-symmetric interface. The route:
    the wire materialization depends on the rule only through the identification
    graph on the boundary ports, and that graph is invariant under the half-swap
    (same physical ports, same net, same wire connections up to permutation).
    The lemmas below establish the invariance bottom-up: the resolver, the
    single wire link, and finally the deduplicated list of wire links. *)

(** [flat_map] commutes with [map] on the outer list: folding [f] after mapping
    [g] is the same as folding [f o g] directly. *)
Lemma flat_map_comp (A B C : Type) (f : B -> list C) (g : A -> B) (l : list A) :
  flat_map (fun x => f (g x)) l = flat_map f (map g l).
Proof.
  induction l as [|h t IH]; simpl.
  - reflexivity.
  - f_equal. apply IH.
Qed.

(** A port is a boundary port in the ([a1],[a2]) order exactly when it is one in
    the ([a2],[a1]) order: the boundary set is orientation-independent. *)
Lemma is_bound_port_sym (K a1 a2 : nat) (e : port_ref) :
  is_bound_port K K a1 a2 e = is_bound_port K K a2 a1 e.
Proof.
  unfold is_bound_port.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    destruct (bound_pos_of K K a1 a2 e) as [i|] eqn:Hbp.
    + (* e is a boundary port: both orders report true. *)
      simpl.
      assert (Hswap : bound_pos_of K K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap. simpl. reflexivity.
    + (* e is not a boundary port: both orders report false. *)
      simpl.
      assert (Hnone : bound_pos_of K K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone. simpl. reflexivity.
Qed.

(** A wire link is invariant under swapping its two boundary positions: the two
    resolved endpoints are exchanged and [mk_link] is symmetric. This is what
    makes [wire_link] insensitive to the endpoint order of a wire connection
    (and hence to [canon_conn]). *)
Lemma wire_link_swap_positions (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (i j : nat) :
  wire_link A Ar N a1 a2 r (EpBound i, EpBound j)
  = wire_link A Ar N a1 a2 r (EpBound j, EpBound i).
Proof.
  unfold wire_link.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (ms := aa + ab).
  set (Ri := resolve_wire_endpoint_ho A Ar N a1 a2 r ms (bound_port_of_pos aa ab a1 a2 i)).
  set (Rj := resolve_wire_endpoint_ho A Ar N a1 a2 r ms (bound_port_of_pos aa ab a1 a2 j)).
  change (match Ri, Rj with
          | Some qi, Some qj => Some (mk_link qi qj)
          | _, _ => None
          end
  =
  match Rj, Ri with
          | Some qi, Some qj => Some (mk_link qi qj)
          | _, _ => None
          end).
  destruct Ri as [qi|]; destruct Rj as [qj|].
  - simpl. rewrite (mk_link_comm qi qj). reflexivity.
  - simpl. reflexivity.
  - simpl. reflexivity.
  - simpl. reflexivity.
Qed.

(** [wire_link] is invariant under [canon_conn]: canonicalization only reorders a
    wire's two boundary positions (or a hand-off's endpoints), neither of which
    changes the materialized link. *)
Lemma wire_link_canon_inv (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (c : connection A) :
  wire_link A Ar N a1 a2 r c = wire_link A Ar N a1 a2 r (canon_conn A c).
Proof.
  unfold canon_conn.
  destruct c as [e1 e2].
  destruct e1 as [i | p].
  destruct e2 as [j | q].
  - (* (EpBound i, EpBound j): a wire. *)
    destruct (i <=? j) eqn:Hle.
    + (* i <= j: canon c = c. *)
      reflexivity.
    + (* i > j: canon c = (EpBound j, EpBound i). *)
      exact (wire_link_swap_positions A Ar N a1 a2 r i j).
  - (* (EpBound i, EpAgent q): canon c = c; not a wire, both None. *)
    reflexivity.
  - (* (EpAgent p, e2): destruct e2. *)
    destruct e2 as [j | q].
    + (* (EpAgent p, EpBound j): canon c = (EpBound j, EpAgent p); not a wire, both None. *)
      unfold wire_link. simpl.
      reflexivity.
    + (* (EpAgent p, EpAgent q): canon c = c. *)
      reflexivity.
Qed.

(** Under [conn_half_sym], the connection carrying boundary position [i] and the
    connection carrying the half-swapped position [half_swap K i] are canonically
    sigma-related: canonicalizing the half-swap reindexing of the former yields
    the latter. This is the bridge that transfers wire-ness, hand-off ports, and
    partner positions across the orientation swap. *)
Lemma canon_sigma_ci_eq_canon_cj (A : Type) (Ar : A -> nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (ci cj : connection A)
      (Hcini : In ci (ru_conn r)) (Hcjn : In cj (ru_conn r))
      (i : nat)
      (Hci : conn_contains_bound A ci i = true)
      (Hcj : conn_contains_bound A cj (half_swap (Ar (fst (ru_lhs r))) i) = true) :
  canon_conn A (sigma_conn A (Ar (fst (ru_lhs r))) ci) = canon_conn A cj.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Hsig : conn_contains_bound A (sigma_conn A K ci) (half_swap K i) = true).
  { exact (sigma_conn_maps_bound A K ci i Hci). }
  set (F := fun c : connection A => canon_conn A (sigma_conn A K c)).
  assert (HinL : In (F ci) (map F (ru_conn r))).
  { exact (In_map F (ru_conn r) ci Hcini). }
  assert (HinR : In (F ci) (map (canon_conn A) (ru_conn r))).
  { exact (Permutation_in (F ci) Hsym HinL). }
  destruct (In_map_inv (canon_conn A) (ru_conn r) (F ci) HinR) as [cj' [Hcj'n Hcj'e]].
  assert (Hcanon : conn_contains_bound A (canon_conn A (sigma_conn A K ci)) (half_swap K i) = true).
  { exact (canon_conn_reflects_bound A (sigma_conn A K ci) (half_swap K i) Hsig). }
  unfold F in Hcj'e. rewrite <- Hcj'e in Hcanon.
  assert (Hcj'b : conn_contains_bound A cj' (half_swap K i) = true).
  { exact (canon_conn_preserves_bound A cj' (half_swap K i) Hcanon). }
  assert (Hseg1 : In (half_swap K i) (bound_seg A cj')).
  { exact (conn_contains_bound_In_seg A cj' (half_swap K i) Hcj'b). }
  assert (Hseg2 : In (half_swap K i) (bound_seg A cj)).
  { exact (conn_contains_bound_In_seg A cj (half_swap K i) Hcj). }
  assert (Hcj'eq : cj' = cj).
  { exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
           cj' cj Hcj'n Hcjn (half_swap K i) Hseg1 Hseg2). }
  subst cj'.
  symmetry. exact Hcj'e.
Qed.

(** Being a wire (a [EpBound]/[EpBound] connection) is invariant under the
    half-swap reindexing: [sigma] only changes boundary positions, never endpoint
    kinds. *)
Lemma wire_positions_none_sigma (A : Type) (K : nat) (c : connection A) :
  wire_positions A c = None <-> wire_positions A (sigma_conn A K c) = None.
Proof.
  split.
  - intro H.
    destruct c as [e1 e2]; destruct e1; destruct e2.
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
  - intro H.
    destruct c as [e1 e2]; destruct e1; destruct e2.
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
Qed.

(** [wire_positions c = None] is the same as [c] not being a wire ([is_wire_conn]). *)
Lemma wire_positions_none_iff_is_wire (A : Type) (c : connection A) :
  wire_positions A c = None <-> is_wire_conn A c = false.
Proof.
  split.
  - intro H.
    destruct c as [e1 e2]; destruct e1 as [i | p]; destruct e2 as [j | q].
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
  - intro H.
    destruct c as [e1 e2]; destruct e1 as [i | p]; destruct e2 as [j | q].
    + simpl in H. discriminate H.
    + simpl. reflexivity.
    + simpl. reflexivity.
    + simpl. reflexivity.
Qed.



(** If [c] is a wire at positions [(j,k)] and [c'] is a wire at positions
    [(j',k')], and [canon (sigma c) = canon c'], then the position-pair of [c']
    is a permutation of the half-swap of the position-pair of [c]: either
    [(j',k') = (half_swap K j, half_swap K k)] or [(j',k') = (half_swap K k,
    half_swap K j)]. *)
Lemma wire_positions_sigma_canon (A : Type) (K : nat) (c c' : connection A)
      (j k j' k' : nat)
      (Hc : wire_positions A c = Some (j, k))
      (Hc' : wire_positions A c' = Some (j', k'))
      (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c') :
  (j' = half_swap K j /\ k' = half_swap K k)
  \/ (j' = half_swap K k /\ k' = half_swap K j).
Proof.
  set (hsj := half_swap K j).
  set (hsk := half_swap K k).
  assert (Hceq : c = (EpBound j, EpBound k)).
  { unfold wire_positions in Hc.
    destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hc; try discriminate Hc.
    - injection Hc. intros. subst. reflexivity. }
  subst c.
  assert (Hc'eq : c' = (EpBound j', EpBound k')).
  { unfold wire_positions in Hc'.
    destruct c' as [f1 f2]; destruct f1; destruct f2; simpl in Hc'.
    + injection Hc'. intros. subst. reflexivity.
    + discriminate Hc'.
    + discriminate Hc'.
    + discriminate Hc'. }
  subst c'.
  change (canon_conn A (EpBound hsj, EpBound hsk) = canon_conn A (EpBound j', EpBound k')) in Hcanon.
  unfold canon_conn in Hcanon.
  simpl in Hcanon.
  destruct (hsj <=? hsk) eqn:Hs.
  - (* hsj <= hsk: canon (sigma c) = (EpBound hsj, EpBound hsk). *)
    change (hsj <=? hsk) with true in Hcanon.
    simpl in Hcanon.
    destruct (j' <=? k') eqn:Ht.
    ++ (* j' <= k': (hsj,hsk) = (j',k'), so j' = hsj, k' = hsk. *)
       change (j' <=? k') with true in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       left. split. reflexivity. reflexivity.
    ++ (* j' > k': (hsj,hsk) = (k',j'), so j' = hsk, k' = hsj. *)
       change (j' <=? k') with false in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       right. split. reflexivity. reflexivity.
  - (* hsj > hsk: canon (sigma c) = (EpBound hsk, EpBound hsj). *)
    change (hsj <=? hsk) with false in Hcanon.
    simpl in Hcanon.
    destruct (j' <=? k') eqn:Ht.
    ++ (* j' <= k': (hsk,hsj) = (j',k'), so j' = hsk, k' = hsj. *)
       change (j' <=? k') with true in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       right. split. reflexivity. reflexivity.
    ++ (* j' > k': (hsk,hsj) = (k',j'), so j' = hsj, k' = hsk. *)
       change (j' <=? k') with false in Hcanon.
       simpl in Hcanon.
       injection Hcanon. intros Heq1 Heq2. rewrite <- Heq1, <- Heq2.
       left. split. reflexivity. reflexivity.
Qed.

(** A boundary position carried by a connection of a valid interface lies in
    the boundary range [0 .. Ar (fst lhs) + Ar (snd lhs)). *)
Lemma conn_bound_pos_range (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
      (conn : list (connection A)) (H : conn_valid A Ar lhs rhs conn)
      (c : connection A) (Hc : In c conn) (i : nat) (Hi : In i (bound_seg A c)) :
  i < Ar (fst lhs) + Ar (snd lhs).
Proof.
  set (n := Ar (fst lhs) + Ar (snd lhs)).
  assert (Hflat : In i (bound_flat A conn)).
  { unfold bound_flat. change (In i (flat_map (bound_seg A) conn)).
    apply (proj2 (in_flat_map (bound_seg A) conn i)).
    exists c. split; [exact Hc | exact Hi]. }
  apply (Permutation_in i (conn_valid_bound A Ar lhs rhs conn H)) in Hflat.
  apply (proj1 (in_seq n 0 i)) in Hflat.
  exact (proj2 Hflat).
Qed.

(** The half-swap is injective on the boundary range [0 .. 2*K). *)
Lemma half_swap_inj (K j k : nat) (Hj : j < 2*K) (Hk : k < 2*K) :
  half_swap K j = half_swap K k -> j = k.
Proof.
  intro H.
  unfold half_swap in H.
  destruct (Nat.ltb j K) eqn:Hjb.
  - change (K + j = if Nat.ltb k K then K + k else k - K) in H.
    destruct (Nat.ltb k K) eqn:Hkb.
    + change (K + j = K + k) in H. apply Nat.add_cancel_l in H. exact H.
    + change (K + j = k - K) in H. exfalso. lia.
  - change (j - K = if Nat.ltb k K then K + k else k - K) in H.
    destruct (Nat.ltb k K) eqn:Hkb.
    + change (j - K = K + k) in H. exfalso. lia.
    + change (j - K = k - K) in H.
      apply (proj1 (Nat.ltb_ge j K)) in Hjb.
      apply (proj1 (Nat.ltb_ge k K)) in Hkb.
      assert (Hj' : j = (j - K) + K). { symmetry. exact (Nat.sub_add K j Hjb). }
      assert (Hk' : k = (k - K) + K). { symmetry. exact (Nat.sub_add K k Hkb). }
      rewrite Hj', Hk'. rewrite H. reflexivity.
Qed.

(** Two in-range bound ports (with distinct agents) are equal exactly when
    their positions are equal. *)
Lemma bp_eqb_iff_eqb (K a1 a2 : nat) (Hneq : a1 <> a2) (x y : nat)
      (Hx : x < 2*K) (Hy : y < 2*K) :
  port_ref_eqb (bound_port_of_pos K K a1 a2 x) (bound_port_of_pos K K a1 a2 y)
  = Nat.eqb x y.
Proof.
  assert (Hx' : x < K + K). { lia. }
  assert (Hy' : y < K + K). { lia. }
  destruct (Nat.eqb x y) eqn:Hxy.
  - (* x = y *)
    apply (proj1 (Nat.eqb_eq x y)) in Hxy. subst y.
    change (port_ref_eqb (bound_port_of_pos K K a1 a2 x) (bound_port_of_pos K K a1 a2 x) = true).
    apply (proj2 (port_ref_eqb_spec _ _)). reflexivity.
  - (* x <> y *)
    assert (Hneq_xy : x <> y).
    { intro H. apply (proj2 (Nat.eqb_eq x y)) in H. rewrite H in Hxy. discriminate Hxy. }
    assert (Hne : bound_port_of_pos K K a1 a2 x <> bound_port_of_pos K K a1 a2 y).
    { intro Heq. apply Hneq_xy.
      exact (bound_port_of_pos_inj K K a1 a2 Hneq x y Hx' Hy' Heq). }
    destruct (port_ref_eqb (bound_port_of_pos K K a1 a2 x) (bound_port_of_pos K K a1 a2 y)) eqn:Hpb.
    + exfalso. apply Hne. apply (proj1 (port_ref_eqb_spec _ _)). exact Hpb.
    + reflexivity.
Qed.

(** The "other position" of a wire is preserved by the half-swap: when the
    position-pair [(j',k')] is a permutation of [(half_swap K j, half_swap K k)],
    the partner position of [i] (the other of {j,k}) is the half-swap of the
    partner position in the swapped orientation. *)
Lemma partner_other_half_swap (K : nat) (i j k j' k' : nat)
      (Hi : i < 2*K) (Hj : j < 2*K) (Hk : k < 2*K)
      (Hmem : i = j \/ i = k)
      (Hneq : j <> k)
      (Hperm : (j' = half_swap K j /\ k' = half_swap K k)
             \/ (j' = half_swap K k /\ k' = half_swap K j)) :
  (if Nat.eqb (half_swap K i) j' then k' else j')
  = half_swap K (if Nat.eqb i j then k else j).
Proof.
  destruct Hmem as [Hij | Hik].
  - (* i = j *)
    subst j.
    assert (Hik' : i <> k). { intro H. apply Hneq. exact H. }
    destruct Hperm as [[Hjp Hkp] | [Hjp Hkp]].
    + (* j' = hs i, k' = hs k *)
      rewrite Hjp, Hkp.
      assert (Heq1 : Nat.eqb (half_swap K i) (half_swap K i) = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      assert (Heq2 : Nat.eqb i i = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      rewrite Heq1, Heq2. simpl. reflexivity.
    + (* j' = hs k, k' = hs i *)
      rewrite Hjp, Hkp.
      assert (Hne : Nat.eqb (half_swap K i) (half_swap K k) = false).
      { destruct (Nat.eqb (half_swap K i) (half_swap K k)) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq (half_swap K i) (half_swap K k))) in Hb.
          apply Hik'. exact (half_swap_inj K i k Hi Hk Hb).
        - reflexivity. }
      assert (Heq2 : Nat.eqb i i = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      rewrite Hne, Heq2. simpl. reflexivity.
  - (* i = k *)
    subst k.
    assert (Hij' : i <> j). { intro H. apply Hneq. symmetry. exact H. }
    destruct Hperm as [[Hjp Hkp] | [Hjp Hkp]].
    + (* j' = hs j, k' = hs i *)
      rewrite Hjp, Hkp.
      assert (Hne : Nat.eqb (half_swap K i) (half_swap K j) = false).
      { destruct (Nat.eqb (half_swap K i) (half_swap K j)) eqn:Hb.
        - exfalso.
          apply (proj1 (Nat.eqb_eq (half_swap K i) (half_swap K j))) in Hb.
          apply Hij'. exact (half_swap_inj K i j Hi Hj Hb).
        - reflexivity. }
      assert (Heq3 : Nat.eqb i j = false).
      { destruct (Nat.eqb i j) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq i j)) in Hb. apply Hij'. exact Hb.
        - reflexivity. }
      rewrite Hne, Heq3. simpl. reflexivity.
    + (* j' = hs i, k' = hs j *)
      rewrite Hjp, Hkp.
      assert (Heq1 : Nat.eqb (half_swap K i) (half_swap K i) = true).
      { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
      assert (Heq3 : Nat.eqb i j = false).
      { destruct (Nat.eqb i j) eqn:Hb.
        - exfalso. apply (proj1 (Nat.eqb_eq i j)) in Hb. apply Hij'. exact Hb.
        - reflexivity. }
      rewrite Heq1, Heq3. simpl. reflexivity.
Qed.

(** The wire partner of a boundary port is orientation-independent under a
    label-symmetric, valid, half-swap-symmetric interface: the wire connection
    containing the port is canonically the same in either orientation (up to the
    half-swap reindexing), so the **other** boundary port of that wire — the
    partner — is the same physical port. *)
Lemma wire_partner_of_half_swap (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  wire_partner_of A Ar a1 a2 r e = wire_partner_of A Ar a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
  unfold wire_partner_of.
  rewrite Hfa, Haa.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    assert (Hneq' : a2 <> a1). { intro H. apply Hneq. symmetry. exact H. }
    destruct (bound_pos_of K K a1 a2 e) as [i|] eqn:Hbp.
    + (* e is a boundary port at position i in the (a1,a2) order. *)
      assert (Hi_kk : i < K + K).
      { exact (bound_pos_of_Some_range K K a1 a2 e i Hbp). }
      assert (Hi : i < 2*K). { lia. }
      assert (Hswap : bound_pos_of K K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap. simpl.
      assert (Hhs : half_swap K i < 2*K).
      { exact (half_swap_range K i Hi). }
      assert (Hi_conn : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      assert (Hhs_conn : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hi_conn)
        as [c [Hci Hcini]].
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hhs_conn)
        as [c' [Hcj Hcjn]].
      rewrite Hci, Hcj.
      simpl.
      assert (Hci_b : conn_contains_bound A c i = true).
      { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
      assert (Hcj_b : conn_contains_bound A c' (half_swap K i) = true).
      { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
      assert (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c').
      { exact (canon_sigma_ci_eq_canon_cj A Ar r Hlabel Hvalid Hsym c c' Hcini Hcjn i Hci_b Hcj_b). }
      destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      * (* c a wire at (j, k). *)
        assert (Hc : c = (EpBound j, EpBound k)).
        { unfold wire_positions in Hwpc.
          destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hwpc; try discriminate Hwpc.
          - injection Hwpc. intros. subst. reflexivity. }
        subst c.
        assert (Hjin : In j (bound_seg A (EpBound j, EpBound k))).
        { unfold bound_seg. left. reflexivity. }
        assert (Hkin : In k (bound_seg A (EpBound j, EpBound k))).
        { unfold bound_seg. right. left. reflexivity. }
        assert (Hj0 : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                 (EpBound j, EpBound k) Hcini j Hjin). }
        assert (Hj : j < 2*K). { lia. }
        assert (Hk0 : k < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                 (EpBound j, EpBound k) Hcini k Hkin). }
        assert (Hk : k < 2*K). { lia. }
        assert (Hmem : i = j \/ i = k).
        { unfold conn_contains_bound in Hci_b. simpl in Hci_b.
          destruct (Nat.eqb j i) eqn:Hji.
          - left. apply (proj1 (Nat.eqb_eq j i)) in Hji. symmetry. exact Hji.
          - right.
            simpl in Hci_b.
            apply (proj1 (Nat.eqb_eq k i)) in Hci_b. symmetry. exact Hci_b. }
        assert (Hjk : j <> k).
        { intro H.
          set (Hirr := conn_valid_irreflexive A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                       (EpBound j, EpBound k) Hcini).
          apply Hirr. rewrite H. reflexivity. }
        (* c' is a wire too (wire-ness is sigma/canon-invariant). *)
        assert (Hwc' : is_wire_conn A c' = true).
        { assert (Hws : is_wire_conn A (sigma_conn A K (EpBound j, EpBound k)) = true).
          { rewrite (is_wire_conn_sigma A K (EpBound j, EpBound k)). simpl. reflexivity. }
          assert (Hwc : is_wire_conn A (canon_conn A (sigma_conn A K (EpBound j, EpBound k))) = true).
          { rewrite (is_wire_conn_canon A (sigma_conn A K (EpBound j, EpBound k))). exact Hws. }
          rewrite <- (is_wire_conn_canon A c').
          rewrite <- Hcanon.
          exact Hwc. }
        destruct (wire_positions A c') as [[j' k']|] eqn:Hwpc'.
        ** (* c' a wire at (j', k'). *)
           assert (Hc' : c' = (EpBound j', EpBound k')).
           { unfold wire_positions in Hwpc'.
             destruct c' as [f1 f2]; destruct f1; destruct f2; simpl in Hwpc'; try discriminate Hwpc'.
             - injection Hwpc'. intros. subst. reflexivity. }
           subst c'.
           assert (Hj'n : In j' (bound_seg A (EpBound j', EpBound k'))).
           { unfold bound_seg. left. reflexivity. }
           assert (Hk'n : In k' (bound_seg A (EpBound j', EpBound k'))).
           { unfold bound_seg. right. left. reflexivity. }
           assert (Hj'0 : j' < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
           { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                    (EpBound j', EpBound k') Hcjn j' Hj'n). }
           assert (Hj' : j' < 2*K). { lia. }
           assert (Hk'0 : k' < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
           { exact (conn_bound_pos_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid
                    (EpBound j', EpBound k') Hcjn k' Hk'n). }
           assert (Hk' : k' < 2*K). { lia. }
           assert (Hperm : (j' = half_swap K j /\ k' = half_swap K k)
                         \/ (j' = half_swap K k /\ k' = half_swap K j)).
           { exact (wire_positions_sigma_canon A K (EpBound j, EpBound k) (EpBound j', EpBound k')
                    j k j' k' Hwpc Hwpc' Hcanon). }
           assert (He : e = bound_port_of_pos K K a1 a2 i).
           { exact (bound_pos_of_Some_inv K K a1 a2 Hneq e i Hi_kk Hbp). }
           assert (He' : e = bound_port_of_pos K K a2 a1 (half_swap K i)).
           { rewrite He. symmetry. exact (bound_port_of_pos_half_swap K a1 a2 i Hi). }
           (* LHS = Some (bp a1a2 (the other of {j,k} besides i)). *)
           assert (HL : (if port_ref_eqb e (bound_port_of_pos K K a1 a2 j)
                          then Some (bound_port_of_pos K K a1 a2 k)
                          else Some (bound_port_of_pos K K a1 a2 j))
                     = Some (bound_port_of_pos K K a1 a2 (if Nat.eqb i j then k else j))).
           { rewrite He.
             rewrite (bp_eqb_iff_eqb K a1 a2 Hneq i j Hi Hj).
             destruct (Nat.eqb i j). simpl. reflexivity. simpl. reflexivity. }
           (* RHS = Some (bp a2a1 (the other of {j',k'} besides hs i)). *)
           assert (HR : (if port_ref_eqb e (bound_port_of_pos K K a2 a1 j')
                          then Some (bound_port_of_pos K K a2 a1 k')
                          else Some (bound_port_of_pos K K a2 a1 j'))
                     = Some (bound_port_of_pos K K a2 a1
                             (if Nat.eqb (half_swap K i) j' then k' else j'))).
           { rewrite He'.
             rewrite (bp_eqb_iff_eqb K a2 a1 Hneq' (half_swap K i) j' Hhs Hj').
             destruct (Nat.eqb (half_swap K i) j'). simpl. reflexivity. simpl. reflexivity. }
           rewrite HL, HR.
           assert (Hother : (if Nat.eqb (half_swap K i) j' then k' else j')
                          = half_swap K (if Nat.eqb i j then k else j)).
           { exact (partner_other_half_swap K i j k j' k' Hi Hj Hk Hmem Hjk Hperm). }
           rewrite Hother.
           assert (Hother_range : (if Nat.eqb i j then k else j) < 2*K).
           { destruct (Nat.eqb i j). - exact Hk. - exact Hj. }
           rewrite (bound_port_of_pos_half_swap K a1 a2 (if Nat.eqb i j then k else j) Hother_range).
           reflexivity.
        ** (* c' not a wire: contradicts Hwc'. *)
           apply (proj1 (wire_positions_none_iff_is_wire A c')) in Hwpc'.
           rewrite Hwc' in Hwpc'.
           discriminate Hwpc'.
      * (* c not a wire: LHS = None. Show c' not a wire: RHS = None. *)
        apply (proj1 (wire_positions_none_iff_is_wire A c)) in Hwpc.
        (* Hwpc : is_wire_conn A c = false *)
        assert (Hnws : is_wire_conn A (sigma_conn A K c) = false).
        { rewrite (is_wire_conn_sigma A K c). exact Hwpc. }
        assert (Hnwc : is_wire_conn A (canon_conn A (sigma_conn A K c)) = false).
        { rewrite (is_wire_conn_canon A (sigma_conn A K c)). exact Hnws. }
        assert (Hnwc' : is_wire_conn A (canon_conn A c') = false).
        { rewrite <- Hcanon. exact Hnwc. }
        rewrite (is_wire_conn_canon A c') in Hnwc'.
        (* Hnwc' : is_wire_conn A c' = false *)
        apply (proj2 (wire_positions_none_iff_is_wire A c')) in Hnwc'.
        (* Hnwc' : wire_positions A c' = None *)
        rewrite Hnwc'. simpl. reflexivity.
     + (* e not a boundary port: LHS = None. Show RHS = None. *)
      assert (Hnone : bound_pos_of K K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone. simpl. reflexivity.
Qed.

(** Reindexing a connection by the half-swap preserves its hand-off port
    (the [EpAgent] port is untouched by the half-swap). *)
Lemma handoff_port_sigma (A : Type) (K : nat) (c : connection A) :
  handoff_port A (sigma_conn A K c) = handoff_port A c.
Proof.
  unfold handoff_port, sigma_conn, sigma_endpoint.
  destruct c as [e1 e2]; destruct e1; destruct e2; simpl; reflexivity.
Qed.

(** Canonical form preserves the hand-off port (it only reorders the two
    endpoints, keeping the [EpAgent] port). *)
Lemma handoff_port_canon (A : Type) (c : connection A) :
  handoff_port A (canon_conn A c) = handoff_port A c.
Proof.
  unfold handoff_port, canon_conn.
  destruct c as [e1 e2]; destruct e1 as [i|p]; destruct e2 as [j|q].
  - (* (EpBound i, EpBound j): not a hand-off; canon reorders, still not. *)
    destruct (Nat.leb i j); simpl; reflexivity.
  - (* (EpBound i, EpAgent q): a hand-off; canon leaves it unchanged. *)
    simpl. reflexivity.
  - (* (EpAgent p, EpBound j): a hand-off; canon rewrites EpBound-first. *)
    simpl. reflexivity.
  - (* (EpAgent p, EpAgent q): not a hand-off. *)
    simpl. reflexivity.
Qed.

(** The hand-off port is invariant under the combined sigma-then-canon
    transformation: if [canon (sigma_K c) = canon c'], then [c'] has the same
    hand-off port as [c] (the [EpAgent] port is untouched by both). *)
Lemma handoff_port_canon_sigma (A : Type) (K : nat) (c c' : connection A)
      (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c') :
  handoff_port A c' = handoff_port A c.
Proof.
  rewrite <- (handoff_port_canon A c').
  rewrite <- Hcanon.
  rewrite (handoff_port_canon A (sigma_conn A K c)).
  exact (handoff_port_sigma A K c).
Qed.

(** The hand-off resolution of a bound port [e]: when [e] is a hand-off
    terminal (a bound port whose wire partner is absent), follow its bound
    position to the hand-off connection and return the **freshened** hand-off
    port. This is the hand-off branch of [resolve_wire_endpoint_ho], factored
    out so its orientation-invariance can be stated and proved independently. *)
Definition handoff_branch (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (e : port_ref) : option port_ref :=
  match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e with
  | None => None
  | Some i =>
      match conn_of_bound A (ru_conn r) i with
      | None => None
      | Some c =>
          match handoff_port A c with
          | None => None
          | Some pr => Some (freshen_pr A N pr)
          end
      end
  end.

(** The hand-off resolution of a bound port is orientation-independent under a
    label-symmetric, valid, half-swap-symmetric interface: the hand-off
    connection containing the port is canonically the same in either orientation
    (up to the half-swap reindexing), and the hand-off port is untouched by the
    half-swap, so the freshened hand-off port is the same. *)
Lemma handoff_branch_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (e : port_ref) :
  handoff_branch A Ar N a1 a2 r e = handoff_branch A Ar N a2 a1 r e.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
  unfold handoff_branch.
  rewrite Hfa, Haa.
  destruct (Nat.eqb a1 a2) eqn:Heq.
  - (* a1 = a2: the two orders are identical. *)
    apply (Nat.eqb_eq a1 a2) in Heq. subst a2. reflexivity.
  - (* a1 <> a2 *)
    assert (Hneq : a1 <> a2).
    { intro H. apply (proj2 (Nat.eqb_eq a1 a2)) in H. rewrite H in Heq. discriminate Heq. }
    destruct (bound_pos_of K K a1 a2 e) as [i|] eqn:Hbp.
    + (* e a bound port at position i in the (a1,a2) order. *)
      assert (Hi_kk : i < K + K).
      { exact (bound_pos_of_Some_range K K a1 a2 e i Hbp). }
      assert (Hswap : bound_pos_of K K a2 a1 e = Some (half_swap K i)).
      { exact (proj1 (bound_pos_of_swap_neq K a1 a2 Hneq e) i Hbp). }
      rewrite Hswap. simpl.
      assert (Hi : i < 2*K). { lia. }
      assert (Hhs : half_swap K i < 2*K). { exact (half_swap_range K i Hi). }
      assert (Hi_conn : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      assert (Hhs_conn : half_swap K i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))). { lia. }
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid i Hi_conn)
        as [c [Hci Hcini]].
      destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid (half_swap K i) Hhs_conn)
        as [c' [Hcj Hcjn]].
      rewrite Hci, Hcj. simpl.
      assert (Hci_b : conn_contains_bound A c i = true).
      { unfold conn_of_bound in Hci. exact (proj2 (find_some _ _ Hci)). }
      assert (Hcj_b : conn_contains_bound A c' (half_swap K i) = true).
      { unfold conn_of_bound in Hcj. exact (proj2 (find_some _ _ Hcj)). }
      assert (Hcanon : canon_conn A (sigma_conn A K c) = canon_conn A c').
      { exact (canon_sigma_ci_eq_canon_cj A Ar r Hlabel Hvalid Hsym c c' Hcini Hcjn i Hci_b Hcj_b). }
      assert (Hhp : handoff_port A c' = handoff_port A c).
      { exact (handoff_port_canon_sigma A K c c' Hcanon). }
      destruct (handoff_port A c) as [pr|].
      * (* c a hand-off with port pr *)
        rewrite Hhp. simpl. reflexivity.
      * (* c not a hand-off *)
        rewrite Hhp. simpl. reflexivity.
    + (* e not a bound port: both None. *)
      assert (Hnone : bound_pos_of K K a2 a1 e = None).
      { exact (proj2 (bound_pos_of_swap_neq K a1 a2 Hneq e) Hbp). }
      rewrite Hnone. simpl. reflexivity.
Qed.

(** Resolving a port to its ultimate external endpoint is orientation-
    independent under a label-symmetric, valid, half-swap-symmetric interface:
    the far endpoint is orientation-free, a port is a bound port in one order
    iff in the other ([is_bound_port_sym]), the wire partner of a bound port is
    the same in either order ([wire_partner_of_half_swap]), and the hand-off
    resolution is the same in either order ([handoff_branch_half_swap]). *)
Lemma resolve_wire_endpoint_ho_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (n : nat) (b : port_ref) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = resolve_wire_endpoint_ho A Ar N a2 a1 r n b.
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
  revert b.
  induction n as [| n' IH].
  - (* n = 0: both None. *)
    intro b. simpl. reflexivity.
  - (* n = S n' *)
    intro b.
    unfold resolve_wire_endpoint_ho. simpl.
    rewrite Hfa.
    destruct (far_endpoint A N b) as [e|].
    + (* far endpoint e *)
      (* Bridge the is_bound_port guards to the K K form (the hand-off branch
         keeps [Ar (snd)] so it matches [handoff_branch]). *)
      assert (Hbp_b : is_bound_port K (Ar (snd (ru_lhs r))) a1 a2 e = is_bound_port K K a1 a2 e).
      { rewrite Haa. reflexivity. }
      assert (Hbp2_b : is_bound_port K (Ar (snd (ru_lhs r))) a2 a1 e = is_bound_port K K a2 a1 e).
      { rewrite Haa. reflexivity. }
      rewrite Hbp_b, Hbp2_b.
      destruct (is_bound_port K K a1 a2 e) eqn:Hbp.
      * (* e a bound port *)
        assert (Hbp2 : is_bound_port K K a2 a1 e = true).
        { rewrite <- (is_bound_port_sym K a1 a2 e). exact Hbp. }
        rewrite Hbp2. simpl.
        destruct (wire_partner_of A Ar a1 a2 r e) as [e'|] eqn:Hwp.
        ** (* wire partner e' *)
           rewrite <- (wire_partner_of_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym e).
           rewrite Hwp. simpl.
           exact (IH e').
        ** (* no wire partner: hand-off branch *)
           rewrite <- (wire_partner_of_half_swap A Ar a1 a2 r Hlabel Hvalid Hsym e).
           rewrite Hwp. simpl.
           exact (handoff_branch_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym e).
      * (* e not a bound port: both Some e. *)
        assert (Hbp2 : is_bound_port K K a2 a1 e = false).
        { rewrite <- (is_bound_port_sym K a1 a2 e). exact Hbp. }
        rewrite Hbp2. simpl. reflexivity.
    + (* no far endpoint: both None *)
      simpl. reflexivity.
Qed.

(** Canonical form is idempotent: applying [canon] twice gives the same
    result as applying it once. *)
Lemma canon_idempotent (A : Type) (c : connection A) :
  canon_conn A (canon_conn A c) = canon_conn A c.
Proof.
  destruct c as [e1 e2].
  destruct e1 as [i | p].
  - (* e1 = EpBound i *)
    destruct e2 as [j | q].
    + (* (EpBound i, EpBound j) *)
      unfold canon_conn. simpl.
      destruct (i <=? j) eqn:Hle.
      * (* i <= j: resolve the if via Hle, both sides reduce to (EpBound i, EpBound j) *)
        cbn. rewrite Hle. cbn. reflexivity.
      * (* i > j: canon c = (EpBound j, EpBound i), a fixed point of canon *)
        cbn.
        assert (Hlt : j < i). { apply (proj1 (Nat.leb_gt i j)); exact Hle. }
        assert (Hji : j <=? i = true). { apply (proj2 (Nat.leb_le j i)); lia. }
        rewrite Hji. cbn. reflexivity.
    + (* (EpBound i, EpAgent q): canon c = c *)
      simpl. reflexivity.
  - (* e1 = EpAgent p *)
    destruct e2 as [j | q].
    + (* (EpAgent p, EpBound j): canon c = (EpBound j, EpAgent p) *)
      simpl. reflexivity.
    + (* (EpAgent p, EpAgent q): canon c = c *)
      simpl. reflexivity.
Qed.

(** A wire link is invariant under the half-swap of the orientation, up to
    canonical form of the connection: the positions are half-swapped
    ([wire_positions_sigma_canon]), the bound ports at the half-swapped
    positions are the same ([bound_port_of_pos_half_swap]), the resolved
    endpoints are the same ([resolve_wire_endpoint_ho_half_swap]), and the
    link is commutative ([mk_link_comm]). *)
Lemma wire_link_sigma_canon (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r)
      (c : connection A)
      (Hpos : forall i j, wire_positions A c = Some (i, j) ->
               i < 2 * Ar (fst (ru_lhs r)) /\ j < 2 * Ar (fst (ru_lhs r))) :
  wire_link A Ar N a1 a2 r c =
  wire_link A Ar N a2 a1 r (canon_conn A (sigma_conn A (Ar (fst (ru_lhs r))) c)).
Proof.
  set (K := Ar (fst (ru_lhs r))).
  assert (Haa : Ar (snd (ru_lhs r)) = K). { unfold K. rewrite Hlabel. reflexivity. }
  unfold wire_link.
  destruct (wire_positions A c) as [[i j]|] eqn:Hwp.
  - (* LHS: wire_positions A c = Some (i, j) *)
    destruct (wire_positions A (canon_conn A (sigma_conn A K c))) as [[i' j']|] eqn:Hwp2.
    + (* RHS: wire_positions A (canon (sigma c)) = Some (i', j') *)
      (* c = (EpBound i, EpBound j) *)
      assert (Hceq : c = (EpBound i, EpBound j)).
      { unfold wire_positions in Hwp.
        destruct c as [e1 e2]; destruct e1; destruct e2; simpl in Hwp; try discriminate Hwp.
        injection Hwp. intros. subst. reflexivity. }
      subst c.
      set (cs := canon_conn A (sigma_conn A K (EpBound i, EpBound j))).
      (* The positions (i', j') are the half-swapped positions of (i, j), up to order. *)
      assert (Hpos' : (i' = half_swap K i /\ j' = half_swap K j) \/
                     (i' = half_swap K j /\ j' = half_swap K i)).
      { exact (wire_positions_sigma_canon A K (EpBound i, EpBound j) cs
                i j i' j' Hwp Hwp2
                (eq_sym (canon_idempotent A (sigma_conn A K (EpBound i, EpBound j))))). }
      assert (Hposij : i < 2*K /\ j < 2*K). { exact (Hpos i j Hwp). }
      destruct Hpos' as [Hpos1|Hpos2].
      * (* (i', j') = (hs i, hs j): same order *)
        destruct Hpos1 as [Hi' Hj']. subst i' j'.
        assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
        rewrite Hfa, Haa.
        assert (Hbi : bound_port_of_pos K K a2 a1 (half_swap K i) = bound_port_of_pos K K a1 a2 i).
        { exact (bound_port_of_pos_half_swap K a1 a2 i (proj1 Hposij)). }
        assert (Hbj : bound_port_of_pos K K a2 a1 (half_swap K j) = bound_port_of_pos K K a1 a2 j).
        { exact (bound_port_of_pos_half_swap K a1 a2 j (proj2 Hposij)). }
        assert (Hri : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 i) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 i)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 i)). }
        assert (Hrj : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 j) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 j)). }
        rewrite Hbi, Hbj, Hri, Hrj.
        reflexivity.
      * (* (i', j') = (hs j, hs i): swapped order *)
        destruct Hpos2 as [Hi' Hj']. subst i' j'.
        assert (Hfa : Ar (fst (ru_lhs r)) = K). { unfold K. reflexivity. }
        rewrite Hfa, Haa.
        assert (Hbj : bound_port_of_pos K K a2 a1 (half_swap K j) = bound_port_of_pos K K a1 a2 j).
        { exact (bound_port_of_pos_half_swap K a1 a2 j (proj2 Hposij)). }
        assert (Hbi : bound_port_of_pos K K a2 a1 (half_swap K i) = bound_port_of_pos K K a1 a2 i).
        { exact (bound_port_of_pos_half_swap K a1 a2 i (proj1 Hposij)). }
        assert (Hrj : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 j) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 j)). }
        assert (Hri : resolve_wire_endpoint_ho A Ar N a2 a1 r (K + K) (bound_port_of_pos K K a1 a2 i) =
                      resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 i)).
        { symmetry. exact (resolve_wire_endpoint_ho_half_swap A Ar N a1 a2 r Hlabel Hvalid Hsym (K + K) (bound_port_of_pos K K a1 a2 i)). }
        rewrite Hbj, Hbi, Hrj, Hri.
        simpl.
        (* Now both sides are matches on the same two resolves, but in swapped order. *)
        destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 i)) as [qi|].
        ** destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)) as [qj|].
          *** simpl. rewrite mk_link_comm. reflexivity.
          *** simpl. reflexivity.
        ** destruct (resolve_wire_endpoint_ho A Ar N a1 a2 r (K + K) (bound_port_of_pos K K a1 a2 j)) as [qj|].
          *** simpl. reflexivity.
          *** simpl. reflexivity.
    + (* RHS: wire_positions A (canon (sigma c)) = None *)
      (* Impossible: c is a wire, so canon (sigma c) is also a wire. *)
      assert (Hw : is_wire_conn A c = true).
      { destruct (is_wire_conn A c) eqn:Hwic.
        - reflexivity.
        - apply (proj2 (wire_positions_none_iff_is_wire A c)) in Hwic.
          rewrite Hwic in Hwp. discriminate Hwp. }
      assert (Hw2 : is_wire_conn A (canon_conn A (sigma_conn A K c)) = true).
      { rewrite (is_wire_conn_canon A (sigma_conn A K c)).
        rewrite (is_wire_conn_sigma A K c).
        rewrite Hw. reflexivity. }
      apply (proj1 (wire_positions_none_iff_is_wire A (canon_conn A (sigma_conn A K c)))) in Hwp2.
      rewrite Hw2 in Hwp2. simpl in Hwp2. discriminate Hwp2.
  - (* LHS: wire_positions A c = None *)
    assert (Hnw : is_wire_conn A c = false).
    { exact (proj1 (wire_positions_none_iff_is_wire A c) Hwp). }
    assert (Hnw2 : is_wire_conn A (canon_conn A (sigma_conn A K c)) = false).
    { rewrite (is_wire_conn_canon A (sigma_conn A K c)).
      rewrite (is_wire_conn_sigma A K c).
      rewrite Hnw. reflexivity. }
    assert (Hwp2 : wire_positions A (canon_conn A (sigma_conn A K c)) = None).
    { exact (proj2 (wire_positions_none_iff_is_wire A (canon_conn A (sigma_conn A K c))) Hnw2). }
    rewrite Hwp2. simpl. reflexivity.
Qed.

(** [remove_dup_links] produces a list with no duplicates: each distinct link
    appears at most once in the result. *)
Lemma NoDup_remove_dup_links (ls : list (port_ref * port_ref)) :
  NoDup (remove_dup_links ls).
Proof.
  induction ls as [|h t IH]; simpl.
  - apply NoDup_nil.
  - set (E := existsb (fun y : port_ref * port_ref => link_eqb h y) (remove_dup_links t)).
    change (NoDup (if E then remove_dup_links t else h :: remove_dup_links t)).
    destruct E eqn:HEx.
    + (* h dropped as a duplicate: result = remove_dup_links t *)
      exact IH.
    + (* h kept: result = h :: remove_dup_links t *)
      apply NoDup_cons.
      * (* h not in remove_dup_links t *)
        intro Hhin.
        assert (Htrue : existsb (fun y : port_ref * port_ref => link_eqb h y) (remove_dup_links t) = true).
        { apply (proj2 (existsb_exists (fun y : port_ref * port_ref => link_eqb h y) (remove_dup_links t))).
          exists h. split; [exact Hhin | apply (proj2 (link_eqb_spec h h)); reflexivity]. }
        change (E = true) in Htrue.
        rewrite Htrue in HEx.
        discriminate HEx.
      * exact IH.
Qed.

(** Deduplication is stable under Permutation: two lists that are permutations
    deduplicate to lists that are permutations (each keeps one representative per
    equality class, and permutations have the same classes). *)
Lemma remove_dup_links_permutation (l1 l2 : list (port_ref * port_ref)) :
  Permutation l1 l2 -> Permutation (remove_dup_links l1) (remove_dup_links l2).
Proof.
  intro HP.
  apply NoDup_Permutation.
  - exact (NoDup_remove_dup_links l1).
  - exact (NoDup_remove_dup_links l2).
  - intro x. split.
    + intro H. apply (In_remove_dup_links x l1) in H.
      apply (Permutation_in x HP) in H.
      apply (In_In_remove_dup_links x l2). exact H.
    + intro H. apply (In_remove_dup_links x l2) in H.
      apply (Permutation_in x (Permutation_sym HP)) in H.
      apply (In_In_remove_dup_links x l1). exact H.
Qed.

(** [flat_map] respects pointwise equality on the elements of the list: if [f]
    and [g] agree on every element of [l], then [flat_map f l = flat_map g l]. *)
Lemma flat_map_ext_In (A B : Type) (f g : A -> list B) (l : list A) :
  (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
Proof.
  intro Hfg. induction l as [|h t IH]; simpl.
  - reflexivity.
  - assert (Hh : f h = g h). { apply Hfg. exact (or_introl eq_refl). }
    rewrite Hh.
    apply (f_equal (fun x : list B => g h ++ x)).
    apply IH.
    intro a. intro Hat.
    apply Hfg. exact (or_intror Hat).
Qed.

(** The wire links are invariant under the orientation swap, up to Permutation:
    the [flat_map] over [ru_conn r] is reindexed by [σ] pointwise
    ([wire_link_sigma_canon]), the [σ]-reindexed connection list is permuted with
    the canonical one ([conn_half_sym]), canonicalization preserves each link
    ([wire_link_canon_inv]), and deduplication is Permutation-stable
    ([remove_dup_links_permutation]). *)
Lemma wire_links_half_swap (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hlabel : fst (ru_lhs r) = snd (ru_lhs r))
      (Hvalid : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hsym : conn_half_sym A Ar r) :
  Permutation (wire_links A Ar N a1 a2 r) (wire_links A Ar N a2 a1 r).
Proof.
  set (K := Ar (fst (ru_lhs r))).
  set (f1 := fun c : connection A => match wire_link A Ar N a1 a2 r c with None => nil | Some l => l :: nil end).
  set (f2 := fun c : connection A => match wire_link A Ar N a2 a1 r c with None => nil | Some l => l :: nil end).
  set (sg := fun c : connection A => canon_conn A (sigma_conn A K c)).
  change (Permutation (remove_dup_links (flat_map f1 (ru_conn r))) (remove_dup_links (flat_map f2 (ru_conn r)))).
  apply (remove_dup_links_permutation (flat_map f1 (ru_conn r)) (flat_map f2 (ru_conn r))).
  (* H1: flat_map f1 (ru_conn r) = flat_map f2 (map sg (ru_conn r)) *)
  assert (H1 : flat_map f1 (ru_conn r) = flat_map f2 (map sg (ru_conn r))).
  { assert (H1a : flat_map f1 (ru_conn r) = flat_map (fun c => f2 (sg c)) (ru_conn r)).
    { apply (flat_map_ext_In _ _ f1 (fun c => f2 (sg c)) (ru_conn r)).
      intro c. intro Hc_in.
      (* The wire positions of c lie in the boundary range (conn_valid). *)
      assert (Hpos_c : forall i j, wire_positions A c = Some (i, j) -> i < 2*K /\ j < 2*K).
      { intro i. intro j. intro Hwp.
        assert (Hcc : conn_contains_bound A c i = true /\ conn_contains_bound A c j = true).
        { exact (wire_positions_contains A c i j Hwp). }
        assert (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid c Hc_in i (proj1 Hcc)). }
        assert (Hj : j < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
        { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hvalid c Hc_in j (proj2 Hcc)). }
        assert (Hsum : Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)) = 2*K).
        { unfold K. rewrite Hlabel. lia. }
        rewrite Hsum in Hi, Hj.
        split; assumption. }
      change (match wire_link A Ar N a1 a2 r c with None => nil | Some l => l :: nil end =
              match wire_link A Ar N a2 a1 r (sg c) with None => nil | Some l => l :: nil end).
      rewrite (wire_link_sigma_canon A Ar N a1 a2 r Hlabel Hvalid Hsym c Hpos_c).
      reflexivity. }
    rewrite H1a.
    exact (flat_map_comp _ _ _ f2 sg (ru_conn r)). }
  (* H3: flat_map f2 (map (canon_conn A) (ru_conn r)) = flat_map f2 (ru_conn r) *)
  assert (H3 : flat_map f2 (map (canon_conn A) (ru_conn r)) = flat_map f2 (ru_conn r)).
  { rewrite <- (flat_map_comp _ _ _ f2 (canon_conn A) (ru_conn r)).
    apply (flat_map_ext_In _ _ (fun c => f2 (canon_conn A c)) f2 (ru_conn r)).
    intro c. intro Hc_in.
    change (match wire_link A Ar N a2 a1 r (canon_conn A c) with None => nil | Some l => l :: nil end =
            match wire_link A Ar N a2 a1 r c with None => nil | Some l => l :: nil end).
    rewrite (wire_link_canon_inv A Ar N a2 a1 r c).
    reflexivity. }
  (* H2: the sigma-reindexed and canonical connection lists give permuted flat_maps *)
  assert (H2 : Permutation (flat_map f2 (map sg (ru_conn r))) (flat_map f2 (map (canon_conn A) (ru_conn r)))).
  { exact (Permutation_flat_map f2 Hsym). }
  rewrite H1, <- H3.
  exact H2.
Qed.

(** Every link produced by [splice_links] is already in canonical ([mk_link])
    orientation — the first two segments are built from [mk_link] and the wire
    segment is canonical ([wire_link_canonical]) — so re-canonicalizing the list
    is the identity. *)
Lemma splice_links_canonical (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) :
  map (fun l => mk_link (fst l) (snd l)) (splice_links A Ar N a1 a2 r) = splice_links A Ar N a1 a2 r.
Proof.
  rewrite <- map_id.
  apply (map_ext_in (fun l => mk_link (fst l) (snd l)) (fun l => l) (splice_links A Ar N a1 a2 r)).
  intro l. intro Hl.
  unfold splice_links in Hl.
  set (P1 := map (fun l => mk_link (fst (rewire_link A Ar N a1 a2 r l)) (snd (rewire_link A Ar N a1 a2 r l))) (filter (fun l => negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound A Ar a1 a2 r l)) (nt_links N))).
  set (P2 := map (fun l => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r))).
  set (P3 := wire_links A Ar N a1 a2 r).
  change (In l (P1 ++ P2 ++ P3)) in Hl.
  apply (in_app_or P1 (P2 ++ P3) l) in Hl.
  destruct Hl as [Hl1 | Hl23].
  - (* In l P1: l = mk_link _ _ for some rewired link *)
    apply (proj1 (in_map_iff (fun l' => mk_link (fst (rewire_link A Ar N a1 a2 r l')) (snd (rewire_link A Ar N a1 a2 r l'))) (filter (fun l => negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound A Ar a1 a2 r l)) (nt_links N)) l)) in Hl1.
    destruct Hl1 as [l' [Hleq Hl'in]].
    subst l.
    exact (mk_link_idempotent (fst (rewire_link A Ar N a1 a2 r l')) (snd (rewire_link A Ar N a1 a2 r l'))).
  - (* In l (P2 ++ P3) *)
    apply (in_app_or P2 P3 l) in Hl23.
    destruct Hl23 as [Hl2 | Hl3].
    + (* In l P2: l = mk_link _ _ for some freshened RHS link *)
      apply (proj1 (in_map_iff (fun l' => mk_link (freshen_pr A N (fst l')) (freshen_pr A N (snd l'))) (nt_links (ru_rhs r)) l)) in Hl2.
      destruct Hl2 as [l' [Hleq Hl'in]].
      subst l.
      exact (mk_link_idempotent (freshen_pr A N (fst l')) (freshen_pr A N (snd l'))).
    + (* In l P3: l is a materialized wire link, hence canonical *)
      unfold P3 in Hl3.
      set (L := flat_map (fun c => match wire_link A Ar N a1 a2 r c with None => nil | Some l' => l' :: nil end) (ru_conn r)).
      change (In l (remove_dup_links L)) in Hl3.
      apply (In_remove_dup_links l L) in Hl3.
      apply (proj1 (in_flat_map (fun c => match wire_link A Ar N a1 a2 r c with None => nil | Some l' => l' :: nil end) (ru_conn r) l)) in Hl3.
      destruct Hl3 as [c [Hc Hwc]].
      assert (Hwl : wire_link A Ar N a1 a2 r c = Some l).
      { change (In l (match wire_link A Ar N a1 a2 r c with None => nil | Some l' => l' :: nil end)) in Hwc.
        destruct (wire_link A Ar N a1 a2 r c) as [l'|].
        - simpl in Hwc.
          destruct Hwc as [Hleq | Hnil].
          + subst l. reflexivity.
          + inversion Hnil.
        - simpl in Hwc. inversion Hwc. }
      exact (eq_sym (wire_link_canonical A Ar N a1 a2 r c l Hwl)).
Qed.


