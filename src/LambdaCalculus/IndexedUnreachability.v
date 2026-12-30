(**
 * IndexedUnreachability — the unreachability invariant for the indexed
 * replicator system.
 *
 * The [rule_id_id] dispatcher checks full-tag equality before it
 * annihilates, so the invariant proved here is not load-bearing for
 * correctness: a same-level, different-delta [ID--ID] pair, were one
 * ever active, would replicate rather than annihilate, and the
 * simulation results do not depend on the pair never occurring.
 * The invariant is proved anyway because it records the reachable-net
 * structure that the encoding actually produces: equal levels among
 * active [ID] agents always come with equal deltas, and every
 * reachable [ID] tag has level at least 1 and deltas at least -1
 * (hence, in particular, level at least 0).
 *
 * The invariant is the conjunction [idx_good] of three parts:
 *
 *   * [idx_agent_bounds] — the inductive bound form.  The weaker
 *     [0 <= l] alone is not inductive: a level-0 tag with delta -1
 *     used as the higher tag of a distinct [ID--ID] step produces a
 *     replica at level -1.  With [1 <= l] and [-1 <= d_i], a replica
 *     at [l_hi + d_lo] stays at least 1 once the higher level is at
 *     least one above the lower one.
 *   * [idx_active_ok] — an active [ID--ID] pair whose levels agree
 *     has equal deltas (hence equal full tags).
 *   * [idx_exposed_ok] — the one-step lookahead that makes
 *     [idx_active_ok] inductive.  A fresh agent produced by a step
 *     becomes active with the far endpoint [e] of a redex auxiliary
 *     link; [idx_active_ok] for the new pair is exactly the
 *     statement that the far endpoint's tag is constrained by the
 *     redex tags, which is what [idx_exposed_ok] records for the
 *     distinct [ID--ID] case (lo-side and hi-side) and for the
 *     [IA--ID] case.
 *
 * Strengthening (S6b retry): [idx_good'] adds two wire-entry clauses
 * to [idx_good] — [idx_auxaux_ok] (Tier 1: an auxiliary--auxiliary
 * link between the two sides of an active [ID--ID] pair constrains
 * the deltas) and [idx_auxaux_wire_ok] with its equal-tag variant
 * [idx_auxaux_wire_id_ok] (Tier 2: the same constraint for the
 * far endpoints of an [IA--IA] wire step).  The base case
 * [idx_good'_encode] and the transfer [idx_good'_net_iso] are
 * proved.  Preservation is not: [probe97_C] satisfies [idx_good']
 * yet its [IA--IA] [raw_splice] materializes a bad active
 * [ID--ID] pair ([probe97_C_good'], [probe97_C_step_bad];
 * [probe97_C] is a genuine step source:
 * [probe97_C_well_formed], [probe97_C_active_pair],
 * [probe97_C_rule]).  Tier 1 + Tier 2 as stated therefore do not
 * make [idx_active_ok] inductive.
 *
 * Tier 3 attempt (S6b): [idx_good''] adds the wire-exposure
 * clauses [idx_auxaux_wire_exposure] and its equal-tag variant
 * [idx_auxaux_wire_exposure_id], with no auxiliary link required
 * between the far endpoints.  The [IA--IA] clause excludes
 * [probe97_C] ([probe97_C_not_auxaux_wire_exposure]) and holds
 * on the encodings sampled in the pilot, and
 * [idx_good''_net_iso] is proved.  But the level-equation form
 * of the [IA--IA] clause does not make [idx_active_ok]
 * inductive either: [probe97_D] ([ID 6 2 0] / [ID 6 3 0] wired
 * at port [1]) satisfies [idx_good''] ([probe97_D_good'']) yet
 * its [IA--IA] step materializes the bad pair
 * ([probe97_D_step_bad], [probe97_D_step_not_good'']).  A wire
 * materializes the original levels, so the equality relevant
 * to the new pair is [l = l'], not a shifted equation; the
 * pinned Tier 3 shape must be revised before [idx_reachable_good]
 * can be proved by universal preservation.
 *
 * Pilot hunt (before any proof): a [Compute] stepper firing the
 * first correctly oriented active pair (both orientations tried,
 * via [raw_splice] and [idx_rules]) was run for 11 steps on eight
 * small terms, including duplicating and nested-duplicating
 * encodings.  No equal-level, different-delta active [ID--ID] pair
 * and no out-of-bounds [ID] tag was found, consistent with the
 * invariant.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.INet.Step.
Require Import LamaGraph.INet.Splice.
Require Import LamaGraph.INet.SpliceProps.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.SpliceLookup.
Require Import LamaGraph.INet.Freshen.
Require Import LamaGraph.INet.WireResolve.
Require Import LamaGraph.INet.WireResolveProps.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.IndexedAgents.
Require Import LamaGraph.LambdaCalculus.IndexedEncode.

Open Scope type_scope.
Open Scope nat_scope.

(**************************************************************************)
(** ** The invariant *)

(** Every [ID] tag occurring in [N] has level at least 1 and both
    deltas at least -1. *)
Definition idx_agent_bounds (N : Net idx_agent) : Prop :=
  forall a l d1 d2, agent_label idx_agent N a = Some (ID l d1 d2) ->
    (1 <= l)%Z /\ (-1 <= d1)%Z /\ (-1 <= d2)%Z.

(** An active [ID--ID] pair with equal levels has equal deltas. *)
Definition idx_active_ok (N : Net idx_agent) : Prop :=
  forall a b l d1 d2 l' d1' d2',
    is_active_pair idx_agent idx_arity N a b ->
    agent_label idx_agent N a = Some (ID l d1 d2) ->
    agent_label idx_agent N b = Some (ID l' d1' d2') ->
    l = l' -> d1 = d1' /\ d2 = d2'.

(** One-step lookahead for [ID] agents exposed at auxiliary ports of
    redex agents.  The first two conjuncts concern a distinct
    [ID--ID] pair in lo/hi order ([a] is the lexicographically
    smaller tag, [b] the larger): an auxiliary link of the lo agent
    to the main port of an [ID] agent [e] forces [e]'s tag to be
    exactly the replica tag that the step would create on that
    branch, and an auxiliary link of the hi agent to [e] forces
    [e]'s tag to be exactly the lo tag.  The third conjunct concerns
    an [IA--ID] pair: an auxiliary link of the [IA] agent to an
    [ID] agent [e] whose level equals the [ID] agent's level forces
    [e]'s tag to equal the [ID] agent's tag (the [ID] copies created
    by the step carry exactly that tag). *)
Definition idx_exposed_ok (N : Net idx_agent) : Prop :=
  (forall a b l d1 d2 l' d1' d2' i e l'' d1'' d2'',
     is_active_pair idx_agent idx_arity N a b ->
     agent_label idx_agent N a = Some (ID l d1 d2) ->
     agent_label idx_agent N b = Some (ID l' d1' d2') ->
     idx_tag_eqb l d1 d2 l' d1' d2' = false ->
     idx_tag_lt l d1 d2 l' d1' d2' = true ->
     (1 <= i)%nat -> (i <= 2)%nat ->
     has_link idx_agent N (a, i) (e, 0) ->
     agent_label idx_agent N e = Some (ID l'' d1'' d2'') ->
     l'' = (l' + (match i with | 1%nat => d1 | _ => d2 end))%Z /\
     d1'' = d1' /\ d2'' = d2') /\
  (forall a b l d1 d2 l' d1' d2' j e l'' d1'' d2'',
     is_active_pair idx_agent idx_arity N a b ->
     agent_label idx_agent N a = Some (ID l d1 d2) ->
     agent_label idx_agent N b = Some (ID l' d1' d2') ->
     idx_tag_eqb l d1 d2 l' d1' d2' = false ->
     idx_tag_lt l d1 d2 l' d1' d2' = true ->
     (1 <= j)%nat -> (j <= 2)%nat ->
     has_link idx_agent N (b, j) (e, 0) ->
     agent_label idx_agent N e = Some (ID l'' d1'' d2'') ->
     l'' = l /\ d1'' = d1 /\ d2'' = d2) /\
  (forall a b l d1 d2 i e l'' d1'' d2'',
     is_active_pair idx_agent idx_arity N a b ->
     agent_label idx_agent N a = Some IA ->
     agent_label idx_agent N b = Some (ID l d1 d2) ->
     (1 <= i)%nat -> (i <= 2)%nat ->
     has_link idx_agent N (a, i) (e, 0) ->
     agent_label idx_agent N e = Some (ID l'' d1'' d2'') ->
     l = l'' -> l = l'' /\ d1 = d1'' /\ d2 = d2'').

(** The full reachable-net invariant. *)
Definition idx_good (N : Net idx_agent) : Prop :=
  idx_agent_bounds N /\ idx_active_ok N /\ idx_exposed_ok N.

(** Tier 1 (S6b retry, global analysis): the active-pair aux--aux
    clause.  When an active [ID--ID] pair is joined by an auxiliary
    link, a distinct-tag step rewires that link to the main ports of
    a fresh replica and a fresh lower copy; the replica's level is
    [hi_l + lo_d_i], so the fresh pair is active at equal level
    exactly when [hi_l + lo_d_i = lo_l].  [idx_active_ok] of the
    spliced net in that case needs the two deltas to agree, which is
    what this clause records for the pre-existing aux--aux link.
    Only the lower agent's aux port [i] enters the level equation,
    since only the lower delta shifts the replica level. *)
Definition idx_auxaux_ok (N : Net idx_agent) : Prop :=
  forall a b l d1 d2 l' d1' d2' i j,
    is_active_pair idx_agent idx_arity N a b ->
    agent_label idx_agent N a = Some (ID l d1 d2) ->
    agent_label idx_agent N b = Some (ID l' d1' d2') ->
    idx_tag_eqb l d1 d2 l' d1' d2' = false ->
    idx_tag_lt l d1 d2 l' d1' d2' = true ->
    (1 <= i)%nat -> (i <= 2)%nat ->
    (1 <= j)%nat -> (j <= 2)%nat ->
    has_link idx_agent N (a, i) (b, j) ->
    (l' + (match i with | 1%nat => d1 | _ => d2 end))%Z = l ->
    d1 = d1' /\ d2 = d2'.

(** Tier 2 (S6b retry, global analysis): the wire-entry companion of
    Tier 1.  A wire (annihilation) step materializes a main--main
    link between the far endpoints of the two wired auxiliary ports
    of the fired pair.  If the two far endpoints [x] and [y] are
    [ID] agents already joined by an auxiliary link, the spliced net
    has an active pair carrying that auxiliary link, so Tier 1 of
    the spliced net is exactly the statement this clause records
    for the pre-step net: [x] and [y] main-exposed to the two wired
    auxiliary ports (the same index [i]) of a common active
    annihilation pair, with the level equation at [x]'s auxiliary
    port [p].  The fired pair is an [IA--IA] pair here; the
    equal-tag [ID--ID] annihilation case is the separate variant
    [idx_auxaux_wire_id_ok] below. *)
Definition idx_auxaux_wire_ok (N : Net idx_agent) : Prop :=
  forall x y l d1 d2 l' d1' d2' p q a b i,
    agent_label idx_agent N x = Some (ID l d1 d2) ->
    agent_label idx_agent N y = Some (ID l' d1' d2') ->
    idx_tag_eqb l d1 d2 l' d1' d2' = false ->
    idx_tag_lt l d1 d2 l' d1' d2' = true ->
    (1 <= p)%nat -> (p <= 2)%nat ->
    (1 <= q)%nat -> (q <= 2)%nat ->
    has_link idx_agent N (x, p) (y, q) ->
    is_active_pair idx_agent idx_arity N a b ->
    agent_label idx_agent N a = Some IA ->
    agent_label idx_agent N b = Some IA ->
    (1 <= i)%nat -> (i <= 2)%nat ->
    ((has_link idx_agent N (x, 0) (a, i) /\ has_link idx_agent N (y, 0) (b, i)) \/
     (has_link idx_agent N (x, 0) (b, i) /\ has_link idx_agent N (y, 0) (a, i))) ->
    (l' + (match p with | 1%nat => d1 | _ => d2 end))%Z = l ->
    d1 = d1' /\ d2 = d2'.

(** The equal-tag [ID--ID] annihilation variant of Tier 2: the same
    wire-entry statement, with the fired pair two [ID] agents of
    equal full tag (the annihilation case of [rule_id_id], whose
    wire materialization creates the active pair carrying a
    pre-existing auxiliary link, exactly as for [IA--IA]).  The
    frozen Tier 2 above covers the [IA--IA] fired pair; this variant
    is the annihilation companion for the [ID--ID] fired pair. *)
Definition idx_auxaux_wire_id_ok (N : Net idx_agent) : Prop :=
  forall x y l d1 d2 l' d1' d2' p q a b i la da1 da2,
    agent_label idx_agent N x = Some (ID l d1 d2) ->
    agent_label idx_agent N y = Some (ID l' d1' d2') ->
    idx_tag_eqb l d1 d2 l' d1' d2' = false ->
    idx_tag_lt l d1 d2 l' d1' d2' = true ->
    (1 <= p)%nat -> (p <= 2)%nat ->
    (1 <= q)%nat -> (q <= 2)%nat ->
    has_link idx_agent N (x, p) (y, q) ->
    is_active_pair idx_agent idx_arity N a b ->
    agent_label idx_agent N a = Some (ID la da1 da2) ->
    agent_label idx_agent N b = Some (ID la da1 da2) ->
    (1 <= i)%nat -> (i <= 2)%nat ->
    ((has_link idx_agent N (x, 0) (a, i) /\ has_link idx_agent N (y, 0) (b, i)) \/
     (has_link idx_agent N (x, 0) (b, i) /\ has_link idx_agent N (y, 0) (a, i))) ->
    (l' + (match p with | 1%nat => d1 | _ => d2 end))%Z = l ->
    d1 = d1' /\ d2 = d2'.

(** The strengthened reachable-net invariant of the S6b retry:
    [idx_good] plus the Tier 1 aux--aux clause and its Tier 2
    wire-entry companions (the [IA--IA] and the equal-tag
    [ID--ID] annihilation variants). *)
Definition idx_good' (N : Net idx_agent) : Prop :=
  idx_good N /\ idx_auxaux_ok N /\ idx_auxaux_wire_ok N /\
  idx_auxaux_wire_id_ok N.

(** Tier 3 (S6b, wire-exposure): the [IA--IA] wire-entry clause
    without an auxiliary link between the far endpoints.  A wire
    (annihilation) step materializes a main--main link between the
    far endpoints [x] and [y] of the two wired auxiliary ports
    [(a, i)] and [(b, i)] of an active [IA--IA] pair.  If [x] and [y]
    are [ID] agents, the spliced net has an active [ID--ID] pair
    [x]--[y]; when the level equation at the wired port [i] holds
    ([y]'s level plus [x]'s delta at [i] is [x]'s level, the
    replica-level equation of a distinct [ID--ID] step at [x]'s
    port), the deltas must agree.  Unlike Tier 2, no auxiliary link
    between [x] and [y] is required: [probe97_C] satisfies Tiers 1
    and 2 yet its wire step materializes a bad active pair, and
    this clause excludes [probe97_C] (see
    [probe97_C_not_auxaux_wire_exposure]). *)
Definition idx_auxaux_wire_exposure (N : Net idx_agent) : Prop :=
  forall x y l d1 d2 l' d1' d2' a b i,
    agent_label idx_agent N x = Some (ID l d1 d2) ->
    agent_label idx_agent N y = Some (ID l' d1' d2') ->
    idx_tag_eqb l d1 d2 l' d1' d2' = false ->
    idx_tag_lt l d1 d2 l' d1' d2' = true ->
    is_active_pair idx_agent idx_arity N a b ->
    agent_label idx_agent N a = Some IA ->
    agent_label idx_agent N b = Some IA ->
    (1 <= i)%nat -> (i <= 2)%nat ->
    ((has_link idx_agent N (x, 0) (a, i) /\ has_link idx_agent N (y, 0) (b, i)) \/
     (has_link idx_agent N (x, 0) (b, i) /\ has_link idx_agent N (y, 0) (a, i))) ->
    (l' + (match i with | 1%nat => d1 | _ => d2 end))%Z = l ->
    d1 = d1' /\ d2 = d2'.

(** The equal-tag [ID--ID] annihilation variant of Tier 3: the same
    wire-exposure statement, with the fired pair two [ID] agents of
    equal full tag (so [idx_tag_eqb] of the fired pair is [true]).
    The wire joins [x] and [y] directly, so the conclusion is
    [idx_active_ok] for the resulting pair: equal levels force
    equal deltas, with no level equation at [i]. *)
Definition idx_auxaux_wire_exposure_id (N : Net idx_agent) : Prop :=
  forall x y l d1 d2 l' d1' d2' a b i la da1 da2,
    agent_label idx_agent N x = Some (ID l d1 d2) ->
    agent_label idx_agent N y = Some (ID l' d1' d2') ->
    is_active_pair idx_agent idx_arity N a b ->
    agent_label idx_agent N a = Some (ID la da1 da2) ->
    agent_label idx_agent N b = Some (ID la da1 da2) ->
    (1 <= i)%nat -> (i <= 2)%nat ->
    ((has_link idx_agent N (x, 0) (a, i) /\ has_link idx_agent N (y, 0) (b, i)) \/
     (has_link idx_agent N (x, 0) (b, i) /\ has_link idx_agent N (y, 0) (a, i))) ->
    l = l' -> d1 = d1' /\ d2 = d2'.

(** The Tier 3 strengthened invariant: [idx_good'] plus the two
    wire-exposure clauses. *)
Definition idx_good'' (N : Net idx_agent) : Prop :=
  idx_good' N /\ idx_auxaux_wire_exposure N /\
  idx_auxaux_wire_exposure_id N.

(** The unshifted wire-exposure equality clause (approach 4, S6b):
    the [IA--IA] wire-entry clause with the level equation replaced
    by the unshifted equality [l = l'] and the lexicographic
    premises dropped.  A wire materializes a main--main link between
    the far endpoints [x] and [y] of the two wired auxiliary ports
    [(a, i)] and [(b, i)] of an active [IA--IA] pair, preserving the
    endpoints' original tags: the new active pair is bad exactly
    when [l = l'] with different deltas, so the equality relevant
    to the new pair is [l = l'], not a shifted equation.  [wire_conn]
    pairs boundary positions [0] with [2] and [1] with [3] (the two
    auxiliary ports of [a] with the corresponding auxiliary ports of
    [b]), so the two exposures share the index [i].  This clause
    excludes both [probe97_C] ([ID 6 0 0] / [ID 6 1 0]) and
    [probe97_D] ([ID 6 2 0] / [ID 6 3 0]), which the shifted Tier 3
    clause misses. *)
Definition idx_auxaux_wire_exposure_eq (N : Net idx_agent) : Prop :=
  forall x y l d1 d2 l' d1' d2' a b i,
    agent_label idx_agent N x = Some (ID l d1 d2) ->
    agent_label idx_agent N y = Some (ID l' d1' d2') ->
    is_active_pair idx_agent idx_arity N a b ->
    agent_label idx_agent N a = Some IA ->
    agent_label idx_agent N b = Some IA ->
    (1 <= i)%nat -> (i <= 2)%nat ->
    ((has_link idx_agent N (x, 0) (a, i) /\ has_link idx_agent N (y, 0) (b, i)) \/
     (has_link idx_agent N (x, 0) (b, i) /\ has_link idx_agent N (y, 0) (a, i))) ->
    l = l' -> d1 = d1' /\ d2 = d2'.

(** The approach-4 strengthened invariant: [idx_good'] plus the
    unshifted equality wire-exposure clause and the equal-tag
    [ID--ID] wire-exposure clause.  The shifted Tier 3 clause
    [idx_auxaux_wire_exposure] is not included: it is not implied
    by the new pair's level equality and is not needed for the
    wire step, whose materialized pair carries the original
    levels. *)
Definition idx_good''' (N : Net idx_agent) : Prop :=
  idx_good' N /\ idx_auxaux_wire_exposure_eq N /\
  idx_auxaux_wire_exposure_id N.

(** The non-negativity corollary of [idx_agent_bounds]: reachable
    [ID] levels are at least 0. *)
Lemma idx_agent_bounds_nonneg : forall N a l d1 d2,
  idx_agent_bounds N ->
  agent_label idx_agent N a = Some (ID l d1 d2) -> (0 <= l)%Z.
Proof.
  intros N a l d1 d2 Hb Hla.
  destruct (Hb a l d1 d2 Hla) as [Hl _]. lia.
Qed.

(**************************************************************************)
(** ** Tag bounds of built trees *)

(** A label lookup in a [build_tree_aux] node net is either the root
    agent or a lookup in one of the two subtrees. *)
Lemma tree_node_label_cases : forall (left right : TreeRes) (start lvl : nat) (a : nat) (l d1 d2 : Z),
  agent_label idx_agent (mkNet ((start, ID (Z.of_nat (lvl + 1)) (tree_res_delta left lvl) (tree_res_delta right lvl)) :: nt_agents (tree_res_net left) ++ nt_agents (tree_res_net right)) nil) a = Some (ID l d1 d2) ->
  (a = start /\ l = Z.of_nat (lvl + 1) /\ d1 = tree_res_delta left lvl /\ d2 = tree_res_delta right lvl) \/
  agent_label idx_agent (tree_res_net left) a = Some (ID l d1 d2) \/
  agent_label idx_agent (tree_res_net right) a = Some (ID l d1 d2).
Proof.
  intros left right start lvl a l d1 d2 H.
  unfold agent_label in H. simpl in H.
  destruct (Nat.eqb start a) eqn:E.
  - apply (Nat.eqb_eq start a) in E. subst a. simpl in H.
    injection H as Hd2 Hd1 Hl.
    subst l d1 d2.
    left. repeat split; reflexivity.
  - apply (Nat.eqb_neq start a) in E.
    rewrite agent_label_lookup_app_g in H.
    destruct (agent_label_lookup idx_agent a (nt_agents (tree_res_net left))) as [la|] eqn:HL.
    + simpl in H.
      injection H as Hla.
      subst la. right. left.
      unfold agent_label. exact HL.
    + simpl in H. right. right.
      unfold agent_label. exact H.
Qed.

(** A child delta of a built tree is at least -1: a node child
    contributes 0, and a leaf occurrence [o] contributes
    [Z.of_nat o - Z.of_nat (lvl + 1)] with [lvl <= o]. *)
Lemma tree_res_delta_bounds : forall fuel occs start lvl,
  (forall o, In o occs -> (lvl <= o)%nat) ->
  (1 <= length occs)%nat -> (length occs <= fuel)%nat ->
  (-1 <= tree_res_delta (build_tree_aux fuel occs start lvl) lvl)%Z.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl Hge H1 Hle.
  - lia.
  - destruct occs as [| o [| o2 rest]].
    + simpl in H1. lia.
    + simpl. assert (HleZ : (Z.of_nat lvl <= Z.of_nat o)%Z).
      { apply Nat2Z.inj_le. apply (Hge o). left. reflexivity. }
      assert (Hadd : Z.of_nat (lvl + 1) = (Z.of_nat lvl + 1)%Z).
      { rewrite Nat2Z.inj_add. simpl. lia. }
      lia.
    + pose proof (build_tree_aux_spec (S fuel') (o :: o2 :: rest) start lvl H1 Hle) as Hspec.
      destruct (build_tree_aux (S fuel') (o :: o2 :: rest) start lvl) eqn:Eres.
      * destruct Hspec as [Hlen1 _]. simpl in Hlen1. lia.
      * simpl. lia.
Qed.

(** Every [ID] agent of a built tree has level [Z.of_nat (lvl + 1)]
    and deltas at least -1. *)
Lemma build_tree_aux_tag_bounds : forall fuel occs start lvl,
  (forall o, In o occs -> (lvl <= o)%nat) ->
  (1 <= length occs)%nat -> (length occs <= fuel)%nat ->
  forall a l d1 d2,
    agent_label idx_agent (tree_res_net (build_tree_aux fuel occs start lvl)) a = Some (ID l d1 d2) ->
    (1 <= l)%Z /\ (-1 <= d1)%Z /\ (-1 <= d2)%Z.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl Hge H1 Hle a l d1 d2 H.
  - lia.
  - destruct occs as [| o [| o2 rest]].
    + simpl in H1. lia.
    + simpl in H. discriminate H.
    + assert (Hlen2 : (2 <= length (o :: o2 :: rest))%nat) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux] in H. rewrite Hsplit in H. cbn in H.
      remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Eleft.
      remember (build_tree_aux fuel' hi (tree_res_next left (S start)) lvl) as right eqn:Eright.
      assert (H' : agent_label idx_agent (mkNet ((start, ID (Z.of_nat (lvl + 1)) (tree_res_delta left lvl) (tree_res_delta right lvl)) :: nt_agents (tree_res_net left) ++ nt_agents (tree_res_net right)) nil) a = Some (ID l d1 d2)).
      { exact H. }
      clear H.
      assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2).
      { pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hhi_len : length hi = length (o :: o2 :: rest) - length (o :: o2 :: rest) / 2).
      { pose proof (split_half_snd_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hlo1 : (1 <= length lo)%nat).
      { rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
      assert (Hhi1 : (1 <= length hi)%nat).
      { rewrite Hhi_len. pose proof (div2_ge_1 (length (o :: o2 :: rest)) Hlen2) as Hg.
        pose proof (Nat.div_mod_eq (length (o :: o2 :: rest)) 2) as Hdm.
        pose proof (Nat.mod_upper_bound (length (o :: o2 :: rest)) 2 ltac:(discriminate)) as Hb. lia. }
      assert (Hlo_fuel : (length lo <= fuel')%nat).
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hhi_fuel : (length hi <= fuel')%nat).
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hge_lo : forall o0, In o0 lo -> (lvl <= o0)%nat).
      { intros o0 Ho.
        apply (Hge o0).
        pose proof (split_half_app nat (o :: o2 :: rest)) as Happ.
        rewrite Hsplit in Happ.
        rewrite <- Happ. apply in_or_app. left. exact Ho. }
      assert (Hge_hi : forall o0, In o0 hi -> (lvl <= o0)%nat).
      { intros o0 Ho.
        apply (Hge o0).
        pose proof (split_half_app nat (o :: o2 :: rest)) as Happ.
        rewrite Hsplit in Happ.
        rewrite <- Happ. apply in_or_app. right. exact Ho. }
      destruct (tree_node_label_cases left right start lvl a l d1 d2 H') as [[Ha [Hl [Hd1 Hd2]]] | [Hleft | Hright]].
      * subst l d1 d2.
        assert (Hlev : (1 <= Z.of_nat (lvl + 1))%Z).
        { change (Z.of_nat 1 <= Z.of_nat (lvl + 1))%Z.
          apply Nat2Z.inj_le. lia. }
        split. { exact Hlev. }
        split.
        -- rewrite Eleft.
           exact (tree_res_delta_bounds fuel' lo (S start) lvl Hge_lo Hlo1 Hlo_fuel).
        -- rewrite Eright.
           exact (tree_res_delta_bounds fuel' hi (tree_res_next left (S start)) lvl Hge_hi Hhi1 Hhi_fuel).
      * rewrite Eleft in Hleft.
        exact (IH lo (S start) lvl Hge_lo Hlo1 Hlo_fuel a l d1 d2 Hleft).
      * rewrite Eright in Hright.
        exact (IH hi (tree_res_next left (S start)) lvl Hge_hi Hhi1 Hhi_fuel a l d1 d2 Hright).
Qed.

(**************************************************************************)
(** ** Encode bounds *)

(** Label lookups commute with the encoding constructors. *)
Lemma label_add_link : forall (N : Net idx_agent) (l : port_ref * port_ref) (a : nat),
  agent_label idx_agent (idx_add_link N l) a = agent_label idx_agent N a.
Proof. intros. reflexivity. Qed.

Lemma label_add_agent_self : forall (N : Net idx_agent) (a : nat) (lbl : idx_agent),
  agent_label idx_agent (idx_add_agent N a lbl) a = Some lbl.
Proof.
  intros N a lbl. rewrite idx_add_agent_g_eq.
  exact (agent_label_add_agent_g_self idx_agent N a lbl).
Qed.

Lemma label_add_agent_ne : forall (N : Net idx_agent) (a0 a : nat) (lbl : idx_agent),
  a0 <> a -> agent_label idx_agent (idx_add_agent N a0 lbl) a = agent_label idx_agent N a.
Proof.
  intros N a0 a lbl Hne. rewrite idx_add_agent_g_eq.
  apply agent_label_add_agent_g.
  apply (proj2 (Nat.eqb_neq a0 a)). exact Hne.
Qed.

Lemma label_join_left : forall (N1 N2 : Net idx_agent) (a : nat) (la : idx_agent),
  agent_label idx_agent N1 a = Some la -> agent_label idx_agent (idx_join N1 N2) a = Some la.
Proof.
  intros N1 N2 a la H. rewrite idx_join_g_eq.
  exact (agent_label_join_g_left idx_agent N1 N2 a la H).
Qed.

Lemma label_join_right : forall (N1 N2 : Net idx_agent) (a : nat),
  agent_label idx_agent N1 a = None -> agent_label idx_agent (idx_join N1 N2) a = agent_label idx_agent N2 a.
Proof.
  intros N1 N2 a H. rewrite idx_join_g_eq.
  exact (agent_label_join_g_right idx_agent N1 N2 a H).
Qed.

(** Every [ID] agent produced by [encode_aux] satisfies the bounds,
    for any context, counter and level. *)
Lemma encode_aux_bounds : forall t ctx k lvl, forall a l d1 d2,
  agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) a = Some (ID l d1 d2) ->
  (1 <= l)%Z /\ (-1 <= d1)%Z /\ (-1 <= d2)%Z.
Proof.
  induction t as [i | body IH | f IHf a0 IHa]; intros ctx k lvl a l d1 d2 H.
  - simpl in H. discriminate H.
  - cbn [encode_aux] in H.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      pose proof (IH (nil :: ctx) (S k) lvl a l d1 d2) as IHb.
      rewrite Hb in IHb. simpl in IHb. simpl in H.
      rewrite !label_add_link in H.
      destruct (Nat.eq_dec k a) as [Eka|Eka].
      * subst a. rewrite label_add_agent_self in H. discriminate H.
      * rewrite (label_add_agent_ne _ _ _ IA Eka) in H.
        destruct (Nat.eq_dec kb a) as [Ekb|Ekb].
        -- subst a. rewrite label_add_agent_self in H. discriminate H.
        -- rewrite (label_add_agent_ne _ _ _ IE Ekb) in H.
           exact (IHb H).
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl a l d1 d2) as IHb.
      rewrite Hb in IHb. simpl in IHb. simpl in H.
      rewrite !label_add_link in H.
      destruct (Nat.eq_dec k a) as [Eka|Eka].
      * subst a. rewrite label_add_agent_self in H. discriminate H.
      * rewrite (label_add_agent_ne _ _ _ IA Eka) in H.
        exact (IHb H).
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [oo | tnet troot tports tk] eqn:Htree.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
        pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl a l d1 d2) as IHb.
        rewrite Hb in IHb. simpl in IHb. simpl in H.
        rewrite !label_add_link in H.
        destruct (Nat.eq_dec k a) as [Eka|Eka].
        -- subst a. rewrite label_add_agent_self in H. discriminate H.
        -- rewrite (label_add_agent_ne _ _ _ IA Eka) in H.
           exact (IHb H).
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        pose proof (IH (tports :: ctx) tk lvl a l d1 d2) as IHb.
        rewrite Hb in IHb. simpl in IHb. simpl in H.
        rewrite !label_add_link in H.
        destruct (Nat.eq_dec k a) as [Eka|Eka].
        -- subst a. rewrite label_add_agent_self in H. discriminate H.
        -- rewrite (label_add_agent_ne _ _ _ IA Eka) in H.
           destruct (agent_label idx_agent tnet a) as [la|] eqn:Hla.
           ++ rewrite (label_join_left tnet netb a la Hla) in H.
              destruct la as [| | la_l la_d1 la_d2].
              ** discriminate H.
              ** discriminate H.
              ** injection H as Hd2 Hd1 Hl. subst l d1 d2.
                 assert (Hge : forall o, In o (occ_levels body 0 lvl) -> (lvl <= o)%nat).
                 { intros o Ho. apply (occ_levels_levels_ge body 0 lvl o Ho). }
                 assert (Hlen2 : (2 <= length (occ_levels body 0 lvl))%nat) by (rewrite Hlen; simpl; lia).
                 unfold build_tree in Htree.
                 assert (Hla2 : agent_label idx_agent (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)) a = Some (ID la_l la_d1 la_d2)).
                 { rewrite Htree. exact Hla. }
                 exact (build_tree_aux_tag_bounds (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl Hge ltac:(lia) (Nat.le_refl _) a la_l la_d1 la_d2 Hla2).
           ++ rewrite (label_join_right tnet netb a Hla) in H.
              exact (IHb H).
  - cbn [encode_aux] in H.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    pose proof (IHf ctx k lvl a l d1 d2) as IHf0.
    pose proof (IHa ctxf kf (S lvl) a l d1 d2) as IHa0.
    rewrite Hf in IHf0. rewrite Ha in IHa0. simpl in IHf0, IHa0, H.
    rewrite !label_add_link in H.
    destruct (Nat.eq_dec ka a) as [Eka|Eka].
    + subst a. rewrite Ha in H. simpl in H.
      rewrite label_add_agent_self in H. discriminate H.
    + rewrite Ha in H. simpl in H.
      rewrite (label_add_agent_ne _ _ _ IA Eka) in H.
      destruct (agent_label idx_agent netf a) as [la|] eqn:Hla.
      * destruct la as [| | la_l la_d1 la_d2].
        -- rewrite (label_join_left netf neta a IA Hla) in H. discriminate H.
        -- rewrite (label_join_left netf neta a IE Hla) in H. discriminate H.
        -- rewrite (label_join_left netf neta a (ID la_l la_d1 la_d2) Hla) in H.
           injection H as Hd2 Hd1 Hl. subst l d1 d2.
           exact (IHf0 eq_refl).
      * rewrite (label_join_right netf neta a Hla) in H.
        exact (IHa0 H).
Qed.

(** The top-level encoding satisfies the bounds. *)
Lemma idx_agent_bounds_encode : forall M,
  idx_agent_bounds (encode M).
Proof.
  intros M a l d1 d2 H.
  unfold encode in H. simpl in H.
  exact (encode_aux_bounds M nil 0 0 a l d1 d2 H).
Qed.

(**************************************************************************)
(** ** Shape of built trees *)

(** A [NodeRes] tree root is always at port [0]. *)
Lemma tree_root_port : forall fuel occs start lvl,
  match build_tree_aux fuel occs start lvl with
  | NodeRes _ root _ _ => snd root = 0%nat
  | LeafRes _ => True
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl.
  - simpl. exact I.
  - destruct occs as [| o [| o2 rest]]; simpl; try exact I.
    destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
    cbn [build_tree_aux]. reflexivity.
Qed.


(** A [tree_res_link] joins a parent port to a child root, so one
    end has port [0] (the root port is [0] by hypothesis). *)
Lemma tree_res_link_one_zero : forall (r : TreeRes) (parent : port_ref) a b p q,
    (match r with | NodeRes _ root _ _ => snd root = 0%nat | LeafRes _ => True end) ->
    In ((a, p), (b, q)) (tree_res_link r parent) -> p = 0%nat \/ q = 0%nat.
Proof.
  destruct r as [o | net root ports k]; intros parent a b p q Hroot Hin; simpl in Hin.
  - destruct Hin.
  - destruct Hin as [Hin|[]]. unfold mk_link in Hin.
    destruct (PortRefOrder.leb parent root); simpl in Hin.
    + pose proof (f_equal (fun l : port_ref * port_ref => snd (snd l)) Hin) as Hq.
      simpl in Hq. right. rewrite <- Hq. exact Hroot.
    + pose proof (f_equal (fun l : port_ref * port_ref => snd (fst l)) Hin) as Hp.
      simpl in Hp. left. rewrite <- Hp. exact Hroot.
Qed.

(** Every link of a built tree joins a parent auxiliary port to a
    child root, so one end has port [0]. *)
Lemma tree_link_one_zero : forall fuel occs start lvl a b p q,
    In ((a, p), (b, q)) (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))) ->
    p = 0%nat \/ q = 0%nat.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl a b p q Hin.
  - cbn [build_tree_aux tree_res_net] in Hin. destruct Hin.
  - destruct occs as [| o [| o2 rest]].
    + cbn [build_tree_aux tree_res_net] in Hin. destruct Hin.
    + cbn [build_tree_aux tree_res_net] in Hin. destruct Hin.
    + destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux] in Hin. rewrite Hsplit in Hin.
      remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Eleft.
      remember (build_tree_aux fuel' hi (tree_res_next left (S start)) lvl) as right eqn:Eright.
      destruct left as [lo_occ | lnet lroot lports lk]; destruct right as [hi_occ | rnet rroot rports rk].
      all: simpl in Hin.
      * destruct Hin.
      * destruct Hin as [Hin|Hin].
        -- pose proof (tree_root_port fuel' hi (tree_res_next (LeafRes lo_occ) (S start)) lvl) as Hr.
           rewrite <- Eright in Hr. simpl in Hr.
           unfold mk_link in Hin. destruct (PortRefOrder.leb (start, 2) rroot); simpl in Hin.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (snd l)) Hin) as Hq.
              simpl in Hq. right. rewrite <- Hq. exact Hr.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (fst l)) Hin) as Hp.
              simpl in Hp. left. rewrite <- Hp. exact Hr.
        -- apply (IH hi (tree_res_next (LeafRes lo_occ) (S start)) lvl a b p q).
           rewrite <- Eright. exact Hin.
      * destruct Hin as [Hin|Hin].
        -- pose proof (tree_root_port fuel' lo (S start) lvl) as Hr.
           rewrite <- Eleft in Hr. simpl in Hr.
           unfold mk_link in Hin. destruct (PortRefOrder.leb (start, 1) lroot); simpl in Hin.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (snd l)) Hin) as Hq.
              simpl in Hq. right. rewrite <- Hq. exact Hr.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (fst l)) Hin) as Hp.
              simpl in Hp. left. rewrite <- Hp. exact Hr.
        -- rewrite app_nil_r in Hin. apply (IH lo (S start) lvl a b p q).
           rewrite <- Eleft. exact Hin.
      * destruct Hin as [Hin|[Hin|Hin]].
        -- pose proof (tree_root_port fuel' lo (S start) lvl) as Hr.
           rewrite <- Eleft in Hr. simpl in Hr.
           unfold mk_link in Hin. destruct (PortRefOrder.leb (start, 1) lroot); simpl in Hin.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (snd l)) Hin) as Hq.
              simpl in Hq. right. rewrite <- Hq. exact Hr.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (fst l)) Hin) as Hp.
              simpl in Hp. left. rewrite <- Hp. exact Hr.
        -- pose proof (tree_root_port fuel' hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl) as Hr.
           rewrite <- Eright in Hr. simpl in Hr.
           unfold mk_link in Hin. destruct (PortRefOrder.leb (start, 2) rroot); simpl in Hin.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (snd l)) Hin) as Hq.
              simpl in Hq. right. rewrite <- Hq. exact Hr.
           ++ pose proof (f_equal (fun l : port_ref * port_ref => snd (fst l)) Hin) as Hp.
              simpl in Hp. left. rewrite <- Hp. exact Hr.
        -- apply in_app_or in Hin. destruct Hin as [Hin|Hin].
           ++ apply (IH lo (S start) lvl a b p q). rewrite <- Eleft. exact Hin.
           ++ apply (IH hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl a b p q).
              rewrite <- Eright. exact Hin.
Qed.

(** Every tree link has both ports at most [2], and never both ports
    [0]: one end is a parent port [1] or [2]. *)
Lemma tree_link_shape : forall fuel occs start lvl a b p q,
    In ((a, p), (b, q)) (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))) ->
    p <= 2%nat /\ q <= 2%nat /\
    (p = 0%nat -> q = 1%nat \/ q = 2%nat) /\
    (q = 0%nat -> p = 1%nat \/ p = 2%nat).
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl a b p q Hin.
  - cbn [build_tree_aux tree_res_net] in Hin. destruct Hin.
  - destruct occs as [| o [| o2 rest]].
    + cbn [build_tree_aux tree_res_net] in Hin. destruct Hin.
    + cbn [build_tree_aux tree_res_net] in Hin. destruct Hin.
    + destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux] in Hin. rewrite Hsplit in Hin.
      remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Eleft.
      remember (build_tree_aux fuel' hi (tree_res_next left (S start)) lvl) as right eqn:Eright.
      destruct left as [lo_occ | lnet lroot lports lk]; simpl in Hin.
      * destruct right as [hi_occ | rnet rroot rports rk]; simpl in Hin.
        -- contradiction.
        -- destruct Hin as [Hin | Hin].
           ++ pose proof (tree_root_port fuel' hi (tree_res_next (LeafRes lo_occ) (S start)) lvl) as Hr.
              rewrite <- Eright in Hr. simpl in Hr.
              unfold mk_link in Hin.
              destruct (PortRefOrder.leb (start, 2) rroot) eqn:Eleb; simpl in Hin.
              ** destruct rroot as [rb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
              ** destruct rroot as [rb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
           ++ apply (IH hi (tree_res_next (LeafRes lo_occ) (S start)) lvl a b p q).
              rewrite <- Eright. exact Hin.
      * destruct right as [hi_occ | rnet rroot rports rk]; simpl in Hin.
        -- destruct Hin as [Hin | Hin].
           ++ pose proof (tree_root_port fuel' lo (S start) lvl) as Hr.
              rewrite <- Eleft in Hr. simpl in Hr.
              unfold mk_link in Hin.
              destruct (PortRefOrder.leb (start, 1) lroot) eqn:Eleb; simpl in Hin.
              ** destruct lroot as [lb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
              ** destruct lroot as [lb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
           ++ apply (IH lo (S start) lvl a b p q).
              rewrite <- Eleft. rewrite app_nil_r in Hin. exact Hin.
        -- destruct Hin as [Hin | [Hin | Hin]].
           ++ pose proof (tree_root_port fuel' lo (S start) lvl) as Hr.
              rewrite <- Eleft in Hr. simpl in Hr.
              unfold mk_link in Hin.
              destruct (PortRefOrder.leb (start, 1) lroot) eqn:Eleb; simpl in Hin.
              ** destruct lroot as [lb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
              ** destruct lroot as [lb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
           ++ pose proof (tree_root_port fuel' hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl) as Hr.
              rewrite <- Eright in Hr. simpl in Hr.
              unfold mk_link in Hin.
              destruct (PortRefOrder.leb (start, 2) rroot) eqn:Eleb; simpl in Hin.
              ** destruct rroot as [rb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
              ** destruct rroot as [rb qb]. simpl in Hr. subst qb.
                 injection Hin as Hq Hp Hb Ha. subst a b p q.
                 simpl. repeat split; try lia.
           ++ apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              ** apply (IH lo (S start) lvl a b p q).
                 rewrite <- Eleft. exact Hin.
              ** apply (IH hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl a b p q).
                 rewrite <- Eright. exact Hin.
Qed.

(** Occurrence ports of a built tree are parent ports [1] or [2],
    unless inherited from a leaf fallback. *)
Lemma tree_ports_shape : forall fuel occs start lvl fb,
  (forall pr, In pr fb -> snd pr = 1%nat \/ snd pr = 2%nat) ->
  forall pr, In pr (tree_res_ports (build_tree_aux fuel occs start lvl) fb) ->
    snd pr = 1%nat \/ snd pr = 2%nat.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl fb Hfb pr Hin.
  - cbn [build_tree_aux tree_res_ports] in Hin. apply Hfb. exact Hin.
  - destruct occs as [| o [| o2 rest]].
    + cbn [build_tree_aux tree_res_ports] in Hin. apply Hfb. exact Hin.
    + cbn [build_tree_aux tree_res_ports] in Hin. apply Hfb. exact Hin.
    + destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux] in Hin. rewrite Hsplit in Hin.
      remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Eleft.
      remember (build_tree_aux fuel' hi (tree_res_next left (S start)) lvl) as right eqn:Eright.
      destruct left as [lo_occ | lnet lroot lports lk]; simpl in Hin.
      * destruct right as [hi_occ | rnet rroot rports rk]; simpl in Hin.
        -- destruct Hin as [Hin | [Hin | Hin]].
           ++ rewrite <- Hin. simpl. left. reflexivity.
           ++ rewrite <- Hin. simpl. right. reflexivity.
           ++ contradiction.
        -- destruct Hin as [Hin | Hin].
           ++ rewrite <- Hin. simpl. left. reflexivity.
           ++ apply (IH hi (tree_res_next (LeafRes lo_occ) (S start)) lvl fb Hfb).
              rewrite <- Eright. exact Hin.
      * destruct right as [hi_occ | rnet rroot rports rk]; simpl in Hin.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ apply (IH lo (S start) lvl fb Hfb).
              rewrite <- Eleft. exact Hin.
           ++ simpl in Hin. destruct Hin as [Hin | Hin].
              ** rewrite <- Hin. simpl. right. reflexivity.
              ** contradiction.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ apply (IH lo (S start) lvl ((start, 1) :: nil)).
              ** intros pr0 Hpr0. simpl in Hpr0. destruct Hpr0 as [Hpr0 | Hpr0].
                 --- rewrite <- Hpr0. simpl. left. reflexivity.
                 --- contradiction.
              ** rewrite <- Eleft. exact Hin.
           ++ apply (IH hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl ((start, 2) :: nil)).
              ** intros pr0 Hpr0. simpl in Hpr0. destruct Hpr0 as [Hpr0 | Hpr0].
                 --- rewrite <- Hpr0. simpl. right. reflexivity.
                 --- contradiction.
              ** rewrite <- Eright. exact Hin.
Qed.

(**************************************************************************)
(** ** Agent-id helpers *)

Lemma has_agent_add_agent_iff : forall (N : Net idx_agent) (a0 a : nat) (lbl : idx_agent),
  has_agent idx_agent (idx_add_agent N a0 lbl) a <-> a = a0 \/ has_agent idx_agent N a.
Proof.
  intros N a0 a lbl. unfold has_agent.
  destruct (Nat.eq_dec a0 a) as [E|E].
  - subst a. rewrite label_add_agent_self. split.
    + intros _. left. reflexivity.
    + intros _. discriminate.
  - rewrite (label_add_agent_ne N a0 a lbl E). split.
    + intros H. right. exact H.
    + intros [H|H]; [subst a; contradiction | exact H].
Qed.

Lemma has_agent_join_iff : forall (N1 N2 : Net idx_agent) (a : nat),
  has_agent idx_agent (idx_join N1 N2) a <-> has_agent idx_agent N1 a \/ has_agent idx_agent N2 a.
Proof.
  intros N1 N2 a. unfold has_agent.
  destruct (agent_label idx_agent N1 a) as [la|] eqn:Hla.
  - rewrite (label_join_left N1 N2 a la Hla). split.
    + intros _. left. discriminate.
    + intros _. discriminate.
  - rewrite (label_join_right N1 N2 a Hla). split.
    + intros H. right. exact H.
    + intros [H|H]; [exfalso; apply H; reflexivity | exact H].
Qed.

Lemma has_agent_add_link_iff : forall (N : Net idx_agent) (l : port_ref * port_ref) (a : nat),
  has_agent idx_agent (idx_add_link N l) a <-> has_agent idx_agent N a.
Proof. intros. rewrite idx_add_link_g_eq. exact (has_agent_add_link_g idx_agent N l a). Qed.

Lemma label_Some_has_agent : forall (N : Net idx_agent) (a : nat) (la : idx_agent),
  agent_label idx_agent N a = Some la -> has_agent idx_agent N a.
Proof. intros N a la H. unfold has_agent. rewrite H. discriminate. Qed.

(** One-step unfolding of [build_tree_aux] on a cons list. *)
Lemma build_tree_aux_S_cons : forall fuel' o1 o2 rest start lvl lo hi,
  split_half nat (o1 :: o2 :: rest) = (lo, hi) ->
  build_tree_aux (S fuel') (o1 :: o2 :: rest) start lvl =
  NodeRes
    (mkNet
       ((start, ID (Z.of_nat (lvl + 1))
                (tree_res_delta (build_tree_aux fuel' lo (S start) lvl) lvl)
                (tree_res_delta (build_tree_aux fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl) lvl)) ::
        nt_agents (tree_res_net (build_tree_aux fuel' lo (S start) lvl)) ++
        nt_agents (tree_res_net (build_tree_aux fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)))
       (tree_res_link (build_tree_aux fuel' lo (S start) lvl) (start, 1) ++
        tree_res_link (build_tree_aux fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl) (start, 2) ++
        nt_links (tree_res_net (build_tree_aux fuel' lo (S start) lvl)) ++
        nt_links (tree_res_net (build_tree_aux fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl))))
    (start, 0)
    (tree_res_ports (build_tree_aux fuel' lo (S start) lvl) ((start, 1) :: nil) ++
     tree_res_ports (build_tree_aux fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl) ((start, 2) :: nil))
    (tree_res_next (build_tree_aux fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)
                   (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))).
Proof.
  intros fuel' o1 o2 rest start lvl lo hi Hsplit.
  destruct (split_half nat (o1 :: o2 :: rest)) as [lo' hi'] eqn:Hsplit'.
  cbn [build_tree_aux].
  rewrite Hsplit'. cbn beta iota.
  f_equal; try reflexivity.
  injection Hsplit as Hhi Hlo. subst lo hi. reflexivity.
  injection Hsplit as Hhi Hlo. subst lo hi. reflexivity.
  injection Hsplit as Hhi Hlo. subst lo hi. reflexivity.
Qed.

(** The next free id of a built tree is at least its start. *)
Lemma tree_res_next_ge : forall fuel occs start lvl,
  start <= tree_res_next (build_tree_aux fuel occs start lvl) start.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl.
  - simpl. lia.
  - destruct occs as [| o [| o2 rest]].
    + simpl. lia.
    + simpl. lia.
    + destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      rewrite (build_tree_aux_S_cons fuel' o o2 rest start lvl lo hi Hsplit).
      simpl.
      pose proof (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl) as Hge.
      pose proof (IH lo (S start) lvl) as Hge2. lia.
Qed.

(** Agent ids of a built tree lie below its next free id. *)
Lemma tree_net_ids_lt : forall fuel occs start lvl a,
  has_agent idx_agent (tree_res_net (build_tree_aux fuel occs start lvl)) a ->
  a < tree_res_next (build_tree_aux fuel occs start lvl) start.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl a H.
  - simpl in H. unfold has_agent in H. simpl in H. contradiction.
  - destruct occs as [| o [| o2 rest]].
    + simpl in H. unfold has_agent in H. simpl in H. contradiction.
    + simpl in H. unfold has_agent in H. simpl in H. contradiction.
    + destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      rewrite (build_tree_aux_S_cons fuel' o o2 rest start lvl lo hi Hsplit) in H.
      simpl in H.
      apply (proj1 (has_agent_In idx_agent _ a)) in H. simpl in H.
      rewrite map_app in H.
      destruct H as [H | H].
      * subst a. rewrite (build_tree_aux_S_cons fuel' o o2 rest start lvl lo hi Hsplit).
        simpl.
        pose proof (tree_res_next_ge fuel' lo (S start) lvl) as Hge1.
        pose proof (tree_res_next_ge fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl) as Hge2. lia.
      * apply in_app_iff in H. destruct H as [H | H].
        -- rewrite (build_tree_aux_S_cons fuel' o o2 rest start lvl lo hi Hsplit). simpl.
           pose proof (IH lo (S start) lvl a) as Hlt.
           assert (Hha : has_agent idx_agent (tree_res_net (build_tree_aux fuel' lo (S start) lvl)) a).
           { apply (proj2 (has_agent_In idx_agent _ a)). exact H. }
           specialize (Hlt Hha).
           pose proof (tree_res_next_ge fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl) as Hge.
           pose proof (tree_res_next_ge fuel' lo (S start) lvl) as Hge2. lia.
        -- rewrite (build_tree_aux_S_cons fuel' o o2 rest start lvl lo hi Hsplit). simpl.
           pose proof (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl a) as Hlt.
           assert (Hha : has_agent idx_agent (tree_res_net (build_tree_aux fuel' hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)) a).
           { apply (proj2 (has_agent_In idx_agent _ a)). exact H. }
           specialize (Hlt Hha). lia.
Qed.

(** Agent ids produced by [encode_aux] lie below its next free id. *)
Lemma enc_net_ids_lt : forall t ctx k lvl a,
  has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a ->
  a < enc_k (encode_aux t ctx k lvl).
Proof.
  induction t as [i | body IH | f IHf a0 IHa]; intros ctx k lvl a H.
  - simpl in H. unfold has_agent in H. simpl in H. contradiction.
  - cbn [encode_aux] in H.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_agent_iff (idx_add_agent netb kb IE) k a IA)) in H.
      destruct H as [Hk | H].
      * subst a. pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge.
        rewrite Hb in Hge. simpl in Hge.
        cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl. lia.
      * apply (proj1 (has_agent_add_agent_iff netb kb a IE)) in H.
        destruct H as [Hkb | H].
        -- subst a. cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl. lia.
        -- pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
           pose proof (IH (nil :: ctx) (S k) lvl a H) as Hlt.
           rewrite Hb in Hlt. simpl in Hlt.
           cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl. lia.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_agent_iff netb k a IA)) in H.
      destruct H as [Hk | H].
      * subst a. pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge.
        rewrite Hb in Hge. simpl in Hge.
        cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl. lia.
      * pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
        pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl a H) as Hlt.
        rewrite Hb in Hlt. simpl in Hlt.
        cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl. lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [oo | tnet troot tports tk] eqn:Htree.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_agent_iff netb k a IA)) in H.
        destruct H as [Hk | H].
        -- subst a. pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge.
           rewrite Hb in Hge. simpl in Hge.
           cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl. lia.
        -- pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
           pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl a H) as Hlt.
           rewrite Hb in Hlt. simpl in Hlt.
           cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl. lia.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_agent_iff (idx_join tnet netb) k a IA)) in H.
        destruct H as [Hk | H].
        -- subst a. unfold build_tree in Htree.
           pose proof (tree_res_next_ge (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl) as Hge.
           rewrite Htree in Hge. simpl in Hge.
           pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge2.
           rewrite Hb in Hge2. simpl in Hge2.
           cbn [encode_aux]. rewrite Hlen. unfold build_tree. rewrite Htree. rewrite Hb. simpl. lia.
        -- apply (proj1 (has_agent_join_iff tnet netb a)) in H.
           destruct H as [Ht | H].
           ++ pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a) as Hlt.
              unfold build_tree in Htree. rewrite Htree in Hlt. simpl in Hlt.
              specialize (Hlt Ht).
              pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge.
              rewrite Hb in Hge. simpl in Hge.
              cbn [encode_aux]. rewrite Hlen. unfold build_tree. rewrite Htree. rewrite Hb. simpl. lia.
           ++ pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
              pose proof (IH (tports :: ctx) tk lvl a H) as Hlt.
              rewrite Hb in Hlt. simpl in Hlt.
              unfold build_tree in Htree.
              cbn [encode_aux]. rewrite Hlen. unfold build_tree. rewrite Htree. rewrite Hb. simpl. lia.
  - cbn [encode_aux] in H.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in H. rewrite Ha in H. simpl in H.
    apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
    apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
    apply (proj1 (has_agent_add_agent_iff (idx_join netf neta) ka a IA)) in H.
    destruct H as [Hka | H].
    + subst a. simpl. rewrite Hf. simpl. rewrite Ha. simpl. lia.
    + apply (proj1 (has_agent_join_iff netf neta a)) in H.
      destruct H as [Hf' | Ha'].
      * pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in Hf'.
        pose proof (IHf ctx k lvl a Hf') as Hlt.
        rewrite Hf in Hlt. simpl in Hlt.
        pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge.
        rewrite Ha in Hge. simpl in Hge.
        simpl. rewrite Hf. simpl. rewrite Ha. simpl. lia.
      * pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet. rewrite <- Hnet in Ha'.
        pose proof (IHa ctxf kf (S lvl) a Ha') as Hlt.
        rewrite Ha in Hlt. simpl in Hlt.
        simpl. rewrite Hf. simpl. rewrite Ha. simpl. lia.
Qed.

(**************************************************************************)
(** ** Encoding id-range and endpoint helpers *)

Lemma label_add_agent_Some_cases : forall (N : Net idx_agent) (a0 a : nat) (lbl la : idx_agent),
  agent_label idx_agent (idx_add_agent N a0 lbl) a = Some la ->
  (a = a0 /\ la = lbl) \/ agent_label idx_agent N a = Some la.
Proof.
  intros N a0 a lbl la H.
  destruct (Nat.eq_dec a0 a) as [E|E].
  - subst a. rewrite label_add_agent_self in H. injection H as Hla. subst la. left. split; reflexivity.
  - rewrite (label_add_agent_ne N a0 a lbl E) in H. right. exact H.
Qed.

Lemma label_join_Some_cases : forall (N1 N2 : Net idx_agent) (a : nat) (la : idx_agent),
  agent_label idx_agent (idx_join N1 N2) a = Some la ->
  agent_label idx_agent N1 a = Some la \/ agent_label idx_agent N2 a = Some la.
Proof.
  intros N1 N2 a la H.
  destruct (agent_label idx_agent N1 a) as [la1|] eqn:H1.
  - rewrite (label_join_left N1 N2 a la1 H1) in H. injection H as Hla. subst la. left. reflexivity.
  - rewrite (label_join_right N1 N2 a H1) in H. right. exact H.
Qed.

Lemma mk_link_cases : forall (X Y : port_ref) (a b p q : nat),
  In ((a, p), (b, q)) (mk_link X Y :: nil) ->
  ((a, p) = X /\ (b, q) = Y) \/ ((a, p) = Y /\ (b, q) = X).
Proof.
  intros [ax px] [ay py] a b p q H. simpl in H. destruct H as [H|[]].
  unfold mk_link in H. destruct (PortRefOrder.leb (ax, px) (ay, py)); simpl in H;
    injection H as Hq Hp Hb Ha; subst; [left|right]; split; reflexivity.
Qed.

Lemma flat_ctx_drop_head_in : forall (ctx : list (list port_ref)) (n : nat) (pr : port_ref),
  In pr (flat_ctx (idx_drop_head ctx n)) -> In pr (flat_ctx ctx).
Proof.
  induction ctx as [| l rest IH]; intros n pr H.
  - simpl in H. contradiction.
  - destruct n.
    + simpl in H. apply in_app_or in H. rewrite flat_ctx_cons.
      apply in_app_iff. destruct H as [H|H].
      * left. destruct l as [| h t]; simpl in H; [contradiction|right; exact H].
      * right. exact H.
    + simpl in H. apply in_app_or in H. rewrite flat_ctx_cons.
      apply in_app_iff. destruct H as [H|H].
      * left. exact H.
      * right. apply (IH n pr H).
Qed.

Lemma tree_net_ids_ge : forall fuel occs start lvl a,
  has_agent idx_agent (tree_res_net (build_tree_aux fuel occs start lvl)) a ->
  (1 <= length occs)%nat -> (length occs <= fuel)%nat -> start <= a.
Proof.
  intros fuel occs start lvl a H H1 Hle.
  pose proof (build_tree_aux_spec fuel occs start lvl H1 Hle) as Hspec.
  destruct (build_tree_aux fuel occs start lvl) as [o | net root ports k] eqn:E.
  - simpl in H. unfold has_agent in H. simpl in H. contradiction.
  - simpl in H.
    unfold has_agent in H. unfold agent_label in H.
    destruct (agent_label_lookup idx_agent a (nt_agents net)) as [la|] eqn:Hl; [|contradiction].
    apply agent_label_lookup_Some_In in Hl.
    destruct Hspec as [_ [_ [_ [_ [Hagents _]]]]].
    specialize (Hagents a la Hl). lia.
Qed.

Lemma tree_root_agent : forall fuel occs start lvl,
  match build_tree_aux fuel occs start lvl with
  | NodeRes _ root _ _ => has_agent idx_agent (tree_res_net (build_tree_aux fuel occs start lvl)) (fst root)
  | LeafRes _ => True
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl.
  - simpl. exact I.
  - destruct occs as [| o [| o2 rest]].
    + simpl. exact I.
    + simpl. exact I.
    + destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      rewrite (build_tree_aux_S_cons fuel' o o2 rest start lvl lo hi Hsplit). simpl.
      apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
Qed.

Lemma enc_net_ids_ge : forall t ctx k lvl a,
  has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a -> k <= a.
Proof.
  induction t as [i | body IH | f IHf a0 IHa]; intros ctx k lvl a H.
  - simpl in H. unfold has_agent in H. simpl in H. contradiction.
  - cbn [encode_aux] in H.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_agent_iff (idx_add_agent netb kb IE) k a IA)) in H.
      destruct H as [Hk|H].
      * subst a. lia.
      * apply (proj1 (has_agent_add_agent_iff netb kb a IE)) in H.
        destruct H as [Hkb|H].
        -- subst a. pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge.
           rewrite Hb in Hge. simpl in Hge. lia.
        -- pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
           pose proof (IH (nil :: ctx) (S k) lvl a H) as Hge. lia.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_agent_iff netb k a IA)) in H.
      destruct H as [Hk|H].
      * subst a. lia.
      * pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
        pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl a H) as Hge. lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [oo | tnet troot tports tk] eqn:Htree.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_agent_iff netb k a IA)) in H.
        destruct H as [Hk|H].
        -- subst a. lia.
        -- pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
           pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl a H) as Hge. lia.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_agent_iff (idx_join tnet netb) k a IA)) in H.
        destruct H as [Hk|H].
        -- subst a. lia.
        -- apply (proj1 (has_agent_join_iff tnet netb a)) in H.
           destruct H as [Ht|H].
           ++ unfold build_tree in Htree.
              pose proof (tree_net_ids_ge (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a) as Hge.
              rewrite Htree in Hge. simpl in Hge.
              assert (Hge2 := Hge Ht ltac:(lia) (Nat.le_refl _)). lia.
           ++ pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
              pose proof (IH (tports :: ctx) tk lvl a H) as Hge.
              unfold build_tree in Htree.
              pose proof (tree_res_next_ge (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl) as Htk.
              rewrite Htree in Htk. simpl in Htk. lia.
  - cbn [encode_aux] in H.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in H. rewrite Ha in H. simpl in H.
    apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
    apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
    apply (proj1 (has_agent_add_agent_iff (idx_join netf neta) ka a IA)) in H.
    destruct H as [Hka|H].
    + subst a. pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge.
      pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Hf in Hge2. simpl in Hge2. lia.
    + apply (proj1 (has_agent_join_iff netf neta a)) in H.
      destruct H as [Hf'|Ha'].
      * pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in Hf'.
        pose proof (IHf ctx k lvl a Hf') as Hge. lia.
      * pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet. rewrite <- Hnet in Ha'.
        pose proof (IHa ctxf kf (S lvl) a Ha') as Hge.
        pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Hf in Hge2. simpl in Hge2. lia.
Qed.

Lemma enc_out_in : forall t ctx k lvl,
  has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) (fst (enc_out (encode_aux t ctx k lvl))) \/
  In (enc_out (encode_aux t ctx k lvl)) (flat_ctx ctx) \/
  enc_out (encode_aux t ctx k lvl) = (k, 0).
Proof.
  induction t as [i | body IH | f IHf a0 IHa]; intros ctx k lvl.
  - simpl. destruct (nth_entry ctx i) as [| pr rest] eqn:E.
    + right. right. reflexivity.
    + right. left. apply (nth_entry_in_flat_ctx ctx i pr). rewrite E. left. reflexivity.
  - cbn [encode_aux].
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      left. simpl.
      apply (proj2 (has_agent_add_link_iff _ _ k)).
      apply (proj2 (has_agent_add_link_iff _ _ k)).
      apply (proj2 (has_agent_add_agent_iff (idx_add_agent netb kb IE) k k IA)).
      left. reflexivity.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      left. simpl.
      apply (proj2 (has_agent_add_link_iff _ _ k)).
      apply (proj2 (has_agent_add_agent_iff netb k k IA)).
      left. reflexivity.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [oo | tnet troot tports tk] eqn:Htree.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
        left. simpl.
        apply (proj2 (has_agent_add_link_iff _ _ k)).
        apply (proj2 (has_agent_add_agent_iff netb k k IA)).
        left. reflexivity.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        left. simpl.
        apply (proj2 (has_agent_add_link_iff _ _ k)).
        apply (proj2 (has_agent_add_link_iff _ _ k)).
        apply (proj2 (has_agent_add_agent_iff (idx_join tnet netb) k k IA)).
        left. reflexivity.
  - cbn [encode_aux].
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    left. simpl. rewrite Ha. simpl.
    apply (proj2 (has_agent_add_link_iff _ _ ka)).
    apply (proj2 (has_agent_add_link_iff _ _ ka)).
    apply (proj2 (has_agent_add_agent_iff (idx_join netf neta) ka ka IA)).
    left. reflexivity.
Qed.

Lemma enc_start_IA : forall t ctx k lvl a,
  a = k -> has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a ->
  agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) a = Some IA.
Proof.
  induction t as [i | body IH | f IHf a0 IHa]; intros ctx k lvl a Ha H.
  - simpl in H. unfold has_agent in H. simpl in H. contradiction.
  - cbn [encode_aux] in H |- *.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H |- *.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_agent_iff (idx_add_agent netb kb IE) k a IA)) in H.
      destruct H as [Hk|H].
      * subst a. rewrite !label_add_link. apply label_add_agent_self.
      * apply (proj1 (has_agent_add_agent_iff netb kb a IE)) in H.
        destruct H as [Hkb|H].
        -- subst a. subst k. rewrite !label_add_link. apply label_add_agent_self.
        -- pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
           pose proof (enc_net_ids_ge body (nil :: ctx) (S k) lvl a H) as Hge. lia.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H |- *.
      apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
      apply (proj1 (has_agent_add_agent_iff netb k a IA)) in H.
      destruct H as [Hk|H].
      * subst a. rewrite !label_add_link. apply label_add_agent_self.
      * pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
        pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx) (S k) lvl a H) as Hge. lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [oo | tnet troot tports tk] eqn:Htree.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H |- *.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_agent_iff netb k a IA)) in H.
        destruct H as [Hk|H].
        -- subst a. rewrite !label_add_link. apply label_add_agent_self.
        -- pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
           pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx) (S k) lvl a H) as Hge. lia.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H |- *.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
        apply (proj1 (has_agent_add_agent_iff (idx_join tnet netb) k a IA)) in H.
        destruct H as [Hk|H].
        -- subst a. rewrite !label_add_link. apply label_add_agent_self.
        -- apply (proj1 (has_agent_join_iff tnet netb a)) in H.
           destruct H as [Ht|H].
           ++ unfold build_tree in Htree.
              pose proof (tree_net_ids_ge (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a) as Hge.
              rewrite Htree in Hge. simpl in Hge.
              assert (Hge2 := Hge Ht ltac:(lia) (Nat.le_refl _)). lia.
           ++ pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H.
              pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl a H) as Hge.
              unfold build_tree in Htree.
              pose proof (tree_res_next_ge (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl) as Htk.
              rewrite Htree in Htk. simpl in Htk. lia.
  - cbn [encode_aux] in H |- *.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha0.
    simpl in H |- *. rewrite Ha0 in H. rewrite Ha0 in |- *. simpl in |- *.
    apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
    apply (proj1 (has_agent_add_link_iff _ _ a)) in H.
    apply (proj1 (has_agent_add_agent_iff (idx_join netf neta) ka a IA)) in H.
    destruct H as [Hka|H].
    + subst a. rewrite !label_add_link. subst k. apply label_add_agent_self.
    + apply (proj1 (has_agent_join_iff netf neta a)) in H.
      destruct H as [Hf'|Ha'].
      * pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in Hf'.
        pose proof (IHf ctx k lvl a Ha Hf') as Hl. rewrite Hf in Hl. simpl in Hl. rewrite !label_add_link.
        destruct (Nat.eq_dec ka a) as [E|E].
        ++ subst a. subst k. apply label_add_agent_self.
        ++ rewrite (label_add_agent_ne (idx_join netf neta) ka a IA E).
           apply (label_join_left netf neta a IA). exact Hl.
      * pose proof (f_equal enc_net Ha0) as Hnet. simpl in Hnet. rewrite <- Hnet in Ha'.
        destruct (Nat.eq_dec kf k) as [E|E].
        -- subst k. pose proof (IHa ctxf kf (S lvl) a (eq_sym E) Ha') as Hl. rewrite Ha0 in Hl. simpl in Hl.
           rewrite !label_add_link.
           destruct (Nat.eq_dec ka a) as [E2|E2].
           ++ subst a. subst kf. apply label_add_agent_self.
           ++ rewrite (label_add_agent_ne (idx_join netf neta) ka a IA E2).
              destruct (agent_label idx_agent netf a) as [la|] eqn:Hl2.
              ** exfalso. pose proof (enc_net_ids_lt f ctx a lvl a) as Hlt.
                 pose proof (label_Some_has_agent netf a la Hl2) as Hhas.
                 pose proof (f_equal enc_net Hf) as Hnet2. simpl in Hnet2. rewrite <- Hnet2 in Hhas.
                 specialize (Hlt Hhas). pose proof (f_equal enc_k Hf) as Hk2. simpl in Hk2. lia.
              ** rewrite (label_join_right netf neta a Hl2). exact Hl.
        -- pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) a Ha') as Hge.
           pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Hf in Hge2. simpl in Hge2. lia.
Qed.

Lemma enc_k_eq_start_links_nil : forall t ctx k lvl,
  enc_k (encode_aux t ctx k lvl) = k -> nt_links (enc_net (encode_aux t ctx k lvl)) = nil.
Proof.
  induction t as [i | body IH | f IHf a0 IHa]; intros ctx k lvl H.
  - reflexivity.
  - cbn [encode_aux] in H |- *.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H. pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge.
      rewrite Hb in Hge. simpl in Hge. lia.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in H. pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge.
      rewrite Hb in Hge. simpl in Hge. lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [oo | tnet troot tports tk] eqn:Htree.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H. pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge.
        rewrite Hb in Hge. simpl in Hge. lia.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in H. pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge.
        rewrite Hb in Hge. simpl in Hge.
        unfold build_tree in Htree.
        pose proof (tree_res_next_ge (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl) as Htk.
        rewrite Htree in Htk. simpl in Htk. lia.
  - cbn [encode_aux] in H.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in H. pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge.
    rewrite Ha in Hge. simpl in Hge.
    pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Hf in Hge2. simpl in Hge2.
    rewrite Ha in H. simpl in H. lia.
Qed.

Lemma tree_link_endpoint_agent : forall fuel occs start lvl a b p q,
  In ((a, p), (b, q)) (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))) ->
  has_agent idx_agent (tree_res_net (build_tree_aux fuel occs start lvl)) a /\
  has_agent idx_agent (tree_res_net (build_tree_aux fuel occs start lvl)) b.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl a b p q Hin.
  - simpl in Hin. contradiction.
  - destruct occs as [| o [| o2 rest]].
    + simpl in Hin. contradiction.
    + simpl in Hin. contradiction.
    + destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      rewrite (build_tree_aux_S_cons fuel' o o2 rest start lvl lo hi Hsplit) in Hin |- *.
      simpl in Hin |- *.
      remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Eleft.
      remember (build_tree_aux fuel' hi (tree_res_next left (S start)) lvl) as right eqn:Eright.
      destruct left as [lo_occ | lnet lroot lports lk]; destruct right as [hi_occ | rnet rroot rports rk]; simpl in Hin.
      * contradiction.
      * destruct Hin as [Hin|Hin].
        -- assert (Hl : In ((a,p),(b,q)) (mk_link (start, 2) rroot :: nil)) by (simpl; left; exact Hin).
           apply mk_link_cases in Hl. destruct Hl as [[Ha Hb]|[Ha Hb]].
           ++ injection Ha as Hp Ha. subst. split.
              ** apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
              ** apply (proj2 (has_agent_In idx_agent _ b)). simpl. right. apply (proj1 (has_agent_In idx_agent _ b)).
                 pose proof (tree_root_agent fuel' hi (tree_res_next (LeafRes lo_occ) (S start)) lvl) as Hr.
                 rewrite <- Eright in Hr. simpl in Hr. exact Hr.
           ++ subst. split.
              ** apply (proj2 (has_agent_In idx_agent _ a)). simpl. right. apply (proj1 (has_agent_In idx_agent _ a)).
                 pose proof (tree_root_agent fuel' hi (tree_res_next (LeafRes lo_occ) (S start)) lvl) as Hr.
                 rewrite <- Eright in Hr. simpl in Hr. exact Hr.
              ** injection Hb as Hq Hb. subst b q. apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
        -- pose proof (IH hi (tree_res_next (LeafRes lo_occ) (S start)) lvl a b p q) as H.
           rewrite <- Eright in H. destruct (H Hin) as [Ha Hb].
           split; apply (proj2 (has_agent_In idx_agent _ _)); simpl; right; apply (proj1 (has_agent_In idx_agent _ _)); assumption.
      * destruct Hin as [Hin|Hin].
        -- assert (Hl : In ((a,p),(b,q)) (mk_link (start, 1) lroot :: nil)) by (simpl; left; exact Hin).
           apply mk_link_cases in Hl. destruct Hl as [[Ha Hb]|[Ha Hb]].
           ++ subst. split.
              ** injection Ha as Hp Ha. subst a p. apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
              ** apply (proj2 (has_agent_In idx_agent _ b)). simpl. right. rewrite app_nil_r. simpl. apply (proj1 (has_agent_In idx_agent _ b)).
                 pose proof (tree_root_agent fuel' lo (S start) lvl) as Hr. rewrite <- Eleft in Hr. simpl in Hr. exact Hr.
           ++ injection Hb as Hq Hb. subst b q. split.
              ** apply (proj2 (has_agent_In idx_agent _ a)). simpl. right. rewrite app_nil_r. simpl. apply (proj1 (has_agent_In idx_agent _ a)).
                 pose proof (tree_root_agent fuel' lo (S start) lvl) as Hr. rewrite <- Eleft in Hr. simpl in Hr. subst lroot. simpl in Hr. exact Hr.
              ** apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
        -- pose proof (IH lo (S start) lvl a b p q) as H. rewrite <- Eleft in H. rewrite app_nil_r in Hin. destruct (H Hin) as [Ha Hb].
           split; apply (proj2 (has_agent_In idx_agent _ _)); simpl; right; rewrite app_nil_r; simpl; apply (proj1 (has_agent_In idx_agent _ _)); assumption.
      * destruct Hin as [Hin|[Hin|Hin]].
        -- assert (Hl : In ((a,p),(b,q)) (mk_link (start, 1) lroot :: nil)) by (simpl; left; exact Hin).
           apply mk_link_cases in Hl. destruct Hl as [[Ha Hb]|[Ha Hb]].
           ++ subst. split.
              ** injection Ha as Hp Ha. subst a p. apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
              ** apply (proj2 (has_agent_In idx_agent _ b)). simpl. right. rewrite map_app. apply in_app_iff. left. simpl. apply (proj1 (has_agent_In idx_agent _ b)).
                 pose proof (tree_root_agent fuel' lo (S start) lvl) as Hr. rewrite <- Eleft in Hr. simpl in Hr. exact Hr.
           ++ subst lroot. split.
              ** apply (proj2 (has_agent_In idx_agent _ a)). simpl. right. rewrite map_app. apply in_app_iff. left. simpl. apply (proj1 (has_agent_In idx_agent _ a)).
                 pose proof (tree_root_agent fuel' lo (S start) lvl) as Hr. rewrite <- Eleft in Hr. simpl in Hr. exact Hr.
              ** injection Hb as Hq Hb. subst b q. apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
        -- assert (Hl : In ((a,p),(b,q)) (mk_link (start, 2) rroot :: nil)) by (simpl; left; exact Hin).
           apply mk_link_cases in Hl. destruct Hl as [[Ha Hb]|[Ha Hb]].
           ++ injection Ha as Hp Ha. subst a p. split.
              ** apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
              ** apply (proj2 (has_agent_In idx_agent _ b)). simpl. right. rewrite map_app. apply in_app_iff. right. simpl. apply (proj1 (has_agent_In idx_agent _ b)).
                 pose proof (tree_root_agent fuel' hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl) as Hr. rewrite <- Eright in Hr. simpl in Hr. subst rroot. simpl in Hr. exact Hr.
           ++ subst rroot. split.
              ** apply (proj2 (has_agent_In idx_agent _ a)). simpl. right. rewrite map_app. apply in_app_iff. right. simpl. apply (proj1 (has_agent_In idx_agent _ a)).
                 pose proof (tree_root_agent fuel' hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl) as Hr. rewrite <- Eright in Hr. simpl in Hr. exact Hr.
              ** injection Hb as Hq Hb. subst b q. apply (proj2 (has_agent_In idx_agent _ start)). simpl. left. reflexivity.
        -- apply in_app_or in Hin. destruct Hin as [Hin|Hin].
           ++ pose proof (IH lo (S start) lvl a b p q) as H. rewrite <- Eleft in H. destruct (H Hin) as [Ha Hb].
              split; apply (proj2 (has_agent_In idx_agent _ _)); simpl; right; rewrite map_app; apply in_app_iff; left; simpl; apply (proj1 (has_agent_In idx_agent _ _)); assumption.
           ++ pose proof (IH hi (tree_res_next (NodeRes lnet lroot lports lk) (S start)) lvl a b p q) as H. rewrite <- Eright in H. destruct (H Hin) as [Ha Hb].
              split; apply (proj2 (has_agent_In idx_agent _ _)); simpl; right; rewrite map_app; apply in_app_iff; right; simpl; apply (proj1 (has_agent_In idx_agent _ _)); assumption.
Qed.

(**************************************************************************)
(** ** Encode link shape *)

(** The shape of an [encode_aux] result under a context whose ports
    all have port numbers [1] or [2]: stored links have ports at most
    [2], and a stored link with both ports [0] joins two [IA] agents
    (only the [App] link joining a function output at port [0] can do
    this); remaining-context ports stay in [1, 2]; and a main-port
    output, when present as an agent of the net, is an [IA]. *)
Definition enc_shape (r : EncResult) : Prop :=
  (forall a b p q, In ((a, p), (b, q)) (nt_links (enc_net r)) ->
     p <= 2%nat /\ q <= 2%nat /\
     (p = 0%nat -> q = 0%nat -> has_agent idx_agent (enc_net r) a ->
      has_agent idx_agent (enc_net r) b ->
      agent_label idx_agent (enc_net r) a = Some IA /\ agent_label idx_agent (enc_net r) b = Some IA)) /\
  (forall pr, In pr (flat_ctx (enc_ctx r)) -> (1 <= snd pr)%nat /\ (snd pr <= 2)%nat) /\
  (snd (enc_out r) <= 2%nat /\
   (snd (enc_out r) = 0%nat -> has_agent idx_agent (enc_net r) (fst (enc_out r)) ->
    agent_label idx_agent (enc_net r) (fst (enc_out r)) = Some IA)).

Lemma app_f_out_IA : forall f a0 ctx k lvl,
  (snd (enc_out (encode_aux f ctx k lvl)) = 0%nat ->
   has_agent idx_agent (enc_net (encode_aux f ctx k lvl)) (fst (enc_out (encode_aux f ctx k lvl))) ->
   agent_label idx_agent (enc_net (encode_aux f ctx k lvl)) (fst (enc_out (encode_aux f ctx k lvl))) = Some IA) ->
  (forall pr, In pr (flat_ctx ctx) -> (1 <= snd pr)%nat /\ (snd pr <= 2)%nat) ->
  snd (enc_out (encode_aux f ctx k lvl)) = 0%nat ->
  has_agent idx_agent (enc_net (encode_aux (App f a0) ctx k lvl)) (fst (enc_out (encode_aux f ctx k lvl))) ->
  agent_label idx_agent (enc_net (encode_aux (App f a0) ctx k lvl)) (fst (enc_out (encode_aux f ctx k lvl))) = Some IA.
Proof.
  intros f a0 ctx k lvl Hout Hctx Hsnd Hhas.
  cbn [encode_aux] in Hhas |- *.
  destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
  simpl in Hhas |- *. rewrite Ha in Hhas. simpl in Hhas.
  rewrite Ha in |- *. simpl in |- *.
  destruct (enc_out_in f ctx k lvl) as [H1|[H2|H3]].
  - rewrite Hf in H1. simpl in H1.
    pose proof (Hout Hsnd H1) as Hl. simpl in Hl.
    rewrite !label_add_link.
    destruct (Nat.eq_dec ka (fst outf)) as [E|E].
    + subst ka. apply label_add_agent_self.
    + rewrite (label_add_agent_ne (idx_join netf neta) ka (fst outf) IA E).
      apply (label_join_left netf neta (fst outf) IA Hl).
  - rewrite Hf in H2. simpl in H2.
    pose proof (Hctx outf H2) as [Hlo _]. simpl in Hsnd. lia.
  - rewrite Hf in H3. simpl in H3. subst outf.
    apply (proj1 (has_agent_add_link_iff _ _ k)) in Hhas.
    apply (proj1 (has_agent_add_link_iff _ _ k)) in Hhas.
    apply (proj1 (has_agent_add_agent_iff (idx_join netf neta) ka k IA)) in Hhas.
    destruct Hhas as [Hka|Hhas].
    + subst k. rewrite !label_add_link. apply label_add_agent_self.
    + apply (proj1 (has_agent_join_iff netf neta k)) in Hhas.
      destruct Hhas as [Hrf|Hra].
      * pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in Hrf.
        pose proof (enc_start_IA f ctx k lvl k eq_refl Hrf) as Hl.
        rewrite Hf in Hl. simpl in Hl.
        rewrite !label_add_link.
        destruct (Nat.eq_dec ka k) as [E|E].
        -- subst ka. apply label_add_agent_self.
        -- simpl. rewrite (label_add_agent_ne (idx_join netf neta) ka k IA E).
           apply (label_join_left netf neta k IA Hl).
      * pose proof (f_equal enc_net Ha) as Hneta. simpl in Hneta. rewrite <- Hneta in Hra.
        pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) k Hra) as Hge.
        pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Hf in Hge2. simpl in Hge2.
        assert (Hkk : k = kf) by lia. subst kf.
        pose proof (enc_start_IA a0 ctxf k (S lvl) k eq_refl Hra) as Hl.
        rewrite Ha in Hl. simpl in Hl.
        rewrite !label_add_link. simpl.
        destruct (Nat.eq_dec ka k) as [E|E].
        -- subst ka. apply label_add_agent_self.
        -- rewrite (label_add_agent_ne (idx_join netf neta) ka k IA E).
           assert (Hnone : agent_label idx_agent netf k = None).
           { destruct (agent_label idx_agent netf k) as [la|] eqn:Hl2; [|reflexivity].
             exfalso. pose proof (label_Some_has_agent netf k la Hl2) as Hhas2.
             pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in Hhas2.
             pose proof (enc_net_ids_lt f ctx k lvl k Hhas2) as Hlt.
             pose proof (f_equal enc_k Hf) as Hk2. simpl in Hk2. lia. }
           rewrite (label_join_right netf neta k Hnone). exact Hl.
Qed.

Lemma enc_ctx_flat_subset : forall t ctx k lvl pr,
  In pr (flat_ctx (enc_ctx (encode_aux t ctx k lvl))) -> In pr (flat_ctx ctx).
Proof.
  intros t ctx k lvl pr Hin.
  pose proof (flat_ctx_entry_in (enc_ctx (encode_aux t ctx k lvl)) pr Hin) as [i Hi].
  rewrite (idx_encode_aux_consume t ctx k lvl i) in Hi.
  apply skipn_in in Hi.
  apply (proj2 (flat_ctx_in ctx pr)).
  exists (nth_entry ctx i). split.
  - unfold nth_entry.
    destruct (nth_in_or_default i ctx nil) as [Hmem|Hdef].
    + exact Hmem.
    + unfold nth_entry in Hi. rewrite Hdef in Hi. contradiction.
  - exact Hi.
Qed.

Lemma enc_link_port0_bounds : forall t ctx k lvl,
  (forall pr, In pr (flat_ctx ctx) -> (1 <= snd pr)%nat) ->
  forall a b p q,
    In (a, p, (b, q)) (nt_links (enc_net (encode_aux t ctx k lvl))) ->
    (p = 0 -> has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a \/
              k <= a <= enc_k (encode_aux t ctx k lvl)) /\
    (q = 0 -> has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) b \/
              k <= b <= enc_k (encode_aux t ctx k lvl)).
Proof.
  intros t. induction t as [n | body IH | f IHf a0 IHa]; intros ctx k lvl Hctx a b p q Hin.
  - simpl in Hin. destruct Hin.
  - destruct (length (occ_levels body 0 lvl)) as [|[|m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hin. rewrite Hlen in Hin. simpl in Hin. destruct Hin as [Hin|[Hin|Hin]].
      * rewrite Hb in Hin. simpl in Hin.
        assert (Hl : In ((a,p),(b,q)) (mk_link (k, 2) (kb, 0) :: nil)) by (simpl; left; exact Hin).
        apply mk_link_cases in Hl. destruct Hl as [[Hx Hy]|[Hx Hy]].
        -- injection Hx as Hp Hx. subst a p. injection Hy as Hq Hy. subst b q. split.
           ++ intros _. right. split.
              ** lia.
              ** cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                 pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
           ++ intros _. right. split.
              ** pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
              ** cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl. lia.
        -- injection Hx as Hp Hx. subst a p. injection Hy as Hq Hy. subst b q. split.
           ++ intros _. right. split.
              ** pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
              ** cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                 pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
           ++ intros H. discriminate H.
      * rewrite Hb in Hin. simpl in Hin.
        assert (Hl : In ((a,p),(b,q)) (mk_link (k, 1) outb :: nil)) by (simpl; left; exact Hin).
        apply mk_link_cases in Hl. destruct Hl as [[Hx Hy]|[Hx Hy]].
        -- injection Hx as Hp Hx. subst a p. subst outb. split.
           ++ intros H. discriminate H.
           ++ intros Hq0. right. split.
              ** pose proof (enc_out_in body (nil :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_ge body (nil :: ctx) (S k) lvl b H1) as Hge. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     pose proof (Hctx (b, q) H2). simpl in H. lia.
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q. lia.
              ** pose proof (enc_out_in body (nil :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_lt body (nil :: ctx) (S k) lvl b H1) as Hlt.
                     rewrite Hb in Hlt. simpl in Hlt.
                     cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                     pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     pose proof (Hctx (b, q) H2). simpl in H. lia.
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q.
                     cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                     pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
        -- injection Hy as Hq Hy. subst b q. subst outb. split.
           ++ intros Hp0. right. split.
              ** pose proof (enc_out_in body (nil :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_ge body (nil :: ctx) (S k) lvl a H1) as Hge. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     pose proof (Hctx (a, p) H2). simpl in H. lia.
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p. lia.
              ** pose proof (enc_out_in body (nil :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_lt body (nil :: ctx) (S k) lvl a H1) as Hlt.
                     rewrite Hb in Hlt. simpl in Hlt.
                     cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                     pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     pose proof (Hctx (a, p) H2). simpl in H. lia.
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p.
                     cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                     pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
           ++ intros H. discriminate H.
      * assert (Hctxb : forall pr, In pr (flat_ctx (nil :: ctx)) -> (1 <= snd pr)%nat).
        { intros pr Hpr. simpl in Hpr. apply (Hctx pr Hpr). }
        rewrite Hb in Hin. simpl in Hin.
        pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in Hin.
        pose proof (IH (nil :: ctx) (S k) lvl Hctxb a b p q Hin) as [H1 H2].
        split.
        -- intros Hp0. destruct (H1 Hp0) as [Hhas|Hbd].
           ++ left. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              apply (proj2 (has_agent_add_link_iff _ _ a)).
              apply (proj2 (has_agent_add_link_iff _ _ a)).
              apply (proj2 (has_agent_add_agent_iff _ k a IA)). right.
              apply (proj2 (has_agent_add_agent_iff _ kb a IE)). right.
              rewrite Hb in Hhas. simpl in Hhas. exact Hhas.
           ++ right. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              destruct Hbd as [Hlo Hhi]. rewrite Hb in Hhi. simpl in Hhi. lia.
        -- intros Hq0. destruct (H2 Hq0) as [Hhas|Hbd].
           ++ left. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              apply (proj2 (has_agent_add_link_iff _ _ b)).
              apply (proj2 (has_agent_add_link_iff _ _ b)).
              apply (proj2 (has_agent_add_agent_iff _ k b IA)). right.
              apply (proj2 (has_agent_add_agent_iff _ kb b IE)). right.
              rewrite Hb in Hhas. simpl in Hhas. exact Hhas.
           ++ right. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              destruct Hbd as [Hlo Hhi]. rewrite Hb in Hhi. simpl in Hhi. lia.
    + destruct (encode_aux body (cons (cons (k, 2) nil) ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      cbn [encode_aux] in Hin. rewrite Hlen in Hin. simpl in Hin. destruct Hin as [Hin|Hin].
      * rewrite Hb in Hin. simpl in Hin.
        assert (Hl : In ((a,p),(b,q)) (mk_link (k, 1) outb :: nil)) by (simpl; left; exact Hin).
        apply mk_link_cases in Hl. destruct Hl as [[Hx Hy]|[Hx Hy]].
        -- injection Hx as Hp Hx. subst a p. subst outb. split.
           ++ intros H. discriminate H.
           ++ intros Hq0. right. split.
              ** pose proof (enc_out_in body (((k, 2) :: nil) :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx) (S k) lvl b H1) as Hge. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     simpl in H2. destruct H2 as [H2|H2].
                     { injection H2 as Hq2 Hb2. subst b q. lia. }
                     { pose proof (Hctx (b, q) H2). simpl in H. lia. }
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q. lia.
              ** pose proof (enc_out_in body (((k, 2) :: nil) :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_lt body (((k, 2) :: nil) :: ctx) (S k) lvl b H1) as Hlt.
                     rewrite Hb in Hlt. simpl in Hlt. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     simpl in H2. destruct H2 as [H2|H2].
                     { injection H2 as Hq2 Hb2. subst b q. lia. }
                     { pose proof (Hctx (b, q) H2). simpl in H. lia. }
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q.
                     cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                     pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
        -- injection Hy as Hq Hy. subst b q. subst outb. split.
           ++ intros Hp0. right. split.
              ** pose proof (enc_out_in body (((k, 2) :: nil) :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx) (S k) lvl a H1) as Hge. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     simpl in H2. destruct H2 as [H2|H2].
                     { injection H2 as Hp2 Ha2. subst a p. lia. }
                     { pose proof (Hctx (a, p) H2). simpl in H. lia. }
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p. lia.
              ** pose proof (enc_out_in body (((k, 2) :: nil) :: ctx) (S k) lvl) as [H1|[H2|H3]].
                 --- rewrite Hb in H1. simpl in H1.
                     pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                     pose proof (enc_net_ids_lt body (((k, 2) :: nil) :: ctx) (S k) lvl a H1) as Hlt.
                     rewrite Hb in Hlt. simpl in Hlt. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl. lia.
                 --- rewrite Hb in H2. simpl in H2.
                     simpl in H2. destruct H2 as [H2|H2].
                     { injection H2 as Hp2 Ha2. subst a p. lia. }
                     { pose proof (Hctx (a, p) H2). simpl in H. lia. }
                 --- rewrite Hb in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p.
                     cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
                     pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge. lia.
           ++ intros H. discriminate H.
      * assert (Hctxb : forall pr, In pr (flat_ctx (((k, 2) :: nil) :: ctx)) -> (1 <= snd pr)%nat).
        { intros pr Hpr. simpl in Hpr. destruct Hpr as [Hpr|Hpr].
          - subst pr. simpl. lia.
          - apply (Hctx pr Hpr). }
        rewrite Hb in Hin. simpl in Hin.
        pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in Hin.
        pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hctxb a b p q Hin) as [H1 H2].
        split.
        -- intros Hp0. destruct (H1 Hp0) as [Hhas|Hbd].
           ++ left. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              apply (proj2 (has_agent_add_link_iff _ _ a)).
              apply (proj2 (has_agent_add_agent_iff _ k a IA)). right.
              rewrite Hb in Hhas. simpl in Hhas. exact Hhas.
           ++ right. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              destruct Hbd as [Hlo Hhi]. rewrite Hb in Hhi. simpl in Hhi. lia.
        -- intros Hq0. destruct (H2 Hq0) as [Hhas|Hbd].
           ++ left. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              apply (proj2 (has_agent_add_link_iff _ _ b)).
              apply (proj2 (has_agent_add_agent_iff _ k b IA)). right.
              rewrite Hb in Hhas. simpl in Hhas. exact Hhas.
           ++ right. cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl.
              destruct Hbd as [Hlo Hhi]. rewrite Hb in Hhi. simpl in Hhi. lia.
    + cbn [encode_aux] in Hin. rewrite Hlen in Hin. simpl in Hin.
      destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [o | tnet troot tports tk] eqn:Htree.
      * exfalso.
        pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
        unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hl _]. lia.
      * simpl in Hin. destruct Hin as [Hin|[Hin|Hin]].
        -- assert (Hl : In ((a,p),(b,q)) (mk_link (k, 2) troot :: nil)) by (simpl; left; exact Hin).
           apply mk_link_cases in Hl. destruct Hl as [[Hx Hy]|[Hx Hy]].
           ++ injection Hx as Hp Hx. subst a p.
              pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
              unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]].
              rewrite Hroot in Hy. injection Hy as Hq Hy. subst b q. split.
              ** intros H. discriminate H.
              ** intros _. right. split.
                 --- lia.
                 --- cbn [encode_aux]. rewrite Hlen. simpl. unfold build_tree. rewrite Htree. simpl.
                     pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge. lia.
           ++ injection Hy as Hq Hy. subst b q.
              pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
              unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]].
              rewrite Hroot in Hx. injection Hx as Hp Hx. subst a p. split.
              ** intros _. right. split.
                 --- lia.
                 --- cbn [encode_aux]. rewrite Hlen. simpl. unfold build_tree. rewrite Htree. simpl.
                     pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge. lia.
              ** intros H. discriminate H.
        -- destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
           simpl in Hin.
           assert (Hports : forall pr, In pr tports -> snd pr = 1%nat \/ snd pr = 2%nat).
           { intros pr Hpr. pose proof (tree_ports_shape (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl nil ltac:(intros pr0 Hpr0; simpl in Hpr0; destruct Hpr0) pr) as Hsh.
             unfold build_tree in Htree. rewrite Htree in Hsh. simpl in Hsh. apply Hsh. exact Hpr. }
           assert (Hl : In ((a,p),(b,q)) (mk_link (k, 1) outb :: nil)) by (simpl; left; exact Hin).
           apply mk_link_cases in Hl. destruct Hl as [[Hx Hy]|[Hx Hy]].
           ++ injection Hx as Hp Hx. subst a p. subst outb. split.
              ** intros H. discriminate H.
              ** intros Hq0. right. split.
                 --- pose proof (enc_out_in body (tports :: ctx) tk lvl) as [H1|[H2|H3]].
                     ++++ rewrite Hb in H1. simpl in H1.
                          pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                          pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl b H1) as Hge.
                          pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                          unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]].
                          lia.
                     ++++ rewrite Hb in H2. simpl in H2.
                          apply in_app_or in H2. destruct H2 as [H2|H2].
                          { pose proof (Hports (b, q) H2). simpl in H. lia. }
                          { pose proof (Hctx (b, q) H2). simpl in H. lia. }
                     ++++ rewrite Hb in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q.
                          pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                          unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]]. lia.
                 --- pose proof (enc_out_in body (tports :: ctx) tk lvl) as [H1|[H2|H3]].
                     ++++ rewrite Hb in H1. simpl in H1.
                          pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                          pose proof (enc_net_ids_lt body (tports :: ctx) tk lvl b H1) as Hlt.
                          rewrite Hb in Hlt. simpl in Hlt. cbn [encode_aux]. rewrite Hlen. simpl.
                          try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl. rewrite Hb. simpl. lia.
                     ++++ rewrite Hb in H2. simpl in H2.
                          apply in_app_or in H2. destruct H2 as [H2|H2].
                          { pose proof (Hports (b, q) H2). simpl in H. lia. }
                          { pose proof (Hctx (b, q) H2). simpl in H. lia. }
                     ++++ rewrite Hb in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q.
                          cbn [encode_aux]. rewrite Hlen. simpl.
                          try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl.
                          pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge. lia.
           ++ injection Hy as Hq Hy. subst b q. subst outb. split.
              ** intros Hp0. right. split.
                 --- pose proof (enc_out_in body (tports :: ctx) tk lvl) as [H1|[H2|H3]].
                     ++++ rewrite Hb in H1. simpl in H1.
                          pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                          pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl a H1) as Hge.
                          pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                          unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]].
                          lia.
                     ++++ rewrite Hb in H2. simpl in H2.
                          apply in_app_or in H2. destruct H2 as [H2|H2].
                          { pose proof (Hports (a, p) H2). simpl in H. lia. }
                          { pose proof (Hctx (a, p) H2). simpl in H. lia. }
                     ++++ rewrite Hb in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p.
                          pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                          unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]]. lia.
                 --- pose proof (enc_out_in body (tports :: ctx) tk lvl) as [H1|[H2|H3]].
                     ++++ rewrite Hb in H1. simpl in H1.
                          pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                          pose proof (enc_net_ids_lt body (tports :: ctx) tk lvl a H1) as Hlt.
                          rewrite Hb in Hlt. simpl in Hlt. cbn [encode_aux]. rewrite Hlen. simpl.
                          try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl. rewrite Hb. simpl. lia.
                     ++++ rewrite Hb in H2. simpl in H2.
                          apply in_app_or in H2. destruct H2 as [H2|H2].
                          { pose proof (Hports (a, p) H2). simpl in H. lia. }
                          { pose proof (Hctx (a, p) H2). simpl in H. lia. }
                     ++++ rewrite Hb in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p.
                          cbn [encode_aux]. rewrite Hlen. simpl.
                          try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl.
                          pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge. lia.
              ** intros H. discriminate H.
        -- assert (Hports : forall pr, In pr tports -> snd pr = 1%nat \/ snd pr = 2%nat).
           { intros pr Hpr. pose proof (tree_ports_shape (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl nil ltac:(intros pr0 Hpr0; simpl in Hpr0; destruct Hpr0) pr) as Hsh.
             unfold build_tree in Htree. rewrite Htree in Hsh. simpl in Hsh. apply Hsh. exact Hpr. }
           assert (Hctxb : forall pr, In pr (flat_ctx (tports :: ctx)) -> (1 <= snd pr)%nat).
           { intros pr Hpr. simpl in Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr|Hpr].
             - pose proof (Hports pr Hpr). lia.
             - apply (Hctx pr Hpr). }
           apply in_app_or in Hin. destruct Hin as [Hin|Hin].
           ++ assert (Hin' : In ((a, p), (b, q)) (nt_links (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)))).
              { unfold build_tree in Htree. rewrite Htree. simpl. exact Hin. }
              pose proof (tree_link_endpoint_agent (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a b p q Hin') as [Ha Hb].
              unfold build_tree in Htree. rewrite Htree in Ha. simpl in Ha. rewrite Htree in Hb. simpl in Hb.
              split.
              ** intros _. left. cbn [encode_aux]. rewrite Hlen. simpl. unfold build_tree. rewrite Htree. simpl.
                 repeat (apply (proj2 (has_agent_add_link_iff _ _ _)) || apply (proj2 (has_agent_add_agent_iff _ _ _ _))).
                 right. apply (proj2 (has_agent_join_iff _ _ a)). left. exact Ha.
              ** intros _. left. cbn [encode_aux]. rewrite Hlen. simpl. unfold build_tree. rewrite Htree. simpl.
                 repeat (apply (proj2 (has_agent_add_link_iff _ _ _)) || apply (proj2 (has_agent_add_agent_iff _ _ _ _))).
                 right. apply (proj2 (has_agent_join_iff _ _ b)). left. exact Hb.
           ++ pose proof (IH (tports :: ctx) tk lvl Hctxb a b p q Hin) as [H1 H2].
              split.
              ** intros Hp0. destruct (H1 Hp0) as [Hhas|Hbd].
                 --- left. cbn [encode_aux]. rewrite Hlen. simpl.
                     try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl.
                     repeat (apply (proj2 (has_agent_add_link_iff _ _ _)) || apply (proj2 (has_agent_add_agent_iff _ _ _ _))).
                     right. apply (proj2 (has_agent_join_iff _ _ a)). right. exact Hhas.
                 --- right. cbn [encode_aux]. rewrite Hlen. simpl.
                     try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl.
                     destruct Hbd as [Hlo Hhi].
                     pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                     rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]]. lia.
              ** intros Hq0. destruct (H2 Hq0) as [Hhas|Hbd].
                 --- left. cbn [encode_aux]. rewrite Hlen. simpl.
                     try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl.
                     repeat (apply (proj2 (has_agent_add_link_iff _ _ _)) || apply (proj2 (has_agent_add_agent_iff _ _ _ _))).
                     right. apply (proj2 (has_agent_join_iff _ _ b)). right. exact Hhas.
                 --- right. cbn [encode_aux]. rewrite Hlen. simpl.
                     try unfold build_tree in Htree. try unfold build_tree. rewrite Htree. simpl.
                     destruct Hbd as [Hlo Hhi].
                     pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                     rewrite Htree in Hspec. destruct Hspec as [Hplen [Hnd [Hroot [Htk [_ _]]]]]. lia.
  - destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    assert (Hctxf : forall pr, In pr (flat_ctx ctxf) -> (1 <= snd pr)%nat).
    { intros pr Hpr. apply (Hctx pr). eapply enc_ctx_flat_subset. rewrite Hf. exact Hpr. }
    cbn [encode_aux] in Hin. rewrite Hf in Hin. simpl in Hin. rewrite Ha in Hin. simpl in Hin.
    destruct Hin as [Hin|[Hin|Hin]].
    * assert (Hl : In ((a,p),(b,q)) (mk_link (ka, 2) outa :: nil)) by (simpl; left; exact Hin).
      apply mk_link_cases in Hl. destruct Hl as [[Hx Hy]|[Hx Hy]].
      -- injection Hx as Hp Hx. subst a p. subst outa. split.
         ++ intros H. discriminate H.
         ++ intros Hq0. right. split.
            ** pose proof (enc_out_in a0 ctxf kf (S lvl)) as [H1|[H2|H3]].
               --- rewrite Ha in H1. simpl in H1.
                   pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) b H1) as Hge.
                   pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf. lia.
               --- rewrite Ha in H2. simpl in H2. pose proof (Hctxf (b, q) H2). simpl in H. lia.
               --- rewrite Ha in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q.
                   pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf. lia.
            ** pose proof (enc_out_in a0 ctxf kf (S lvl)) as [H1|[H2|H3]].
               --- rewrite Ha in H1. simpl in H1.
                   pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_lt a0 ctxf kf (S lvl) b H1) as Hlt.
                   rewrite Ha in Hlt. simpl in Hlt. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
               --- rewrite Ha in H2. simpl in H2. pose proof (Hctxf (b, q) H2). simpl in H. lia.
               --- rewrite Ha in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q.
                   pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge.
                   cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
      -- injection Hy as Hq Hy. subst b q. subst outa. split.
         ++ intros Hp0. right. split.
            ** pose proof (enc_out_in a0 ctxf kf (S lvl)) as [H1|[H2|H3]].
               --- rewrite Ha in H1. simpl in H1.
                   pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) a H1) as Hge.
                   pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf. lia.
               --- rewrite Ha in H2. simpl in H2. pose proof (Hctxf (a, p) H2). simpl in H. lia.
               --- rewrite Ha in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p.
                   pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf. lia.
            ** pose proof (enc_out_in a0 ctxf kf (S lvl)) as [H1|[H2|H3]].
               --- rewrite Ha in H1. simpl in H1.
                   pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_lt a0 ctxf kf (S lvl) a H1) as Hlt.
                   rewrite Ha in Hlt. simpl in Hlt. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
               --- rewrite Ha in H2. simpl in H2. pose proof (Hctxf (a, p) H2). simpl in H. lia.
               --- rewrite Ha in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p.
                   pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge.
                   cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
         ++ intros H. discriminate H.
    * assert (Hl : In ((a,p),(b,q)) (mk_link (ka, 0) outf :: nil)) by (simpl; left; exact Hin).
      apply mk_link_cases in Hl. destruct Hl as [[Hx Hy]|[Hx Hy]].
      -- injection Hx as Hp Hx. subst a p. subst outf. split.
         ++ intros Hp0. right. split.
            ** pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf.
               pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge. lia.
            ** cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
         ++ intros Hq0. right. split.
            ** pose proof (enc_out_in f ctx k lvl) as [H1|[H2|H3]].
               --- rewrite Hf in H1. simpl in H1.
                   pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_ge f ctx k lvl b H1) as Hge. lia.
               --- rewrite Hf in H2. simpl in H2. pose proof (Hctx (b, q) H2). simpl in H. lia.
               --- rewrite Hf in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q. lia.
            ** pose proof (enc_out_in f ctx k lvl) as [H1|[H2|H3]].
               --- rewrite Hf in H1. simpl in H1.
                   pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_lt f ctx k lvl b H1) as Hlt.
                   rewrite Hf in Hlt. simpl in Hlt.
                   pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge.
                   cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
               --- rewrite Hf in H2. simpl in H2. pose proof (Hctx (b, q) H2). simpl in H. lia.
               --- rewrite Hf in H3. simpl in H3. injection H3 as Hq2 Hb2. subst b q.
                   cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
                   pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf.
                   pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge. lia.
      -- injection Hy as Hq Hy. subst b q. subst outf. split.
         ++ intros Hp0. right. split.
            ** pose proof (enc_out_in f ctx k lvl) as [H1|[H2|H3]].
               --- rewrite Hf in H1. simpl in H1.
                   pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_ge f ctx k lvl a H1) as Hge. lia.
               --- rewrite Hf in H2. simpl in H2. pose proof (Hctx (a, p) H2). simpl in H. lia.
               --- rewrite Hf in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p. lia.
            ** pose proof (enc_out_in f ctx k lvl) as [H1|[H2|H3]].
               --- rewrite Hf in H1. simpl in H1.
                   pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in H1.
                   pose proof (enc_net_ids_lt f ctx k lvl a H1) as Hlt.
                   rewrite Hf in Hlt. simpl in Hlt.
                   pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge.
                   cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
               --- rewrite Hf in H2. simpl in H2. pose proof (Hctx (a, p) H2). simpl in H. lia.
               --- rewrite Hf in H3. simpl in H3. injection H3 as Hp2 Ha2. subst a p.
                   cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
                   pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf.
                   pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge. lia.
         ++ intros Hq0. right. split.
            ** pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf.
               pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge. lia.
            ** cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. lia.
    * assert (Htrans_f : forall id, has_agent idx_agent (enc_net (encode_aux f ctx k lvl)) id -> has_agent idx_agent (enc_net (encode_aux (App f a0) ctx k lvl)) id).
      { intros id Ha0. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
        apply (proj2 (has_agent_add_link_iff _ (mk_link (ka, 2) outa) id)).
        apply (proj2 (has_agent_add_link_iff _ (mk_link (ka, 0) outf) id)).
        apply (proj2 (has_agent_add_agent_iff _ ka id IA)).
        right. apply (proj2 (has_agent_join_iff _ _ id)). left.
        rewrite Hf in Ha0. simpl in Ha0. exact Ha0. }
      assert (Htrans_a : forall id, has_agent idx_agent (enc_net (encode_aux a0 ctxf kf (S lvl))) id -> has_agent idx_agent (enc_net (encode_aux (App f a0) ctx k lvl)) id).
      { intros id Ha0. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
        apply (proj2 (has_agent_add_link_iff _ (mk_link (ka, 2) outa) id)).
        apply (proj2 (has_agent_add_link_iff _ (mk_link (ka, 0) outf) id)).
        apply (proj2 (has_agent_add_agent_iff _ ka id IA)).
        right. apply (proj2 (has_agent_join_iff _ _ id)). right.
        rewrite Ha in Ha0. simpl in Ha0. exact Ha0. }
      apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      -- pose proof (f_equal enc_net Hf) as Hnetf. simpl in Hnetf. rewrite <- Hnetf in Hin.
         pose proof (IHf ctx k lvl Hctx a b p q Hin) as [H1 H2].
         split.
         ++ intros Hp0. destruct (H1 Hp0) as [Hhas|Hbd].
            ** left. apply (Htrans_f a Hhas).
            ** right. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
               destruct Hbd as [Hlo Hhi]. rewrite Hf in Hhi. simpl in Hhi.
               pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge. lia.
         ++ intros Hq0. destruct (H2 Hq0) as [Hhas|Hbd].
            ** left. apply (Htrans_f b Hhas).
            ** right. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
               destruct Hbd as [Hlo Hhi]. rewrite Hf in Hhi. simpl in Hhi.
               pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge. lia.
      -- pose proof (f_equal enc_net Ha) as Hneta. simpl in Hneta. rewrite <- Hneta in Hin.
         pose proof (IHa ctxf kf (S lvl) Hctxf a b p q Hin) as [H1 H2].
         split.
         ++ intros Hp0. destruct (H1 Hp0) as [Hhas|Hbd].
            ** left. apply (Htrans_a a Hhas).
            ** right. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
               destruct Hbd as [Hlo Hhi]. rewrite Ha in Hhi. simpl in Hhi.
               pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf. lia.
         ++ intros Hq0. destruct (H2 Hq0) as [Hhas|Hbd].
            ** left. apply (Htrans_a b Hhas).
            ** right. cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl.
               destruct Hbd as [Hlo Hhi]. rewrite Ha in Hhi. simpl in Hhi.
               pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf. lia.
Qed.

Lemma enc_both0_endpoint_lt : forall t ctx k lvl,
  (forall pr, In pr (flat_ctx ctx) -> (1 <= snd pr)%nat) ->
  forall a b,
  In (a, 0, (b, 0)) (nt_links (enc_net (encode_aux t ctx k lvl))) ->
  a < enc_k (encode_aux t ctx k lvl) /\ b < enc_k (encode_aux t ctx k lvl).
Proof.
  intros t. induction t as [n | body IH | f IHf a0 IHa]; intros ctx k lvl Hctx a b Hin.
  - simpl in Hin. destruct Hin.
  - destruct (length (occ_levels body 0 lvl)) as [|[|m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      assert (Hctxb : forall pr, In pr (flat_ctx (nil :: ctx)) -> (1 <= snd pr)%nat).
      { intros pr Hpr. simpl in Hpr. apply (Hctx pr Hpr). }
      cbn [encode_aux] in Hin. rewrite Hlen in Hin. simpl in Hin.
      destruct Hin as [Hin|[Hin|Hin]].
      * rewrite Hb in Hin. simpl in Hin. unfold mk_link in Hin. simpl in Hin.
        destruct (Nat.eqb k kb), (Nat.ltb k kb); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1.
      * destruct outb as [ob op]. rewrite Hb in Hin. simpl in Hin. unfold mk_link in Hin. simpl in Hin.
        destruct op as [|op']; simpl in Hin.
        all: destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1 || discriminate H2.
      * pose proof (IH (nil :: ctx) (S k) lvl Hctxb a b Hin) as [H1 H2]. rewrite Hb in H1, H2. simpl in H1, H2.
        cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl. split; lia.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      assert (Hctxb : forall pr, In pr (flat_ctx (((k, 2) :: nil) :: ctx)) -> (1 <= snd pr)%nat).
      { intros pr Hpr. simpl in Hpr. destruct Hpr as [Hpr|Hpr].
        - subst pr. simpl. lia.
        - apply (Hctx pr Hpr). }
      cbn [encode_aux] in Hin. rewrite Hlen in Hin. simpl in Hin.
      destruct Hin as [Hin|Hin].
      * destruct outb as [ob op]. rewrite Hb in Hin. simpl in Hin. unfold mk_link in Hin. simpl in Hin.
        destruct op as [|op']; simpl in Hin.
        all: destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1 || discriminate H2.
      * pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hctxb a b Hin) as [H1 H2]. rewrite Hb in H1, H2. simpl in H1, H2.
        cbn [encode_aux]. rewrite Hlen. simpl. rewrite Hb. simpl. split; exact H1 || exact H2.
    + cbn [encode_aux] in Hin. rewrite Hlen in Hin. simpl in Hin.
      destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [o | tnet troot tports tk] eqn:Htree.
      * exfalso.
        pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
        unfold build_tree in Htree. rewrite Htree in Hspec. destruct Hspec as [Hl _]. lia.
      * simpl in Hin. destruct Hin as [Hin|[Hin|Hin]].
        -- destruct troot as [tr tp]. unfold mk_link in Hin. simpl in Hin.
           destruct tp as [|tp']; simpl in Hin.
           destruct (Nat.eqb k tr), (Nat.ltb k tr); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1 || discriminate H2.
           destruct tp' as [|tp'']; simpl in Hin.
           all: destruct (Nat.eqb k tr), (Nat.ltb k tr); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1 || discriminate H2.
        -- destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
           simpl in Hin. destruct outb as [ob op]. unfold mk_link in Hin. simpl in Hin.
           destruct op as [|op']; simpl in Hin.
           all: destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1 || discriminate H2.
        -- assert (Hports : forall pr, In pr tports -> snd pr = 1%nat \/ snd pr = 2%nat).
           { intros pr Hpr. pose proof (tree_ports_shape (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl nil ltac:(intros pr0 Hpr0; simpl in Hpr0; destruct Hpr0) pr) as Hsh.
             unfold build_tree in Htree. rewrite Htree in Hsh. simpl in Hsh. apply Hsh. exact Hpr. }
           assert (Hctxb : forall pr, In pr (flat_ctx (tports :: ctx)) -> (1 <= snd pr)%nat).
           { intros pr Hpr. simpl in Hpr. apply in_app_or in Hpr. destruct Hpr as [Hpr|Hpr].
             - pose proof (Hports pr Hpr). lia.
             - apply (Hctx pr Hpr). }
           destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
           apply in_app_or in Hin. destruct Hin as [Hin|Hin].
           ++ assert (Hin' : In (a, 0, (b, 0)) (nt_links (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)))).
              { unfold build_tree in Htree. rewrite Htree. simpl. exact Hin. }
              pose proof (tree_link_endpoint_agent (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a b 0 0 Hin') as [Ha Hb2].
              pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a Ha) as Hlt.
              pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl b Hb2) as Hlt2.
              pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge. rewrite Hb in Hge. simpl in Hge.
              unfold build_tree in Htree. rewrite Htree in Hlt, Hlt2. simpl in Hlt, Hlt2.
              cbn [encode_aux]. rewrite Hlen. simpl. unfold build_tree. rewrite Htree. simpl. rewrite Hb. simpl. split; lia.
           ++ rewrite <- Hb in Hin.
              pose proof (IH (tports :: ctx) tk lvl Hctxb a b Hin) as [H1 H2]. rewrite Hb in H1, H2. simpl in H1, H2.
              pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge. rewrite Hb in Hge. simpl in Hge.
              cbn [encode_aux]. rewrite Hlen. simpl. unfold build_tree. unfold build_tree in Htree. rewrite Htree. simpl. rewrite Hb. simpl. split; lia.
  - destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    assert (Hctxf : forall pr, In pr (flat_ctx ctxf) -> (1 <= snd pr)%nat).
    { intros pr Hpr. apply (Hctx pr). eapply enc_ctx_flat_subset. rewrite Hf. exact Hpr. }
    cbn [encode_aux] in Hin. rewrite Hf in Hin. simpl in Hin. rewrite Ha in Hin. simpl in Hin.
    destruct Hin as [Hin|[Hin|Hin]].
    * destruct outa as [oa op]. unfold mk_link in Hin. simpl in Hin.
      destruct op as [|op']; simpl in Hin.
      destruct (Nat.eqb ka oa), (Nat.ltb ka oa); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1 || discriminate H2.
      destruct op' as [|op'']; simpl in Hin.
      all: destruct (Nat.eqb ka oa), (Nat.ltb ka oa); simpl in Hin; injection Hin as H2 H1 H; discriminate H || discriminate H1 || discriminate H2.
    * destruct outf as [ofid op]. unfold mk_link in Hin. simpl in Hin.
      destruct (Nat.eqb ka ofid), (Nat.ltb ka ofid); simpl in Hin; injection Hin as H2 H1.
      all: subst a b op.
      all: pose proof (enc_out_in f ctx k lvl) as [H1'|[H2'|H3']].
      all: (try (rewrite Hf in H1'); try (rewrite Hf in H2'); try (rewrite Hf in H3')).
      all: (try (simpl in H1'); try (simpl in H2'); try (simpl in H3')).
      all: (cbn [encode_aux]; rewrite Hf; simpl; rewrite Ha; simpl).
      all: (pose proof (idx_enc_k_ge f ctx k lvl) as Hkf; rewrite Hf in Hkf; simpl in Hkf).
      all: (pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge; rewrite Ha in Hge; simpl in Hge).
      all: try (pose proof (f_equal enc_net Hf) as Hnet; simpl in Hnet; rewrite <- Hnet in H1'; pose proof (enc_net_ids_lt f ctx k lvl _ H1') as Hlt; rewrite Hf in Hlt; simpl in Hlt; split; lia).
      all: try (pose proof (Hctx _ H2'); simpl in H; lia).
      all: try (injection H3' as Hop Hof; subst; split; lia).
      all: injection H3' as Heq.
      subst ofid. split; lia.
      all: (rewrite Heq in *; split; lia).
    * apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      -- pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet. rewrite <- Hnet in Hin.
         pose proof (IHf ctx k lvl Hctx a b Hin) as [H1 H2]. rewrite Hf in H1, H2. simpl in H1, H2.
         pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge.
         cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. split; lia.
      -- pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet. rewrite <- Hnet in Hin.
         pose proof (IHa ctxf kf (S lvl) Hctxf a b Hin) as [H1 H2]. rewrite Ha in H1, H2. simpl in H1, H2.
         cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. simpl. split; lia.
Qed.
Lemma encode_aux_shape : forall t ctx k lvl,
  (forall pr, In pr (flat_ctx ctx) -> (1 <= snd pr)%nat /\ (snd pr <= 2)%nat) ->
  enc_shape (encode_aux t ctx k lvl).
Proof.
  intros t.
  induction t as [n | body IH | f IHf a0 IHa]; intros ctx k lvl Hctx.
  - unfold enc_shape.
    cbn [encode_aux].
    simpl.
    split; [| split].
    + intros a b p q Hin.
      destruct Hin.
    + intros pr Hpr.
      assert (Hmem : In pr (flat_ctx ctx)).
      { apply (flat_ctx_drop_head_in ctx n pr Hpr). }
      apply Hctx.
      exact Hmem.
    + split.
      * destruct (nth_entry ctx n) as [| [a0 p0]] eqn:He.
        -- simpl.
           lia.
        -- assert (Hmem : In (a0, p0) (flat_ctx ctx)).
           { unfold nth_entry in He.
             destruct (nth_in_or_default n ctx nil) as [Hmem|Hdef].
             ++ apply in_flat_map.
                exists (nth n ctx nil).
                split.
                ** exact Hmem.
                ** rewrite He.
                   simpl.
                   left.
                   reflexivity.
             ++ rewrite Hdef in He.
                discriminate He. }
           pose proof (Hctx (a0, p0) Hmem) as [Hlo Hhi].
           simpl in Hhi.
           simpl.
           lia.
      * intros Hsnd Hhas.
        destruct Hhas.
        reflexivity.
  - destruct (length (occ_levels body 0 lvl)) as [|[|m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      assert (Hctxb : forall pr, In pr (flat_ctx (nil :: ctx)) -> (1 <= snd pr)%nat /\ (snd pr <= 2)%nat).
      { intros pr Hpr.
        simpl in Hpr.
        apply (Hctx pr Hpr). }
      assert (Hctxb1 : forall pr, In pr (flat_ctx (nil :: ctx)) -> (1 <= snd pr)%nat).
      { intros pr Hpr.
        apply (proj1 (Hctxb pr Hpr)). }
      pose proof (IH (nil :: ctx) (S k) lvl Hctxb) as IHb.
      rewrite Hb in IHb.
      simpl in IHb.
      cbn [encode_aux].
      rewrite Hlen.
      simpl.
      rewrite Hb.
      simpl.
      unfold enc_shape.
      simpl.
      split; [| split].
      * intros a b p q Hin.
        destruct Hin as [Hin|[Hin|Hin]].
        -- unfold mk_link in Hin.
           simpl in Hin.
           destruct (Nat.eqb k kb), (Nat.ltb k kb); simpl in Hin; injection Hin as H2 H1 H; subst.
           all: split; [lia | split; [lia |]]; intros H1 H2 _ _; lia.
        -- destruct outb as [ob op].
           unfold mk_link in Hin.
           simpl in Hin.
           destruct op as [|op']; simpl in Hin.
           ++ destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; subst.
              all: split; [lia | split; [lia |]]; intros H1 H2 _ _; lia.
           ++ destruct op' as [|op'']; simpl in Hin.
              all: destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; subst.
              all: (destruct IHb as [_ [_ Hout]]; simpl in Hout; split; [lia | split; [lia |]]; intros H1 H2 _ _; lia).
        -- destruct IHb as [Hlinks [Hctx_out Hout]].
           pose proof (Hlinks a b p q Hin) as [Hpb [Hqb Hboth]].
           split; [exact Hpb | split; [exact Hqb |]].
           intros Hp0 Hq0 Ha Hb2.
           assert (Ha_ne_k : k <> a).
           { intros E.
             subst a.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (proj1 (enc_link_port0_bounds body (nil :: ctx) (S k) lvl Hctxb1 k b p q Hin) Hp0) as [Hhas|Hbd].
             - pose proof (enc_net_ids_ge body (nil :: ctx) (S k) lvl k Hhas).
               lia.
             - lia. }
           assert (Ha_ne_kb : kb <> a).
           { intros E.
             subst a.
             rewrite Hp0, Hq0 in Hin.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (enc_both0_endpoint_lt body (nil :: ctx) (S k) lvl Hctxb1 kb b Hin) as [Hlt _].
             rewrite Hb in Hlt.
             simpl in Hlt.
             lia. }
           assert (Hb_ne_k : k <> b).
           { intros E.
             subst b.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (proj2 (enc_link_port0_bounds body (nil :: ctx) (S k) lvl Hctxb1 a k p q Hin) Hq0) as [Hhas|Hbd].
             - pose proof (enc_net_ids_ge body (nil :: ctx) (S k) lvl k Hhas).
               lia.
             - lia. }
           assert (Hb_ne_kb : kb <> b).
           { intros E.
             subst b.
             rewrite Hp0, Hq0 in Hin.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (enc_both0_endpoint_lt body (nil :: ctx) (S k) lvl Hctxb1 a kb Hin) as [_ Hlt].
             rewrite Hb in Hlt.
             simpl in Hlt.
             lia. }
           assert (Ha_body : has_agent idx_agent netb a).
           { apply (proj1 (has_agent_add_link_iff _ _ a)) in Ha.
             apply (proj1 (has_agent_add_link_iff _ _ a)) in Ha.
             apply (proj1 (has_agent_add_agent_iff _ k a IA)) in Ha.
             destruct Ha as [E|Ha]; [congruence|].
             apply (proj1 (has_agent_add_agent_iff _ kb a IE)) in Ha.
             destruct Ha as [E|Ha]; [congruence|exact Ha]. }
           assert (Hb_body : has_agent idx_agent netb b).
           { apply (proj1 (has_agent_add_link_iff _ _ b)) in Hb2.
             apply (proj1 (has_agent_add_link_iff _ _ b)) in Hb2.
             apply (proj1 (has_agent_add_agent_iff _ k b IA)) in Hb2.
             destruct Hb2 as [E|Hb2]; [congruence|].
             apply (proj1 (has_agent_add_agent_iff _ kb b IE)) in Hb2.
             destruct Hb2 as [E|Hb2]; [congruence|exact Hb2]. }
           pose proof (Hboth Hp0 Hq0 Ha_body Hb_body) as [Hla Hlb].
           split.
           ++ rewrite !label_add_link.
              rewrite (label_add_agent_ne _ _ _ IA Ha_ne_k).
              rewrite (label_add_agent_ne _ _ _ IE Ha_ne_kb).
              exact Hla.
           ++ rewrite !label_add_link.
              rewrite (label_add_agent_ne _ _ _ IA Hb_ne_k).
              rewrite (label_add_agent_ne _ _ _ IE Hb_ne_kb).
              exact Hlb.
      * intros pr Hpr.
        destruct IHb as [_ [Hctx_out _]].
        destruct ctxb as [|l rest]; simpl in Hpr.
        -- contradiction.
        -- apply Hctx_out.
           apply in_app_iff.
           right.
           exact Hpr.
      * split.
        -- lia.
        -- intros _ Hhas.
           rewrite !label_add_link.
           rewrite label_add_agent_self.
           reflexivity.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      assert (Hctxb : forall pr, In pr (flat_ctx (((k, 2) :: nil) :: ctx)) -> (1 <= snd pr)%nat /\ (snd pr <= 2)%nat).
      { intros pr Hpr.
        simpl in Hpr.
        destruct Hpr as [Hpr|Hpr].
        - subst pr.
          simpl.
          lia.
        - apply (Hctx pr Hpr). }
      assert (Hctxb1 : forall pr, In pr (flat_ctx (((k, 2) :: nil) :: ctx)) -> (1 <= snd pr)%nat).
      { intros pr Hpr.
        apply (proj1 (Hctxb pr Hpr)). }
      pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hctxb) as IHb.
      rewrite Hb in IHb.
      simpl in IHb.
      cbn [encode_aux].
      rewrite Hlen.
      simpl.
      rewrite Hb.
      simpl.
      unfold enc_shape.
      simpl.
      split; [| split].
      * intros a b p q Hin.
        destruct Hin as [Hin|Hin].
        -- destruct outb as [ob op].
           unfold mk_link in Hin.
           simpl in Hin.
           destruct op as [|op']; simpl in Hin.
           ++ destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; subst.
              all: split; [lia | split; [lia |]]; intros H1 H2 _ _; lia.
           ++ destruct op' as [|op'']; simpl in Hin.
              all: destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; subst.
              all: (destruct IHb as [_ [_ Hout]]; simpl in Hout; split; [lia | split; [lia |]]; intros H1 H2 _ _; lia).
        -- destruct IHb as [Hlinks [Hctx_out Hout]].
           pose proof (Hlinks a b p q Hin) as [Hpb [Hqb Hboth]].
           split; [exact Hpb | split; [exact Hqb |]].
           intros Hp0 Hq0 Ha Hb2.
           assert (Ha_ne_k : k <> a).
           { intros E.
             subst a.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (proj1 (enc_link_port0_bounds body (((k, 2) :: nil) :: ctx) (S k) lvl Hctxb1 k b p q Hin) Hp0) as [Hhas|Hbd].
             - pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx) (S k) lvl k Hhas).
               lia.
             - lia. }
           assert (Ha_ne_kb : kb <> a).
           { intros E.
             subst a.
             rewrite Hp0, Hq0 in Hin.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (enc_both0_endpoint_lt body (((k, 2) :: nil) :: ctx) (S k) lvl Hctxb1 kb b Hin) as [Hlt _].
             rewrite Hb in Hlt.
             simpl in Hlt.
             lia. }
           assert (Hb_ne_k : k <> b).
           { intros E.
             subst b.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (proj2 (enc_link_port0_bounds body (((k, 2) :: nil) :: ctx) (S k) lvl Hctxb1 a k p q Hin) Hq0) as [Hhas|Hbd].
             - pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx) (S k) lvl k Hhas).
               lia.
             - lia. }
           assert (Hb_ne_kb : kb <> b).
           { intros E.
             subst b.
             rewrite Hp0, Hq0 in Hin.
             pose proof (f_equal enc_net Hb) as Hnet.
             simpl in Hnet.
             rewrite <- Hnet in Hin.
             pose proof (enc_both0_endpoint_lt body (((k, 2) :: nil) :: ctx) (S k) lvl Hctxb1 a kb Hin) as [_ Hlt].
             rewrite Hb in Hlt.
             simpl in Hlt.
             lia. }
           assert (Ha_body : has_agent idx_agent netb a).
           { apply (proj1 (has_agent_add_link_iff _ _ a)) in Ha.
             apply (proj1 (has_agent_add_agent_iff _ k a IA)) in Ha.
             destruct Ha as [E|Ha]; [congruence|exact Ha]. }
           assert (Hb_body : has_agent idx_agent netb b).
           { apply (proj1 (has_agent_add_link_iff _ _ b)) in Hb2.
             apply (proj1 (has_agent_add_agent_iff _ k b IA)) in Hb2.
             destruct Hb2 as [E|Hb2]; [congruence|exact Hb2]. }
           pose proof (Hboth Hp0 Hq0 Ha_body Hb_body) as [Hla Hlb].
           split.
           ++ rewrite !label_add_link.
              rewrite (label_add_agent_ne _ _ _ IA Ha_ne_k).
              exact Hla.
           ++ rewrite !label_add_link.
              rewrite (label_add_agent_ne _ _ _ IA Hb_ne_k).
              exact Hlb.
      * intros pr Hpr.
        destruct IHb as [_ [Hctx_out _]].
        destruct ctxb as [|l rest]; simpl in Hpr.
        -- contradiction.
        -- apply Hctx_out.
           apply in_app_iff.
           right.
           exact Hpr.
      * split.
        -- lia.
        -- intros _ Hhas.
           rewrite !label_add_link.
           rewrite label_add_agent_self.
           reflexivity.
    + cbn [encode_aux].
      rewrite Hlen.
      simpl.
      destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [o | tnet troot tports tk] eqn:Htree.
      * exfalso.
        pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
        unfold build_tree in Htree.
        rewrite Htree in Hspec.
        destruct Hspec as [Hl _].
        lia.
      * unfold enc_shape.
        simpl.
        split; [| split].
        -- destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
           assert (Hports : forall pr, In pr tports -> snd pr = 1%nat \/ snd pr = 2%nat).
           { intros pr Hpr.
             pose proof (tree_ports_shape (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl nil ltac:(intros pr0 Hpr0; simpl in Hpr0; destruct Hpr0) pr) as Hsh.
             unfold build_tree in Htree.
             rewrite Htree in Hsh.
             simpl in Hsh.
             apply Hsh.
             exact Hpr. }
           assert (Hctxb : forall pr, In pr (flat_ctx (tports :: ctx)) -> (1 <= snd pr)%nat /\ (snd pr <= 2)%nat).
           { intros pr Hpr.
             simpl in Hpr.
             apply in_app_or in Hpr.
             destruct Hpr as [Hpr|Hpr].
             - pose proof (Hports pr Hpr).
               lia.
             - apply (Hctx pr Hpr). }
           assert (Hctxb1 : forall pr, In pr (flat_ctx (tports :: ctx)) -> (1 <= snd pr)%nat).
           { intros pr Hpr.
             apply (proj1 (Hctxb pr Hpr)). }
           pose proof (IH (tports :: ctx) tk lvl Hctxb) as IHb.
           rewrite Hb in IHb.
           simpl in IHb.
           intros a b p q Hin.
           simpl in Hin.
           destruct Hin as [Hin|[Hin|Hin]].
           ++ destruct troot as [tr tp].
              unfold mk_link in Hin.
              simpl in Hin.
              destruct tp as [|tp']; simpl in Hin.
              ** destruct (Nat.eqb k tr), (Nat.ltb k tr); simpl in Hin; injection Hin as H2 H1 H; subst.
                 all: split; [lia | split; [lia |]]; intros H1 H2 _ _; lia.
              ** destruct tp' as [|tp'']; simpl in Hin.
                 all: destruct (Nat.eqb k tr), (Nat.ltb k tr); simpl in Hin; injection Hin as H2 H1 H; subst.
                 all: (unfold build_tree in Htree; match goal with H : build_tree_aux ?fuel ?occs ?start ?lvl = NodeRes _ ?root _ _ |- _ => pose proof (tree_root_port fuel occs start lvl) as Hroot; rewrite H in Hroot; simpl in Hroot; discriminate end).
           ++ destruct outb as [ob op].
              unfold mk_link in Hin.
              simpl in Hin.
              destruct op as [|op']; simpl in Hin.
              ** destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; subst.
                 all: split; [lia | split; [lia |]]; intros H1 H2 _ _; lia.
              ** destruct op' as [|op'']; simpl in Hin.
                 all: destruct (Nat.eqb k ob), (Nat.ltb k ob); simpl in Hin; injection Hin as H2 H1 H; subst.
                 all: (destruct IHb as [_ [_ Hout]]; simpl in Hout; split; [lia | split; [lia |]]; intros H1 H2 _ _; lia).
           ++ apply in_app_or in Hin.
              destruct Hin as [Hin|Hin].
              ** assert (Hin' : In ((a, p), (b, q)) (nt_links (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)))).
                 { unfold build_tree in Htree.
                   rewrite Htree.
                   simpl.
                   exact Hin. }
                 pose proof (tree_link_shape (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a b p q Hin') as [Hpb [Hqb [Hc _]]].
                 split; [exact Hpb | split; [exact Hqb |]].
                 intros Hp0 Hq0 _ _.
                 pose proof (Hc Hp0).
                 lia.
              ** destruct IHb as [Hlinks [Hctx_out Hout]].
                 pose proof (Hlinks a b p q Hin) as [Hpb [Hqb Hboth]].
                 split; [exact Hpb | split; [exact Hqb |]].
                 intros Hp0 Hq0 Ha Hb2.
                 assert (Ha_ne_k : k <> a).
                 { intros E.
                   subst a.
                   pose proof (f_equal enc_net Hb) as Hnet.
                   simpl in Hnet.
                   rewrite <- Hnet in Hin.
                   pose proof (proj1 (enc_link_port0_bounds body (tports :: ctx) tk lvl Hctxb1 k b p q Hin) Hp0) as [Hhas|Hbd].
                   - pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl k Hhas).
                     pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                     unfold build_tree in Htree.
                     rewrite Htree in Hspec.
                     destruct Hspec as [_ [_ [_ [Htk [_ _]]]]].
                     lia.
                   - pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                     unfold build_tree in Htree.
                     rewrite Htree in Hspec.
                     destruct Hspec as [_ [_ [_ [Htk [_ _]]]]].
                     lia. }
                 assert (Hb_ne_k : k <> b).
                 { intros E.
                   subst b.
                   pose proof (f_equal enc_net Hb) as Hnet.
                   simpl in Hnet.
                   rewrite <- Hnet in Hin.
                   pose proof (proj2 (enc_link_port0_bounds body (tports :: ctx) tk lvl Hctxb1 a k p q Hin) Hq0) as [Hhas|Hbd].
                   - pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl k Hhas).
                     pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                     unfold build_tree in Htree.
                     rewrite Htree in Hspec.
                     destruct Hspec as [_ [_ [_ [Htk [_ _]]]]].
                     lia.
                   - pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl ltac:(rewrite Hlen; lia) (Nat.le_refl _)) as Hspec.
                     unfold build_tree in Htree.
                     rewrite Htree in Hspec.
                     destruct Hspec as [_ [_ [_ [Htk [_ _]]]]].
                     lia. }
                 assert (Ha_body : has_agent idx_agent netb a).
                 { pose proof (f_equal enc_net Hb) as Hnet.
                   simpl in Hnet.
                   rewrite <- Hnet in Hin.
                   pose proof (proj1 (enc_link_port0_bounds body (tports :: ctx) tk lvl Hctxb1 a b p q Hin) Hp0) as [Hhas|Hbd].
                   - rewrite Hb in Hhas.
                     simpl in Hhas.
                     exact Hhas.
                   - apply (proj1 (has_agent_add_link_iff _ _ a)) in Ha.
                     apply (proj1 (has_agent_add_link_iff _ _ a)) in Ha.
                     apply (proj1 (has_agent_add_agent_iff _ k a IA)) in Ha.
                     destruct Ha as [E|Ha]; [congruence|].
                     apply (proj1 (has_agent_join_iff _ _ a)) in Ha.
                     destruct Ha as [Hta|Hna].
                     + assert (Hta' : has_agent idx_agent (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)) a).
                       { unfold build_tree in Htree.
                         rewrite Htree.
                         simpl.
                         exact Hta. }
                       pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a Hta') as Hlt.
                       unfold build_tree in Htree.
                       rewrite Htree in Hlt.
                       simpl in Hlt.
                       lia.
                     + simpl in Hna.
                       exact Hna. }
                 assert (Hb_body : has_agent idx_agent netb b).
                 { pose proof (f_equal enc_net Hb) as Hnet.
                   simpl in Hnet.
                   rewrite <- Hnet in Hin.
                   pose proof (proj2 (enc_link_port0_bounds body (tports :: ctx) tk lvl Hctxb1 a b p q Hin) Hq0) as [Hhas|Hbd].
                   - rewrite Hb in Hhas.
                     simpl in Hhas.
                     exact Hhas.
                   - apply (proj1 (has_agent_add_link_iff _ _ b)) in Hb2.
                     apply (proj1 (has_agent_add_link_iff _ _ b)) in Hb2.
                     apply (proj1 (has_agent_add_agent_iff _ k b IA)) in Hb2.
                     destruct Hb2 as [E|Hb2]; [congruence|].
                     apply (proj1 (has_agent_join_iff _ _ b)) in Hb2.
                     destruct Hb2 as [Htb|Hnb].
                     + assert (Htb' : has_agent idx_agent (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)) b).
                       { unfold build_tree in Htree.
                         rewrite Htree.
                         simpl.
                         exact Htb. }
                       pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl b Htb') as Hlt.
                       unfold build_tree in Htree.
                       rewrite Htree in Hlt.
                       simpl in Hlt.
                       lia.
                     + simpl in Hnb.
                       exact Hnb. }
                 pose proof (Hboth Hp0 Hq0 Ha_body Hb_body) as [Hla Hlb].
                 assert (Ha_not_tnet : agent_label idx_agent tnet a = None).
                 { destruct (agent_label idx_agent tnet a) as [la|] eqn:E.
                   - exfalso.
                     pose proof (label_Some_has_agent tnet a la E) as Hta.
                     assert (Hta' : has_agent idx_agent (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)) a).
                     { unfold build_tree in Htree.
                       rewrite Htree.
                       simpl.
                       exact Hta. }
                     pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl a Hta') as Hlt.
                     unfold build_tree in Htree.
                     rewrite Htree in Hlt.
                     simpl in Hlt.
                     assert (Ha_body' : has_agent idx_agent (enc_net (encode_aux body (tports :: ctx) tk lvl)) a) by (rewrite Hb; simpl; exact Ha_body).
                     pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl a Ha_body') as Hge.
                     lia.
                   - reflexivity. }
                 assert (Hb_not_tnet : agent_label idx_agent tnet b = None).
                 { destruct (agent_label idx_agent tnet b) as [la|] eqn:E.
                   - exfalso.
                     pose proof (label_Some_has_agent tnet b la E) as Htb.
                     assert (Htb' : has_agent idx_agent (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)) b).
                     { unfold build_tree in Htree.
                       rewrite Htree.
                       simpl.
                       exact Htb. }
                     pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl b Htb') as Hlt.
                     unfold build_tree in Htree.
                     rewrite Htree in Hlt.
                     simpl in Hlt.
                     assert (Hb_body' : has_agent idx_agent (enc_net (encode_aux body (tports :: ctx) tk lvl)) b) by (rewrite Hb; simpl; exact Hb_body).
                     pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl b Hb_body') as Hge.
                     lia.
                   - reflexivity. }
                 split.
                 --- rewrite !label_add_link.
                     rewrite (label_add_agent_ne _ _ _ IA Ha_ne_k).
                     rewrite (label_join_right _ _ _ Ha_not_tnet).
                     exact Hla.
                 --- rewrite !label_add_link.
                     rewrite (label_add_agent_ne _ _ _ IA Hb_ne_k).
                     rewrite (label_join_right _ _ _ Hb_not_tnet).
                     exact Hlb.
        -- intros pr Hpr.
           destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
           assert (Hctxb : forall pr, In pr (flat_ctx (tports :: ctx)) -> (1 <= snd pr)%nat /\ (snd pr <= 2)%nat).
           { intros pr0 Hpr0.
             simpl in Hpr0.
             apply in_app_or in Hpr0.
             destruct Hpr0 as [Hpr0|Hpr0].
             - pose proof (tree_ports_shape (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl nil ltac:(intros pr1 Hpr1; simpl in Hpr1; destruct Hpr1) pr0) as Hsh.
               unfold build_tree in Htree.
               rewrite Htree in Hsh.
               simpl in Hsh.
               pose proof (Hsh Hpr0) as Hd.
               destruct Hd; lia.
             - apply (Hctx pr0 Hpr0). }
           pose proof (IH (tports :: ctx) tk lvl Hctxb) as IHb.
           rewrite Hb in IHb.
           simpl in IHb.
           destruct IHb as [_ [Hctx_out _]].
           destruct ctxb as [|l rest]; simpl in Hpr.
           ++ contradiction.
           ++ apply Hctx_out.
              apply in_app_iff.
              right.
              exact Hpr.
        -- split.
           ++ lia.
           ++ intros _ Hhas.
              rewrite !label_add_link.
              rewrite label_add_agent_self.
              reflexivity.
  - cbn [encode_aux].
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl.
    rewrite Ha.
    simpl.
    pose proof (IHf ctx k lvl Hctx) as IHrf.
    rewrite Hf in IHrf.
    simpl in IHrf.
    destruct IHrf as [Hlinksf [Hctxf Houtf]].
    assert (Hctxf1 : forall pr, In pr (flat_ctx ctxf) -> (1 <= snd pr)%nat).
    { intros pr Hpr.
      apply (proj1 (Hctxf pr Hpr)). }
    pose proof (IHa ctxf kf (S lvl) Hctxf) as IHra.
    rewrite Ha in IHra.
    simpl in IHra.
    destruct IHra as [Hlinks [Hctx_out Hout]].
    assert (Hctxa1 : forall pr, In pr (flat_ctx ctxf) -> (1 <= snd pr)%nat).
    { intros pr Hpr.
      apply (proj1 (Hctxf pr Hpr)). }
    unfold enc_shape.
    simpl.
    split; [| split].
    + intros a b p q Hin.
      destruct Hin as [Hin|[Hin|Hin]].
      * destruct outa as [ob op].
        unfold mk_link in Hin.
        simpl in Hin.
        destruct op as [|op']; simpl in Hin.
        -- destruct (Nat.eqb ka ob), (Nat.ltb ka ob); simpl in Hin; injection Hin as H2 H1 H; subst.
           all: split; [lia | split; [lia |]]; intros H1 H2 _ _; lia.
        -- destruct op' as [|op'']; simpl in Hin.
           all: destruct (Nat.eqb ka ob), (Nat.ltb ka ob); simpl in Hin; injection Hin as H2 H1 H; subst.
           all: (destruct Hout as [Hle _]; simpl in Hle; split; [lia | split; [lia |]]; intros H1 H2 _ _; lia).
      * destruct outf as [ofid op].
        unfold mk_link in Hin.
        simpl in Hin.
        destruct op as [|op']; simpl in Hin.
        -- destruct Houtf as [_ Houtf0].
           assert (Hsndf : snd (enc_out (encode_aux f ctx k lvl)) = 0%nat) by (rewrite Hf; reflexivity).
           assert (Houtf0' : snd (enc_out (encode_aux f ctx k lvl)) = 0%nat ->
                             has_agent idx_agent (enc_net (encode_aux f ctx k lvl)) (fst (enc_out (encode_aux f ctx k lvl))) ->
                             agent_label idx_agent (enc_net (encode_aux f ctx k lvl)) (fst (enc_out (encode_aux f ctx k lvl))) = Some IA)
             by (rewrite Hf; simpl; exact Houtf0).
           destruct (Nat.eqb ka ofid), (Nat.ltb ka ofid); simpl in Hin; injection Hin as H2 H1 H; subst.
           all: split; [lia | split; [lia |]]; intros _ _ Hha Hhb.
           all: (split; rewrite !label_add_link).
           all: try apply label_add_agent_self.
           all: assert (HhasA : has_agent idx_agent (enc_net (encode_aux (App f a0) ctx k lvl)) (fst (enc_out (encode_aux f ctx k lvl))))
                  by (cbn [encode_aux]; rewrite Hf; simpl; rewrite Ha; simpl; (exact Hha || exact Hhb)).
           all: pose proof (app_f_out_IA f a0 ctx k lvl Houtf0' Hctx Hsndf HhasA) as Hlab.
           cbn [encode_aux] in Hlab.
           rewrite Hf in Hlab.
           simpl in Hlab.
           rewrite Ha in Hlab.
           simpl in Hlab.
           rewrite !label_add_link in Hlab.
           exact Hlab.
           all: (cbn [encode_aux] in Hlab; rewrite Hf in Hlab; simpl in Hlab; rewrite Ha in Hlab; simpl in Hlab; rewrite !label_add_link in Hlab; exact Hlab).
        -- destruct op' as [|op'']; simpl in Hin.
           all: destruct (Nat.eqb ka ofid), (Nat.ltb ka ofid); simpl in Hin; injection Hin as H2 H1 H; subst.
           all: (destruct Houtf as [Hle _]; simpl in Hle; split; [lia | split; [lia |]]; intros H1 H2 _ _; lia).
      * apply in_app_or in Hin.
        destruct Hin as [Hin|Hin].
        ** pose proof (Hlinksf a b p q Hin) as [Hpb [Hqb Hboth]].
           split; [exact Hpb | split; [exact Hqb |]].
           intros Hp0 Hq0 Hha Hhb.
           assert (Hctx1 : forall pr, In pr (flat_ctx ctx) -> (1 <= snd pr)%nat).
           { intros pr Hpr.
             apply (proj1 (Hctx pr Hpr)). }
           assert (Hin' : In (a, 0, (b, 0)) (nt_links (enc_net (encode_aux f ctx k lvl)))) by (rewrite Hf; simpl; rewrite Hp0, Hq0 in Hin; exact Hin).
           pose proof (enc_both0_endpoint_lt f ctx k lvl Hctx1 a b Hin') as [Hlt_a Hlt_b].
           rewrite Hf in Hlt_a, Hlt_b.
           simpl in Hlt_a, Hlt_b.
           assert (Hka_ge : kf <= ka).
           { pose proof (f_equal enc_k Ha) as Hk.
             simpl in Hk.
             rewrite <- Hk.
             apply idx_enc_k_ge. }
           assert (Ha_netf : has_agent idx_agent netf a).
           { apply (proj1 (has_agent_add_link_iff _ _ a)) in Hha.
             apply (proj1 (has_agent_add_link_iff _ _ a)) in Hha.
             apply (proj1 (has_agent_add_agent_iff _ ka a IA)) in Hha.
             destruct Hha as [E|Hha]; [subst a; lia |].
             apply (proj1 (has_agent_join_iff _ _ a)) in Hha.
             destruct Hha as [Hha|Hha].
             - exact Hha.
             - exfalso.
               assert (Hha' : has_agent idx_agent (enc_net (encode_aux a0 ctxf kf (S lvl))) a) by (rewrite Ha; simpl; exact Hha).
               pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) a Hha') as Hge.
               lia. }
           assert (Hb_netf : has_agent idx_agent netf b).
           { apply (proj1 (has_agent_add_link_iff _ _ b)) in Hhb.
             apply (proj1 (has_agent_add_link_iff _ _ b)) in Hhb.
             apply (proj1 (has_agent_add_agent_iff _ ka b IA)) in Hhb.
             destruct Hhb as [E|Hhb]; [subst b; lia |].
             apply (proj1 (has_agent_join_iff _ _ b)) in Hhb.
             destruct Hhb as [Hhb|Hhb].
             - exact Hhb.
             - exfalso.
               assert (Hhb' : has_agent idx_agent (enc_net (encode_aux a0 ctxf kf (S lvl))) b) by (rewrite Ha; simpl; exact Hhb).
               pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) b Hhb') as Hge.
               lia. }
           pose proof (Hboth Hp0 Hq0 Ha_netf Hb_netf) as [Hla Hlb].
           assert (Ha_ne_ka : ka <> a) by lia.
           assert (Hb_ne_ka : ka <> b) by lia.
           split.
           --- rewrite !label_add_link.
               rewrite (label_add_agent_ne _ _ _ IA Ha_ne_ka).
               apply (label_join_left netf neta a IA Hla).
           --- rewrite !label_add_link.
               rewrite (label_add_agent_ne _ _ _ IA Hb_ne_ka).
               apply (label_join_left netf neta b IA Hlb).
        ** pose proof (Hlinks a b p q Hin) as [Hpb [Hqb Hboth]].
           split; [exact Hpb | split; [exact Hqb |]].
           intros Hp0 Hq0 Hha Hhb.
           assert (Hin' : In (a, 0, (b, 0)) (nt_links (enc_net (encode_aux a0 ctxf kf (S lvl))))) by (rewrite Ha; simpl; rewrite Hp0, Hq0 in Hin; exact Hin).
           pose proof (enc_both0_endpoint_lt a0 ctxf kf (S lvl) Hctxf1 a b Hin') as [Hlt_a Hlt_b].
           rewrite Ha in Hlt_a, Hlt_b.
           simpl in Hlt_a, Hlt_b.
           assert (Hge_a : kf <= a).
           { assert (Hin_pq : In (a, p, (b, q)) (nt_links (enc_net (encode_aux a0 ctxf kf (S lvl))))) by (rewrite Ha; simpl; exact Hin).
             pose proof (proj1 (enc_link_port0_bounds a0 ctxf kf (S lvl) Hctxf1 a b p q Hin_pq) Hp0) as [Hhas|Hbd].
             - apply (enc_net_ids_ge a0 ctxf kf (S lvl) a Hhas).
             - lia. }
           assert (Hge_b : kf <= b).
           { assert (Hin_pq : In (a, p, (b, q)) (nt_links (enc_net (encode_aux a0 ctxf kf (S lvl))))) by (rewrite Ha; simpl; exact Hin).
             pose proof (proj2 (enc_link_port0_bounds a0 ctxf kf (S lvl) Hctxf1 a b p q Hin_pq) Hq0) as [Hhas|Hbd].
             - apply (enc_net_ids_ge a0 ctxf kf (S lvl) b Hhas).
             - lia. }
           assert (Ha_neta : has_agent idx_agent neta a).
           { apply (proj1 (has_agent_add_link_iff _ _ a)) in Hha.
             apply (proj1 (has_agent_add_link_iff _ _ a)) in Hha.
             apply (proj1 (has_agent_add_agent_iff _ ka a IA)) in Hha.
             destruct Hha as [E|Hha]; [subst a; lia |].
             apply (proj1 (has_agent_join_iff _ _ a)) in Hha.
             destruct Hha as [Hha|Hha].
             - exfalso.
               assert (Hha' : has_agent idx_agent (enc_net (encode_aux f ctx k lvl)) a) by (rewrite Hf; simpl; exact Hha).
               pose proof (enc_net_ids_lt f ctx k lvl a Hha') as Hlt.
               rewrite Hf in Hlt.
               simpl in Hlt.
               lia.
             - exact Hha. }
           assert (Hb_neta : has_agent idx_agent neta b).
           { apply (proj1 (has_agent_add_link_iff _ _ b)) in Hhb.
             apply (proj1 (has_agent_add_link_iff _ _ b)) in Hhb.
             apply (proj1 (has_agent_add_agent_iff _ ka b IA)) in Hhb.
             destruct Hhb as [E|Hhb]; [subst b; lia |].
             apply (proj1 (has_agent_join_iff _ _ b)) in Hhb.
             destruct Hhb as [Hhb|Hhb].
             - exfalso.
               assert (Hhb' : has_agent idx_agent (enc_net (encode_aux f ctx k lvl)) b) by (rewrite Hf; simpl; exact Hhb).
               pose proof (enc_net_ids_lt f ctx k lvl b Hhb') as Hlt.
               rewrite Hf in Hlt.
               simpl in Hlt.
               lia.
             - exact Hhb. }
           pose proof (Hboth Hp0 Hq0 Ha_neta Hb_neta) as [Hla Hlb].
           assert (Ha_not_netf : agent_label idx_agent netf a = None).
           { destruct (agent_label idx_agent netf a) as [la|] eqn:E.
             - exfalso.
               pose proof (label_Some_has_agent netf a la E) as Hhaf.
               assert (Hhaf' : has_agent idx_agent (enc_net (encode_aux f ctx k lvl)) a) by (rewrite Hf; simpl; exact Hhaf).
               pose proof (enc_net_ids_lt f ctx k lvl a Hhaf') as Hlt.
               rewrite Hf in Hlt.
               simpl in Hlt.
               lia.
             - reflexivity. }
           assert (Hb_not_netf : agent_label idx_agent netf b = None).
           { destruct (agent_label idx_agent netf b) as [la|] eqn:E.
             - exfalso.
               pose proof (label_Some_has_agent netf b la E) as Hhbf.
               assert (Hhbf' : has_agent idx_agent (enc_net (encode_aux f ctx k lvl)) b) by (rewrite Hf; simpl; exact Hhbf).
               pose proof (enc_net_ids_lt f ctx k lvl b Hhbf') as Hlt.
               rewrite Hf in Hlt.
               simpl in Hlt.
               lia.
             - reflexivity. }
           assert (Ha_ne_ka : ka <> a) by lia.
           assert (Hb_ne_ka : ka <> b) by lia.
           split.
           --- rewrite !label_add_link.
               rewrite (label_add_agent_ne _ _ _ IA Ha_ne_ka).
               rewrite (label_join_right _ _ _ Ha_not_netf).
               exact Hla.
           --- rewrite !label_add_link.
               rewrite (label_add_agent_ne _ _ _ IA Hb_ne_ka).
               rewrite (label_join_right _ _ _ Hb_not_netf).
               exact Hlb.
    + intros pr Hpr.
      apply Hctx_out.
      exact Hpr.
    + split.
      * lia.
      * intros _ _.
        rewrite !label_add_link.
        apply label_add_agent_self.
Qed.

(** The top-level encoding satisfies the shape invariant (the
    context is empty, so the port bound is vacuous). *)
Lemma encode_shape_top : forall M, enc_shape (encode_aux M nil 0 0).
Proof.
  intros M. apply encode_aux_shape. intros pr Hpr. simpl in Hpr. destruct Hpr.
Qed.

(** In the encoding, every active pair consists of two [IA] agents:
    an active pair is a stored both-ports-0 link, and
    [encode_aux_shape] forces both endpoints to be [IA]. *)
Lemma encode_active_pair_IA : forall M a b,
  is_active_pair idx_agent idx_arity (encode M) a b ->
  agent_label idx_agent (encode M) a = Some IA /\
  agent_label idx_agent (encode M) b = Some IA.
Proof.
  intros M a b [Hne [Ha [Hb Hlink]]].
  destruct (encode_shape_top M) as [Hlinks _].
  unfold encode in Ha, Hb, Hlink |- *.
  destruct Hlink as [Hin|Hin].
  - pose proof (Hlinks a b 0 0 Hin) as [_ [_ Hboth]].
    destruct (Hboth eq_refl eq_refl Ha Hb) as [Hla Hlb]. split; assumption.
  - pose proof (Hlinks b a 0 0 Hin) as [_ [_ Hboth]].
    destruct (Hboth eq_refl eq_refl Hb Ha) as [Hlb Hla]. split; assumption.
Qed.

(** [idx_active_ok] at the encoding: vacuous, since an active pair
    cannot have an [ID] side. *)
Lemma idx_active_ok_encode : forall M, idx_active_ok (encode M).
Proof.
  intros M a b l d1 d2 l' d1' d2' Hpair Ha Hb _.
  destruct (encode_active_pair_IA M a b Hpair) as [Hla _].
  rewrite Ha in Hla. discriminate.
Qed.

(** [idx_exposed_ok] at the encoding: vacuous for the same reason —
    every clause requires an [ID] side of an active pair. *)
Lemma idx_exposed_ok_encode : forall M, idx_exposed_ok (encode M).
Proof.
  intros M. unfold idx_exposed_ok. split; [| split].
  - intros a b l d1 d2 l' d1' d2' i e l'' d1'' d2'' Hpair Ha _.
    destruct (encode_active_pair_IA M a b Hpair) as [Hla _].
    rewrite Ha in Hla. discriminate.
  - intros a b l d1 d2 l' d1' d2' j e l'' d1'' d2'' Hpair Ha _.
    destruct (encode_active_pair_IA M a b Hpair) as [Hla _].
    rewrite Ha in Hla. discriminate.
  - intros a b l d1 d2 i e l'' d1'' d2'' Hpair _ Hb.
    destruct (encode_active_pair_IA M a b Hpair) as [_ Hlb].
    rewrite Hb in Hlb. discriminate.
Qed.

(** The base case of [idx_reachable_good]. *)
Lemma idx_good_encode : forall M, idx_good (encode M).
Proof.
  intros M. unfold idx_good. split; [| split].
  - apply idx_agent_bounds_encode.
  - apply idx_active_ok_encode.
  - apply idx_exposed_ok_encode.
Qed.

(** Tier 1 at the encoding: vacuous, since an active pair cannot
    have an [ID] side. *)
Lemma idx_auxaux_ok_encode : forall M, idx_auxaux_ok (encode M).
Proof.
  intros M a b l d1 d2 l' d1' d2' i j Hpair Ha.
  destruct (encode_active_pair_IA M a b Hpair) as [Hla _].
  rewrite Ha in Hla. discriminate.
Qed.

(** The equal-tag [ID--ID] Tier 2 variant at the encoding: vacuous
    for the same reason. *)
Lemma idx_auxaux_wire_id_ok_encode : forall M, idx_auxaux_wire_id_ok (encode M).
Proof.
  intros M x y l d1 d2 l' d1' d2' p q a b i la da1 da2 _ _ _ _ _ _ _ _ _ Hpair Ha.
  destruct (encode_active_pair_IA M a b Hpair) as [Hla _].
  rewrite Ha in Hla. discriminate.
Qed.

(** Every auxiliary--auxiliary link of an [encode_aux] net has an
    [IA] endpoint: tree links join an auxiliary port to a main
    port, and every other link is added under a fresh [IA] agent. *)
Lemma encode_aux_auxaux_IA : forall t ctx k lvl a b p q,
    In ((a, p), (b, q)) (nt_links (enc_net (encode_aux t ctx k lvl))) ->
    (1 <= p)%nat -> (1 <= q)%nat ->
    agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) a = Some IA \/
    agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) b = Some IA.
Proof.
  intros t. induction t as [n | body IH | f IHf a0 IHa];
    intros ctx k lvl a b p q Hin Hp Hq.
  - simpl in Hin. destruct Hin.
  - cbn [encode_aux] in Hin.
    destruct (length (occ_levels body 0 lvl)) as [|[|m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hin.
      destruct Hin as [Hin|[Hin|Hin]].
      * assert (Hl : In ((a, p), (b, q)) (mk_link (k, 2) (kb, 0) :: nil))
          by (simpl; left; exact Hin).
        apply mk_link_cases in Hl.
        destruct Hl as [[Hx Hy]|[Hx Hy]]; injection Hx as Hp2 Ha;
          injection Hy as Hq2 Hb2; subst a b p q; lia.
      * assert (Hl : In ((a, p), (b, q)) (mk_link (k, 1) outb :: nil))
          by (simpl; left; exact Hin).
        apply mk_link_cases in Hl.
        destruct Hl as [[Hx Hy]|[Hx Hy]].
        -- injection Hx as Hp2 Ha. subst a p. left.
           cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite !label_add_link. apply label_add_agent_self.
        -- injection Hy as Hq2 Hb2. subst b q. right.
           cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite !label_add_link. apply label_add_agent_self.
      * assert (Hin' : In ((a, p), (b, q))
                  (nt_links (enc_net (encode_aux body (nil :: ctx) (S k) lvl)))).
        { rewrite Hb. simpl. exact Hin. }
        destruct (IH (nil :: ctx) (S k) lvl a b p q Hin' Hp Hq) as [Hla|Hlb].
        -- assert (Hha : has_agent idx_agent
                    (enc_net (encode_aux body (nil :: ctx) (S k) lvl)) a).
           { unfold has_agent. rewrite Hla. discriminate. }
           pose proof (enc_net_ids_ge body (nil :: ctx) (S k) lvl a Hha) as Hge1.
           pose proof (enc_net_ids_lt body (nil :: ctx) (S k) lvl a Hha) as Hlt1.
           rewrite Hb in Hlt1. simpl in Hlt1.
           assert (Hla' : agent_label idx_agent netb a = Some IA).
           { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hla. }
           left. cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite !label_add_link.
           rewrite (label_add_agent_ne _ k a IA ltac:(lia)).
           rewrite (label_add_agent_ne _ kb a IE ltac:(lia)).
           exact Hla'.
        -- assert (Hhb : has_agent idx_agent
                    (enc_net (encode_aux body (nil :: ctx) (S k) lvl)) b).
           { unfold has_agent. rewrite Hlb. discriminate. }
           pose proof (enc_net_ids_ge body (nil :: ctx) (S k) lvl b Hhb) as Hge1.
           pose proof (enc_net_ids_lt body (nil :: ctx) (S k) lvl b Hhb) as Hlt1.
           rewrite Hb in Hlt1. simpl in Hlt1.
           assert (Hlb' : agent_label idx_agent netb b = Some IA).
           { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hlb. }
           right. cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite !label_add_link.
           rewrite (label_add_agent_ne _ k b IA ltac:(lia)).
           rewrite (label_add_agent_ne _ kb b IE ltac:(lia)).
           exact Hlb'.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)
        as [netb outb ctxb kb] eqn:Hb.
      simpl in Hin.
      destruct Hin as [Hin|Hin].
      * assert (Hl : In ((a, p), (b, q)) (mk_link (k, 1) outb :: nil))
          by (simpl; left; exact Hin).
        apply mk_link_cases in Hl.
        destruct Hl as [[Hx Hy]|[Hx Hy]].
        -- injection Hx as Hp2 Ha. subst a p. left.
           cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite label_add_link. apply label_add_agent_self.
        -- injection Hy as Hq2 Hb2. subst b q. right.
           cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite label_add_link. apply label_add_agent_self.
      * assert (Hin' : In ((a, p), (b, q))
                  (nt_links (enc_net
                    (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)))).
        { rewrite Hb. simpl. exact Hin. }
        destruct (IH (((k, 2) :: nil) :: ctx) (S k) lvl a b p q Hin' Hp Hq)
          as [Hla|Hlb].
        -- assert (Hha : has_agent idx_agent
                    (enc_net (encode_aux body (((k, 2) :: nil) :: ctx)
                       (S k) lvl)) a).
           { unfold has_agent. rewrite Hla. discriminate. }
           pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx)
             (S k) lvl a Hha) as Hge1.
           assert (Hla' : agent_label idx_agent netb a = Some IA).
           { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hla. }
           left. cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite label_add_link.
           rewrite (label_add_agent_ne _ k a IA ltac:(lia)).
           exact Hla'.
        -- assert (Hhb : has_agent idx_agent
                    (enc_net (encode_aux body (((k, 2) :: nil) :: ctx)
                       (S k) lvl)) b).
           { unfold has_agent. rewrite Hlb. discriminate. }
           pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx)
             (S k) lvl b Hhb) as Hge1.
           assert (Hlb' : agent_label idx_agent netb b = Some IA).
           { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hlb. }
           right. cbn [encode_aux]. rewrite Hlen. rewrite Hb. simpl.
           rewrite label_add_link.
           rewrite (label_add_agent_ne _ k b IA ltac:(lia)).
           exact Hlb'.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl)
        as [oo | tnet troot tports tk] eqn:Htree.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)
          as [netb outb ctxb kb] eqn:Hb.
        simpl in Hin.
        destruct Hin as [Hin|Hin].
        -- assert (Hl : In ((a, p), (b, q)) (mk_link (k, 1) outb :: nil))
             by (simpl; left; exact Hin).
           apply mk_link_cases in Hl.
           destruct Hl as [[Hx Hy]|[Hx Hy]].
           ++ injection Hx as Hp2 Ha. subst a p. left.
              cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
              rewrite label_add_link. apply label_add_agent_self.
           ++ injection Hy as Hq2 Hb2. subst b q. right.
              cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
              rewrite label_add_link. apply label_add_agent_self.
        -- assert (Hin' : In ((a, p), (b, q))
                     (nt_links (enc_net
                       (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)))).
           { rewrite Hb. simpl. exact Hin. }
           destruct (IH (((k, 2) :: nil) :: ctx) (S k) lvl a b p q Hin' Hp Hq)
             as [Hla|Hlb].
           ++ assert (Hha : has_agent idx_agent
                       (enc_net (encode_aux body (((k, 2) :: nil) :: ctx)
                          (S k) lvl)) a).
              { unfold has_agent. rewrite Hla. discriminate. }
              pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx)
                (S k) lvl a Hha) as Hge1.
              assert (Hla' : agent_label idx_agent netb a = Some IA).
              { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
                rewrite <- Hnet. exact Hla. }
              left. cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
              rewrite label_add_link.
              rewrite (label_add_agent_ne _ k a IA ltac:(lia)).
              exact Hla'.
           ++ assert (Hhb : has_agent idx_agent
                       (enc_net (encode_aux body (((k, 2) :: nil) :: ctx)
                          (S k) lvl)) b).
              { unfold has_agent. rewrite Hlb. discriminate. }
              pose proof (enc_net_ids_ge body (((k, 2) :: nil) :: ctx)
                (S k) lvl b Hhb) as Hge1.
              assert (Hlb' : agent_label idx_agent netb b = Some IA).
              { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
                rewrite <- Hnet. exact Hlb. }
              right. cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
              rewrite label_add_link.
              rewrite (label_add_agent_ne _ k b IA ltac:(lia)).
              exact Hlb'.
      * destruct (encode_aux body (tports :: ctx) tk lvl)
          as [netb outb ctxb kb] eqn:Hb.
        simpl in Hin.
        destruct Hin as [Hin|[Hin|Hin]].
        -- assert (Hl : In ((a, p), (b, q)) (mk_link (k, 2) troot :: nil))
             by (simpl; left; exact Hin).
           apply mk_link_cases in Hl.
           destruct Hl as [[Hx Hy]|[Hx Hy]].
           ++ assert (Hr : snd troot = 0%nat).
              { pose proof (tree_root_port (length (occ_levels body 0 lvl))
                  (occ_levels body 0 lvl) (S k) lvl) as Hr.
                unfold build_tree in Htree. rewrite Htree in Hr.
                simpl in Hr. exact Hr. }
              destruct troot as [tr tp]. simpl in Hr.
              injection Hx as Hp2 Ha. injection Hy as Hq2 Hb2.
              subst a b p q. lia.
           ++ assert (Hr : snd troot = 0%nat).
              { pose proof (tree_root_port (length (occ_levels body 0 lvl))
                  (occ_levels body 0 lvl) (S k) lvl) as Hr.
                unfold build_tree in Htree. rewrite Htree in Hr.
                simpl in Hr. exact Hr. }
              destruct troot as [tr tp]. simpl in Hr.
              injection Hx as Hp2 Ha. injection Hy as Hq2 Hb2.
              subst a b p q. lia.
        -- assert (Hl : In ((a, p), (b, q)) (mk_link (k, 1) outb :: nil))
             by (simpl; left; exact Hin).
           apply mk_link_cases in Hl.
           destruct Hl as [[Hx Hy]|[Hx Hy]].
           ++ injection Hx as Hp2 Ha. subst a p. left.
              cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
              rewrite !label_add_link. apply label_add_agent_self.
           ++ injection Hy as Hq2 Hb2. subst b q. right.
              cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
              rewrite !label_add_link. apply label_add_agent_self.
        -- apply in_app_or in Hin. destruct Hin as [Hin|Hin].
           ++ assert (Hin' : In ((a, p), (b, q))
                        (nt_links (tree_res_net
                          (build_tree_aux (length (occ_levels body 0 lvl))
                            (occ_levels body 0 lvl) (S k) lvl)))).
              { unfold build_tree in Htree. rewrite Htree. simpl. exact Hin. }
              destruct (tree_link_one_zero _ _ _ _ _ _ _ _ Hin') as [Hp0|Hq0]; lia.
           ++ assert (Hin' : In ((a, p), (b, q))
                        (nt_links (enc_net
                          (encode_aux body (tports :: ctx) tk lvl)))).
              { rewrite Hb. simpl. exact Hin. }
              destruct (IH (tports :: ctx) tk lvl a b p q Hin' Hp Hq) as [Hla|Hlb].
              ** assert (Hha : has_agent idx_agent
                           (enc_net (encode_aux body (tports :: ctx) tk lvl)) a).
                 { unfold has_agent. rewrite Hla. discriminate. }
                 pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl a Hha) as Hge1.
                 assert (Htk : (S k <= tk)%nat).
                 { pose proof (tree_res_next_ge (length (occ_levels body 0 lvl))
                     (occ_levels body 0 lvl) (S k) lvl) as Htk.
                   unfold build_tree in Htree. rewrite Htree in Htk.
                   simpl in Htk. exact Htk. }
                 assert (Hla' : agent_label idx_agent netb a = Some IA).
                 { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
                   rewrite <- Hnet. exact Hla. }
                 assert (Hnone : agent_label idx_agent tnet a = None).
                 { destruct (agent_label idx_agent tnet a) as [la|] eqn:E;
                     [| reflexivity]. exfalso.
                   assert (Hha2 : has_agent idx_agent
                             (tree_res_net (build_tree_aux
                               (length (occ_levels body 0 lvl))
                               (occ_levels body 0 lvl) (S k) lvl)) a).
                   { unfold has_agent. unfold build_tree in Htree.
                     rewrite Htree. simpl. rewrite E. discriminate. }
                   pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl))
                     (occ_levels body 0 lvl) (S k) lvl a Hha2) as Hlt2.
                   unfold build_tree in Htree. rewrite Htree in Hlt2.
                   simpl in Hlt2. lia. }
                 left. cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
                 rewrite !label_add_link.
                 rewrite (label_add_agent_ne _ k a IA ltac:(lia)).
                 rewrite (label_join_right tnet netb a Hnone).
                 exact Hla'.
              ** assert (Hhb : has_agent idx_agent
                           (enc_net (encode_aux body (tports :: ctx) tk lvl)) b).
                 { unfold has_agent. rewrite Hlb. discriminate. }
                 pose proof (enc_net_ids_ge body (tports :: ctx) tk lvl b Hhb) as Hge1.
                 assert (Htk : (S k <= tk)%nat).
                 { pose proof (tree_res_next_ge (length (occ_levels body 0 lvl))
                     (occ_levels body 0 lvl) (S k) lvl) as Htk.
                   unfold build_tree in Htree. rewrite Htree in Htk.
                   simpl in Htk. exact Htk. }
                 assert (Hlb' : agent_label idx_agent netb b = Some IA).
                 { pose proof (f_equal enc_net Hb) as Hnet. simpl in Hnet.
                   rewrite <- Hnet. exact Hlb. }
                 assert (Hnone : agent_label idx_agent tnet b = None).
                 { destruct (agent_label idx_agent tnet b) as [la|] eqn:E;
                     [| reflexivity]. exfalso.
                   assert (Hhb2 : has_agent idx_agent
                             (tree_res_net (build_tree_aux
                               (length (occ_levels body 0 lvl))
                               (occ_levels body 0 lvl) (S k) lvl)) b).
                   { unfold has_agent. unfold build_tree in Htree.
                     rewrite Htree. simpl. rewrite E. discriminate. }
                   pose proof (tree_net_ids_lt (length (occ_levels body 0 lvl))
                     (occ_levels body 0 lvl) (S k) lvl b Hhb2) as Hlt2.
                   unfold build_tree in Htree. rewrite Htree in Hlt2.
                   simpl in Hlt2. lia. }
                 right. cbn [encode_aux]. rewrite Hlen. rewrite Htree. rewrite Hb. simpl.
                 rewrite !label_add_link.
                 rewrite (label_add_agent_ne _ k b IA ltac:(lia)).
                 rewrite (label_join_right tnet netb b Hnone).
                 exact Hlb'.
  - cbn [encode_aux] in Hin.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in Hin. rewrite Ha in Hin. simpl in Hin.
    assert (Happ : enc_net (encode_aux (App f a0) ctx k lvl) =
      idx_add_link (idx_add_link (idx_add_agent (idx_join netf neta) ka IA)
        (mk_link (ka, 0) outf)) (mk_link (ka, 2) outa)).
    { cbn [encode_aux]. rewrite Hf. simpl. rewrite Ha. reflexivity. }
    destruct Hin as [Hin|[Hin|Hin]].
    + assert (Hl : In ((a, p), (b, q)) (mk_link (ka, 2) outa :: nil))
        by (simpl; left; exact Hin).
      apply mk_link_cases in Hl.
      destruct Hl as [[Hx Hy]|[Hx Hy]].
      * injection Hx as Hp2 Ha2. subst a p. left.
        rewrite Happ. rewrite !label_add_link. apply label_add_agent_self.
      * injection Hy as Hq2 Hb2. subst b q. right.
        rewrite Happ. rewrite !label_add_link. apply label_add_agent_self.
    + assert (Hl : In ((a, p), (b, q)) (mk_link (ka, 0) outf :: nil))
        by (simpl; left; exact Hin).
      apply mk_link_cases in Hl.
      destruct Hl as [[Hx Hy]|[Hx Hy]]; destruct outf as [of_ op];
        injection Hx as Hp2 Ha2; injection Hy as Hq2 Hb2; subst a b p q; lia.
    + apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      * assert (Hin' : In ((a, p), (b, q))
                  (nt_links (enc_net (encode_aux f ctx k lvl)))).
        { rewrite Hf. simpl. exact Hin. }
        destruct (IHf ctx k lvl a b p q Hin' Hp Hq) as [Hla|Hlb].
        -- assert (Hha : has_agent idx_agent
                    (enc_net (encode_aux f ctx k lvl)) a).
           { unfold has_agent. rewrite Hla. discriminate. }
           pose proof (enc_net_ids_lt f ctx k lvl a Hha) as Hlt1.
           rewrite Hf in Hlt1. simpl in Hlt1.
           pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge1.
           rewrite Ha in Hge1. simpl in Hge1.
           assert (Hla' : agent_label idx_agent netf a = Some IA).
           { pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hla. }
           left. rewrite Happ. rewrite !label_add_link.
           rewrite (label_add_agent_ne _ ka a IA ltac:(lia)).
           apply (label_join_left netf neta a IA Hla').
        -- assert (Hhb : has_agent idx_agent
                    (enc_net (encode_aux f ctx k lvl)) b).
           { unfold has_agent. rewrite Hlb. discriminate. }
           pose proof (enc_net_ids_lt f ctx k lvl b Hhb) as Hlt1.
           rewrite Hf in Hlt1. simpl in Hlt1.
           pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge1.
           rewrite Ha in Hge1. simpl in Hge1.
           assert (Hlb' : agent_label idx_agent netf b = Some IA).
           { pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hlb. }
           right. rewrite Happ. rewrite !label_add_link.
           rewrite (label_add_agent_ne _ ka b IA ltac:(lia)).
           apply (label_join_left netf neta b IA Hlb').
      * assert (Hin' : In ((a, p), (b, q))
                  (nt_links (enc_net (encode_aux a0 ctxf kf (S lvl))))).
        { rewrite Ha. simpl. exact Hin. }
        destruct (IHa ctxf kf (S lvl) a b p q Hin' Hp Hq) as [Hla|Hlb].
        -- assert (Hha : has_agent idx_agent
                    (enc_net (encode_aux a0 ctxf kf (S lvl))) a).
           { unfold has_agent. rewrite Hla. discriminate. }
           pose proof (enc_net_ids_lt a0 ctxf kf (S lvl) a Hha) as Hlt1.
           rewrite Ha in Hlt1. simpl in Hlt1.
           assert (Hla' : agent_label idx_agent neta a = Some IA).
           { pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hla. }
           assert (Hnone : agent_label idx_agent netf a = None).
           { destruct (agent_label idx_agent netf a) as [la|] eqn:E;
               [| reflexivity]. exfalso.
             assert (Hha2 : has_agent idx_agent
                       (enc_net (encode_aux f ctx k lvl)) a).
             { pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet.
               rewrite Hnet. unfold has_agent. rewrite E. discriminate. }
             pose proof (enc_net_ids_lt f ctx k lvl a Hha2) as Hlt2.
             rewrite Hf in Hlt2. simpl in Hlt2.
             pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) a Hha) as Hge2.
             lia. }
           left. rewrite Happ. rewrite !label_add_link.
           rewrite (label_add_agent_ne _ ka a IA ltac:(lia)).
           rewrite (label_join_right netf neta a Hnone).
           exact Hla'.
        -- assert (Hhb : has_agent idx_agent
                    (enc_net (encode_aux a0 ctxf kf (S lvl))) b).
           { unfold has_agent. rewrite Hlb. discriminate. }
           pose proof (enc_net_ids_lt a0 ctxf kf (S lvl) b Hhb) as Hlt1.
           rewrite Ha in Hlt1. simpl in Hlt1.
           assert (Hlb' : agent_label idx_agent neta b = Some IA).
           { pose proof (f_equal enc_net Ha) as Hnet. simpl in Hnet.
             rewrite <- Hnet. exact Hlb. }
           assert (Hnone : agent_label idx_agent netf b = None).
           { destruct (agent_label idx_agent netf b) as [la|] eqn:E;
               [| reflexivity]. exfalso.
             assert (Hhb2 : has_agent idx_agent
                       (enc_net (encode_aux f ctx k lvl)) b).
             { pose proof (f_equal enc_net Hf) as Hnet. simpl in Hnet.
               rewrite Hnet. unfold has_agent. rewrite E. discriminate. }
             pose proof (enc_net_ids_lt f ctx k lvl b Hhb2) as Hlt2.
             rewrite Hf in Hlt2. simpl in Hlt2.
             pose proof (enc_net_ids_ge a0 ctxf kf (S lvl) b Hhb) as Hge2.
             lia. }
           right. rewrite Happ. rewrite !label_add_link.
           rewrite (label_add_agent_ne _ ka b IA ltac:(lia)).
           rewrite (label_join_right netf neta b Hnone).
           exact Hlb'.
Qed.

(** Tier 2 at the encoding: an auxiliary--auxiliary link between
    two [ID] agents does not exist. *)
Lemma idx_auxaux_wire_ok_encode : forall M, idx_auxaux_wire_ok (encode M).
Proof.
  intros M x y l d1 d2 l' d1' d2' p q a b i Hx Hy Heq Hlt Hp1 Hp2 Hq1 Hq2
    Hlink _ _ _ _ _ _ _.
  unfold has_link in Hlink. unfold encode in Hx, Hy.
  destruct Hlink as [Hlink|Hlink].
  - destruct (encode_aux_auxaux_IA M nil 0 0 x y p q Hlink Hp1 Hq1)
      as [Hla|Hlb]; rewrite Hx in Hla || rewrite Hy in Hlb; discriminate.
  - destruct (encode_aux_auxaux_IA M nil 0 0 y x q p Hlink Hq1 Hp1)
      as [Hla|Hlb]; rewrite Hy in Hla || rewrite Hx in Hlb; discriminate.
Qed.

(** The base case of [idx_reachable_good] for the strengthened
    invariant. *)
Lemma idx_good'_encode : forall M, idx_good' (encode M).
Proof.
  intros M. unfold idx_good'. split; [| split; [| split]].
  - apply idx_good_encode.
  - apply idx_auxaux_ok_encode.
  - apply idx_auxaux_wire_ok_encode.
  - apply idx_auxaux_wire_id_ok_encode.
Qed.

(** A link between images of agents of [N1] pulls back to a link of
    [N1]: follow the [ni_links] permutation to a preimage link, use
    well-formedness for its endpoints being agents, then [ni_inj] to
    identify the endpoints. *)
Lemma net_iso_has_link_pre : forall (N1 N2 : Net idx_agent)
  (H : net_iso idx_agent idx_arity N1 N2)
  (Hwf : well_formed idx_agent idx_arity N1) (a b i j : nat)
  (Ha : has_agent idx_agent N1 a) (Hb : has_agent idx_agent N1 b),
  has_link idx_agent N2 (ni_map H a, i) (ni_map H b, j) ->
  has_link idx_agent N1 (a, i) (b, j).
Proof.
  intros N1 N2 H Hwf a b i j Ha Hb Hlink.
  set (f := ni_map H).
  set (Lf := fun l : (nat * nat) * (nat * nat) =>
           mk_link (f (fst (fst l)), snd (fst l))
                   (f (fst (snd l)), snd (snd l))).
  assert (Hcase : forall x y u v : nat,
             has_agent idx_agent N1 x -> has_agent idx_agent N1 y ->
             In ((f x, u), (f y, v)) (nt_links N2) -> has_link idx_agent N1 (x, u) (y, v)).
  { intros x y u v Hx Hy Hin2.
    assert (Hin : In ((f x, u), (f y, v)) (map Lf (nt_links N1))).
    { apply (Permutation_in _ (Permutation_sym (ni_links H))). exact Hin2. }
    assert (Hex : exists l1, In l1 (nt_links N1) /\ Lf l1 = ((f x, u), (f y, v))).
    { apply (In_map_witness _ _ Lf (nt_links N1) _). exact Hin. }
    destruct Hex as [l1 [Hl1 Heq1]].
    destruct l1 as [[x1 p1] [y1 q1]].
    assert (Hx1 : has_agent idx_agent N1 x1).
    { destruct (wf_links Hwf x1 y1 p1 q1 Hl1) as [Hx1 _]. exact Hx1. }
    assert (Hy1 : has_agent idx_agent N1 y1).
    { destruct (wf_links Hwf x1 y1 p1 q1 Hl1) as [_ [Hy1 _]]. exact Hy1. }
    assert (Hin' : In ((f x, u), (f y, v)) (mk_link (f x1, p1) (f y1, q1) :: nil)).
    { unfold Lf in Heq1. simpl in Heq1. rewrite <- Heq1. simpl. left. reflexivity. }
    destruct (mk_link_cases (f x1, p1) (f y1, q1) (f x) (f y) u v Hin') as [[H1 H2]|[H1 H2]].
    - injection H1 as Hfx Hpu. injection H2 as Hfy Hqv.
      assert (Hx_eq : x = x1) by (exact (ni_inj H x x1 Hx Hx1 Hfx)).
      assert (Hy_eq : y = y1) by (exact (ni_inj H y y1 Hy Hy1 Hfy)).
      left. subst x1 y1 p1 q1. exact Hl1.
    - injection H1 as Hfy Hqu. injection H2 as Hfx Hpv.
      unfold f in Hfy, Hfx.
      assert (Hy_eq : y = x1) by (exact (ni_inj H y x1 Hy Hx1 Hfx)).
      assert (Hx_eq : x = y1) by (exact (ni_inj H x y1 Hx Hy1 Hfy)).
      right. subst x1 y1 p1 q1. exact Hl1. }
  destruct Hlink as [Hl|Hl].
  - apply (Hcase a b i j Ha Hb Hl).
  - destruct (Hcase b a j i Hb Ha Hl) as [Hl1|Hl1]; [right | left]; exact Hl1.
Qed.

(** Labels pull back along [net_iso] (the forward direction of
    [net_iso_label], read backwards). *)
Lemma net_iso_label_back : forall (N1 N2 : Net idx_agent)
  (H : net_iso idx_agent idx_arity N1 N2)
  (Hwf : well_formed idx_agent idx_arity N1) (a : nat) (la : idx_agent),
  has_agent idx_agent N1 a ->
  agent_label idx_agent N2 (ni_map H a) = Some la ->
  agent_label idx_agent N1 a = Some la.
Proof.
  intros N1 N2 H Hwf a la Ha Hlab.
  pose proof (net_iso_label idx_agent idx_arity N1 N2 H Hwf a Ha) as Hiso_lab.
  rewrite Hiso_lab in Hlab. exact Hlab.
Qed.

(** Active pairs of images pull back to active pairs of [N1]. *)
Lemma net_iso_active_pair_back : forall (N1 N2 : Net idx_agent)
  (H : net_iso idx_agent idx_arity N1 N2)
  (Hwf : well_formed idx_agent idx_arity N1) (a b : nat)
  (Ha : has_agent idx_agent N1 a) (Hb : has_agent idx_agent N1 b),
  is_active_pair idx_agent idx_arity N2 (ni_map H a) (ni_map H b) ->
  is_active_pair idx_agent idx_arity N1 a b.
Proof.
  intros N1 N2 H Hwf a b Ha Hb [Hne [Ha2 [Hb2 Hlink]]].
  unfold is_active_pair. split; [| split; [| split]].
  - intro Heq. apply Hne. rewrite Heq. reflexivity.
  - exact Ha.
  - exact Hb.
  - apply (net_iso_has_link_pre N1 N2 H Hwf a b 0 0 Ha Hb Hlink).
Qed.

(** [idx_good] is preserved along [net_iso]: bounds and both
    lookahead clauses pull back through [net_iso_surj],
    [net_iso_label_back], and [net_iso_has_link_pre]. *)
Lemma idx_good_net_iso : forall N1 N2,
  well_formed idx_agent idx_arity N1 ->
  net_iso idx_agent idx_arity N1 N2 ->
  idx_good N1 -> idx_good N2.
Proof.
  intros N1 N2 Hwf Hiso [Hb [Ha He]].
  unfold idx_good in *. split; [| split].
  - intros x l d1 d2 Hx.
    assert (Hx_agent : has_agent idx_agent N2 x).
    { apply (label_Some_has_agent N2 x (ID l d1 d2) Hx). }
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent) as [a [Ha1 Hmap]].
    assert (Hx' : agent_label idx_agent N1 a = Some (ID l d1 d2)).
    { rewrite <- Hmap in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf a (ID l d1 d2) Ha1 Hx). }
    exact (Hb a l d1 d2 Hx').
  - intros x y l d1 d2 l' d1' d2' Hpair Hx Hy Heq.
    destruct Hpair as [Hne [Hx_agent [Hy_agent Hlink]]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent) as [a [Ha1 Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent) as [b [Hb1 Hmapy]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 a b).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf a b Ha1 Hb1).
      rewrite Hmapx, Hmapy.
      split; [exact Hne | split; [exact Hx_agent | split; [exact Hy_agent | exact Hlink]]]. }
    assert (Hx' : agent_label idx_agent N1 a = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf a (ID l d1 d2) Ha1 Hx). }
    assert (Hy' : agent_label idx_agent N1 b = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf b (ID l' d1' d2') Hb1 Hy). }
    exact (Ha a b l d1 d2 l' d1' d2' Hpair' Hx' Hy' Heq).
  - unfold idx_exposed_ok in He |- *. split; [| split].
    + intros x y l d1 d2 l' d1' d2' i e l'' d1'' d2'' Hpair Hx Hy Heq Hlt Hi1 Hi2 Hlink He_lab.
      destruct Hpair as [Hne [Hx_agent [Hy_agent Hpair_link]]].
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent) as [a [Ha1 Hmapx]].
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent) as [b [Hb1 Hmapy]].
      assert (He_agent : has_agent idx_agent N2 e).
      { apply (label_Some_has_agent N2 e (ID l'' d1'' d2'') He_lab). }
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso e He_agent) as [ee [He1 Hmape]].
      assert (Hpair' : is_active_pair idx_agent idx_arity N1 a b).
      { apply (net_iso_active_pair_back N1 N2 Hiso Hwf a b Ha1 Hb1).
        rewrite Hmapx, Hmapy.
        split; [exact Hne | split; [exact Hx_agent | split; [exact Hy_agent | exact Hpair_link]]]. }
      assert (Hx' : agent_label idx_agent N1 a = Some (ID l d1 d2)).
      { rewrite <- Hmapx in Hx.
        exact (net_iso_label_back N1 N2 Hiso Hwf a (ID l d1 d2) Ha1 Hx). }
      assert (Hy' : agent_label idx_agent N1 b = Some (ID l' d1' d2')).
      { rewrite <- Hmapy in Hy.
        exact (net_iso_label_back N1 N2 Hiso Hwf b (ID l' d1' d2') Hb1 Hy). }
      assert (He_lab' : agent_label idx_agent N1 ee = Some (ID l'' d1'' d2'')).
      { rewrite <- Hmape in He_lab.
        exact (net_iso_label_back N1 N2 Hiso Hwf ee (ID l'' d1'' d2'') He1 He_lab). }
      assert (Hlink' : has_link idx_agent N1 (a, i) (ee, 0)).
      { apply (net_iso_has_link_pre N1 N2 Hiso Hwf a ee i 0 Ha1 He1).
        rewrite Hmapx, Hmape. exact Hlink. }
      exact (proj1 He a b l d1 d2 l' d1' d2' i ee l'' d1'' d2'' Hpair' Hx' Hy' Heq Hlt Hi1 Hi2 Hlink' He_lab').
    + intros x y l d1 d2 l' d1' d2' j e l'' d1'' d2'' Hpair Hx Hy Heq Hlt Hj1 Hj2 Hlink He_lab.
      destruct Hpair as [Hne [Hx_agent [Hy_agent Hpair_link]]].
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent) as [a [Ha1 Hmapx]].
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent) as [b [Hb1 Hmapy]].
      assert (He_agent : has_agent idx_agent N2 e).
      { apply (label_Some_has_agent N2 e (ID l'' d1'' d2'') He_lab). }
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso e He_agent) as [ee [He1 Hmape]].
      assert (Hpair' : is_active_pair idx_agent idx_arity N1 a b).
      { apply (net_iso_active_pair_back N1 N2 Hiso Hwf a b Ha1 Hb1).
        rewrite Hmapx, Hmapy.
        split; [exact Hne | split; [exact Hx_agent | split; [exact Hy_agent | exact Hpair_link]]]. }
      assert (Hx' : agent_label idx_agent N1 a = Some (ID l d1 d2)).
      { rewrite <- Hmapx in Hx.
        exact (net_iso_label_back N1 N2 Hiso Hwf a (ID l d1 d2) Ha1 Hx). }
      assert (Hy' : agent_label idx_agent N1 b = Some (ID l' d1' d2')).
      { rewrite <- Hmapy in Hy.
        exact (net_iso_label_back N1 N2 Hiso Hwf b (ID l' d1' d2') Hb1 Hy). }
      assert (He_lab' : agent_label idx_agent N1 ee = Some (ID l'' d1'' d2'')).
      { rewrite <- Hmape in He_lab.
        exact (net_iso_label_back N1 N2 Hiso Hwf ee (ID l'' d1'' d2'') He1 He_lab). }
      assert (Hlink' : has_link idx_agent N1 (b, j) (ee, 0)).
      { apply (net_iso_has_link_pre N1 N2 Hiso Hwf b ee j 0 Hb1 He1).
        rewrite Hmapy, Hmape. exact Hlink. }
      exact (proj1 (proj2 He) a b l d1 d2 l' d1' d2' j ee l'' d1'' d2'' Hpair' Hx' Hy' Heq Hlt Hj1 Hj2 Hlink' He_lab').
    + intros x y l d1 d2 i e l'' d1'' d2'' Hpair Hx Hy Hi1 Hi2 Hlink He_lab Heq_l.
      destruct Hpair as [Hne [Hx_agent [Hy_agent Hpair_link]]].
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent) as [a [Ha1 Hmapx]].
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent) as [b [Hb1 Hmapy]].
      assert (He_agent : has_agent idx_agent N2 e).
      { apply (label_Some_has_agent N2 e (ID l'' d1'' d2'') He_lab). }
      destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso e He_agent) as [ee [He1 Hmape]].
      assert (Hpair' : is_active_pair idx_agent idx_arity N1 a b).
      { apply (net_iso_active_pair_back N1 N2 Hiso Hwf a b Ha1 Hb1).
        rewrite Hmapx, Hmapy.
        split; [exact Hne | split; [exact Hx_agent | split; [exact Hy_agent | exact Hpair_link]]]. }
      assert (Hx' : agent_label idx_agent N1 a = Some IA).
      { rewrite <- Hmapx in Hx.
        exact (net_iso_label_back N1 N2 Hiso Hwf a IA Ha1 Hx). }
      assert (Hy' : agent_label idx_agent N1 b = Some (ID l d1 d2)).
      { rewrite <- Hmapy in Hy.
        exact (net_iso_label_back N1 N2 Hiso Hwf b (ID l d1 d2) Hb1 Hy). }
      assert (He_lab' : agent_label idx_agent N1 ee = Some (ID l'' d1'' d2'')).
      { rewrite <- Hmape in He_lab.
        exact (net_iso_label_back N1 N2 Hiso Hwf ee (ID l'' d1'' d2'') He1 He_lab). }
      assert (Hlink' : has_link idx_agent N1 (a, i) (ee, 0)).
      { apply (net_iso_has_link_pre N1 N2 Hiso Hwf a ee i 0 Ha1 He1).
        rewrite Hmapx, Hmape. exact Hlink. }
      exact (proj2 (proj2 He) a b l d1 d2 i ee l'' d1'' d2'' Hpair' Hx' Hy' Hi1 Hi2 Hlink' He_lab' Heq_l).
Qed.

(** The strengthened invariant [idx_good'] is preserved along
    [net_iso]: the Tier 1 and Tier 2 clauses pull back through
    [net_iso_surj], [net_iso_label_back], [net_iso_has_link_pre],
    and [net_iso_active_pair_back]; their conclusions are tag-only. *)
Lemma idx_good'_net_iso : forall N1 N2,
  well_formed idx_agent idx_arity N1 ->
  net_iso idx_agent idx_arity N1 N2 ->
  idx_good' N1 -> idx_good' N2.
Proof.
  intros N1 N2 Hwf Hiso [Hg [Ht1 [Ht2 Ht2id]]].
  unfold idx_good'. split; [| split; [| split]].
  - apply (idx_good_net_iso N1 N2 Hwf Hiso Hg).
  - intros x y l d1 d2 l' d1' d2' i j Hpair Hx Hy Heq Hlt Hi1 Hi2 Hj1 Hj2 Hlink.
    destruct Hpair as [Hne [Hx_agent [Hy_agent Hpair_link]]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent)
      as [a [Ha1 Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent)
      as [b [Hb1 Hmapy]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 a b).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf a b Ha1 Hb1).
      rewrite Hmapx, Hmapy.
      split; [exact Hne | split; [exact Hx_agent |
        split; [exact Hy_agent | exact Hpair_link]]]. }
    assert (Hx' : agent_label idx_agent N1 a = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf a (ID l d1 d2) Ha1 Hx). }
    assert (Hy' : agent_label idx_agent N1 b = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf b (ID l' d1' d2') Hb1 Hy). }
    assert (Hlink' : has_link idx_agent N1 (a, i) (b, j)).
    { apply (net_iso_has_link_pre N1 N2 Hiso Hwf a b i j Ha1 Hb1).
      rewrite Hmapx, Hmapy. exact Hlink. }
    exact (Ht1 a b l d1 d2 l' d1' d2' i j Hpair' Hx' Hy' Heq Hlt
             Hi1 Hi2 Hj1 Hj2 Hlink').
  - intros x y l d1 d2 l' d1' d2' p q a b i Hx Hy Heq Hlt Hp1 Hp2 Hq1 Hq2
      Hlink Hpair Ha Hb Hi1 Hi2 Hexp Heq_l.
    assert (Hx_agent : has_agent idx_agent N2 x).
    { apply (label_Some_has_agent N2 x (ID l d1 d2) Hx). }
    assert (Hy_agent : has_agent idx_agent N2 y).
    { apply (label_Some_has_agent N2 y (ID l' d1' d2') Hy). }
    assert (Ha_agent : has_agent idx_agent N2 a).
    { apply (label_Some_has_agent N2 a IA Ha). }
    assert (Hb_agent : has_agent idx_agent N2 b).
    { apply (label_Some_has_agent N2 b IA Hb). }
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent)
      as [xx [Hxx Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent)
      as [yy [Hyy Hmapy]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso a Ha_agent)
      as [aa [Haa Hmapa]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso b Hb_agent)
      as [bb [Hbb Hmapb]].
    assert (Hx' : agent_label idx_agent N1 xx = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf xx (ID l d1 d2) Hxx Hx). }
    assert (Hy' : agent_label idx_agent N1 yy = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf yy (ID l' d1' d2') Hyy Hy). }
    assert (Ha' : agent_label idx_agent N1 aa = Some IA).
    { rewrite <- Hmapa in Ha.
      exact (net_iso_label_back N1 N2 Hiso Hwf aa IA Haa Ha). }
    assert (Hb' : agent_label idx_agent N1 bb = Some IA).
    { rewrite <- Hmapb in Hb.
      exact (net_iso_label_back N1 N2 Hiso Hwf bb IA Hbb Hb). }
    assert (Hlink' : has_link idx_agent N1 (xx, p) (yy, q)).
    { apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx yy p q Hxx Hyy).
      rewrite Hmapx, Hmapy. exact Hlink. }
    destruct Hpair as [Hne [Ha2 [Hb2 Hpair_link]]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 aa bb).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf aa bb Haa Hbb).
      rewrite Hmapa, Hmapb.
      split; [exact Hne | split; [exact Ha2 |
        split; [exact Hb2 | exact Hpair_link]]]. }
    assert (Hexp' : ((has_link idx_agent N1 (xx, 0) (aa, i) /\
                      has_link idx_agent N1 (yy, 0) (bb, i)) \/
                     (has_link idx_agent N1 (xx, 0) (bb, i) /\
                      has_link idx_agent N1 (yy, 0) (aa, i)))).
    { destruct Hexp as [[H1 H2]|[H1 H2]]; [left|right]; split.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx aa 0 i Hxx Haa).
        rewrite Hmapx, Hmapa. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy bb 0 i Hyy Hbb).
        rewrite Hmapy, Hmapb. exact H2.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx bb 0 i Hxx Hbb).
        rewrite Hmapx, Hmapb. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy aa 0 i Hyy Haa).
        rewrite Hmapy, Hmapa. exact H2. }
    exact (Ht2 xx yy l d1 d2 l' d1' d2' p q aa bb i Hx' Hy' Heq Hlt
             Hp1 Hp2 Hq1 Hq2 Hlink' Hpair' Ha' Hb' Hi1 Hi2 Hexp' Heq_l).
  - intros x y l d1 d2 l' d1' d2' p q a b i la da1 da2 Hx Hy Heq Hlt Hp1 Hp2
      Hq1 Hq2 Hlink Hpair Ha Hb Hi1 Hi2 Hexp Heq_l.
    assert (Hx_agent : has_agent idx_agent N2 x).
    { apply (label_Some_has_agent N2 x (ID l d1 d2) Hx). }
    assert (Hy_agent : has_agent idx_agent N2 y).
    { apply (label_Some_has_agent N2 y (ID l' d1' d2') Hy). }
    assert (Ha_agent : has_agent idx_agent N2 a).
    { apply (label_Some_has_agent N2 a (ID la da1 da2) Ha). }
    assert (Hb_agent : has_agent idx_agent N2 b).
    { apply (label_Some_has_agent N2 b (ID la da1 da2) Hb). }
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent)
      as [xx [Hxx Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent)
      as [yy [Hyy Hmapy]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso a Ha_agent)
      as [aa [Haa Hmapa]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso b Hb_agent)
      as [bb [Hbb Hmapb]].
    assert (Hx' : agent_label idx_agent N1 xx = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf xx (ID l d1 d2) Hxx Hx). }
    assert (Hy' : agent_label idx_agent N1 yy = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf yy (ID l' d1' d2') Hyy Hy). }
    assert (Ha' : agent_label idx_agent N1 aa = Some (ID la da1 da2)).
    { rewrite <- Hmapa in Ha.
      exact (net_iso_label_back N1 N2 Hiso Hwf aa (ID la da1 da2) Haa Ha). }
    assert (Hb' : agent_label idx_agent N1 bb = Some (ID la da1 da2)).
    { rewrite <- Hmapb in Hb.
      exact (net_iso_label_back N1 N2 Hiso Hwf bb (ID la da1 da2) Hbb Hb). }
    assert (Hlink' : has_link idx_agent N1 (xx, p) (yy, q)).
    { apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx yy p q Hxx Hyy).
      rewrite Hmapx, Hmapy. exact Hlink. }
    destruct Hpair as [Hne [Ha2 [Hb2 Hpair_link]]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 aa bb).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf aa bb Haa Hbb).
      rewrite Hmapa, Hmapb.
      split; [exact Hne | split; [exact Ha2 |
        split; [exact Hb2 | exact Hpair_link]]]. }
    assert (Hexp' : ((has_link idx_agent N1 (xx, 0) (aa, i) /\
                      has_link idx_agent N1 (yy, 0) (bb, i)) \/
                     (has_link idx_agent N1 (xx, 0) (bb, i) /\
                      has_link idx_agent N1 (yy, 0) (aa, i)))).
    { destruct Hexp as [[H1 H2]|[H1 H2]]; [left|right]; split.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx aa 0 i Hxx Haa).
        rewrite Hmapx, Hmapa. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy bb 0 i Hyy Hbb).
        rewrite Hmapy, Hmapb. exact H2.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx bb 0 i Hxx Hbb).
        rewrite Hmapx, Hmapb. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy aa 0 i Hyy Haa).
        rewrite Hmapy, Hmapa. exact H2. }
    exact (Ht2id xx yy l d1 d2 l' d1' d2' p q aa bb i la da1 da2 Hx' Hy' Heq
             Hlt Hp1 Hp2 Hq1 Hq2 Hlink' Hpair' Ha' Hb' Hi1 Hi2 Hexp' Heq_l).
Qed.

(** The equal-tag [ID--ID] Tier 3 variant at the encoding: vacuous
    for the same reason as [idx_auxaux_wire_id_ok_encode]. *)
Lemma idx_auxaux_wire_exposure_id_encode : forall M,
  idx_auxaux_wire_exposure_id (encode M).
Proof.
  intros M x y l d1 d2 l' d1' d2' a b i la da1 da2 _ _ Hpair Ha _.
  destruct (encode_active_pair_IA M a b Hpair) as [Hla _].
  rewrite Ha in Hla. discriminate.
Qed.

(** [idx_good''] is preserved along [net_iso]: the Tier 3 clauses
    pull back through [net_iso_surj], [net_iso_label_back],
    [net_iso_has_link_pre], and [net_iso_active_pair_back]; their
    conclusions are tag-only. *)
Lemma idx_good''_net_iso : forall N1 N2,
  well_formed idx_agent idx_arity N1 ->
  net_iso idx_agent idx_arity N1 N2 ->
  idx_good'' N1 -> idx_good'' N2.
Proof.
  intros N1 N2 Hwf Hiso [Hg [Ht Ht_id]].
  unfold idx_good''. split; [| split].
  - apply (idx_good'_net_iso N1 N2 Hwf Hiso Hg).
  - intros x y l d1 d2 l' d1' d2' a b i Hx Hy Heq Hlt Hpair Ha Hb
      Hi1 Hi2 Hexp Heq_l.
    assert (Hx_agent : has_agent idx_agent N2 x).
    { apply (label_Some_has_agent N2 x (ID l d1 d2) Hx). }
    assert (Hy_agent : has_agent idx_agent N2 y).
    { apply (label_Some_has_agent N2 y (ID l' d1' d2') Hy). }
    assert (Ha_agent : has_agent idx_agent N2 a).
    { apply (label_Some_has_agent N2 a IA Ha). }
    assert (Hb_agent : has_agent idx_agent N2 b).
    { apply (label_Some_has_agent N2 b IA Hb). }
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent)
      as [xx [Hxx Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent)
      as [yy [Hyy Hmapy]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso a Ha_agent)
      as [aa [Haa Hmapa]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso b Hb_agent)
      as [bb [Hbb Hmapb]].
    assert (Hx' : agent_label idx_agent N1 xx = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf xx (ID l d1 d2) Hxx Hx). }
    assert (Hy' : agent_label idx_agent N1 yy = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf yy (ID l' d1' d2') Hyy Hy). }
    assert (Ha' : agent_label idx_agent N1 aa = Some IA).
    { rewrite <- Hmapa in Ha.
      exact (net_iso_label_back N1 N2 Hiso Hwf aa IA Haa Ha). }
    assert (Hb' : agent_label idx_agent N1 bb = Some IA).
    { rewrite <- Hmapb in Hb.
      exact (net_iso_label_back N1 N2 Hiso Hwf bb IA Hbb Hb). }
    destruct Hpair as [Hne [Ha2 [Hb2 Hpair_link]]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 aa bb).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf aa bb Haa Hbb).
      rewrite Hmapa, Hmapb.
      split; [exact Hne | split; [exact Ha2 |
        split; [exact Hb2 | exact Hpair_link]]]. }
    assert (Hexp' : ((has_link idx_agent N1 (xx, 0) (aa, i) /\
                      has_link idx_agent N1 (yy, 0) (bb, i)) \/
                     (has_link idx_agent N1 (xx, 0) (bb, i) /\
                      has_link idx_agent N1 (yy, 0) (aa, i)))).
    { destruct Hexp as [[H1 H2]|[H1 H2]]; [left|right]; split.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx aa 0 i Hxx Haa).
        rewrite Hmapx, Hmapa. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy bb 0 i Hyy Hbb).
        rewrite Hmapy, Hmapb. exact H2.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx bb 0 i Hxx Hbb).
        rewrite Hmapx, Hmapb. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy aa 0 i Hyy Haa).
        rewrite Hmapy, Hmapa. exact H2. }
    exact (Ht xx yy l d1 d2 l' d1' d2' aa bb i Hx' Hy' Heq Hlt
             Hpair' Ha' Hb' Hi1 Hi2 Hexp' Heq_l).
  - intros x y l d1 d2 l' d1' d2' a b i la da1 da2 Hx Hy Hpair Ha Hb
      Hi1 Hi2 Hexp Heq_l.
    assert (Hx_agent : has_agent idx_agent N2 x).
    { apply (label_Some_has_agent N2 x (ID l d1 d2) Hx). }
    assert (Hy_agent : has_agent idx_agent N2 y).
    { apply (label_Some_has_agent N2 y (ID l' d1' d2') Hy). }
    assert (Ha_agent : has_agent idx_agent N2 a).
    { apply (label_Some_has_agent N2 a (ID la da1 da2) Ha). }
    assert (Hb_agent : has_agent idx_agent N2 b).
    { apply (label_Some_has_agent N2 b (ID la da1 da2) Hb). }
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent)
      as [xx [Hxx Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent)
      as [yy [Hyy Hmapy]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso a Ha_agent)
      as [aa [Haa Hmapa]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso b Hb_agent)
      as [bb [Hbb Hmapb]].
    assert (Hx' : agent_label idx_agent N1 xx = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf xx (ID l d1 d2) Hxx Hx). }
    assert (Hy' : agent_label idx_agent N1 yy = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf yy (ID l' d1' d2') Hyy Hy). }
    assert (Ha' : agent_label idx_agent N1 aa = Some (ID la da1 da2)).
    { rewrite <- Hmapa in Ha.
      exact (net_iso_label_back N1 N2 Hiso Hwf aa (ID la da1 da2) Haa Ha). }
    assert (Hb' : agent_label idx_agent N1 bb = Some (ID la da1 da2)).
    { rewrite <- Hmapb in Hb.
      exact (net_iso_label_back N1 N2 Hiso Hwf bb (ID la da1 da2) Hbb Hb). }
    destruct Hpair as [Hne [Ha2 [Hb2 Hpair_link]]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 aa bb).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf aa bb Haa Hbb).
      rewrite Hmapa, Hmapb.
      split; [exact Hne | split; [exact Ha2 |
        split; [exact Hb2 | exact Hpair_link]]]. }
    assert (Hexp' : ((has_link idx_agent N1 (xx, 0) (aa, i) /\
                      has_link idx_agent N1 (yy, 0) (bb, i)) \/
                     (has_link idx_agent N1 (xx, 0) (bb, i) /\
                      has_link idx_agent N1 (yy, 0) (aa, i)))).
    { destruct Hexp as [[H1 H2]|[H1 H2]]; [left|right]; split.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx aa 0 i Hxx Haa).
        rewrite Hmapx, Hmapa. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy bb 0 i Hyy Hbb).
        rewrite Hmapy, Hmapb. exact H2.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx bb 0 i Hxx Hbb).
        rewrite Hmapx, Hmapb. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy aa 0 i Hyy Haa).
        rewrite Hmapy, Hmapa. exact H2. }
    exact (Ht_id xx yy l d1 d2 l' d1' d2' aa bb i la da1 da2 Hx' Hy'
             Hpair' Ha' Hb' Hi1 Hi2 Hexp' Heq_l).
Qed.

(** [idx_good'''] is preserved along [net_iso]: the equality
    wire-exposure clause pulls back through [net_iso_surj],
    [net_iso_label_back], [net_iso_has_link_pre], and
    [net_iso_active_pair_back]; its conclusion is tag-only. *)
Lemma idx_good'''_net_iso : forall N1 N2,
  well_formed idx_agent idx_arity N1 ->
  net_iso idx_agent idx_arity N1 N2 ->
  idx_good''' N1 -> idx_good''' N2.
Proof.
  intros N1 N2 Hwf Hiso [Hg [Ht He_id]].
  unfold idx_good'''. split; [| split].
  - apply (idx_good'_net_iso N1 N2 Hwf Hiso Hg).
  - intros x y l d1 d2 l' d1' d2' a b i Hx Hy Hpair Ha Hb
      Hi1 Hi2 Hexp Heq_l.
    assert (Hx_agent : has_agent idx_agent N2 x).
    { apply (label_Some_has_agent N2 x (ID l d1 d2) Hx). }
    assert (Hy_agent : has_agent idx_agent N2 y).
    { apply (label_Some_has_agent N2 y (ID l' d1' d2') Hy). }
    assert (Ha_agent : has_agent idx_agent N2 a).
    { apply (label_Some_has_agent N2 a IA Ha). }
    assert (Hb_agent : has_agent idx_agent N2 b).
    { apply (label_Some_has_agent N2 b IA Hb). }
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent)
      as [xx [Hxx Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent)
      as [yy [Hyy Hmapy]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso a Ha_agent)
      as [aa [Haa Hmapa]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso b Hb_agent)
      as [bb [Hbb Hmapb]].
    assert (Hx' : agent_label idx_agent N1 xx = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf xx (ID l d1 d2) Hxx Hx). }
    assert (Hy' : agent_label idx_agent N1 yy = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf yy (ID l' d1' d2') Hyy Hy). }
    assert (Ha' : agent_label idx_agent N1 aa = Some IA).
    { rewrite <- Hmapa in Ha.
      exact (net_iso_label_back N1 N2 Hiso Hwf aa IA Haa Ha). }
    assert (Hb' : agent_label idx_agent N1 bb = Some IA).
    { rewrite <- Hmapb in Hb.
      exact (net_iso_label_back N1 N2 Hiso Hwf bb IA Hbb Hb). }
    destruct Hpair as [Hne [Ha2 [Hb2 Hpair_link]]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 aa bb).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf aa bb Haa Hbb).
      rewrite Hmapa, Hmapb.
      split; [exact Hne | split; [exact Ha2 |
        split; [exact Hb2 | exact Hpair_link]]]. }
    assert (Hexp' : ((has_link idx_agent N1 (xx, 0) (aa, i) /\
                      has_link idx_agent N1 (yy, 0) (bb, i)) \/
                     (has_link idx_agent N1 (xx, 0) (bb, i) /\
                      has_link idx_agent N1 (yy, 0) (aa, i)))).
    { destruct Hexp as [[H1 H2]|[H1 H2]]; [left|right]; split.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx aa 0 i Hxx Haa).
        rewrite Hmapx, Hmapa. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy bb 0 i Hyy Hbb).
        rewrite Hmapy, Hmapb. exact H2.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx bb 0 i Hxx Hbb).
        rewrite Hmapx, Hmapb. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy aa 0 i Hyy Haa).
        rewrite Hmapy, Hmapa. exact H2. }
    exact (Ht xx yy l d1 d2 l' d1' d2' aa bb i Hx' Hy' Hpair' Ha'
             Hb' Hi1 Hi2 Hexp' Heq_l).
  - intros x y l d1 d2 l' d1' d2' a b i la da1 da2 Hx Hy Hpair Ha Hb
      Hi1 Hi2 Hexp Heq_l.
    assert (Hx_agent : has_agent idx_agent N2 x).
    { apply (label_Some_has_agent N2 x (ID l d1 d2) Hx). }
    assert (Hy_agent : has_agent idx_agent N2 y).
    { apply (label_Some_has_agent N2 y (ID l' d1' d2') Hy). }
    assert (Ha_agent : has_agent idx_agent N2 a).
    { apply (label_Some_has_agent N2 a (ID la da1 da2) Ha). }
    assert (Hb_agent : has_agent idx_agent N2 b).
    { apply (label_Some_has_agent N2 b (ID la da1 da2) Hb). }
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso x Hx_agent)
      as [xx [Hxx Hmapx]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso y Hy_agent)
      as [yy [Hyy Hmapy]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso a Ha_agent)
      as [aa [Haa Hmapa]].
    destruct (net_iso_surj idx_agent idx_arity N1 N2 Hiso b Hb_agent)
      as [bb [Hbb Hmapb]].
    assert (Hx' : agent_label idx_agent N1 xx = Some (ID l d1 d2)).
    { rewrite <- Hmapx in Hx.
      exact (net_iso_label_back N1 N2 Hiso Hwf xx (ID l d1 d2) Hxx Hx). }
    assert (Hy' : agent_label idx_agent N1 yy = Some (ID l' d1' d2')).
    { rewrite <- Hmapy in Hy.
      exact (net_iso_label_back N1 N2 Hiso Hwf yy (ID l' d1' d2') Hyy Hy). }
    assert (Ha' : agent_label idx_agent N1 aa = Some (ID la da1 da2)).
    { rewrite <- Hmapa in Ha.
      exact (net_iso_label_back N1 N2 Hiso Hwf aa (ID la da1 da2) Haa Ha). }
    assert (Hb' : agent_label idx_agent N1 bb = Some (ID la da1 da2)).
    { rewrite <- Hmapb in Hb.
      exact (net_iso_label_back N1 N2 Hiso Hwf bb (ID la da1 da2) Hbb Hb). }
    destruct Hpair as [Hne [Ha2 [Hb2 Hpair_link]]].
    assert (Hpair' : is_active_pair idx_agent idx_arity N1 aa bb).
    { apply (net_iso_active_pair_back N1 N2 Hiso Hwf aa bb Haa Hbb).
      rewrite Hmapa, Hmapb.
      split; [exact Hne | split; [exact Ha2 |
        split; [exact Hb2 | exact Hpair_link]]]. }
    assert (Hexp' : ((has_link idx_agent N1 (xx, 0) (aa, i) /\
                      has_link idx_agent N1 (yy, 0) (bb, i)) \/
                     (has_link idx_agent N1 (xx, 0) (bb, i) /\
                      has_link idx_agent N1 (yy, 0) (aa, i)))).
    { destruct Hexp as [[H1 H2]|[H1 H2]]; [left|right]; split.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx aa 0 i Hxx Haa).
        rewrite Hmapx, Hmapa. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy bb 0 i Hyy Hbb).
        rewrite Hmapy, Hmapb. exact H2.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf xx bb 0 i Hxx Hbb).
        rewrite Hmapx, Hmapb. exact H1.
      - apply (net_iso_has_link_pre N1 N2 Hiso Hwf yy aa 0 i Hyy Haa).
        rewrite Hmapy, Hmapa. exact H2. }
    exact (He_id xx yy l d1 d2 l' d1' d2' aa bb i la da1 da2 Hx' Hy'
             Hpair' Ha' Hb' Hi1 Hi2 Hexp' Heq_l).
Qed.

(** Bounds are preserved by [raw_splice]: kept agents inherit their
    label from [N]; fresh agents are enumerated from the RHS of the
    fired rule.  In the distinct [ID--ID] case the two replicas are
    re-tagged at [hi_l + lo_d1] and [hi_l + lo_d2]: [idx_active_ok]
    of [N] rules out [lo_l = hi_l] (distinct tags with equal levels
    would have equal deltas), so [lo_l < hi_l] and the replica levels
    are at least 1. *)
Lemma idx_agent_bounds_raw_splice : forall N a b (α β : idx_agent) r,
  idx_good N ->
  well_formed idx_agent idx_arity N ->
  is_active_pair idx_agent idx_arity N a b ->
  agent_label idx_agent N a = Some α ->
  agent_label idx_agent N b = Some β ->
  idx_rules α β = Some r ->
  ru_lhs r = (α, β) ->
  idx_agent_bounds (raw_splice idx_agent idx_arity N a b r).
Proof.
  intros N a b α β r [Hbnds [Hact _]] Hwf Hap Hla Hlb Hr Hlhs.
  assert (Hrhs_wf : well_formed idx_agent idx_arity (ru_rhs r)).
  { exact (sys_valid_wf idx_agent idx_system α β r Hr). }
  intros x l d1 d2 Hx.
  assert (Hin : In (x, ID l d1 d2) (nt_agents (raw_splice idx_agent idx_arity N a b r))).
  { exact (agent_label_Some_In _ _ _ _ Hx). }
  destruct (raw_splice_agent_id_cases idx_agent idx_arity N a b r x (ID l d1 d2) Hin)
    as [Hkept|[y [ly [Hx_eq Hy_in]]]].
  - apply (Hbnds x l d1 d2).
    exact (agent_label_In idx_agent idx_arity N Hwf x (ID l d1 d2) Hkept).
  - subst x.
    pose proof (raw_splice_agent_label_fresh idx_agent idx_arity N a b r Hrhs_wf y ly Hy_in) as Hlab.
    rewrite Hx in Hlab. injection Hlab as Hly. subst ly.
    destruct α as [| | lα d1α d2α]; destruct β as [| | lβ d1β d2β];
      cbn [idx_rules] in Hr; injection Hr as Hr'; subst r.
    + unfold rule_ia_ia in Hy_in. simpl in Hy_in. destruct Hy_in.
    + unfold rule_ie_ia, pair0_rhs in Hy_in. simpl in Hy_in.
      destruct Hy_in as [E|[E|[]]]; injection E; discriminate.
    + unfold rule_ia_id, grid_rhs in Hy_in. simpl in Hy_in.
      destruct Hy_in as [E|[E|[E|[E|[]]]]].
      * injection E as _ Elab. subst l d1 d2.
        exact (Hbnds b lβ d1β d2β Hlb).
      * injection E as _ Hl Hd1 Hd2. subst l d1 d2.
        exact (Hbnds b lβ d1β d2β Hlb).
      * injection E. discriminate.
      * injection E. discriminate.
    + unfold rule_ie_ia, pair0_rhs in Hy_in. simpl in Hy_in.
      destruct Hy_in as [E|[E|[]]]; injection E; discriminate.
    + unfold rule_ie_ie in Hy_in. simpl in Hy_in. destruct Hy_in.
    + unfold rule_ie_id, pair0_rhs in Hy_in. simpl in Hy_in.
      destruct Hy_in as [E|[E|[]]]; injection E; discriminate.
    + unfold rule_ia_id, grid_rhs in Hy_in. simpl in Hy_in.
      destruct Hy_in as [E|[E|[E|[E|[]]]]].
      * injection E as _ Hl Hd1 Hd2. subst l d1 d2.
        exact (Hbnds a lα d1α d2α Hla).
      * injection E as _ Hl Hd1 Hd2. subst l d1 d2.
        exact (Hbnds a lα d1α d2α Hla).
      * injection E. discriminate.
      * injection E. discriminate.
    + unfold rule_ie_id, pair0_rhs in Hy_in. simpl in Hy_in.
      destruct Hy_in as [E|[E|[]]]; injection E; discriminate.
    + unfold rule_id_id in Hlhs, Hy_in.
      destruct (idx_tag_eqb lα d1α d2α lβ d1β d2β) eqn:Heq;
        destruct (idx_tag_lt lα d1α d2α lβ d1β d2β) eqn:Hlt.
      * unfold rule_id_id_ann in Hy_in. simpl in Hy_in. destruct Hy_in.
      * exfalso.
        destruct (proj1 (idx_tag_eqb_true_iff lα d1α d2α lβ d1β d2β) Heq) as [-> [-> ->]].
        simpl in Hy_in. destruct Hy_in.
      * unfold rule_id_id_rep in Hy_in. simpl in Hy_in.
        assert (Hlev : (lα < lβ)%Z).
        { destruct (proj1 (idx_tag_lt_true_iff lα d1α d2α lβ d1β d2β) Hlt)
            as [Hlev|[Hlev [Hd1lt|[Hd1eq Hd2lt]]]].
          - exact Hlev.
          - exfalso. destruct (Hact a b lα d1α d2α lβ d1β d2β Hap Hla Hlb Hlev)
              as [Hd1eq _]. lia.
          - exfalso. destruct (Hact a b lα d1α d2α lβ d1β d2β Hap Hla Hlb Hlev)
              as [_ Hd2eq]. lia. }
        pose proof (Hbnds a lα d1α d2α Hla) as [Ha1 [Ha_d1 Ha_d2]].
        pose proof (Hbnds b lβ d1β d2β Hlb) as [Hb1 [Hb_d1 Hb_d2]].
        destruct Hy_in as [E|[E|[E|[E|[]]]]].
        -- injection E as _ Hl Hd1 Hd2. subst l d1 d2. lia.
        -- injection E as _ Hl Hd1 Hd2. subst l d1 d2. lia.
        -- injection E as _ Hl Hd1 Hd2. subst l d1 d2. lia.
        -- injection E as _ Hl Hd1 Hd2. subst l d1 d2. lia.
      * unfold rule_id_id_rep in Hlhs. simpl in Hlhs.
        injection Hlhs as H1 H2.
        assert (Heq_true : idx_tag_eqb lα d1α d2α lβ d1β d2β = true).
        { apply (proj2 (idx_tag_eqb_true_iff lα d1α d2α lβ d1β d2β)).
          repeat split; assumption. }
        rewrite Heq in Heq_true. discriminate.
Qed.

(** Every link of [raw_splice] comes from exactly one of the three
    [splice_links] parts: a rewired non-main, non-wire-incident link
    of [N]; a freshened link of the RHS; or a materialized wire link. *)
Lemma raw_splice_link_cases : forall (N : Net idx_agent) (a b : nat) (r : Rule idx_agent)
  (l : port_ref * port_ref),
  In l (nt_links (raw_splice idx_agent idx_arity N a b r)) ->
  (exists l0, In l0 (nt_links N) /\
     negb (is_main_main_link a b l0) = true /\
     negb (link_incident_wire_bound idx_agent idx_arity a b r l0) = true /\
     mk_link (fst (rewire_link idx_agent idx_arity N a b r l0))
             (snd (rewire_link idx_agent idx_arity N a b r l0)) = l)
  \/ (exists l0, In l0 (nt_links (ru_rhs r)) /\
     mk_link (freshen_pr idx_agent N (fst l0)) (freshen_pr idx_agent N (snd l0)) = l)
  \/ (exists c, In c (ru_conn r) /\ wire_link idx_agent idx_arity N a b r c = Some l).
Proof.
  intros N a b r l Hl. unfold raw_splice, splice_links in Hl.
  apply in_app_or in Hl. destruct Hl as [Hl|Hl].
  - apply in_map_iff in Hl. destruct Hl as [l0 [Heq Hin]].
    apply (proj1 (filter_In _ _ _)) in Hin.
    simpl in Hin.
    pose proof (proj1 (Bool.andb_true_iff _ _) (proj2 Hin)) as [Hmm Hnw].
    left. exists l0. split; [exact (proj1 Hin) | split; [| split]].
    + exact Hmm.
    + exact Hnw.
    + exact Heq.
  - apply in_app_or in Hl. destruct Hl as [Hl|Hl].
    + apply in_map_iff in Hl. destruct Hl as [l0 [Heq Hin]].
      right. left. exists l0. split; [exact Hin | exact Heq].
    + unfold wire_links in Hl. apply In_remove_dup_links in Hl.
      apply in_flat_map in Hl. destruct Hl as [c [Hc Hccx]].
      destruct (wire_link idx_agent idx_arity N a b r c) eqn:Hwl.
      * simpl in Hccx. destruct Hccx as [Hlp|Hfalse]; [|destruct Hfalse].
        subst l. right. right. exists c. split; [exact Hc | exact Hwl].
      * simpl in Hccx. destruct Hccx.
Qed.

(**************************************************************************)
(** ** S6b probes (global analysis, re-verified) *)

(** [probe97_N0]: an active [ID--ID] pair [0]--[1] joined by an
    auxiliary link, with [hi_l + lo_d1 = lo_l] but different deltas.
    Tier 1 excludes it. *)
Definition probe97_N0 : Net idx_agent :=
  mkNet ((0, ID 6 0 0) :: (1, ID 6 1 0) :: nil)
        ((((0, 0), (1, 0)) :: ((0, 1), (1, 1)) :: nil)).

(** [probe97_W]: an active [IA--IA] pair whose wired auxiliary port
    [1] exposes two [ID] agents joined by an auxiliary link, with
    [hi_l + lo_d1 = lo_l] but different deltas.  Tier 1 holds
    vacuously here (the only active pair is [IA--IA]); firing the
    [IA--IA] wire step materializes the [ID--ID] main--main link,
    after which Tier 1 fails.  Tier 2 excludes [probe97_W] itself. *)
Definition probe97_W : Net idx_agent :=
  mkNet ((0, IA) :: (1, IA) :: (2, ID 6 0 0) :: (3, ID 6 1 0) :: nil)
        ((((0, 0), (1, 0)) :: ((0, 1), (2, 0)) :: ((1, 1), (3, 0)) ::
          ((2, 1), (3, 2)) :: nil)).

(** [probe97_C]: [probe97_W] without the auxiliary link between the
    exposed [ID] agents.  Tier 1 and Tier 2 both hold vacuously
    here, but firing the [IA--IA] wire step still materializes a
    bad active [ID--ID] pair: this shows the Tier 1 + Tier 2
    strengthening as stated does not by itself make
    [idx_active_ok] inductive; see [probe97_C_step_bad]. *)
Definition probe97_C : Net idx_agent :=
  mkNet ((0, IA) :: (1, IA) :: (2, ID 6 0 0) :: (3, ID 6 1 0) :: nil)
        ((((0, 0), (1, 0)) :: ((0, 1), (2, 0)) :: ((1, 1), (3, 0)) :: nil)).

(** [probe97_D]: [probe97_C] with the exposed deltas shifted by 2
    ([2] is [ID 6 2 0], [3] is [ID 6 3 0]).  The wired port is [1],
    so the pinned Tier 3 level equation is [6 + 2 = 6], which is
    false: Tier 3 holds vacuously here (as do Tiers 1 and 2), yet
    the [IA--IA] wire step materializes the same bad active pair
    as for [probe97_C].  This shows the level-equation form of
    Tier 3 does not make [idx_active_ok] inductive either: a wire
    materializes the original levels [l] and [l'], so the
    relevant equality for the new pair is [l = l'], not a shifted
    equation. *)
Definition probe97_D : Net idx_agent :=
  mkNet ((0, IA) :: (1, IA) :: (2, ID 6 2 0) :: (3, ID 6 3 0) :: nil)
        ((((0, 0), (1, 0)) :: ((0, 1), (2, 0)) :: ((1, 1), (3, 0)) :: nil)).

Lemma probe97_N0_not_auxaux_ok : ~ idx_auxaux_ok probe97_N0.
Proof.
  intros H. unfold idx_auxaux_ok in H.
  assert (Hpair : is_active_pair idx_agent idx_arity probe97_N0 0 1).
  { unfold is_active_pair, has_link, has_agent, agent_label. simpl.
    repeat split.
    - lia.
    - discriminate.
    - discriminate.
    - left. left. reflexivity. }
  assert (Hla : agent_label idx_agent probe97_N0 0 = Some (ID 6%Z 0%Z 0%Z)) by reflexivity.
  assert (Hlb : agent_label idx_agent probe97_N0 1 = Some (ID 6%Z 1%Z 0%Z)) by reflexivity.
  assert (Heq : idx_tag_eqb 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z = false) by reflexivity.
  assert (Hlt : idx_tag_lt 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z = true) by reflexivity.
  assert (Hlink : has_link idx_agent probe97_N0 (0, 1) (1, 1)).
  { unfold has_link. simpl. left. right. left. reflexivity. }
  destruct (H 0 1 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z 1 1 Hpair Hla Hlb Heq Hlt
              (le_n 1) (le_S 1 1 (le_n 1)) (le_n 1) (le_S 1 1 (le_n 1))
              Hlink eq_refl) as [Hd1 Hd2]. discriminate Hd1.
Qed.
Lemma probe97_W_auxaux_ok : idx_auxaux_ok probe97_W.
Proof.
  intros a b l d1 d2 l' d1' d2' i j Hpair Hla.
  destruct Hpair as [_ [_ [_ Hlink]]].
  unfold has_link in Hlink. simpl in Hlink.
  repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
  all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
  all: destruct Hlink.
Qed.
Lemma probe97_W_not_auxaux_wire_ok : ~ idx_auxaux_wire_ok probe97_W.
Proof.
  intros H. unfold idx_auxaux_wire_ok in H.
  assert (Hpair : is_active_pair idx_agent idx_arity probe97_W 0 1).
  { unfold is_active_pair, has_link, has_agent, agent_label. simpl.
    repeat split.
    - lia.
    - discriminate.
    - discriminate.
    - left. left. reflexivity. }
  assert (Hlx : agent_label idx_agent probe97_W 2 = Some (ID 6%Z 0%Z 0%Z)) by reflexivity.
  assert (Hly : agent_label idx_agent probe97_W 3 = Some (ID 6%Z 1%Z 0%Z)) by reflexivity.
  assert (Hla : agent_label idx_agent probe97_W 0 = Some IA) by reflexivity.
  assert (Hlb : agent_label idx_agent probe97_W 1 = Some IA) by reflexivity.
  assert (Heq : idx_tag_eqb 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z = false) by reflexivity.
  assert (Hlt : idx_tag_lt 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z = true) by reflexivity.
  assert (Hlink : has_link idx_agent probe97_W (2, 1) (3, 2)).
  { unfold has_link. simpl. left. right. right. right. left. reflexivity. }
  assert (Hex1 : has_link idx_agent probe97_W (2, 0) (0, 1)).
  { unfold has_link. simpl. right. right. left. reflexivity. }
  assert (Hex2 : has_link idx_agent probe97_W (3, 0) (1, 1)).
  { unfold has_link. simpl. right. right. right. left. reflexivity. }
  destruct (H 2 3 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z 1 2 0 1 1 Hlx Hly Heq Hlt
              (le_n 1) (le_S 1 1 (le_n 1)) (le_S 1 1 (le_n 1)) (le_n 2)
              Hlink Hpair Hla Hlb (le_n 1) (le_S 1 1 (le_n 1))
              (or_introl (conj Hex1 Hex2)) eq_refl) as [Hd1 Hd2].
  discriminate Hd1.
Qed.
Lemma probe97_C_auxaux_ok : idx_auxaux_ok probe97_C.
Proof.
  intros a b l d1 d2 l' d1' d2' i j Hpair Hla.
  destruct Hpair as [_ [_ [_ Hlink]]].
  unfold has_link in Hlink. simpl in Hlink.
  repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
  all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
  all: destruct Hlink.
Qed.
Lemma probe97_C_auxaux_wire_ok : idx_auxaux_wire_ok probe97_C.
Proof.
  intros x y l d1 d2 l' d1' d2' p q a b i Hx Hy Heq Hlt Hp1 Hp2 Hq1 Hq2 Hlink.
  unfold has_link in Hlink. simpl in Hlink.
  repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
  all: try (injection Hlink as Hq Hp; lia).
  all: destruct Hlink.
Qed.
Lemma probe97_C_good' : idx_good' probe97_C.
Proof.
  unfold idx_good', idx_good. split; [| split; [| split]].
  - split; [| split].
    + intros a l d1 d2 Hlab.
      destruct a as [|[|[|[|a]]]]; simpl in Hlab; try discriminate Hlab.
      * injection Hlab as Hd2 Hd1 Hl. subst l d1 d2. repeat split; lia.
      * injection Hlab as Hd2 Hd1 Hl. subst l d1 d2. repeat split; lia.
    + intros a b l d1 d2 l' d1' d2' Hpair Hla.
      destruct Hpair as [_ [_ [_ Hlink]]].
      unfold has_link in Hlink. simpl in Hlink.
      repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
      all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
      all: destruct Hlink.
    + unfold idx_exposed_ok. split; [| split].
      * intros a b l d1 d2 l' d1' d2' i e l'' d1'' d2'' Hpair Hla.
        destruct Hpair as [_ [_ [_ Hlink]]].
        unfold has_link in Hlink. simpl in Hlink.
        repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
        all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
        all: destruct Hlink.
      * intros a b l d1 d2 l' d1' d2' j e l'' d1'' d2'' Hpair Hla.
        destruct Hpair as [_ [_ [_ Hlink]]].
        unfold has_link in Hlink. simpl in Hlink.
        repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
        all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
        all: destruct Hlink.
      * intros a b l d1 d2 i e l'' d1'' d2'' Hpair _ Hlb.
        destruct Hpair as [_ [_ [_ Hlink]]].
        unfold has_link in Hlink. simpl in Hlink.
        repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
        all: try (injection Hlink as Hb Ha; subst a b; simpl in Hlb; discriminate).
        all: destruct Hlink.
  - exact probe97_C_auxaux_ok.
  - exact probe97_C_auxaux_wire_ok.
  - intros x y l d1 d2 l' d1' d2' p q a b i la da1 da2 Hx Hy Heq Hlt
      Hp1 Hp2 Hq1 Hq2 Hlink Hpair Hla.
    destruct Hpair as [_ [_ [_ Hlink2]]].
    unfold has_link in Hlink2. simpl in Hlink2.
    repeat (destruct Hlink2 as [Hlink2|Hlink2]); try discriminate Hlink2.
    all: try (injection Hlink2 as Hb Ha; subst a b; simpl in Hla; discriminate).
    all: destruct Hlink2.
Qed.
Lemma probe97_D_good'' : idx_good'' probe97_D.
Proof.
  unfold idx_good'', idx_good', idx_good. split; [| split].
  - split; [| split; [| split]].
    + split; [| split].
      * intros a l d1 d2 Hlab.
        destruct a as [|[|[|[|a]]]]; simpl in Hlab; try discriminate Hlab.
        -- injection Hlab as Hd2 Hd1 Hl. subst l d1 d2. repeat split; lia.
        -- injection Hlab as Hd2 Hd1 Hl. subst l d1 d2. repeat split; lia.
      * intros a b l d1 d2 l' d1' d2' Hpair Hla.
        destruct Hpair as [_ [_ [_ Hlink]]].
        unfold has_link in Hlink. simpl in Hlink.
        repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
        all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
        all: destruct Hlink.
      * unfold idx_exposed_ok. split; [| split].
        -- intros a b l d1 d2 l' d1' d2' i e l'' d1'' d2'' Hpair Hla.
           destruct Hpair as [_ [_ [_ Hlink]]].
           unfold has_link in Hlink. simpl in Hlink.
           repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
           all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
           all: destruct Hlink.
        -- intros a b l d1 d2 l' d1' d2' j e l'' d1'' d2'' Hpair Hla.
           destruct Hpair as [_ [_ [_ Hlink]]].
           unfold has_link in Hlink. simpl in Hlink.
           repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
           all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
           all: destruct Hlink.
        -- intros a b l d1 d2 i e l'' d1'' d2'' Hpair _ Hlb.
           destruct Hpair as [_ [_ [_ Hlink]]].
           unfold has_link in Hlink. simpl in Hlink.
           repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
           all: try (injection Hlink as Hb Ha; subst a b; simpl in Hlb; discriminate).
           all: destruct Hlink.
    + intros a b l d1 d2 l' d1' d2' i j Hpair Hla.
    destruct Hpair as [_ [_ [_ Hlink]]].
    unfold has_link in Hlink. simpl in Hlink.
    repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
    all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
    all: destruct Hlink.
    + intros x y l d1 d2 l' d1' d2' p q a b i Hx Hy Heq Hlt Hp1 Hp2 Hq1 Hq2 Hlink.
      unfold has_link in Hlink. simpl in Hlink.
      repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
      all: try (injection Hlink as Hq Hp; lia).
      all: destruct Hlink.
    + intros x y l d1 d2 l' d1' d2' p q a b i la da1 da2 Hx Hy Heq Hlt
        Hp1 Hp2 Hq1 Hq2 Hlink Hpair Hla.
      destruct Hpair as [_ [_ [_ Hlink2]]].
      unfold has_link in Hlink2. simpl in Hlink2.
      repeat (destruct Hlink2 as [Hlink2|Hlink2]); try discriminate Hlink2.
      all: try (injection Hlink2 as Hb Ha; subst a b; simpl in Hla; discriminate).
      all: destruct Hlink2.
  - intros x y l d1 d2 l' d1' d2' a b i Hx Hy Heq Hlt Hpair Ha Hb Hi1 Hi2 Hexp Heq_l.
    destruct x as [|[|[|[|x]]]]; simpl in Hx; try discriminate Hx.
    + destruct y as [|[|[|[|y]]]]; simpl in Hy; try discriminate Hy.
      * injection Hx as Hd2 Hd1 Hl. injection Hy as Hd2' Hd1' Hl'. subst l d1 d2 l' d1' d2'.
        discriminate Heq.
      * injection Hx as Hd2 Hd1 Hl. injection Hy as Hd2' Hd1' Hl'. subst l d1 d2 l' d1' d2'.
        destruct i as [|[|i]]; try lia.
        -- destruct Hexp as [[H1 H2]|[H1 H2]]; unfold has_link in H1; simpl in H1.
           all: repeat (destruct H1 as [H1|H1]).
           all: try (injection H1; lia).
           all: try discriminate H1.
           all: destruct H1.
    + destruct y as [|[|[|[|y]]]]; simpl in Hy; try discriminate Hy.
      * injection Hx as Hd2 Hd1 Hl. injection Hy as Hd2' Hd1' Hl'. subst l d1 d2 l' d1' d2'.
        discriminate Hlt.
      * injection Hx as Hd2 Hd1 Hl. injection Hy as Hd2' Hd1' Hl'. subst l d1 d2 l' d1' d2'.
        discriminate Heq.
  - intros x y l d1 d2 l' d1' d2' a b i la da1 da2 Hx Hy Hpair Hla.
    destruct Hpair as [_ [_ [_ Hlink]]].
    unfold has_link in Hlink. simpl in Hlink.
    repeat (destruct Hlink as [Hlink|Hlink]); try discriminate Hlink.
    all: try (injection Hlink as Hb Ha; subst a b; simpl in Hla; discriminate).
    all: destruct Hlink.
Qed.
Lemma probe97_C_not_auxaux_wire_exposure : ~ idx_auxaux_wire_exposure probe97_C.
Proof.
  intros H. unfold idx_auxaux_wire_exposure in H.
  assert (Hpair : is_active_pair idx_agent idx_arity probe97_C 0 1).
  { unfold is_active_pair, has_link, has_agent, agent_label. simpl.
    repeat split.
    - lia.
    - discriminate.
    - discriminate.
    - left. left. reflexivity. }
  assert (Hlx : agent_label idx_agent probe97_C 2 = Some (ID 6%Z 0%Z 0%Z)) by reflexivity.
  assert (Hly : agent_label idx_agent probe97_C 3 = Some (ID 6%Z 1%Z 0%Z)) by reflexivity.
  assert (Hla : agent_label idx_agent probe97_C 0 = Some IA) by reflexivity.
  assert (Hlb : agent_label idx_agent probe97_C 1 = Some IA) by reflexivity.
  assert (Heq : idx_tag_eqb 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z = false) by reflexivity.
  assert (Hlt : idx_tag_lt 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z = true) by reflexivity.
  assert (Hex1 : has_link idx_agent probe97_C (2, 0) (0, 1)).
  { unfold has_link. simpl. right. right. left. reflexivity. }
  assert (Hex2 : has_link idx_agent probe97_C (3, 0) (1, 1)).
  { unfold has_link. simpl. right. right. right. left. reflexivity. }
  destruct (H 2 3 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z 0 1 1 Hlx Hly Heq Hlt
              Hpair Hla Hlb (le_n 1) (le_S 1 1 (le_n 1))
              (or_introl (conj Hex1 Hex2)) eq_refl) as [Hd1 Hd2].
  discriminate Hd1.
Qed.
Lemma probe97_D_step_bad :
  ~ idx_active_ok (raw_splice idx_agent idx_arity probe97_D 0 1 rule_ia_ia).
Proof.
  intros H.
  assert (Hpair : is_active_pair idx_agent idx_arity
             (raw_splice idx_agent idx_arity probe97_D 0 1 rule_ia_ia) 2 3).
  { unfold is_active_pair, has_link, has_agent, agent_label. simpl.
    repeat split.
    - lia.
    - discriminate.
    - discriminate.
    - left. left. reflexivity. }
  assert (Hlx : agent_label idx_agent
             (raw_splice idx_agent idx_arity probe97_D 0 1 rule_ia_ia) 2
             = Some (ID 6%Z 2%Z 0%Z)) by reflexivity.
  assert (Hly : agent_label idx_agent
             (raw_splice idx_agent idx_arity probe97_D 0 1 rule_ia_ia) 3
             = Some (ID 6%Z 3%Z 0%Z)) by reflexivity.
  destruct (H 2 3 6%Z 2%Z 0%Z 6%Z 3%Z 0%Z Hpair Hlx Hly eq_refl) as [Hd1 Hd2].
  discriminate Hd1.
Qed.

Lemma probe97_D_well_formed : well_formed idx_agent idx_arity probe97_D.
Proof.
  constructor.
  - repeat apply NoDup_cons.
    + simpl. intros [H|[H|[H|[]]]]; discriminate.
    + simpl. intros [H|[H|[]]]; discriminate.
    + simpl. intros [H|[]]; discriminate.
    + simpl. intros [].
    + constructor.
  - intros a b p q Hin. simpl in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[]]]].
    all: injection Hin as Hq Hp Hb Ha; subst a b p q; repeat split;
      try (unfold has_agent, agent_label; simpl; discriminate);
      unfold agent_label, agent_label_lookup in H, H0; simpl in H, H0;
      injection H as Heq; subst la; injection H0 as Heq0; subst lb;
      simpl; lia.
  - intros pr l1 l2 H1 H2 Hne [He1 He2]. simpl in H1, H2.
    destruct H1 as [H1|[H1|[H1|[]]]]; destruct H2 as [H2|[H2|[H2|[]]]];
      subst l1 l2.
    all: try (exfalso; apply Hne; reflexivity).
    all: destruct pr as [pa pp]; unfold link_end in He1, He2;
      simpl in He1, He2; destruct He1 as [E1|E1]; destruct He2 as [E2|E2];
      injection E1 as Ea Ep; subst pa pp; discriminate E2.
  - intros l Hl. simpl in Hl.
    destruct Hl as [Hl|[Hl|[Hl|[]]]]; subst l; reflexivity.
  - intros l Hl. simpl in Hl.
    destruct Hl as [Hl|[Hl|[Hl|[]]]]; subst l; discriminate.
Qed.

Lemma probe97_D_active_pair :
  is_active_pair idx_agent idx_arity probe97_D 0 1.
Proof.
  unfold is_active_pair, has_link, has_agent, agent_label. simpl.
  repeat split.
  - lia.
  - discriminate.
  - discriminate.
  - left. left. reflexivity.
Qed.

Lemma probe97_D_rule : idx_rules IA IA = Some rule_ia_ia /\ ru_lhs rule_ia_ia = (IA, IA).
Proof. split; reflexivity. Qed.

(** The pinned Tier 3 does not make [idx_active_ok] (hence
    [idx_good'']) inductive: [probe97_D] satisfies [idx_good''],
    is well-formed with active pair [0]--[1], and its [IA--IA]
    step violates [idx_active_ok].  Any universal preservation
    lemma of the form [idx_good'' N -> ... -> idx_good'' (raw_splice ...)]
    is therefore false for the pinned shape; the level equation
    [l' + d_i = l] in [idx_auxaux_wire_exposure] is not implied
    by the new pair's equality of levels [l = l']. *)
Lemma probe97_D_step_not_good'' :
  ~ idx_good'' (raw_splice idx_agent idx_arity probe97_D 0 1 rule_ia_ia).
Proof.
  intros H. unfold idx_good'', idx_good', idx_good in H.
  destruct H as [H _]. destruct H as [Hg _]. destruct Hg as [_ [Hact _]].
  exact (probe97_D_step_bad Hact).
Qed.
Lemma probe97_C_step_bad :
  ~ idx_active_ok (raw_splice idx_agent idx_arity probe97_C 0 1 rule_ia_ia).
Proof.
  intros H.
  assert (Hpair : is_active_pair idx_agent idx_arity
             (raw_splice idx_agent idx_arity probe97_C 0 1 rule_ia_ia) 2 3).
  { unfold is_active_pair, has_link, has_agent, agent_label. simpl.
    repeat split.
    - lia.
    - discriminate.
    - discriminate.
    - left. left. reflexivity. }
  assert (Hlx : agent_label idx_agent
             (raw_splice idx_agent idx_arity probe97_C 0 1 rule_ia_ia) 2
             = Some (ID 6%Z 0%Z 0%Z)) by reflexivity.
  assert (Hly : agent_label idx_agent
             (raw_splice idx_agent idx_arity probe97_C 0 1 rule_ia_ia) 3
             = Some (ID 6%Z 1%Z 0%Z)) by reflexivity.
  destruct (H 2 3 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z Hpair Hlx Hly eq_refl) as [Hd1 Hd2].
  discriminate Hd1.
Qed.

(** [probe97_C] is well-formed, so the [IA--IA] step from it is a
    genuine step: with [probe97_C_good'] and [probe97_C_step_bad],
    the raw-splice preservation component of any [idx_good'_step]
    is false for Tier 1 + Tier 2 as stated. *)
Lemma probe97_C_well_formed : well_formed idx_agent idx_arity probe97_C.
Proof.
  constructor.
  - repeat apply NoDup_cons.
    + simpl. intros [H|[H|[H|[]]]]; discriminate.
    + simpl. intros [H|[H|[]]]; discriminate.
    + simpl. intros [H|[]]; discriminate.
    + simpl. intros [].
    + constructor.
  - intros a b p q Hin. simpl in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[]]]].
    all: injection Hin as Hq Hp Hb Ha; subst a b p q; repeat split;
      try (unfold has_agent, agent_label; simpl; discriminate);
      unfold agent_label, agent_label_lookup in H, H0; simpl in H, H0;
      injection H as Heq; subst la; injection H0 as Heq0; subst lb;
      simpl; lia.
  - intros pr l1 l2 H1 H2 Hne [He1 He2]. simpl in H1, H2.
    destruct H1 as [H1|[H1|[H1|[]]]]; destruct H2 as [H2|[H2|[H2|[]]]];
      subst l1 l2.
    all: try (exfalso; apply Hne; reflexivity).
    all: destruct pr as [pa pp]; unfold link_end in He1, He2;
      simpl in He1, He2; destruct He1 as [E1|E1]; destruct He2 as [E2|E2];
      injection E1 as Ea Ep; subst pa pp; discriminate E2.
  - intros l Hl. simpl in Hl.
    destruct Hl as [Hl|[Hl|[Hl|[]]]]; subst l; reflexivity.
  - intros l Hl. simpl in Hl.
    destruct Hl as [Hl|[Hl|[Hl|[]]]]; subst l; discriminate.
Qed.

Lemma probe97_C_active_pair :
  is_active_pair idx_agent idx_arity probe97_C 0 1.
Proof.
  unfold is_active_pair, has_link, has_agent, agent_label. simpl.
  repeat split.
  - lia.
  - discriminate.
  - discriminate.
  - left. left. reflexivity.
Qed.

Lemma probe97_C_rule : idx_rules IA IA = Some rule_ia_ia /\ ru_lhs rule_ia_ia = (IA, IA).
Proof. split; reflexivity. Qed.

(** Pilot (a): [probe97_C] violates the unshifted equality clause:
    the exposed far endpoints have equal levels [6] but deltas
    [0] vs [1].  The shifted Tier 3 clause also excludes [probe97_C];
    this is the unshifted form. *)
Lemma probe97_C_not_auxaux_wire_exposure_eq :
  ~ idx_auxaux_wire_exposure_eq probe97_C.
Proof.
  intros H. unfold idx_auxaux_wire_exposure_eq in H.
  assert (Hpair : is_active_pair idx_agent idx_arity probe97_C 0 1).
  { unfold is_active_pair, has_link, has_agent, agent_label. simpl.
    repeat split.
    - lia.
    - discriminate.
    - discriminate.
    - left. left. reflexivity. }
  assert (Hlx : agent_label idx_agent probe97_C 2 = Some (ID 6%Z 0%Z 0%Z)) by reflexivity.
  assert (Hly : agent_label idx_agent probe97_C 3 = Some (ID 6%Z 1%Z 0%Z)) by reflexivity.
  assert (Hla : agent_label idx_agent probe97_C 0 = Some IA) by reflexivity.
  assert (Hlb : agent_label idx_agent probe97_C 1 = Some IA) by reflexivity.
  assert (Hex1 : has_link idx_agent probe97_C (2, 0) (0, 1)).
  { unfold has_link. simpl. right. right. left. reflexivity. }
  assert (Hex2 : has_link idx_agent probe97_C (3, 0) (1, 1)).
  { unfold has_link. simpl. right. right. right. left. reflexivity. }
  destruct (H 2 3 6%Z 0%Z 0%Z 6%Z 1%Z 0%Z 0 1 1 Hlx Hly Hpair Hla Hlb
              (le_n 1) (le_S 1 1 (le_n 1))
              (or_introl (conj Hex1 Hex2)) eq_refl) as [Hd1 Hd2].
  discriminate Hd1.
Qed.

(** Pilot (a): [probe97_D] violates the unshifted equality clause
    too -- the exposed far endpoints have equal levels [6] but
    deltas [2] vs [3].  This is the case the shifted Tier 3 clause
    misses, since [6 + 2 = 6] is false. *)
Lemma probe97_D_not_auxaux_wire_exposure_eq :
  ~ idx_auxaux_wire_exposure_eq probe97_D.
Proof.
  intros H. unfold idx_auxaux_wire_exposure_eq in H.
  assert (Hpair : is_active_pair idx_agent idx_arity probe97_D 0 1).
  { unfold is_active_pair, has_link, has_agent, agent_label. simpl.
    repeat split.
    - lia.
    - discriminate.
    - discriminate.
    - left. left. reflexivity. }
  assert (Hlx : agent_label idx_agent probe97_D 2 = Some (ID 6%Z 2%Z 0%Z)) by reflexivity.
  assert (Hly : agent_label idx_agent probe97_D 3 = Some (ID 6%Z 3%Z 0%Z)) by reflexivity.
  assert (Hla : agent_label idx_agent probe97_D 0 = Some IA) by reflexivity.
  assert (Hlb : agent_label idx_agent probe97_D 1 = Some IA) by reflexivity.
  assert (Hex1 : has_link idx_agent probe97_D (2, 0) (0, 1)).
  { unfold has_link. simpl. right. right. left. reflexivity. }
  assert (Hex2 : has_link idx_agent probe97_D (3, 0) (1, 1)).
  { unfold has_link. simpl. right. right. right. left. reflexivity. }
  destruct (H 2 3 6%Z 2%Z 0%Z 6%Z 3%Z 0%Z 0 1 1 Hlx Hly Hpair Hla Hlb
              (le_n 1) (le_S 1 1 (le_n 1))
              (or_introl (conj Hex1 Hex2)) eq_refl) as [Hd1 Hd2].
  discriminate Hd1.
Qed.
