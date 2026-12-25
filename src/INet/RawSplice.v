(**
 * RawSplice — the raw splice construction.
 *
 * The fourth stage of the splice pipeline: assembling the raw rewrite step
 * on a net at an active pair using a rule. [splice_agents] is the surviving
 * agents followed by the freshened RHS agents; [splice_links] is the rewired
 * surviving links (minus the main–main link and the wire-boundary links),
 * the freshened RHS links, and the wire-materialized links; [raw_splice] is
 * the resulting net.
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [Rewire], [WireResolve], [Boundary], [Net], [Agent] and
 * [Freshen] and is depended on by [Splice] (and, through it, by the rest of
 * the splice machinery).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import NetIso.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import WireResolve.
Require Import Rewire.

(**************************************************************************)
(** ** The raw splice *)

(** The agents of [raw_splice A Ar N a1 a2 r]: the agents of [N] other than
    [a1] and [a2], followed by the freshened agents of the RHS of [r]. *)
Definition splice_agents (A : Type) (N : Net A) (a1 a2 : nat) (r : Rule A) : list (nat * A) :=
  filter (fun p => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2)) (nt_agents N)
  ++ map (fun p => (fresh_id A N (fst p), snd p)) (nt_agents (ru_rhs r)).

(** The links of [raw_splice A Ar N a1 a2 r]:
    * the links of [N] other than the main–main link **and** other than the
      links incident to a wire boundary position, with their endpoints rewired
      (hand-off boundary ports are redirected to the freshened RHS port; the
      remaining endpoints are kept);
    * followed by the freshened links of the RHS of [r];
    * followed by the links **materialized** by the wires of [r] (one per
      [(EpBound, EpBound)] connection, joining the far endpoints of the net
      links that were incident to the two boundary positions).

    The wire-boundary links are dropped (not rewired): their far endpoints are
    rejoined by the wire materialization, so rewiring them would either
    reference a removed port or double-connect a far endpoint.

    Every link is stored in its **canonical orientation** ([mk_link] form): the
    rewired and freshened links are canonicalized after their endpoints are
    computed, and the wire links are canonical by construction. This is what
    makes the spliced net satisfy [well_formed.wf_canonical]. *)
Definition splice_links (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) : list (port_ref * port_ref) :=
  map (fun l => mk_link (fst (rewire_link A Ar N a1 a2 r l))
                          (snd (rewire_link A Ar N a1 a2 r l)))
      (filter (fun l => negb (is_main_main_link a1 a2 l)
                        && negb (link_incident_wire_bound A Ar a1 a2 r l))
              (nt_links N))
  ++ map (fun l => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r))
  ++ wire_links A Ar N a1 a2 r.

(** [raw_splice A Ar N a1 a2 r] is the raw rewrite step on the net [N] at the
    active pair ([a1], [a2]) using the rule [r]: it removes the agents [a1]
    and [a2] and the main–main link between them, inserts the RHS of [r] with
    fresh agent ids (disjoint from [N]'s, by [fresh_id]), and rewires every
    link of [N] incident to a boundary port to the matching freshened RHS free
    port.

    **Orientation convention.** [a1] is the agent whose label is
    [fst (ru_lhs r)] and [a2] the agent whose label is [snd (ru_lhs r)].
    Callers enforce this ([step_intro] pins it with an explicit premise).

    **Boundary convention.** The boundary of the pair is the list of the aux
    ports of [a1] in port order [1 .. Ar (fst (ru_lhs r))], followed by the aux
    ports of [a2] in port order [1 .. Ar (snd (ru_lhs r))]. Its length is
    [Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))] = [length (ru_iface r)] (by
    [sys_valid_len]), and position [i] (0-based) of the boundary corresponds
    positionally to the [i]-th element of [ru_iface r].

    The result is well-formed under the premises of [raw_splice_wf]. *)
Definition raw_splice (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) : Net A :=
  mkNet A (splice_agents A N a1 a2 r) (splice_links A Ar N a1 a2 r).

(**************************************************************************)
(** ** The [ba]-based splice (65-S1b) *)

(** [splice_map A N ba x] is the renaming from [raw_splice] ids to
    [ba]-based ids: ids at or below [max_agent_id A N] (the survivors) are
    kept, and ids above it (the freshened RHS ids, [fresh_id A N a =
    max_agent_id A N + 1 + a]) are sent to [ba + a]. *)
Definition splice_map (A : Type) (N : Net A) (ba : nat) (x : nat) : nat :=
  (if Nat.ltb (max_agent_id A N) x
   then ba + (x - S (max_agent_id A N))
   else x)%nat.

(** Renaming one port reference by [f] on its agent id. *)
Definition rename_pr (f : nat -> nat) (pr : port_ref) : port_ref :=
  (f (fst pr), snd pr).

(** Renaming one link by [f], re-canonicalized with [mk_link]. *)
Definition rename_link (f : nat -> nat) (l : port_ref * port_ref) : port_ref * port_ref :=
  mk_link (rename_pr f (fst l)) (rename_pr f (snd l)).

(** [rename_net f N] is [N] with every agent id and link endpoint renamed
    by [f] (links re-canonicalized). *)
Definition rename_net (A : Type) (f : nat -> nat) (N : Net A) : Net A :=
  mkNet A (map (fun p => (f (fst p), snd p)) (nt_agents N))
           (map (rename_link f) (nt_links N)).

(** [splice_at A Ar N a1 a2 r ba] is the [ba]-based splice: [raw_splice]
    renamed by [splice_map A N ba], so the RHS agents (and every freshened
    endpoint, including the rewired and wire-materialized links) sit at
    [ba + x] for RHS id [x], while survivors keep their ids. Defining it as
    the renaming of [raw_splice] (rather than by re-freshening each
    construction site) makes [splice_at_iso] unconditional in the link
    endpoints: a freshened id and a dangling original id above
    [max_agent_id] are indistinguishable by value alone. On well-formed
    nets the two descriptions coincide, since every non-freshened endpoint
    is an agent id, hence at most [max_agent_id A N]. *)
Definition splice_at (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (ba : nat) : Net A :=
  rename_net A (splice_map A N ba) (raw_splice A Ar N a1 a2 r).

Lemma splice_map_fresh (A : Type) (N : Net A) (ba a : nat) :
  splice_map A N ba (fresh_id A N a) = (ba + a)%nat.
Proof.
  unfold splice_map, fresh_id.
  assert (Hlt : (max_agent_id A N < max_agent_id A N + 1 + a)%nat) by lia.
  rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
  lia.
Qed.

Lemma splice_map_le (A : Type) (N : Net A) (ba x : nat) :
  (x <= max_agent_id A N)%nat -> splice_map A N ba x = x.
Proof.
  intros Hx. unfold splice_map.
  rewrite (proj2 (Nat.ltb_ge _ _) Hx). reflexivity.
Qed.

Lemma rename_pr_fresh (A : Type) (N : Net A) (ba : nat) (pr : port_ref) :
  rename_pr (splice_map A N ba) (freshen_pr A N pr) = (ba + fst pr, snd pr)%nat.
Proof.
  unfold rename_pr, freshen_pr. simpl.
  rewrite splice_map_fresh. reflexivity.
Qed.

Lemma splice_at_agents (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (ba : nat) :
  nt_agents (splice_at A Ar N a1 a2 r ba)
  = map (fun p => (splice_map A N ba (fst p), snd p)) (splice_agents A N a1 a2 r).
Proof. unfold splice_at, rename_net, raw_splice. reflexivity. Qed.

Lemma splice_at_links (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (ba : nat) :
  nt_links (splice_at A Ar N a1 a2 r ba)
  = map (rename_link (splice_map A N ba)) (splice_links A Ar N a1 a2 r).
Proof. unfold splice_at, rename_net, raw_splice. reflexivity. Qed.

(** Every agent id of [raw_splice] is either a survivor id of [N] or a
    freshened RHS id (carrying the originating RHS agent). *)
Lemma raw_splice_agent_id_cases (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (x : nat) (lx : A) :
  In (x, lx) (nt_agents (raw_splice A Ar N a1 a2 r)) ->
  In (x, lx) (nt_agents N) \/
  exists (a : nat) (la : A), x = fresh_id A N a /\ In (a, la) (nt_agents (ru_rhs r)).
Proof.
  intros H. unfold raw_splice, splice_agents in H. simpl in H.
  apply in_app_or in H. destruct H as [H|H].
  - apply filter_In in H. destruct H as [H _].
    left. exact H.
  - apply in_map_iff in H. destruct H as [[y ly] [Heq Hin]].
    simpl in Heq. injection Heq as Hx Hly.
    right. exists y, ly. split.
    + symmetry. exact Hx.
    + exact Hin.
Qed.

(** [splice_at] is isomorphic to [raw_splice], via [splice_map]. The
    hypothesis is range-disjointness (65-T7): no fresh target [ba + a] for
    an RHS agent [a] is a survivor id of [N]. The earlier
    [max_agent_id A N < ba] hypothesis is strictly stronger; the
    length-bounded form [x < length (nt_agents (ru_rhs r)) -> ~ has_agent
    A N (ba + x)] would not suffice, since a RHS agent id [a] need not be
    below the length of the RHS agent list. *)
Lemma splice_at_iso (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (ba : nat) :
  (forall (a : nat) (la : A), In (a, la) (nt_agents (ru_rhs r)) ->
     ~ has_agent A N (ba + a)) ->
  net_iso A Ar (raw_splice A Ar N a1 a2 r) (splice_at A Ar N a1 a2 r ba).
Proof.
  intros Hdisj.
  refine (mkNetIso (splice_map A N ba) _ _ _).
  - unfold splice_at, rename_net. reflexivity.
  - intros x y Hx Hy Hxy.
    assert (HxIn : exists lx, In (x, lx) (nt_agents (raw_splice A Ar N a1 a2 r))).
    { apply (proj1 (has_agent_In A (raw_splice A Ar N a1 a2 r) x)) in Hx.
      apply in_map_iff in Hx. destruct Hx as [[xp lx] [Heq Hin]]. simpl in Heq. subst xp. exists lx. exact Hin. }
    assert (HyIn : exists ly, In (y, ly) (nt_agents (raw_splice A Ar N a1 a2 r))).
    { apply (proj1 (has_agent_In A (raw_splice A Ar N a1 a2 r) y)) in Hy.
      apply in_map_iff in Hy. destruct Hy as [[yp ly] [Heq Hin]]. simpl in Heq. subst yp. exists ly. exact Hin. }
    destruct HxIn as [lx HxIn]. destruct HyIn as [ly HyIn].
    destruct (raw_splice_agent_id_cases A Ar N a1 a2 r x lx HxIn) as [HxN|[a [la [Hxa HaIn]]]].
    + destruct (raw_splice_agent_id_cases A Ar N a1 a2 r y ly HyIn) as [HyN|[b [lb [Hyb HbIn]]]].
      * assert (Hxle : (x <= max_agent_id A N)%nat).
        { apply (agent_id_le_max_agent_id A N x).
          apply (proj2 (has_agent_In A N x)). apply (in_map fst _ _ HxN). }
        assert (Hyle : (y <= max_agent_id A N)%nat).
        { apply (agent_id_le_max_agent_id A N y).
          apply (proj2 (has_agent_In A N y)). apply (in_map fst _ _ HyN). }
        rewrite (splice_map_le A N ba x Hxle), (splice_map_le A N ba y Hyle) in Hxy. exact Hxy.
      * assert (Hxle : (x <= max_agent_id A N)%nat).
        { apply (agent_id_le_max_agent_id A N x).
          apply (proj2 (has_agent_In A N x)). apply (in_map fst _ _ HxN). }
        rewrite (splice_map_le A N ba x Hxle) in Hxy.
        rewrite Hyb in Hxy. rewrite splice_map_fresh in Hxy.
        exfalso. apply (Hdisj b lb HbIn).
        rewrite <- Hxy.
        apply (proj2 (has_agent_In A N x)). apply (in_map fst _ _ HxN).
    + destruct (raw_splice_agent_id_cases A Ar N a1 a2 r y ly HyIn) as [HyN|[b [lb [Hyb HbIn]]]].
      * assert (Hyle : (y <= max_agent_id A N)%nat).
        { apply (agent_id_le_max_agent_id A N y).
          apply (proj2 (has_agent_In A N y)). apply (in_map fst _ _ HyN). }
        rewrite Hxa in Hxy. rewrite splice_map_fresh in Hxy.
        rewrite (splice_map_le A N ba y Hyle) in Hxy.
        exfalso. apply (Hdisj a la HaIn).
        rewrite Hxy.
        apply (proj2 (has_agent_In A N y)). apply (in_map fst _ _ HyN).
      * rewrite Hxa, Hyb in Hxy. rewrite !splice_map_fresh in Hxy.
        rewrite Hxa, Hyb. unfold fresh_id. lia.
  - unfold splice_at, rename_net. reflexivity.
Qed.
