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
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.INet.Freshen.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Boundary.
Require Import LamaGraph.INet.WireResolve.
Require Import LamaGraph.INet.Rewire.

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
(** ** The bases-based splice (65-T9) *)

(** [rhs_pos A agents x] is the position of the agent with id [x] in
    [agents] (the [i]-th entry, 0-based), or [None] when no entry has id
    [x]. The [splice_map] below uses it to send the freshened id of the
    [i]-th RHS agent to the [i]-th granted base. *)
Fixpoint rhs_pos (A : Type) (agents : list (nat * A)) (x : nat) : option nat :=
  match agents with
  | nil => None
  | (y, _) :: rest =>
      if Nat.eqb y x then Some 0
      else match rhs_pos A rest x with
           | None => None
           | Some i => Some (S i)
           end
  end.

Lemma rhs_pos_nth_error (A : Type) (agents : list (nat * A)) (i : nat)
    (x : nat) (la : A) :
  NoDup (map fst agents) ->
  nth_error agents i = Some (x, la) -> rhs_pos A agents x = Some i.
Proof.
  revert i. induction agents as [| [y ly] rest IH]; intros i Hnd Hnth.
  - destruct i; discriminate Hnth.
  - destruct i as [| i'].
    + simpl in Hnth. injection Hnth as Hx Hly. subst x. simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl in Hnth. assert (Hyx : y <> x).
      { intro Hy. subst y.
        destruct (proj1 (NoDup_cons_iff _ _) Hnd) as [Hnotin _].
        apply Hnotin. apply (in_map fst _ (x, la)).
        apply (nth_error_In _ _ Hnth). }
      simpl. rewrite (proj2 (Nat.eqb_neq _ _) Hyx). simpl.
      assert (Hpos : rhs_pos A rest x = Some i').
      { apply (IH i').
        - destruct (proj1 (NoDup_cons_iff _ _) Hnd) as [_ Hndrest]. exact Hndrest.
        - exact Hnth. }
      rewrite Hpos. reflexivity.
Qed.

Lemma rhs_pos_Some (A : Type) (agents : list (nat * A)) (x : nat) (i : nat) :
  rhs_pos A agents x = Some i ->
  exists la, nth_error agents i = Some (x, la).
Proof.
  revert i. induction agents as [| [y ly] rest IH]; intros i Hpos.
  - discriminate Hpos.
  - destruct i as [| i'].
    + simpl in Hpos. destruct (Nat.eqb y x) eqn:Heq.
      * exists ly. simpl. apply Nat.eqb_eq in Heq. subst y. reflexivity.
      * destruct (rhs_pos A rest x); discriminate.
    + simpl in Hpos. destruct (Nat.eqb y x) eqn:Heq.
      * discriminate Hpos.
      * remember (rhs_pos A rest x) as rp eqn:Hrest.
        -- destruct rp as [j|].
           ++ injection Hpos as Hji. subst j.
              destruct (IH i' eq_refl) as [la Hnth].
              exists la. simpl. exact Hnth.
           ++ discriminate Hpos.
Qed.

Lemma rhs_pos_In (A : Type) (agents : list (nat * A)) (x : nat) (la : A) :
  In (x, la) agents ->
  exists i, nth_error agents i = Some (x, la).
Proof.
  induction agents as [| [y ly] rest IH]; intros Hin.
  - destruct Hin.
  - destruct Hin as [Heq|Hin].
    + injection Heq as Hx Hly. subst x. subst la.
      exists 0. simpl. reflexivity.
    + destruct (IH Hin) as [i Hnth].
      exists (S i). simpl. exact Hnth.
Qed.

(** [splice_map A N r bases x] is the renaming from [raw_splice] ids to
    bases-based ids: ids at or below [max_agent_id A N] (the survivors) are
    kept, and freshened RHS ids ([fresh_id A N a = max_agent_id A N + 1 + a])
    are sent to the granted base at the position of [a] in
    [nt_agents (ru_rhs r)] (fallback: identity, only reachable when [a] is
    not an RHS agent id or [bases] is too short). *)
Definition splice_map (A : Type) (N : Net A) (r : Rule A) (bases : list nat)
    (x : nat) : nat :=
  (if Nat.ltb (max_agent_id A N) x
   then match rhs_pos A (nt_agents (ru_rhs r)) (x - S (max_agent_id A N)) with
        | Some i => match nth_error bases i with
                    | Some b => b
                    | None => x
                    end
        | None => x
        end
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

(** [splice_at A Ar N a1 a2 r bases] is the bases-based splice: [raw_splice]
    renamed by [splice_map A N r bases], so the [i]-th RHS agent sits at
    [bases[i]], while survivors keep their ids. Defining it as the renaming
    of [raw_splice] (rather than by re-freshening each construction site)
    makes [splice_at_iso] unconditional in the link endpoints: a freshened
    id and a dangling original id above [max_agent_id] are
    indistinguishable by value alone. On well-formed nets the two
    descriptions coincide, since every non-freshened endpoint is an agent
    id, hence at most [max_agent_id A N]. *)
Definition splice_at (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
    (r : Rule A) (bases : list nat) : Net A :=
  rename_net A (splice_map A N r bases) (raw_splice A Ar N a1 a2 r).

Lemma splice_map_fresh (A : Type) (N : Net A) (r : Rule A) (bases : list nat)
    (a : nat) (la : A) (i : nat) (b : nat) :
  NoDup (map fst (nt_agents (ru_rhs r))) ->
  nth_error (nt_agents (ru_rhs r)) i = Some (a, la) ->
  nth_error bases i = Some b ->
  splice_map A N r bases (fresh_id A N a) = b.
Proof.
  intros Hnd Hnth Hb. unfold splice_map, fresh_id.
  assert (Hlt : (max_agent_id A N < max_agent_id A N + 1 + a)%nat) by lia.
  rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
  assert (Hpos : rhs_pos A (nt_agents (ru_rhs r)) a = Some i).
  { apply (rhs_pos_nth_error A (nt_agents (ru_rhs r)) i a la Hnd). exact Hnth. }
  assert (Hsub : (max_agent_id A N + 1 + a - S (max_agent_id A N) = a)%nat) by lia.
  rewrite Hsub, Hpos, Hb. reflexivity.
Qed.

Lemma splice_map_le (A : Type) (N : Net A) (r : Rule A) (bases : list nat) (x : nat) :
  (x <= max_agent_id A N)%nat -> splice_map A N r bases x = x.
Proof.
  intros Hx. unfold splice_map.
  rewrite (proj2 (Nat.ltb_ge _ _) Hx). reflexivity.
Qed.

Lemma splice_map_fresh_cases (A : Type) (N : Net A) (r : Rule A)
    (bases : list nat) (a : nat) :
  splice_map A N r bases (fresh_id A N a) = fresh_id A N a \/
  exists (i : nat) (b : nat) (la : A),
    nth_error (nt_agents (ru_rhs r)) i = Some (a, la) /\
    nth_error bases i = Some b /\
    splice_map A N r bases (fresh_id A N a) = b.
Proof.
  unfold splice_map, fresh_id.
  assert (Hlt : (max_agent_id A N < max_agent_id A N + 1 + a)%nat) by lia.
  rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
  assert (Hsub : (max_agent_id A N + 1 + a - S (max_agent_id A N) = a)%nat) by lia.
  rewrite Hsub.
  destruct (rhs_pos A (nt_agents (ru_rhs r)) a) as [i|] eqn:Hrp.
  - destruct (nth_error bases i) as [b|] eqn:Hnb.
    + right. destruct (rhs_pos_Some A (nt_agents (ru_rhs r)) a i Hrp) as [la Hnth].
      exists i, b, la. split; [exact Hnth|]. split; [exact Hnb|reflexivity].
    + left. reflexivity.
  - left. reflexivity.
Qed.

Lemma rename_pr_fresh (A : Type) (N : Net A) (r : Rule A) (bases : list nat)
    (pr : port_ref) (i : nat) (b : nat) (la : A) :
  NoDup (map fst (nt_agents (ru_rhs r))) ->
  nth_error (nt_agents (ru_rhs r)) i = Some (fst pr, la) ->
  nth_error bases i = Some b ->
  rename_pr (splice_map A N r bases) (freshen_pr A N pr) = (b, snd pr)%nat.
Proof.
  intros Hnd Hnth Hb. unfold rename_pr, freshen_pr. simpl.
  rewrite (splice_map_fresh A N r bases (fst pr) la i b Hnd Hnth Hb). reflexivity.
Qed.

Lemma splice_at_agents (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
    (r : Rule A) (bases : list nat) :
  nt_agents (splice_at A Ar N a1 a2 r bases)
  = map (fun p => (splice_map A N r bases (fst p), snd p)) (splice_agents A N a1 a2 r).
Proof. unfold splice_at, rename_net, raw_splice. reflexivity. Qed.

Lemma splice_at_links (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
    (r : Rule A) (bases : list nat) :
  nt_links (splice_at A Ar N a1 a2 r bases)
  = map (rename_link (splice_map A N r bases)) (splice_links A Ar N a1 a2 r).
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


Lemma nth_error_lt (A : Type) (l : list A) (i : nat) (x : A) :
  nth_error l i = Some x -> (i < length l)%nat.
Proof. intros H. apply (proj1 (nth_error_Some l i)). rewrite H. discriminate. Qed.

Lemma nth_error_some_of_lt (A : Type) (l : list A) (i : nat) :
  (i < length l)%nat -> exists x, nth_error l i = Some x.
Proof.
  intros H. destruct (nth_error l i) as [x|] eqn:E.
  - exists x. reflexivity.
  - exfalso. apply (proj2 (nth_error_Some l i)) in H. rewrite E in H.
    apply H. reflexivity.
Qed.

Lemma NoDup_nth_error_some (A : Type) (l : list A) :
  NoDup l -> forall (i j : nat) (x : A),
    nth_error l i = Some x -> nth_error l j = Some x -> i = j.
Proof.
  intros Hnd i j x Hi Hj.
  apply (proj1 (NoDup_nth_error l) Hnd).
  - apply (nth_error_lt _ _ _ _ Hi).
  - rewrite Hi, Hj. reflexivity.
Qed.

(** [splice_at] is isomorphic to [raw_splice], via [splice_map]. The
    hypotheses are: the granted bases are distinct, none of them is a
    survivor id of [N], and there is one base per RHS agent. *)
Lemma splice_at_iso (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
    (r : Rule A) (bases : list nat) :
  NoDup bases ->
  (forall b, In b bases -> ~ has_agent A N b) ->
  length bases = length (nt_agents (ru_rhs r)) ->
  NoDup (map fst (nt_agents (ru_rhs r))) ->
  net_iso A Ar (raw_splice A Ar N a1 a2 r) (splice_at A Ar N a1 a2 r bases).
Proof.
  intros Hnd Hdisj Hlen Hndrhs.
  refine (mkNetIso (splice_map A N r bases) _ _ _).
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
        rewrite (splice_map_le A N r bases x Hxle), (splice_map_le A N r bases y Hyle) in Hxy. exact Hxy.
      * assert (Hxle : (x <= max_agent_id A N)%nat).
        { apply (agent_id_le_max_agent_id A N x).
          apply (proj2 (has_agent_In A N x)). apply (in_map fst _ _ HxN). }
        rewrite (splice_map_le A N r bases x Hxle) in Hxy.
        destruct (splice_map_fresh_cases A N r bases b) as [Hfb|[i [bb [lb' [Hnth [Hb Hmap]]]]]].
        -- rewrite Hyb, Hfb in Hxy. unfold fresh_id in Hxy. lia.
        -- rewrite Hyb, Hmap in Hxy.
           exfalso. apply (Hdisj bb).
           ++ apply (nth_error_In _ _ Hb).
           ++ rewrite <- Hxy.
             apply (proj2 (has_agent_In A N x)). apply (in_map fst _ _ HxN).
    + destruct (raw_splice_agent_id_cases A Ar N a1 a2 r y ly HyIn) as [HyN|[b [lb [Hyb HbIn]]]].
      * assert (Hyle : (y <= max_agent_id A N)%nat).
        { apply (agent_id_le_max_agent_id A N y).
          apply (proj2 (has_agent_In A N y)). apply (in_map fst _ _ HyN). }
        destruct (splice_map_fresh_cases A N r bases a) as [Hfa|[i [bb [la' [Hnth [Hb Hmap]]]]]].
        -- rewrite Hxa, Hfa in Hxy. unfold fresh_id in Hxy.
           rewrite (splice_map_le A N r bases y Hyle) in Hxy. lia.
        -- rewrite Hxa, Hmap in Hxy.
           rewrite (splice_map_le A N r bases y Hyle) in Hxy.
           exfalso. apply (Hdisj bb).
           ++ apply (nth_error_In _ _ Hb).
           ++ rewrite Hxy.
             apply (proj2 (has_agent_In A N y)). apply (in_map fst _ _ HyN).
      * destruct (splice_map_fresh_cases A N r bases a) as [Hfa|[i [bb [la' [Hnth [Hb Hmap]]]]]].
        -- rewrite Hxa, Hfa in Hxy. unfold fresh_id in Hxy.
           destruct (splice_map_fresh_cases A N r bases b) as [Hfb|[j [cc [lb' [Hnth2 [Hc Hmap2]]]]]].
           ++ rewrite Hyb, Hfb in Hxy. unfold fresh_id in Hxy.
              assert (a = b) by lia. subst b. rewrite Hxa, Hyb. reflexivity.
           ++ rewrite Hyb, Hmap2 in Hxy.
              (* x maps to its fresh id, y maps to base cc; equality forces
                 cc > max_agent_id, but cc is a base and x is a fresh id
                 (not a survivor) — no contradiction from Hdisj alone; use
                 the length hypothesis: a has a position i_a < length bases,
                 so its map is a base, contradicting the fallback case. *)
              destruct (rhs_pos_In A (nt_agents (ru_rhs r)) a la HaIn) as [ia HnthA].
              assert (Hia_lt : (ia < length bases)%nat).
              { rewrite Hlen. apply (nth_error_lt _ _ _ _ HnthA). }
              destruct (nth_error bases ia) as [ba_|] eqn:Hnthb.
              ** assert (HmapA : splice_map A N r bases (fresh_id A N a) = ba_).
                 { apply (splice_map_fresh A N r bases a la ia ba_); assumption. }
                 assert (Hba_cc : ba_ = cc).
                 { rewrite <- HmapA. rewrite Hfa. exact Hxy. }
                 rewrite Hba_cc in Hnthb.
                 assert (Hia_j : ia = j).
                 { apply (NoDup_nth_error_some _ _ Hnd ia j cc); assumption. }
                 subst j. rewrite HnthA in Hnth2. injection Hnth2 as Ha_eq _.
                 subst b. rewrite Hxa, Hyb. reflexivity.
              ** exfalso. destruct (nth_error_some_of_lt _ _ _ Hia_lt) as [bb2 Hbb2].
                 rewrite Hnthb in Hbb2. discriminate.
        -- destruct (splice_map_fresh_cases A N r bases b) as [Hfb|[j [cc [lb' [Hnth2 [Hc Hmap2]]]]]].
           ++ rewrite Hyb, Hfb in Hxy. unfold fresh_id in Hxy.
              destruct (rhs_pos_In A (nt_agents (ru_rhs r)) b lb HbIn) as [jb HnthB].
              assert (Hjb_lt : (jb < length bases)%nat).
              { rewrite Hlen. apply (nth_error_lt _ _ _ _ HnthB). }
              destruct (nth_error bases jb) as [bc_|] eqn:Hnthb.
              ** assert (HmapB : splice_map A N r bases (fresh_id A N b) = bc_).
                 { apply (splice_map_fresh A N r bases b lb jb bc_); assumption. }
                 assert (Hbc_bb : bc_ = bb).
                 { rewrite <- HmapB. rewrite Hfb. unfold fresh_id.
                   rewrite <- Hxy. rewrite Hxa. exact Hmap. }
                 rewrite Hbc_bb in Hnthb.
                 assert (Hjb_i : jb = i).
                 { apply (NoDup_nth_error_some _ _ Hnd jb i bb); assumption. }
                 subst jb. rewrite HnthB in Hnth. injection Hnth as Hb_eq _.
                 subst b. rewrite Hxa, Hyb. reflexivity.
              ** exfalso. destruct (nth_error_some_of_lt _ _ _ Hjb_lt) as [bb2 Hbb2].
                 rewrite Hnthb in Hbb2. discriminate.
           ++ rewrite Hxa, Hmap in Hxy. rewrite Hyb, Hmap2 in Hxy.
              rewrite <- Hxy in Hc.
              assert (Hij : i = j).
              { apply (NoDup_nth_error_some _ _ Hnd i j bb); assumption. }
              subst j. rewrite Hnth in Hnth2. injection Hnth2 as Ha_eq _. subst b.
              rewrite Hxa, Hyb. reflexivity.
  - unfold splice_at, rename_net. reflexivity.
Qed.
