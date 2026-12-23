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
Require Import Net.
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
