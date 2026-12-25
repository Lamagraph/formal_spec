# Crossing correspondence for `sc_wl_block` — analysis

Date: 2026-12-18. Scope: `src/INet/Rewrite.v`, `Section Commutation` (9952–20718).
Target: `sc_wl_block` (20659): `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)`.
Method: read-only analysis of the definitions and existing lemmas; no proofs attempted.

## VERIFICATION (2026-12-18, independent `Compute` probe)

The counterexample was independently reproduced via a self-contained `rocq compile`
probe (`/tmp/opencode/_verify_counterexample.v`, label type `nat`, agents
a=1,b=2,c=3,d=4,t=5, ra=6, rc=7). Results:

```
length wl1  = 1      (r1 wire in N)
length wl2  = 1      (r2 wire in N)
length wl1p = 0      (r1 wire in sc_N2 — NOT materialized)
length wl2p = 1      (r2 wire in sc_N1 — materialized as (5,1)—(12,1))
wl1p = nil
length wl1p = length wl2p  →  0 = 1  (false)
```

CONFIRMED: `sc_wl_block` is false as stated. The wire materialization is not
order-independent. (Probe note: `rocq compile` 9.3 rejects list literals after
`:=` with `[reduce] expected`; use `::`/`nil` + `Open Scope list_scope`.)

## HEADLINE FINDING (blocking)

**`sc_wl_block` is FALSE in a corner case reachable under the section's
hypotheses.** The refined strategy (A)+(B) cannot prove it, because the failure
is not in the renaming correspondence but in the *materialization itself*: in
the corner case a crossing component contributes a link to `wl2p` (sc_N12 side)
but **no** link to `wl1p` (sc_N21 side) — the r1 wire chain in `sc_N2` dies at
an r1 *hand-off*-bound port (`resolve_wire_endpoint` returns `None` there, since
`wire_partner_of` is `None` for hand-off connections).

### Concrete counterexample (all section hypotheses satisfied)

Agents/arities: `a` (3), `b` (1), `c` (2), `d` (1), `t` (1).
Links of `N`: `(a,0)—(b,0)`, `(c,0)—(d,0)`, `(c,1)—(a,1)`, `(c,2)—(a,2)`, `(a,3)—(t,1)`.
- `r1`: `ru_conn r1 = [(EpBound 0, EpAgent (ra,1)), (EpBound 1, EpBound 2), (EpBound 3, EpAgent (ra,2))]`
  — `(a,1)` hand-off, `(a,2)~(a,3)` wire `w1`, `(b,1)` hand-off. RHS: agent `ra`, free ports `(ra,1),(ra,2)`, no links.
- `r2`: `ru_conn r2 = [(EpBound 0, EpBound 1), (EpBound 2, EpAgent (rc,1))]`
  — `(c,1)~(c,2)` wire `w2`, `(d,1)` hand-off. RHS: agent `rc`, free port `(rc,1)`, no links.

Check: `Hwf` (port-injective, in-range, canonical), `Hap_ab`/`Hap_cd`, `Hdisj`,
`Hr1`/`Hr2`, `Hc1`/`Hc2` (boundary/agent coverage, irreflexive), `Hol1..4` all hold.

Direct evaluation of the definitions:
- `wl1 = [mk_link (t,1) (c,2)]` (`w1`: `(a,2)` resolves to `(c,2)`, `(a,3)` to `(t,1)`).
  `(c,2)` is r2-wire-bound ⇒ `P2` fails ⇒ **`cwl1s = []`**.
- `wl2 = [mk_link (a,1) (a,2)]` (`w2`: `(c,1)` resolves to `(a,1)`, `(c,2)` to `(a,2)`).
  `(a,2)` is r1-wire-bound ⇒ `P1` fails ⇒ **`cwl2s = []`**.
- `sc_N1`: link `(c,1)—(a,1)` kept and rewired (`(a,1)` hand-off ⇒ freshened rel. `N`);
  `w1` materialized as `mk_link (t,1) (c,2)`. Hence
  `wl2p = wire_links sc_N1 c d r2 = [mk_link (fresh_id A N 0, 1) (t,1)]`
  (r2 resolution in `sc_N1`: `(c,1)` → `(fresh_id A N 0, 1)`, `(c,2)` → `(t,1)`).
- `sc_N2`: `w2` materialized as `mk_link (a,1) (a,2)`. Hence the r1 resolution in
  `sc_N2` from `(a,2)`: far endpoint `(a,1)`; `(a,1)` is r1-bound (hand-off) ⇒
  `wire_partner_of = None` ⇒ **`None`** ⇒ `w1` not materialized ⇒ **`wl1p = []`**.

Therefore `map canon_rename (cwl1s ++ wl2p) = [mk_link (fresh_id A sc_N2 0, 1) (t,1)]`
(by `cm_fresh1`, 12904) while `cwl2s ++ wl1p = []`. `Permutation [x] []` is false.
The length equation of analysis-2 (`length cwl1s + length wl2p = length cwl2s + length wl1p`)
fails: `1 ≠ 0`.

### Why the earlier analyses missed it

- analysis-2 (c)3 traced the hand-off case where a wire link's **N-endpoint** is a
  hand-off port of the *other* rule (works: `bridge_ep`/`cm_fresh2p`). The failing
  case is different: a **crossing** wire whose *jumped* terminal (the other side of
  the other rule's wire, r2-resolved in `N`) is a hand-off port of the **same** rule
  that must materialize it in the second order.
- analysis-4 Risk 5 flagged the `comb_resolve` vs `resolve_wire_endpoint` termination
  discrepancy but only as a hazard for the `cwl_comb` intermediate; the probe
  (`probe-wire-bridge.md`) confirmed the probe config (r2 wire-bound port linked to
  an r1 hand-off port, **no r1 wire**) — where `sc_wl_block` does hold. Adding the
  r1 wire `w1` whose boundary port `(a,2)` is linked (via the materialized r2 wire)
  to the r1 hand-off port `(a,1)` is the minimal extension that breaks it.

### Consequence / required decision

Before investing in the hard lemmas below, the project must choose:
1. **Model fix**: make `resolve_wire_endpoint` follow hand-offs (terminate at the
   freshened port `freshen_pr A N pr` instead of `None` when the far endpoint is a
   hand-off-bound port). Then `wl1p` gains `mk_link (fresh_id A sc_N2 0, 1) (t,1)`
   and `sc_wl_block` holds (the crossing equality becomes
   `canon_rename (mk_link (rw1e u) (rw1e v)) = mk_link (rw1'e u) (rw1'e v)`,
   endpoint-bridged by the r1 mirror of `bridge_ep`). Caveat: this changes
   `raw_splice` semantics (a wire whose far endpoint is a same-rule hand-off port is
   currently dangling; it would materialize to the fresh port — check `raw_splice_wf`
   and the single-splice theorems; a link incident to *both* a wire-bound and a
   hand-off port of the rule is currently dropped with the hand-off redirection lost,
   which is the operational inconsistency at the root).
2. **Side condition** on the commutation theorem excluding live crossing components
   with a hand-off terminal (e.g. `∀ f, is_wire_bound_pos c d r2 f →
   negb (is_handoff-bound-of-r1 (r2_jump f))` + mirror). This weakens
   `step_commuting`/confluence to the restricted class.

Under either option the lemma set in §5 is what remains.

## Q1. "Crossing" vs "non-crossing" — precise definition

For `l = mk_link qi qj ∈ wl1` (materialized by r1 wire connection `cc`, boundary
ports `bi, bj`; `qi = resolve_wire_endpoint N a b r1 sc_bb1 bi`, `qj` likewise):

- **Crossing (w.r.t. r2)** ⟺ the r1 resolution chain in `N` from `bi` or `bj`
  passes through an r2-wire-bound port. Under `Hdisj` + `Hwf` this is equivalent
  to: **`qi` or `qj` is an r2-wire-bound port**, i.e.
  `link_incident_wire_bound A Ar c d r2 l = true`.
  - (⟹) a chain port that is r2-bound is not r1-bound (`a/b ≠ c/d`), so the chain
    terminates there: the terminal itself is the r2-wire-bound port.
  - (⟸) if the terminal `qi` is r2-wire-bound, the chain terminates at it.
  - Intermediate chain ports are r1-bound (a/b), hence never r2-bound.
- The `is_main_main_link c d l` clause of `P2` is **vacuous on `wl1`**: an element
  of `wl1` can never be the c-d main–main link. Proof sketch: main ports `(c,0)`,
  `(d,0)` are each linked only to each other (`Hap_cd` + `link_unique`); a wire-link
  endpoint is a far endpoint of a chain port; for `l = (c,0)—(d,0)` the chain would
  have to pass through `(d,0)` as an r1-bound intermediate, contradicting the
  bound-port convention (port 0 is not a bound port) and `Hdisj`.
- **Conclusion: `filter P2 wl1` is exactly the non-crossing r1 wire links** (and
  `filter P1 wl2` exactly the non-crossing r2 wire links, by the mirror argument).

## Q2. Non-crossing r1 case — statement and proof obligations

**Statement (correct):** for `l = mk_link qi qj ∈ wl1` with `P2 l = true`
(materialized by connection `cc`),
`wire_link A Ar sc_N2 a b r1 cc = Some (mk_link (rw2'e qi) (rw2'e qj)) = Some (crw2' l)`.

Proof obligations (per endpoint `bi`, terminal `qi`):
1. **Chain tracking** (core): `resolve_wire_endpoint sc_N2 a b r1 sc_bb1 bi =
   Some (rw2'e qi)`. Induction on the N-chain `bi = x_0 → x_1 → … → x_k = qi`
   (`x_1..x_{k-1}` r1-wire-bound, `qi` not r1-bound):
   - Step (`m < k`): `x_m` is r1-bound, hence outside `c/d` (`Hdisj`); by
     `sc_far_endpoint` (14856), `far_endpoint sc_N2 x_m = rw2'e (far_endpoint N x_m)`
     because `far_endpoint N x_m = x_{m+1}` is not r2-wire-bound (either
     r1-bound ⇒ not r2-bound by `Hdisj`, or `m+1 = k` ⇒ `P2`). Since `rw2'e` fixes
     r1-bound (a/b) ports, the sc_N2 chain visits exactly `x_1..x_{k-1}`.
   - Terminal: `far_endpoint sc_N2 x_{k-1} = rw2'e qi`, and `rw2'e qi` is not
     r1-bound (`qi` external ⇒ fixed; `qi` r2-hand-off ⇒ fresh id > `sc_M`) ⇒ the
     sc_N2 chain terminates at `rw2'e qi` after `k ≤ sc_bb1` steps.
   - Alternative route: existing `sc_wl_char` (18759) gives `t = rw2'e t'` with
     `t' = comb_resolve (n + sc_bb2) bi`; plus a small new lemma
     `comb_resolve_sim_r1` (mirror of `comb_resolve_sim_r2`, 16143): a non-crossing
     r1 chain is followed identically by `comb_resolve`, so `t' = qi`.
2. **Assembly**: both endpoints ⇒ `wire_link sc_N2 a b r1 cc = Some (mk_link (rw2'e qi) (rw2'e qj))`
   (unfold `wire_link`, 249; `mk_link` canonical).
3. **Bridge to the LHS**: `canon_rename (crw2 l) = crw2' l` — **`wl_bridge_r1`
   (20640, already proved)**. Its premises hold for `l ∈ wl1`: endpoints are link
   ends of `N` (`resolve_wire_endpoint_Some_in_N`, 3638 / `wl1_ends_in_N`, 14257)
   and outside `a/b` (`resolve_wire_endpoint_Some_not_bound`, 3610 + `wf_links`
   in-range ⇒ an a/b endpoint would be r1-bound).
4. **Multiset bookkeeping**: `crw2'` is injective on the relevant links (rewire maps
   injective; `mk_link` injective on unordered pairs), so `map crw2' (filter P2 wl1)`
   dedups consistently with the non-crossing part of `wl1p`; the non-crossing and
   crossing parts of `wl1p` are disjoint (a non-crossing link's terminal is not
   r2-wire-bound, a crossing component's link is incident to the component's leaves;
   equality would force a chain port to be both r1-bound and r2-bound, contradicting
   `Hdisj` + `link_unique`). Needs `remove_dup_links_map_perm` (exists only as
   `Local` in `RawSpliceIso`, 22624 — re-prove or relocate).

So (A) is provable from `sc_far_endpoint` (or `sc_wl_char`) + `wire_link_Some_char`
(3937) + `wl_bridge_r1` + `Hdisj`/`Hwf` + the non-crossing premise. **Yes, correct
and provable** — but `sc_far_endpoint` + `wire_link_Some_char` alone are not enough;
the chain-tracking induction (obligation 1) is the new content.

## Q3. Crossing case — the exact correspondence

**Granularity: 1-to-1 on crossing *components*, not on connections and not on
resolved terminals.** A crossing component = a maximal alternating chain of r1/r2
wire connections joined by a/b—c/d links of `N` (the component graph has wire
connections as nodes and a/b—c/d links as edges; adjacent nodes always have
different rules; under `Hwf` each boundary port has degree 1, so components are
paths or cycles). Cycles contribute nothing to either side (both orders drop them:
the single-rule links fail `P1`/`P2`, and the materialization loops past the step
bound). A **live** path component (all single-rule chains in `N` terminate at
non-bound ports) contributes:
- exactly **one** link to `wl2p` (after `remove_dup_links`: every r2 connection in
  the component, resolved in `sc_N1`, jumps over the materialized r1 wires and
  terminates at the component's two leaves ⇒ all give the same link), and
- exactly **one** link to `wl1p` (mirror: every r1 connection, resolved in `sc_N2`,
  jumps over the materialized r2 wires).

Let `u, v` be the component's leaves (combined-resolution terminals in `N`; each is
an external port of `N`, or a hand-off port of the rule *other* than the adjacent
wire — a leaf that is a hand-off port of the adjacent wire's own rule makes the
component dead, contributing to neither side).

- **wl2p element** (exists ⟺ `u, v` are not r2-hand-off ports):
  `mk_link (rw1e u) (rw1e v)` — the r2 resolution in `sc_N1` terminates at `rw1e`
  of each leaf (r1 hand-off leaves are freshened rel. `N` by the r1 splice;
  external leaves fixed).
- **wl1p element** (exists ⟺ `u, v` are not r1-hand-off ports):
  `mk_link (rw2'e u) (rw2'e v)` — mirror.
- **The exact equality to prove** (sc_N12 side under `canon_rename`):
  `canon_rename (mk_link (rw1e u) (rw1e v)) = mk_link (rw2'e u) (rw2'e v)`.

**Crucial observation:** both elements exist **iff** `u, v` are external ports of
`N`; in that case both sides equal `mk_link u v` and `canon_rename` fixes it
(`cm_fixes_agent`, 20441) — the crossing equality is *trivial*. The non-trivial
freshening cases (`u` an r1 hand-off port ⇒ only the wl2p element exists; `u` an
r2 hand-off port ⇒ only the wl1p element exists) are **exactly the mismatches that
make `sc_wl_block` false** (headline finding). There is no renaming that repairs a
missing element.

## Q4. Minimal set of new lemmas (assuming the corner case is excluded/fixed)

Existing and reused: `sc_far_endpoint` (14856), `sc_far_endpoint_sym` (19513),
`sc_wl_char` (18759), `comb_resolve_sim_r2` (16143), `bridge_ep` (20459),
`wl_bridge_r1` (20640), `cm_fresh1` (12904), `cm_fresh2p` (12962),
`cm_fixes_agent` (20441), `cm_fixes_cd` (20417), `wire_link_Some_char` (3937),
`resolve_wire_endpoint_Some_not_bound/_in_N` (3610/3638), `wl1_ends_in_N`/
`wl2_ends_in_N` (14257/14217), `r1_jump_Some_char`/`r2_jump_Some_char`
(15810/15796), `In_remove_dup_links`/`In_In_remove_dup_links` (281/3364),
`sc_links_N1/N2/N12/N21` (12779/12792/12809/12855), `perm_interleave` (20668).

New lemmas (names are proposals):

1. `bridge_ep_r1` (easy). Mirror of `bridge_ep`:
   `forall e, has_agent A N (fst e) -> fst e <> c -> fst e <> d ->
    is_wire_bound_pos A Ar a b r1 e = false ->
    (comm_map sc_M sc_M1 sc_M2 (fst (rw1e e)), snd (rw1e e)) = rw1'e e.`
   Cases: a/b hand-off ⇒ `cm_fresh1`; a/b in-range non-wire ⇒ hand-off (by
   `conn_valid`); external ⇒ `cm_fixes_agent`; c/d ⇒ `cm_fixes_cd`.
   **FLAG:** the premise must exclude r1-*wire*-bound a/b ports — `comm_map` does
   NOT fix `a`/`b` in general (if `a = sc_M` and r1's RHS is agentless, `sc_M1 < a`
   and `comm_map a = shift sc_M2 sc_M a ≠ a`). Unreachable for wire-link endpoints
   (`wf_links` in-range + `conn_valid`), but the statement must carry the premise.

2. `wl_bridge_r2` (easy). Mirror of `wl_bridge_r1`:
   `forall l, (endpoints of l are ports of N, outside c/d, not r1-wire-bound) ->
    canon_rename (crw1 l) = crw1' l.`
   Proof: `canon_rename_mk_link` + `bridge_ep_r1` per endpoint (cf. 20644–20657).

3. `sc_resolve_noncross_r1` (medium). Per-endpoint chain tracking, sc_N2 side:
   `forall p qi, has_agent A N (fst p) -> fst p <> c -> fst p <> d ->
    resolve_wire_endpoint A Ar N a b r1 sc_bb1 p = Some qi ->
    (no far endpoint on the N-chain from p is r2-wire-bound) ->
    resolve_wire_endpoint A Ar sc_N2 a b r1 sc_bb1 p = Some (rw2'e qi).`
   Induction on the chain using `sc_far_endpoint`. (Alternative: prove
   `comb_resolve_sim_r1` (easy, mirror of 16143) and derive from `sc_wl_char`.)

4. `sc_resolve_noncross_r2` (medium). Mirror, sc_N1 side, using
   `sc_far_endpoint_sym`:
   `… resolve_wire_endpoint A Ar sc_N1 c d r2 sc_bb2 p = Some (rw1e qi) …`
   (no far endpoint on the N-chain r1-wire-bound).

5. `sc_wl_char_sym` (HARD, ~800 lines; critical path). Mirror of `sc_wl_char`:
   `forall n p t, has_agent A N (fst p) -> fst p <> a -> fst p <> b ->
    resolve_wire_endpoint A Ar sc_N1 c d r2 n p = Some t ->
    exists t', comb_resolve (n + sc_bb1) p = Some t' /\ t = rw1e t'.`
   A version existed and was removed as dead code (proof-plan comment, 20607);
   restore/adapt it. Needed for the crossing part of (B) (r2 resolution in `sc_N1`
   jumping over materialized r1 wires). Budget note: `n + sc_bb1` (analysis-4 Risk 4).

6. `wl1p_cc_char` / `wl2p_cc_char` (medium). Per-connection materialization
   characterizations: for each r1 connection `cc`,
   `wire_link sc_N2 a b r1 cc = Some (crw2' l)` if `cc` non-crossing (`l` its N
   link); `= Some (mk_link u v)` if `cc` in a live crossing component with external
   leaves `u, v`; `= None` if dangling (incl. the hand-off-terminal corner case).
   r2 mirror for `wl2p` (uses `sc_wl_char_sym` for the crossing case).

7. Component/leaf lemmas (medium; partly existing):
   - "combined resolution in `N` from a boundary port of a live crossing component
     terminates at the component's leaf" (build on `comb_resolve_sim_r2` 16143,
     `comb_resolve_ext` 16186, `comb_resolve_r2chain_step` 16271);
   - "leaves of a live crossing component are external ports or hand-off ports of
     the other rule" (the same-rule-hand-off case kills the component);
   - "all r1 (resp. r2) connections of a live crossing component materialize the
     same `wl1p` (resp. `wl2p`) link" (dedup consistency; the 5-wire example in the
     analysis confirms one copy per component after `remove_dup_links`).

8. Partition/disjointness (easy–medium): the non-crossing and crossing parts of
   `wl1p` are disjoint and `wl1p` is their concatenation up to `Permutation`
   (argument in §Q2.4); mirror for the `wl2p`/`cwl2s` split used in (B).

9. `remove_dup_links_map_perm` (easy; exists at 22624 as `Local` in
   `RawSpliceIso` — re-prove in `Commutation` or relocate to a shared spot).

Assembly:
- (A) `Permutation (map canon_rename cwl1s) (non-crossing part of wl1p)` from
  3 + 6a + `wl_bridge_r1` + 8 + 9.
- (B) `Permutation (map canon_rename wl2p) (cwl2s ++ crossing part of wl1p)` from
  4 + 5 + 1 + 2 + 6b + 7 + 8 + 9.
- `sc_wl_block` by `Permutation_app`/`Permutation_app_comm` + 8.

## Flags / risks

1. **`sc_wl_block` is false as stated** (headline). No lemma set proves it without
   a model fix or a side condition. This supersedes analysis-2's "CORRECT (high
   confidence)" verdict, whose counterexample hunt did not cover crossing
   components with hand-off terminals.
2. `bridge_ep_r1` needs the not-r1-wire-bound premise (§Q4.1); do not state it
   without it.
3. `sc_wl_char_sym` is the cost center (~`sc_wl_char` size); everything else is
   small. If the model-fix option is chosen, `sc_wl_char_sym`'s crossing case
   changes (hand-off terminals become fresh-port terminals) — re-derive, don't
   blindly restore.
4. The `is_main_main_link` clauses in `P1`/`P2` are vacuous on `wl1`/`wl2`
   (§Q1) — worth a one-line lemma to simplify downstream case splits.
5. Multiplicity: all four blocks are `NoDup` (blocks of well-formed nets,
   `sc_links_N12`/`sc_links_N21`), so `Permutation` reduces to set equality —
   use `In_In_remove_dup_links` + `In_remove_dup_links` + length, as analysis-2
   outlined.
