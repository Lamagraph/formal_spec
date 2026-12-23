# Proof Structure Analysis — S15: Discharge `sc_wl_block` (lens: Statement audit)

Repo: `/home/gsv/Projects/LamaGraph/formal_spec-innet69` · File: `src/INet/Commutation.v`
Build state at analysis time: `_build/default/src/INet/Commutation.vo` present (compiled). The
only `Admitted` in scope is the target lemma itself (line 11208).

> Note: a prior statement-audit of this *same* lemma exists at
> `tasks/proof_notes/59/S4/analysis-2.md` (issue #59, when the lemma lived in
> `Rewrite.v`). This report is a fresh, independent audit of the current placement
> (`Commutation.v:11206-11208`) and confirms the prior verdict; it also records that
> the in-source proof plan has since been **refined** to remove the one hazard the
> prior audit flagged (the `cwl_comb` intermediate).

## Statement

Exact Rocq signature to be proved (`src/INet/Commutation.v:11206-11208`):

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

Context: `Section Commutation` (line 62) — variables `A Ar N a b c d r1 r2`,
hypotheses `Hwf` (net well-formed), `Hap_ab`/`Hap_cd` (active pairs), `Hdisj`
(the four fired agents are pairwise distinct: `a<>c /\ a<>d /\ b<>c /\ b<>d`),
`Hr1 Hr2` (RHS well-formed), `Hc1 Hc2` (`conn_valid`), `Hol1..Hol4` (agent-label
pinning). Nets: `sc_N1 = splice r1@ab`, `sc_N2 = splice r2@cd`,
`sc_N12 = splice r2@cd over sc_N1` (r1-first), `sc_N21 = splice r1@ab over sc_N2`
(r2-first) (lines 101-104).

## Verdict

**CORRECT** (high confidence). The statement is well-typed, the permutation
direction is right, the filters are right, `canon_rename` is the right renaming,
there is no multiplicity trap, and it is exactly the wire-link block correspondence
the consumer `sc_ni_links` requires. No counterexample can be constructed.

### (1) Well-typed — PASS

Traced every component to its type:

- `port_ref := nat * nat` (`Net.v:37`); a link is `port_ref * port_ref`.
- `wire_links A Ar N a1 a2 r : list (port_ref * port_ref)` (`WireResolve.v:159`),
  so `wl1 wl2 wl1p wl2p : list (port_ref * port_ref)`.
- `crw2 l := mk_link (fst (rw2 l)) (snd (rw2 l))` and
  `crw1' l := mk_link (fst (rw1' l)) (snd (rw1' l))`
  (`Commutation.v:955-956`), so `cwl1s cwl2s : list (port_ref * port_ref)`.
- `canon_rename l := mk_link (fst (cm_pair_link l)) (snd (cm_pair_link l))`
  (`Commutation.v:883-884`), i.e. `port_ref * port_ref -> port_ref * port_ref`.
- `Permutation` is `Require Import Stdlib.Sorting.Permutation` (`Commutation.v:23`).

Hence `map canon_rename (cwl1s ++ wl2p) : list (port_ref * port_ref)` and
`cwl2s ++ wl1p : list (port_ref * port_ref)` — both arguments of `Permutation`
agree in type. **Well-typed.**

### (2) Permutation direction — CORRECT

`sc_links_N12` (`Commutation.v:2932`) and `sc_links_N21` (`:2978`) give the exact
block decompositions:

```
nt_links sc_N12 = map (crw2 ∘ rw1) Lk12 ++ cfl1 ++ cwl1s ++ cfl2p ++ wl2p
nt_links sc_N21 = map (crw1' ∘ rw2') Lk12 ++ cfl2 ++ cwl2s ++ cfl1p ++ wl1p
```

So the **wire-link block of `sc_N12` (r1-first) is `cwl1s ++ wl2p`** and the
**wire-link block of `sc_N21` (r2-first) is `cwl2s ++ wl1p`**. The consumer
`sc_ni_links` (`:11234`) proves
`Permutation (map canon_rename (nt_links sc_N12)) (nt_links sc_N21)` and isolates
the wire block at `:11246-11247`:

```coq
assert (Hwl : Permutation (map canon_rename cwl1s ++ map canon_rename wl2p) (cwl2s ++ wl1p)).
{ rewrite <- map_app. exact sc_wl_block. }
```

`map canon_rename (cwl1s ++ wl2p) = map canon_rename cwl1s ++ map canon_rename wl2p`
by `map_app`, so `sc_wl_block` instantiates `Hwl` exactly. **Left = r1-first
(`sc_N12`), right = r2-first (`sc_N21`) — direction is correct and matches the
usage.**

### (3) Filters — CORRECT

`splice_links` (`RawSplice.v:54`) drops exactly the links that are the fired
main–main link or incident to a wire-boundary port, then appends the fresh links
and `wire_links`. The surviving wire links of the *second* splice are therefore the
first splice's wire links filtered by the *second* splice's drop predicate:

- `cwl1s = map crw2 (filter (¬mm_cd ∧ ¬wb_cd) wl1)` (`:961-964`): the **r1** wire
  links (`wl1`, materialized in `sc_N1`) that survive the **c-d** splice (the second
  splice in `sc_N12`), rewired by `rw2` (rewire relative to `sc_N1`). Correct.
- `cwl2s = map crw1' (filter (¬mm_ab ∧ ¬wb_ab) wl2)` (`:965-968`): symmetric — the
  **r2** wire links surviving the **a-b** splice (the second splice in `sc_N21`),
  rewired by `rw1'`. Correct.

`link_incident_wire_bound` and `is_main_main_link` are purely syntactic endpoint
tests (no net argument — `Rewire.v:37`, `Boundary.v:175`), so testing them on the
`N`-coordinate wire links is exactly the right "will the second splice drop this?"
test. The rewire base is also right: `wl1` appears *verbatim* in `nt_links sc_N1`
(the `++ wire_links` tail of `splice_links` is not rewired), so rewiring it by
`rw2 = rewire_link … sc_N1 c d r2` treats it as a genuine `sc_N1` link. **Filters
and rewire bases are consistent with the encoding.**

### (4) `canon_rename` is the right renaming — CORRECT

`canon_rename = mk_link ∘ (comm_map on both endpoints)` (`:877-884`), where
`comm_map sc_M sc_M1 sc_M2` (`Shift.v:52`) is the agent map of the
`sc_N12 ≅ sc_N21` isomorphism: identity on the common block, shift on the r1-fresh
block, shift on the r2-fresh block. This is the *same* renaming applied to every
link block in `sc_ni_links` (kept via `canon_kept`, fresh via `canon_cfl1`/
`canon_cfl2p`, wire via `sc_wl_block`), so it is uniformly the `ni_links` renaming.
The endpoint-level commutation `canon_rename ∘ rw2 = rw2'` (for endpoints outside
`a b`) is **already proved** by `bridge_ep` (`:11033`), and the r1-side mirror
infrastructure (`sc_far_endpoint_sym`, `:10081`) is present. Orientation is safe:
both sides are canonical (`mk_link`) links — `cwl1s`/`cwl2s` via `crw2`/`crw1'`,
`wl1p`/`wl2p` via `wire_link_canonical` (`WireResolve.v:170`) — and `canon_rename`
re-canonicalizes. **`canon_rename` is the correct renaming.**

### (5) Multiplicity — no trap

- `wire_links` dedups via `remove_dup_links` (`WireResolve.v:127,159`), so
  `wl1 wl2 wl1p wl2p` are duplicate-free.
- `crw2`, `crw1'`, `canon_rename` are injective on links (rewire maps send
  hand-off positions to *distinct* fresh ids by `conn_valid`; `comm_map` is a
  bijection on the id range; `mk_link` is injective on unordered endpoint pairs),
  so `cwl1s`/`cwl2s` are duplicate-free too.
- `cwl1s ++ wl2p` are two disjoint blocks of `nt_links sc_N12` (by `sc_links_N12`),
  and a well-formed net has duplicate-free links; likewise `cwl2s ++ wl1p` ⊆
  `nt_links sc_N21`. So **both sides are duplicate-free lists**, and `Permutation`
  reduces to set-equality. Even if a collision ever occurred, `Permutation`
  (multiset equality) is the correct notion and the refined plan's
  crossing/non-crossing accounting (below) balances the lengths. **No multiplicity
  issue.**

### (6) Consistency with the rest of the proof — CORRECT

`sc_wl_block` is the *only* admitted piece of `sc_ni_links`, which is the
`ni_links` field of `step_commuting` (`:11262`), the one-step commutation
isomorphism. If the statement were false, `step_commuting` would not be a valid
`net_iso`, contradicting the design goal. The sibling r1-direction bridge
(`sc_wl_char`) is fully proved (0 admits), confirming the encoding is mutually
consistent. **The statement is forced by its consumer and consistent with the
proved siblings.**

## Landscape

Relevant existing lemmas / definitions (all in `src/INet/Commutation.v` unless noted):

- `canon_rename` / `cm_pair_link` (`:877-884`): the `ni_links` renaming.
- `comm_map` (`Shift.v:52`) + `cm_id`/`cm_r1`/`cm_r2`: the `sc_N12→sc_N21` agent map.
- `cwl1s`/`cwl2s` (`:961-968`): surviving r1/r2 wire links, rewired by `crw2`/`crw1'`.
- `wl1p`/`wl2p` (`:903-904`): r1/r2 wire links materialized in `sc_N2`/`sc_N1`.
- `sc_links_N12`/`sc_links_N21` (`:2932`/`:2978`): the block decompositions that
  pin down which blocks are the wire blocks of each double-splice.
- `bridge_ep` (`:11033`): endpoint-level `canon_rename ∘ rw2 = rw2'` (r2 side).
- `sc_far_endpoint` (`:5080`) / `sc_far_endpoint_sym` (`:10081`): far-endpoint
  characterizations for the `sc_N2` / `sc_N1` sides (r2 / r1 mirrors).
- `perm_interleave` (`:11215`): the block-rearrangement helper used by `sc_ni_links`.
- `wire_links`/`remove_dup_links`/`wire_link_canonical` (`WireResolve.v`): dedup +
  canonicity of materialized wire links.
- `splice_links`/`raw_splice` (`RawSplice.v:54,82`): the drop/fresh/wire structure.
- Prior audit: `tasks/proof_notes/59/S4/analysis-2.md` (same lemma, prior placement).

## Proposed proof structure

(Statement-audit lens: the decomposition below is the one the in-source **refined**
plan (`:11163-11182`) already commits to; I confirm it is the sound route and mark
independence. The superseded `cwl_comb` route is *not* recommended — see Risks #1.)

- **`sc_wl_block_r1`** — `Permutation (map canon_rename cwl1s) (non_crossing wl1p)`.
  The r1 wire links that survive the c-d splice correspond, under `canon_rename`, to
  the *non-crossing* r1 wire links materialized in `sc_N2`. Justification:
  `bridge_ep` + `sc_far_endpoint_sym` (r1 mirror) transport each surviving r1 wire
  link to its `sc_N2` materialization.
- **`sc_wl_block_r2`** — `Permutation (map canon_rename wl2p) (cwl2s ++ crossing wl1p)`.
  The r2 wire links materialized in `sc_N1` correspond to the surviving r2 wire links
  *plus* the *crossing* r1 wire links (the ones the c-d splice would have dropped,
  re-materialized by the r2 wire step). Justification: symmetric bridge + the
  crossing absorption.
- **`sc_wl_block`** — from the two above plus `wl1p = non_crossing wl1p ++ crossing wl1p`
  by `Permutation_app` / `Permutation_app_comm`.

Dependency graph: `sc_wl_block_r1` ⟂ `sc_wl_block_r2` (independent) → `sc_wl_block`.

Independence marking: the two bridge lemmas are **independent** (disjoint endpoint
cases: r1-surviving vs r2-materialized) and can be proved in parallel; the final
assembly is a one-line `Permutation_app` combination.

Strategy per lemma: case split on the endpoint's wire/hand-off status (the
`bridge_ep` shape), reusing `cm_fresh2p`/`cm_fixes_cd`-style id-range facts; no
induction needed (finite, decidable endpoint cases).

## Risks and open questions

1. **(Plan, not statement) The `cwl_comb` intermediate is a trap — now avoided.**
   The prior #59/S4 audit proved that routing both sides through `cwl_comb`
   (combined wire links in *N*-coordinates) is **false in the hand-off case**: a
   single-splice resolution terminal can be a hand-off-bound port of the other rule,
   where the rewire freshens it but `comb_resolve` stops, so `cwl2s` (rewire-based) ≠
   `cwl2_comb` (combined-resolution-based). The **current** in-source plan
   (`:11163-11182`) has been refined to the *direct* two-block route (above) and
   explicitly marks `cwl_comb`/`cwl*_comb`/`comb_wire_link` as "superseded … kept for
   reference." **Action for the worker: do NOT resurrect the `cwl_comb` route.**
2. **Crossing decomposition must be defined precisely.** The plan refers to
   "non-crossing part of `wl1p`" and "crossing part of `wl1p`." The worker needs a
   concrete predicate splitting `wl1p` (e.g. "incident to a c-d wire-bound port or
   the c-d main–main link," mirrored from the `cwl1s` filter) so that
   `wl1p = non_crossing ++ crossing` is a definitional/easy `Permutation`. This is
   the main *definitional* gap to nail down before proving.
3. **Hand-off × hand-off corner.** The only genuinely subtle case is when an r1 wire
   link's endpoint is an r2 hand-off-bound port (or vice versa). Audited: it does
   **not** break the statement — the fresh-id types match on both sides and
   `bridge_ep` handles the hand-off case exactly via `cm_fresh2p`. Flagged so the
   worker knows where the real work is.
4. **Open question (minor):** confirm the exact `crossing` predicate the worker
   adopts is *extensionally* the complement of the `cwl1s` survival predicate when
   evaluated on `wl1p`'s (sc_N2-coordinate) links — i.e. that "dropped by the c-d
   splice" is the right notion on the r2-first side. (This is a proof-detail, not a
   statement defect.)

## Recommendation

Top-3 recommended next steps:

1. **Accept the statement as-is** — it is correct, well-typed, correctly directed,
   and forced by its consumer `sc_ni_links`. No statement revision needed; do not
   edit the header.
2. **Prove the two independent bridge lemmas** (`sc_wl_block_r1`,
   `sc_wl_block_r2`) in parallel, built on `bridge_ep` + `sc_far_endpoint_sym`,
   following the refined in-source plan (`:11163-11182`) — **not** the superseded
   `cwl_comb` route.
3. **Pin down the `crossing`/`non_crossing` predicate on `wl1p` first** (Risk #2),
   then assemble `sc_wl_block` with `Permutation_app`/`Permutation_app_comm`.

Verdict: **statement CORRECT — proceed to proof (Phase 2); no escalation.**
