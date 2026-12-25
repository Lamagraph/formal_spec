# Proof Structure Analysis — S4: `sc_wl_block` (lens: statement audit)

Repo: `/home/gsv/Projects/LamaGraph/formal_spec-innet` · File: `src/INet/Rewrite.v`
Build state at analysis time: `dune build` GREEN (exit 0). The only `Admitted` in scope is the target lemma itself.

## Statement

Exact Rocq signature to be proved (`src/INet/Rewrite.v:19364-19366`):

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

Context: `Section Commutation` (line 9952) — variables `A Ar N a b c d r1 r2`,
hypotheses `Hwf`, `Hap_ab`, `Hap_cd`, `Hdisj` (the four fired agents are pairwise
distinct), `Hr1 Hr2` (RHS well-formed), `Hc1 Hc2` (`conn_valid`), `Hol1..Hol4`
(agent-label pinning). Nets: `sc_N1 = splice r1@ab`, `sc_N2 = splice r2@cd`,
`sc_N12 = splice r2@cd over sc_N1`, `sc_N21 = splice r1@ab over sc_N2` (9991-9994).

## Verdict

**CORRECT** (high confidence).

`sc_wl_block` is the *necessary and natural* statement for the `ni_links` field of
the one-step commutation isomorphism. It is exactly what the consumer `sc_ni_links`
(line 19392) requires (instantiated at 19404-19405), and `sc_ni_links` is the
`ni_links` of `step_commuting` (19420-19421). No counterexample could be
constructed; the length check and the rename check both pass (the length check is
conditional on the semantic bridge bijections, which are the substance of the proof
and whose r1-direction is already fully proved by `sc_wl_char`).

The one real hazard found is in the **proof plan**, not the statement (see
Risks #3): the plan's intermediate claim "both sides permute to `cwl_comb`" is
literally false in the hand-off case, because `cwl_comb` lives in `N`-coordinates
while the four wire blocks carry fresh endpoints in `sc_N12`/`sc_N21`-coordinates.

## Evidence

### (a) Length

`Permutation` implies equal length (stdlib `ListPerm.Permutation_length`), so the
statement requires

```
length (map canon_rename (cwl1s ++ wl2p)) = length (cwl2s ++ wl1p)
  <=>  length cwl1s + length wl2p = length cwl2s + length wl1p        (map preserves length)
```

Unfolding the definitions (`cwl1s`/`cwl2s` at 10838/10842, `wl1p`/`wl2p` at
10780/10781; `map` preserves length):

```
length cwl1s = length (filter P2 wl1)      P2 l := ~is_main_main_link c d l && ~link_incident_wire_bound c d r2 l
length cwl2s = length (filter P1 wl2)      P1 l := ~is_main_main_link a b l && ~link_incident_wire_bound a b r1 l
wl2p = wire_links sc_N1 c d r2
wl1p = wire_links sc_N2 a b r1
```

so the required equation is

```
length (filter P2 wl1) + length (wire_links sc_N1 c d r2)
  = length (filter P1 wl2) + length (wire_links sc_N2 a b r1)          (*)
```

**Key point:** `(*)` is *not* a standalone combinatorial identity of the
definitions — it is a consequence of the semantic bridge (single-splice resolution
= combined resolution). The intended bijections (the content of the proof) are:

| block | meaning | ↔ combined block | via |
|---|---|---|---|
| `filter P2 wl1` | r1 wire links of `N` surviving the `cd` splice | `cwl1_comb` | `canon_rename ∘ crw2` |
| `wire_links sc_N2 a b r1` | r1 wire links materialized in `sc_N2` | `cwl1_comb` | r1 bridge (`sc_wl_char` + converse) |
| `wire_links sc_N1 c d r2` | r2 wire links materialized in `sc_N1` | `cwl2_comb` | r2 bridge (symmetric) |
| `filter P1 wl2` | r2 wire links of `N` surviving the `ab` splice | `cwl2_comb` | `crw1'` |

Under these four bijections, `(*)` reduces to
`length cwl1_comb + length cwl2_comb = length cwl2_comb + length cwl1_comb`,
which holds trivially. **Length check: PASS** (conditional on the bridge
bijections; the r1-direction is already fully proved by `sc_wl_char`, 18427).

Supporting facts that keep the bijections well-behaved (no hidden multiplicity):

- `wire_links` dedups via `remove_dup_links` (303-308), so `wl1/wl2/wl1p/wl2p` are
  duplicate-free.
- `crw2`, `crw1'`, `canon_rename` are **injective on links**: the rewire maps are
  injective (hand-off positions map to *distinct* fresh ids by `conn_valid`; fresh
  ids are disjoint from surviving ids), `comm_map` is a bijection on the id range
  (`cm_id`/`cm_r1`/`cm_r2`, 10042/10050/10066), and `mk_link` is injective on
  unordered endpoint pairs. Hence `map` of these commutes with the dedup.
- `cwl1s`, `cwl2s`, `wl1p`, `wl2p` are each duplicate-free, and `cwl1s`/`wl2p` are
  **disjoint** (both are blocks of `nt_links sc_N12` by `sc_links_N12`, 12810; a
  well-formed net has duplicate-free links); likewise `cwl2s`/`wl1p` ⊆
  `nt_links sc_N21` (`sc_links_N21`, 12856). So both sides of the `Permutation`
  are duplicate-free lists ⇒ `Permutation` reduces to set-equality.

### (b) Rename consistency

`canon_rename` (10760-10761) = `mk_link ∘ (comm_map on both endpoints)`.
`comm_map sc_M sc_M1 sc_M2` is the agent map of the `sc_N12 ≅ sc_N21` isomorphism:

- `id ≤ sc_M` (surviving agents of `N`): fixed (`cm_id`, 10042);
- `sc_M < id ≤ sc_M1` (r1-fresh in `sc_N12`): `shift sc_M2 sc_M` → r1-fresh in `sc_N21` (`cm_r1`, 10050);
- `id > sc_M1` (r2-fresh in `sc_N12`): `shift sc_M sc_M1` → r2-fresh in `sc_N21` (`cm_r2`, 10066).

**Id-range match.** The LHS wire block (`cwl1s ++ wl2p`, in `sc_N12`-coordinates)
has endpoints in `{N-ids, r1-fresh@sc_N12, r2-fresh@sc_N12}`; `comm_map` sends
these to `{N-ids, r1-fresh@sc_N21, r2-fresh@sc_N21}`, exactly the id-ranges of the
RHS wire block (`cwl2s ++ wl1p`, in `sc_N21`-coordinates). The fresh-id types pair
up correctly:

- `cwl1s` (r1 wire links surviving the `cd` splice) carries **r2-fresh** endpoints
  (from r2 hand-off redirections in `rw2`); `canon_rename` maps them to
  r2-fresh@sc_N21, matching the r2-fresh endpoints of `wl1p` (r1 wire links
  materialized in `sc_N2`, where r2 has already fired).
- `wl2p` (r2 wire links materialized in `sc_N1`) carries **r1-fresh** endpoints
  (from r1 hand-off redirections); `canon_rename` maps them to r1-fresh@sc_N21,
  matching the r1-fresh endpoints of `cwl2s` (r2 wire links surviving the `ab`
  splice, rewired by `rw1'`).

**Rename-commutation is already PROVED** at the endpoint level by `bridge_ep`
(19217-19219):

```coq
(comm_map sc_M sc_M1 sc_M2 (fst (rw2e e)), snd (rw2e e)) = rw2'e e   (e outside a b)
```

i.e. `canon_rename` (endpoint-level) commutes with the r2 rewire: it transports an
r2-rewired endpoint (`sc_N12`-coords) to the corresponding r2'-rewired endpoint
(`N`-coords). The hand-off case is handled exactly (`cm_fresh2p` undoes the
freshening-base shift). This confirms `canon_rename` is the **correct** rename for
the r2 side. A *symmetric* endpoint bridge for the r1 rewire (`rw1'e` vs `rw1e`)
is needed for the `cwl2s`/`wl1p` side (see Risks #1).

**Orientation.** Both sides are lists of canonical (`mk_link`) links — `cwl1s`/
`cwl2s` via `crw2`/`crw1'`, `wl1p`/`wl2p` via `wire_link_canonical` (314) — and
`canon_rename` re-canonicalizes (`mk_link` at the end). No orientation mismatch.

### (c) Counterexample hunt

**No counterexample found.** Argument for soundness:

1. **Forced by the consumer.** `sc_ni_links` (19392) needs exactly
   `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)` (19404-19405)
   to close the `ni_links` field, and `sc_ni_links` is the `ni_links` of
   `step_commuting` (19420-19421), the one-step commutation isomorphism. If the
   statement were false, `step_commuting` would not be a valid `net_iso` —
   contradicting the design goal of S4 / issue #59 (re-establish confluence +
   unique-NF under the `ru_conn` wire splice).
2. **Sibling is fully proved.** `sc_wl_char` (18427) — the r1-direction of the
   single-splice ↔ combined-resolution bridge — has **0 admits**, confirming the
   encoding/definitions are mutually consistent and the bridge framework is sound.
3. **Hand-off case traced, not breaking.** The only subtle case is the hand-off
   interaction (an r1 wire link's endpoint is an r2 hand-off-bound port, or vice
   versa). Tracing it: it does *not* break the statement — the fresh-id types match
   up on both sides (see (b)), and `bridge_ep` handles the hand-off case exactly.

**CAVEAT (plan, not statement).** The in-source proof plan (19341-19363) claims
"both sides permute to `cwl_comb`" (the combined wire links **in `N`-coordinates**,
19323-19335). That intermediate claim is **literally false in the hand-off case**:
`cwl1s`/`cwl2s`/`wl1p`/`wl2p` carry fresh endpoints in `sc_N12`/`sc_N21`-coordinates
that are not `N`-ids, so they do not permute to `cwl_comb` (`N`-coordinates) when a
hand-off interaction is present. The correct intermediate object is the combined
wire links **expressed in `sc_N21`-coordinates** (which both sides genuinely are).
This is a flaw in the proof **PLAN**, not in the **STATEMENT**. The worker should
route through the `sc_N21`-coordinate combined links — or, cleaner, prove the two
block-correspondences directly (see Proposed proof structure) — rather than through
`cwl_comb` in `N`-coordinates.

## Landscape

Relevant existing lemmas / definitions (all in `src/INet/Rewrite.v` unless noted):

- `canon_rename` (10760): the `ni_links` renaming = `mk_link ∘ comm_map` on both endpoints.
- `comm_map` via `cm_id`/`cm_r1`/`cm_r2` (10042/10050/10066): the `sc_N12→sc_N21` agent map; bijective on the id range.
- `cwl1s`/`cwl2s` (10838/10842): surviving r1/r2 wire links, rewired by `crw2`/`crw1'`.
- `wl1p`/`wl2p` (10780/10781): r1/r2 wire links materialized in `sc_N2`/`sc_N1`.
- `cwl1_comb`/`cwl2_comb`/`cwl_comb` (19323-19335): order-independent combined wire links of `N` (via `comb_wire_link`, 19305).
- `comb_resolve`/`comb_walk` (10857/10894): the combined (r1∨r2) resolution in `N`.
- `sc_wl_char` (18427): **PROVEN** r1 bridge — `resolve sc_N2 … = Some t → ∃ t', comb_resolve … = Some t' ∧ t = rw2'e t'`.
- `sc_far_endpoint` (14612): **PROVEN** — far endpoint in `sc_N2` = r2-absorbed image of far endpoint in `N`.
- `bridge_ep` (19217): **PROVEN** — `canon_rename` (endpoint-level) commutes with the r2 rewire.
- `sc_links_N12`/`sc_links_N21` (12809/12855): **PROVEN** — link-block decompositions placing `cwl1s++wl2p` and `cwl2s++wl1p` as the wire blocks.
- `sc_ni_links` (19392): the **CONSUMER**; uses `sc_wl_block` at 19405.
- `perm_interleave` (19373): **PROVEN** helper used by `sc_ni_links`.
- `wire_links`/`wire_link`/`remove_dup_links` (303/249/271): the (deduped) wire materialization.
- `wire_link_canonical` (314): wire links are in `mk_link` orientation.
- `sc_wf1` (19160) / `sc_wf2` (14275): well-formedness of the single splices.
- `ListPerm.Permutation_length` (stdlib): `Permutation ⇒` equal length.

## Proposed proof structure

(The statement-audit lens does not own the full proof structure; the length check
identifies the lemmas the proof must supply, for the structure lens to build on.)

The length equation `(*)` is discharged by FOUR bijection lemmas (one per wire
block ↔ combined block) — these are the substance of the proof:

1. `bij_cwl1s_comb` : `filter P2 wl1` ↔ `cwl1_comb` (via `canon_rename ∘ crw2`). [r1 surviving]
2. `bij_wl1p_comb`  : `wire_links sc_N2 a b r1` ↔ `cwl1_comb` (via the r1 bridge). [r1 materialized]
3. `bij_wl2p_comb`  : `wire_links sc_N1 c d r2` ↔ `cwl2_comb` (via the r2 bridge). [r2 materialized]
4. `bij_cwl2s_comb` : `filter P1 wl2` ↔ `cwl2_comb` (via `crw1'`). [r2 surviving]

**Cleaner alternative (recommended — avoids the `N`-coordinate pitfall):** prove the
two BLOCK correspondences directly in `sc_N21`-coordinates, then combine:

- `block_r1 : Permutation (map canon_rename cwl1s) wl1p`   (r1 wire links, both orders)
- `block_r2 : Permutation (map canon_rename wl2p) cwl2s`   (r2 wire links, both orders)
- `sc_wl_block` by `Permutation_app block_r1 block_r2`.

Dependency graph:

- `block_r1` / `bij_wl1p_comb` ← `sc_wl_char` (**PROVEN**) + converse r1 bridge + `bridge_ep` (**PROVEN**).
- `block_r2` / `bij_wl2p_comb` ← **symmetric r2 bridge** (NOT yet in source) + **symmetric endpoint bridge** (NOT yet in source).

Independence: the r1-side and r2-side block correspondences are disjoint lemmas ⇒
**parallelizable** (two independent worker groups).

## Risks and open questions

1. **SYMMETRIC r2 BRIDGE MISSING (main gap).** `sc_wl_char` proves the r1-direction
   (`sc_N2` resolution → combined). The r2-side block correspondence
   (`block_r2` / `bij_wl2p_comb` / `bij_cwl2s_comb`) needs the *symmetric* r2 bridge
   (`sc_N1` resolution of an r2 wire-bound port → combined, related by `rw1`) plus a
   *symmetric* endpoint bridge (`canon_rename` commutes with the r1 rewire, `rw1'e`
   vs `rw1e`). Neither was found in the source. Likely provable by symmetry
   (swap `(a,b,r1) ↔ (c,d,r2)`), but must be written. **This is the main missing
   infrastructure for the worker.**
2. **CONVERSE bridge.** `sc_wl_char` is one-directional. The bijections (hence the
   length equation) need the converse (combined → single-splice) to rule out
   extra/missing links. Confirm a converse lemma exists or prove it.
3. **PLAN PITFALL (statement unaffected).** The in-source plan's "both sides permute
   to `cwl_comb`" (`N`-coordinates) is false in the hand-off case. The worker must
   NOT route through `cwl_comb` in `N`-coordinates; use `sc_N21`-coordinates or the
   direct block correspondences.
4. **Well-formedness of the double splices.** Found `sc_wf1` (19160) and `sc_wf2`
   (14275) but no explicit `well_formed sc_N12` / `well_formed sc_N21` lemma in this
   section. The disjointness/duplicate-freeness of the wire blocks (used in (a))
   rests on the double splices being well-formed. Likely derivable
   (`raw_splice_wf` + `sc_wf1`/`sc_wf2`) but should be confirmed/added if absent.

## Recommendation

Top-3 next steps:

1. **Prove the symmetric r2 bridge + symmetric endpoint bridge** (mirror of
   `sc_wl_char` / `bridge_ep` with `(a,b,r1) ↔ (c,d,r2)`). This is the main
   missing infrastructure and unblocks the r2-side block correspondence.
2. **Prove the two block correspondences** `Permutation (map canon_rename cwl1s) wl1p`
   and `Permutation (map canon_rename wl2p) cwl2s` (in `sc_N21`-coordinates), then
   `sc_wl_block` by `Permutation_app`. Avoid the `N`-coordinate `cwl_comb`
   intermediate (plan pitfall #3).
3. **Confirm/prove the converse bridge** (combined → single-splice) and the
   well-formedness of `sc_N12`/`sc_N21`, to close the length/bijection argument.
