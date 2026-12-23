# Proof Structure Analysis — S15: Discharge `sc_wl_block` (lens: Design gaps)

**Date:** 2026-12-23 · **HEAD:** `27c7b7b` (S14 done) · **Method:** static analysis
only — rocq-mcp was unavailable in this session, so no `Compute` probes; the
counterexample hand-trace below is static evidence.

## Statement

Exact statement (`src/INet/Commutation.v:11206–11208`):

```rocq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
Admitted.
```

Reading (from the decompositions `sc_links_N12` :2932 and `sc_links_N21` :2978):
the LHS is the wire-link block of `sc_N12` (r1-first order) — `cwl1s` (:939) =
r1 wire links of `N` that survive the `c d` splice (rewired by `rw2`, relative
to `sc_N1`), `wl2p` (:904) = r2 wire links materialized in `sc_N1` — and the
RHS is the wire-link block of `sc_N21` (r2-first order) — `cwl2s` (:943) = r2
wire links of `N` that survive the `a b` splice (rewired by `rw1'`, relative to
`sc_N2`), `wl1p` (:903) = r1 wire links materialized in `sc_N2`. The lemma says:
**the materialized wire links of the two splice orders coincide up to the
canonical renaming `canon_rename`** (:883). It is the sole live gap in
`sc_ni_links` (:11234, consumed at :11246–11247) and hence in the
`step_commuting` witness.

**Status of the statement: TRUE under the current model.** The 2026-12-18
counterexample in `tasks/proof_notes/59/S4/crossing-analysis.md` ("sc_wl_block
is FALSE as stated" — a crossing component with a same-rule hand-off leaf) was
killed by the model fix `7c7bd9c` (2026-12-21, "model-fix checkpoint":
`wire_link`/`r2res`/`r1res` now use `resolve_wire_endpoint_ho`). Hand-tracing
that configuration under the current code: both sides reduce to
`[mk_link (fresh_id sc_N2 0, 1) (t, 1)]` via `cm_fresh1`/`cm_fresh2p`.

## Landscape

| Item | Location | Status | Relevance |
|---|---|---|---|
| `r2_partner_resolves` | Commutation.v:4931 | proved (S14, `27c7b7b`) | the wire-partner congruence — the core fact each crossing bridge reduces to; built on the `t_chain` machinery (ResolveWalk.v:333/1261/2758) |
| `sc_far_endpoint` | :5080 | proved, **currently quasi-dead** | characterizes `far_endpoint A sc_N2 p` in terms of `N` (`r2_jump` / `rw2'e`); the (A)-side tool |
| `sc_far_endpoint_sym` | :10081 | proved, **currently unused** (910-line proof, ends :10990) | the `sc_N1` mirror (`r1_jump` / `rw1e`); the (B)-side tool |
| `bridge_ep` | :11033 | proved, **currently quasi-dead** | `canon_rename` commutes with the r2 rewire (`comm_map ∘ rw2e = rw2'e` off `a b`); undoes the freshening-base shift |
| `cm_fresh1` / `cm_fresh2p` | :3027 / :3085 | proved, alive | freshening-shift lemmas; `cm_fresh1` is the ready-made r1 ingredient for the missing `bridge_ep_r1` |
| `sc_links_N1/N2/N12/N21` | :2902/:2915/:2932/:2978 | proved, alive | the link-block decompositions defining the four wire blocks |
| `canon_rename_mk_link`, `canon_kept`, `canon_cfl1`, `canon_cfl2p`, `perm_interleave` | :9950/:9974/:9996/:10031/:11215 | proved, alive | assembly tools already used by `sc_ni_links` |
| `In_In_remove_dup_links` | WireResolveProps.v:101 | proved, accessible (via the Splice facade) | dedup inversion; already used at :5293/:5470/:10294/:10471 |
| `remove_dup_links_map_perm` | Rewrite.v:2421 | proved but **`Local` and inaccessible** | dedup commutes with an injective map; needed for the partition/multiplicity steps |
| `wire_link` / `wire_links` / `remove_dup_links` | WireResolve.v:105/:159/:127 | definitions | `wire_links = remove_dup_links (flat_map …)` — per-connection indexing by `ru_conn r` |
| `link_incident_wire_bound` | Boundary.v:175 | definition | the implicit crossing predicate (below) |
| `cwl_comb` block | :11121–11157 | **dead** | superseded common-target strategy, refuted by `probe-wire-bridge.md` |
| `sc_wl_char` + `comb_*` web | :9115–9939 + :970–9114 | **dead** | 216 Local items in the web alone; no live use outside the web + `sc_wl_char` |
| Embedded proof plan | :11163–11205 | **stale** | dated 2026-12-18; predates the model fix and S14 |

**Key structural observation: the S14/S15 toolchain is currently a disconnected
island.** `r2_partner_resolves`, `sc_far_endpoint`, `sc_far_endpoint_sym`, and
`bridge_ep` are referenced only by each other and by comments (including the
embedded proof plan); nothing live depends on them. The S15 proof is what
attaches this island to the live graph (`sc_ni_links` → `step_commuting`).
Whatever the final proof does not use becomes truly dead and should be deleted
per the plan — the "remove if unused" clause is doing real work here.

## Proposed proof structure

### D1. Is "crossing" the right abstraction?

Yes — and it is **already implicitly encoded in the definitions**: the filter
in `cwl1s` (:939–942) is
`negb (is_main_main_link c d l) && negb (link_incident_wire_bound A Ar c d r2 l)`,
i.e. "r1 wire links that survive the `c d` splice"; the second conjunct **is**
the crossing predicate (an r1 wire link incident to an r2-wire-bound port is
dropped by the r2 splice and reappears through the r2 materialization). Same
for `cwl2s` with roles swapped. The design gap: the predicate has no name, no
standalone definition, and no lemmas — it exists only as an anonymous filter
conjunct and as the word "crossing" in comments.

**Recommendation:** introduce named predicates and rewrite `cwl1s`/`cwl2s` in
terms of them (definitionally identical, no ripple):

```rocq
Local Definition crossing_r1 (l : port_ref * port_ref) : bool :=
  link_incident_wire_bound A Ar c d r2 l.  (* r1 wire link absorbed by the r2 splice *)
Local Definition crossing_r2 (l : port_ref * port_ref) : bool :=
  link_incident_wire_bound A Ar a b r1 l.
```

Well-definedness: crossing status is a property of the **link**, not of the
connection, so it is stable under the `remove_dup_links` inside `wire_links`
(two connections materializing the same link have the same status). Components
(the union of r1 chains, r2 chains, and (a/b)–(c/d) links) are paths/cycles of
degree ≤ 2 by `wf_ports` (port-injectivity); a component may contain several
alternating r1/r2 segments, so the per-connection pairing is **not** 1:1 in
general — the argument must be multiset-based, not a component bijection. Pure
cycles contribute the same link in both orders and are harmless (flag for the
structure lens).

### D2. Missing infrastructure

1. **`bridge_ep_r1`** (absent). Mirror of `bridge_ep` (:11033):
   ```rocq
   Local Lemma bridge_ep_r1 (e : port_ref) (He : has_agent A N (fst e))
         (Hec : fst e <> c) (Hed : fst e <> d) :
     (comm_map sc_M sc_M1 sc_M2 (fst (rw1e e)), snd (rw1e e)) = rw1'e e.
   ```
   Needed for (B): crossing r1 links of `wl1p` are matched against
   `canon_rename wl2p`, whose rewire is `rw1'` (relative to `sc_N2`);
   `bridge_ep`'s premise "e outside `a b`" fails for a/b ports — exactly where
   crossing terminals land. Mechanically straightforward: the `bridge_ep` proof
   transfers with `cm_fresh1` (:3027, already proved and used by
   `sc_far_endpoint_sym`) in place of `cm_fresh2p`.

2. **`wl_bridge_r1`** (lost in the refactor). Cited as "already proved" in
   `crossing-analysis.md` (:147) and drafted `Admitted` in `Rewrite.v`
   (`wl-bridge-progress.md`), but **absent from the current tree**. Draft
   statement: `In l wl1 -> ¬mm_cd -> ¬crossing_r1 l -> In (canon_rename (crw2 l)) wl1p`.
   Re-prove; the progress note carries a verified skeleton up to the `cc`
   extraction.

3. **Per-connection characterization lemmas** (absent; sketched as Q1–Q4 in
   `crossing-analysis.md`):
   - `sc_resolve_noncross_r1` — the (A) bridge: for a non-crossing r1
     connection `cc`, `canon_rename (crw2 (wire_link N a b r1 cc)) =
     wire_link sc_N2 a b r1 cc`; reduces to `sc_far_endpoint` + `bridge_ep` +
     the S14 congruence for the wire-partner steps.
   - `sc_resolve_noncross_r2` — the (B)-non-crossing mirror:
     `canon_rename (wire_link sc_N1 c d r2 cc') = crw1' (wire_link N c d r2 cc')`.
   - Crossing-case bridges: for a crossing component, the r1 part materialized
     in `sc_N21` equals `canon_rename` of the r2 part materialized in `sc_N12`;
     reduces to `r2_partner_resolves` (S14) + `sc_far_endpoint_sym` +
     `bridge_ep_r1`.
   - Chain-tracking glue for multi-segment components (walking the combined
     chain through both wire graphs). The `t_chain` machinery is available via
     the Splice facade; the glue is what is missing.

4. **Partition / well-definedness lemmas** (absent):
   - `wl1p_partition`: `wl1p` splits (up to permutation) into the image of the
     non-crossing part of `wl1` and the image of the crossing part — lifting the
     `cwl1s` filter predicate from `wl1` to `wl1p` via the per-connection
     correspondence (both are indexed by `ru_conn r1`).
   - The lifting itself needs a well-definedness lemma: `cc` crossing in `N`
     ⟺ the corresponding `wl1p` link is incident to a port that was
     r2-wire-bound in `N` (equivalently: an endpoint of a materialized r2 link,
     by `sc_links_N2`).

5. **`remove_dup_links_map_perm`** (trapped). Proved at `Rewrite.v:2421` but
   `Local`, and `Rewrite.v` imports `Commutation.v` (:31) — so it is
   **inaccessible** from `Commutation.v` (importing `Rewrite` would cycle).
   Needed for the dedup-vs-partition multiplicity steps. **Relocate to
   `WireResolveProps.v`** (next to `In_In_remove_dup_links` :101, already
   accessible via the Splice facade) or re-prove locally. Relocation is the
   right fix — see D5.

### D3. Is (A)+(B) the right strategy, or is there a simpler alternative?

**(A)+(B) is right; the only real alternative is refuted.** The common-target
strategy (both sides permute to `cwl_comb`, the order-independent combined wire
links) was probed and **refuted** (`probe-wire-bridge.md`): `comb_resolve`
stops at hand-off ports while the materialized links freshen them, so
`cwl2s ≠ cwl_comb` on such terminals. The `cwl_comb` block (:11121–11157) and
the entire `comb_*` web (:970–9114, 216 items) exist solely for that refuted
strategy. No third alternative is visible: the statement is inherently a
two-order comparison, and the per-connection bridge + S14 congruence is the
minimal decomposition (the detailed plan's Design Notes call the wire-partner
congruence "the single missing basic fact").

### Lemma decomposition (design level)

| # | Lemma | Depends on | Group |
|---|---|---|---|
| 1 | `crossing_r1`/`crossing_r2` definitions + `cwl1s`/`cwl2s` rewrite | — | G0 (defs) |
| 2 | `bridge_ep_r1` | `cm_fresh1`, `cm_fixes_cd`/`cm_fixes_agent` | G1 |
| 3 | `wl_bridge_r1` (re-prove) | `In_In_remove_dup_links`, `wire_link` char | G1 |
| 4 | `sc_resolve_noncross_r1` (A-bridge) | `sc_far_endpoint`, `bridge_ep`, #3, S14 | G2 |
| 5 | `sc_resolve_noncross_r2` (B-bridge, non-crossing) | `sc_far_endpoint_sym`, `bridge_ep_r1`, S14 | G2 |
| 6 | Crossing-case bridges (r1↔r2 part equality) | `r2_partner_resolves`, `sc_far_endpoint_sym`, `bridge_ep_r1`, chain glue | G2 |
| 7 | Partition lemmas (`wl1p_partition`, lifting/well-definedness) | #1, `sc_links_N2`, relocated `remove_dup_links_map_perm` | G2 |
| 8 | `sc_wl_block` | #4–#7, `Permutation_app`/`Permutation_app_comm` | G3 (assembly) |

**Independence:** G1 lemmas are mutually independent and independent of G2;
#4/#5/#6/#7 are mutually independent given G1 (candidates for parallel
workers); #8 is the serial assembly.

**Strategy per lemma (design level):** #2 is a direct transfer of the
`bridge_ep` proof (case split on `Nat.eqb` for the agent, `lia` for the port
range, `f_equal` + the freshening-shift lemma). #3 follows the verified
skeleton in `wl-bridge-progress.md`. #4–#6 are per-connection: unfold
`wire_link`/`wire_links`, extract the connection via `In_In_remove_dup_links`,
case-split on the far-endpoint characterization, close the wire-partner step
with the S14 congruence. #7 is list algebra (`filter` complement,
`remove_dup_links` interaction, `Permutation_app`). #8 is
`Permutation_app`/`Permutation_app_comm` + `map_app` assembly, mirroring how
`sc_ni_links` already assembles the other blocks.

## Risks and open questions

1. **The embedded proof plan (:11163–11205) is stale and misleading.** Dated
   2026-12-18, it predates (a) the model fix `7c7bd9c` (2026-12-21) that made
   the statement true, and (b) S14's `r2_partner_resolves`, which the detailed
   plan says each bridge reduces to. A worker following only the in-file plan
   misses the S14 tool and inherits the refuted `cwl_comb` framing. Update the
   comment as part of S15 — it is the de-facto proof plan, and the detailed
   plan even cites it, with the wrong line range (`:11082–11124` vs. actual
   `:11163–11205`).
2. **The detailed plan's file reference is stale.** S15 says "Code:
   `src/INet/CommAssemble.v`", but the file is still `src/INet/Commutation.v`
   (the two-staged split is scheduled later; the in-file cluster markers —
   "CLUSTER 5/5 — ASSEMBLE" at :9941 — are the interim organization). A worker
   told to open `CommAssemble.v` will be confused.
3. **The plan's dead-code list is incomplete.** It names `sc_wl_char`,
   `sc_far_endpoint_sym` (if unused), and the `cwl_comb` block. It does **not**
   name the `comb_*` web (:970–9114, 216 Local items, ~8k lines) or the
   `sc_wl_char` helper band (:5993–6250: `r2_jump_Some_char`,
   `r1_jump_Some_char`, `not_ab_port_not_r1bound`, `fresh_port_not_r1bound`,
   `rw2e_c_fp`, `rw2e_d_fp`, `rw2e_r1bound_fixed`, `r2bound_cd_port`), all of
   which die with `sc_wl_char`. Verified: no live use of any web item outside
   the web + `sc_wl_char` (per-name `\b` grep over all 216 names). Scope the
   ~8k-line cleanup explicitly in the plan.
4. **`sc_far_endpoint_sym` is a 910-line proof (:10081–10990) that is currently
   unused.** The plan's "remove if unused" is the right call, but the decision
   is coupled to the final proof shape: (B) as designed needs it (it is the
   only characterization of `far_endpoint A sc_N1 p`). If the worker finds a
   (B) argument that avoids it, 910 lines become dead — decide at integration,
   not before.
5. **Multi-segment crossing components.** A component can alternate several
   r1/r2 segments (path or cycle). The per-connection bridges (#4–#6) must
   compose along the chain; whether the S14 congruence composes directly or
   needs an explicit chain-tracking induction is the main open mathematical
   question. The old `crossing-analysis.md` Q3/Q4 (component/leaf lemmas) are
   the fallback if direct composition grinds.
6. **No `Compute` verification this session.** rocq-mcp was unavailable; the
   counterexample hand-trace (statement now true) is static evidence only. The
   statement-audit lens should re-confirm with `Compute` on the old
   counterexample configuration before workers start.
7. **Dedup multiplicity edge cases.** Two connections materializing the same
   link (shared external endpoint, or a cycle) interact with
   `remove_dup_links` in `wire_links`; the partition lemmas must argue at the
   right level (pre-dedup `flat_map` vs. post-dedup list).
   `remove_dup_links_map_perm` (once relocated) is the tool; its injectivity
   premise must be met by the canonical link maps — check `crw2`/`crw1'`
   injectivity on the relevant domains (the `RewireInj` module likely has the
   ingredients).

## Recommendation

Top-3 next steps:

1. **Refresh the embedded proof plan comment (:11163–11205)** to the
   post-fix reality: statement true since `7c7bd9c`; each per-connection bridge
   reduces to `r2_partner_resolves` (S14) + `sc_far_endpoint`/
   `sc_far_endpoint_sym` + `bridge_ep`/`bridge_ep_r1`; mark `cwl_comb`/`comb_*`
   as dead-for-deletion. Also fix the detailed plan's file reference
   (`CommAssemble.v` → `Commutation.v`) and line range.
2. **Add the missing infrastructure to the Proof Plan before dispatching
   workers:** `bridge_ep_r1` (G1), `wl_bridge_r1` re-proof (G1), relocation of
   `remove_dup_links_map_perm` from `Rewrite.v` (`Local`) to
   `WireResolveProps.v` (layering fix — `Rewrite` imports `Commutation`, so
   the current home is unreachable), named `crossing_r1`/`crossing_r2`
   predicates, and the partition/well-definedness lemmas (G2). Mark G1/G2 as
   parallel-worker groups, G3 serial.
3. **Scope the dead-code deletion explicitly:** `sc_wl_char` (:9115–9939) +
   helper band (:5993–6250) + `comb_*` web (:970–9114) + `cwl_comb` block
   (:11121–11157) — ~8k lines, all verified dead; and decide
   `sc_far_endpoint_sym`'s fate at integration (keep if (B) uses it, delete
   otherwise). Do the deletion in the same subtask so the final gate (zero
   `Admitted`, `Print Assumptions ListMath.nf_unique` trusted) runs on a lean
   file.
