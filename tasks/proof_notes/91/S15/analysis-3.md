# Proof Structure Analysis — S15: Discharge `sc_wl_block` (lens: Structure)

## Statement

Exact Rocq signature to be proved (currently `Admitted.` at `src/INet/Commutation.v:11206-11208`, inside `Section Commutation`):

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

All identifiers are local to the section. The four blocks are (lines 901-968):

- `wl1  := wire_links A Ar N a b r1`            — r1 wires materialized in `N`
- `wl2  := wire_links A Ar N c d r2`            — r2 wires materialized in `N`
- `wl1p := wire_links A Ar sc_N2 a b r1`        — r1 wires materialized in `sc_N2` (r2 spliced first)
- `wl2p := wire_links A Ar sc_N1 c d r2`        — r2 wires materialized in `sc_N1` (r1 spliced first)
- `cwl1s := map crw2 (filter (fun l => negb (is_main_main_link c d l)
              && negb (link_incident_wire_bound A Ar c d r2 l)) wl1)`  — r1 wires that **survive** the `c d` splice, rewired by `rw2`
- `cwl2s := map crw1' (filter (fun l => negb (is_main_main_link a b l)
              && negb (link_incident_wire_bound A Ar a b r1 l)) wl2)`  — r2 wires that **survive** the `a b` splice, rewired by `rw1'`
- `canon_rename l := mk_link (fst (cm_pair_link l)) (snd (cm_pair_link l))` — the `ni_links` renaming (both endpoints through `comm_map sc_M sc_M1 sc_M2`)
- `crw2 l := mk_link (rw2 l)`, `crw1' l := mk_link (rw1' l)` where `rw2 = rewire_link A Ar sc_N1 c d r2`, `rw1' = rewire_link A Ar sc_N2 a b r1`.

**Reading the statement.** `sc_N12` (r1 then r2) has wire block `cwl1s ++ cfl2p ++ wl2p` (see `sc_links_N12`, line 2932); `sc_N21` (r2 then r1) has wire block `cwl2s ++ cfl1p ++ wl1p` (see `sc_links_N21`, line 2978). `sc_wl_block` is exactly the claim that the wire block of `sc_N12`, renamed by `canon_rename`, permutes to the wire block of `sc_N21`. The fresh blocks (`cfl2p`/`cfl1p`) are handled elsewhere; this lemma covers only the wire blocks.

By `map_app`, the LHS is `map canon_rename cwl1s ++ map canon_rename wl2p`. So the goal is to show:

```
map canon_rename cwl1s ++ map canon_rename wl2p  ~  cwl2s ++ wl1p
```

## Landscape

Relevant existing lemmas/definitions (all in `src/INet/Commutation.v` unless noted):

| Name | Line | One-line relevance |
|---|---|---|
| `bridge_ep` | 11033 | **The key tool.** `(comm_map sc_M sc_M1 sc_M2 (fst (rw2e e)), snd (rw2e e)) = rw2'e e` for `e` an `N`-agent port with `fst e <> a`, `<> b`. I.e. `canon_rename` **commutes with the rewire** `rw2`/`rw2e`, undoing the freshening-base shift between `sc_N1` and `N`. This is what lets `canon_rename (crw2 l) = crw2' l`-style equalities go through. |
| `sc_far_endpoint` | 5080 | `far_endpoint sc_N2 p = match far_endpoint N p with None=>None \| Some f => if is_wire_bound_pos c d r2 f then r2_jump f else Some (rw2'e f)`. Relates the `sc_N2` far endpoint to the `N` far endpoint (rewired by `rw2'`, or jumped over an r2 wire). The **sc_N2 / r1** mirror. |
| `sc_far_endpoint_sym` | 10081 | The **sc_N1 / r2** mirror: `far_endpoint sc_N1 p = match far_endpoint N p with ... if is_wire_bound_pos a b r1 f then r1_jump f else Some (rw1e f)`. Needed for the r2-side bridge. |
| `sc_wl_char` | 9115 | `resolve_wire_endpoint sc_N2 a b r1 n p = Some t -> exists t', comb_resolve (n+sc_bb2) p = Some t' /\ t = rw2'e t'`. Already-proved (by induction on `n`) bridge from the `sc_N2` r1-resolution to the combined resolution, with the terminal related by `rw2'e`. The template for the per-connection bridges. |
| `sc_links_N1` / `sc_links_N2` | 2902 / 2915 | `nt_links sc_N1 = map crw1 Lk1 ++ cfl1 ++ wl1`; `nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2`. Establish that the wire blocks of the single splices are exactly `wl1` / `wl2`. |
| `sc_links_N12` / `sc_links_N21` | 2932 / 2978 | Give the full link-block decompositions that isolate `cwl1s ++ ... ++ wl2p` and `cwl2s ++ ... ++ wl1p`. Confirm the block identities used by the statement. |
| `sc_perm_blocks` | 445 | The model for the final combination: `Permutation_app_head` + `Permutation_app_comm` to swap adjacent blocks. |
| `sc_ni_agents` | 455 | The model for "rename one side, permute to the other": `rewrite` the block decompositions, `rewrite map_app`, then a block-permutation lemma. |
| `comb_resolve` / `comb_walk` | 980 / 1017 | The order-independent (r1∨r2) resolution in `N`; `sc_wl_char` targets it. |
| `sc_bb1` / `sc_bb2` / `sc_cb` | 1005-1007 | Step bounds: `sc_bb1 = Ar a1 + Ar b1`, `sc_bb2 = Ar c1 + Ar d2`, `sc_cb = sc_bb1 + sc_bb2`. |
| `wire_link` / `wire_links` | WireResolve.v:105 / 159 | `wire_link N a1 a2 r cc = Some (mk_link qi qj)` where `qi,qj = resolve_wire_endpoint_ho N a1 a2 r (aa+ab) bi/bj`; `wire_links = remove_dup_links (flat_map ... (ru_conn r))`. One link per wire connection, deduplicated. |
| `resolve_wire_endpoint_ho` | WireResolve.v:70 | The hand-off-aware resolver used by `wire_link`; recursive on the step bound `n`. |
| `is_main_main_link` | Rewire.v:37 | `true` iff `l` is the `(a1,0)-(a2,0)` main link (either orientation). |
| `link_incident_wire_bound` | Boundary.v:175 | `true` iff `l` has an end at a wire-boundary port of `r`. |
| `mk_link` | Net.v:159 | Canonical orientation; idempotent (`mk_link_idempotent`). |
| `remove_dup_links` / `In_remove_dup_links` | WireResolve.v:127 / 137 | Dedup by `link_eqb`; `In`-preserving. |

Stdlib (Rocq `Permutation` / `List`): `Permutation_app`, `Permutation_app_comm`, `Permutation_app_head`, `Permutation_map`, `Permutation_trans`, `map_app`, `filter_app`, `filter_map`, `app_assoc`, `Permutation_filter`-style facts (via `filter_In` / `In_filter`).

## Proposed proof structure

### The "crossing" predicate and the partition of `wl1p`

The refined plan (lines 11163-11182) routes the proof through a **partition of `wl1p`** into a *non-crossing* part and a *crossing* part. The predicate is not yet defined; it must be added.

**Semantics.** A *crossing component* is an r1 wire connection and an r2 wire connection merged by an `(a/b)-(c/d)` link in `N`. Concretely, an r1 wire connection `cc` is *crossing* exactly when its materialized link in `N` is either the `c d` main link or incident to a `c d` wire-bound port — i.e. **exactly when it is dropped from `cwl1s`** (the negation of the `cwl1s` filter). This is the cleanest definition because it reuses the `cwl1s` filter verbatim, so the non-crossing part of `wl1p` is *by construction* the image of the same connections that feed `cwl1s`.

**Definition (to add):**
```coq
(* An r1 wire connection [cc] is "crossing" when its materialized link in [N]
   is dropped from [cwl1s] (the [c d] main link, or incident to a [c d]
   wire-bound port). This is the negation of the [cwl1s] filter. *)
Local Definition is_crossing_r1 (cc : connection A) : bool :=
  match wire_link A Ar N a b r1 cc with
  | None => false
  | Some l => is_main_main_link c d l
              || link_incident_wire_bound A Ar c d r2 l
  end.
```

**Partition blocks (to add).** Split the `wl1p` flat-map on `is_crossing_r1` *before* dedup, then dedup each half:
```coq
Local Definition wl1p_raw :=
  flat_map (fun cc : connection A =>
    match wire_link A Ar sc_N2 a b r1 cc with
    | None => nil | Some l => l :: nil end) (ru_conn r1).
Local Definition wl1p_nc := remove_dup_links (filter (fun l => negb (is_crossing_r1_of l)) wl1p_raw).
Local Definition wl1p_x  := remove_dup_links (filter (fun l => is_crossing_r1_of l)  wl1p_raw).
```
where `is_crossing_r1_of` lifts the connection-level predicate to a link (see Open Question OQ-1 for the lifting subtlety; a robust alternative is to keep the split at the *connection* level and define `wl1p_nc`/`wl1p_x` as the two `flat_map`s restricted by `is_crossing_r1`, which avoids the lifting entirely — recommended).

**Partition lemma:**
```coq
Local Lemma sc_wl_partition : Permutation wl1p (wl1p_nc ++ wl1p_x).
```
Justification: `wl1p = remove_dup_links wl1p_raw`; the two filters are complementary (`is_crossing_r1_of` / `negb`), so `wl1p_raw ~ filter P wl1p_raw ++ filter (negb P) wl1p_raw` (standard `Permutation`-over-`filter`), and `remove_dup_links` is `In`-preserving on both sides, giving the `Permutation`.

### Lemma decomposition

Ordered as they should appear in the file (all `Local`, inserted just above `sc_wl_block`):

1. **`is_crossing_r1`** (Definition) — the crossing predicate (above). *No proof.*
2. **`wl1p_nc` / `wl1p_x`** (Definitions) — the two partition halves of `wl1p`. *No proof.*
3. **`sc_wl_partition`** (Lemma) — `Permutation wl1p (wl1p_nc ++ wl1p_x)`. Justification: complementary-filter split + `In_remove_dup_links`.
4. **`bridge_r1_nc`** (Lemma) — *per-connection r1 bridge, non-crossing.* For a non-crossing r1 wire connection, the `sc_N2`-materialized link equals `canon_rename (crw2)` of the `N`-materialized link. Justification: `sc_wl_char` (relates `sc_N2` r1-resolution to `comb_resolve` with terminal `rw2'e t'`) + the fact that for a non-crossing connection the combined terminal `t'` **is** the `N` r1-resolution terminal (the r2 leg of `comb_resolve` is inert) + `bridge_ep` (turns `rw2'e` into `canon_rename ∘ crw2`).
5. **`bridge_r2_nc`** (Lemma) — *per-connection r2 bridge, non-crossing.* Mirror of (4) for r2: for a non-crossing r2 wire connection (survives the `a b` splice, i.e. feeds `cwl2s`), the `sc_N1`-materialized link equals `canon_rename (crw1')` of the `N`-materialized link. Justification: the **sc_N1 mirror of `sc_wl_char`** (must be proved — see OQ-2) + `bridge_ep`-mirror.
6. **`bridge_r2_x`** (Lemma) — *per-connection r2 bridge, crossing.* For a crossing r2 wire connection, the `sc_N1`-materialized link equals the `canon_rename` of the corresponding **crossing r1** materialized link (an element of `wl1p_x`). Justification: the crossing component contributes one link to both `wl2p` (as an r2 wire) and `wl1p_x` (as an r1 wire); the two materializations agree up to `canon_rename`. This is the genuinely new case the original `cwl_comb` plan could not handle.
7. **`sc_wl_A`** (Lemma) — *(A)* `Permutation (map canon_rename cwl1s) wl1p_nc`. Justification: `cwl1s = map crw2 (filter P wl1)`; by `Permutation_map` + `bridge_r1_nc`, `map canon_rename cwl1s ~ map (canon_rename∘crw2) (filter P wl1) ~ wl1p_nc` (the non-crossing `sc_N2` materializations).
8. **`sc_wl_B`** (Lemma) — *(B)* `Permutation (map canon_rename wl2p) (cwl2s ++ wl1p_x)`. Justification: split `wl2p` into non-crossing (→ `cwl2s` by `bridge_r2_nc`) and crossing (→ `wl1p_x` by `bridge_r2_x`); `Permutation_app`.
9. **`sc_wl_block`** (Lemma, the target) — combine: `rewrite map_app`; `apply Permutation_app` with `sc_wl_A` and `sc_wl_B`; then `Permutation_app_comm` to move `cwl2s` left and `sc_wl_partition` to fold `wl1p_nc ++ wl1p_x` back to `wl1p`.

### Dependency graph

```
is_crossing_r1 (def) ─┬─> wl1p_nc / wl1p_x (defs) ─┬─> sc_wl_partition ──────────────┐
                      │                             │                                │
                      ├─> bridge_r1_nc ────────────> sc_wl_A ────────────────────────┤
                      │        (uses sc_wl_char,    │                                │
                      │         bridge_ep)          │                                v
                      ├─> bridge_r2_nc ────────────> sc_wl_B <──────────────────  sc_wl_block
                      │        (uses sc_wl_char_sym,│         (uses bridge_r2_nc,
                      │         bridge_ep-mirror)   │          bridge_r2_x)
                      └─> bridge_r2_x ─────────────┘
                               (uses sc_wl_char + sc_wl_char_sym + bridge_ep)
```

Edges:
- `sc_wl_partition` ← `wl1p_nc`, `wl1p_x` ← `is_crossing_r1`.
- `sc_wl_A` ← `bridge_r1_nc` (+ `wl1p_nc`).
- `sc_wl_B` ← `bridge_r2_nc`, `bridge_r2_x` (+ `wl1p_x`, `cwl2s`).
- `sc_wl_block` ← `sc_wl_A`, `sc_wl_B`, `sc_wl_partition`.
- The three `bridge_*` lemmas additionally depend on the **existing** `sc_wl_char`, `sc_far_endpoint(_sym)`, `bridge_ep` (already proved) — no new mutual dependencies among the new lemmas except through the partition blocks.

### Independence marking (parallelizable)

- **Wave 1 (fully parallel, 4 workers):** `sc_wl_partition`, `bridge_r1_nc`, `bridge_r2_nc`, `bridge_r2_x`. They share only the new *definitions* (`is_crossing_r1`, `wl1p_nc`, `wl1p_x`) and the already-proved infrastructure; none depends on another Wave-1 lemma. (If the definitions are landed first by the parent, all four are disjoint.)
  - Note: `bridge_r2_nc` and `bridge_r2_x` both need the **sc_N1 mirror of `sc_wl_char`** (OQ-2). That mirror is a single shared prerequisite lemma (`sc_wl_char_sym`); it should be proved first (or assigned to the `bridge_r2_*` worker) because two Wave-1 lemmas depend on it. If it is non-trivial, treat it as a 5th Wave-1 item that gates the two r2 bridges.
- **Wave 2 (parallel, 2 workers):** `sc_wl_A` (needs `bridge_r1_nc`), `sc_wl_B` (needs `bridge_r2_nc` + `bridge_r2_x`). Disjoint.
- **Wave 3 (single):** `sc_wl_block` (needs both Wave-2 lemmas + `sc_wl_partition`). Small; the parent can finish it directly.

So the maximal parallelism is **4 → 2 → 1**. The critical path is `sc_wl_char_sym` (if new) → `bridge_r2_x` → `sc_wl_B` → `sc_wl_block`.

### Strategy per lemma (induction / case split / tactic family)

| Lemma | Strategy | Tactic family |
|---|---|---|
| `is_crossing_r1`, `wl1p_nc/x` | Definitions | — |
| `sc_wl_partition` | No induction. Complementary-filter split of `wl1p_raw`, then `In`-preservation through `remove_dup_links`. | `unfold wl1p, wire_links`; `set (P := ...)`; `rewrite filter_app`/`Permutation`-over-`filter`; `apply In_remove_dup_links`; `now Permutation` closure (`permutation_incl` / `Permutation_app`). |
| `bridge_r1_nc` | **Induction on the resolution step bound** (or reuse `sc_wl_char` directly, which is already inductive). Core: `sc_N2` r1-resolution terminal `t = rw2'e t'` with `t' = comb_resolve` terminal; for non-crossing, `t'` = the `N` r1-resolution terminal; then `bridge_ep` converts `rw2'e` to `canon_rename ∘ crw2`. | `unfold wire_link, resolve_wire_endpoint_ho`; `pose proof (sc_wl_char ...)`; `rewrite sc_far_endpoint`; `destruct (is_wire_bound_pos c d r2 ...)`; `rewrite bridge_ep`; `f_equal`; `injection`/`subst` on `mk_link`; `now reflexivity`. |
| `bridge_r2_nc` | Mirror of `bridge_r1_nc` (r1↔r2, `sc_N2`↔`sc_N1`, `rw2'e`↔`rw1e`, `sc_wl_char`↔`sc_wl_char_sym`). | Same family, mirrored: `sc_far_endpoint_sym`, `sc_wl_char_sym`, `bridge_ep`-mirror. |
| `bridge_r2_x` | **Case split on the crossing witness** (the `(a/b)-(c/d)` link that merges the component). Show the r2 materialization in `sc_N1` and the r1 materialization in `sc_N2` of the same component coincide up to `canon_rename`. Hardest lemma. | `unfold wire_link`; `pose proof (sc_wl_char ...)` + `pose proof (sc_wl_char_sym ...)`; walk the shared identification chain (`comb_walk` / `t_chain` lemmas already in the file, cf. `sc_wl_char` body lines 9190-9234); `rewrite bridge_ep`; `f_equal`; `injection`. |
| `sc_wl_A` | No induction. `Permutation_map` + the per-connection bridge + `filter`/`map` rearrangement. | `unfold cwl1s`; `apply Permutation_map` / `Permutation` closure; `rewrite bridge_r1_nc` (via `map`-level `rewrite` or `f_equal`); `filter`/`map_app` rearrangement; `now assumption`. |
| `sc_wl_B` | No induction. Split `wl2p` into nc/x halves, `Permutation_app`. | `unfold wl2p, cwl2s`; `apply Permutation_app`; `{ rewrite bridge_r2_nc; ... } { rewrite bridge_r2_x; ... }`; `filter`/`map` rearrangement. |
| `sc_wl_block` | No induction. Pure `Permutation` bookkeeping. | `rewrite map_app`; `apply Permutation_app`; `exact sc_wl_A`; `exact sc_wl_B`; `rewrite <- sc_wl_partition`; `apply Permutation_app_comm` / `Permutation_trans`. (Model: `sc_perm_blocks` + `sc_ni_agents`.) |

### Induction strategy (summary)

Only the three `bridge_*` lemmas carry induction, and only because they reason about `resolve_wire_endpoint_ho` (recursive on the step bound `n`). The recommended approach is **not** to re-induct from scratch but to **reuse `sc_wl_char`** (already inductively proved) as the engine and add a thin non-inductive layer on top that (i) identifies the combined terminal with the single-splice `N` terminal in the non-crossing case, and (ii) applies `bridge_ep`. The one genuinely new inductive piece is the **sc_N1 mirror of `sc_wl_char`** (`sc_wl_char_sym`), which is a straight mirror of the existing proof (swap r1/r2, `sc_N2`/`sc_N1`, `rw2'e`/`rw1e`, `sc_far_endpoint`/`sc_far_endpoint_sym`). Everything else (`sc_wl_partition`, `sc_wl_A`, `sc_wl_B`, `sc_wl_block`) is induction-free list/`Permutation` manipulation.

## Risks and open questions

- **OQ-1 (lifting the predicate to links).** `is_crossing_r1` is naturally a predicate on *connections*, but `wl1p` is a list of *links*. Two connections can materialize to the same link (dedup collapses them), and in principle one could be crossing while the other is not. **Recommended resolution:** define `wl1p_nc`/`wl1p_x` at the *connection* level (two `flat_map`s restricted by `is_crossing_r1`), not by filtering the link list. This sidesteps the lifting entirely and keeps the partition exact. If a link-level predicate is preferred for a cleaner `filter`, one must first prove that the crossing status is well-defined on materialized links (i.e. two connections with the same `N`-materialized link have the same crossing status) — an extra lemma, avoid if possible.
- **OQ-2 (missing sc_N1 mirror of `sc_wl_char`).** The plan names `sc_far_endpoint_sym` (exists, line 10081) but **`sc_wl_char_sym` does not exist** — the comment at line 11181 explicitly says the `sc_wl_char_sym` mirror "was removed as dead code (never used; sole cause of a red build)." The r2-side bridges (`bridge_r2_nc`, `bridge_r2_x`) need it. It must be **re-introduced** (proved, this time actually used). Risk: it is a substantial mirror of a ~100-line inductive proof; budget accordingly. This is the single largest new proof in the decomposition.
- **OQ-3 (the crossing case `bridge_r2_x` is the crux).** The original `cwl_comb` plan failed precisely because a single-splice resolution terminal can be a *hand-off*-bound port of the other rule (probe note `tasks/proof_notes/59/S4/probe-wire-bridge.md`). `bridge_r2_x` must show the r2-in-`sc_N1` and r1-in-`sc_N2` materializations of a crossing component agree up to `canon_rename`. This is where the proof can get stuck; it is the prime candidate for a Phase-3 global analysis if a worker reports Blocked.
- **OQ-4 (multiplicity / dedup).** The whole argument is a *multiset* (Permutation) argument. The cross-dedup concern flagged in the `cwl_comb` comment (lines 11135-11144) resurfaces: a crossing component contributes one link to both `wl2p` and `wl1p_x`, and the partition must ensure it is counted exactly once on each side. The connection-level partition (OQ-1 recommendation) handles this, but the `Permutation` closure in `sc_wl_B` must be checked for no double-counting.
- **OQ-5 (statement immutability).** Per the Worker protocol, the header `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)` is fixed. All new material is *auxiliary* (definitions + local lemmas) placed above it; none of it may require touching the statement.

## Recommendation

Top-3 recommended next steps:

1. **Land the scaffolding first (parent, no worker):** add the `is_crossing_r1` definition and the connection-level `wl1p_nc`/`wl1p_x` definitions, and prove `sc_wl_partition`. This is small, induction-free, and unblocks all four Wave-1 workers with disjoint assignments. Resolve OQ-1 here by choosing the connection-level split.
2. **Prove `sc_wl_char_sym` (the sc_N1 mirror of `sc_wl_char`) as a gated prerequisite** (OQ-2) — assign it to the worker that also takes `bridge_r2_nc`/`bridge_r2_x`, since both depend on it. It is the largest single new proof and the critical path.
3. **Dispatch Wave 1 in parallel** (`sc_wl_partition` if not done, `bridge_r1_nc`, `bridge_r2_nc`, `bridge_r2_x`) in isolated worktrees, then Wave 2 (`sc_wl_A`, `sc_wl_B`), then the parent closes `sc_wl_block` (Wave 3, ~10 lines of `Permutation` bookkeeping modeled on `sc_perm_blocks`/`sc_ni_agents`). Treat `bridge_r2_x` (OQ-3) as the watch-item for escalation to Phase-3 global analysis.
