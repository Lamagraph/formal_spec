# Proof Structure Analysis — S1: walk-level cross-resolution commutation (#93 crux) (lens: Infrastructure)

**Repo:** `/home/gsv/Projects/LamaGraph/formal_spec-innet69` · branch `feature/67-lambda-roundtrip`
**File:** `src/INet/Commutation.v` (11 449 lines, `Section Commutation` opened at :62)
**Build state:** `_build/default/src/INet/Commutation.vo` present (compiled green). The only
`Admitted` in scope is the target `sc_wl_block` (:11389).
**Method:** read-only static analysis + rocq-mcp `Compute` probes on the concrete crossing
witness (`(\x. x x) ((\y. y) (\z. z))`, `src/LambdaCalculus/Examples.v` `cross_*`).

> **Prior art.** Four-lens analyses of the *parent* lemma `sc_wl_block` exist at
> `tasks/proof_notes/91/S15/analysis-{1..4}.md` and (older placement, `Rewrite.v`) at
> `tasks/proof_notes/59/S4/`. The #93 crux is the single fact those analyses identified as
> blocking: the **walk-level cross-resolution commutation** that `bridge_r2_x` (the crossing
> bridge) reduces to. This report focuses on that fact and catalogs the infrastructure it
> builds on. The 2026-12-18 counterexample in `59/S4/crossing-analysis.md` ("sc_wl_block is
> FALSE") was killed by the model fix `7c7bd9c` (2026-12-21: `wire_link`/`r1res`/`r2res` now
> use the hand-off-aware `resolve_wire_endpoint_ho`); the statement is TRUE under the current
> model, and the concrete witness below confirms it.

## Statement

### The crux, pinned down (with a correction to the task sketch)

The task sketch is:

```
resolve_wire_endpoint_ho A Ar sc_N1 c d r2 <bound> (r1_jump f)
  ≈ canon_rename (resolve_wire_endpoint_ho A Ar sc_N2 a b r1 <bound> (wire_partner_of A Ar a b r1 f))
```

**This sketch is off by one wire-partner hop on the RHS.** The `Compute` probe on the
concrete witness (below) shows the correct port-level correspondence is:

```
(C1)  r2res_sc_N1 (r1_jump f)        =  canon_rename_port (r1res_sc_N2 f)
(C2)  r2res_sc_N1 (wp_r2 (r1_jump f)) =  canon_rename_port (r1res_sc_N2 (wp_r1 f))
```

where `r2res_sc_N1 p := resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p`,
`r1res_sc_N2 p := resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p`,
`r1_jump f := r1res_N (wp_r1 f)` (the resolved external endpoint of the other side of the
r1 wire containing `f`), `wp_r1`/`wp_r2` are `wire_partner_of` for `r1`/`r2`, and
`canon_rename_port t := (comm_map sc_M sc_M1 sc_M2 (fst t), snd t)` (the `comm_map`
renaming applied to a single port; `canon_rename` on a link is `mk_link` of the two
`canon_rename_port` endpoints).

The sketch's RHS `r1res_sc_N2 (wp_r1 f)` is the **second** endpoint's image (C2's RHS), but
the sketch's LHS `r2res_sc_N1 (r1_jump f)` is the **first** endpoint's image (C1's LHS) — it
mixes the two correspondences. C1 and C2 are the two endpoint projections of the single
link-level fact `bridge_r2_x`:

```
bridge_r2_x (link-level):
  wire_link A Ar sc_N1 c d r2 cc2  =  canon_rename (wire_link A Ar sc_N2 a b r1 cc1)
```

for the crossing r2 connection `cc2` and the crossing r1 connection `cc1` of the same
crossing component. C1 + C2 (applied to the two boundary ports of `cc2`/`cc1`) +
`wire_link_Some_char` + `mk_link` canonicity give `bridge_r2_x`.

### Exact Rocq signature to be proved (the walk-level lemma)

A `Local Lemma` in `Section Commutation`, above `bridge_r2_x`/`sc_wl_block`. The crossing
component is an r1 wire connection `cc1` (boundary ports `bi, bj`) and an r2 wire connection
`cc2` (boundary ports `ci, cj`) merged by an `(a/b)`–`(c/d)` link in `N`. Let `f` be the
r1-wire-bound port of `cc1` whose r1-jump lands on an r2-wire-bound port (the crossing):

```coq
(* [cross_resolve_comm] — the walk-level cross-resolution commutation (#93 crux).
   The [r2] resolution in [sc_N1] of the [r1]-jumped port [r1_jump f] equals the
   [comm_map]-renamed [r1] resolution in [sc_N2] of [f]. *)
Local Lemma cross_resolve_comm (f t : port_ref)
      (Hf   : is_wire_bound_pos A Ar a b r1 f = true)
      (Hjump: r1_jump f <> None)
      (Hcross : is_wire_bound_pos A Ar c d r2 (match r1_jump f with Some x => x | None => f end) = true)
      (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f = Some t) :
  resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 (match r1_jump f with Some x => x | None => f end)
    = Some (comm_map sc_M sc_M1 sc_M2 (fst t), snd t).
```

(The `match r1_jump f` is a readability device; in the proof `Hjump` lets one `destruct
(r1_jump f) as [j|]` and work with `j` directly. The wire-partner extension (C2) is a
corollary: apply `cross_resolve_comm` to `wp_r1 f` — or, more economically, derive it from
C1 + `r2_partner_resolves` + the wire-partner involution, since `wp_r2 (r1_jump f)` is the
r2 partner of the crossing port and `wp_r1 f` is the r1 partner of `f`.)

**Premises to confirm by probe before committing (open, see Risks):**
- `Hcross` (the r1-jump is r2-wire-bound) is the *crossing* discriminator; the non-crossing
  case is handled by the already-planned `bridge_r1_nc`/`bridge_r2_nc` and does not need
  this lemma.
- The resolution-existence premise `Hres` (the `sc_N2` r1-resolution of `f` is `Some t`)
  must be available at the call site; it follows from `wire_link_Some_char` on `cc1` in
  `sc_N2` (the `wl1p` element exists for a live crossing component).
- The hand-off case: when `t` is a fresh hand-off target of `r1` (not a port of `N`), the
  RHS is `Some (fresh_id A sc_N2 i, p)` and the LHS must compute to the `sc_N1`-freshened
  counterpart; `comm_map` performs exactly that base shift (`cm_fresh1`). The concrete
  witness has no hand-offs (both rules are `rule_a_a`, wires only), so the hand-off branch
  is validated by the existing `bridge_ep_r1`/`cm_fresh1` infrastructure, not by the probe.

### Concrete witness (validated by `Compute`, Rocq 9.3)

`N0 = encode (App (Abs (App (Ref 0) (Ref 0))) (App (Abs (Ref 0)) (Abs (Ref 0))))`
(`(\x. x x) ((\y. y) (\z. z))`), `a b = 6 0` (outer redex, `r1 = rule_a_a`),
`c d = 5 3` (inner redex, `r2 = rule_a_a`), `sc_N1 = raw_splice N0 6 0 rule_a_a`,
`sc_N2 = raw_splice N0 5 3 rule_a_a`, `bb = 2` (both rules have boundary size 2).

Computed (`vm_compute`):

| quantity | value |
|---|---|
| `wl1`  (r1 wire in `N`)   | `[(1,0)–(5,1)]` |
| `wl2`  (r2 wire in `N`)   | `[(4,0)–(6,2)]` |
| `wl1p` (r1 wire in `sc_N2`) | `[(1,0)–(4,0)]` |
| `wl2p` (r2 wire in `sc_N1`) | `[(1,0)–(4,0)]` |
| `r1res_N (6,2)` / `r1res_N (0,2)` | `(5,1)` / `(1,0)` |
| `r2res_N (5,1)` / `r2res_N (3,1)` | `(6,2)` / `(4,0)` |
| `r1res_sc_N2 (6,2)` / `r1res_sc_N2 (0,2)` | `(4,0)` / `(1,0)` |
| `r2res_sc_N1 (5,1)` / `r2res_sc_N1 (3,1)` | `(1,0)` / `(4,0)` |
| `is_wire_bound_pos r2 (5,1)` | `true` |
| `is_wire_bound_pos r1/r2 (1,0)`, `(4,0)` | `false` / `false` |

The crossing component: the r1 wire `(6,2)–(0,2)` and the r2 wire `(5,1)–(3,1)` are merged
by the `(a/b)`–`(c/d)` link — `r1res_N (6,2) = (5,1)` (an r2-wire-bound port) and
`r2res_N (5,1) = (6,2)` (an r1-wire-bound port). Taking `f = (0,2)` (the r1 partner of the
crossing port `(6,2)`), `r1_jump f = r1res_N (6,2) = (5,1)`:

- **(C1)** `r2res_sc_N1 (r1_jump f) = r2res_sc_N1 (5,1) = (1,0) = r1res_sc_N2 (0,2) = r1res_sc_N2 f`. ✓
- **(C2)** `r2res_sc_N1 (wp_r2 (r1_jump f)) = r2res_sc_N1 (3,1) = (4,0) = r1res_sc_N2 (6,2) = r1res_sc_N2 (wp_r1 f)`. ✓

Both orders materialize the **same** link `(1,0)–(4,0)` (`wl1p = wl2p = [(1,0)–(4,0)]`), and
the terminals `(1,0)`, `(4,0)` are ports of `N` (not fresh, not wire-bound), so
`canon_rename_port` is the identity here and the equality is exact. This is the witness that
`bridge_r2_x` must capture: `canon_rename (wl2p element) = wl1p element`.

## Landscape

All items in `src/INet/Commutation.v` unless noted. "Live" = referenced by a proved lemma
that is itself live; "quasi-dead" = proved but currently referenced only by siblings in the
same (not-yet-attached) toolchain island.

### A. Resolution machinery (the walk engine) — `ResolveWalk.v` + `WireResolve.v`

| Name | Loc | One-line relevance |
|---|---|---|
| `resolve_wire_endpoint_ho` | WireResolve.v:70 | The hand-off-aware resolver (recursive on step bound `n`); the currency of `r1res`/`r2res`/`r1_jump`/`r2_jump` and of `wire_link`. **The function the lemma is about.** |
| `resolve_wire_endpoint` | WireResolve.v:47 | The non-hand-off resolver; `sc_wl_char` and `sc_walk` use it. |
| `t_step` / `t_chain` / `t_last` | ResolveWalk.v:50/63/115 | The identification step and the chain-of-boundary-ports inductive; the walk-level currency. `t_step b = wire_partner_of (far_endpoint b)` when `far_endpoint b` is a bound port. |
| `resolve_ho_gives_t_chain` | ResolveWalk.v:333 | `resolve_ho n b = Some q -> exists tl bterm, t_chain b (b::tl) /\ t_last = bterm /\ (plain \/ handoff terminal)`. **Extracts the walk from a resolution** — the entry point for any walk-level argument. |
| `far_endpoint_same_far_eq` | ResolveWalk.v:87 | Two ports with the same far endpoint are equal (needs `Hwf`). Collapses two walks that end at the same far endpoint to a common terminal. |
| `t_chain_common_terminal` | ResolveWalk.v:1261 | Two `t_chain`s with the same terminal intersect: one start lies on the other's walk. **The "one walk contains the other" fact** the mirror argument needs. |
| `t_step_mirror_reach` | ResolveWalk.v:1427 | Mirroring a `t_chain` across the wire involution: if `v` is on the walk from `u`, the partners `pu, pv` satisfy `t_chain pv l' /\ In pu l'`. **The wire-mirror reach fact.** |
| `t_chain_on_resolves_ho` | ResolveWalk.v:1998 | Forward propagation: `x` on the walk from `y`, `resolve n y = Some q -> resolve n x = Some q`. |
| `t_chain_reach_terminating` | ResolveWalk.v:2866 | If the walk from `fp` reaches `bj` and the walk from `bj` terminates at `t`, the walk from `fp` terminates at the same `t`. **Reverse-propagation glue.** |
| `t_chain_terminating_len_bound` | ResolveWalk.v:2647 | A terminating walk from a wire-bound port has length `<= aa+ab` (the `conn_valid` bound). |
| `t_chain_terminating_resolves_ho` | ResolveWalk.v:2758 | A terminating walk to a **plain** terminal within `n` steps computes to `Some q`. |
| `t_chain_terminating_resolves_ho_handoff` | ResolveWalk.v:2806 | Mirror for a **hand-off** terminal: computes to `Some (freshen_pr A N p)`. (Added in S14 for `r2_partner_resolves`.) |
| `t_chain_elems_wire_bound` / `wire_bound_implies_bound` / `wire_bound_pos_has_partner` | ResolveWalk.v:1769/1793/1742 | Walk-element wire-boundness, wire-bound ⇒ bound, wire-bound ⇒ has partner. |
| `wire_partner_inj` / `wire_partner_distinct` / `wire_partner_preserves_wire_bound` | ResolveWalk.v:152/591 / (Commutation) | The wire partner is a partial involution (matching); preserves wire-boundness. |

**Reuse verdict:** the entire `t_chain` machinery is **generic over `(N, a1 a2, r)`** — it
works for any net and any single rule. It is the ready-made engine for a walk-level
induction. The crux lemma's induction is on a *combined* walk (r1 ∨ r2), so the single-rule
`t_chain` lemmas are used **per-leg** (the r1-leg in `sc_N2`, the r2-leg in `sc_N1`), not
directly on the combined walk.

### B. The N-level wire-partner congruence (the base fact) — `Commutation.v`

| Name | Loc | One-line relevance |
|---|---|---|
| `r2_partner_resolves` | :4931 | **The S14 congruence.** If `f, bi` are `r`-wire-bound ports of `N` resolving (ho) to the same `qi`, and `bi`'s partner `bj` resolves to `qj`, then `f`'s partner `fp` resolves to `qj` (needs `~ is_fresh_handoff_target qi`). Proved by the mirror argument (`resolve_ho_gives_t_chain` + `far_endpoint_same_far_eq` + `t_chain_common_terminal` + `t_step_mirror_reach` + `t_chain_on_resolves_ho` / `t_chain_reach_terminating` + `t_chain_terminating_resolves_ho(_handoff)`). **This is the base congruence the crux lemma composes** — but it is **N-resolution-only** (all four resolutions are in `N`), so it does not directly relate the `sc_N1`/`sc_N2` resolutions. |
| `r1_jump_Some_char` / `r2_jump_Some_char` | :6040 / :6026 | `r*_jump f = Some e -> exists f', wp_r* f = Some f' /\ r*res f' = Some e`. Unpacks the jump to partner + resolution. |
| `sc_f_not_r1wb` (+ mirror) | :5997 | An r2-wire-bound port is not r1-wire-bound (and vice versa, by `Hdisj`). Makes the crossing/non-crossing partition a true dichotomy. |

### C. The pointwise far-endpoint bridges (the "I3 mirrors") — `Commutation.v`

| Name | Loc | One-line relevance |
|---|---|---|
| `sc_far_endpoint` | :5080 | `far_endpoint sc_N2 p = match far_endpoint N p with None=>None \| Some f => if is_wire_bound_pos c d r2 f then r2_jump f else Some (rw2'e f)`. **One step of the `sc_N2` r1-walk, expressed in `N`-coordinates** (the non-crossing branch is `rw2'e`, the crossing branch is `r2_jump`). |
| `sc_far_endpoint_sym` | :10081 | The `sc_N1` mirror: `far_endpoint sc_N1 p = … if is_wire_bound_pos a b r1 f then r1_jump f else Some (rw1e f)`. **One step of the `sc_N1` r2-walk, in `N`-coordinates.** (910-line proof; currently quasi-dead — the crux lemma is what makes it live.) |
| `sc_wl_char` | :9115 | `resolve sc_N2 a b r1 n p = Some t -> exists t', comb_resolve (n+sc_bb2) p = Some t' /\ t = rw2'e t'`. The already-proved (by induction on `n`) bridge from the `sc_N2` r1-resolution to the **combined** resolution. **The tactic template** for the crux lemma (induction on the step bound, case-split on `far_endpoint` then `is_wire_bound_pos`). Its `sc_N1`/r2 mirror (`sc_wl_char_sym`) was removed as dead code and is **not** needed if the crux lemma is stated directly in `sc_N1`/`sc_N2` coordinates. |
| `comb_resolve` / `comb_walk` / `comb_next` | :980 / :1017 / ( nearby) | The order-independent (r1 ∨ r2) resolution in `N` and its walk-list counterpart. The **combined walk** the crux lemma inducts on. Currently quasi-dead (the `cwl_comb` strategy was refuted by `probe-wire-bridge.md`), but `comb_walk` is the natural induction spine for the crux lemma. |
| `comb_walk_reaches_last` / `comb_walk_head` | :1042 / :1091 | A `Some` combined resolution means the walk list ends at a non-wire-bound terminal; a non-empty walk starts at its start port. |

### D. Splice / rewire / renaming machinery — `Commutation.v` + `Shift.v` + `Rewire.v` + `RawSplice.v`

| Name | Loc | One-line relevance |
|---|---|---|
| `sc_N1`/`sc_N2`/`sc_N12`/`sc_N21` | :101–104 | The single/double splices (r1-first / r2-first). |
| `sc_bb1`/`sc_bb2`/`sc_cb` | :1005–1007 | Step bounds: `sc_bb1 = Ar a1 + Ar b1`, `sc_bb2 = Ar c1 + Ar d2`, `sc_cb = sc_bb1 + sc_bb2`. The crux lemma uses `sc_bb1`/`sc_bb2`. |
| `rw1`/`rw2`/`rw1'`/`rw2'` (link) and `rw1e`/`rw2e`/`rw1'e`/`rw2'e` (endpoint) | :887–890 / :3131–3134 | The four rewire maps (by `r1`/`r2`, relative to `N`/`sc_N1`/`sc_N2`). `rw2'e`/`rw1e` appear in `sc_far_endpoint(_sym)`. |
| `crw1`/`crw2`/`crw1'`/`crw2'` | :953–956 | The canonicalizing rewire maps (`mk_link` of the rewired endpoints). |
| `comm_map` | Shift.v:52 | The `sc_N12 → sc_N21` agent renaming: identity on the common block, shift on the r1-fresh block, shift on the r2-fresh block. **The `canon_rename_port` map.** |
| `cm_id` / `cm_r1` / `cm_r2` | :159 / :167 / :183 | `comm_map` is the identity on `x <= min sc_M sc_M1`, shifts the r1-fresh block by `sc_M2 - sc_M`, shifts the r2-fresh block by `sc_M - sc_M1`. |
| `cm_fresh1` / `cm_fresh2p` | :3027 / :3085 | `comm_map (fresh_id A N x) = fresh_id A sc_N2 x` / `comm_map (fresh_id A sc_N1 x) = fresh_id A N x`. **The freshening-base shift facts** (the hand-off branch of the crux lemma). |
| `cm_fixes_cd` / `cm_fixes_agent` | :10991 / :11015 | `comm_map` fixes `c`/`d` and fixes any surviving `N`-agent id outside `a b c d`. **The "terminal is a port of N ⇒ fixed" fact** (the plain branch of the crux lemma). |
| `canon_rename` / `cm_pair_link` | :877–884 | The link-level renaming (`mk_link` of the two `comm_map`-renamed endpoints). `canon_rename_port` is its single-port projection. |
| `canon_rename_mk_link` | :9950 | `canon_rename (mk_link e1 e2) = mk_link (canon_rename_port e1) (canon_rename_port e2)`. Pushes `canon_rename` through `mk_link` for endpoint-level arguments. |
| `bridge_ep` | :11033 | `(comm_map (fst (rw2e e)), snd (rw2e e)) = rw2'e e` for `e` a port of `N` outside `a b`. **`canon_rename` commutes with the r2 rewire** (undoes the freshening-base shift). |
| `bridge_ep_r1` | :11151 | The r1 mirror: `(comm_map (fst (rw1e e)), snd (rw1e e)) = rw1'e e` for `e` outside `c d` (needs `a <= sc_M1 /\ b <= sc_M1`). **Proved in S15 (commit `cf076f0`)** — the r1-side rewire bridge the crux lemma's hand-off branch needs. |
| `raw_splice` / `splice_links` / `splice_agents` | RawSplice.v:82/54/32 | The splice construction: drop the main–main + wire-boundary links, rewire the rest, append fresh + wire-materialized links. |
| `rewire_endpoint` / `rewire_link` / `rewire_at_bound` | Rewire.v:78/93/55 | The endpoint rewire (hand-off ⇒ freshened RHS port; wire ⇒ no-op). |
| `sc_links_N1`/`sc_N2`/`sc_N12`/`sc_N21` | :2902/2915/2932/2978 | The link-block decompositions (`nt_links sc_N* = kept ++ fresh ++ wire`). The entry point for decomposing a spliced-net link against its three blocks (exactly how `sc_far_endpoint(_sym)` is proved). |

### E. Wire-link characterization — `WireResolve.v` + `WireResolveProps.v` + `ResolveWalk.v`

| Name | Loc | One-line relevance |
|---|---|---|
| `wire_link` / `wire_links` | WireResolve.v:105/159 | `wire_link N a1 a2 r cc = Some (mk_link qi qj)` where `qi, qj = resolve_ho (aa+ab) bi/bj`; `wire_links = remove_dup_links (flat_map … (ru_conn r))`. **The materialized wire link** the crux lemma's link-level corollary (`bridge_r2_x`) is about. |
| `wire_link_Some_char` | WireResolveProps.v:824 | `wire_link … cc = Some l -> exists i j qi qj, wire_positions cc = Some (i,j) /\ resolve bi = Some qi /\ resolve bj = Some qj /\ l = mk_link qi qj`. **Unpacks a materialized link to its two endpoint resolutions** — the bridge from the port-level crux lemma to the link-level `bridge_r2_x`. |
| `wire_link_canonical` | WireResolve.v:170 | Every materialized wire link is in `mk_link` orientation. |
| `wire_link_ends_distinct` / `wire_links_disjoint_ends` | ResolveWalk.v:1075/2929 | Distinct wire links have disjoint ends (multiplicity control for the dedup argument). |
| `wl1_ends_in_N` / `wl2_ends_in_N` | :4399 / :4354 | An end of a materialized wire link of `N` is a link-end of `N` (or a fresh hand-off target). Pins the endpoints to ports of `N` (the `has_agent A N (fst e)` premise `bridge_ep(_r1)` needs). |
| `In_remove_dup_links` / `In_In_remove_dup_links` | WireResolve.v:137 / WireResolveProps.v:101 | Dedup inversion (`In x (remove_dup_links ls) -> In x ls` and the converse under `NoDup`). |
| `remove_dup_links_permutation` | HalfSwap.v:1548 | `Permutation l1 l2 -> Permutation (remove_dup_links l1) (remove_dup_links l2)`. Lifts a pre-dedup `Permutation` through `remove_dup_links`. |
| `remove_dup_links_map_perm` | Rewrite.v:2421 | Dedup commutes with an injective map up to permutation. **Currently `Local` in `Rewrite.v` and inaccessible from `Commutation.v`** (importing `Rewrite` would cycle) — see Risks. |

### F. Disjointness / wire-boundary facts — `Commutation.v`

| Name | Loc | One-line relevance |
|---|---|---|
| `sc_f_not_r1wb` (+ mirror) | :5997 | r2-wire-bound ⇒ not r1-wire-bound (by `Hdisj`). The crossing/non-crossing dichotomy. |
| `rewire_endpoint_pres_wb_ab_cd` / `rewire_endpoint_pres_wb_cd_ab` | :1364 / :1450 | Rewiring by one rule preserves the other rule's wire-boundary test. Lets the `P_cd`/`P_ab` filters be pushed past the rewire maps. |
| `rw2'e_inj` / `rw1e_inj` | :4152 / :4172 | `rw*'e x = p /\ fst p <= max_agent_id N -> x = p`. The rewire is injective on non-fresh ports (multiplicity control). |
| `rewire_endpoint_char` | :4114 | `rewire_endpoint e = e \/ exists pr, … = freshen_pr pr`. The fixed-vs-freshened dichotomy. |
| `is_wire_bound_pos_cd` / `is_wire_bound_pos_None(_r1)` | :4606 / :4582 / :4594 | A wire-bound port is a `c d` (resp. `a b`) port; out-of-range ⇒ not wire-bound. |

### G. List / Permutation utilities — Stdlib (imported at :23) + in-file

`Permutation_refl/sym/trans/in/app/app_comm/app_middle/app_head/cons_app/map/NoDup`
(Stdlib.Sorting.Permutation), `map_app`, `filter_app`, `filter_fusion_link` (:2387),
`filter_comm_link` (:2502), `map_ptw_link` (:2041), `perm_interleave` (:11399). All already
exercised in-file by `sc_ni_links` and the `canon_*` lemmas.

### H. The crossing scaffolding (already landed for S15) — `Commutation.v`

| Name | Loc | One-line relevance |
|---|---|---|
| `is_crossing_r1_conn` | :11347 | An r1 wire connection is "crossing" when its `N`-materialized link is dropped from `cwl1s` (the `c d` main link, or incident to a `c d` wire-bound port). **The crossing predicate** (connection-level). |
| `wl1p_raw_nc` / `wl1p_raw_x` / `wl1p_nc` / `wl1p_x` | :11355–11368 | The connection-level partition of `wl1p` by crossing status (two `flat_map`s restricted by `is_crossing_r1_conn`, each deduped). **The partition blocks** `bridge_r2_x` feeds. |
| `sc_wl_block` | :11389 | The target `Admitted`: `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)`. Consumes `bridge_r2_x` (via `sc_wl_B`). |

### I. The `t_chain`-based proof pattern (the template) — `r2_partner_resolves` body

The S14 proof of `r2_partner_resolves` (:4944–5072) is the **worked template** for a
walk-level congruence. Its structure (verified against the body):

1. `resolve_ho_gives_t_chain` on the two known resolutions → extract the two `t_chain`s + terminals.
2. Kill the hand-off terminal disjunct (`Hnot_fresh`) → both terminals plain.
3. `far_endpoint_same_far_eq` → the two terminals are equal.
4. `t_chain_common_terminal` → one start lies on the other's walk (FWD / REV cases).
5. **FWD:** `t_step_mirror_reach` (mirror the containing walk across the wires) → a `t_chain`
   from the partner containing the other partner → `t_chain_on_resolves_ho` (forward propagation).
6. **REV:** `t_step_mirror_reach` → a `t_chain` from the goal-start containing the known-start →
   `t_chain_reach_terminating` (shared terminal) + `t_chain_terminating_len_bound` +
   `t_chain_terminating_resolves_ho(_handoff)` (the terminating walk computes to the terminal value).

The crux lemma reuses steps 1–4 **per-leg** (the r1-leg in `sc_N2`, the r2-leg in `sc_N1`) and
replaces step 5–6's single-rule propagation with the **cross-rule** step: the `sc_N2` r1-walk's
crossing step (an `r2_jump`, by `sc_far_endpoint`) is matched against the `sc_N1` r2-walk's
corresponding step (an `r1_jump`, by `sc_far_endpoint_sym`), with `r2_partner_resolves` (N-level)
as the base congruence that identifies the two legs' terminals.

## Proposed proof structure

### Lemma decomposition

The crux is a **single** walk-level lemma (`cross_resolve_comm`) plus a thin link-level
corollary (`bridge_r2_x`). No further decomposition is needed for the crux itself; the
surrounding S15 lemmas (`sc_wl_partition`, `bridge_r1_nc`, `bridge_r2_nc`, `sc_wl_A`,
`sc_wl_B`) are already planned and are **not** part of this subtask.

| # | Name | Statement (sketch) | Justification | Status |
|---|------|--------------------|---------------|--------|
| 1 | `cross_resolve_comm` | (C1) `r2res_sc_N1 (r1_jump f) = canon_rename_port (r1res_sc_N2 f)` for `f` r1-wire-bound with `r1_jump f` r2-wire-bound | **The crux.** Induction on the combined walk (`comb_walk` in `N`), case-split on the step kind (r1-leg / r2-leg / terminal); `sc_far_endpoint(_sym)` for the one-step bridge, `r2_partner_resolves` (N-level) as the base congruence, `cm_fresh1`/`cm_fixes_agent` for the terminal (hand-off / plain). | **NEW** (the subtask) |
| 2 | `cross_resolve_comm_wp` | (C2) `r2res_sc_N1 (wp_r2 (r1_jump f)) = canon_rename_port (r1res_sc_N2 (wp_r1 f))` | Corollary of (1) + `r2_partner_resolves` + the wire-partner involution (`wp_r2 (r1_jump f)` is the r2 partner of the crossing port, `wp_r1 f` the r1 partner of `f`); or a direct mirror of (1). | **NEW** (thin, follows from 1) |
| 3 | `bridge_r2_x` | `wire_link sc_N1 c d r2 cc2 = canon_rename (wire_link sc_N2 a b r1 cc1)` for the crossing `cc2`/`cc1` of one component | `wire_link_Some_char` on both sides + (1)+(2) on the two boundary ports + `canon_rename_mk_link` + `mk_link` canonicity. | **NEW** (thin, follows from 1+2) — *unblocks `sc_wl_B`* |

### Dependency graph

```
  existing (proved):
    sc_far_endpoint, sc_far_endpoint_sym, r2_partner_resolves,
    resolve_ho_gives_t_chain, t_chain_* (ResolveWalk.v),
    cm_fresh1, cm_fixes_agent, bridge_ep_r1,
    wire_link_Some_char, canon_rename_mk_link, is_crossing_r1_conn
            |
            v
   (1) cross_resolve_comm  <────────────── the crux (induction on comb_walk)
            |
            +----> (2) cross_resolve_comm_wp  (corollary)
            |
            +----> (3) bridge_r2_x  (corollary, via wire_link_Some_char)
                          |
                          v
                 sc_wl_B  (S15, already planned)  -->  sc_wl_block
```

### Independence marking

- **(1) is the only substantive proof**; (2) and (3) are thin corollaries that follow
  immediately once (1) lands. There is no meaningful parallelism *within* this subtask —
  it is a single critical-path lemma. (The S15 parallelism is *around* it: `sc_wl_partition`,
  `bridge_r1_nc`, `bridge_r2_nc` are independent of (1) and can proceed in parallel.)
- (1) and the S15 lemmas `bridge_r1_nc`/`bridge_r2_nc`/`sc_wl_partition` are **mutually
  independent** (disjoint endpoint cases: crossing vs non-crossing) and can be proved in
  parallel by separate workers in separate worktrees.

### Strategy per lemma

| Lemma | Strategy | Tactic family |
|-------|----------|---------------|
| (1) `cross_resolve_comm` | **Induction on the combined walk** (`comb_walk n p` in `N`, or equivalently on the step bound `n` à la `sc_wl_char`). The induction hypothesis relates `r2res_sc_N1` and `canon_rename_port ∘ r1res_sc_N2` at the *next* port of the combined walk; the step case matches the two legs: (a) **r1-leg step** — the `sc_N2` r1-walk steps via an r1 wire; by `sc_far_endpoint` the `sc_N2` far-endpoint is `rw2'e` (non-crossing) or `r2_jump` (crossing); the `sc_N1` r2-walk at the corresponding port is related by `sc_far_endpoint_sym`; (b) **r2-leg step** — symmetric; (c) **terminal** — the combined walk stops at a non-wire-bound port `t`; the plain branch closes by `cm_fixes_agent` (terminal is a port of `N`), the hand-off branch by `cm_fresh1` (terminal is a fresh hand-off target). The **base congruence** that identifies the two legs' terminals at a crossing is `r2_partner_resolves` (N-level), applied to the r2-wire-bound crossing port and its r2 partner. | `induction` (on `comb_walk` / step bound), `destruct (far_endpoint …)`, `destruct (is_wire_bound_pos …)`, `pose proof (sc_far_endpoint(_sym) …)`, `pose proof (r2_partner_resolves …)`, `rewrite cm_fresh1 / cm_fixes_agent`, `f_equal`, `injection`/`subst` on `port_ref`. Template: `sc_wl_char` body (:9119+) and `r2_partner_resolves` body (:4944+). |
| (2) `cross_resolve_comm_wp` | Corollary: apply (1) to `wp_r1 f` (the r1 partner), using `wp_r2 (r1_jump f) = r1_jump (wp_r1 f)` (the wire-partner involution + `r1_jump_Some_char`); or derive directly from (1) + `r2_partner_resolves`. | `apply cross_resolve_comm`, `rewrite r1_jump_Some_char`, `wire_partner_inj`. |
| (3) `bridge_r2_x` | `wire_link_Some_char` on `cc2` (in `sc_N1`) and `cc1` (in `sc_N2`) to unpack both materialized links to their two endpoint resolutions; apply (1)+(2) to the two boundary-port pairs; `canon_rename_mk_link` + `wire_link_canonical` to reassemble the `mk_link`. | `pose proof (wire_link_Some_char …)`, `apply cross_resolve_comm(_wp)`, `rewrite canon_rename_mk_link`, `f_equal`, `reflexivity`. |

### The induction spine (the crux of the crux)

The suggested direction (induction on the combined walk using `sc_far_endpoint_sym` +
`sc_far_endpoint` + `r2_partner_resolves`) is **sound and is the right spine**, with one
critical refinement:

- The combined walk `comb_walk` in `N` alternates r1-legs and r2-legs. The induction
  hypothesis must relate the **partial** resolutions: after `k` combined steps, the
  `sc_N2` r1-walk and the `sc_N1` r2-walk have each consumed their respective legs, and their
  current ports are related by `canon_rename_port`.
- The **crossing step** is where the two legs desynchronize: the `sc_N2` r1-walk takes an
  `r2_jump` (by `sc_far_endpoint`, the crossing branch) while the `sc_N1` r2-walk takes an
  `r1_jump` (by `sc_far_endpoint_sym`, the crossing branch). These two jumps land on ports
  that are related by `r2_partner_resolves` (N-level) — **this is the base congruence**.
- The **crux difficulty** (from Worker D's report, Revision 3): the `sc_N1` r2-walk can
  terminate at an **r1-wire-bound but not r2-wire-bound** `N`-terminal. At such a terminal
  there is no r2-wire-bound port to feed `r2_partner_resolves`. The resolution: at that
  terminal the `sc_N2` r1-walk has *already* jumped over the r1 wire (its current port is
  past the crossing), so the two walks are related by the induction hypothesis directly —
  the terminal case closes by `cm_fixes_agent`/`cm_fresh1` **without** invoking
  `r2_partner_resolves`. The `r2_partner_resolves` congruence is only needed at *internal*
  crossing steps (where both legs are still walking), not at the terminal.

This refinement — "the base congruence is for internal steps; the terminal closes by the
`comm_map` facts" — is the key insight that makes the induction go through, and it is
consistent with the concrete witness (the terminals `(1,0)`, `(4,0)` are non-wire-bound
ports of `N`, closed by `cm_fixes_agent`).

## Risks and open questions

1. **The task sketch's RHS is off by one wire-partner hop** (see Statement). The correct
   port-level correspondence is (C1) `r2res_sc_N1 (r1_jump f) = canon_rename_port
   (r1res_sc_N2 f)`, **not** `… (r1res_sc_N2 (wp_r1 f))`. The worker must use the corrected
   form; the link-level `bridge_r2_x` is unaffected (it uses both (C1) and (C2)). **Action:**
   confirm the corrected form with a `Compute` probe on a second witness (a crossing with a
   hand-off leaf) before committing the statement.

2. **The hand-off branch is not exercised by the concrete witness.** Both rules in the
   witness are `rule_a_a` (wires only, no hand-offs), so the terminals are ports of `N` and
   the equality is exact (no `canon_rename` shift). The hand-off branch (terminal is a fresh
   hand-off target ⇒ `cm_fresh1`) is validated only by the existing `bridge_ep_r1`/`cm_fresh1`
   infrastructure. **Action:** construct a second witness with a hand-off leaf (e.g. a
   `rule_a_d` crossing a `rule_a_a`) and `Compute`-probe it to confirm the `cm_fresh1`
   branch. (The 2026-12-18 counterexample in `59/S4/crossing-analysis.md` is exactly such a
   configuration; re-probe it under the current model to confirm it now holds.)

3. **The induction spine's desynchronization at the crossing step is the main technical
   risk.** The induction hypothesis must be stated carefully to relate the *partial*
   resolutions at the desynchronized ports. If the IH is stated too weakly (e.g. only at
   synchronized ports), the crossing step will not go through. **Action:** state the IH as
   "after `k` combined steps, the `sc_N2` r1-walk's current port `p2` and the `sc_N1`
   r2-walk's current port `p1` satisfy `r2res_sc_N1 (p1) = canon_rename_port (r1res_sc_N2
   (p2))` (whenever both are defined)" and verify the crossing step preserves it.

4. **`remove_dup_links_map_perm` is trapped** (proved `Local` in `Rewrite.v:2421`,
   inaccessible from `Commutation.v` because `Rewrite` imports `Commutation`). It is needed
   for the dedup-vs-partition multiplicity steps in `sc_wl_B`/`sc_wl_block` (not for the
   crux lemma itself, which is pointwise). **Action:** relocate it to `WireResolveProps.v`
   (next to `In_In_remove_dup_links`, already accessible via the Splice facade) or re-prove
   locally. This is a layering fix, not a crux blocker.

5. **`sc_far_endpoint_sym` is a 910-line quasi-dead proof** (:10081–10990). The crux lemma
   makes it live (it is the `sc_N1`-side one-step bridge). If the worker finds a crux
   argument that avoids it, 910 lines become dead — decide at integration. (The refined S15
   plan already commits to using it, so it should be kept.)

6. **The `comb_*` web (:970–9114, ~216 Local items, ~8k lines) is quasi-dead** (the
   `cwl_comb` strategy was refuted by `probe-wire-bridge.md`). `comb_walk`/`comb_resolve`
   are the natural induction spine for the crux lemma, so they become live; the rest of the
   web (`cwl_comb`/`cwl1_comb`/`cwl2_comb`/`comb_wire_link`) stays dead. **Action:** scope
   the dead-code deletion explicitly at integration (keep `comb_walk`/`comb_resolve`/
   `comb_next` + their characterizations; delete the `cwl_comb` block).

7. **Statement immutability.** Per the Worker protocol, the header of `sc_wl_block`
   (`Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)`) is fixed. The crux
   lemma (`cross_resolve_comm`) is *auxiliary* (a new `Local Lemma` above `bridge_r2_x`);
   its statement is free to be the corrected form (C1). No existing statement is touched.

## Recommendation

Top-3 recommended next steps:

1. **Confirm the corrected statement (C1) with a second `Compute` witness** — a crossing
   with a hand-off leaf (e.g. `rule_a_d` × `rule_a_a`) — to validate the `cm_fresh1`
   branch and rule out any residual off-by-one in the port-level correspondence. Re-probe
   the 2026-12-18 counterexample configuration under the current model (it should now
   hold, per the `7c7bd9c` model fix). This de-risks the statement before any proof effort.

2. **State the induction IH for the desynchronized legs and verify the crossing step in
   rocq-mcp** (`rocq_check`/`rocq_step_multi`) before writing the full proof: the IH
   relates `r2res_sc_N1 (p1) = canon_rename_port (r1res_sc_N2 (p2))` at the desynchronized
   ports `p1`/`p2`, and the crossing step (an `r2_jump` in `sc_N2` matched against an
   `r1_jump` in `sc_N1`, identified by `r2_partner_resolves`) must preserve it. The terminal
   case closes by `cm_fixes_agent`/`cm_fresh1` **without** `r2_partner_resolves` (the
   r1-wire-bound-but-not-r2-wire-bound terminal has no r2 port to feed the congruence).

3. **Prove `cross_resolve_comm` (the crux) as a single critical-path lemma** in a
   worktree-isolated worker, using the `sc_wl_char` body (:9119+) and `r2_partner_resolves`
   body (:4944+) as tactic templates; then derive `cross_resolve_comm_wp` and `bridge_r2_x`
   as thin corollaries. In parallel (independent worktrees), proceed with the S15 lemmas
   `sc_wl_partition`, `bridge_r1_nc`, `bridge_r2_nc` (they do not depend on the crux). Once
   `bridge_r2_x` lands, `sc_wl_B` and `sc_wl_block` are short `Permutation_app` assemblies.
   Relocate `remove_dup_links_map_perm` to `WireResolveProps.v` as a layering fix (Risk 4).
