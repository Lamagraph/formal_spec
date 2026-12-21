# Proof Structure Analysis — S4: `sc_wl_block` (lens: Design gaps)

## Statement

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

Consumer: `sc_ni_links` (line 19392) needs exactly
`Permutation (map canon_rename cwl1s ++ map canon_rename wl2p) (cwl2s ++ wl1p)`,
obtained from `sc_wl_block` by `rewrite <- map_app`. The statement itself is
dimensionally sound (both sides live in `sc_N21`'s port space after
`canon_rename`) and matches the `ni_links` field requirement. **The statement is
correct; the gaps are in the in-source proof plan and in missing infrastructure.**

## Landscape

Relevant existing material (all `Local`, in `Rewrite.v`):

- **Defs (wire blocks):** `wl1/wl2` (line 10778), `wl1p/wl2p` (10780),
  `cwl1s/cwl2s` (10838), `cfl*`, `Lk1/Lk2/Lk/Lk12` (10786), `canon_rename`
  (10760), rewire maps `rw1/rw2'/rw2/rw1'` (10764) and endpoint maps
  `rw1e/rw2e/rw1'e/rw2'e` (13004–13007), bounds `sc_bb1/sc_bb2/sc_cb` (10882).
- **Defs (combined resolution):** `comb_resolve` (10857), `comb_walk` (10894),
  `comb_wire_link` (19305), `cwl1_comb/cwl2_comb/cwl_comb` (19323–19335).
- **Single-splice ↔ combined bridge (sc_N2 side) — EXISTS:**
  - `sc_far_endpoint` (14612): `far_endpoint sc_N2 p = match far_endpoint N p
    with None=>None | Some f => if r2-wire-bound f then r2_jump f else Some (rw2'e f)`.
  - `sc_wl_char` (18427): `resolve_wire_endpoint sc_N2 a b r1 n p = Some t ->
    ∃ t', comb_resolve (n+sc_bb2) p = Some t' /\ t = rw2'e t'` (for `fst p ∉ {c,d}`).
    **Fully proven (845 lines).** This is the r1-in-sc_N2 ↔ combined bridge.
- **"combined = single when no crossing" — PARTIAL:**
  - `comb_resolve_sim_r2` (15865): `resolve_wire_endpoint N c d r2 n q = Some e
    -> is_wire_bound_pos a b r1 e = false -> comb_resolve n q = Some e`. **EXISTS**
    (r2-in-N version).
  - The r1-in-N version (`comb_resolve_sim_r1`) **DOES NOT EXIST** (grep-confirmed).
- **Dedup machinery:** `remove_dup_links` (271), `In_remove_dup_links` (281),
  `In_In_remove_dup_links` (3364).
- **Endpoint-fixing:** `rewire_endpoint_kept` (910), `cm_fixes_agent` (used at
  19294), `canon_kept`, `map_ptw_link`.
- **Link-block decompositions:** `sc_links_N1/N2/N12/N21` (12792+).
- **Reusable sc_wl_char helpers:** `comb_resolve_sim_r2`, `comb_resolve_ext`
  (15908), `comb_resolve_r2chain_step` (15993), `comb_walk_stable_reduce`
  (17947), `comb_walk_r1_tchain` (18147), `r2wb_nodup_len_bound` (17256),
  `r1wb_not_r2wb` (17476), `r2seg_terminating` (17526),
  `sc_bound_r1_not_r2bound` (17697), `resolve_tchain_len` (17724),
  `t_chain_prefix_bound` (17789).

**Missing infrastructure (the design gaps):**
1. `cwl_comb` cross-half dedup (definition fix) — see Gap 1.
2. `sc_wl_char_sym` + `sc_far_endpoint_sym` (sc_N1 bridge) — see Gap 2.
3. `comb_resolve_sim_r1` (r1-in-N no-crossing agreement) — see Gap 3.

## Proposed proof structure

### Gap 1 (BLOCKING, definition): `cwl_comb` double-counts crossing links

`cwl_comb := cwl1_comb ++ cwl2_comb` (line 19335) concatenates two
individually-deduped lists **without deduping across the halves**. In a crossing
component (an r1 wire connection and an r2 wire connection merged by a
`(a/b)—(c/d)` link in `N`), the **same** combined link is produced by both the
r1 connection (into `cwl1_comb`) and the r2 connection (into `cwl2_comb`), so
`cwl_comb` contains it **twice**, while each side's wire block contains it
**once**.

**Concrete counterexample** (valid net, both rules fire, one crossing link):
- `r1`: agents `a,b`, `Ar a = Ar b = 1`, `ru_conn r1 = [(EpBound 0, EpBound 1)]`
  (pairs `(a,1),(b,1)`). `r2`: agents `c,d`, `Ar c = Ar d = 1`,
  `ru_conn r2 = [(EpBound 0, EpBound 1)]` (pairs `(c,1),(d,1)`).
- `N` links: `(a,1)—(c,1)` (crossing), `(b,1)—x`, `(d,1)—y` (`x,y` external).

Then (by direct evaluation of the defs):
- sc_N12 wire block `cwl1s ++ wl2p = [] ++ [mk_link x y] = [mk_link x y]`
  (the r1 link `mk_link (c,1) x` is dropped by `P2`; `wl2p` yields `mk_link x y`).
- sc_N21 wire block `cwl2s ++ wl1p = [] ++ [mk_link x y] = [mk_link x y]`.
- `cwl1_comb = [mk_link x y]`, `cwl2_comb = [mk_link x y]`, so
  **`cwl_comb = [mk_link x y; mk_link x y]`** (two copies).

Hence the in-source plan's `(1) map canon_rename (cwl1s ++ wl2p) ~ cwl_comb`
reads `[mk_link x y] ~ [mk_link x y; mk_link x y]` — **false** (multiplicity
1 vs 2). `sc_wl_block` itself is true; only the `cwl_comb` intermediate is wrong.

**Fix (one-line def change, no statement change):**
```coq
Local Definition cwl_comb := remove_dup_links (cwl1_comb ++ cwl2_comb).
```
Justification: the combined wire graph's connected components each contribute
exactly one link (the link joining the component's two external endpoints);
every rule-connection in a component resolves (via `comb_resolve`) to that same
link, so a single `remove_dup_links` over the concatenated per-connection links
yields exactly one copy per component — matching each side's wire block. This is
a proof-infrastructure fix (a `Local Definition`), not a lemma-statement change,
so it needs no user escalation; add a comment recording the cross-dedup reason.

### Gap 2 (BLOCKING, hard lemma): the sc_N1 bridge is missing

The sc_N2-side bridge exists (`sc_wl_char` / `sc_far_endpoint`), but the
**sc_N1-side bridge does not** (grep-confirmed: no `sc_wl_char_sym`, no
`sc_far_endpoint_sym`, no `resolve_wire_endpoint A Ar sc_N1 …` lemma). It is
needed for the `wl2p` part of half `(1)`.

**Missing lemma (mirror of `sc_wl_char`, swap r1↔r2, sc_N2↔sc_N1,
sc_bb2↔sc_bb1, rw2'e↔rw1e, `Hpc/Hpd`↔`Hpa/Hpb`):**
```coq
Local Lemma sc_wl_char_sym (n : nat) (p : port_ref) (t : port_ref)
      (Hp : has_agent A N (fst p)) (Hpa : fst p <> a) (Hpb : fst p <> b) :
  resolve_wire_endpoint A Ar sc_N1 c d r2 n p = Some t ->
  exists t', comb_resolve (n + sc_bb1) p = Some t' /\ t = rw1e t'.
```
(`rw1e` already exists, line 13004.) Plus its helper
`sc_far_endpoint_sym` (mirror of `sc_far_endpoint` at 14612, for `sc_N1`).
Cost: comparable to `sc_wl_char` (~800+ lines) — this is the critical path.

### Gap 3 (easy lemma): `comb_resolve_sim_r1`

Mirror of `comb_resolve_sim_r2` (15865) for the r1-in-N direction:
```coq
Local Lemma comb_resolve_sim_r1 (n : nat) (q : port_ref) :
  forall e, resolve_wire_endpoint A Ar N a b r1 n q = Some e ->
  is_wire_bound_pos A Ar c d r2 e = false ->
  comb_resolve n q = Some e.
```
Short induction (the r1-chain is followed identically by both resolvers; no
r2-wire-bound port is met because the r1 resolution terminated at a
non-r2-wire-bound `e`). Needed for the surviving-r1-links part of half `(1)`.

### Lemma decomposition (final, ordered)

| # | Lemma | Statement (shape) | Justification |
|---|-------|-------------------|---------------|
| I1 | `cwl_comb` fix | def `:= remove_dup_links (cwl1_comb ++ cwl2_comb)` | Gap 1; makes both halves true |
| I2 | `comb_resolve_sim_r1` | as above | Gap 3; easy induction |
| I3 | `sc_far_endpoint_sym` + `sc_wl_char_sym` | as above | Gap 2; hard, mirrors `sc_wl_char` |
| M2 | half `(2)` | `Permutation (cwl2s ++ wl1p) cwl_comb` | `cwl2s`: `comb_resolve_sim_r2` (exists) + `rw1'e`/`comm_map` fix external; `wl1p`: `sc_wl_char` (exists) + `rw2'e` fixes external. Multiset close via `In_In_remove_dup_links` + length |
| M1 | half `(1)` | `Permutation (map canon_rename (cwl1s ++ wl2p)) cwl_comb` | `cwl1s`: `comb_resolve_sim_r1` (I2) + `rw2e`/`comm_map` fix external; `wl2p`: `sc_wl_char_sym` (I3) + `rw1e`/`comm_map` fix external. Crossing components: r1-link dropped from `cwl1s`, component link supplied by `wl2p`; `cwl_comb` (I1) dedups to one copy |
| M3 | `sc_wl_block` | the target | `Permutation_trans` on M1, M2 (symmetry on M2) |

**Key per-connection facts used inside M1/M2** (prove as asserts, not separate
lemmas, unless reuse demands it):
- *Surviving single-rule link = combined link:* if the single-rule link for
  connection `cc` survives the other rule's filter, its resolved endpoints are
  not wire-bound by the other rule, so `comb_resolve` agrees with the
  single-rule resolution (`comb_resolve_sim_r1` / `comb_resolve_sim_r2`), and
  the rewire + `comm_map` fix the external endpoints (`rewire_endpoint_kept`,
  `cm_fixes_agent`).
- *Crossing component:* the single-rule link is dropped by the filter (incident
  to the other rule's wire-bound port); the component's link instead appears in
  the *other* rule's materialized block (`wl2p` / `wl1p`), equal to the
  combined link by the bridge (I3 / `sc_wl_char`).

### Dependency graph

```
I1 (def fix) ─┬──────────────► M2 ─┬─► M3 (sc_wl_block)
              │                    │
I2 (sim_r1) ──┼──────────────► M1 ─┘
              │
I3 (sym bridge)┴─────────────► M1
(exists: comb_resolve_sim_r2, sc_wl_char) ─► M2
```

### Independence marking (parallelizable)

- **Group A** (one worker): `I2` + `M2`. Needs only `I1` + existing lemmas.
- **Group B** (one worker): `I3` (`sc_far_endpoint_sym` + `sc_wl_char_sym`).
  Independent of Group A.
- **Then** (parent or third worker): `M1` (needs I2 from A, I3 from B), then
  `M3` (trivial `Permutation_trans`).
- `I1` is a one-line def edit — do it first, sequentially, before dispatch.

## Risks and open questions

1. **`cwl_comb` fix is a definition change to "banked" scaffolding.** Low risk
   (local, unused elsewhere — grep shows `cwl_comb` referenced only at its def
   and the proof-plan comment), but it must be deliberate and commented. If the
   parent prefers not to touch the def, the alternative is to introduce
   `cwl_comb_nd := remove_dup_links (cwl1_comb ++ cwl2_comb)` and prove both
   halves against `cwl_comb_nd` (leaves the misleading `cwl_comb` in place —
   not recommended).
2. **`sc_wl_char_sym` cost.** Mirrors an 845-line proof; expect the same
   order of magnitude. Mitigation: its proof is a near-literal swap of
   `sc_wl_char`'s structure (r1↔r2, sc_N2↔sc_N1, `sc_bb2`↔`sc_bb1`,
   `rw2'e`↔`rw1e`, `r2_jump`↔`r1_jump`-analogue); the worker should reuse
   `sc_wl_char`'s case skeleton and the shared helpers (`comb_resolve_ext`,
   `comb_resolve_r2chain_step` and their r1 analogues if present).
3. **Multiset bookkeeping with `remove_dup_links`.** Closing
   `Permutation L (remove_dup_links L')` from per-connection `In` facts needs
   `In_In_remove_dup_links` + a length/`NoDup` argument. Open: whether
   `cwl1s++wl2p` (post-`canon_rename`) is `NoDup` — it should be (one link per
   component), but this needs a lemma or an inline `NoDup` proof. Flag for the
   M1 worker.
4. **Budget in `sc_wl_char_sym`.** The combined resolution from an r2 boundary
   port may traverse up to `sc_bb1` r1-wire steps absorbed by the sc_N1
   materialization, hence the `n + sc_bb1` bound. Confirm `sc_cb` (the
   `comb_wire_link` budget) ≥ the needed bound at the call sites.
5. **`comb_resolve` vs `resolve_wire_endpoint` termination discrepancy.**
   `resolve_wire_endpoint` returns `None` when the chain hits a *non-wire*
   boundary port; `comb_resolve` returns `Some e` there. The no-crossing
   lemmas (I2, `comb_resolve_sim_r2`) sidestep this by assuming the single-rule
   resolution succeeded (`= Some e`), which forces the chain to terminate at a
   non-boundary port. Keep that hypothesis; do not weaken it.

## Recommendation

Top-3 next steps:

1. **Apply the `cwl_comb` cross-dedup fix first** (Gap 1, one-line def change +
   comment). Without it, both halves of the in-source plan are false in the
   crossing case (concrete counterexample above) and any worker will stall on a
   multiplicity mismatch. This is the single highest-leverage action.
2. **Dispatch two parallel workers:** Group A = `comb_resolve_sim_r1` (I2) +
   half `(2)` (M2, using existing `sc_wl_char` + `comb_resolve_sim_r2`);
   Group B = `sc_far_endpoint_sym` + `sc_wl_char_sym` (I3, the hard sc_N1
   bridge, mirroring `sc_wl_char`). Assignments are disjoint (distinct lemmas),
   so worktree merges are clean.
3. **After both groups land, prove half `(1)` (M1) and assemble `sc_wl_block`
   (M3)** by `Permutation_trans`. M1 is the only remaining substantive proof
   and consumes both I2 and I3.

The "both sides permute to `cwl_comb`" global shape is **the right shape** — it
correctly routes each crossing component's link through the *other* rule's
materialized block — but it is only sound with the cross-dedup fix. A
per-link-bijection reformulation would not avoid the hard crossing case (the
r2-in-sc_N1 resolution is intrinsically different from the r2-in-N resolution
and requires the symmetric bridge regardless), so it is not a viable shortcut.
