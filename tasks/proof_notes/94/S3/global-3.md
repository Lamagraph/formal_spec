# Global analysis — #94 S3, Phase 3 (systematic struggle)

- **Lens:** alternative assemblies of `sc_wl_block` that *avoid* the two
  blocked facts (a) `NoDup (map canon_rename wl2p_nc)` injectivity and
  (b) partition disjointness. Read-only; no `.v` file edited, no proof
  written to a file.
- **HEAD discrepancy:** the tasking said HEAD `0eb618e`. The working tree
  is actually at `2b559f1` (worker-e cherry-pick: `bridge_r2_x_of_one_crossing_ho`
  + `bridge_r2_x_preimage`). All line references below are for `2b559f1`.
  This *helps*: every bridge needed below is now banked. `dune build`
  was reported green for the tasking HEAD; the two extra commits are
  insertions only.
- **Status of the sub-lemmas at `2b559f1`:** `sc_wl_A_ho` and
  `sc_wl_B_nc_ho` do **not** exist. Only the `Hnoho` versions exist:
  `sc_wl_A` (`src/INet/Commutation.v:16911`) and `sc_wl_B_nc` (`:18009`).
  `wl2p_x` / `wl2p_raw_x` (`:17936-17942`), `wl_partition_raw` (`:17946`),
  `remove_dup_links_app_disjoint` (`:17980`) are banked. `sc_wl_block`
  is still `Admitted` (`:18997-19000`).

## Statement

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
(* src/INet/Commutation.v:18997-18998 *)
```

Definitions: `canon_rename` (`:883-884`, `mk_link` after `comm_map` on
both endpoint agent ids), `wl1p := wire_links … sc_N2 … r1` (`:903`),
`wl2p := wire_links … sc_N1 … r2` (`:904`), `cwl1s` / `cwl2s` (`:961-968`,
`map crw2` / `map crw1'` over filtered `wl1` / `wl2`),
`wl1p_nc` / `wl1p_x` (`:11599-11600`), `wl2p_nc` / `wl2p_x`
(`:17933, :17942`), all `remove_dup_links` of a `flat_map` over
`ru_conn r` (`WireResolve.v:159-164`; `wl1p_raw_*` at `Commutation.v:11587-11598`,
`wl2p_raw_*` at `:17927-17942`). `wire_links` is
`remove_dup_links (flat_map (fun c => match wire_link … c with Some l => l :: nil | None => nil end) (ru_conn r))`.

Banked HO bridges (all `Hnoho`- and `HabM1`-free, all needed below):

| Bridge | Location | Form |
|---|---|---|
| `bridge_r2_nc_ho` | `Commutation.v:16350` | `wire_link N cc = Some lN`, non-crossing → `wire_link sc_N2 cc = Some (canon_rename (crw2 lN))` |
| `bridge_r1_nc_ho` | `:17230` | `wire_link N cc = Some lN`, non-crossing → `∃ l1, wire_link sc_N1 cc = Some l1 /\ canon_rename l1 = crw1' lN` |
| `bridge_r1_x` | `:18684` | crossing `sc_N1` link → `∃ cc1` crossing, `wire_link sc_N2 cc1 = Some (canon_rename l2)` |
| `bridge_r2_x_preimage` | `:18936` | crossing `sc_N2` link → `∃ cc2 l2` crossing, `wire_link sc_N1 cc2 = Some l2 /\ canon_rename l2 = l1` |
| `resolve_N_Some_of_scN2_Some_ho` / `_scN1_Some_ho` | `:15218`, `:17844` | per-endpoint pull-back of an `sc_N*` resolution to an `N` resolution (existence form) |
| `scN1_res_of_comb_ho_strong` / `scN2_res_of_comb_ho_strong` | `:17110`, `:14660` | comb terminal → `sc_N*` resolution (`rw*_e e` or `freshen_pr A sc_N* pr`, hand-off witness retained) |
| `comb_resolve_exists_of_scN1_resolve` | `:13690` | strengthened `sc_N1` trichotomy; fresh branches killed by `wire_bound_partner_not_None` (`:14731`) |
| `comb_of_N_resolve_non_r2_ho` / `_non_r1_ho` | `:15714`, `:15890` | `N` resolution → comb terminal, non-`r*`-wire-bound case |
| `scN1_scN2_terminal_comm_map` | `:18281` | common comb terminal → endpoint `comm_map` correspondence |

The two blocked facts, restated at current HEAD:

- **(a) NoDup / injectivity.** `NoDup_Permutation` for `sc_wl_A_ho` /
  `sc_wl_B_nc_ho` needs `NoDup (map canon_rename wl2p_nc)` (and,
  symmetrically, `NoDup cwl2s`), i.e. injectivity of `canon_rename`
  on `wl2p_nc` and of `crw1'` on filtered `wl2`. Membership in both
  directions is *not* blocked: it is the bridge table above plus
  `resolve_N_Some_of_scN*_Some_ho` per endpoint. `comm_map` is not
  injective on `sc_N1` agent ids in general; the only injectivity
  banked is `sc_ni_inj` (`:797-799`, on `sc_N12` agents).
- **(b) Partition disjointness.** `Permutation (wl1p_nc ++ wl1p_x) wl1p`
  (and the `wl2p` mirror) needs: two connections materialising the
  same `sc_N2` link have the same `is_crossing_r1_conn` status. The
  endpoint-determination lemma that was to prove it is false
  (Compute-verified, per tasking). **Endpoint-determination false ≠
  partition false** — see Risks. `remove_dup_links_app_disjoint`
  (`:17980`) and `wl_partition_raw` (`:17946`) are banked, so *given*
  disjointness the partition lemmas are mechanical.

## Landscape

### The `sc_N12` injectivity route for `canon_rename` on `wl2p` is feasible (not blocked)

The tasking's blocked fact (a) is phrased as "`comm_map` is not
injective on `sc_N1` agent ids", which is true but not decisive:
endpoints of `wl2p` links are **not** arbitrary `sc_N1` agents — they
are `sc_N12` agents, provable from the comb-terminal classification.
Indeed, for `wire_link A Ar sc_N1 c d r2 cc = Some (mk_link qi qj)`:

1. `wire_link_Some_char` (`WireResolveProps.v:824`) gives per-endpoint
   `resolve_wire_endpoint_ho … sc_N1 … = Some qi` / `Some qj`.
2. `comb_resolve_exists_of_scN1_resolve` (`Commutation.v:13690`) gives
   a comb terminal `e` (fresh branches are uninhabitable via
   `wire_bound_partner_not_None`, exactly as at `:18374-18390` in
   `bridge_r1_x_of_one_crossing_ho`).
3. `scN1_res_of_comb_ho_strong` (`:17110`) splits: unbound →
   `qi = rw1e e = e` (`rw1e_id_of_not_bound`), and
   `comb_terminal_not_abcd` (`:15597`) gives `fst e ∉ {a,b,c,d}`, so
   `e` is a retained `N` agent, i.e. in `sc_C` (`:119`,
   `sc_agents_N12 :274`); hand-off → `qi = freshen_pr A sc_N1 pr`,
   i.e. in `sc_F2p` (`:123`, `sc_agents_N12`).
4. Hence `has_agent A sc_N12 (fst qi)` (and `qj`), via `has_agent_In`
   + `filter_In` / `in_map_iff` over `sc_agents_N12`. No such transfer
   lemma is banked, but it is routine list bookkeeping.

Then injectivity is generic:

```coq
(* Proposed: canon_rename_inj_scN12 *)
forall l1 l2,
  l1 = mk_link (fst l1) (snd l1) -> l2 = mk_link (fst l2) (snd l2) ->
  has_agent A sc_N12 (fst (fst l1)) -> has_agent A sc_N12 (fst (snd l1)) ->
  has_agent A sc_N12 (fst (fst l2)) -> has_agent A sc_N12 (fst (snd l2)) ->
  canon_rename l1 = canon_rename l2 -> l1 = l2.
```

Proof: `canon_rename_mk_link` (`:10162`) + `mk_link_eq_cases`
(`Net.v:613`) give straight or swapped endpoint equalities; in each
case `sc_ni_inj` (`:797`) identifies the agent ids and the `snd`
(port numbers) are preserved by `cm_pair_link` (`:877-879`).
Canonicality comes from `wire_link_canonical` (`WireResolve.v:170`).
This gives `canon_rename_inj_on_wl2p` (all of `wl2p`, hence
`wl2p_nc` and `wl2p_x`) in one lemma. The mirror for `cwl1s` is
`canon_rename_crw2_inj_on_filtered_wl1`: endpoints of `crw2 lN` are
`rw2e qi`, and `bridge_r2_ep_ho` (`:16301`) already classifies
`qi ∈ {comb terminal e unbound ∉ abcd, freshen_pr A N pr}`, i.e.
`sc_C` / `sc_F1` (`:120`) agents of `sc_N12`. Same generic lemma.

### `crw1'` injectivity on filtered `wl2` is the hard NoDup sub-fact

`NoDup cwl2s` needs `crw1'` injective on
`filter (negb main-main-ab && negb incident-r1-wire-bound) wl2`.
`rewire_endpoint_inj` (`src/INet/RewireInj.v:169`) does **not** apply:
it requires `In l (nt_links N)` (`RewireInj.v:177`), whereas `wl2`
links are *materialised* wire links, not stored `N` links. What is
needed is a wire-terminal version: for an `N` resolution terminal
`q` of an `r2` wire (non-`r1`-wire-bound, by the filter),
`rw1'e q` is `q` if `fst q ∉ {a,b}` or out of range, and
`freshen_pr A sc_N2 pr` if `q` is an `a`/`b` hand-off bound port;
injectivity then follows from `handoff_ports_distinct_positions`
(used inside `RewireInj.v:225` ff.) plus a far-endpoint argument
(`resolve_ho_gives_t_chain`) to show a non-wire-bound `a`/`b`
terminal is a hand-off. This is real new work, analogous to but
distinct from `bridge_r1_ep_ho` (`:17183`), which proves the
*existence* of the corresponding `sc_N1` terminal, not uniqueness.

### Three structural facts that kill the naive flat_map / NoDup shortcuts

1. **Raw `flat_map` Permutation is false.** Several connections of
   the same rule can materialise the same link
   (`WireResolve.v:156-164`: "several wire connections in the same
   identification path resolve to the same link"); the two sides can
   have different multiplicities for the same link. Only after
   `remove_dup_links` do the two sides agree. Hence
   `remove_dup_links_permutation` (`HalfSwap.v:1548`) applied to raw
   `flat_map`s needs a raw Permutation that does not hold in general.
   What *does* hold is the deduped In-iff version (below).
2. **`remove_dup_links_map_perm` injectivity is necessary, not just
   sufficient.** `src/INet/Rewrite.v:2423-2484` proves
   `Permutation (map F (remove_dup_links L)) (remove_dup_links (map F L))`
   from `∀ x y ∈ L, F x = F y → x = y`. Counterexample to dropping
   it: `L = [x; y]`, `x ≠ y`, `F x = F y` gives LHS `[F x; F x]`
   (length 2) vs RHS `[F x]` (length 1) — not a Permutation.
   Moreover the banked copy is `Local` inside `Section RawSpliceIso`
   and `Rewrite` imports `Commutation` (`Rewrite.v:31`), so it
   **cannot** be imported into `Commutation`; it must be ported
   (generic, ~60 lines, copy of `Rewrite.v:2423-2484`) to
   `HalfSwap.v` next to `remove_dup_links_permutation` (`:1548`),
   where `link_eqb_spec` (`WireResolveProps.v:67`) is in scope via
   `Splice.v:54-57` re-exports. Porting is cheap; the injectivity
   hypothesis is the point.
3. **NoDup of a `++` of deduped blocks is partition disjointness in
   disguise.** Suppose `l ∈ cwl2s ∩ wl1p`. By `sc_wl_B_nc_ho`
   membership, `l = canon_rename l1` for `l1 ∈ wl2p_nc`; by
   `sc_wl_X_ho` / `sc_wl_A_ho` membership, `l = canon_rename l2`
   for `l2 ∈ wl2p_x` (crossing case) or `l = canon_rename (crw2 lN)`
   (non-crossing case). `canon_rename` injectivity on `wl2p` then
   forces `l1 = l2`, i.e. the *same* `sc_N1` link in both
   `wl2p_nc` and `wl2p_x` — exactly partition disjointness for
   `wl2p`. The non-crossing case forces `crw2 lN = l1 ∈ wl2p`,
   i.e. `cwl1s ∩ wl2p ≠ ∅`, a block-disjointness fact for
   `sc_links_N12` (`:2932-2934`) of the same difficulty. So a
   whole-statement `NoDup_Permutation` does not *avoid* fact (b);
   it relocates it into `NoDup_app` premises.

## Proposed proof structure (ranked options)

### Option 1 (rank 1): `sc_wl_A_ho`, `sc_wl_B_nc_ho`, `sc_wl_X_ho` by `NoDup_Permutation`; flat_map only as internal bookkeeping

**Decomposition.**

- `wl2p_endpoint_scN12` (endpoint classification, §Landscape above;
  deps: `wire_link_Some_char`, `comb_resolve_exists_of_scN1_resolve`,
  `scN1_res_of_comb_ho_strong`, `comb_terminal_not_abcd`,
  `sc_agents_N12`). Then `canon_rename_inj_on_wl2p` via the generic
  `canon_rename_inj_scN12` lemma.
- `crw2_endpoint_scN12` (mirror, via `comb_of_N_resolve_non_r2_ho`
  + `scN2_res_of_comb_ho_strong`, pattern `bridge_r2_ep_ho :16301`).
  Then `canon_rename_crw2_inj_on_filtered_wl1`.
- `crw1'_inj_on_filtered_wl2` (wire-terminal rewire injectivity,
  §Landscape; deps: `resolve_ho_gives_t_chain`,
  `handoff_ports_distinct_positions`, `freshen_pr_inj`). Hardest
  single lemma of the three.
- `sc_wl_A_ho : Permutation (map canon_rename cwl1s) wl1p_nc`:
  `NoDup_Permutation`; `NoDup wl1p_nc` free (`NoDup_remove_dup_links`);
  `NoDup (map canon_rename cwl1s)` from `canon_rename_crw2_inj…`;
  membership: `bridge_r2_nc_ho` forward; reverse via
  `resolve_N_Some_of_scN2_Some_ho` per endpoint + `bridge_r2_nc_ho`
  + `pred_iff_crossing` (`:15918`).
- `sc_wl_X_ho : Permutation (map canon_rename wl2p_x) wl1p_x`:
  `NoDup_Permutation`; `NoDup wl1p_x` free; `NoDup (map canon_rename
  wl2p_x)` from `canon_rename_inj_on_wl2p`; membership:
  `bridge_r1_x` forward, `bridge_r2_x_preimage` reverse.
- `sc_wl_B_nc_ho : Permutation (map canon_rename wl2p_nc) cwl2s`:
  `NoDup_Permutation`; `NoDup (map canon_rename wl2p_nc)` from
  `canon_rename_inj_on_wl2p`; `NoDup cwl2s` from `crw1'_inj…`;
  membership: `bridge_r1_nc_ho` both ways (existential form +
  `wire_link` determinism).

**Blocked facts:** avoids (b) entirely for all three sub-lemmas
(no partition, no `wl1p_nc`/`wl1p_x` disjointness). Avoids the
*raw* flat_map problem: no `remove_dup_links_permutation` on raw
lists is needed, because both sides of each sub-lemma are already
deduped / filtered-deduped, so `NoDup_Permutation`'s In-iff is the
right tool. Still needs (a) in the form of the three injectivity
lemmas — but those are *provable* (first two via `sc_ni_inj`;
third via rewire-position uniqueness), unlike the partition fact.

**Verdict: feasible, recommended next step.** This is the only
option that banks partial progress with high confidence
(`sc_wl_A_ho`, `sc_wl_X_ho` high; `sc_wl_B_nc_ho` medium).
*Correction to the tasking's option (1) as phrased:* proving
`sc_wl_B_nc_ho` "via `remove_dup_links_permutation` without NoDup
of the mapped list" does not work — a raw `flat_map` Permutation
is false (multiplicities), and the `remove_dup_links_map_perm`
step that moves `map` inside `remove_dup_links` needs exactly the
injectivity hypothesis. The flat_map route adds steps over the
direct `NoDup_Permutation` proof above and saves nothing. Port
`remove_dup_links_map_perm` to `HalfSwap.v` only if a later step
actually needs map-dedup commutation.

**Final assembly after Option 1** still needs one disjointness
fact (see §Recommendation): either `wl1p`/`wl2p` partitions
(`wl_partition_raw` + `remove_dup_links_app_disjoint` banked, plus
disjointness), or the `count_occ` fallback. Option 1 isolates
that single remaining fact; it does not claim to discharge it.

### Option 2 (rank 2): whole-statement `NoDup_Permutation` for `sc_wl_block` directly

**Decomposition.** `NoDup_Permutation` on
`(map canon_rename (cwl1s ++ wl2p))` vs `(cwl2s ++ wl1p)`:

- Membership iff: *straightforward*, as the tasking notes.
  Forward: `cwl1s` case via `bridge_r2_nc_ho` → `wl1p`;
  `wl2p` case split by source connection crossing:
  non-crossing via `bridge_r1_nc_ho` → `cwl2s`, crossing via
  `bridge_r1_x` → `wl1p`. Reverse: `cwl2s` case via
  `bridge_r1_nc_ho` → `wl2p`; `wl1p` case split by source
  connection: non-crossing via `resolve_N_Some_of_scN2_Some_ho` +
  `bridge_r2_nc_ho` → `map canon_rename cwl1s`, crossing via
  `bridge_r2_x_preimage` → `map canon_rename wl2p`.
- NoDup: `NoDup (map canon_rename cwl1s)`, `NoDup (map canon_rename
  wl2p)`, `NoDup cwl2s`, `NoDup wl1p` (free) — i.e. the same three
  injectivity lemmas as Option 1 — **plus** disjointness
  `map canon_rename cwl1s ∩ map canon_rename wl2p = ∅` and
  `cwl2s ∩ wl1p = ∅`.

**Blocked facts:** membership avoids both (a) and (b). NoDup
still needs (a) (same injectivities) *and* (b), by the
equivalence argument in §Landscape (3): cross-disjointness reduces
to partition disjointness modulo the injectivities.

**Verdict: not a shortcut.** It duplicates the membership work of
Option 1 and hides which disjointness fact fails. Viable only
*after* disjointness is proved, at which point Option 1 +
`Permutation_trans` assembly is shorter. Do not start here.

### Option 3 (rank 3): flat_map / deduped In-iff, no partition

**The true general lemma** (partition-free, injectivity-free, for
deduped lists):

```coq
Lemma dedup_flat_map_perm_by_bridge
  (f g : connection A -> option (port_ref * port_ref))
  (cs1 cs2 : list (connection A)) :
  (forall cc l, In cc cs1 -> f cc = Some l ->
     exists cc', In cc' cs2 /\ g cc' = Some l) ->
  (forall cc' l, In cc' cs2 -> g cc' = Some l ->
     exists cc, In cc cs1 /\ f cc = Some l) ->
  Permutation
    (remove_dup_links (flat_map (fun cc => match f cc with Some l => l :: nil | None => nil end) cs1))
    (remove_dup_links (flat_map (fun cc => match g cc with Some l => l :: nil | None => nil end) cs2)).
```

Proof: `NoDup_Permutation`, `NoDup_remove_dup_links` on both
sides, In-iff via `In_remove_dup_links` / `In_In_remove_dup_links`
(`WireResolve.v:137-138`, `WireResolveProps.v:101`) + `in_flat_map`.
This is exactly what Option 1's sub-lemmas use at the
`remove_dup_links` level. It avoids (b) and needs no injectivity
*for deduped lists*.

**Where it stops:** `sc_wl_block`'s sides are `map F (remove_dup_links L)`,
not `remove_dup_links (flat_map …)`. Moving `map` inside
`remove_dup_links` is `remove_dup_links_map_perm`, whose
injectivity hypothesis is necessary (§Landscape (2)). And combining
two such deduped blocks (`remove_dup A ++ remove_dup B` vs
`remove_dup (A ++ B)`) needs `remove_dup_links_app_disjoint`
disjointness (`:17980`). So Option 3 alone does not discharge
`sc_wl_block`; it is the right tool *inside* Option 1, not a
replacement for it.

**Count-`occ` variant (only fallback).** `Permutation_count_occ`
(stdlib, `Require Import Stdlib.Sorting.Permutation`) characterises
`Permutation` by `count_occ` equality, tolerating genuine
cross-block duplicates. Needed general lemma: a fiber
classification — for each link `x`, count preimages of `x` under
`canon_rename` in `cwl1s ++ wl2p` vs. count of `x` in
`cwl2s ++ wl1p`, by crossing-status case split on producing
connections, using bound-position uniqueness (`NoDup (bound_flat …)`,
`src/INet/Agent.v:205`) to bound fibers. This is strictly harder
than injectivity + disjointness, and only needed if partition
disjointness is *false* (then every `NoDup` route is impossible,
not merely blocked).

**Verdict: rank 3.** Use the deduped In-iff lemma (it is Option
1's engine); keep the `count_occ` variant as the fallback if the
disjointness probe comes back false.

### Option 4 (rank 4, reject): `NoDup_Permutation_bis` with a length bound

`NoDup_Permutation_bis : NoDup l -> length l' <= length l -> incl l l' -> Permutation l l'`
(verified via `rocq_query`). It still needs `NoDup` of one side —
the same injectivity/disjointness work. The length premise is
*worse* than the second `NoDup`: no `length_remove_dup_links`
lemma is banked, and even `length (remove_dup_links L) <= length L`
(easy induction) bounds only by raw lengths. Getting
`length cwl2s >= length (map canon_rename wl2p)` (or the reverse)
is a cross-side counting argument at least as hard as
injectivity + surjectivity, which is what `NoDup_Permutation`
already asks for. **No avoidance; do not use.**

## Risks and open questions

1. **Is partition disjointness false, or just unproved?**
   Endpoint-determination false (Compute-verified) shows the
   *proof route via endpoints* fails; it does not exhibit two
   connections with the same `sc_N2` link and different crossing
   status. A decisive probe must test `is_crossing_r1_conn`
   directly on two connections with `wire_link … sc_N2 cc1 = wire_link … sc_N2 cc2 = Some l`.
   If such a witness exists, `wl1p_partition` is false and only
   the `count_occ` fallback (Option 3) can discharge `sc_wl_block`;
   if not, disjointness is a hard but true lemma and the
   `Permutation_trans` assembly works. **Probe before investing in
   either final assembly.**
2. **`crw1'` injectivity is uncharted.** `rewire_endpoint_inj`
   (`RewireInj.v:169`) is inapplicable to wire links (its
   `In l (nt_links N)` premise). The wire-terminal version needs
   the far-endpoint / hand-off argument sketched in §Landscape.
   Budget it as a full lemma; if it blocks, `sc_wl_B_nc_ho` is the
   only Option-1 sub-lemma at risk (`sc_wl_A_ho` / `sc_wl_X_ho`
   do not need it).
3. **`sc_N12` endpoint transfer lemmas are not banked.** The
   `has_agent A sc_N12 …` steps from `sc_agents_N12` (`:274`) via
   `sc_C`/`sc_F1`/`sc_F2p` filters are routine but must be written;
   the hand-off case needs `pr` to be an `r2` RHS agent
   (`handoff_in_rhs`, used at `:16970` in `bridge_r2_ep_ho`).
4. **`canon_rename` injectivity needs canonicality.** All
   `wl2p`/`cwl1s` links are `mk_link`-canonical
   (`wire_link_canonical`, `WireResolve.v:170`), but the generic
   lemma must take this as a premise; `mk_link_eq_cases`
   (`Net.v:613`) handles the orientation swap.
5. **Do not reintroduce `HabM1` / `Hnoho`.** `sc_wl_block` has
   neither; all bridges used above are already free of both.
   `comm_map_fixes_agent_ab` (`:11241`) must stay unused.
6. **HEAD drift.** This report is at `2b559f1`, not the tasked
   `0eb618e`; the worker-e bridges (`bridge_r2_x_preimage`,
   `:18936`) are essential to Option 1's `sc_wl_X_ho` reverse
   direction and to Option 2's membership. Any worker re-checking
   line numbers against `0eb618e` will be off by ~250 lines in
   this region.

## Recommendation

1. **Prove the injectivity core first** (highest value, reusable
   by every assembly): `wl2p_endpoint_scN12` +
   `canon_rename_inj_scN12` (generic) → `canon_rename_inj_on_wl2p`;
   `crw2_endpoint_scN12` → `canon_rename_crw2_inj_on_filtered_wl1`;
   `crw1'_inj_on_filtered_wl2` (separate worker, hardest).
2. **Then `sc_wl_A_ho` and `sc_wl_X_ho` by `NoDup_Permutation`**
   (membership from banked bridges, §Option 1), and `sc_wl_B_nc_ho`
   once `crw1'` injectivity lands. Do **not** attempt the raw
   `flat_map` Permutation route or `NoDup_Permutation_bis`.
3. **In parallel, run the crossing-status probe** (Risk 1) to
   settle partition disjointness truth. If true: final assembly is
   `map_app` + `Permutation_app` from the three sub-lemmas +
   `wl_partition_raw` / `remove_dup_links_app_disjoint` +
   `wl1p`/`wl2p` partitions (mechanical). If false: pivot to the
   `count_occ` fiber argument (Option 3 variant) — no `NoDup`
   assembly can work, and `sc_wl_block` must not be weakened.
4. Port `remove_dup_links_map_perm` to `HalfSwap.v` only if a
   concrete step needs map-dedup commutation; do not port it as
   a speculative step, since its injectivity hypothesis is exactly
   the work in (1).
