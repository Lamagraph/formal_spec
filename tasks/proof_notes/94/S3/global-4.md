# Global analysis — #94 S3: injectivity infrastructure inventory + liftability

- **Branch / HEAD inspected:** `feature/94-confluence`, `2b559f1` (worker-e
  checkpoint; one commit ahead of the tasked `0eb618e`). All statements below
  were re-checked with `rocq_query` / `Eval vm_compute` at this HEAD, so line
  numbers are for `2b559f1`, not for the Phase-1 reports (`6e75842`).
  `dune build` was not re-run (read-only analysis; reported green).
  No `.v` file was edited.
- **Status at this HEAD:** `sc_wl_block` is still `Admitted`
  (`src/INet/Commutation.v:18997-19000`); `sc_wl_A` (:16911) and
  `sc_wl_B_nc` (:18009) are still `Hnoho`-only; `wl2p_raw_x` / `wl2p_x`
  (:17936-17942), `wl_partition_raw` (:17946) and
  `remove_dup_links_app_disjoint` (:17980) already exist (worker-d);
  `bridge_r1_x` (:18684), `bridge_r2_x_preimage` (:18936),
  `bridge_r1_nc_ho` (:17230), `bridge_r2_nc_ho` (:16350) exist.
- **Lens:** only injectivity. The partition-disjointness blocker (b) is
  touched only where it meets the boundary-position question.

## Statement

Goal: discharge

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

`canon_rename` (`Commutation.v:883-884`) is `mk_link` after `cm_pair_link`
(`:877-879`), which applies `comm_map sc_M sc_M1 sc_M2` to both endpoint
agent ids and keeps port numbers. `comm_map` (`src/INet/Shift.v:52-55`) is
the identity for `x <= min M M1`, `shift M2 M x` for `x <= M1`, else
`shift M M1 x`. `wl2p` (`:904`) is `wire_links` in `sc_N1` for `r2`;
`wl1p` (`:903`) is `wire_links` in `sc_N2` for `r1`.
`cwl1s` (`:961-964`) is `map crw2` of the `wl1` filter
`negb (is_main_main_link c d) && negb (link_incident_wire_bound c d r2)`;
`cwl2s` (`:965-968`) is `map crw1'` of the `wl2` filter
`negb (is_main_main_link a b) && negb (link_incident_wire_bound a b r1)`.
`crw1'` (`:956`) is `mk_link` of `rw1'` (`:890`,
`rewire_link A Ar sc_N2 a b r1`); `crw2` (`:955`) is `mk_link` of `rw2`
(`:889`, `rewire_link A Ar sc_N1 c d r2`).

Four injectivity targets were asked about:

- (i) `crw1'` injective on non-crossing `wl2` links (i.e. on the
  `cwl2s` filter domain).
- (ii) `crw2` injective on non-crossing `wl1` links (the `cwl1s`
  filter domain).
- (iii) `canon_rename` injective on `wl2p_nc` links
  (`Commutation.v:17933`, `remove_dup_links` of the
  `is_crossing_r2_conn = false` raw flat-map `:17927`).
- (iv) `canon_rename` injective on `wl2p_x` links (`:17942`,
  `is_crossing_r2_conn = true` raw flat-map `:17936`).

These feed `NoDup_Permutation` proofs: `NoDup (map crw1' (filter _ wl2))`
for `cwl2s`, `NoDup (map canon_rename wl2p_nc)` / `NoDup (map canon_rename
wl2p_x)` for the `sc_wl_B_nc_ho` / `sc_wl_X_ho` shapes. Note that
`wl2p_nc` and `wl2p_x` are already `NoDup` for free
(`NoDup_remove_dup_links`, `HalfSwap.v:1522`); only the `map` images
need injectivity.

`comm_map` is **not** globally injective — machine-checked:

```
Eval vm_compute in (comm_map 5 6 4 5, comm_map 5 6 4 6).        (* = (5, 5) *)
Eval vm_compute in (comm_map 5 12 3 4, comm_map 5 12 3 6).      (* = (4, 4) *)
```

So every lift must be restricted to the actual endpoint ids occurring
in the relevant links. The one global-looking fact in the file,
`sc_ni_inj`, is exactly such a restriction (to `sc_N12` agents).

## Landscape (inventory table)

All statements are as `rocq_query` reports them (section hypotheses
discharged; `Local` lemmas in `Commutation.v` show their parameters).
"Premises" lists only the non-definitional hypotheses.

### A. `comm_map` injectivity: the `sc_ni_inj` decomposition

The three id blocks of `sc_N12` (`Commutation.v:467-469`):
`ids_C = map fst sc_C` (N agents except `a,b,c,d`, `:119`),
`ids_F1 = map fst sc_F1` (`fresh_id A N` over `ru_rhs r1`, `:120`),
`ids_F2p = map fst sc_F2p` (`fresh_id A sc_N1` over `ru_rhs r2`, `:123`).
`nt_agents sc_N12 = (sc_C ++ sc_F1) ++ sc_F2p` (`sc_agents_N12`, `:274`);
`map fst (nt_agents sc_N12) = ids_N12 := (ids_C ++ ids_F1) ++ ids_F2p`
(`ids_N12_eq`, `:784`; disjunction form `in_ids_N12`, `:771`).
Converses only: `in_ids_F1` (`:473`), `in_ids_F2p` (`:492`) extract the
RHS witness; there is **no** forward `In (fresh_id …) ids_F1/ids_F2p`.

| Lemma | File:line | Statement (premises → conclusion) |
|---|---|---|
| `sc_ni_inj` | `Commutation.v:797-799` | `Hap_cd`, `Hdisj`; `a1 a2`, `has_agent A sc_N12 a1`, `has_agent A sc_N12 a2`, `comm_map … a1 = comm_map … a2` → `a1 = a2`. Needs **no** `Hap_ab`, `Hr*`, `Hc*`, `Hol*`. |
| `inj_C` | `:735-736` | `Hdisj`; `In a1 ids_C`, `In a2 ids_C`, `comm_map … a1 = comm_map … a2` → `a1 = a2`. Via `blkC` (`:511`: `comm_map … x = x` on `ids_C`). |
| `inj_F1` | `:743-744` | `Hdisj`; same shape on `ids_F1`. Via `cm_F1_val` (`:683`: image `= fst p + sc_M2 + 1`) + `lia`. |
| `inj_F2p` | `:755-756` | `Hdisj`; same shape on `ids_F2p`. Via `cm_F2p_val` (`:708`: image `= fst p + sc_M + 1`) + `lia`. |
| `img_C` | `:592` | `Hdisj`; `In x ids_C` → `comm_map … x <= sc_M2`. |
| `img_C_le_M` | `:664` | `Hdisj`; `In x ids_C` → `comm_map … x <= sc_M` (sharper; separates `C` from `F2p`). |
| `img_F1` | `:597` | `Hdisj`; `In x ids_F1` → `comm_map … x > sc_M2`. |
| `img_F2p` | `:614` | `Hdisj`; `In x ids_F2p` → `comm_map … x > sc_M`. |
| `img_F2p_le_M2` | `:632` | `Hdisj`; `In x ids_F2p` → `comm_map … x <= sc_M2` (separates `F2p` from `F1`). |
| `blkC` / `blkF1` / `blkF2p` | `:511` / `:544` / `:555` | `Hdisj`; image values on `ids_C` (identity), `ids_F1` (`shift sc_M2 sc_M`), `ids_F2p` (`shift sc_M sc_M1`). |

The `img_*` bounds are used **only inside** the `sc_ni_inj` proof
(`:811-857`, 3×3 block case split: cross-block pairs contradict a bound,
same-block pairs use `inj_*`). There is no other consumer.

Related `comm_map` facts (not injectivity, but the classification route
uses them): `cm_fresh1` (`:3027`, premise `In x (map fst (nt_agents
(ru_rhs r1)))`), `cm_fresh2p` (`:3085`, unconditional),
`cm_fixes_agent` (`:11227`, `has_agent A N x` + `x ∉ {a,b,c,d}`),
`handoff_in_rhs` (`:11349`, discharges the `cm_fresh1` premise).

### B. Endpoint-rewire injectivity

Endpoint maps (`Commutation.v:3131-3134`):
`rw1e = rewire_endpoint … N a b r1`, `rw2e = … sc_N1 c d r2`,
`rw1'e = … sc_N2 a b r1`, `rw2'e = … N c d r2`.
`rewire_endpoint` (`src/INet/Rewire.v:78-91`) either fixes the endpoint
or, at an in-range boundary port whose connection is a hand-off,
returns `freshen_pr A M pr` (`freshen_pr` = `(fresh_id A M (fst pr),
snd pr)`, `Freshen.v:40-41`; `fresh_id A N a = max_agent_id A N + 1 + a`,
`Freshen.v:35-36`).

| Lemma | File:line | Statement |
|---|---|---|
| `rewire_endpoint_char` | `Commutation.v:4115-4117` | Generic `M a1 a2 r e`: `rewire_endpoint … e = e \/ exists pr, rewire_endpoint … e = freshen_pr A M pr`. No hypotheses. |
| `rw2'e_inj` | `Commutation.v:4153-4155` | `rw2'e x = p`, `fst p <= max_agent_id A N` → `x = p`. |
| `rw1e_inj` | `Commutation.v:4173-4175` | `rw1e x = p`, `fst p <= max_agent_id A N` → `x = p`. |
| `rewire_endpoint_inj` | `RewireInj.v:169-185` | Heavy: labels `Hla Hlb`, `ru_lhs r = (α, β)`, `Hwf`, `is_active_pair`, `Hrhs`, `Hconn`; `l1 l2 ∈ nt_links N`, `l1 ≠ l2`, `is_main_main_link = false` and `link_incident_wire_bound = false` for both; `e1` end of `l1`, `e2` end of `l2` → `rewire_endpoint … e1 ≠ rewire_endpoint … e2`. |
| `rewire_endpoint_distinct_ends` | `RewireInj.v:939-949` | Same premises (single `l ∈ nt_links N`, non-main, non-wire-incident) → `rewire_endpoint … (fst l) ≠ rewire_endpoint … (snd l)`. |
| `rewire_endpoint_neq_fresh_link_end` | `RewireInj.v:801-814` | Same N-side premises for `l1`, plus `l2 ∈ nt_links (ru_rhs r)` → `rewire_endpoint … e1 ≠ freshen_pr A N e2`. |
| `freshen_pr_not_agent_of_N` | `RewireInj.v:55-56` | Generic `N`: `freshen_pr A N pr = (y, q)` and `has_agent A N y` → `False`. |
| `freshen_pr_inj` / `fresh_id_inj` | `Freshen.v:81` / `:74` | `freshen_pr A N pr1 = freshen_pr A N pr2` → `pr1 = pr2` (resp. for ids). |
| `handoff_ports_distinct_positions` | `RewireValid.v:501-509` | `Hconn`, `Hrhs`; `conn_of_bound … i = Some ci`, `… j = Some cj`, `In ci`, `In cj`, hand-off ports `pi pj` → (conclusion at `:510+`) distinct positions give distinct hand-off ports. The fresh–fresh uniqueness ingredient. |
| `rw1e_id_of_not_bound` / `rw2e_id_of_not_bound` | `Commutation.v:12483` / `:12931` | `is_bound_port … e = false` → `rw1e e = e` / `rw2'e e = e` (N-base only). **No** `rw1'e` / `rw2e` (sc_N2 / sc_N1 base) mirrors exist; their proofs are net-independent and copyable. |

Crucial reading of `rw1e_inj` / `rw2'e_inj`: these are **retractions
on non-fresh outputs**, not injectivity. If `rw1e x1 = rw1e x2 = p`
with `fst p <= max_agent_id A N`, then `x1 = p = x2`. If the common
output is fresh (`fst p > max_agent_id A N`), they say nothing. Both
are N-base; neither covers `rw1'` (sc_N2) or `rw2e` (sc_N1), which are
the maps in `crw1'` / `crw2`.

### C. Connection / link uniqueness ingredients

| Lemma | File:line | Statement |
|---|---|---|
| `conn_valid_bound_nodup` | `Agent.v:203-205` | `conn_valid … conn` → `NoDup (bound_flat A conn)`. (Via `conn_valid_bound` `:164`, `Permutation … (seq 0 _)`.) Each boundary position occurs in exactly one connection. |
| `wire_partner_sym` | `WireSeparation.v:871-876` | `a1 ≠ a2`, `Hconn`; `wire_partner_of … f = Some fp` → `wire_partner_of … fp = Some f`. |
| `wire_partner_inj` | `ResolveWalk.v:152-158` | `a1 ≠ a2`, `Hconn`; `wire_partner_of … y1 = Some x` and `… y2 = Some x` → `y1 = y2`. |
| `far_endpoint_sym` | `WireResolveProps.v:698-700` | `Hwf`; `far_endpoint A N b = Some f` → `far_endpoint A N f = Some b`. |
| `link_unique` | `Net.v:1027-1029` | `Hwf`; `has_link A N pr1 pr2` and `has_link A N pr1 pr3` → `pr2 = pr3`. About `has_link` (an `nt_links N` membership, either orientation), **not** about `wire_link`. |
| `wire_link_Some_char` | `WireResolveProps.v:824-832` | `wire_link … c = Some l` → `exists i j qi qj, wire_positions A c = Some (i, j) /\ resolve_ho … (bound_port_of_pos … i) = Some qi /\ … j … = Some qj /\ l = mk_link qi qj`. Fuel is `Ar _ + Ar _` (`= sc_bb1/sc_bb2`, `Commutation.v:1005-1006`). |
| `wire_link_canonical` | `WireResolve.v:170-173` | `wire_link … c = Some l` → `l = mk_link (fst l) (snd l)`. |
| `canon_rename_mk_link` | `Commutation.v:10162-10165` | `canon_rename (mk_link e1 e2) = mk_link (comm_map … (fst e1), snd e1) (comm_map … (fst e2), snd e2)`. |
| `wl2_ends_in_N` / `wl1_ends_in_N` | `Commutation.v:4355` / `:4400` | End `p` of `l ∈ wl2` (resp. `wl1`) → `exists li ∈ nt_links N, link_end li p` **or** `is_fresh_handoff_target A Ar N r2 p` (resp. `r1`). Ends of materialized links are N-link-ends or fresh hand-off targets — not necessarily ends of one common N link. |

### D. List / permutation infrastructure

| Lemma | File:line | Statement | Available in `Commutation.v`? |
|---|---|---|---|
| `Injective_map_NoDup_in` | Stdlib `Lists/Finite.v:81` (imported `Commutation.v:21`) | `(forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup l -> NoDup (map f l)`. | Yes. |
| `NoDup_Permutation` | Stdlib `Sorting/Permutation.v:484` | `NoDup l -> NoDup l' -> (forall x, In x l <-> In x l') -> Permutation l l'`. Used at `Commutation.v:16933` (`sc_wl_A`), `:18079` (`sc_wl_B_nc`). | Yes. |
| `NoDup_Permutation_bis` | Stdlib `Sorting/Permutation.v:506` | `NoDup l -> length l' <= length l -> incl l l' -> Permutation l l'`. | Yes, but see §Risks: the `length` bound is not free. |
| `remove_dup_links_permutation` | `HalfSwap.v:1548-1549` (via `Splice.v:40` `Export HalfSwap`) | `Permutation l1 l2 -> Permutation (remove_dup_links l1) (remove_dup_links l2)`. | Yes (verified by `Check`). |
| `remove_dup_links_map_perm` | `Rewrite.v:2423-2426` | `Hinje : forall x y, In x L -> In y L -> F x = F y -> x = y` → `Permutation (map F (remove_dup_links L)) (remove_dup_links (map F L))`. `Local` inside `Section RawSpliceIso` (`Rewrite.v:53`, `End` at `:2696`); `Rewrite` imports `Commutation`, not vice versa. | **No** — `Check remove_dup_links_map_perm` fails in `Commutation.v`, succeeds in `Rewrite.v`. Only caller: `Rewrite.v:2623`. |

### E. Forward comb classification (the route for (iii)/(iv))

| Lemma | File:line | Statement |
|---|---|---|
| `comb_resolve_exists_of_scN1_resolve` | `Commutation.v:13690-13713` | `has_agent A N (fst p)`, `fst p <> a`, `fst p <> b`, `resolve_ho sc_N1 c d r2 n p = Some t` → `exists B e, comb_resolve B p = Some e` **∨** two fresh disjuncts, each carrying `is_wire_bound_pos = true`, `wire_partner_of = None`, `bound_pos_of`, `conn_of_bound`, `In cc`, `handoff_port`, and `t = freshen_pr A sc_N1 pr` / `t = freshen_pr A N pr`. Fresh disjuncts are uninhabitable via `wire_bound_partner_not_None` (`:14731-14736`), as used in `cross_resolve_comm_ho` (`:18250-18257`). |
| `scN1_res_of_comb_ho_strong` | `Commutation.v:17110-17120` | `is_wire_bound_pos c d r2 p = true`, `comb_resolve B p = Some e` → `is_bound_port c d e = false /\ resolve_ho sc_N1 … sc_bb2 p = Some (rw1e e)` **∨** hand-off branch with `pr i cc` and `resolve … = Some (freshen_pr A sc_N1 pr)`. |
| `scN2_res_comb_ho_strong` | `Commutation.v:17329-17339` | Mirror forward lemma for `sc_N2` (exists; the `sc_N1` forward mirror does **not** exist — only `scN1_res_comb_of_noho` `:14171`). |
| `comb_walk_reaches_last` | `Commutation.v:1042-1048` | `comb_resolve n bs = Some e` → `exists bl pre, comb_walk n bs = pre ++ bl :: nil /\ far_endpoint A N bl = Some e /\ is_wire_bound_pos a b r1 e = false /\ is_wire_bound_pos c d r2 e = false`. |
| `comb_terminal_not_abcd` | `Commutation.v:16552-16558` | `comb_resolve B p = Some e`, wire-bound start, both `is_bound_port = false`, `has_agent A N (fst e)` → `fst e ∉ {a,b,c,d}`. |
| `comb_resolve_result_in_N` | `Commutation.v:6600` | `comb_resolve n q = Some x`, `has_agent A N (fst q)` → `has_agent A N (fst x)`. |
| `rw1e_fresh_of_handoff` | `Commutation.v:17276-17283` | `bound_pos_of … e = Some i`, `conn_of_bound … i = Some cc`, `In cc`, `handoff_port A cc = Some pr`, `wire_partner_of … e = None` → `rw1e e = freshen_pr A N pr`. |
| `conn_of_bound_Some` | `RewireValid.v:99-102` | `Hconn`, `i < Ar _ + Ar _` → `exists c, conn_of_bound A conn i = Some c /\ In c conn`. |
| `handoff_port_None_wire` | `RewireValid.v:211-214` | `conn_contains_bound A c i = true`, `handoff_port A c = None` → `is_wire_conn A c = true`. |
| `bound_pos_of_Some_range` | `WireResolveProps.v:951-952` | `bound_pos_of … b = Some i` → `i < aa + ab`. |
| `bridge_r1_nc_ho` / `bridge_r2_nc_ho` | `Commutation.v:17230` / `:16350` | `wire_link N … cc = Some lN`, `is_crossing_*_conn cc = false` → `exists l1, wire_link sc_N1 … = Some l1 /\ canon_rename l1 = crw1' lN` (resp. `wire_link sc_N2 … = Some (canon_rename (crw2 lN))`). |
| `pred_iff_crossing(_r2)` | `Commutation.v:16873` / `:17714` | Link-level filter `negb is_main_main && negb link_incident_wire_bound = true` ⇔ `is_crossing_*_conn cc = false` (given the `N` `wire_link`). |

**No lemma in the tree states injectivity of `canon_rename`, of
`crw1'`, of `crw2`, or `NoDup (map canon_rename …)`** (grep over
`src/INet/*.v` is empty), and no `mk_link` injectivity-up-to-swap
lemma exists (`mk_link` is `PortRefOrder.leb`-sorting,
`Net.v:159-160`).

## Proposed proof structure (lift routes per target)

### (iii) and (iv): one lemma — `canon_rename` injective on `wl2p`

**Verdict: liftable via `sc_ni_inj`, with one new classification
lemma. Crossing status is irrelevant: (iii) and (iv) are the same
proof.** State it once for `wl2p`:

```coq
forall l1 l2, In l1 wl2p -> In l2 wl2p ->
  canon_rename l1 = canon_rename l2 -> l1 = l2.
```

`In l wl2p_nc` / `In l wl2p_x` imply `In l wl2p` (unfold
`wl2p_raw_nc` / `wl2p_raw_x` (`:17927`, `:17936`), `In_remove_dup_links`
both ways, subset of the `wire_links` flat-map). Then
`Injective_map_NoDup_in` + `NoDup_remove_dup_links` closes both
`NoDup (map canon_rename wl2p_nc)` and `NoDup (map canon_rename wl2p_x)`.

Route, per endpoint of a `wl2p` link (the hard step is showing the
endpoint id is a `sc_N12` agent; `sc_ni_inj` is then a black box):

1. Extract `cc` with `wire_link A Ar sc_N1 c d r2 cc = Some l` from
   `In l wl2p` (10-line `In_remove_dup_links` + `in_flat_map` pattern,
   as in `wire_link_Some_of_In_wire_links_r2` `:17737`; no `wl2p`
   version exists). `wire_link_Some_char` gives starting bound ports
   `bound_port_of_pos … i`, resolutions `qi qj` at fuel `sc_bb2`,
   and `l = mk_link qi qj`.
2. Per endpoint: `comb_resolve_exists_of_scN1_resolve` (`:13690`)
   at `sc_bb2` (starting port is a `c`/`d` port: `has_agent` via
   `Hol3`/`Hol4`, `<> a, b` via `Hdisj`). Kill both fresh disjuncts
   with `wire_bound_partner_not_None` (`:14731`), as in
   `cross_resolve_comm_ho`. Comb branch: `B, e` with
   `comb_resolve B p = Some e`.
3. `scN1_res_of_comb_ho_strong` (`:17110`) at the same fuel gives
   `qi = rw1e e` or `qi = freshen_pr A sc_N1 pr`; inject on the two
   `Some` equations to identify `qi`.
   - `freshen_pr A sc_N1 pr`: `fst qi = fresh_id A sc_N1 (fst pr) ∈
     ids_F2p` (forward `in_map_iff` through `sc_F2p`, as at
     `cm_F2p_val` `:708-722`; `fst pr` is an `ru_rhs r2` agent via
     `handoff_in_rhs`).
   - `qi = rw1e e`, split `is_bound_port r1 e`:
     - `false`: `rw1e_id_of_not_bound` (`:12483`) gives `qi = e`;
       `comb_terminal_not_abcd` (`:16552`) with both unbound and
       `comb_resolve_result_in_N` (`:6600`) gives `fst qi ∉
       {a,b,c,d}` and `has_agent A N (fst qi)`, hence `fst qi ∈ ids_C`.
     - `true`: derive the hand-off data from
       `comb_walk_reaches_last` (`He1 : is_wire_bound_pos a b r1 e =
       false`): `bound_pos_of … e = Some i`
       (`is_bound_port` unfolds), `i` in range
       (`bound_pos_of_Some_range`), `conn_of_bound … i = Some cc`
       (`conn_of_bound_Some`, `Hc1`), `is_wire_conn cc = false`
       (else `is_wire_bound_pos` would be `true`), hence
       `handoff_port A cc = Some pr` (contrapositive of
       `handoff_port_None_wire`, via `find_some` for
       `conn_contains_bound`), `wire_partner_of … e = None`
       (via `wire_partner_Some_is_wire_bound` + `He1`). Then
       `rw1e_fresh_of_handoff` (`:17276`) gives
       `qi = freshen_pr A N pr`, so `fst qi ∈ ids_F1` (via
       `handoff_in_rhs`).
   Hence every endpoint id is in `ids_C ∪ ids_F1 ∪ ids_F2p`, i.e.
   `has_agent A sc_N12` (via `ids_N12_eq` / `sc_agents_N12`).
4. From `canon_rename l1 = canon_rename l2` (via
   `canon_rename_mk_link` `:10162`, or by unfolding `:877-884`),
   destruct the two `mk_link` orientations: per endpoint, `snd`
   components are equal directly and `comm_map` of `fst` components
   are equal. `sc_ni_inj` (`:797`) — **not** the individual
   `inj_C` / `inj_F1` / `inj_F2p` — turns the `comm_map` equality
   into `fst` equality, because block membership of the two
   endpoints is not known a priori (the `img_*` cross-block bounds
   are already inside `sc_ni_inj`). Conclude `l1 = l2` by
   canonicity (`wire_link_canonical`); the swapped-orientation case
   needs a short `mk_link` case split (no packaged lemma).

Obstructions, all gaps rather than blockers: no forward
`scN1_res_comb_ho_strong` (bypassed by steps 2–3 + fuel
determinism); no single-side `rw1e`-of-comb-terminal evaluation
(the paired `scN1_scN2_terminal_comm_map` `:18281` borrows the
hand-off data from the `sc_N2` side; the single-side derivation
above is the missing ~30 lines); no forward `In (fresh_id …)
ids_F1/ids_F2p` (only converses `in_ids_F1`/`in_ids_F2p`); no
`mk_link` up-to-swap injectivity. Do **not** use `sc_ni_inj` on
`wl1p` endpoints: those are `rw2'e e` / `freshen_pr A sc_N2 pr`
(`sc_N21` agents), the wrong domain — `canon_rename` is
oriented `sc_N1`-side → `sc_N2`-side only.

### (i) `crw1'` on non-crossing `wl2`

**Verdict: no direct lift. New endpoint-injectivity lemma for `rw1'`
(sc_N2 base) on `N`-resolution terminals, then link-level assembly.
`sc_ni_inj` / (iii) do not imply (i).**

- `rw1e_inj` / `rw2'e_inj` are N-base retractions; `rw1'` is
  sc_N2-base. The sc_N2 analogue of `rw2'e_inj`
  (`rw1'e x = p`, `fst p <= max_agent_id A sc_N2` → `x = p`) is a
  6-line copy via `rewire_endpoint_char` (`:4115`, generic `M`),
  but it only handles non-fresh outputs.
- `rewire_endpoint_inj` (`RewireInj.v:169`) is the wrong input
  class: it needs `l1 l2 ∈ nt_links N` with `l1 ≠ l2`; `wl2`
  links are materialized `mk_link`s of resolutions
  (`wl2_ends_in_N` `:4355` gives only N-link-end-or-fresh
  *endpoints*, not a common N link). Its `link_incident_wire_bound
  a b r1 = false` hypothesis does match the `cwl2s` filter, but
  `Hl1`/`Hl2` cannot be discharged.
- Bridge + (iii) does not recover `l`: `bridge_r1_nc_ho` (`:17230`)
  + (iii) gives `m1 = m2` for the `sc_N1` links, but same
  `wire_link` does not imply same connection/positions (see
  boundary-position note below), so the `N` links `l1, l2` are
  still undetermined. What is needed is exactly endpoint
  injectivity: `rw1' q1 = rw1' q2 → q1 = q2` for terminals `q`
  of `N` resolutions, after matching orientations.

Route: new `rw1'e` endpoint injectivity on terminals `q` with
`is_wire_bound_pos a b r1 q = false` (the non-crossing condition,
from `pred_iff_crossing_r2` `:17714` + `link_incident_wire_bound_end`
style reasoning), via `rewire_endpoint_char` over `sc_N2`:
fixed–fixed by reflexivity; fresh–fresh by `freshen_pr_inj`
(`Freshen.v:81`) + `handoff_ports_distinct_positions`
(`RewireValid.v:501`) / `conn_valid_bound_nodup` (same boundary
position ⇒ same connection); fresh–fixed by
`freshen_pr_not_agent_of_N` with `N := sc_N2` — **except** the
case `q = (c, 0)` / `(d, 0)`, whose agent is not an agent of
`sc_N2` and whose id can numerically coincide with a
`fresh_id A sc_N2` id when `sc_M2 < sc_M` (possible when `c`/`d`
is the unique `N` maximum and `ru_rhs r2` contributes no larger
fresh id). That case must be closed by the terminal property
(`q` is a far-endpoint / `comb_terminal_not_cd`-style exclusion,
`Commutation.v:16112`) plus `link_unique` (`Net.v:1027`) on the
underlying `N` link. Then: `crw1' l1 = crw1' l2` ⇒ endpoint
equalities up to `mk_link` swap ⇒ `l1 = l2` by canonicity
(`wire_link_canonical`); a distinct-ends step for `rw1'` on a
`wl2` link is the analogue of `rewire_endpoint_distinct_ends`
(`RewireInj.v:939`) with the same input-class caveat. Then
`Injective_map_NoDup_in` + `NoDup_filter` + `NoDup_remove_dup_links`
(`wl2` is a `remove_dup_links`) gives `NoDup cwl2s`.

### (ii) `crw2` on non-crossing `wl1`

**Verdict: mirror of (i), same obstruction.** `rw2` is sc_N1-base;
`rw1e_inj` / `rw2'e_inj` are N-base; `rewire_endpoint_inj` needs
`nt_links N` inputs, which `wl1` links are not. Route: new `rw2e`
(sc_N1-base) endpoint injectivity on `N`-resolution terminals
with `is_wire_bound_pos c d r2 q = false`, via `rewire_endpoint_char`
+ `freshen_pr_inj` + `handoff_ports_distinct_positions` for `r2`
+ `link_unique` + `wl1_ends_in_N` (`:4400`), with the analogous
`(a, 0)` / `(b, 0)` main-port edge case. `bridge_r2_nc_ho` (`:16350`)
gives `wire_link sc_N2 = Some (canon_rename (crw2 lN))` but, as in
(i), does not recover `lN` from the `sc_N2` link.

### Boundary positions: no such lemma, and the statement is false

**There is no lemma that two connections with the same `wire_link`
have the same boundary positions.** Grep for `wire_positions`
injectivity / uniqueness / `conn_of_bound` functionality returns
only `wire_positions_contains` (`WireSeparation.v:214`, one-way:
`Some (i, j)` ⇒ both positions contained), `conn_pos_in_range`,
`bound_flat_In` (`RewireValid.v:43`) and `conn_of_bound_Some`
(`RewireValid.v:99`). The statement itself is false in general:
`wire_link` depends on the connection only through
`wire_positions` (`WireResolve.v:105-119`;
`wire_link_Some_char` `:824`), and distinct connections in the
same identification component resolve to the same `mk_link` —
which is precisely why `wire_links` deduplicates with
`remove_dup_links` (`WireResolve.v:156-164`: "several wire
connections in the same identification path resolve to the same
link"). The true converse — same `wire_positions` ⇒ same
connection — is also not packaged; it follows from
`conn_valid_bound_nodup` (`Agent.v:203`) + `wire_positions_contains`
+ a duplicate-in-`bound_flat` argument, but no lemma states it.
Consequence for (b): crossing status is a function of the
`N`-level link of the connection (`is_crossing_r1_conn`
`:11579-11584`, `is_crossing_r2_conn` `:11605-11610`), not of the
`sc_N1`/`sc_N2` link, so injectivity of `canon_rename` /
`crw*` does **not** settle partition disjointness; that still
needs crossing-status uniqueness for one `sc_N*` link.

## Risks and open questions

1. **(i)/(ii) fresh–fixed main-port edge case.** The
   `freshen_pr_not_agent_of` argument fails when the fixed
   endpoint is `(c, 0)`/`(d, 0)` (resp. `(a, 0)`/`(b, 0)`) and
   `sc_M2 < sc_M` (resp. `sc_M1 < sc_M`). The comb-terminal route
   (classify `q` via `comb_of_N_resolve_non_r1_ho` /
   `comb_of_N_resolve_non_r2_ho` + `comb_walk_reaches_last`)
   excludes bound ports ≥ 1 at the terminal, leaving only port 0,
   which `link_unique` + `Hlink_cd` / `Hlink_ab` should close.
   This is the least charted step; probe it before committing to
   the `wl*_ends_in_N` route.
2. **`mk_link` orientation.** No packaged injectivity-up-to-swap
   for `mk_link`; every link-level injectivity proof must case
   split `PortRefOrder.leb` and use `wire_link_canonical` to
   re-fix orientation. Small but repeated in (i)–(iv).
3. **`NoDup_Permutation_bis` is not a shortcut.** Its
   `length l' <= length l` premise for e.g.
   `map canon_rename wl2p_x` vs `wl1p_x` is equivalent in
   difficulty to the injectivity it avoids (bridges give
   `In`-iff, not a length bound). Use `NoDup_Permutation` +
   injectivity.
4. **`remove_dup_links_map_perm` duplication trap.** Copying
   `Rewrite.v:2423` into `Commutation.v` duplicates the lemma and
   still needs exactly the `Hinje` injectivity hypothesis.
   Prefer `Injective_map_NoDup_in` on the already-deduplicated
   list (`wl2p_nc`, `wl2p_x`, `filter _ wl1`, `filter _ wl2`).
5. **Domain discipline for `sc_ni_inj`.** It applies only to
   `has_agent A sc_N12` ids. `wl2p` endpoints qualify only after
   the classification (including crossing links for (iv));
   `wl1p` endpoints do not qualify at all. Do not apply
   `inj_C` / `inj_F1` / `inj_F2p` directly — both endpoints'
   blocks are unknown until after `sc_ni_inj`'s internal
   `img_*` separation.
6. **Forward `scN1_res_comb_ho_strong` missing.** The `sc_N2`
   mirror (`:17329`) exists; the `sc_N1` version does not. The
   (iii)/(iv) route above avoids it via
   `comb_resolve_exists_of_scN1_resolve` + converse +
   determinism, but if a worker needs the forward form for
   other reasons, it is a separate (mirror) lemma.
7. **HEAD drift.** Phase-1 line numbers (`6e75842`) are stale by
   ~1900 lines; `bridge_r2_x_preimage` / `bridge_r1_x` /
   `scN2_res_comb_ho_strong` did not exist then. Re-verify any
   cited line against `2b559f1` before dispatching.

## Recommendation

1. **Prove (iii)+(iv) first, as one lemma**
   `canon_rename_inj_on_wl2p`, by the classification route above
   (endpoint ∈ `ids_C ∪ ids_F1 ∪ ids_F2p` → `sc_ni_inj`). This
   unblocks `NoDup (map canon_rename wl2p_nc)` and
   `NoDup (map canon_rename wl2p_x)` for `sc_wl_B_nc_ho` and
   `sc_wl_X_ho` with no crossing-status hypothesis. It needs only
   a ~30-line single-side `rw1e`-of-comb-terminal evaluation plus
   the forward `ids_F1` / `ids_F2p` membership steps — all
   ingredients already exist.
2. **Prove (i) and (ii) separately** as `rw1'` / `rw2e`
   endpoint injectivity on resolution terminals (comb-terminal
   route preferred), not via `rewire_endpoint_inj` and not via
   (iii). Budget them as new lemmas, not lifts.
3. **Do not** copy `remove_dup_links_map_perm`, do not use
   `NoDup_Permutation_bis` for a length shortcut, and do not
   attempt global `comm_map` / `canon_rename` injectivity
   (machine-checked false).
4. Keep partition disjointness (b) as a separate open item:
   this inventory contains no lemma that discharges it, and the
   boundary-position lemma that would help in one direction
   (same positions ⇒ same connection) is itself un-packaged.
