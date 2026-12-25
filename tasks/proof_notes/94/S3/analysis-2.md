# Task #94, subtask S3 — proof-structure analysis (Phase 1, lens: proof structure)

Report for generalising the Hnoho wire-link pieces to hand-off (HO) and
discharging `sc_wl_block`. Branch `feature/94-confluence`, HEAD `6e75842`.
Only this report was written; no `.v` file was edited.

## Statement

Target (the only `Admitted` in the file):

```coq
(* /home/gsv/Projects/LamaGraph/formal_spec-innet69/src/INet/Commutation.v:17005 *)
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

Definitions in play (`src/INet/Commutation.v`):

| Name | Line | Meaning |
|---|---|---|
| `canon_rename` | :883–884 | `mk_link` after `cm_pair_link` (`comm_map` on both endpoint agent ids). |
| `wl1` / `wl2` | :901–902 | `wire_links` in `N` for `r1` / `r2`. |
| `wl1p` / `wl2p` | :903–904 | `wire_links` in `sc_N2` for `r1` / `sc_N1` for `r2`. Note `sc_N1 := raw_splice N a b r1` (:101), `sc_N2 := raw_splice N c d r2` (:102). |
| `cwl1s` / `cwl2s` | :961–964 / :965–968 | `map crw2` / `map crw1'` of the filtered `wl1` / `wl2` (`crw2` uses `rw2` relative to `sc_N1`, `crw1'` uses `rw1'` relative to `sc_N2`). |
| `is_crossing_r1_conn` / `is_crossing_r2_conn` | :11579–11584 / :11605–11610 | `N`-link is the other pair's main–main link or incident to an other-rule wire-bound port. |
| `wl1p_raw_nc` / `wl1p_raw_x`, `wl1p_nc` / `wl1p_x` | :11587–11600 | `wl1p` split by `is_crossing_r1_conn`, `remove_dup_links`ed. |
| `wl2p_raw_nc` / `wl2p_nc` | :16707–16713 | `wl2p` non-crossing split only. **There is no `wl2p_x` yet** — it must be created, mirroring :11593–11600 with `is_crossing_r2_conn`. |

The `sc_wl_block` statement carries **no** `Hnoho` and **no** `HabM1`
(`a <= sc_M1 /\ b <= sc_M1`). Every HO lemma in the decomposition must
therefore be `Hnoho`-free *and* `HabM1`-free. (The section hypotheses
:62–83 supply `Hwf`, `Hap_ab`, `Hap_cd`, `Hdisj`, `Hc1`, `Hc2`, `Hol*`,
but not `HabM1`.)

Proved in S2 (HEAD `6e75842`), to be reused, not reproved:

- `cross_resolve_comm_ho` :16913–16919 — `sc_N1`-resolution of the
  jump target `j` determines the `sc_N2`-resolution of `f` via
  `comm_map`; **no `Hnoho`, no `HabM1`**.
- `scN1_res_of_comb_ho(_strong)` :16089 / :16155 and
  `scN2_res_of_comb_ho(_strong)` :14594 / :14660 — comb-to-single
  converses, dichotomy on `is_bound_port` of the comb terminal `e`:
  `rw1e e` / `rw2'e e`, or `freshen_pr` at `sc_N1` / `sc_N2` with the
  hand-off witness retained in the `_strong` forms.
- `comb_commonality_r1_jump_rev` :14034, `comb_terminal_not_abcd`
  :15597, `rw1e_fresh_of_handoff` :16224, `rw2e_fresh_of_handoff`
  :16245.

Existing Hnoho pieces to generalise (do **not** delete or edit them;
add `_ho` versions after them):

- `sc_wl_A` :15956–15959 (`map canon_rename cwl1s ~ wl1p_nc`).
- `sc_wl_B_nc` :16718–16721 (`map canon_rename wl2p_nc ~ cwl2s`).
- `bridge_r2_x_of_one_crossing` :14846–14858,
  `bridge_r2_x_noho` :14979–14987.
- `bridge_r1_x_of_one_crossing` :15029–15041,
  `bridge_r1_x_noho` :15161–15169.
- `bridge_r2_nc` :15280, `bridge_r1_nc` :15388 (non-crossing, `= Some lN`).

## Landscape

### The orientation fact that drives everything

`comm_map` (:159 `cm_id`, :3027 `cm_fresh1`, :3085 `cm_fresh2p`) is
**not** an involution and not idempotent in general: it sends
`fresh_id A N` (r1 RHS) to `fresh_id A sc_N2`, sends
`fresh_id A sc_N1` (r2 RHS) to `fresh_id A N`, and fixes the common
identity block. Consequently `canon_rename` is oriented
**`sc_N1`-side → `sc_N2`-side**, exactly as in `cross_resolve_comm_ho`
:16913–16919 and `canon_cfl2p` :10243. It is the identity only on
links whose endpoints are `N`-agent ids outside `{a,b,c,d}` — the
non-crossing case under `Hnoho`
(`canon_rename_id_of_wire_link` :15859,
`canon_rename_id_of_wire_link_r2` :16519).

Hence the Hnoho bridge statements hide a real asymmetry: under
`Hnoho` both resolutions equal the comb terminal `e`, so
`comm_map` fixes `e` and either orientation of the bridge statement
looks true. HO, only the `sc_N1 → canon_rename → sc_N2` orientation
is true. See §(c) below.

### What the S2 machinery does and does not cover

| Hnoho use | S2 / existing replacement | Status |
|---|---|---|
| `scN1_res_comb_of_noho` :14171 (bridge_r1, :15053–54) | `comb_resolve_exists_of_scN1_resolve` :13690–13713; its fresh branches are strong (`wire_bound_pos … = true /\ wire_partner_of … = None`, :13697–13702) and are killed by `wire_bound_partner_not_None` :14731, exactly as in `cross_resolve_comm_ho` :16980–16983. | **Eliminable, no new lemma.** |
| `scN2_res_eq_comb_of_noho` :14092 (bridge_r2, :14870–71) | No forward HO counterpart exists. `comb_resolve_exists_of_scN2_resolve` :13407–13412 has only the weak `is_fresh_handoff_target` disjuncts (definition in `src/INet/WireResolveProps.v:473`); those disjuncts are *real* HO cases (hand-off terminals), not contradictions. | **New work:** a forward `scN2_res_comb_ho_strong` (see below). |
| `scN1_res_eq_comb_of_noho` :14137 (bridge_r2, :14884, :14886) | `scN1_res_of_comb_ho_strong` :16155. | **Eliminable, but** the result is `rw1e e` / `freshen_pr A sc_N1`, not `e`; a case split is now needed. |
| `scN2_res_of_comb_of_noho` :14542 (bridge_r1, :15066–67) | `scN2_res_of_comb_ho_strong` :14660. | **Eliminable, with the same case-split caveat.** |
| `comm_map_fixes_agent_ab` + `HabM1` :11241 (bridge_r2 :14935–38, :14964–67; bridge_r1 :15118–21, :15147–50) | Unbound case: `comb_terminal_not_abcd` :15597 + `cm_fixes_agent` :11227 (no `HabM1`, since the terminal is outside `abcd`). Bound cases: `rw1e_fresh_of_handoff` :16224 / `rw2e_fresh_of_handoff` :16245 + `cm_fresh1` :3027 / `cm_fresh2p` :3085. Both-bound: impossible by `Hdisj`, as in `cross_resolve_comm_ho` :16972–16979. | **Eliminable, no `HabM1`** — but only via a packaged endpoint lemma (below), not by a one-line rewrite. |
| `comb_commonality_r1_jump` :14012, `comb_commonality_r2_jump` :14312, `comb_commonality_r1_jump_rev` :14034, `comb_resolve_r1res_to_r2partner` :14219, `comb_resolve_r2res_to_r1partner` :14329 | Already `Hnoho`-free. | **Keep verbatim.** |
| `wire_link_Some_char`, `wire_partner_sym`, `wire_partner_of_bound_pos`, `bound_pos_of_Some_inv`, `conn_of_bound` extraction, `canon_rename_mk_link` :10162, `mk_link_comm` | Already `Hnoho`-free. | **Keep verbatim** (the bulk of both bridge proofs, e.g. :14873–14969). |

### Hnoho-only pieces with no S2 counterpart (new work)

- `wire_link_scN2_eq_of_N` :15828 and `wire_link_scN1_eq_of_N` :16360,
  via `resolve_scN2_eq_of_N` :15812 / `resolve_scN1_eq_of_N` :16345,
  via `comb_resolve_of_N_resolve_non_r2` :15212 /
  `comb_resolve_of_N_resolve_non_r1` :15322. HO versions must return
  the comb terminal `e` with `q = e` or `q = freshen_pr A N pr`
  (r1/r2 hand-off), not `q` itself.
- `crw2_id_of_noho` :15738, `crw1'_id_of_noho` :16307,
  `canon_rename_id_of_wire_link(_r2)` :15859 / :16519,
  `resolve_N_Some_of_scN2_Some` :14750 (and its `scN1` mirror) — all
  used only inside `sc_wl_A` / `sc_wl_B_nc`. The HO proofs of
  `sc_wl_A` / `sc_wl_B_nc` must be restructured around per-connection
  non-crossing bridges, not around the `Hmap` identity rewrites at
  :15961–15976 and :16762–16786.
- Partition disjointness: the gap comment at :16995–16997 records that
  no lemma shows two `r1` connections materialising the same link in
  `sc_N2` have the same `N`-crossing status. `grep` confirms no such
  lemma exists. This is the main open risk (§Risks).

### Insertion-order constraint

The file is linear. `scN1_res_of_comb_ho_strong` is at :16155, *after*
the bridges at :14846–15204, so HO bridges that use it cannot be
dropped in place at :14846. Plan: leave all Hnoho lemmas untouched and
insert `_ho` versions in new blocks after their latest dependency
(see §Proposed proof structure, waves). Useful anchors:
`remove_dup_links_permutation` (`src/INet/HalfSwap.v:1548`, imported
via `Splice` at `src/INet/Splice.v:40`),
`NoDup_remove_dup_links`, `In_remove_dup_links`,
`In_In_remove_dup_links`.

## Proposed proof structure

### (a) Assembly skeleton for `sc_wl_block`

Four HO lemmas, then a short `Permutation` calculation. The shape is
the `NoDup_Permutation` / `Permutation_app` pattern already used in
`sc_wl_A` :15978–15980 and `sc_wl_B_nc` :16788–16790, and the plan
sketched at :11542–11545.

```coq
Local Lemma sc_wl_A_ho :
  Permutation (map canon_rename cwl1s) wl1p_nc.
Local Lemma sc_wl_B_nc_ho :
  Permutation (map canon_rename wl2p_nc) cwl2s.
Local Lemma sc_wl_X_ho :
  Permutation (map canon_rename wl2p_x) wl1p_x.
Local Lemma wl1p_partition : Permutation (wl1p_nc ++ wl1p_x) wl1p.
Local Lemma wl2p_partition : Permutation (wl2p_nc ++ wl2p_x) wl2p.
```

Assembly (replace the `Admitted` at :17007–17008):

```coq
rewrite map_app.
apply Permutation_trans with (wl1p_nc ++ (cwl2s ++ wl1p_x)).
{ apply Permutation_app; [exact sc_wl_A_ho | exact sc_wl_B_ho]. }
(* sc_wl_B_ho : Permutation (map canon_rename wl2p) (cwl2s ++ wl1p_x),
   proved from wl2p_partition, map_app, Permutation_app,
   sc_wl_B_nc_ho and sc_wl_X_ho. *)
apply Permutation_trans with (cwl2s ++ (wl1p_nc ++ wl1p_x)).
{ (* (wl1p_nc ++ (cwl2s ++ wl1p_x)) ~ (cwl2s ++ (wl1p_nc ++ wl1p_x)):
     app_assoc + Permutation_app_comm wl1p_nc cwl2s + app_assoc. *)
}
apply Permutation_app_head. exact wl1p_partition.
```

`sc_wl_B_ho` itself:

```coq
apply Permutation_trans with (map canon_rename (wl2p_nc ++ wl2p_x)).
{ rewrite map_app. apply Permutation_map. exact wl2p_partition. }
rewrite map_app. apply Permutation_app.
{ exact sc_wl_B_nc_ho. } { exact sc_wl_X_ho. }
```

Each of `sc_wl_A_ho`, `sc_wl_B_nc_ho`, `sc_wl_X_ho` is proved by
`NoDup_Permutation` (as at :15978 and :16788), with membership
discharged by the per-connection bridges below. `sc_wl_X_ho` needs
additionally `NoDup (map canon_rename wl2p_x)`, i.e. injectivity of
`canon_rename` on `wl2p_x` — a new lemma
`canon_rename_inj_on_wl2p_x` (see (c) and Risks).

Which sub-lemmas must be HO-generalised, and how:

- **`sc_wl_A` → `sc_wl_A_ho`.** Replace the `Hmap` identity
  (:15961–15976, `crw2_id_of_noho` + `canon_rename_id_of_wire_link`)
  by a non-crossing bridge
  `wire_link A Ar sc_N2 a b r1 cc = Some (canon_rename (crw2 lN))`
  for `wire_link A Ar N a b r1 cc = Some lN`,
  `is_crossing_r1_conn cc = false` (HO analogue of `bridge_r2_nc`
  :15280, whose conclusion is `= Some lN` under `Hnoho`). The reverse
  membership direction needs the existence form: from an `sc_N2`
  link with `is_crossing_r1_conn cc = false`, build the `N` link
  endpoint-wise (comb terminal `e`, or `freshen_pr A N pr` in the
  hand-off case) and apply the bridge. Core new inputs:
  `comb_of_N_resolve_non_r2_ho` and `scN2_res_of_comb_ho_strong`
  :14660; endpoint step via `bridge_ep` :11265 (`comm_map (rw2e e)`
  `= rw2'e e`, no `HabM1`) in the unbound case.
- **`sc_wl_B_nc` → `sc_wl_B_nc_ho`.** Mirror of the above with
  `bridge_r1_nc` :15388, `comb_of_N_resolve_non_r1_ho`,
  `scN1_res_of_comb_ho_strong` :16155, and the endpoint step via
  `bridge_ep_r1` :11383 — **except** `bridge_ep_r1` takes `HabM1`
  (:11385); drop it by case-splitting on `is_bound_port` of the comb
  terminal (unbound ⇒ `comb_terminal_not_abcd` :15597 +
  `cm_fixes_agent` :11227; bound ⇒ fresh shift `cm_fresh1` :3027).
  Do not use the identity rewrites `Hmap` :16762 / `Hmap2` :16773
  (`crw1'_id_of_noho` :16307, `crw1'_id_of_noho` usage at :16785).
- **Bridges.** `bridge_r1_x_of_one_crossing` → HO with the *same*
  statement (orientation already `sc_N1 → canon_rename → sc_N2`).
  `bridge_r2_x_of_one_crossing` → HO with a **restated** conclusion
  (see (b)); the wrappers `bridge_r1_x_noho` / `bridge_r2_x_noho`
  follow mechanically, keeping the `wire_link_N_not_main_main_*`
  elimination and the two-endpoint case split verbatim.
- **Partition disjointness.** `wl1p_partition` / `wl2p_partition`
  need `NoDup (wl1p_nc ++ wl1p_x)` resp. `NoDup (wl2p_nc ++ wl2p_x)`,
  i.e. disjointness. The `In`-iff part is routine from the
  `flat_map` definitions (:11587–11600, :16707–16713 and the new
  `wl2p_x`). Disjointness is the crux — see (d) and Risks.

### (b) `bridge_r2_x_of_one_crossing` → HO: trace and replacements

Current proof, :14846–14969. Every `Hnoho` / `HabM1` use:

| Line(s) | Use | HO replacement |
|---|---|---|
| :14854–14856 | Signature hypotheses `Hnoho`, `HabM1`. | **Delete both.** New statement (restated, see below). |
| :14870–14871 | `scN2_res_eq_comb_of_noho bi qi …` / `… bj qj …` giving `qi = ei`, `qj = ej`. | **New** `scN2_res_comb_ho_strong` : `exists B e, comb_resolve B p = Some e /\ (resolve … = Some (rw2'e e) \/ exists pr i cc, … /\ resolve … = Some (freshen_pr A sc_N2 pr))`. Must be proved first (forward direction; mirror of `scN1_res_comb_of_noho` :14171, using `comb_resolve_exists_of_scN2_resolve` :13407 + `comb_filter_r1_term` + `t_chain_terminal_unique`). |
| :14872 | `rewrite Heq_i, Heq_j` (collapses `qi, qj` to `ei, ej`). | Gone: keep `qi, qj` and relate them to `ei, ej` through the endpoint lemma below. |
| :14873–14878 | Partner `g` of `jN`; `comb_resolve_r1res_to_r2partner` :14219. | **Keep verbatim** (`Hnoho`-free). |
| :14880–14882 | `r1_jump bj = Some jN`; `comb_commonality_r1_jump` :14012. | **Keep verbatim** (`Hnoho`-free). |
| :14884 | `scN1_res_eq_comb_of_noho g ei …` ⇒ `sc_N1 g = Some ei`. | `scN1_res_of_comb_ho_strong` :16155 ⇒ `sc_N1 g = Some (rw1e ei)` or `Some (freshen_pr A sc_N1 pr)`. |
| :14886 | `scN1_res_eq_comb_of_noho jN ej …` ⇒ `sc_N1 jN = Some ej`. | `scN1_res_of_comb_ho_strong` :16155, similarly. |
| :14887–14900 | Extract `cc2` from `jN`'s `r2` wire-boundness (`bound_pos_of` / `conn_of_bound`, `find_some`). | **Keep verbatim.** |
| :14919–14926, :14948–14955 | `has_agent A N (fst ei)` / `(fst ej)` via `comb_resolve_result_in_N` + `is_wire_bound_pos_ab` / `_cd`. | **Keep verbatim** (needed for the endpoint case split). |
| :14931–14939, :14960–14968 | `unfold wire_link … canon_rename_mk_link` :10162, then `comm_map_fixes_agent_ab … HabM1` :14935–38, :14964–67. | **New endpoint lemma** `scN1_scN2_terminal_comm_map` (below), applied once per endpoint (`ei`, `ej`). This is the only `HabM1` use in the whole proof. |

**Restated HO conclusion.** The Hnoho statement

```coq
exists cc2, In cc2 (ru_conn r2) /\
  wire_link A Ar sc_N1 c d r2 cc2 = Some (canon_rename (mk_link qi qj))
```

is **false HO** in the fresh cases: if `ei` is `r1`-bound
hand-off, `qi = freshen_pr A sc_N2 pr` and `comm_map (fst qi)` is
not `freshen_pr A N pr` in general (see (c)). State instead:

```coq
Local Lemma bridge_r2_x_of_one_crossing_ho (cc1 : connection A)
  (p1 p2 qi qj jN : port_ref)
  (Hcc1 : In cc1 (ru_conn r1))
  (Hwp12 : wire_partner_of A Ar a b r1 p1 = Some p2)
  (Hres_sc_1 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p1 = Some qi)
  (Hres_sc_2 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p2 = Some qj)
  (Hres_N_1 : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p1 = Some jN)
  (Hcross : is_wire_bound_pos A Ar c d r2 jN = true) :
  exists cc2 l2, In cc2 (ru_conn r2) /\
    wire_link A Ar sc_N1 c d r2 cc2 = Some l2 /\
    canon_rename l2 = mk_link qi qj.
```

The endpoint lemma that discharges the final step (shared by both
bridges, and the generalisation of the 4-case split in
`cross_resolve_comm_ho` :16936–16979 minus the jump step):

```coq
Local Lemma scN1_scN2_terminal_comm_map (p1 p2 e : port_ref) (B1 B2 : nat)
  (Hp1 : is_wire_bound_pos A Ar a b r1 p1 = true)
  (Hp2 : is_wire_bound_pos A Ar c d r2 p2 = true)
  (Hcomb1 : comb_resolve B1 p1 = Some e)
  (Hcomb2 : comb_resolve B2 p2 = Some e) :
  exists t1 t2,
    resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p1 = Some t1 /\
    resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p2 = Some t2 /\
    (comm_map sc_M sc_M1 sc_M2 (fst t2), snd t2) = t1.
```

Proof: destruct both `_strong` converses, case-split on
`is_bound_port r1 e` / `is_bound_port r2 e`:

- both unbound: `rw1e e = e` (`rw1e_id_of_not_bound` :12483),
  `rw2'e e = e` (`rw2e_id_of_not_bound` :12931), `comm_map` fixes
  `e` by `comb_terminal_not_abcd` :15597 + `cm_fixes_agent` :11227.
- `r1`-bound, `r2`-unbound: `t2 = freshen_pr A N pr1`
  (`rw1e_fresh_of_handoff` :16224), `t1 = freshen_pr A sc_N2 pr1`,
  `cm_fresh1` :3027.
- `r2`-bound, `r1`-unbound: `t1 = freshen_pr A N pr2`
  (`rw2e_fresh_of_handoff` :16245), `t2 = freshen_pr A sc_N1 pr2`,
  `cm_fresh2p` :3085.
- both bound: `fst e ∈ {a,b} ∩ {c,d}`, impossible by `Hdisj`.

`bridge_r1_x_of_one_crossing` → HO needs the analogous trace:
:15053–15054 `scN1_res_comb_of_noho` → `comb_resolve_exists_of_scN1_resolve`
:13690 (fresh branches killed by `wire_bound_partner_not_None`
:14731); :15060 `comb_resolve_r2res_to_r1partner` :14329 and
:15065 `comb_commonality_r2_jump` :14312 kept verbatim; :15066–15067
`scN2_res_of_comb_of_noho` → `scN2_res_of_comb_ho_strong` :14660 +
endpoint lemma; :15118–21 / :15147–50 `comm_map_fixes_agent_ab`
dropped the same way. Its statement needs no restatement.

### (c) `canon_rename`: involution / idempotence — where it enters, and what is needed

**No involution or idempotence lemma exists, and neither is true in
general.** `canon_rename` (:883) is `mk_link ∘ cm_pair_link`, and
`comm_map` moves ids between the three blocks in one direction only
(`cm_fresh1` :3027 `N → sc_N2`, `cm_fresh2p` :3085 `sc_N1 → N`,
`cm_id` :159 identity block). Applying `canon_rename` twice to a
`wl1p_x` link with a fresh terminal (e.g. `freshen_pr A sc_N2 pr`,
an `r1` hand-off) does not return the `sc_N1` link: `comm_map`
on a `sc_N2`-fresh id falls in the `x > sc_M1` shift branch
(`cm_r2` :183), not in `cm_fresh1`'s inverse. Do not attempt
`canon_rename (canon_rename l) = l` or `canon_rename l = l` on
crossing links.

Where `canon_rename` actually enters, and the lemma needed:

1. **Only through `canon_rename_mk_link` :10162** — reducing
   `canon_rename (mk_link qi qj)` to `mk_link (comm_map … qi) …`.
   This is the sole bridge between link-level and endpoint-level
   statements (used at :14934, :14963, :15117, :15146).
2. **Endpoint correspondence is the new lemma**
   `scN1_scN2_terminal_comm_map` in (b):
   `(comm_map (fst t2), snd t2) = t1` for `sc_N1` / `sc_N2`
   resolutions of two starts with a common comb terminal. This is
   the correct HO replacement for " `comm_map` fixes `ei` " and
   for the (false) involution claim: it says `canon_rename` sends
   the `sc_N1` link to the `sc_N2` link, once.
3. **Non-crossing idempotence** (`canon_rename l = l`) is needed
   only in the `Hnoho` proofs (`sc_wl_A` :15974,
   `sc_wl_B_nc` :16771). HO, `sc_wl_A_ho` / `sc_wl_B_nc_ho` do
   not need it: they use the `canon_rename (crw2 lN)` /
   `canon_rename (crw1' lN)` bridge form, where `bridge_ep`
   :11265 / the comb-case split (for `bridge_ep_r1` :11383, dropping
   its `HabM1`) handles fresh terminals via `cm_fresh1` / `cm_fresh2p`.
4. **Injectivity on `wl2p_x`** (`canon_rename_inj_on_wl2p_x`):
   needed for `NoDup (map canon_rename wl2p_x)` in `sc_wl_X_ho`.
   Route: from `canon_rename l1 = canon_rename l2`, recover the
   common comb terminals of both endpoints via
   `scN1_res_comb_ho_strong` / `comb_resolve_exists_of_scN1_resolve`,
   use determinism of `comb_resolve` + `t_chain_terminal_unique`
   to identify the terminals, then rebuild `l1 = l2`. This is new
   work; the global `comm_map` injectivity facts (e.g. :736–799)
   alone do not suffice, because `mk_link` ordering and the fresh
   cases must be handled.

### (d) Ordered decomposition, dependency graph, and parallel waves

New lemmas (all `_ho` / new names; Hnoho lemmas untouched):

1. `scN2_res_comb_ho_strong` — forward `sc_N2` resolution → comb
   terminal, strong form. Deps: `comb_resolve_exists_of_scN2_resolve`
   :13407, `comb_filter_r1_term`, `resolve_ho_gives_t_chain`,
   `t_chain_terminal_unique`.
2. `comb_of_N_resolve_non_r2_ho` / `comb_of_N_resolve_non_r1_ho` —
   forward `N` resolution → comb terminal, with fresh alternative.
   Deps: only material before :15424 (`comb_resolve_of_N_resolve_non_r2`
   :15212, `_non_r1` :15322 as templates; `comb_filter_*`).
3. `scN1_scN2_terminal_comm_map` — endpoint lemma in (b).
   Deps: `scN2_res_of_comb_ho_strong` :14660,
   `scN1_res_of_comb_ho_strong` :16155, `rw*_e_fresh_of_handoff`,
   `comb_terminal_not_abcd` :15597, `cm_fresh1` :3027, `cm_fresh2p` :3085.
4. `bridge_r1_nc_ho` / `bridge_r2_nc_ho` + existence forms — Deps:
   (2), `scN*_res_of_comb_ho_strong`, `bridge_ep` :11265.
5. `bridge_r1_x_of_one_crossing_ho`, `bridge_r2_x_of_one_crossing_ho`
   (restated), `bridge_r1_x_ho`, `bridge_r2_x_ho` — Deps: (1), (3),
   `comb_resolve_exists_of_scN1_resolve` :13690,
   `comb_commonality_*`, `comb_resolve_*res_to_*partner`, all
   `Hnoho`-free; keep the `cc`-extraction bodies verbatim.
6. `wl2p_x` definition + raw `In`-split partition lemmas for `wl1p`
   / `wl2p` — Deps: definitions only (:11587–11600, :16707–16713).
7. `crossing_status_unique_scN2` / disjointness — Deps: (1), (5);
   see Risks. Blocks (8) and (10).
8. `wl1p_partition` / `wl2p_partition` — Deps: (6), (7),
   `remove_dup_links_permutation` (`HalfSwap.v:1548`).
9. `sc_wl_A_ho`, `sc_wl_B_nc_ho` — Deps: (4).
10. `canon_rename_inj_on_wl2p_x` — Deps: (3).
11. `sc_wl_X_ho` — Deps: (5), (8), (10), plus crossing-status transfer
    (`cc2` crossing `r2` ⇒ counterpart `cc1` crossing `r1`, and
    conversely — extract from `Hcross` / `Hres_N_*` inside (5)).
12. `sc_wl_block` — Deps: (8), (9), (11). Assembly in (a).

Dependency graph:

```
(1) scN2_res_comb_ho_strong ──────────────┐
(2) comb_of_N_resolve_*_ho ──> (4) nc bridges ──> (9) A_ho / B_nc_ho ──┐
(1) ──> (5) crossing bridges <── (3) endpoint lemma ──> (10) injectivity │
(6) raw splits ──────────────────────────> (8) partitions <── (7) disjointness <── (5)
(5) ──> (11) sc_wl_X_ho <── (8), (10) ───────────────────────────────────> (12) sc_wl_block
```

Parallel waves (disjoint insertion regions; waves are serial only
where a dependency forces it):

- **Wave 1 (parallel, disjoint regions).**
  - W1a: (1) inserted just before :14846 (after `resolve_N_Some_of_scN2_Some`
    :14750) — depends only on material before :14211.
  - W1b: (2) inserted just after :15423 (after `bridge_r1_nc`).
  - W1c: (3) inserted just after :16263 (after `rw2e_fresh_of_handoff`)
    — depends only on :14594–16155 and :15597.
  - W1d: (6) `wl2p_x` + raw splits inserted just after :16713
    (after `wl2p_nc`); the `wl1p` raw split may go just after :11600.
- **Wave 2 (parallel, disjoint regions).**
  - W2a: (4) non-crossing bridges, appended to the W1b block after
    :15423, using (2).
  - W2b: (5) crossing bridges + (10) injectivity, appended to the
    W1c block after :16263, using (1) and (3).
  - W2c: (9) `sc_wl_A_ho` after :16034 (uses (4) only via (2) +
    `scN2_res_of_comb_ho_strong` :14660) and `sc_wl_B_nc_ho` after
    :16810 (uses (4) via (2) + `scN1_res_of_comb_ho_strong` :16155).
    These two regions are disjoint from each other and from W2a/W2b.
- **Wave 3 (serial on Wave 2).** (7) disjointness investigation and
  proof (may need a scratch counterexample check first), then (8)
  partitions in the Wave-1 definition regions is *not* possible if
  (7) depends on (5) — insert the `Permutation` partition lemmas in
  the W2c region after :16810 instead.
- **Wave 4.** (11) `sc_wl_X_ho` after :16810, then (12)
  `sc_wl_block` at :17005–17008 (the only edit to existing text).

## Risks and open questions

1. **Partition disjointness may be false as stated, or hard.**
   The gap comment :16995–16997 frames it as "two `r1` connections
   materialising the same link in `sc_N2` have the same `N`-crossing
   status". The `sc_N2` resolution `qi` alone does not record
   whether the underlying `N` walk stopped at an `r2`-wire-bound
   port (crossing) or at the comb terminal `e` itself (non-crossing):
   `scN2_res_of_comb_ho_strong` gives `rw2'e e` / `freshen_pr A sc_N2`
   in both cases. A worker must first try to prove
   `crossing_status_unique_scN2` (e.g. via uniqueness of the comb
   terminal given `qi`, plus a link-uniqueness argument on the last
   `N` step), and if that fails, look for a counterexample before
   committing to `wl1p_partition`. **Fallback assembly:** avoid
   `NoDup (wl1p_nc ++ wl1p_x)` by proving `sc_wl_block` from raw
   `flat_map` lists with `remove_dup_links_permutation`
   (`HalfSwap.v:1548`) and per-connection bridges, provided the
   connection-level map `cc1 ↦ cc2` is injective — which itself
   needs the same uniqueness argument at connection level
   (`wire_positions` is a permutation, `conn_valid` :78–79).
   Do not start Wave 3 until this is resolved.
2. **`bridge_r2_x_of_one_crossing` cannot keep its Hnoho statement.**
   See (b)/(c): with `qi = freshen_pr A sc_N2 pr` the claimed
   `canon_rename (mk_link qi qj)` is not the `sc_N1` link. Any
   worker who tries to drop `Hnoho` in place will fail at
   :14935–38 / :14964–67. The restated existential form in (b) is
   the fix; `sc_wl_X_ho` only needs that form.
3. **Forward `scN2` lemma is missing, unlike `scN1`.**
   `comb_resolve_exists_of_scN1_resolve` :13690 has strong,
   killable fresh branches; `comb_resolve_exists_of_scN2_resolve`
   :13407 has weak ones. `scN2_res_comb_ho_strong` (Wave 1a) is
   on the critical path for both crossing bridges and for the
   reverse direction of `sc_wl_A_ho`. Estimate it as a full
   lemma, not a rewrite of `scN2_res_eq_comb_of_noho` :14092
   (whose `Hnoho` kills at :14127–14128 become real cases).
4. **`HabM1` elimination in `bridge_ep_r1`.** `bridge_ep_r1`
   :11383 takes `HabM1` (:11385) for `a`/`b` ports kept by both
   rewires. In the comb-terminal case split this case is excluded
   when unbound (`comb_terminal_not_abcd` :15597) and is a fresh
   case when bound (`cm_fresh1` :3027). If a worker instead uses
   `bridge_ep_r1` directly in `sc_wl_B_nc_ho`, `HabM1` re-enters
   and `sc_wl_block` (which has no `HabM1`) cannot be discharged.
5. **`canon_rename_inj_on_wl2p_x` is uncharted.** No injectivity
   lemma for `canon_rename` on wire links exists. If it proves
   hard, alternative: prove `sc_wl_X_ho` by `Permutation` through
   the raw `flat_map` forms + `remove_dup_links_permutation`,
   avoiding `NoDup (map canon_rename …)` entirely.
6. **Crossing-status transfer for `sc_wl_X_ho`.** The bridges give
   a counterpart connection; `sc_wl_X_ho` membership additionally
   needs `is_crossing_r1_conn cc1 = true` from
   `is_crossing_r2_conn cc2 = true` (and vice versa). This follows
   from the `Hcross` / `Hres_N_*` data inside the bridges but is
   not stated anywhere; budget one small lemma per direction.
7. **Keep Hnoho lemmas.** They are proved and used as templates;
   deleting them would lose the `cc`-extraction bodies that the
   `_ho` versions reuse verbatim. New lemmas must use fresh names
   (`_ho` suffix) to avoid collisions in the `Local` namespace.

## Recommendation

Proceed in the four waves above, with Wave 1 (four independent
workers, disjoint insertion regions) started in parallel and Wave 3
(disjointness) gated on a proof attempt / counterexample search for
`crossing_status_unique_scN2`. Two decisions should be recorded
before Wave 2: (i) adopt the restated `bridge_r2_x_of_one_crossing_ho`
conclusion in (b) — do not generalise the Hnoho statement in place;
(ii) route all `comm_map` reasoning through
`scN1_scN2_terminal_comm_map` and the comb-terminal case split, never
through `comm_map_fixes_agent_ab` / `HabM1`. The assembly in (a) is
then mechanical. If disjointness (Risk 1) turns out false, fall back
to the raw-`flat_map` + `remove_dup_links_permutation` assembly
before writing `sc_wl_X_ho` / the partitions, since that changes
what (8) and (11) should state.
