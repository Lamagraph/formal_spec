# Proof-Strategy Analysis — #94 S3: discharge `sc_wl_block` (lens: Infrastructure / reuse inventory)

## Statement

Target (unchanged, `Admitted`, `src/INet/Commutation.v:17005-17008`):

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

Consumed only by `sc_ni_links` (`:17034-17052`, via `rewrite <- map_app; exact sc_wl_block`
at `:17046-17047`) and hence by `step_commuting` (`:17062-17063`). Block definitions:
`wl1/wl2/wl1p/wl2p` at `:901-904` (`wire_links` over `N`/`sc_N2`/`sc_N1`),
`cwl1s/cwl2s` at `:961-968` (`map crw2/crw1'` over filtered `wl1/wl2`),
`wl1p_nc/wl1p_x` at `:11599-11600`, `wl2p_nc` at `:16713`.
S3 as planned in `tasks/detailed_plan.md:248-269` is: prove the HO crossing bridge
`bridge_r2_x` as a link-level lift of S2 via `wire_link_Some_char` +
`canon_rename_mk_link` (generalizing `bridge_r2_x_noho` / `*_of_one_crossing`),
then discharge `sc_wl_block` from `sc_wl_A` / `sc_wl_B` / `sc_wl_partition`.
**That plan text overstates what is banked** (see Landscape §F): `sc_wl_B`,
`sc_wl_partition`, `wl2p_x`, and `bridge_r2_x` itself do not exist, and the
banked `sc_wl_A`/`sc_wl_B_nc` are `Hnoho`-only. This report catalogues, with
exact statements, everything reusable, its `Hnoho`/`HabM1` dependence, and
whether an HO version is needed. All line numbers are HEAD `6e75842`
(`feature/94-confluence`); statements were transcribed from the sources by
read/grep (no `rocq-mcp` tool was exposed in this session; `dune build` is
reported green and was not re-run). `Hnoho` abbreviates the recurring
`forall r, (r = r1 \/ r = r2) -> forall cc, In cc (ru_conn r) -> handoff_port A cc = None`;
`HabM1` abbreviates `a <= sc_M1 /\ b <= sc_M1`.

## Landscape

### A. S2 machinery — all `Hnoho`-/`HabM1`-free, all `Qed`

| Item | File:line | Exact statement (premises → conclusion) | Hnoho / HabM1 | HO needed for S3? |
|---|---|---|---|---|
| `cross_resolve_comm_ho` | Commutation.v:16913-16919 | `(f j t)`, `Hf: is_wire_bound_pos a b r1 f`, `Hjump: r1_jump f = Some j`, `Hcross: is_wire_bound_pos c d r2 j`, `Hres: resolve_ho sc_N1 c d r2 sc_bb2 j = Some t` → `resolve_ho sc_N2 a b r1 sc_bb1 f = Some (comm_map sc_M sc_M1 sc_M2 (fst t), snd t)` | none | **Core input.** No caller yet; S3's bridge must consume it (or its proof pattern). Note orientation: `sc_N1` → `sc_N2` via `comm_map`. |
| `scN2_res_of_comb_ho` | :14594-14602 | `(p e B)`, `Hp` r1-wire-bound `p`, `Hcomb: comb_resolve B p = Some e` → `(is_bound_port r1 e = false /\ resolve_ho sc_N2 a b r1 sc_bb1 p = Some (rw2'e e)) \/ (exists pr, is_bound_port r1 e = true /\ wire_partner_of r1 e = None /\ resolve_ho sc_N2 … p = Some (freshen_pr A sc_N2 pr))` | none | No (already HO) but **zero callers** — only the `_strong` form is used. Prefer `_strong`. |
| `scN2_res_of_comb_ho_strong` | :14660-14670 | As above; hand-off branch additionally existentially returns `i cc` with `bound_pos_of … = Some i`, `conn_of_bound … i = Some cc`, `In cc (ru_conn r1)` | none | **Yes — reuse as-is.** Sole use: `cross_resolve_comm_ho` `:16936`. |
| `scN1_res_of_comb_ho` | :16089-16097 | Mirror: `Hp` r2-wire-bound `p` → unbound: `resolve_ho sc_N1 c d r2 sc_bb2 p = Some (rw1e e)`; bound: `exists pr, … /\ resolve … = Some (freshen_pr A sc_N1 pr)` | none | No (already HO), zero callers; prefer `_strong`. |
| `scN1_res_of_comb_ho_strong` | :16155-16165 | As above; hand-off branch returns `pr i cc`, `bound_pos_of … = Some i`, `conn_of_bound … i = Some cc`, `In cc (ru_conn r2)` | none | **Yes — reuse as-is.** Used `:16938, :16960`. |
| `comb_commonality_r1_jump_rev` | :14034-14038 | `(f e j B)`, `Hjump: r1_jump f = Some j`, `Hcross` r2-wire-bound `j`, `Hcomb: comb_resolve B j = Some e` → `exists B', comb_resolve B' f = Some e` | none | **Yes — reuse as-is** (only use `:16935`; the forward `comb_commonality_r1_jump` is the noho-era direction). |
| `comb_terminal_not_abcd` | :15597-15603 | `(B p e)`, `Hcomb`, `Hwb: is_wire_bound_pos r1 p \/ is_wire_bound_pos r2 p`, `Hnb1/Hnb2` unbound for r1/r2, `Hage: has_agent A N (fst e)` → `fst e <> a /\ <> b /\ <> c /\ <> d` | none | **Yes — reuse as-is.** The `HabM1`-free fix for fixing `comm_map` on plain terminals (use `:16947-16950`). |
| `rw1e_fresh_of_handoff` | :16224-16229 | `(e pr i cc)`, `bound_pos_of r1 e = Some i`, `conn_of_bound (ru_conn r1) i = Some cc`, `In cc (ru_conn r1)`, `handoff_port A cc = Some pr`, `wire_partner_of r1 e = None` → `rw1e e = freshen_pr A N pr` | none | **Yes — reuse as-is** (only use `:16966`). Consumes exactly the `_strong` hand-off payload. |
| `rw2e_fresh_of_handoff` | :16245-16250 | Mirror for `rw2'e` / r2 / `freshen_pr A N pr` | none | **Yes — reuse as-is** (only use `:16957`). |
| `wire_bound_partner_not_None` | :14731-14736 | Generic `(a1 a2 r g i cc)`: `is_wire_bound_pos … g = true`, `wire_partner_of … g = None`, `bound_pos_of … g = Some i`, `conn_of_bound (ru_conn r) i = Some cc` → `False` | none | **Yes — reuse as-is.** Kills the strengthened trichotomy fresh branches (`:16981, :16983`); the analogous kill for a strengthened scN2 trichotomy. |

### B. Trichotomy mirror — the asymmetry that matters most

| Item | File:line | Exact statement | Hnoho / HabM1 | HO needed for S3? |
|---|---|---|---|---|
| `comb_resolve_exists_of_scN1_resolve` (**strengthened**) | :13690-13713 | `(n p t)`, `Hp: has_agent A N (fst p)`, `Hpa/Hpb: fst p <> a/b`, `Hres: resolve_ho sc_N1 c d r2 n p = Some t` → `exists B e, comb_resolve B p = Some e` **∨** `exists pr B pre bl g i cc` with `comb_walk B p = pre ++ bl :: nil`, `far_endpoint A N bl = Some g`, `is_wire_bound_pos r2 g`, `wire_partner_of r2 g = None`, `bound_pos_of r2 g = Some i`, `conn_of_bound (ru_conn r2) i = Some cc`, `In cc (ru_conn r2)`, `handoff_port A cc = Some pr`, `t = freshen_pr A sc_N1 pr` **∨** same shape for r1 with `t = freshen_pr A N pr` | none | **No — done.** Fresh branches are *not* definitionally empty, but each carries `Hwb + Hwp(None) + Hbp + Hcc`, so they are uninhabitable modulo `wire_bound_partner_not_None` (as used `:16980-16983`). Callers: `:14183` (`scN1_res_comb_of_noho`, Hnoho), `:16933` (`cross_resolve_comm_ho`). |
| `comb_resolve_exists_of_scN2_resolve` (**not strengthened**) | :13407-13412 | `(n p t)`, `Hp`, `Hpc/Hpd: fst p <> c/d`, `Hres: resolve_ho sc_N2 a b r1 n p = Some t` → `exists B e, comb_resolve B p = Some e` **∨** `is_fresh_handoff_target A Ar sc_N2 r1 t` **∨** `is_fresh_handoff_target A Ar N r2 t`, where `is_fresh_handoff_target` is `WireResolveProps.v:473-475`: `exists pr, (exists c, In c (ru_conn r) /\ handoff_port A c = Some pr) /\ e = freshen_pr A N pr` | none | **Yes, if S3 enters from an `sc_N2` resolution** (the `bridge_r2_x_noho` orientation). Strengthen exactly as the scN1 mirror was (fuel induction; fresh branches expose `pr B pre bl g i cc` + `comb_walk` + `wire_bound`/`partner=None`/`bound_pos`/`conn_of_bound` + `t = freshen_pr …`), then fresh branches die by `wire_bound_partner_not_None`. Both current callers are Hnoho-only and kill fresh branches by unfolding `is_fresh_handoff_target` and rewriting with `Hnoho`: `:14104` + `:14127-14128` (`scN2_res_eq_comb_of_noho`), `:16834` + `:16882-16883` (`cross_resolve_comm_noho`). No HO caller exists. |

### C. Canon / `comm_map` / predicate / `wire_link` transfer layer

| Item | File:line | Exact statement | Hnoho / HabM1 | HO needed for S3? |
|---|---|---|---|---|
| `wire_link_Some_char` | WireResolveProps.v:824-832 | Generic `(A Ar N a1 a2 r c l)`, `wire_link A Ar N a1 a2 r c = Some l` → `exists i j qi qj, wire_positions A c = Some (i,j) /\ resolve_ho N … (Ar(lhs)+Ar(rhs)) (bound_port_of_pos … i) = Some qi /\ … j … = Some qj /\ l = mk_link qi qj` | none | **No — core bridge tool.** Used throughout `bridge_*`; HO bridge does the same on `sc_N2`/`sc_N1`. |
| `wire_link_canonical` | WireResolve.v:170-173 | Generic: `wire_link … = Some l` → `l = mk_link (fst l) (snd l)` | none | No. Feeds `crw*_id_of_noho` canonicality premises (`sc_wl_A :15973`, `sc_wl_B_nc :16785`); HO bridges keep the premise, drop the `Hnoho` conclusion instead. |
| `canon_rename_mk_link` | :10162-10165 | `canon_rename (mk_link e1 e2) = mk_link (comm_map … (fst e1), snd e1) (comm_map … (fst e2), snd e2)` | none | **No — core bridge tool** (only uses `:10193, 10219, 10254, 14934, 14963, 15117, 15146`). |
| `canon_rename_id_of_wire_link` | :15859-15865 | `(cc Hcc: In cc (ru_conn r1) l)`, `wire_link N a b r1 cc = Some l`, `is_crossing_r1_conn cc = false`, `Hnoho` → `canon_rename l = l` | **Hnoho only** | **Yes.** HO version: endpoints via `wire_link_Some_char` + comb converses; fix `comm_map` per endpoint with `cm_fixes_agent` + `comb_terminal_not_abcd` (plain) / `cm_fresh1`/`cm_fresh2p` (hand-off), not `resolve_ho_terminal_not_abcd` + `Hnoho`. Used only by `sc_wl_A :15974`. |
| `canon_rename_id_of_wire_link_r2` | :16519-16525 | Mirror for `r2` / `is_crossing_r2_conn` | **Hnoho only** | **Yes** (same shape). Used only by `sc_wl_B_nc :16771`. |
| `crw2_id_of_noho` | :15738-15742 | `(l)`, `Hcan: l = mk_link (fst l) (snd l)`, `Hnoho` → `crw2 l = l` | **Hnoho only** | **Yes** if the `cwl1s` side is re-proved HO; via HO `rw2_id` / per-endpoint fresh case analysis (`rw2e_fresh_of_handoff` + `cm_fresh2p`). Used only `sc_wl_A :15973`. |
| `crw1'_id_of_noho` | :16307-16311 | `(l)`, `Hcan`, `Hnoho` → `crw1' l = l` (via `rw1'_id_of_noho :16297-16304`, `Hnoho`) | **Hnoho only** | **Yes** (mirror). Used only `sc_wl_B_nc :16785`. |
| `cm_fixes_agent` | :11227-11229 | `(x)`, `has_agent A N x`, `x <> a`, `<> b`, `<> c`, `<> d` → `comm_map sc_M sc_M1 sc_M2 x = x` | none | **No — reuse.** This plus `comb_terminal_not_abcd` replaces `HabM1` (see next row). |
| `cm_fixes_agent_ab` | **NOT FOUND** | — | — | The banked name is `comm_map_fixes_agent_ab` (`:11241-11243`): `(x)`, `has_agent A N x`, **`HabM1` only** → `comm_map … x = x`. Do not cite `cm_fixes_agent_ab`. Its `HabM1` use is *false on the `t_cross` witness* (S2 analysis-4 §Statement: `a = 6`, `M1 = 5`), so any HO bridge must avoid it in favour of `cm_fixes_agent` + `comb_terminal_not_abcd`. Callers to replace: `bridge_r2_x_of_one_crossing :14935-14938, :14964-14967`, `cross_resolve_comm_noho` (`Hpair`). |
| `cm_fresh1` | :3027-3028 | `(x)`, `In x (map fst (nt_agents (ru_rhs r1)))` → `comm_map … (fresh_id A N x) = fresh_id A sc_N2 x` | none | No — reuse (hand-off r1 case; `In` discharged via `handoff_in_rhs`, as `:16970`). |
| `cm_fresh2p` | :3085-3086 | `(x)` → `comm_map … (fresh_id A sc_N1 x) = fresh_id A N x` | none | No — reuse (hand-off r2 case, unconditional). |
| `pred_iff_crossing` | :15918-15921 | `(cc l)`, `wire_link N a b r1 cc = Some l` → `(negb (is_main_main_link c d l) && negb (link_incident_wire_bound … c d r2 l) = true) <-> is_crossing_r1_conn cc = false` | none | No — reuse for both `sc_wl_A` (`:15974, :15985, :16004`) and any HO `sc_wl_A`. |
| `pred_iff_crossing_r2` | :16580-16583 | Mirror: `… a b … <-> is_crossing_r2_conn cc = false` | none | No — reuse (`sc_wl_B_nc :16798, :16804`). |
| `wire_link_scN1_eq_of_N` | :16360-16366 | `(cc Hcc: In cc (ru_conn r2) l)`, `wire_link N c d r2 cc = Some l`, `is_crossing_r2_conn cc = false`, `Hnoho` → `wire_link sc_N1 c d r2 cc = Some l` | **Hnoho only** | **Yes.** HO version must go through `scN1_res_of_comb_ho(_strong)` (terminal may be `rw1e e` / `freshen_pr A sc_N1 pr`), not `resolve_scN1_eq_of_N` (`:16345-16353`, Hnoho). Used only `sc_wl_B_nc :16731, :16806`. |
| `resolve_N_Some_of_scN1_Some` | :16616-16621 | `(n p t)`, `has_agent A N (fst p)`, `fst p <> a/b`, `resolve_ho sc_N1 c d r2 n p = Some t`, `Hnoho` → `exists q, resolve_ho N c d r2 n p = Some q` | **Hnoho only** | **Yes, if used at all.** It is the "pull an `sc_N1` resolution back to `N`" step in `sc_wl_B_nc :16756-16758` (contradiction when `N` link is `None`). An HO analogue needs the strengthened scN1 trichotomy instead of `Hnoho` killing fresh branches. |
| Mirrors (same shape, not in brief but load-bearing) | `wire_link_scN2_eq_of_N` :15828-15834; `resolve_N_Some_of_scN2_Some` :14750-14755; `resolve_scN2_eq_of_N` :15812-15820; `resolve_scN1_eq_of_N` :16345-16353 | `wire_link`/`resolve` transfer `N ↔ sc_N2`/`sc_N1` under non-crossing + `Hnoho` | **Hnoho only** | **Yes** — all four are HO-blocked; each should be re-proved from `scN*_res_of_comb_ho(_strong)` + the (strengthened) trichotomies. |

### D. Permutation / NoDup infrastructure (used by `sc_wl_A` :15978 and `sc_wl_B_nc` :16788)

| Item | File:line | Exact statement | Hnoho / HabM1 | HO needed for S3? |
|---|---|---|---|---|
| `NoDup_Permutation` | Stdlib `Sorting/Permutation.v:484-485` (imported at Commutation.v:23) | `NoDup l -> NoDup l' -> (forall x, In x l <-> In x l') -> Permutation l l'` | none | No — reuse. HO `sc_wl_*` proofs keep the same two-`NoDup` + pointwise-`In`-iff skeleton. |
| `In_wire_links_of_Some` | :15932-15934 | `(cc Hcc: In cc (ru_conn r1) l)`, `wire_link N a b r1 cc = Some l` → `In l wl1` | none | No — reuse (`sc_wl_A :16003`). |
| `wire_link_Some_of_In_wire_links` | :15941-15943 | `In l wl1` → `exists cc, In cc (ru_conn r1) /\ wire_link N a b r1 cc = Some l` | none | No — reuse (`sc_wl_A :15972, :15983`). |
| `In_wire_links_of_Some_r2` / `wire_link_Some_of_In_wire_links_r2` | :16594-16596 / :16603-16605 | Mirrors for `wl2` / `r2` | none | No — reuse (`sc_wl_B_nc :16699, 16799, 16802`). |
| `In_In_remove_dup_links` | WireResolveProps.v:101-102 | `In x ls -> In x (remove_dup_links ls)` | none | No — reuse (every `wl*p_*` membership step). |
| `In_remove_dup_links` | WireResolve.v:137-138 | `In x (remove_dup_links ls) -> In x ls` | none | No — reuse. |
| `NoDup_remove_dup_links` | HalfSwap.v:1522-1523 | `NoDup (remove_dup_links ls)` | none | No — reuse (plus stdlib `NoDup_filter` for the `filter` side). |

### E. `*_res_eq_comb_of_noho` — the noho pair S2 generalized, and their `Hnoho` uses

| Item | File:line | Exact statement | Hnoho / HabM1 | HO needed for S3? |
|---|---|---|---|---|
| `scN2_res_eq_comb_of_noho` | :14092-14098 | `(p t)`, `Hp` r1-wire-bound `p`, `Hres: resolve_ho sc_N2 a b r1 sc_bb1 p = Some t`, `Hnoho` → `exists B e, comb_resolve B p = Some e /\ t = e` | **Hnoho only** | **Yes — this is the direction S2 did *not* generalize.** Proof: trichotomy `:14104`, fresh branches killed by `Hnoho` `:14127-14128`, terminal identified via `comb_terminal_unbound_of_noho` `:14124` + `rw2e_id_of_not_bound`. HO replacement = strengthened scN2 trichotomy (B) + `scN2_res_of_comb_ho_strong` case split (not `t = e`). Sole callers: `bridge_r2_x_of_one_crossing :14870-14871`. |
| `scN1_res_eq_comb_of_noho` | :14137-14142 | `(p e B)`, `Hp` r2-wire-bound `p`, `Hcomb: comb_resolve B p = Some e`, `Hnoho` → `resolve_ho sc_N1 c d r2 sc_bb2 p = Some e` | **Hnoho only** | **Yes — superseded.** This is the forward comb→splice direction, now generalized (without `Hnoho`, with `rw1e`/`freshen_pr` cases) by `scN1_res_of_comb_ho(_strong)` :16089/:16155. Callers: `bridge_r2_x_of_one_crossing :14884, :14886`. Do not generalize further; use the `_ho_strong` form. |
| (Distinguish) `scN1_res_comb_of_noho` | :14171-14177 | `(p t)`, `Hp`, `Hres: resolve_ho sc_N1 … p = Some t`, `Hnoho` → `exists B e, comb_resolve B p = Some e /\ t = e` | **Hnoho only** | **Yes** if entering from `sc_N1` resolutions in `bridge_r1_x_*`; mirror of `scN2_res_eq_comb_of_noho`. Callers: `bridge_r1_x_of_one_crossing :15053-15054`. The forward mirror `scN2_res_of_comb_of_noho` :14542-14547 (`Hnoho` → `Some e`) is likewise superseded by `scN2_res_of_comb_ho(_strong)`. |

### F. Existing consumers / missing pieces (flagged, not reusable as-is)

- `sc_wl_A` (:15956-16034): `Hnoho` only → `Permutation (map canon_rename cwl1s) wl1p_nc`. Proof chain to HO-ify: `crw2_id_of_noho :15973` → `canon_rename_id_of_wire_link :15974` → `wire_link_scN2_eq_of_N :15987, :16000` → `resolve_N_Some_of_scN2_Some :16028-16031` (contradiction direction). Skeleton (`NoDup_Permutation`, `pred_iff_crossing`, `In_*_wire_links`) is HO-ready.
- `sc_wl_B_nc` (:16718-16810): `Hnoho` only → `Permutation (map canon_rename wl2p_nc) cwl2s`. Chain: `wire_link_scN1_eq_of_N :16731, :16806` → `resolve_N_Some_of_scN1_Some :16756-16758` → `canon_rename_id_of_wire_link_r2 :16771` → `crw1'_id_of_noho :16785`. Same skeleton remark.
- `bridge_r2_x_of_one_crossing` (:14846-14858) and `bridge_r1_x_of_one_crossing` (:15029-15041): **both `Hnoho` + `HabM1`**. `bridge_r2_x_noho` (:14979-14987) and `bridge_r1_x_noho` (:15161-15169): **both `Hnoho` + `HabM1`**. The `bridge_r2_nc`/`bridge_r1_nc` pair (:15280-15286, :15388-15394) are `Hnoho`-only but non-crossing only. No `bridge_r2_x` / `bridge_r1_x` (HO) exists.
- **Not found (do not cite):** `cm_fixes_agent_ab` (real: `comm_map_fixes_agent_ab`, C above); `sc_wl_B`, `sc_wl_partition`, `wl2p_x` / `wl2p_raw_x` (only `wl1p_x` :11600 exists, and only `wl2p_nc` :16713); any `bridge_*_ho`. `scN1_res_of_comb_ho`/`scN2_res_of_comb_ho` (non-strong) and `cross_resolve_comm_ho` currently have **no callers** — S3 is their first consumer.

## Proposed proof structure

Reuse map — each proposed S3 lemma consumes only the infrastructure above; no
new walk induction is expected except the scN2 trichotomy strengthening.

1. **`comb_resolve_exists_of_scN2_resolve_strong`** (new; mirror of :13690). Consumes:
   the scN1 proof as template; fresh branches killed downstream by
   `wire_bound_partner_not_None` (:14731). Needed only if the bridge is stated in
   the `bridge_r2_x_noho` orientation (input `sc_N2` link); if the bridge is
   stated in the `cross_resolve_comm_ho` orientation (input `sc_N1` resolution),
   this step is skipped — decide first (Risk 1).
2. **HO `*_res_eq_comb` pair** (new; generalize §E): `scN2_res_of_comb_ho`-style
   `exists B e, comb_resolve B p = Some e /\ resolve_ho sc_N2 … p = Some (rw2'e e)`
   (or freshening) from a bare `sc_N2` resolution, via (1) + `scN2_res_of_comb_ho_strong`.
   Mirror for `sc_N1` from the already-strengthened :13690 + `scN1_res_of_comb_ho_strong`.
   These replace `scN*_res_eq_comb_of_noho` in the `*_of_one_crossing` proofs.
3. **`bridge_r2_x` / `bridge_r1_x_ho`** (new; link-level lift of S2). Consumes:
   `wire_link_Some_char` on the source net → per-endpoint resolutions →
   (2) for a common comb terminal `e` per endpoint → `scN*_res_of_comb_ho_strong`
   on both sides → `comb_commonality_r1_jump_rev` (:14034) to transport the comb
   terminal across the `r1_jump` → `canon_rename_mk_link` (:10162) and, per
   endpoint, the trichotomy: plain (`rw*_id_of_not_bound` + `comb_terminal_not_abcd`
   + `cm_fixes_agent`), r1-hand-off (`rw1e_fresh_of_handoff` + `cm_fresh1`),
   r2-hand-off (`rw2e_fresh_of_handoff` + `cm_fresh2p`); both-bound is `False` by
   `Hdisj` (exactly the `cross_resolve_comm_ho` body, :16935-16979). Extract the
   target `cc2`/`cc1` from `is_wire_bound_pos` via `bound_pos_of`/`conn_of_bound`
   (the existing `*_of_one_crossing` proofs, :14888-14968, are the template for
   this extraction and the `wire_positions`/`bound_port_of_pos` bookkeeping).
   **No `Hnoho`, no `HabM1` anywhere in this lemma.**
4. **HO `sc_wl_A_ho`, `sc_wl_B_nc_ho`, `sc_wl_B_x_ho`** (new; HO-ify §F chains).
   Each keeps the `NoDup_Permutation` + `In_*_wire_links` + `pred_iff_crossing(_r2)`
   skeleton and replaces every `Hnoho` leaf (`crw*_id_of_noho`,
   `canon_rename_id_of_wire_link(_r2)`, `wire_link_scN*_eq_of_N`,
   `resolve_N_Some_of_scN*_Some`) with the comb-converse versions (steps 2-3),
   with fresh terminals handled by `cm_fresh1`/`cm_fresh2p` instead of `Hnoho`
   contradictions. The crossing half `sc_wl_B_x_ho` (new) is the `NoDup_Permutation`
   lift of step 3 over `wl1p_x`/`wl2p_x` (define `wl2p_x` as the `true` filter
   mirroring `wl1p_raw_x` :11593-11598).
5. **Partition lemmas** (new): `wl1p = wl1p_nc ++ wl1p_x` up to `Permutation`
   (and the `wl2p` mirror), plus disjointness: two `r1` connections materializing
   the same `sc_N2` link have the same crossing status. This is the part of
   `sc_wl_block`'s KNOWN GAP comment (`:16995-16997`) with *no* banked lemma;
   it needs the per-connection bridge (step 3) as its engine, not the
   `NoDup`/`remove_dup_links` layer.
6. **`sc_wl_block`** (assembly, induction-free): `rewrite map_app`; combine
   `sc_wl_A_ho` (`cwl1s ↔ wl1p_nc`) with `sc_wl_B_x_ho`/`sc_wl_B_nc_ho`
   (`wl2p ↔ cwl2s ++ wl1p_x` modulo `canon_rename`) via `Permutation_app` /
   `Permutation_app_middle` / `Permutation_sym` and step 5 — the shape already
   used by `sc_ni_links` (:17046-17050) and `perm_interleave` (:17015-17032).

## Risks and open questions

1. **Bridge orientation / naming (blocking decision).** `cross_resolve_comm_ho`
   (:16913) runs `sc_N1` → `sc_N2`; `bridge_r2_x_noho` (:14979) runs
   `sc_N2` link → `sc_N1` link. S2 analysis-4 (tasks/proof_notes/94/S2/analysis-4.md:227-232)
   recommends the correctly-oriented `bridge_r1_x_ho` (sc_N1 → sc_N2), while the
   S3 plan text says `bridge_r2_x`. The two orientations differ in whether step 1
   (scN2 trichotomy strengthening) is needed. Resolve before dispatch; do not
   silently rename.
2. **scN2 trichotomy strengthening is a proof, not a statement edit alone.**
   The scN1 mirror required a fuel induction with a diversion-step case; the
   scN2 proof (:13413+) has the analogous `r2_jump`/`r2res` diversion. Budget
   for it as a real lemma (Risk 2 in S2 analysis-4 was exactly this pattern).
3. **Partition disjointness is unbanked and possibly the hard part.**
   `sc_wl_block`'s KNOWN GAP comment lists it first (:16995-16997). No lemma
   connects crossing status of two connections for one link; `pred_iff_crossing`
   is per-connection only. If it proves false as stated, follow the Blocked
   Work Protocol (plan §S3) — do not weaken `sc_wl_block`.
4. **HO-ifying `sc_wl_A`/`sc_wl_B_nc` is not dropping `Hnoho`.** Every leaf
   proof uses `Hnoho` to kill hand-off branches wholesale (e.g. :14127-14128,
   :16771, :16785). The HO proofs must instead carry the fresh branches
   through `cm_fresh1`/`cm_fresh2p`; this is more case analysis per endpoint,
   not a one-line generalization. Estimate accordingly.
5. **`HabM1` must not creep back.** `comm_map_fixes_agent_ab` (:11241) is the
   only `HabM1` consumer in the target area and `HabM1` is false on the
   `t_cross` witness. Any S3 proof that needs it on plain terminals should be
   re-routed through `comb_terminal_not_abcd` + `cm_fixes_agent`.
6. **Plain (non-strong) HO converses are dead weight.** `scN1_res_of_comb_ho`
   (:16089) and `scN2_res_of_comb_ho` (:14594) have no callers; S3 should use
   only the `_strong` forms, whose hand-off payloads feed
   `rw1e_fresh_of_handoff`/`rw2e_fresh_of_handoff` directly.

## Recommendation

**Proceed, but re-scope S3 before dispatching workers:** the banked base is
the S2 HO pair (`scN*_res_of_comb_ho_strong`, `comb_commonality_r1_jump_rev`,
`comb_terminal_not_abcd`, `rw*_e_fresh_of_handoff`, `wire_bound_partner_not_None`)
plus `cross_resolve_comm_ho` — all `Hnoho`/`HabM1`-free and directly reusable
as mapped above. First settle the bridge orientation (Risk 1), then dispatch in
order: (i) scN2 trichotomy strengthening *only if* the sc_N2-input orientation
is chosen, (ii) the HO bridge (step 3), (iii) HO `sc_wl_A`/`sc_wl_B_nc` and the
new crossing half + `wl2p_x`, (iv) partition/disjointness, (v) the
induction-free `sc_wl_block` assembly. Do **not** attempt `sc_wl_block` by
dropping `Hnoho` from `sc_wl_A`/`sc_wl_B_nc` or by reusing
`bridge_*_noho`/`*_of_one_crossing`/`comm_map_fixes_agent_ab` — all are
`Hnoho`- or `HabM1`-dependent and the latter is false on the known witness.
