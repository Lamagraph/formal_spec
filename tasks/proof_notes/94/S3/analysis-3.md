# Proof Structure Analysis — #94 S3: HO discharge of `sc_wl_block` (lens: design gaps)

Branch `feature/94-confluence`, HEAD `6e75842` (`dune build` green).
All statements below were verified against the source at that HEAD
(`src/INet/Commutation.v` unless stated otherwise); `rocq_query` is not
exposed in this harness, so line references are the authority. No `.v`
file was edited.

## Statement

Target, `Commutation.v:17005-17008`:

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
Proof. Admitted.
```

Definitions: `cwl1s = map crw2 (filter non-cd wl1)` (:961-964),
`cwl2s = map crw1' (filter non-ab wl2)` (:965-968),
`wl1p = wire_links A Ar sc_N2 a b r1` (:903),
`wl2p = wire_links A Ar sc_N1 c d r2` (:904),
`canon_rename l = mk_link (comm_map ... (fst l)) (comm_map ... (snd l))`
(:883-884). The consumer is `sc_ni_links` (:17034-17052), which uses
`sc_wl_block` at :17046-17047.

Stale premise to correct first: `tasks/detailed_plan.md:253-255` says
S3 discharges `sc_wl_block` "via the existing `sc_wl_A` / `sc_wl_B` /
`sc_wl_partition` decomposition". At HEAD only two of the pieces exist,
and both are `Hnoho`-only:

| Piece | Location | Status |
|---|---|---|
| `sc_wl_A : Hnoho -> Permutation (map canon_rename cwl1s) wl1p_nc` | :15956-15959 | proved, `Hnoho`-only |
| `sc_wl_B_nc : Hnoho -> Permutation (map canon_rename wl2p_nc) cwl2s` | :16718-16721 | proved, `Hnoho`-only |
| `sc_wl_B` (full, incl. crossing part) | — | **does not exist** |
| `wl2p_x` (mirror of `wl1p_x`, :11593-11600) | — | **does not exist** |
| `sc_wl_partition : Permutation wl1p (wl1p_nc ++ wl1p_x)` | — | **does not exist** |
| `bridge_r2_x_noho`, `bridge_r1_x_noho` (:14979, :15161) | — | proved, `Hnoho`+`HabM1`-only, **no callers** |

`wl1p_nc` / `wl1p_x` are `remove_dup_links` of raw `flat_map`s over
`ru_conn r1` split by the boolean `is_crossing_r1_conn cc`
(:11579-11584, :11587-11600): `true` iff the **N-level** link of `cc`
is `c d` main–main or incident to an `r2`-wire-bound port.

The three banked blockers from the plan (`detailed_plan.md:263-266`)
are real, but blocker (1) is sharper than stated: the
`bridge_r2_x` conclusion itself cannot be generalised verbatim
(see Landscape §1.3). Blocker (3) is not a blocker at all once the
endpoint case split from S2 is factored out (§3).

## Landscape

### 1. Crossing-transfer: `bridge_*_of_one_crossing` still need `Hnoho` + `HabM1`

#### 1.1 What the current proofs do

`bridge_r2_x_of_one_crossing` (:14846-14858):

```coq
Local Lemma bridge_r2_x_of_one_crossing (cc1 : connection A)
  (p1 p2 qi qj jN : port_ref)
  (Hcc1 : In cc1 (ru_conn r1))
  (Hwp12 : wire_partner_of A Ar a b r1 p1 = Some p2)
  (Hres_sc_1 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p1 = Some qi)
  (Hres_sc_2 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p2 = Some qj)
  (Hres_N_1 : resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 p1 = Some jN)
  (Hcross : is_wire_bound_pos A Ar c d r2 jN = true)
  (Hnoho : ...) (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
  exists cc2, In cc2 (ru_conn r2) /\
    wire_link A Ar sc_N1 c d r2 cc2 = Some (canon_rename (mk_link qi qj)).
```

Its proof is: `scN2_res_eq_comb_of_noho` twice (:14870-14871, giving
`comb_resolve Bi bi = Some ei`, `qi = ei`) → `comb_resolve_r1res_to_r2partner`
(:14878, HO, no `Hnoho`) → `comb_commonality_r1_jump` (:14882, HO) →
`scN1_res_eq_comb_of_noho` twice (:14884, :14886, giving sc_N1
resolutions `= ei`, `= ej`) → `canon_rename_mk_link` + `comm_map_fixes_agent_ab`
with `HabM1` (:14934-14939, :14963-14968). The mirror
`bridge_r1_x_of_one_crossing` (:15029-15041) is identical with
`scN1_res_comb_of_noho` (:15053-15054) and `scN2_res_of_comb_of_noho`
(:15067, :15069), and `HabM1` at :15119-15121, :15148-15150.

The two transfer lemmas it leans on are the no-ho pair:

```coq
Local Lemma scN2_res_eq_comb_of_noho (p t : port_ref)
  (Hp : is_wire_bound_pos A Ar a b r1 p = true)
  (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some t)
  (Hnoho : ...) :
  exists B e, comb_resolve B p = Some e /\ t = e.          (* :14092-14098 *)
Local Lemma scN1_res_eq_comb_of_noho (p e : port_ref) (B : nat)
  (Hp : is_wire_bound_pos A Ar c d r2 p = true)
  (Hcomb : comb_resolve B p = Some e) (Hnoho : ...) :
  resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p = Some e. (* :14137-14142 *)
```

and their forward mirror `scN1_res_comb_of_noho` (:14171-14177).

#### 1.2 Yes — the unstrengthened `scN2` trichotomy blocks the transfer

`comb_resolve_exists_of_scN2_resolve` (:13407-13412) is still the
three-disjunct, fresh-only form:

```coq
Local Lemma comb_resolve_exists_of_scN2_resolve (n : nat) (p t : port_ref)
  (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d)
  (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n p = Some t) :
  (exists B e, comb_resolve B p = Some e)
  \/ is_fresh_handoff_target A Ar sc_N2 r1 t
  \/ is_fresh_handoff_target A Ar N r2 t.
```

`is_fresh_handoff_target` (`WireResolveProps.v:473-475`) unfolds to
`exists pr, (exists c, In c (ru_conn r) /\ handoff_port A c = Some pr)
 /\ e = freshen_pr A N pr`. That exposes `pr`/`cc`, but **no
`comb_walk`, no pre-freshening bound port `g`, no `bound_pos_of` /
`conn_of_bound`, and no comb terminal `e`**. Contrast the S2-strengthened
mirror `comb_resolve_exists_of_scN1_resolve` (:13690-13713), whose two
fresh disjuncts carry `comb_walk B p = pre ++ bl :: nil`,
`far_endpoint A N bl = Some g`, `is_wire_bound_pos … g = true`,
`wire_partner_of … g = None`, `bound_pos_of … = Some i`,
`conn_of_bound … = Some cc`, `In cc`, `handoff_port … = Some pr`,
`t = freshen_pr … pr`.

Every current consumer kills the fresh disjuncts with `Hnoho`:
`scN2_res_eq_comb_of_noho` at :14127-14128, `cross_resolve_comm_noho`
at :16882-16883. Under HO there is nothing to kill them with, and
`scN2_res_eq_comb_of_noho`'s other `Hnoho` uses are equally
load-bearing: `comb_terminal_unbound_of_noho` (:14124) to turn
`t = rw2'e e` into `t = e`, and the hand-off branch of
`resolve_ho_gives_t_chain` exfalso'd at :14125-14126. So the HO
replacement cannot be obtained by deleting `Hnoho` from
`scN2_res_eq_comb_of_noho`; the conclusion `t = e` itself is false
when `e` is a bound hand-off port (`t` is then a freshened port,
see §1.4).

Missing lemmas (precise signatures):

```coq
(* Strengthened trichotomy, mirror of :13690. Fresh disjuncts are
   uninhabitable as written (is_wire_bound_pos = true with
   wire_partner_of = None contradicts wire_bound_partner_not_None,
   :14731-14736) — exactly the S2 Worker-D deviation used at
   :16980-16983. The proof must add the r2-segment mirrors below. *)
Local Lemma comb_resolve_exists_of_scN2_resolve_ho (n : nat) (p t : port_ref)
  (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d)
  (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 n p = Some t) :
  (exists B e, comb_resolve B p = Some e)
  \/ (exists pr B pre bl g i cc,
        comb_walk B p = pre ++ bl :: nil /\ far_endpoint A N bl = Some g /\
        is_wire_bound_pos A Ar a b r1 g = true /\
        wire_partner_of A Ar a b r1 g = None /\
        bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b g = Some i /\
        conn_of_bound A (ru_conn r1) i = Some cc /\ In cc (ru_conn r1) /\
        handoff_port A cc = Some pr /\ t = freshen_pr A sc_N2 pr)
  \/ (exists pr B pre bl g i cc,
        comb_walk B p = pre ++ bl :: nil /\ far_endpoint A N bl = Some g /\
        is_wire_bound_pos A Ar c d r2 g = true /\
        wire_partner_of A Ar c d r2 g = None /\
        bound_pos_of (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d g = Some i /\
        conn_of_bound A (ru_conn r2) i = Some cc /\ In cc (ru_conn r2) /\
        handoff_port A cc = Some pr /\ t = freshen_pr A N pr).

(* HO forward transfer: the inverse of scN2_res_of_comb_ho_strong
   (:14660-14670), proved by comb_filter_r1_term + t_chain_terminal_unique
   as in :14106-14124, splitting on the hand-off branch instead of
   exfalso-ing it. *)
Local Lemma scN2_res_eq_comb_ho (p t : port_ref)
  (Hp : is_wire_bound_pos A Ar a b r1 p = true)
  (Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some t) :
  exists B e, comb_resolve B p = Some e /\
    ((is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false /\
      t = rw2'e e)
     \/ (exists pr i cc, is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = true /\
        wire_partner_of A Ar a b r1 e = None /\
        bound_pos_of (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = Some i /\
        conn_of_bound A (ru_conn r1) i = Some cc /\ In cc (ru_conn r1) /\
        handoff_port A cc = Some pr /\ t = freshen_pr A sc_N2 pr)).
```

Two segment helpers are missing for the strengthening, both exact
mirrors of S2 lemmas that already exist for `r1`:

```coq
(* mirror of comb_walk_r1chain_to_partner :13613-13623 *)
Local Lemma comb_walk_r2chain_to_partner (q : port_ref) (l : list port_ref)
  (t e esc : port_ref)
  (Hchain : t_chain A Ar N c d r2 (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) q l)
  (Hlast : t_last l = Some t) (Hfe_t : far_endpoint A N t = Some e)
  (Hnb1 : is_wire_bound_pos A Ar a b r1 e = false)
  (Hwbe : is_wire_bound_pos A Ar c d r2 e = true)
  (Hwp : wire_partner_of A Ar c d r2 e = Some esc)
  (B : nat) (pre : list port_ref) (bl : port_ref)
  (Hw : comb_walk B esc = pre ++ bl :: nil) :
  exists B' pre', comb_walk B' q = pre' ++ bl :: nil.

(* mirror of comb_resolve_r1res_comb :13651-13654; uses
   comb_resolve_r2chain_stop :6749 and sc_bound_r2_not_r1bound :11757,
   both already present. Needed for the stop case at :13557, where
   comb_resolve_r2res_stop_or_fresh (:13283-13286) currently returns
   only is_fresh_handoff_target. *)
Local Lemma comb_resolve_r2res_comb (f' q : port_ref)
  (Hq_r1 : is_wire_bound_pos A Ar a b r1 q = false)
  (Hr : r2res f' = Some q) :
  exists B e, comb_resolve B f' = Some e.
```

`scN1_res_eq_comb_ho` / `scN1_res_comb_ho` (forward, sc_N1) need no
trichotomy strengthening — `comb_resolve_exists_of_scN1_resolve`
already has it — only the same `t_chain_terminal_unique` hand-off
split as above, with fresh branches exfalso'd by
`wire_bound_partner_not_None` (:14731).

What is **not** missing: the converse pair is already HO —
`scN2_res_of_comb_ho_strong` (:14660-14670) and
`scN1_res_of_comb_ho_strong` (:16155-16165) — and commonality is
already HO: `comb_commonality_r1_jump` (:14012-14016),
`comb_commonality_r2_jump` (:14312-14316),
`comb_resolve_r1res_to_r2partner` (:14219-14224),
`comb_resolve_r2res_to_r1partner` (:14329-14334).

#### 1.3 Orientation bug in `bridge_r2_x`: the no-ho statement is not HO-true

`canon_rename` is `comm_map` sc_N12 → sc_N21 (`Shift.v:52-55`;
`cm_fresh1` :3027 maps `fresh_id A N` → `fresh_id A sc_N2`,
`cm_fresh2p` :3085 maps `fresh_id A sc_N1` → `fresh_id A N`).
`cross_resolve_comm_ho` (:16913-16919) confirms the direction:
sc_N1 resolution `t` determines the sc_N2 resolution as
`(comm_map (fst t), snd t)`. Hence

- `bridge_r1_x_of_one_crossing` (:15029) — inputs sc_N1 resolutions,
  output sc_N2 link `= canon_rename (mk_link qi qj)` — has the
  **correct** HO orientation.
- `bridge_r2_x_of_one_crossing` (:14846) — inputs sc_N2 resolutions,
  output sc_N1 link `= canon_rename (mk_link qi qj)` — applies
  `comm_map` to sc_N2-side terminals (including possible
  `freshen_pr A sc_N2 pr` / `freshen_pr A N pr` endpoints, on which
  `comm_map` is not the identity and not even the inverse shift).
  It only held under `Hnoho` because then `qi = ei` with `ei`
  unbound and `cm_fixes_agent_ab` fixes it. **Do not generalise
  this statement verbatim.** The HO form must be reversed:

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

(and `bridge_r2_x_ho` analogously from `bridge_r2_x_noho` :14979-14987,
reversed). This is the form `sc_wl_block` actually consumes: the
crossing part of `map canon_rename wl2p` must land in `wl1p_x`.
Both `*_noho` lemmas currently have no callers, so the reversal is
free. The proof of the reversed form uses the same cc2-extraction
(:14888-14900) but the endpoint step is the per-endpoint transfer of
§3 applied with the roles of sc_N1/sc_N2 swapped.

#### 1.4 Verdict on blocker (1)

Provable by S2 patterns (strengthened trichotomy + converse pair +
commonality), with the two new segment helpers above. It is the
**single missing input** to `sc_wl_A`, both bridges, and the
partition argument — see Recommendation.

### 2. `canon_rename` idempotence: `Hnoho`-only, and the HO statement is a composition, not an identity

| Lemma | Location | `Hnoho`? | HO fate |
|---|---|---|---|
| `canon_rename_mk_link` | :10162-10165 | **no** | keep verbatim; reduces link equality to per-endpoint `comm_map` equations |
| `rw2e_id_of_noho` / `rw1e_id_of_noho` | :15698, :16267 | yes | replaced by `rw2e_id_of_not_bound` :12931 / `rw1e_id_of_not_bound` :12483 (unbound → id) and `rw2e_fresh_of_handoff` :16245 / `rw1e_fresh_of_handoff` :16224 (bound hand-off → `freshen_pr`) |
| `rw2_id_of_noho`, `crw2_id_of_noho` | :15728, :15738-15742 | yes | replaced by per-endpoint dichotomy below; `crw2_id_of_noho`'s only caller is `sc_wl_A` :15973 |
| `rw1'_id_of_noho`, `crw1'_id_of_noho` | :16296, :16307-16311 | yes | mirror; `crw1'_id_of_noho`'s only caller is `sc_wl_B_nc` :16785 |
| `canon_rename_id_of_wire_link` | :15859-15865 | yes | **identity is false HO**; see below |
| `canon_rename_id_of_wire_link_r2` | :16519-16525 | yes | mirror; false HO |
| `wire_link_scN2_eq_of_N` / `wire_link_scN1_eq_of_N` | :15828, :16360 | yes | **equality is false HO**; see below |
| `resolve_N_Some_of_scN2_Some` / `_scN1_Some` | :14750, :16616 | yes | replaced via forward HO lemmas + `comb_resolve_*res_comb` |

Why the identities fail HO: a non-crossing filter excludes only
**wire-bound** incidence (`link_incident_wire_bound`, :11583),
not hand-off-bound incidence. A wire-link endpoint can be a
hand-off terminal: `resolve_ho_split` (`WireResolveProps.v:481`)
says a resolution is plain or `is_fresh_handoff_target`. For an
N-level r1 link with a hand-off endpoint `freshen_pr A N pr`,
`canon_rename` maps it to `freshen_pr A sc_N2 pr` by `cm_fresh1`
(:3027) — not the identity. For an sc_N2 link the endpoint may be
`freshen_pr A sc_N2 pr` or `rw2'e e = freshen_pr A N pr`
(:16956-16957 pattern), and `comm_map` on a `fresh_id A sc_N2`
input is the wrong shift for `sc_wl_block`'s orientation. The
current proofs kill all of this with `Hnoho` via
`resolve_ho_terminal_not_abcd` / `_has_agent` (:15882-15892) and
`bound_port_wire_bound_r1` (:15796).

The HO replacement is a **composition**, exactly the `bridge_ep`
(:11265-11267, no `Hnoho`) pattern:

```coq
(* A: cwl1s side. crw2 freshens r2 hand-off endpoints relative to
   sc_N1; canon_rename shifts them back (cm_fresh2p) or fixes plain
   endpoints (cm_fixes_agent via comb_terminal_not_abcd). *)
Local Lemma canon_rename_crw2_of_wire_link (cc : connection A)
  (Hcc : In cc (ru_conn r1)) (l l' : port_ref * port_ref)
  (Hwl : wire_link A Ar N a b r1 cc = Some l)
  (Hwl' : wire_link A Ar sc_N2 a b r1 cc = Some l')
  (Hcross : is_crossing_r1_conn cc = false) :
  canon_rename (crw2 l) = l'.

(* B_nc side, mirror. canon_rename of an sc_N1 link equals crw1'
   of the N link: sc_N1 hand-off endpoints freshen relative to
   sc_N1 (cm_fresh2p back), r1 hand-off terminals freshen relative
   to N (cm_fresh1 forward). *)
Local Lemma canon_rename_of_scN1_wire_link (cc : connection A)
  (Hcc : In cc (ru_conn r2)) (l lN : port_ref * port_ref)
  (Hwl : wire_link A Ar sc_N1 c d r2 cc = Some l)
  (HwlN : wire_link A Ar N c d r2 cc = Some lN)
  (Hcross : is_crossing_r2_conn cc = false) :
  canon_rename l = crw1' lN.
```

Proof shape (S2 pattern, not a new idea): `wire_link_Some_char`
both sides; forward HO lemmas (§1.2) give a common comb terminal
`e` for the two bound ports; strong converses give both
resolutions from `e`; bound-status case split on `e` (unbound →
`cm_fixes_agent` via `comb_terminal_not_abcd` :15597-15603;
r1-bound → `cm_fresh1` + `handoff_in_rhs` :11349;
r2-bound → `cm_fresh2p` :3085; both-bound → `Hdisj`, as at
:16972-16979); finish with `canon_rename_mk_link` :10162.
`wire_link_scN2_eq_of_N` / `wire_link_scN1_eq_of_N` are
superseded by these (their `Hwl'` / `HwlN` premises are discharged
from `wire_link_Some_char` + the forward lemmas, not by equality).

Does any `Hnoho` use in `sc_wl_A` / `sc_wl_B_nc` survive because
of `crw2_id_of_noho`? **No — `crw2_id_of_noho` is a global
identity, not a non-crossing-link identity.** `rw2_id_of_noho`
(:15728-15735) goes through `rw2e_id_of_noho` (:15698-15725),
which exfalso's every `handoff_port … = Some pr` for `r2`
connections. The non-crossing filter in `sc_wl_A` (:15962-15964)
never excludes hand-off-bound endpoints, so `crw2` genuinely
freshen on non-crossing links under HO; the `Hnoho` at :15973 is
essential to the current proof, and the HO proof must pay for it
with the `cm_fresh2p` shift. The same holds for `crw1'_id_of_noho`
at :16785 in `sc_wl_B_nc`. All four `Hnoho` uses in each lemma
(`crw*_id`, `canon_rename_id_*`, `wire_link_*_eq_of_N`,
`resolve_N_Some_of_*`) must be replaced together; there is no
partial `Hnoho`-free version that keeps `crw2_id_of_noho`.

### 3. `HabM1` discharge: `cm_fixes_agent` suffices once endpoints are split by bound status

Exact statements:

```coq
Local Lemma cm_fixes_agent (x : nat) (Hx : has_agent A N x)
  (Hxa : x <> a) (Hxb : x <> b) (Hxc : x <> c) (Hxd : x <> d) :
  comm_map sc_M sc_M1 sc_M2 x = x.                       (* :11227-11229 *)
  (* via cm_id + agent_id_le_max_agent_id + surv_scN1; no HabM1. *)

Local Lemma comm_map_fixes_agent_ab (x : nat) (Hx : has_agent A N x)
  (HabM1 : a <= sc_M1 /\ b <= sc_M1) :
  comm_map sc_M sc_M1 sc_M2 x = x.                       (* :11241-11243 *)
  (* a/b: cm_id + abcd_le_scM + HabM1; c/d: cm_fixes_cd; else cm_fixes_agent. *)
```

`HabM1` is underivable: `a`/`b` are removed by the r1 splice, so
`a <= sc_M1` is not automatic (`detailed_plan.md:141-142`, witness
`a = 6 > sc_M1 = 5`; S2 analysis-2 §Q1). In the bridges `HabM1`
is used **only** at the final pair step: :14936/:14938, :14965/:14967,
:15119/:15121, :15148/:15150, via `comb_resolve_result_in_N` for
`has_agent`. It is never used for the comb transfer itself.

HO discharge (already the pattern in `cross_resolve_comm_ho`,
:16935-16979): do not fix `ei`/`ej` wholesale. Factor the endpoint
step out as:

```coq
(* Given the same comb terminal e from an sc_N1 start and an
   sc_N2 start, the sc_N2 resolution is the comm_map image of the
   sc_N1 resolution. No Hnoho, no HabM1. *)
Local Lemma endpoint_transfer (p1 p2 : port_ref) (B1 B2 : nat) (e t1 t2 : port_ref)
  (Hp1 : is_wire_bound_pos A Ar c d r2 p1 = true)
  (Hp2 : is_wire_bound_pos A Ar a b r1 p2 = true)
  (Hcomb1 : comb_resolve B1 p1 = Some e)
  (Hcomb2 : comb_resolve B2 p2 = Some e)
  (Hres1 : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 p1 = Some t1)
  (Hres2 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p2 = Some t2) :
  (comm_map sc_M sc_M1 sc_M2 (fst t1), snd t1) = t2.
```

Proof: `scN1_res_of_comb_ho_strong` (:16155) ×
`scN2_res_of_comb_ho_strong` (:14660) on the same `e`; four
bound-status combinations:

- both unbound: `t1 = rw1e e = e`, `t2 = rw2'e e = e`,
  `cm_fixes_agent` after `comb_terminal_not_abcd` (:15597) with
  wire-bound start `Hp1`/`Hp2`.
- r2-bound only: `t1 = freshen_pr A sc_N1 pr`, `t2 = rw2'e e =
  freshen_pr A N pr` (`rw2e_fresh_of_handoff` :16245), close by
  `cm_fresh2p` :3085.
- r1-bound only: `t1 = rw1e e = freshen_pr A N pr`
  (`rw1e_fresh_of_handoff` :16224), `t2 = freshen_pr A sc_N2 pr`,
  close by `cm_fresh1` :3027 with `handoff_in_rhs` :11349.
- both bound: `fst e ∈ {a,b} ∩ {c,d}`, contradiction with
  `Hdisj` (:16972-16979).

Then `bridge_*_of_one_crossing_ho` finishes with
`canon_rename_mk_link` :10162 applied per endpoint — no
`comm_map_fixes_agent_ab` anywhere. `bridge_ep_r1` (:11383-11386)
is the one remaining `HabM1` consumer in the endpoint-bridge
family; if §2 uses it, it needs an `not_abcd`/fresh variant
(plain case via `cm_fixes_agent`, hand-off case via `cm_fresh1`),
since its `a`/`b` wire/no-connection case is exactly what
`comb_terminal_not_abcd` excludes.

### 4. Partition disjointness: genuinely missing, and not an S2-pattern corollary

The KNOWN GAP comment (:16986-17004) is accurate. Grep at HEAD:
no `sc_wl_partition`, no disjointness lemma for `wl1p_nc` /
`wl1p_x`, no wire-link injectivity/uniqueness lemma anywhere in
`src/`. The raw lists partition by construction
(`wl1p_raw_nc` / `wl1p_raw_x`, :11587-11598, are the `false` /
`true` branches of the same `flat_map`), but after
`remove_dup_links` the two lists can overlap: a link `l` materialised
in `sc_N2` by `cc1` (non-crossing) and by `cc2` (crossing) would
appear in both. Then `wl1p_nc ++ wl1p_x` has `l` twice and
`wl1p` once, so `Permutation wl1p (wl1p_nc ++ wl1p_x)` is false.

Missing lemma:

```coq
Local Lemma is_crossing_r1_conn_eq_of_wire_link_scN2
  (cc1 cc2 : connection A) (l : port_ref * port_ref)
  (Hcc1 : In cc1 (ru_conn r1)) (Hcc2 : In cc2 (ru_conn r1))
  (Hw1 : wire_link A Ar sc_N2 a b r1 cc1 = Some l)
  (Hw2 : wire_link A Ar sc_N2 a b r1 cc2 = Some l) :
  is_crossing_r1_conn cc1 = is_crossing_r1_conn cc2.
```

Corollaries (list bookkeeping only, using `NoDup_remove_dup_links`
and `remove_dup_links_permutation`, `HalfSwap.v:1522,1548`):

```coq
Local Lemma wl1p_nc_wl1p_x_disjoint :
  forall l, In l wl1p_nc -> ~ In l wl1p_x.
Local Lemma sc_wl_partition :
  Permutation wl1p (wl1p_nc ++ wl1p_x).
```

Why this is not S2-pattern work: S2's converse pair and commonality
lemmas are **forward** sharing statements (`comb_resolve B p =
Some e` propagates along a jump to the same `e`). Disjointness
needs the converse direction — that the `sc_N2` link `l = mk_link qi qj`
determines whether the *N-level* terminals `qiN`, `qjN` (from
`wire_link_Some_char` on `wire_link A Ar N a b r1 cc`) are
`r2`-wire-bound. The forward HO lemmas relate `qi` to a common
comb terminal `e`, and `qiN` to `e` only when `qiN` is
non-`r2`-wire-bound; when `qiN` is `r2`-wire-bound, `e` is the
comb terminal of its `r2` partner, which a second connection could
in principle also reach. Ruling that out needs a new injectivity
idea for the walk: e.g. bound positions are unique across
`ru_conn r1` (`Hc1`'s `bound_flat` permutation) **plus** an
argument that two distinct wire connections cannot materialise
the same link in a well-formed net (`link_unique`-style), or a
proof that the `r1`-only walk from a bound port is determined by
its `sc_N2` terminal. None of that exists. **Probe first**: build a
`vm_compute` witness with two `r1` connections whose `sc_N2`
resolutions coincide but whose `N` crossing statuses differ
(the S2 method that killed the original `cross_resolve_comm`
statement). If such a witness exists, `sc_wl_partition` as stated
is false and the assembly must be reformulated (e.g. prove
`sc_wl_block` by `NoDup_Permutation` directly on `wl1p`, using
bridge existence both ways, rather than via the `nc`/`x` split);
if it does not, the injectivity proof is the critical path and
should be scoped as its own subtask.

## Proposed proof structure

1. **Forward HO pair (blocker 1).** `comb_resolve_r2res_comb`
   + `comb_walk_r2chain_to_partner` → strengthen
   `comb_resolve_exists_of_scN2_resolve` to `_ho` → 
   `scN2_res_eq_comb_ho`; mirror for `scN1_res_eq_comb_ho` from
   the already-strengthened sc_N1 trichotomy. Keep the `*_of_noho`
   lemmas (other callers use them); add `_ho` siblings.
2. **Endpoint transfer (blocker 3).** `endpoint_transfer` as in
   §3, by the `cross_resolve_comm_ho` :16935-16979 case split.
   This deletes `HabM1` from every bridge in one place.
3. **Bridges (blocker 1, corrected orientation).**
   `bridge_r1_x_of_one_crossing_ho` (statement as :15029, no
   `Hnoho`/`HabM1`) and `bridge_r2_x_of_one_crossing_ho`
   (**reversed** statement, §1.3), then `bridge_r1_x_ho` /
   `bridge_r2_x_ho` by the `*_noho` link-level case split
   (:14988-15021 / :15170-15203) with `wire_link_Some_char`.
   Both use step 1 for comb extraction, HO commonality
   (`comb_commonality_r1_jump` :14012 / `_r2_jump` :14312) for
   the `g`/`jN` comb facts, step 2 for the final link equality.
4. **Non-crossing halves (blocker 2).** `canon_rename_crw2_of_wire_link`
   and `canon_rename_of_scN1_wire_link` (§2), then rewrite
   `sc_wl_A` / `sc_wl_B_nc` as HO versions (`sc_wl_A_ho` /
   `sc_wl_B_nc_ho`) with `NoDup_Permutation`, using step 1 instead
   of `wire_link_*_eq_of_N` / `resolve_N_Some_of_*`.
5. **Partition probe, then `sc_wl_partition` (§4).** Only after
   steps 1-4 land; see Risks.
6. **Assembly.** `sc_wl_B_ho` from `sc_wl_B_nc_ho` +
   `bridge_r2_x_ho` (crossing, reversed form) + a new `wl2p_x`
   definition; then `sc_wl_block` by `Permutation_app` /
   `Permutation_app_comm` + `sc_wl_partition`, as sketched in the
   PROOF PLAN comment (:11531-11550). Remove the KNOWN GAP
   comment (:16986-17004) only at this point.

Dependency note: steps 1 → 2 → 3 and 1 → 4 are sequential;
3 and 4 are independent once 1-2 land; 5 depends on 1 (needs
forward HO lemmas to relate `qi`/`qiN`) but not on 2-4.

## Risks and open questions

1. **Partition disjointness may be false** (§4). This is the only
   blocker that can force a reformulation of `sc_wl_block`'s
   proof (not of its statement — `sc_wl_block` itself is
   consistent with `sc_ni_links`' use at :17046). Probe before
   investing in steps 3-4's partition-dependent assembly.
2. **Strengthened `scN2` trichotomy diversion case.** The
   `r2res` diversion at :13510-13559 needs `comb_walk_r2chain_to_partner`
   for the plain segment and an `exfalso` for the fresh segment
   (fresh `f` is `r1`-wire-bound by `Hwp`/`Hwpf` at :13518-13524,
   contradicting `fresh_id > sc_M`, as in the sc_N1 mirror at
   :13834-13844). If the fresh segment is not exfalso-able in
   this orientation, the fresh2 disjunct must carry a
   `comb_resolve` to the pre-freshening port `fh` instead
   (via `comb_resolve_r2res_comb`), changing `scN2_res_eq_comb_ho`'s
   second branch. Either way the forward lemma, not the raw
   trichotomy, is the right interface for the bridges.
3. **`bridge_ep_r1` `HabM1` leak** (§3). If §2's composition
   lemmas are routed through `bridge_ep_r1` :11383 instead of the
   strong converses, a HabM1-free variant is needed first.
   Prefer the strong-converse route.
4. **Fuel mismatch.** `wire_link` uses fuel
   `Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))` (`sc_bb1`/`sc_bb2`
   unfolded at e.g. :14927-14930); forward HO lemmas are stated
   at `sc_bb1`/`sc_bb2`. Any new segment lemma must be stated at
   the same fuel as its `*_noho` twin or the `wire_link_Some_char`
   decomposition at :14889-14897 / :15071-15079 will not line up.
5. **`canon_rename` is not an involution on sc_N2 links.** Any
   proof attempt that tries to prove
   `canon_rename (canon_rename l) = l` or `canon_rename l = l`
   for `sc_N2`/`sc_N1` wire links is doomed by the `cm_fresh1` /
   `cm_fresh2p` shift asymmetry (§2). Only the one-way composition
   in §2 is true.

## Recommendation

Close blocker (1) first, in this order: **forward HO pair
(`scN2_res_eq_comb_ho` + `scN1_res_eq_comb_ho`), then
`endpoint_transfer`**. These are the highest-leverage gaps:
the converse pair, commonality, and `comb_terminal_not_abcd`
already exist and are HO, so steps 1-2 are pure S2-pattern
recombination, and they unblock every bridge and both
non-crossing halves. Do not attempt the bridges with
`Hnoho`/`HabM1` retained, and do not generalise
`bridge_r2_x` verbatim — reverse its conclusion (§1.3).

In parallel with step 1, run the §4 `vm_compute` probe for
partition disjointness. If it fails, escalate with the
counterexample before steps 3-4 are built on the `nc`/`x`
split; if it holds, scope the injectivity proof as the
separate critical-path item it is. Blocker (2)'s composition
lemmas are mechanical once steps 1-2 land; blocker (3) ceases
to be a blocker once `endpoint_transfer` exists.
