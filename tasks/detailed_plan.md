# Detailed Plan — Hub #59: INet Math-Model Improvements

**Hub:** [#59](https://github.com/Lamagraph/formal_spec/issues/59)
**Branch:** `feature/59-innet-improvements`
**Sub-issues:** S1–S4 → #60 (wires), #61 (result agent), #62 (connectivity), #63 (payloads)
**Commit scope:** `59-S<n>` (the hub number). Each sub-issue is closed by a
standalone `Closes #<sub>` line in the commit that completes its last atomic
subtask; the final commit additionally carries `Closes #59`.

## Context (read first)

The INet math model (`src/INet/`) currently carries **standalone wire objects**
(`nt_wires : list (nat * nat)`) — agent-id pairs occupying the same id-space as
agents — introduced by #14/#16. This requires a large transitive-reduction
apparatus and a strengthened `net_iso`/`is_id`/`max_id` machinery. The Arch
layer (P10, #54) already treats a RHS wire as a **port-to-port connection
unified with the rewiring**. This hub brings the math model in line and adds
three further design decisions (result agent, connectivity, payloads).

**The corrected wire semantics (confirmed by the user, 2026-12-05):** a RHS wire
connects two **interface (boundary) ports** — the aux ports of the LHS active
pair — and is realized as an **ordinary link in the result net**. It is *not* a
connector between two RHS-agent ports, and *not* a standalone object. The RHS
interface is a **unified** list of connections, each a pair of *endpoints*, where
an endpoint is either a **boundary position** or a **RHS-agent port**:
- `(EpBound i, EpAgent p)` — boundary position `i` is handed to RHS-agent port `p`;
- `(EpBound i, EpBound j)` — boundary positions `i`,`j` are joined (a **wire**).

**Boundary positions:** for the active pair `(a1,a2)` with labels
`(α,β) := ru_lhs r`, the boundary is the aux ports of `a1` in port order
`1..Ar α` (positions `0..Ar α-1`) followed by the aux ports of `a2` in port order
`1..Ar β` (positions `Ar α..Ar α+Ar β-1`). Total length `Ar α + Ar β`. This is
the same positional convention as today's `rewire_endpoint`.

**Target `Net`:** `Net A = { nt_agents : list (nat * A); nt_links : list (port_ref * port_ref) }`
— back to the task-#9 shape. No `nt_wires`.

**Layering:** `Basics` (leaf) → `INet` (`Payload` → `Net` → `Agent` → `Rewrite`) →
`Arch`. `INet` never depends on `Arch`.

**Concrete reducer turned off (setup, `d349b9d`):** the pre-P10 concrete reducer
is excluded from the build while the new Arch design is developed. `Datapath.v`
(the concrete `reduce_step` + wires-region minting; uses `nt_wires`) and
`Reducer.v` (the abstract contract laws; Law 4 uses `ru_iface`) are renamed to
`*.v.disabled` (dune-rocq auto-discovery skips them). Both are leaves — no other
module imports them — and the remaining Arch modules build against the stable
INet symbols. **The careful merge of the new math model with the new Arch design
is tracked in #64** (out of scope for this hub). Across S2–S9, only those two
Arch modules break against the changing INet model; no other Arch module needs
touching.

## Execution order & issue mapping

| Sub | Issue | Title | Closes |
|-----|-------|-------|--------|
| setup | — | Turn off the pre-P10 concrete reducer (`Datapath.v`, `Reducer.v`) | [done] `d349b9d` |
| S1 | #60 | Delete the wire transitive-reduction block | [done] `5f9e179` |
| S2 | #60 | Strip the standalone-wire apparatus from the core model | — |
| S3 | #60 | Add the unified `ru_conn` RHS interface | [done] `a5aca99` |
| S4 | #60 | Re-establish confluence + unique-NF | `Closes #60` |
| S5 | #61 | Result agent (reserved label, exactly one, main port free) | `Closes #61` |
| S6 | #62 | Single connected component (precondition + result property) | `Closes #62` |
| S7 | #63 | Payload types + label→payload map + fixed function set | — |
| S8 | #63 | Net carries payloads + well-formedness | — |
| S9 | #63 | Rule payload-transforms + `sys_valid` + `raw_splice` threading | `Closes #63` + `Closes #59` |

> **Issue-closing note:** `#60` (wires) is complete only when S4 re-establishes
> confluence + unique-NF under the smaller model, so `Closes #60` rides on S4's
> commit (not S2's). The `setup` step is a build-config change (no issue closed).

---

### S1: Delete the wire transitive-reduction block [done] 5f9e179

**Code:** `src/INet/Net.v` — delete the entire "Wires: transitive reduction"
section (the block from the `(** ** Wires: transitive reduction *)` header at
line ~283 up to but not including the `(** ** Basic facts *)` header at line
~2938). This removes `wire_degree`, `wire_adjacent`, `wire_connected`,
`wire_tr_reduct` and all ~40 supporting lemmas (`walk_*`, `rtc`, `matching_*`,
`deg1_same_component_unique`, `wire_tr_reduct_*`, `same_wire_same_other`,
`wire_adjacent_sym`, `wire_connected_sym`, `wire_degree1_in_ends`,
`wire_adjacent_in_ends`, `tr_reduct_nodup`, `wire_tr_reduct_char/wf/emit/idem`,
`matching_no_dup_wires`, `wire_other_endpoint`, `matching_canon_inj`, …).

**Tests:** none — pure deletion. Gate is `dune build` green.

**Docs:** none — the deleted block is self-documenting; no surviving doc
references it (verify with `grep -n wire_tr_reduct src/ docs/` returning nothing
outside the deleted range).

**Spec:**
- The block is **self-contained**: it operates on `list (nat * nat)` and is not
  referenced by any definition/lemma outside the block (verified: no uses past
  line 2937). Delete it whole.
- Do NOT touch the "Wires: canonical form" section (lines ~209–282) in this
  subtask — it is removed in S2.
- After deletion, `dune build` must succeed. If any surviving lemma referenced a
  deleted symbol, STOP and report Blocked (it would indicate the block was not
  self-contained).

---

### S2: Strip the standalone-wire apparatus from the core model [done] c877c6e

> **Prerequisite (done):** the concrete reducer is already turned off
> (`setup`, `d349b9d`) — `Datapath.v`/`Reducer.v` are `*.v.disabled`. So S2 is
> **INet-only**: no Arch file reads the deleted symbols anymore. Do NOT touch
> `src/Arch/` in this subtask.

**Code:** Coordinated deletion across `src/INet/Net.v` and `src/INet/Rewrite.v`,
returning the model to the wire-free (task-#9) shape.

`Net.v`:
- `Net` record: drop the `nt_wires : list (nat * nat)` field (line ~66). `mkNet`
  becomes 2-arg.
- `well_formed` record: drop the `wf_wires` field (line ~196) and its `Arguments`.
- Delete `is_wire_end` (line ~105), `is_id` (line ~116), `wire_free_is_id`
  (line ~123), `wire_ends` (line ~156).
- Delete the "Wires: canonical form" section (lines ~209–282): `wires_canonical`,
  `canon`, `canon_idem`, `canon_swap`, `canon_canonical`.
- `net_iso` record: drop the `ni_wires` field (line ~3642) and its `Arguments`;
  change `ni_inj` from `is_id` to `has_agent` (line ~3634).
- Inverse-isomorphism machinery (lines ~3862–4078): replace every `is_id` with
  `has_agent` (the wire-end case disappears).
- Delete `max_wire_end` (line ~3876); redefine `max_id` (line ~3887) as an alias
  of `max_agent_id` **or** delete `max_id` and use `max_agent_id` everywhere
  (prefer deletion; update `max_agent_id_le_max_id`, drop
  `max_wire_end_le_max_id`, `max_id_wirefree`, `wire_end_le_max_id`, and adjust
  `agent_id_le_max_id` to `agent_id_le_max_agent_id`).
- Delete the wire-end list facts (`wire_end_In_list`, line ~3066) and the two
  trailing sections: "Wires are inert to the agent-port interface" (lines
  ~4963–5049) and "Wire-free carry-over" (lines ~5050–5163).
- Update every surviving `net_iso` lemma that mentioned `is_id`/`is_wire_end`/
  `ni_wires` (e.g. the id-carrying lemmas at lines ~3748–3861, the equivalence
  proofs at ~4079–4306, the preservation lemmas at ~4589–4962) to the
  `has_agent`-only form.

`Rewrite.v`:
- `fresh_id` (line ~44): use `max_agent_id A N` instead of `max_id A N`.
- Delete `splice_wires` (line ~118), `raw_splice_wires` (~150),
  `raw_splice_carries_wires` (~158), `wire_ends_raw_splice` (~172),
  `In_wends_is_we` (~216), `is_we_In_wends` (~225).
- `raw_splice` (line ~146): `mkNet A (splice_agents …) (splice_links …)` (2-arg;
  drop the `splice_wires` argument).
- Update the join-isomorphism / confluence proofs that case-split on `is_id`
  (agent vs wire-end): the wire-end branch disappears; the `is_id` hypotheses
  become `has_agent`.

**Tests:** `dune build` green. The existing confluence + unique-NF theorems must
still check (they are for the wire-free model; the wire-end cases simply vanish).
No new theorems.

**Docs:** Update the module header of `Net.v` (drop the wire mention), the
`well_formed` doc (drop the `wf_wires` bullet), the `net_iso` doc (drop
`ni_wires`, restate `ni_inj` over `has_agent`), and the `raw_splice` doc in
`Rewrite.v` (drop the "Wires" paragraph). Update `docs/design.md` "INet encoding
(task #9)" to note the model is wire-free (wires are RHS-interface connections,
added in S3).

**Spec:**
- This is the core cleanup. The end state: `Net = { nt_agents; nt_links }`,
  `well_formed` has 4 fields, `net_iso` has 4 fields (`ni_map`, `ni_agents`,
  `ni_inj` over `has_agent`, `ni_links`), `max_id` is gone (use `max_agent_id`),
  `raw_splice` is the wire-free splice.
- `Rule`/`System` are **unchanged** in this subtask (they gain `ru_conn` in S3).
  The RHS is still a plain `Net` (wire-free); `ru_iface` still equals
  `interface (ru_rhs)`.
- Pitfall: `lia` cannot reduce a `max`-defined term (see
  `docs/rocq-cheatsheet.md`). After deleting `max_id`, ensure no proof still
  unfolds it; use the explicit bound lemmas.
- Pitfall: the join-isomorphism proofs are the largest proof blocks in
  `Rewrite.v`; when removing the wire-end case, keep the agent case intact and
  only delete the `is_wire_end` branch.

**Reconnaissance (from the first S2 attempt — execute directly, do not redo).**
Line numbers are from the post-S1 tree; anchor by *name*, not line.

`Net.v` (2506 lines) — **delete:** `is_wire_end` (100–105), `is_id` (107–116),
`wire_free_is_id` (118–134), `wire_ends` (153–156), the "Wires: canonical form"
section (207–278: `wires_canonical`, `canon`, `canon_idem`, `canon_swap`,
`canon_canonical`), `map_concat` (371–382) + `Permutation_concat` (384–403) —
*both orphaned by the deletions* (only uses were in deleted code),
`wire_end_In_list` (405–437), `net_iso_id_fwd` (1091–1124), `net_iso_id_surj`
(1152–1202), `max_wire_end` (1213–1220), `max_id` (1222–1231),
`max_agent_id_le_max_id` (1265–1271), `max_wire_end_le_max_id` (1273–1279),
`max_id_wirefree` (1281–1293), `wire_end_le_max_id` (1309–1345), and the two
trailing sections "Wires are inert to the agent-port interface" (2305–2390) and
"Wire-free carry-over" (2392–2506). **Keep:** `nat_le_trans` (used by
`list_max_upper_bound`), `max_agent_id_notin`.

`Net.v` — **restate over `has_agent`:** `net_iso.ni_inj`,
`net_iso_preimage_unique`, `net_iso_inv_map`, `net_iso_inv_map_spec`,
`net_iso_on_wfnet`; rename `agent_id_le_max_id` → `agent_id_le_max_agent_id`
(proof simplifies to `list_max_upper_bound` + `unfold max_agent_id`, no
`nat_le_trans`). **Drop the `or_introl`/`or_intror`** at `ni_inj` call sites
(lines 1548, 1552, 1578–1579, 1583, 1588, 1805, 1807, 1869, 1882, 1967, 2027,
2041, 2055, 2069, 2088, 2163, 2278). **Record-shape edits:** `Net` 2-arg (drop
`nt_wires` + `Arguments`), `well_formed` 4 fields (drop `wf_wires` + `Arguments`;
doc "five"→"four"), `net_iso` 4 fields (drop `ni_wires` + `Arguments`;
`mkNetIso` 4 underscores), `mkWellFormed` 4 underscores in `net_iso_pres_wf`,
`mkNetIso` 4 underscores in reflexive/transitive/symmetric/equivalence; delete
the `ni_wires` sub-goals in `net_iso_reflexive` (1447–1453),
`net_iso_transitive` (1502–1509, plus the `wiresf/wiresg/wiresfg` sets 1473–1475),
`net_iso_symmetric` (1605–1646, plus `wiresf/wiresg` 1534–1535 and switch
`Hfwd`/`Hsurj` 1525–1526 to `net_iso_agent_fwd`/`net_iso_surj`);
`net_iso_equivalence` destruct patterns lose the `Hw` component (1730, 1742–1743).

`Rewrite.v` (8900 lines) — **delete:** `splice_wires` (113–119),
`raw_splice_wires` (148–154), `raw_splice_carries_wires` (156–165),
`wire_ends_raw_splice` (167–209), `In_wends_is_we` (211–223), `is_we_In_wends`
(225–243), `fresh_id_notin_wire_ends` (277–291), `fresh_id_notin_ids` (293–317,
*unused — delete, do not restate*), the `wf_wires` sub-goal of `raw_splice_wf`
(2847–2868), the whole "Extending [ni_inj] from agents to [is_id]" section
(4240–4693), the whole "Stage 6: the [ni_wires] field" section (6496–6640),
`rsY_surv_is_Y_id` (6947–6984), `rsY_rhs_form_id` (7013–7046),
`ni_map_bound_id` (7058–7067), the wire-level machinery (7495–7597). **Rename**
`sc_ni_inj_agent` (4177–4238) → `sc_ni_inj`. **`max_id` → `max_agent_id`** at:
`fresh_id` def (44–45), `fresh_id_gt_max` (254, proof → `unfold fresh_id. lia.`),
`fresh_id_above_all` (3374), `sc_M/sc_M1/sc_M2` (3489–3496), `cm_fresh1` Harg
(5692), `cm_fresh2p` Harg (5746), `surv_scN1` (5868), `RawSpliceIso` `M`/`Mx`
(6678–6679) + proofs of `rs_map_fresh` (6692–6709), `G_eq_F_on_surv` (6819–6834),
`rs_map_surv` (6900–6908), `rs_map_shift` (6911–6918), `rsY_rhs_form` (6997),
`ni_map_bound` (7052), link machinery (7266, 7272, 7321), Stage-4 lemmas (3731,
3751, 3765, 3904, 3918, 3966, 4037, 4056). **Other:** `raw_splice` → 2-arg
`mkNet` (146); `step_commuting` (6649–6653) and `raw_splice_iso_compat`
(7599–7616) → 4-field `mkNetIso`; `ni_map_eqb` (6808) drops two `or_introl`s;
`raw_splice_pres_label` deletes the `Hge` assert (7742); `rs_ni_inj` (7088–7145)
restated over `has_agent` (≤M/≤M via `rsY_surv_is_Y_agent` + `ni_inj`; mixed via
`rs_map_surv`/`rs_map_shift` + `ni_map_bound` + `rsY_rhs_form` + `shift_fresh` +
`lia`; >M/>M via `rsY_rhs_form` + `rs_map_fresh` + `lia`).

`Docs`: `Net.v` module header (drop wire paras 55–59), `well_formed` doc,
`net_iso` doc (drop wire clauses, restate `ni_inj` over `has_agent`), `comm_map`
doc (3351–3362, drop "ALL ids" clause), `raw_splice` doc (drop "Wires" para
141–144), `fresh_id` doc (36–43), `docs/design.md` "INet encoding (task #9)".

---

### S3: Add the unified `ru_conn` RHS interface [done] a5aca99

**Code:** `src/INet/Agent.v` (and `Rewrite.v` for the splice).

`Agent.v`:
- Add the endpoint/connection types:
  ```
  Inductive endpoint (A : Type) :=
  | EpBound : nat -> endpoint A
  | EpAgent : port_ref -> endpoint A.
  Definition connection (A : Type) := endpoint A * endpoint A.
  ```
- `Rule`: replace `ru_iface : list port_ref` with `ru_conn : list (connection A)`.
  Update the `Arguments` and the doc.
- Add a `conn_valid` predicate capturing the interface invariants (see Spec) and
  the projection lemmas (`conn_valid_bound`, `conn_valid_agent`,
  `conn_valid_matching`, …).
- `System.sys_valid`: replace the `ru_iface = interface …` and
  `length (ru_iface) = …` conjuncts with a single `conn_valid … (ru_conn r)`
  conjunct. Update the `sys_valid_*` projection lemmas accordingly (rename
  `sys_valid_iface`/`sys_valid_len` to `sys_valid_conn` + the needed projections).

`Rewrite.v`:
- Generalize `rewire_endpoint` to consume `ru_conn`: for a boundary position `i`,
  look up the connection containing `EpBound i`; if it is `(EpBound i, EpAgent p)`
  redirect to the freshened `p`; if it is `(EpBound i, EpBound j)` the endpoint is
  handled by the wire-join (below).
- `raw_splice`: after the existing agent/link splice, **materialize the wires** —
  for each connection `(EpBound i, EpBound j)`, create one link joining the two
  far endpoints (the non-fresh ports of the net links that were incident to
  boundary positions `i` and `j`); a dangling side (no incident net link) leaves
  that far endpoint free.
- Add the splice lemmas for the wire materialization (the new link is well-formed,
  port-injective, and is exactly the P10 `(new,new)` rewire pair).

**Tests:** `dune build` green. Add a small lemma demonstrating a wire rule
splices to the expected link (a worked example matching the user's
`=N |><| M= -> (-wire-, -<B-A>-)` example, if feasible as a definition-level
check).

**Docs:** Document `endpoint`/`connection`/`conn_valid` with the user's three
worked examples (verbatim) as the motivating comment. Update the `Rule` and
`System` docs. Update `docs/design.md` to record the unified-interface encoding
and its equivalence to Arch P10.

**Spec:**
- `conn_valid A Ar (α,β) rhs conn` holds iff:
  1. **Boundary coverage:** the flattened list of all `EpBound` endpoints in
     `conn` is a permutation of `seq 0 (Ar α + Ar β)` (every boundary position
     exactly once).
  2. **Agent coverage:** the flattened list of all `EpAgent` endpoints in `conn`
     is a permutation of `interface A Ar rhs` (every RHS free port exactly once).
  3. **Matching:** no endpoint (of either kind) appears in two connections, and
     no connection is irreflexive (`e1 <> e2`). (1)+(2)+this give "exactly one".)
- A connection is a **wire** iff both endpoints are `EpBound`; a **hand-off** iff
  one is `EpBound` and the other `EpAgent`. (An `EpAgent`–`EpAgent` connection is
  forbidden by (3) only if it duplicates a port; explicitly forbid it: a
  connection has at least one `EpBound` endpoint.)
- The splice's wire materialization must produce a link whose two ends are the
  **far endpoints** of the two net links incident to boundary positions `i`,`j`
  (i.e. the ports of the *other* agents), freshened only in the agent component
  if those far endpoints are themselves fresh (they are not — they belong to
  surviving agents). If a boundary position has no incident net link (dangling),
  the corresponding far endpoint is absent and the wire degenerates (the other
  side stays free).
- Equivalence to P10: a wire `(EpBound i, EpBound j)` corresponds to the Arch
  `(new,new)` rewire pair; a hand-off `(EpBound i, EpAgent p)` corresponds to
  an `(old,new)` pair. Record this in the doc.

---

### S4: Re-establish confluence + unique-NF

**Code:** `src/INet/Rewrite.v` — re-prove (or adapt) the one-step diamond,
confluence, and unique-normal-form theorems under the `ru_conn` splice.

**Tests:** `dune build` green with the confluence + unique-NF theorems checked.

**Docs:** Update the confluence doc comments to note the model now admits RHS
wires (as interface connections) and that the proof carries them.

**Spec:**
- The active-pair disjointness argument is unchanged (main-port links).
- The join-isomorphism must now account for the wire links materialized by the
  splice: two splices at disjoint pairs produce isomorphic nets **including**
  the wire links (the `net_iso` link permutation carries them).
- If a proof gets stuck, record a Design Note (per the `planning` skill) rather
  than weakening the statement.

#### Proof Plan (synthesized from 4-lens analysis, `tasks/proof_notes/59/S4/analysis-{1..4}.md`)

**Target:** `sc_wl_block : Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)` (line 19364).
**Verdict (all 4 lenses):** statement CORRECT. The in-source plan's "both sides permute to `cwl_comb`" is the right global shape but was **false as written** — `cwl_comb` double-counted crossing-component links (worked counterexample in `analysis-4.md`). Fixed by I1 below.

**Lemma decomposition (final, ordered):**

| # | Lemma | Statement (shape) | Status |
|---|-------|-------------------|--------|
| I1 | `cwl_comb` cross-dedup fix | def `:= remove_dup_links (cwl1_comb ++ cwl2_comb)` | **APPLIED** (def change, no statement change) |
| I2 | `comb_resolve_sim_r1` | `resolve_wire_endpoint N a b r1 n q = Some e -> is_wire_bound_pos c d r2 e = false -> comb_resolve n q = Some e` | NEW (easy; mirror of `comb_resolve_sim_r2` 15865) |
| I3 | `sc_far_endpoint_sym` + `sc_wl_char_sym` | sc_N1 bridge: `resolve_wire_endpoint sc_N1 c d r2 n p = Some t -> ∃ t', comb_resolve (n+sc_bb1) p = Some t' /\ t = rw1e t'` | NEW (HARD, critical path; mirror of `sc_wl_char` 18427 / `sc_far_endpoint` 14612) |
| M2 | half (2) | `Permutation (cwl2s ++ wl1p) cwl_comb` | NEW (uses existing `sc_wl_char` + `comb_resolve_sim_r2`) |
| M1 | half (1) | `Permutation (map canon_rename (cwl1s ++ wl2p)) cwl_comb` | NEW (uses I2 + I3; the crossing/conservation case) |
| M3 | `sc_wl_block` | the target | `Permutation_trans M1 (Permutation_sym M2)` |

**Dependency graph:**
```
I1 (def fix) ─┬──────────────► M2 ─┬─► M3 (sc_wl_block)
              │                    │
I2 (sim_r1) ──┼──────────────► M1 ─┘
              │
I3 (sym bridge)┴─────────────► M1
(exists: comb_resolve_sim_r2, sc_wl_char) ─► M2
```

**Independent groups (for parallel workers):**
- **Group A** (worker): I2 + M2. Needs only I1 + existing lemmas. Lower-risk (no new hard crux; M2 reuses the proven `sc_wl_char`).
- **Group B** (parent, via MCP): I3 (`sc_far_endpoint_sym` + `sc_wl_char_sym`). The hard crux — driven directly (subagents fail on hard interactive cruxes; ~800-line mirror).
- **Then** (parent): M1 (needs I2 + I3), then M3 (trivial `Permutation_trans`).

**Per-lemma strategy + proof aids:**
- **I2** `comb_resolve_sim_r1`: short induction on `n`; mirror of `comb_resolve_sim_r2` (15865). The r1-chain is followed identically by both resolvers; no r2-wire-bound port is met (the r1 resolution terminated at non-r2-wire-bound `e`). Tactics: `induction`, `destruct (far_endpoint …)`, `cbn`, `rewrite`.
- **I3** `sc_wl_char_sym`: near-literal mirror of `sc_wl_char` (18427) — swap r1↔r2, sc_N2↔sc_N1, sc_bb2↔sc_bb1, rw2'e↔rw1e, r2_jump↔r1_jump, Hpc/Hpd↔Hpa/Hpb. First prove `sc_far_endpoint_sym` (mirror of `sc_far_endpoint` 14612). Reuse the shared helpers (`comb_resolve_ext`, `comb_resolve_r2chain_step` + r1 analogues, `comb_walk_stable_reduce`, `r2seg_*` family). Budget: `n + sc_bb1`.
- **M2** half (2): `cwl2s` via `comb_resolve_sim_r2` (exists) + `rw1'e`/`comm_map` fix external; `wl1p` via `sc_wl_char` (exists) + `rw2'e` fixes external. Multiset close via `In_In_remove_dup_links` (3364) + length/NoDup.
- **M1** half (1): `cwl1s` via `comb_resolve_sim_r1` (I2) + `rw2e`/`comm_map` fix external; `wl2p` via `sc_wl_char_sym` (I3) + `rw1e`/`comm_map` fix external. Crossing components: r1-link dropped from `cwl1s`, component link supplied by `wl2p`; `cwl_comb` (I1) dedups to one copy.
- **M3**: `apply (Permutation_trans M1 (Permutation_sym M2)).`

**Rejected alternatives (and why):**
- Direct LHS↔RHS bijection: the two sides entangle r1/r2 connections differently; no reuse of `sc_wl_char`/`cwl_comb`.
- `perm_interleave`-only top-level: shuffles passenger blocks but does not relate the wire blocks to `cwl_comb`; kept only *inside* the assembly.
- NoDup/multiset-count route: loses the constructive link correspondence; still needs the same chain accounting.
- Per-link-bijection reformulation: would NOT avoid the hard crossing case (the r2-in-sc_N1 resolution is intrinsically different and requires the symmetric bridge regardless).

**Key risks (from the analyses):**
1. **Conservation law (M1/M2, highest):** whether the re-materialization is per-connection or only multiset-level after `remove_dup_links`. Validate with a `Compute`/QuickChick probe on a concrete interleaved net (r1 chain hitting an r2 chain) before committing to M1.
2. **`sc_wl_char_sym` cost (~800 lines):** near-literal mirror; reuse `sc_wl_char`'s case skeleton + shared helpers.
3. **Multiset bookkeeping with `remove_dup_links`:** closing `Permutation L (remove_dup_links L')` from per-connection `In` facts needs `In_In_remove_dup_links` + a length/NoDup argument; confirm `cwl1s++wl2p` (post-`canon_rename`) is NoDup.
4. **`comb_resolve` is an interleaved walk** (not `resolve_r2 ∘ resolve_r1`): the surviving-case lemmas rely only on the terminal not being wire-bound for the other rule; M1/M2 must handle the general interleaved case. Confirm `sc_cb ≥` the needed bound.
5. **MCP `\/` gotcha:** avoid explicit type annotations containing `\/`; use `or` or `pose proof (lemma …) as H`.

---

### S5: Result agent (reserved label, exactly one, main port free)

**Code:** `src/INet/Net.v` (predicates) + `src/INet/Agent.v` (system param) +
`src/INet/Rewrite.v` (preservation).

- `Net.v`:
  ```
  Definition has_result_agent (A : Type) (N : Net A) (rl : A) : Prop
    (* exactly one agent of N has label rl *)
  Definition result_port_free (A : Type) (N : Net A) (rl : A) : Prop
    (* the (unique) rl agent's main port (a,0) is not the end of any link *)
  ```
  + basic lemmas (exactly-one ⇒ at-least-one and at-most-one; `result_port_free`
  ⇒ the result agent is not in any active pair).
- `Agent.v`: `System` gains a `sys_result : A` field (the reserved label).
  `sys_valid` (or a new `sys_result_valid`) requires every well-formed net in the
  system's domain has `has_result_agent … (sys_result S)` and
  `result_port_free … (sys_result S)`.
- `Rewrite.v`: prove the result agent is **preserved** by `step`/`step_star`
  (its main port stays free; it is never consumed because it never forms an
  active pair).

**Tests:** `dune build` green; the preservation lemmas checked.

**Docs:** Document the result agent as the "entry point to read the result" and
the anchor for S3(connectivity). Update `docs/design.md`.

**Spec:**
- `has_result_agent A N rl` := `exists! a, In (a, rl) (nt_agents N)` (exactly one).
- `result_port_free A N rl` := `forall a, In (a, rl) (nt_agents N) -> ~ port_used A N (a, 0)`.
- The result agent's main port being free means it can never be the main–main
  link of an active pair (`is_active_pair` requires `has_link N (a,0) (b,0)`), so
  it is inert to reduction — the key fact for preservation and for S6.

---

### S6: Single connected component (precondition + result property)

**Code:** `src/INet/Net.v` (`connected` predicate) + `src/INet/Rewrite.v`
(result theorem).

- `Net.v`:
  ```
  Definition connected (A : Type) (N : Net A) : Prop
    (* N has a single connected component over agents + links *)
  ```
  Defined via the reflexive-transitive closure of the agent-adjacency relation
  (two agents adjacent if a link joins any of their ports). + basic lemmas
  (a one-agent net is connected; the empty net is connected/vacuous — decide and
  document; a net is connected iff every agent is reachable from a fixed one).
- `Rewrite.v`: theorem — from a `connected` initial net carrying a result agent,
  the **normal form** (if it exists) is `connected`, and its surviving component
  is the one containing the result agent.

**Tests:** `dune build` green; the result theorem checked.

**Docs:** Document that intermediate nets **may be disconnected** (extra
components are reduced away, e.g. by erasers) and that the result is anchored on
the result agent. Update `docs/design.md`.

**Spec:**
- `connected` is a **precondition on the input** and a **provable property of the
  result** — NOT a global well-formedness constraint (intermediate nets may be
  disconnected).
- The proof anchors on the result agent (S5): the component containing the result
  agent survives to the NF; other components are reduced away. If the "reduced
  away" argument needs a helper invariant (e.g. "only the result-agent component
  is present in the NF"), introduce it and prove it.
- If the full "NF is connected" theorem is blocked (e.g. it needs SN, which is an
  open conjecture per `docs/design.md`), state the strongest provable form (e.g.
  "every normal form reachable from a connected initial net is connected") and
  record a Design Note. Do NOT `Admit`.

---

### S7: Payload types + label→payload map + fixed function set

**Code:** New module `src/INet/Payload.v` (depends on `Basics` only).

- `Inductive payload_type := pt_int23 | pt_int64 | pt_float32 | pt_float64 | pt_none.`
- A payload **value** type per `payload_type` (e.g. `payload_val : payload_type -> Type`
  mapping to the appropriate integer/float representation, or a single tagged
  `Inductive payload_val` — decide and document; keep it lightweight, this is the
  math model).
- The **label→payload-type** map is a `System` parameter (added in S8/S9), not
  here.
- The **fixed function set**: a typed operator family per matching
  `payload_type` pair — `+`, `*`, `-` — with **no autocasts** (an operator is
  defined only for a pair of payload types that share the same numeric kind;
  `float + int` is not a function). Represent as a small record/inductive of
  available functions with a well-typedness predicate.

**Tests:** `dune build` green; a lemma that the function set is well-typed (no
autocast operator exists).

**Docs:** Document the payload-type family, the "no autocast" rule, and that this
is prep for literal-like agents. Wire `Payload.v` into the `INet` dune library.
Update `docs/design.md`.

**Spec:**
- `pt_none` is the "no payload" case (some agent types carry no payload).
- The function set is a **model parameter** (fixed per system), not hardcoded.
- Layering: `Payload.v` sits between `Basics` and `Net` in the `INet` stack.

---

### S8: Net carries payloads + well-formedness

**Code:** `src/INet/Net.v` — extend `Net` so each agent carries a payload of its
mapped type (or none); extend `well_formed` with a payload well-typedness clause.

- `Net` gains a payload field (e.g. `nt_payload : list payload_val` aligned with
  `nt_agents`, or a function `nat -> option payload_val` — decide and document).
- `well_formed` gains `wf_payload`: each agent's payload matches its label's
  mapped `payload_type` (a `pt_none` label carries no payload).
- `net_iso` carries the payload (the isomorphism map preserves payloads).

**Tests:** `dune build` green; a lemma that `net_iso` preserves payloads.

**Docs:** Document the payload field and the `wf_payload` clause. Update
`docs/design.md`.

**Spec:**
- The payload is a **property of the net** (the user's decision), so it lives in
  `Net`, not just in `Rule`.
- Keep the payload encoding minimal (this is the math model; concrete bit-widths
  are an Arch concern).

---

### S9: Rule payload-transforms + `sys_valid` + `raw_splice` threading

**Code:** `src/INet/Agent.v` (rule transforms + validation) +
`src/INet/Rewrite.v` (threading through the splice).

- `Rule` gains a **payload-transform** field: for each RHS agent, a function from
  the LHS payloads to the RHS agent's payload, drawn from the fixed function set
  (S7).
- `System.sys_valid` gains a conjunct: each RHS payload is a **function of the
  LHS payloads** (no constants / no out-of-thin-air payloads; no autocasts — the
  transform must be a member of the fixed, well-typed function set).
- `raw_splice`: thread payloads — the RHS agents' payloads are computed by
  applying the rule's transforms to the LHS agents' payloads; surviving agents
  keep their payloads.

**Tests:** `dune build` green; a lemma that the splice preserves payload
well-typedness (the result net is `well_formed` including `wf_payload`).

**Docs:** Document the no-out-of-thin-air rule and the transform threading.
Update `docs/design.md`. This is the **last** subtask: the commit carries
`Closes #63` and `Closes #59`.

**Spec:**
- "No out-of-thin-air payloads": every RHS payload is syntactically a function
  application from the fixed function set to LHS payloads. No constant payloads,
  no payload appearing without a LHS source.
- The transform is validated **statically** in `sys_valid` (the function-set
  membership + well-typedness), so the splice threading is a straightforward
  computation.

---

## Context for subagents (accumulated digest)

- **Build gate:** `dune build` (Rocq 9.3). A checked proof is the verification;
  no separate test run. See the `build` skill for exact commands.
- **Proof method:** develop in the coqtop loop (`coqtop -l <file>`), not the
  build loop. See the `coqtop` skill and `docs/rocq-cheatsheet.md`.
- **`lia` pitfall:** cannot reduce a `max`-defined term; keep `max` opaque and
  use explicit bound lemmas.
- **`In` is a Fixpoint:** use `In_map`, `in_app`, `in_or_app`, etc.
- **NoDup of `flat_map`:** the interface is a `flat_map` of per-agent free-port
  lists; NoDup arguments need the per-agent NoDup + cross-agent disjointness.
- **`net_iso` is explicit:** an isomorphism is a witness to exhibit (a
  `Permutation`-based record), not a canonicalization function.
- **Commit format:** `<type>(59-S<n>): <imperative summary>` + detailed body;
  exactly one subtask id per commit; `Closes #<sub>` as a standalone line on the
  completing commit.
- **Mirror the plan:** after marking a subtask done, run
  `python3 scripts/sync_plan_comment.py 59`.

---

## Design Notes (discovered during implementation)

### S2 block: `Arch/Datapath.v` depends on `nt_wires` (plan gap)

**Status (2026-12-05):** Resolved by setup (d349b9d): the concrete reducer
(`Datapath.v`/`Reducer.v`) is disabled pending the new Arch design, so S2
became INet-only and landed as c877c6e. The Arch-side rework of RHS-wire
handling (the write-result phase and its lemmas) is deferred to a follow-up
task.

**Root cause.** S2's spec drops `nt_wires : list (nat * nat)` from the `Net`
record (`src/INet/Net.v`), scoped to `src/INet/{Net,Rewrite}.v`. But
`src/Arch/Datapath.v` — which is part of the `dune build` gate — projects
`nt_wires (ru_rhs r)` in 16 places: once in the reducer's write-result phase
(`rd_write_result`, line 569: `mint_rhs_wires M3 (nt_wires (ru_rhs r))`) and
15 times in the lemmas about that phase (lines 1201, 1240, 1244, 1318, 1322,
1369, 1388, 1420, 1461, 1465, 1688, 2471, 2474, 3176, 3180). Dropping the
field makes those identifiers undefined, so `dune build` cannot be green after
S2 unless `Datapath.v` is also changed. No subtask in this plan touches
`src/Arch/`.

The plan's Context claims "The Arch layer (P10, #54) already treats a RHS wire
as a **port-to-port connection unified with the rewiring**." That holds at the
*signature* level (#54 is signature-only) but not in the current
*implementation*: `Datapath.v` mints RHS wires as standalone entries in the
memory's wires region (`mint_rhs_wires`, the `OOM_WIRES` error code,
`wires_region_entries`), i.e. the pre-P10 encoding. There is no `Correctness`
module yet, so no equivalence proof currently constrains the reducer's wire
handling — but the Arch model would silently diverge from the math model for
any rule whose RHS carries wires.

**Verification performed (reconnaissance only, no edits):**
- Full line-maps of every wire-related symbol in `Net.v` (2506 lines) and
  `Rewrite.v` (8900 lines); all S2 deletions are identified and the INet-side
  edits are fully planned (records, predicates, canonical-form section,
  max/bound lemmas, inverse-iso machinery, join-iso and raw-splice-iso
  machinery, trailing sections).
- Cross-module grep: outside `src/INet/{Net,Rewrite}.v`, the only file using
  any S2-deleted symbol is `src/Arch/Datapath.v` (`nt_wires` × 16). No
  `mkNet`/`mkWellFormed`/`mkNetIso`/`mkRule` constructions anywhere in Arch.
  `tests/` has no `.v` files.
- Baseline `dune build` green at 5f9e179.

**Decision needed (task owner).** How should the Arch reducer handle RHS wires
once `nt_wires` is gone?
- **(a) Temporary divergence:** extend S2's scope with a minimal `Datapath.v`
  patch (`nt_wires (ru_rhs r)` → `nil` in all 16 places). The build goes green
  immediately, but the formalized reducer silently stops minting RHS wires —
  the Arch model diverges from the math model for rules with RHS wires until
  the Arch side is properly updated; the wire-minting phase, `OOM_WIRES`, and
  the wires-region allocation become dead code that misdescribes the machine.
- **(b) New subtask:** insert an Arch-side subtask (the Arch half of the P10
  unified delta) that reworks the write-result phase to realize RHS wires as
  rewiring, ordered **before** S2 (the gate forbids landing S2 with a red
  build).
- **(c) Other arrangement** — e.g. a deprecated `nt_wires := nil` accessor in
  `Net` is rejected by #60's acceptance criterion "no `nt_wires` anywhere in
  `INet`".

**Remaining work (once the decision is made):**
- The INet-side S2 edits are fully planned and mechanical; they can be
  executed immediately under (a), or after the new Arch subtask under (b).
- Under (b), the new subtask must rework `rd_write_result`'s wire-minting
  phase and its ~15 lemmas, plus the `step_transfer_sizes`/`step_cycles`
  accounting that enumerates the "mint each RHS wire" transfers.

**Admitted goals:** none.

### S3 block: `step_commuting` is false for interacting wires (model defect)

**Status (updated 2026-12-16):** Resolved. The defect was **fixed** by
implementing option (a) in `a5aca99` (S3 canonicalization): wire
materialization now resolves the wire graph **transitively**
(`resolve_wire_endpoint`), and the old `wire_link` guard (which returned
`None` when a far endpoint was itself a boundary port of the same rule) was
removed. The counterexample recorded below was constructed against the
pre-`ru_conn` `raw_splice`/`wire_link` definitions and **no longer applies**
to the current model.

**The counterexample (verified by `Eval compute`).**
- `A := nat`; `Ar 3 = 4`, `Ar 4|7|8|9|10 = 0`, `Ar _ = 1`.
- `N`: agents 1–6; links `(1,0)-(2,0)`, `(3,0)-(4,0)`, `(1,1)-(3,1)`,
  `(2,1)-(3,2)`, `(3,3)-(5,1)`, `(3,4)-(6,1)`. `well_formed A Ar N` is proved.
- `r1 = mkRule (1,2) (mkNet A [(7,7);(8,8)] [((7,0),(8,0))])
  [((EpBound 0),(EpBound 1))]` — one wire between its two boundary ports.
- `r2 = mkRule (3,4) (mkNet A [(9,9);(10,10)] [((9,0),(10,0))])
  [((EpBound 0),(EpBound 2)); ((EpBound 1),(EpBound 3))]` — two wires.
- All section hypotheses hold: `well_formed N`; `is_active_pair` for (1,2) and
  (3,4); agent-disjointness; `well_formed` of both RHSes; and `conn_valid` for
  both rules (boundary/agent coverage by permutation, irreflexive,
  has-a-boundary — checked by computation: `bound_flat r1 = [0;1] = seq 0 2`,
  `bound_flat r2 = [0;2;1;3] ~ seq 0 4`, both `agent_flat = [] = interface`).
- The interaction: r1's wire joins boundary ports (1,1) and (2,1); in `N`
  those are linked to (3,1) and (3,2), the far endpoints of r2's wires. The
  wire identifications of the two rules thus overlap on agent 3's ports
  {1,2,3,4}.

**Result (the falsification).**
- `nt_links (raw_splice A Ar (raw_splice A Ar N 1 2 r1) 3 4 r2)`
  `= [(14,0)-(15,0); (25,0)-(26,0)]` — **2 links**.
- `nt_links (raw_splice A Ar (raw_splice A Ar N 3 4 r2) 1 2 r1)`
  `= [(16,0)-(17,0); (25,0)-(26,0); (5,1)-(6,1)]` — **3 links**.

Different link counts ⇒ the two double-splices are not isomorphic ⇒
`step_commuting` fails.

**Root cause.** Per-connection wire materialization does not resolve the wire
graph **transitively**. In order 12, r1's wire link `((3,1),(3,2))` is dropped
by splice 2, and r2's re-materialization is killed by the `wire_link` guard
(`src/INet/Rewrite.v` lines 214–215: `wire_link` returns `None` when a far
endpoint is itself a boundary port of the same rule) — so the identification
of `{(3,1),(3,2),(3,3),(3,4)}` is lost and `(5,1)`/`(6,1)` stay free. In order
21 the same identification propagates correctly to `((5,1),(6,1))`. The two
definitional choices responsible are the `wire_link` guard (214–215) and the
wire-no-op in `rewire_at_bound` (255–263).

**What was attempted.**
- S3's recipe step 1 ("rw2 is the identity on wl1") is **disproved**: a wire
  link of r1 can have an endpoint at c/d (reached `False` with a legitimate
  link from a wire-bound port to `(c,_)`).
- The endpoint-crux route (`cm_pair_link (rw2 l) = rw2' l` elementwise) is
  individually true but cannot rescue the false theorem — the link-count
  mismatch happens before any renaming.
- The strict block equalities `map_cm_wl1s : map cm_pair_link wl1s = wl1p` and
  `map_cm_wl2p : map cm_pair_link wl2p = wl2s` are false in general; the joint
  block statement `Permutation (map cm_pair_link wl1s ++ map cm_pair_link wl2p)
  (wl1p ++ wl2s)` also fails on the counterexample ([] vs one link).

**Decision (resolved; implemented in `a5aca99`).** Option (a) was chosen and
implemented: wire materialization resolves the wire graph **transitively**
(connected components of the wire-identification relation across both
rules' connections), via `resolve_wire_endpoint` in `wire_link`; the old
same-rule boundary-port guard was removed. Rejected alternatives:
- **(b) Domain restriction:** forbid links between wire-bound ports of
  different rules — rejected: weakens the model's generality.
- **(c) Descope:** defer wire-carrying confluence to a later task — rejected:
  the model fix (a) was feasible and landed in S3.

**Admitted goals:** all in-flight under S4 (the `step_commuting` re-proof on
the fixed model). Current state (working file, backed up at
`.rb_work_backup.v`; the canonical `src/INet/Rewrite.v` carries the same
`sc_wl_char` skeleton with the admits below):
- The **Hnore (no-reentry) argument** — the core of the J2 bound — is now
  **fully proven (no admits)** in the working file: both case branches
  (`bl` on the r2 chain vs. past `bterm`) close, the latter by a NoDup
  contradiction (the walk from `esc` revisits `esc`). It rests on 14 new
  walk-theory lemmas (committed `c76ec08`): `comb_walk` step decomposition
  (Some/None), prefix monotonicity, suffix extraction, stability at a
  stopping point, prefix-of-terminated, `leb_true_le`/`leb_false_ge`,
  `In_app_left`/`In_app_right`, `suffix_ends_at`, `app_cons_ne_nil`, and
  `t_chain_not_last_step`.
- Remaining admits in `sc_wl_char`: a temporary `admit.` (the refined-budget
  step, now reduced to the J1/J2 bound: show the walk from `esc` needs only
  `n' + sc_bb2 - length (f' :: tl)` steps, i.e. J1 ≤ n'−1 and J2 ≤ sc_bb2−m
  via Hnore) and the five sibling case-branches still at the main goal;
  `Admitted.` at the end of `sc_wl_char` and of `sc_wl_block`.
- **Refined-budget progress (working file, uncommitted):** three Local
  Lemmas added before `sc_wl_char` and compiling clean:
  `nodup_to_tnodup` / `tnodup_to_nodup` (bridges between Stdlib `NoDup` and the
  inductive `t_nodup`) and `r2wb_nodup_len_bound` (a `NoDup` list of
  r2-wire-bound `c d` ports has length ≤ `sc_bb2`, by the distinct-position
   argument of `t_chain_terminating_len_bound`).
   - **J2 bound — NOW PROVEN (working file, no admit):** with
     `cdW := filter (r2-wire-bound) W` (the r2-step landings in the esc-walk),
     `NoDup_filter` + `Hnore` (disjoint from `f' :: tl`) + `NoDup_app` +
     `r2wb_nodup_len_bound` on `cdW ++ (f' :: tl`) give `length cdW + m ≤ sc_bb2`,
     i.e. **`HcdW_len : length cdW ≤ sc_bb2 - m`** (= J2 ≤ sc_bb2−m), closed by `lia`.
   - **J1 bound — THE REMAINING CRUX (open):** need `length abW ≤ n' + 1` where
     `abW := filter (r1-wire-bound) W` (esc + r1-step landings; `length abW = 1 + J1`),
     i.e. J1 ≤ n'. The naive "J1 = pure-r1 steps" argument FAILS: the esc-walk may
     take r2 detours landing on NEW a/b ports, giving r1 steps beyond the pure-r1
     walk from `esc` (the IH `resolve … r1 n' esc = Some t` bounds only the FIRST
     r1-run, up to the first r2-bound far endpoint). A coupled bound is needed.
     Open structural question: can the esc-walk have multiple r1-runs separated by
     r2-runs? If so, the refined budget `n' + sc_bb2 - m` may be too small and the
     budget in `comb_resolve_r2chain_step` needs revisiting.
    - **⚠️ OFF-BY-ONE (found this session) — the crux sharpened:** the two bounds
      above sum to `|abW| + |cdW| ≤ (n' + 1) + (sc_bb2 - m) = n' + sc_bb2 - m + 1`,
      ONE MORE than the `≤ n' + sc_bb2 - m` needed for
      `comb_walk (n' + sc_bb2 - m) esc = W` (since `|W| = |abW| + |cdW|` and
      `comb_walk B esc` has ≤ B elements). The naive `J1 ≤ n'` (i.e.
      `|abW| ≤ n' + 1`) is therefore **NOT sufficient on its own**. Closing it
      requires a STRICT inequality, either:
      (a) `|abW| ≤ n'` (i.e. `J1 ≤ n' - 1`): `abW` a *strict* prefix of the pure-r1
          walk on `sc_N2` from `esc`; or
      (b) `|cdW| ≤ sc_bb2 - m - 1`: an r2-wire-bound position NOT in
          `cdW ++ (f' :: tl)` (candidate `f = far_endpoint N p`; needs
          `f ∉ f' :: tl`, currently UNPROVEN).
      Neither is established yet.
    - **KEY INSIGHT (supersedes the case-split above) - NO CASE SPLIT NEEDED:**
      the crux `comb_resolve (B - m) esc = Some t''` (with `B = n' + sc_bb2`)
      requires the walk `W` to complete within `B - m` **steps**, i.e.
      `|W| - 1 <= B - m`, i.e. `|W| <= B - m + 1`. The `-1` (a walk of `|W|`
      ports takes `|W| - 1` steps) absorbs the off-by-one that motivated the
      case split. So the crux follows from THREE unconditional facts + a
      walk-stability lemma:
        - `HW_len : |W| <= |abW| + |cdW|` (DONE, `filter_cover_len`),
        - **F11 : `|abW| <= n' + 1`** (THE remaining crux - see below),
        - `HcdW_len : |cdW| <= sc_bb2 - m` (DONE, unconditional J2),
        - a walk-stability lemma (`comb_walk_stable` / `comb_walk_stable_at_stop`
          / `comb_walk_prefix_mono`): `|W| - 1 <= B - m` implies
          `comb_walk (B - m) esc = W` implies `comb_resolve (B - m) esc = Some t''`.
      Summing: `|W| <= (n' + 1) + (sc_bb2 - m) = B - m + 1`. **The case split
      (FA1/FB1) and the strict-inequality options (a)/(b) are therefore NO
      LONGER NEEDED; FB1 is dropped.** Only F11 remains.
    - **F11 = `|abW| <= n' + 1` (NON-strict) - THE single remaining crux.**
      Core = **correspondence**: the r1-wb ports of `W` (in order) form a
      `t_chain` from `esc` on `sc_N2`. Why it holds: `rewire_endpoint` is the
      identity off its two agents (c,d) (`rewire_endpoint_fixed_net`), and
      r1-chain ports have agent a/b, so `rw2'e` is the identity on them. At an
      r1-wb port, the combined walk's r1 step and the pure-r1 walk's r1 step
      agree; r2 diversions are collapsed by `r2_jump` (`sc_far_endpoint`).
      Plan: (1) correspondence - `abW` is a `t_chain` from `esc` on `sc_N2`
      [HARD; lemma `comb_walk_r1_tchain` in progress in `rb_work.v`];
      (2) `abW` is a prefix of the terminating `t_chain` `esc :: tl2`
      (`Hsc2chain`, via `t_chain` uniqueness/prefix);
      (3) `|esc :: tl2| <= n' + 1` (budget: the pure-r1 resolution
      `resolve ... r1 n' esc = Some t` took <= n' steps = `|esc :: tl2| - 1`);
      (4) conclude `|abW| <= n' + 1`.
      The HARD subcase is the **r2 diversion** (p r1-wb, `far_endpoint N p`
      r2-wb): need `t_step sc_N2 p = Some h` where `h` is the first r1-wb port
      after the r2 chain; this reduces to `r2res f'` (the full r2 resolution)
      landing where the combined walk's r2 segment lands - structurally
      supported by `comb_walk_r2chain_reaches_esc` (r2-wb ports of the walk
      form an r2 `t_chain`).
    - **`sc_wl_r2seg` building block — FUNDAMENTALLY FLAWED (removed; saved to
      `/tmp/opencode/sc_wl_r2seg_draft.v`):** attempted to establish option (a) via
      a segment-correspondence lemma (the combined walk from `x` follows the r2
      chain `l2` then one r1 step). The induction on `l2` does NOT support the
      recursive call, which changes BOTH the budget (`B → B - 1`) and the position
      (`x → u0`); the induction hypothesis `IHl2` is for the *fixed* `B` and `x`.
      Fixing it requires `generalize dependent B, x` (and the associated
      `Hfe`/`Hwb`/`Hwp`/`Hbudget`) before the induction — a significant restructure
      not yet attempted. `rb_work.v` is restored to green (EXIT=0, 0 admits) with
      the lemma removed.
    - **MECHANICAL PARTS — DONE this session (working file, green, 0 admits):**
      the case-split strategy is now half-built. Two new Local Lemmas before
      `sc_wl_char` + the facts they yield in the proof:
      - `comb_walk_wb_ports` (coverage): every port of a combined walk whose
        start is wire-bound (r1 or r2) is itself wire-bound — the start is wb and
        each successor is the wire partner of a wb far endpoint. Applied with
        `esc` (r1-wb, `Hwbe`) gives `Hcov : forall x, In x W -> r1wb x \/ r2wb x`.
      - `filter_cover_len` (counting): if every element of `W` satisfies `P \/ Q`,
        then `length W <= length (filter P W) + length (filter Q W)`. Yields
        **`HW_len : length W <= length abW + length cdW`** (the F12 *inequality*;
        the full equality is not needed for the upper bound).
      - **FA1 / option (b) — NOW PROVEN:** `Hfa1 : ~ In f W -> length cdW <=
        sc_bb2 - m - 1`. In Case A (`f` not in the walk), `f` (r2-wb, `Hwb2`) is a
        further distinct r2-wb port beyond `cdW ++ (f' :: tl)`, so the enlarged
        union `(cdW ++ (f' :: tl)) ++ [f]` is NoDup + all-r2-wb and fits the
        `sc_bb2` r2 budget via `r2wb_nodup_len_bound`, sharpening J2 by one.
        (Uses `Hf_not_chain`, `HcdW_disj`, `Hunion_nd`/`Hunion_wb`.)
      - **Remaining for Case A: F11 / option (a) — THE CRUX (open):**
        `length abW <= n' + 1` (i.e. J1 ≤ n'). Confirmed NON-mechanical: the
        esc-walk's r1-steps are NOT simply bounded by the pure-r1 budget, because
        r2-detours can land on new a/b ports (multiple r1-runs). The simple
        budget argument (`r1_steps + r2_steps <= n' + sc_bb2 - 1`) only yields
        `r1_steps <= n'` when `r2_steps >= sc_bb2 - 1`, which fails in general.
        Needs a structural argument coupling the r1-runs to the r2-detours.
      - **Case A is thus one lemma (F11) from closing:** with `HW_len` + `Hfa1`
        (Case A) + F11, `length W <= (n' + 1) + (sc_bb2 - m - 1) = n' + sc_bb2 - m`,
        closing goal 1 for Case A. Case B (`f in W`) remains FB1.
- **Ltac2 composite tactics — FINAL decision: not usable in `Rewrite.v`.**
  Built (`/tmp/opencode/ltac2_tactics.v`, 12 tactics) and documented
  (`docs/ltac2.md`). The `lia`/plugin unbinding was root-caused + solved
  (wrap each in `ltac1:(…)` and re-expose under the same name — `ltac2_tactics.v`
  §0, `docs/ltac2.md` §12). But a **deeper, non-fixable** blocker remains:
  Ltac2 proof mode (mandatory for the composite Notations) makes `unfold`
  unable to resolve **local `set` definitions**, which `Rewrite.v` uses 528×
  (incl. 54 multi-ref forms). This is a Rocq 9.3 Ltac2-mode limitation, not a
  name collision. **Decision:** keep `Rewrite.v`/`rb_work.v` in Classic mode
  with the pure-Ltac1 composites (zero parser side-effects); the Ltac2
  artifacts stay documented for future files that don't rely on
  `unfold <local set def>`. See `docs/ltac2.md` §12–13 and
  `/tmp/opencode/ltac2_investigation.md`.
- **Helper lemmas in `rb_work.v` (compiling, EXIT=0):** `nodup_to_tnodup`,
  `tnodup_to_nodup` (uses `NoDup_nil`/`NoDup_cons`, capital N — the Stdlib
  constructor names), and `r2wb_nodup_len_bound`. These make the J2 bound
  (≤ sc_bb2 − m) directly provable. The file ends with `Show.` and the 7 open
  goals of `sc_wl_char` (goal 1 = the refined budget `comb_resolve
  (n' + sc_bb2 - m) esc = Some t''`).
- **✅ `sc_wl_char` FULLY PROVEN + INTEGRATED (this session).** The refined-budget
  crux `comb_resolve (n' + sc_bb2 - m) esc = Some t''` is discharged (0 admits) via
  F11 (`|abW| ≤ n'`, strengthened) + `HcdW_len` + `HW_len` + the walk-stability
  lemma `comb_walk_stable_reduce` (no case split, per the KEY INSIGHT above). The
  five sibling case-branches close by the base proof's arguments (the `e`-not-r1-bound
  branch via `comb_resolve_sim_r2` + `comb_resolve_ext`; the `f`-not-r2-wire-bound
  branch by the IH + `rw2e_r1bound_fixed`/`rewire_endpoint_kept`; the two `None`
  branches by `discriminate`). All helper lemmas (`r2seg`, `r1wb_not_r2wb`,
  `r2seg_tc_cons`, `r2seg_terminating`, `filter_comb_walk_head_is_start`,
  `sc_bound_r1_not_r2bound`, `resolve_tchain_len`, `t_chain_prefix_bound`,
  `comb_walk_S_nonnil`, `comb_walk_short_terminates`, `comb_walk_stable_reduce`,
  `r2seg_terminating_r1`, `comb_walk_r1_tchain`, plus `nodup_to_tnodup` /
  `tnodup_to_nodup` / `r2wb_nodup_len_bound`) are now in `src/INet/Rewrite.v` before
  `sc_wl_char`. `dune build` GREEN (exit 0). **Remaining for S4:** `sc_wl_block`
  (the wire-link permutation, still `Admitted.`) and the confluence/unique-NF
  theorems that consume `step_commuting`.

### S4 block: `sc_wl_block` is false — hand-off-terminal wire defect (2026-12-18)

**Status:** BLOCKING. `sc_wl_block` is **false as stated** — a model defect in
wire materialization, independently verified by a `Compute` probe (see
`tasks/proof_notes/59/S4/crossing-analysis.md`, VERIFICATION section).

**[USER GUIDANCE] (verbatim, issue #59 comment 7845426583):** "Option 3. But be
careful with docs. They may be not refreshed. Briefly: wire is reduction rule
RHS only primitive. No wires in iteraction Net. In interaction net ports
directly point each other. You can find some examples in examples on lambda to
interaction nets translation. Some rules contains wires."

**The defect (verified counterexample).** Agents a(3),b(1),c(2),d(1),t(1); N
links `(a,0)—(b,0)`, `(c,0)—(d,0)`, `(c,1)—(a,1)`, `(c,2)—(a,2)`, `(a,3)—(t,1)`;
r1 = hand-off@(a,1) + wire (a,2)~(a,3) + hand-off@(b,1); r2 = wire (c,1)~(c,2)
+ hand-off@(d,1). Then `cwl1s = cwl2s = wl1p = []` but
`wl2p = [mk_link (fresh,1) (t,1)]`. In `sc_N2` the r1 chain from (a,2) reaches
the r1 **hand-off** port (a,1) via the materialized r2 wire;
`resolve_wire_endpoint` returns `None` there (`wire_partner_of = None` for
hand-offs, `Rewrite.v` line 235-238), so the r1 wire is never materialized. In
`sc_N1` the same component materializes (hand-off already freshened). Length
equation fails: `1 ≠ 0`. No renaming repairs a missing element.

**Root cause.** `resolve_wire_endpoint` (line 235-238): when the far endpoint
`e` is a bound port that is NOT wire-bound (i.e. a **hand-off** port),
`wire_partner_of` returns `None` and the resolution dies. Per the user guidance
(wires are RHS-only primitives materialized into direct port-to-port links), the
resolution should instead continue to the **freshened port** the hand-off
targets. This is the same *kind* of defect S3 fixed (transitive wire
resolution), but for the hand-off case.

**Semantics investigation (per user Option 3).** The lambda rules
(`src/LambdaCalculus/Agents.v`) confirm: wires connect RHS ports; hand-offs
connect LHS boundary positions to RHS free ports; in the net, ports point
directly at each other (no wires). The materialization must produce a direct
link between the resolved endpoints, following hand-off redirects to the
freshened port.

**Decision pending:** model fix (make the wire resolution follow hand-offs to
the freshened port; changes `raw_splice` semantics — re-check `raw_splice_wf` +
single-splice theorems) vs. side condition (exclude live crossing components
with hand-off terminals; weakens confluence). Leaning model fix per user
guidance.
