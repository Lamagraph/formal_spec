# Proof Plan — #93 crux: walk-level cross-resolution commutation

**Parent synthesis** of the 4-lens structure phase (`analysis-{1..4}.md`) +
`parent-git-archaeology.md`. Branch `feature/67-lambda-roundtrip`.

## 0. Reframe (from git-archaeology — overrides the "mirror sc_wl_char" framing)

- `sc_wl_char` (Commutation.v:9115) is **`Admitted`** (ends `Admitted.` at :9939)
  AND **dead code** (unused). Do **NOT** mirror it; do **NOT** route through it.
- The real dependency chain (KNOWN GAP comment :11370-11388):
  `sc_wl_block` (:11389, `Admitted`) ← (`bridge_r2_x` crossing bridge **+**
  partition disjointness) ← **walk-level cross-resolution commutation** (the crux).
- Green foundation (all `Qed`, verified): `sc_far_endpoint` (:5080),
  `sc_far_endpoint_sym` (:10081), `r2_partner_resolves` (:4931), `bridge_ep`
  (:11033), `bridge_ep_r1` (:11151), `r1/r2_jump_Some_char` (:6040/:6026),
  `sc_f_not_r1wb` (:5997), `cm_fresh1`/`cm_fixes_agent`, the `comb_*` web, the
  `t_chain` web (ResolveWalk.v), `wire_link_Some_char`, `canon_rename_mk_link`.
- All S15 scaffolding (`bridge_r2_x`, `bridge_r1_nc`, `bridge_r2_nc`,
  `sc_wl_partition`, `sc_wl_A`, `sc_wl_B`) is **new work** (none exist yet).

## 1. The corrected statement (C1) — the task sketch was WRONG

Analysts 1 & 2 independently found (and `Compute`-verified on the `t_cross`
witness) that the task sketch carries **one extra `wire_partner_of` on the RHS**.
The correct port-level correspondence, for an r1-wire-bound port `f` whose
r1-jump lands on an r2-wire-bound port (the crossing):

```coq
(* cross_resolve_comm — the walk-level cross-resolution commutation (#93 crux). *)
Local Lemma cross_resolve_comm (f t : port_ref)
      (Hf     : is_wire_bound_pos A Ar a b r1 f = true)
      (Hjump  : r1_jump f <> None)
      (Hcross : is_wire_bound_pos A Ar c d r2
                 (match r1_jump f with Some x => x | None => f end) = true)
      (Hres   : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f = Some t) :
  resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2
      (match r1_jump f with Some x => x | None => f end)
    = Some (comm_map sc_M sc_M1 sc_M2 (fst t), snd t).
```

- Bounds: LHS `sc_bb2`, RHS `sc_bb1` (the `wire_link` bounds).
- `canon_rename` applies **per-endpoint** (`comm_map` on the agent id), because
  the lemma relates single resolutions, not a materialized link.
- The wire-partner extension (C2) is a thin corollary (apply to `wp_r1 f`).
- `bridge_r2_x` lifts C1+C2 to the link level via `wire_link_Some_char` +
  `canon_rename_mk_link` + `mk_link` canonicity.

**Witness (Compute-true):** `t_cross = (\x.xx)((\y.y)(\z.z))`, `a b = 6 0`,
`c d = 5 3`, both `rule_a_a`. Crossing r1 wire `(6,2)–(0,2)`, r2 wire
`(5,1)–(3,1)`, merged by the `(a/b)–(c/d)` link. With `f = (0,2)`:
`r1_jump f = (5,1)`; C1 gives `r2res_sc_N1 (5,1) = (1,0) = r1res_sc_N2 (0,2)`. ✓
Both splice orders materialize the identical link `(1,0)–(4,0)`.

## 2. The key insight (resolves Worker D's blocker)

Worker D blocked because "the r2-walk terminates at an r1-wire-bound but not
r2-wire-bound N-terminal, leaving no r2-wire-bound port to feed
`r2_partner_resolves`." The resolution (Analysts 1 & 3 agree):

- **`r2_partner_resolves` (N-level) is the base congruence only at INTERNAL
  crossing steps** — where both legs are still walking and the crossing port is
  r2-wire-bound.
- **The TERMINAL case closes by `cm_fixes_agent` (plain) / `cm_fresh1`
  (hand-off) WITHOUT invoking `r2_partner_resolves`** — at that terminal the
  `sc_N2` r1-walk has already jumped over the r1 wire, so the two walks are
  related by the induction hypothesis directly.

This is the crux of the crux and is consistent with the witness (terminals
`(1,0)`, `(4,0)` are non-wire-bound ports of `N`, closed by `cm_fixes_agent`).

## 3. Lemma decomposition (6 lemmas, 3 waves)

| # | Name | Wave | Statement (sketch) | Justification |
|---|------|------|--------------------|---------------|
| 1 | `sc_f_not_r2wb` | W1 | r1-wire-bound ⇒ not r2-wire-bound (mirror of `sc_f_not_r1wb` :5997) | Mechanical disjointness case-split used throughout. |
| 2 | `scN2_step` | W1 | One r1-step of the `sc_N2` resolution of `p` (outside c d): `far_endpoint sc_N2 p = Some e` with `e = r2_jump f` (if `f` r2-wb) else `rw2'e f` | Unfolds `sc_far_endpoint` into step form. Characterization (no induction). |
| 3 | `scN1_step` | W1 | Mirror of 2 for the `sc_N1` r2-resolution (`r1_jump`/`rw1e`) | Unfolds `sc_far_endpoint_sym` into step form. |
| 4 | `cross_jump_congr` | W2 | At the crossing step (N-terminal `f` r2-wire-bound), the `sc_N2` r1-resolution's `r2_jump f` equals (up to the N-level congruence) the `sc_N1` r2-resolution's continuation | **Highest risk.** Lifts `r2_partner_resolves` (N-level) across one crossing step, translating back via `sc_far_endpoint_sym`. |
| 5 | `cross_resolve_comm` | W2 | Statement (C1) above | **The crux.** Induction on the combined walk; combines 1-4. |
| 6 | `bridge_r2_x` | W3 | `wire_link sc_N1 c d r2 cc2 = canon_rename (wire_link sc_N2 a b r1 cc1)` for the crossing `cc2`/`cc1` | C1+C2 per boundary-port pair + `canon_rename_mk_link` + `wire_link_canonical`. Mechanical once 5 lands. |

Dependency: (1)→(2)/(3)→(4)→(5)→(6). Only Wave 1 is parallelizable; (4)→(5)
are sequential (the induction consumes the congruence).

## 4. Induction strategy (the crux of the crux)

**Induct on the combined walk** (`comb_walk n p` in `N`, or equivalently on the
step bound `n` à la the `sc_wl_char` body :9119+), NOT on a single resolution's
depth. Rationale: the two resolutions (`sc_N2` r1-walk, `sc_N1` r2-walk) do not
step in lockstep — each compresses the other rule's wire sub-walks. The combined
walk is the common spine both project onto.

- **IH (desynchronized legs):** after `k` combined steps, the `sc_N2` r1-walk's
  current port `p2` and the `sc_N1` r2-walk's current port `p1` satisfy
  `r2res_sc_N1 (p1) = canon_rename_port (r1res_sc_N2 (p2))` (whenever both
  defined). Stating the IH at the *desynchronized* ports is essential — a
  synchronized-port IH will not carry the crossing step.
- **Step cases:** (i) plain (both advance — use 2/3); (ii) r2-wire crossing
  (`sc_N2` jumps via `r2_jump`, `sc_N1` advances — use 4, the base congruence);
  (iii) r1-wire step (symmetric; `sc_f_not_r2wb` shows it cannot occur
  mid-crossing).
- **Terminal:** closes by `cm_fixes_agent`/`cm_fresh1` (see §2).
- **Template:** `r2_partner_resolves` body (:4944-5072) for the `t_chain`
  mirror argument; `sc_wl_char` body (:9119+) for the step-bound induction shape.

## 5. Main risks

1. **Hand-off branch untested by the witness** (both rules `rule_a_a`, wires
   only; `comm_map 6 5 6` is the identity on all ids involved). The
   `cm_fresh1`/`bridge_ep_r1` branch is validated only by existing infra.
   **De-risk:** build a hand-off-crossing witness (e.g. `rule_a_d` × `rule_a_a`,
   or a synthetic `Net`) and `Compute`-probe C1 before dispatching workers.
2. **Desynchronized-IH crossing step** is the main technical risk (Worker D's
   exact blocker). Mitigated by §2 (terminal by comm_map facts, not the
   congruence).
3. **Budget adequacy:** the combined walk may need `sc_bb1 + sc_bb2`; confirm
   via `comb_resolve_mono`/`_ext`.
4. **`remove_dup_links_map_perm`** is trapped `Local` in `Rewrite.v` (needed for
   the `sc_wl_B`/`sc_wl_block` dedup steps, not the crux). Layering fix:
   relocate to `WireResolveProps.v`.

## 6. Worker dispatch plan

- **De-risk (parent, rocq-mcp) — RESOLVED 2026-12-23:** a hand-off-crossing
  witness is **not reachable from an initial lambda net**: closed lambda terms
  have no A-D active pairs in the initial encoding (verified: in `(\x.xx)` the
  D agent's main port links to the abstraction's aux2, not an A main port), so
  `rule_a_d` (the hand-off producer) only fires *after* reductions. The
  hand-off terminal branch is therefore validated by the existing
  `bridge_ep_r1` (:11151) + `cm_fresh1` (:3027) infrastructure, not by a
  lambda witness. **Decision:** proceed to the proof; handle the hand-off
  terminal inline (it is exactly the `cm_fresh1`/`bridge_ep_r1` case). If a
  synthetic-net witness is later wanted, construct it in a scratch preamble.
- **Wave 1 (3 parallel worktree workers):** `sc_f_not_r2wb`, `scN2_step`,
  `scN1_step`. Small, mechanical, independent.
- **Wave 2 (single worker, the crux):** `cross_jump_congr` first (isolated,
  highest risk — a failure here is the Phase-3 escalation point), then
  `cross_resolve_comm`.
- **Wave 3 (single worker):** `bridge_r2_x` (mechanical).
- **Integration (parent):** assemble toward `sc_wl_block`; relocate
  `remove_dup_links_map_perm`; scope dead-code deletion (keep
  `comb_walk`/`comb_resolve`/`comb_next`; the `cwl_comb` block stays dead).

## 6b. Progress

- **Wave 1 — DONE (2026-12-23):** `sc_f_not_r2wb`, `scN2_step`, `scN1_step`
  added to `Commutation.v` (above the KNOWN GAP comment) and compiling
  (`rocq_compile_file` check green). `sc_f_not_r2wb` is the mechanical mirror
  of `sc_f_not_r1wb` (note: the mirror drops the `eq_sym` the original needs,
  since `Nat.eqb a c = true` already yields `a = c` matching `Hdisj`).
  `scN2_step`/`scN1_step` are the `Some f` step-forms of
  `sc_far_endpoint(_sym)`.
- **Wave 2 — NEXT:** `cross_jump_congr` (highest risk, isolated) then
  `cross_resolve_comm` (the crux, statement C1, induction on the combined walk).

## 7. Scope

- **This subtask:** lemmas 1-6 (the walk-level lemma + `bridge_r2_x`).
- **Out of scope (parallel S15 subtasks):** `sc_wl_partition` (partition
  disjointness — reuses lemma 5), `bridge_r1_nc`/`bridge_r2_nc` (non-crossing
  bridges), `sc_wl_A`/`sc_wl_B` (assembly). These are mutually independent of
  the crux and can proceed in parallel worktrees.
- **Full `sc_wl_block` discharge** = this subtask + the S15 subtasks.
