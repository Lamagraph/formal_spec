# Proof Structure Analysis — S1: Walk-level cross-resolution commutation (lens: Design gaps)

## Statement

The walk-level cross-resolution commutation lemma (the #93 crux), sketched in the
subtask prompt:

```coq
(* For a crossing component: f is an r1-wire-bound port (on a/b), f' = its r1
   wire partner, and the link (f, g) in N merges the r1 wire with an r2 wire
   (g r2-wire-bound on c/d). t = r1_jump f = r1res f' (the HO r1-resolution of
   f' in N). Then: *)
resolve_wire_endpoint_ho A Ar sc_N1 c d r2 <bound> t
  = canon_rename (resolve_wire_endpoint_ho A Ar sc_N2 a b r1 <bound> f')
```

where `sc_N1 = raw_splice N a b r1` (r1-first) and `sc_N2 = raw_splice N c d r2`
(r2-first). The `<bound>` is the appropriate step budget (likely `sc_bb2` on the
LHS and `sc_bb1` on the RHS, matching the budgets used by `r2res`/`r1res`).

This lemma unblocks `bridge_r2_x` (the crossing bridge), which in turn unblocks
`sc_wl_block` (the last concrete-confluence admit).

## Landscape

### Existing infrastructure (in `src/INet/Commutation.v` unless noted)

| Name | Location | Relevance |
|------|----------|-----------|
| `comb_resolve` / `comb_walk` | :980 / :1017 | The **combined (r1 ∨ r2) resolution** in N — the order-independent identification chain. The natural abstraction for the crossing bridge. |
| `sc_wl_char` | :9115 | **Green.** The sc_N2 r1-resolution (plain) = `comb_resolve` rewired by `rw2'e`. The single-splice ↔ combined-resolution bridge (r2-absorbed side). |
| `sc_wl_char_sym` | **DELETED** (commit `f1e82b5`) | The sc_N1 r2-resolution (plain) = `comb_resolve` rewired by `rw1e`. Was proven (715 lines, commit `029ffa4`) but deleted due to defects (sloppy role-swap: `Hc1`/`Hc2` and `Hcd`/`Hap_ab` mixed up). **The main missing infrastructure.** |
| `sc_far_endpoint` / `sc_far_endpoint_sym` | :5080 / :10081 | Pointwise far-endpoint lemmas for sc_N2/sc_N1. Used by the bridges. |
| `r2_partner_resolves` | :4931 | N-resolution-only wire-partner congruence. Does **not** lift to sc_N1/sc_N2 resolutions (the #93 crux). |
| `bridge_ep` / `bridge_ep_r1` | :11033 / :11151 | `canon_rename` commutes with the rewire. Needed for the combined-terminal compatibility. |
| `r1res` / `r1_jump` / `r2res` / `r2_jump` | :3964–3986 | The HO wire resolutions and jumps. `r1_jump f = r1res f'` where `f' = wire_partner_of a b r1 f`. |
| `comb_*` web | :970–9114 (~8k lines) | Supporting lemmas for `sc_wl_char`: `comb_resolve_sim_r2`, `comb_resolve_ext`, `comb_resolve_r2chain_step`, `comb_walk_r2chain_reaches_esc`, `comb_walk_r1_tchain`, `comb_walk_wb_ports`, `filter_cover_len`, `resolve_tchain_len`, `t_chain_prefix_bound`, `comb_walk_stable_reduce`, `comb_walk_prefix_of_terminated`, etc. Marked "dead code to remove" in the plan, but **still present** (deletion deferred). |
| `t_chain` machinery | `ResolveWalk.v` | Rich set of lemmas about resolution walks: `t_step`, `t_chain`, `t_chain_terminating_resolves_ho`, `t_chain_common_terminal`, `t_step_mirror_reach`, etc. |
| `resolve_ho_split` / `resolve_plain_implies_ho` | `WireResolveProps.v` :481 / :526 | The HO/non-HO relationship: HO Some e → (plain Some e) ∨ (e is a freshened handoff target); plain Some e → HO Some e. |
| `wire_partner_of` | `Boundary.v` :181 | The other side of a wire. |
| `resolve_wire_endpoint_ho` | `WireResolve.v` :70 | The hand-off-aware wire-endpoint resolver. |

### Deleted infrastructure (commit `f1e82b5`)

The deletion of `sc_wl_char_sym` also removed these helpers (created exclusively
for it):
- `sc_bound_r1_not_r2wb`
- `comb_resolve_r1chain_step` (r1-mirror of `comb_resolve_r2chain_step`)
- `comb_walk_r1chain_reaches_esc` (r1-mirror of `comb_walk_r2chain_reaches_esc`)
- `t_chain_not_last_step_r1`
- `sc_f_not_r2wb`

**Re-proving `sc_wl_char_sym` requires re-proving these r1-mirror helpers.**

### Concrete witness

`src/LambdaCalculus/Examples.v` :86–103: the `cross_*` definitions for the term
`(\x. x x) ((\y. y) (\z. z))`. The outer redex's duplicator has its
wire-resolution go through the inner redex's boundary. Both orders give the same
net (`cross_conf : cross_o1_2 = cross_o2_2`). This is the #93 crux geometry.

## Proposed proof structure

### Design verdict (answering the lens questions)

**(a) Is the walk-level lemma the right abstraction?**

**Yes.** The file already has the right abstraction: `comb_resolve` (the combined
resolution). The walk-level cross-resolution commutation is exactly the statement
that the two single-splice resolutions (sc_N1 r2 and sc_N2 r1) both equal the
combined resolution (rewired appropriately). This is precisely what `sc_wl_char`
and `sc_wl_char_sym` state. The #93 crux is **not** that the abstraction is
missing — it's that (i) the mirror `sc_wl_char_sym` was deleted (due to defects)
and needs to be re-proven correctly, and (ii) the bridges are about the **plain**
resolution, but the crossing bridge needs the **HO** resolution (because the
materialized wire links use HO resolution).

Re-deriving `r2_partner_resolves` in a splice-relative form (over sc_N1/sc_N2
rather than N) would be a different approach, but it's **not the right one**:
`r2_partner_resolves` is about the N-resolution (both walks in N), while the
crossing bridge is about the sc_N1/sc_N2 resolutions (walks in different nets).
The combined resolution (`comb_resolve`) is the natural abstraction for the
crossing bridge, because it captures the order-independence of the identification
chain.

**(b) Is there a missing intermediate "single-splice resolution commutation"
lemma?**

**Yes.** The single-splice ↔ combined-resolution bridges (`sc_wl_char` /
`sc_wl_char_sym`) are exactly the missing intermediate lemmas. They are needed by
the crossing bridge (`bridge_r2_x`). Specifically:
- `sc_wl_char` (green, present): the sc_N2 r1-resolution (plain) =
  `comb_resolve` rewired by `rw2'e`.
- `sc_wl_char_sym` (deleted): the sc_N1 r2-resolution (plain) = `comb_resolve`
  rewired by `rw1e`.

Both need to be in **HO form** for the crossing bridge (see below).

**(c) Layering: Commutation.v (Local) or a general module?**

**Commutation.v (Local).** The walk-level lemmas are about the commutation of two
splices, which is specific to the Commutation.v setting (it involves `sc_N1`,
`sc_N2`, `canon_rename`, `rw1e`, `rw2'e`, etc.). The combined resolution
(`comb_resolve`) is about the identification chain in N, which is more general,
but it's specific to the two-rule setting (r1 and r2), so it's not general enough
to live in `WireResolveProps.v`. All the walk-level lemmas should live in
`Commutation.v` (Local), which is consistent with the existing structure.

**(d) Alternative formulations?**

The **resolved-endpoint formulation** is the right one. The crossing bridge is
about the materialized wire links, which are determined by the resolved endpoints.
The `t_chain` walks and the combined walk (`comb_walk`) are intermediate steps;
the resolved endpoints are the final result. A statement about the `t_chain`
walks rather than the resolved endpoints would be a weaker abstraction and would
require additional work to connect to the materialized wire links.

### The HO aspect (the key design gap)

The crossing bridge is about the **HO** resolution (because the materialized wire
links use HO resolution). But the bridges (`sc_wl_char` / `sc_wl_char_sym`) are
about the **plain** resolution. The HO resolution differs from the plain
resolution only at handoff terminals (a bound port whose wire partner is absent):
the plain resolution returns `None` at a handoff terminal, while the HO
resolution continues to the freshened handoff port.

Two options:
1. **Prove the HO versions of the bridges** (`sc_wl_char_ho` /
   `sc_wl_char_sym_ho`). This is the cleaner approach, but it requires defining
   an HO version of the combined resolution (`comb_resolve_ho`), which doesn't
   exist yet.
2. **Reduce the HO case to the plain case** using `resolve_ho_split`: case-split
   on whether the HO resolution terminates at a freshened port or not. If not
   freshened, use the plain bridges. If freshened, handle the handoff terminal
   separately. This avoids defining `comb_resolve_ho`, but it's more complicated.

**Recommendation:** Option 2 (reduce the HO case to the plain case). The handoff
terminals are a localized concern, and handling them separately is simpler than
defining a new HO version of the combined resolution. The `resolve_ho_split`
lemma provides the case split.

### Lemma decomposition

| # | Name | Statement (sketch) | Justification |
|---|------|--------------------|---------------|
| 1 | `sc_wl_char_sym` | `resolve_wire_endpoint A Ar sc_N1 c d r2 n p = Some t -> exists t', comb_resolve (n + sc_bb1) p = Some t' /\ t = rw1e t'` (for `p` outside `a b`) | Re-prove the deleted mirror (fixing the role-swap defects). The r1-mirror of `sc_wl_char`. |
| 2 | `comb_resolve_r1chain_step` | (r1-mirror of `comb_resolve_r2chain_step`) | Re-prove the deleted helper. Needed by `sc_wl_char_sym`. |
| 3 | `comb_walk_r1chain_reaches_esc` | (r1-mirror of `comb_walk_r2chain_reaches_esc`) | Re-prove the deleted helper. Needed by `sc_wl_char_sym`. |
| 4 | `t_chain_not_last_step_r1` | (r1-mirror of the r2 version) | Re-prove the deleted helper. Needed by `sc_wl_char_sym`. |
| 5 | `sc_f_not_r2wb` | An r1-wire-bound port is not r2-wire-bound | Re-prove the deleted helper (mirror of `sc_f_not_r1wb`). |
| 6 | `sc_bound_r1_not_r2wb` | An r1-bound port is not r2-wire-bound | Re-prove the deleted helper. |
| 7 | `cross_ho_split` | The HO crossing bridge reduces to the plain crossing bridge + handoff-terminal cases | Use `resolve_ho_split` to case-split on whether the HO resolution terminates at a freshened port. |
| 8 | `cross_terminal_compat` | For the combined terminal `e'` (neither r1-bound nor r2-bound): `rw1e e' = canon_rename (rw2'e e')` | Follows from `bridge_ep` / `bridge_ep_r1` + the fact that `e'` is not a boundary port. |
| 9 | `cross_bridge` | The walk-level cross-resolution commutation lemma (the #93 crux) | Assemble from #1, #7, #8 + the fact that `comb_resolve(t) = comb_resolve(f')`. |

### Dependency graph

```
#2, #3, #4, #5, #6 (r1-mirror helpers) ──┐
                                          ├──> #1 (sc_wl_char_sym) ──┐
#7 (cross_ho_split) ─────────────────────────────────────────────────┤
#8 (cross_terminal_compat) ─────────────────────────────────────────┴──> #9 (cross_bridge)
```

### Independence marking

- **Group A (parallel):** #2, #3, #4, #5, #6 (the r1-mirror helpers — all
  independent of each other).
- **Group B (serial, after A):** #1 (`sc_wl_char_sym` — depends on A).
- **Group C (parallel, independent of A/B):** #7 (`cross_ho_split`), #8
  (`cross_terminal_compat`).
- **Group D (serial, after B/C):** #9 (`cross_bridge` — depends on B and C).

### Strategy per lemma

- **#1 `sc_wl_char_sym`:** Induction on `n` (the step budget), mirroring
  `sc_wl_char`. The key case is the "f r1-wire-bound" case, where the r1 chain
  is absorbed by the `sc_bb1` budget. **Critical:** carefully swap the
  hypotheses (`Hc1` ↔ `Hc2`, `Hap_ab` ↔ `Hap_cd`, `Hcd` ↔ `Hab`) — the deleted
  version had these mixed up, causing the red build.
- **#2–#6 (r1-mirror helpers):** Direct mirrors of the r2 versions. Mechanical
  role-swap, but verify each hypothesis reference.
- **#7 `cross_ho_split`:** Case split on `resolve_ho_split` (HO Some e → plain
  Some e ∨ freshened handoff target). The plain case uses the plain bridges; the
  freshened case is handled by the handoff-terminal lemmas.
- **#8 `cross_terminal_compat`:** Apply `bridge_ep` / `bridge_ep_r1` to the
  combined terminal `e'`. The key fact is that `e'` is not a boundary port (by
  `comb_walk_reaches_last`), so the rewires are the identity off `a b c d`, and
  `canon_rename` fixes the id.
- **#9 `cross_bridge`:** Assemble from #1, #7, #8. The key step is showing that
  `comb_resolve(t) = comb_resolve(f')` (the combined walk from `f'` passes
  through `t` and continues from `t`).

## Risks and open questions

1. **Role-swap defects (HIGH RISK).** The deleted `sc_wl_char_sym` had the
   hypotheses mixed up (`Hc1`/`Hc2`, `Hcd`/`Hap_ab`), causing the red build.
   Re-proving it requires careful attention to the hypothesis references.
   **Mitigation:** use rocq-mcp to verify each step; do not rely on mechanical
   role-swap.

2. **HO aspect (MEDIUM RISK).** The crossing bridge is about the HO resolution,
   but the bridges are about the plain resolution. The reduction (Option 2)
   requires handling the handoff terminals separately. **Mitigation:** use
   `resolve_ho_split` to case-split; the handoff-terminal cases are localized.

3. **Budget management (MEDIUM RISK).** The step budgets (`sc_bb1`, `sc_bb2`,
   `sc_cb`) are critical for the termination of the walks. The deleted
   `sc_wl_char_sym` had complex budget arithmetic (the "CRUX" comment in the
   proof). **Mitigation:** reuse the budget lemmas from the `comb_*` web
   (`comb_resolve_ext`, `comb_walk_stable_reduce`, etc.).

4. **Combined terminal compatibility (LOW RISK).** The fact that
   `rw1e(e') = canon_rename(rw2'e(e'))` for the combined terminal `e'` follows
   from `bridge_ep` / `bridge_ep_r1`, but it requires showing that `e'` is not a
   boundary port. **Mitigation:** use `comb_walk_reaches_last` to show that `e'`
   is neither r1-bound nor r2-bound.

5. **Dead code removal (LOW RISK).** The `comb_*` web (~8k lines) is marked
   "dead code to remove" in the plan, but it's still present. Re-proving
   `sc_wl_char_sym` will make it live again. **Mitigation:** defer the dead code
   removal until after the crossing bridge is proven.

## Recommendation

**Top-3 recommended next steps:**

1. **Re-prove `sc_wl_char_sym` (and its r1-mirror helpers #2–#6).** This is the
   main missing infrastructure. Use rocq-mcp to verify each step; carefully swap
   the hypotheses (`Hc1` ↔ `Hc2`, `Hap_ab` ↔ `Hap_cd`, `Hcd` ↔ `Hab`). The
   deleted version (commit `029ffa4`) is a good starting point, but it has
   defects that need to be fixed.

2. **Prove the HO reduction lemma (#7 `cross_ho_split`).** Use `resolve_ho_split`
   to case-split on whether the HO resolution terminates at a freshened port.
   The plain case uses the plain bridges; the freshened case is handled by the
   handoff-terminal lemmas. This avoids defining a new HO version of the
   combined resolution.

3. **Prove the combined terminal compatibility lemma (#8 `cross_terminal_compat`)
   and assemble the crossing bridge (#9).** Apply `bridge_ep` / `bridge_ep_r1`
   to the combined terminal; show that `comb_resolve(t) = comb_resolve(f')`;
   assemble the crossing bridge from #1, #7, #8.

**Design summary:** The walk-level lemma is the right abstraction. The file
already has the right infrastructure (`comb_resolve`, `sc_wl_char`, the `comb_*`
web); the gap is that the mirror (`sc_wl_char_sym`) was deleted (due to defects)
and the HO aspect is not handled. Re-proving the mirror (correctly) + handling
the HO aspect + proving the combined terminal compatibility will unblock the
crossing bridge and, in turn, `sc_wl_block`.
