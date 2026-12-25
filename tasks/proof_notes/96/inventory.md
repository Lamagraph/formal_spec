# #96 S1 — Whole-`INet` inventory and findings register

Method: comment-stripped reference scans over `src/INet/*.v`
(1095 top-level declarations), `Require`-graph audit, tactic-pattern
counts, statement-skeleton clustering, `Print Assumptions` via
rocq-mcp (instantiating `ListMath` on a dummy `NetParam`).
No `.v` files changed by S1.

## Verified healthy

- **Dependency graph**: acyclic, downward-only, `INet` never imports
  `Arch`. Layers: L0 `NetSig`, `Net` → L1 `NetIso`, `Freshen`,
  `Agent` → L2 `Boundary`, `Rewire`, `WireResolve` → L3 `RawSplice`,
  `SpliceLookup`, `RewireValid`, `WireResolveProps`, `WireSeparation`,
  `RewireInj`, `HalfSwap`, `ResolveWalk` → L4 `Splice`, `SpliceWf`,
  `SpliceProps`, `Shift`, `Step` → L5 `Commutation*` (5), `Rewrite`
  → L6 `MakeMath`, `ListNet`. `Splice.v` is an intentional
  re-export facade (exports 0 names of its own).
- **Axioms**: `CommutationAssemble.step_commuting` → only
  `Classical_Prop.classic`. `ListMath` `confluence`/`nf_unique` →
  only `FunctionalExtensionality.functional_extensionality_dep`,
  `Description.constructive_definite_description`,
  `Classical_Prop.classic`. No `Admitted`/`Axiom` outside `NetSig`.
- **Tactic patterns are already uniform**: `destruct (Nat.eqb …)
  eqn:` (329×), `destruct (Nat.leb …) eqn:` (124×), `lia` (377×),
  `in_app_iff` (37×). No `Ltac`/`Hint` infrastructure exists in
  `INet` at all.

## F1 — Dead `Local` declarations (50): REMOVE

Never referenced anywhere, not even inside their own section
(verified: reference count = 1, the declaration header only).
Removal is safe by construction (no name occurrence anywhere else).

- `CommutationAssemble.v` (13): `bridge_ep_r1`, `cwl_comb`,
  `scN2_step`, `comb_walk_r2_tchain`, `comb_resolve_r1res_stop_or_fresh`,
  `bridge_r2_x_noho`, `bridge_r1_x_noho`, `bridge_r2_nc`, `bridge_r1_nc`,
  `sc_wl_A`, `sc_wl_B_nc`, `cross_resolve_comm_noho_match`,
  `cross_resolve_comm_ho` (superseded by `sc_crux`; its proof is
  long — removal is the point).
- `CommutationLink.v` (15): `Lk`, `wl1s`, `wl2s`, `map_rw2_fl1`,
  `map_rw1'_fl2`, `filter_fl1_mm_cd`, `filter_fl2_mm_ab`,
  `filter_fl1_wb2`, `filter_fl2_wb1`, `filter_map_rw1`,
  `filter_map_rw2'`, `filter_map_rw1_wb2`, `filter_map_rw2'_wb1`,
  `map_cm_fl1`, `map_cm_fl2p`. (The `*_fl*` ones are dead duplicates
  of the live `*_cfl*` families — see F4.)
- `CommutationResolve.v` (18): `app_cons_local`, `sc_walk_reaches_last`,
  `sc_step_rev`, `sc_walk_is_walks`, `sc_partner`, `sc_walk_last_is_f`,
  `r2_jump_Some_char`, `r1_jump_Some_char`, `comb_walk_stable`,
  `in_app_singleton`, `nodup_no_double_head`, `nodup_cons_contra`,
  `fp_in_tail`, `r2wb_nodup_len_bound`, `r1wb_nodup_len_bound`,
  `sc2_r1_walk_len`, `r2seg_terminating`, `comb_walk_short_terminates`.
- `Rewrite.v` (4): `HwfX`, `ni_map_eq_ma`, `ni_map_eq_mb`,
  `H_ep_opt_pair`.

## F2 — Exported but unreferenced (32): REMOVE (default), keep only with documented API rationale

No consumer in `src/INet`, `src/Arch`, or `src/LambdaCalculus`.
`MakeMath.diamond`/`nf_unique` are **KEEP** (deliverables, consumed
through `Include` by `ListMath`).

- `Agent.v`: `conn_valid_has_bound`, `sys_valid_lhs`
- `Boundary.v`: `is_handoff_conn`
- `HalfSwap.v`: `half_swap_involution`, `wire_positions_none_sigma`
- `Net.v`: `max_agent_id_notin`, `interface_sorted`
- `NetIso.v`: `net_iso_pres_interface`
- `ResolveWalk.v`: `t_chain_cons_decomp`, `w_closed_impossible`,
  `t_chain_last_of_not_in`, `mirror_other_ends_equal`,
  `t_chain_on_resolves`, `t_chain_terminating_resolves`
- `SpliceLookup.v`: `rewire_at_bound_wire`
- `SpliceProps.v`: `step_preserves_pair`, `raw_splice_pres_agent`
- `Step.v`: `step_pres_wf_source`, `step_star_step_iso`,
  `is_strongly_normalizable`, `is_normalizable_of_nf`,
  `atmost1_to_star_iso`, `star_to_star_iso`, `iso_to_star_iso`,
  `star_from_nf_is_refl`
- `WireResolveProps.v`: `wire_far_endpoints`,
  `resolve_wire_endpoint_Some_not_bound`, `rev_chain_from`, `dist_to`
- `WireSeparation.v`: `far_end_determines_pos`

Borderline: `Step.is_strongly_normalizable` (a definition, likely
intended API). Remove unless the fix wave finds a doc contract
promising it; record the decision either way.

## F3 — Unused `Require Import`s: REMOVE (verify by build)

Confirmed by word-boundary grep (only comment mentions remain):

- `Freshen.v` → `NetIso`
- `RewireInj.v` → `RawSplice`; `WireResolveProps.v` → `RawSplice`
- All five `Commutation*.v` → `SpliceProps`, `Step`
  (no `SpliceProps` lemma or bare `step` used)
- `CommutationResolve.v` → `Shift` (no `shift`/`comm_map` in code)

False positives, **keep**: `Splice.v`'s imports (facade re-exports);
`SpliceProps` → `SpliceWf`, `Step` → `SpliceProps`,
`Rewrite` → `SpliceProps` (re-export of `raw_splice_wf`, used);
`NetIso` in `Commutation*.v` (needed for the `net_iso` record —
first scan missed `Record` declarations); `MakeMath` → `NetSig`,
`ListNet` → `MakeMath` (module/functor usage).

## F4 — Duplication: mostly resolved by F1

Statement-skeleton clusters (≥3) are all the r1/r2-symmetric
`map_*`/`filter_*` families in `CommutationLink`/`CommutationAssemble`
(`canon_cfl1`/`canon_cfl2p`, `map_crw2_cfl1`/`map_crw1'_cfl2`,
`filter_cfl1_mm_cd`/`filter_cfl2_mm_ab`, `filter_cfl1_wb2`/
`filter_cfl2_wb1`) — symmetric duals over two rules. Their dead
`fl` twins go with F1. Generalizing the live pairs would need a
symmetric-rule abstraction (swap r1↔r2, a↔c, b↔d); **defer** —
record as a design note, do not force. `ListNet`'s `step_intro` /
`net_iso_pres_fires` / `splice_iso_compat` skeleton cluster is a
shared premise-shape, not a duplicate proof — leave.

## F5 — Tactic-infrastructure candidate: `Nat.eqb` case tactic

214 of 329 `destruct (Nat.eqb …) eqn:` sites immediately convert
with `Nat.eqb_eq`/`Nat.eqb_neq` in the next two lines. A shared
`Ltac` (e.g. `eqb_cases x a H` / `destruct_eqb`) would discharge
that boilerplate. **S6 decision point**: introduce
`src/INet/INetTactics.v` only if the tactic is verified
mechanically (`rocq_start`/`rocq_step_multi`) and used to replace
≥1 real proofs. `proj1 (proj2 …)` chains (220×) are plain
conjunction destructuring — no tactic worth adding.

## F6 — Doc fix

`Splice.v` header lists `[Commutation]` as a consumer; after #95
the consumers are `CommutationAgent`/`CommutationLink`/
`CommutationCrux`/`CommutationResolve`/`CommutationAssemble`
(all via `Splice`). Fix in S5.
