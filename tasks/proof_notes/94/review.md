# Review — task #94 (feature/94-confluence, HEAD 7d0d9e7)

Scope reviewed: `git diff 3201af9..HEAD`
(`src/INet/{Rewrite,Commutation,ListNet,MakeMath,NetSig}.v`,
`tasks/detailed_plan.md`, `tasks/proof_notes/94/S2/`).
Method: `git grep` / occurrence counts for every new name, targeted
statement reads, `rocq_health` + `rocq_query Search` (file mode,
`src/INet/Commutation.v`) and `rocq_assumptions` audits. No files were
edited and no proofs were written; `dune build` green was taken as
given (not re-run, per the proving skill).

Verdict: **no blocking findings.** All S1–S4 deliverables are present
and checked; the only remaining admit is the sanctioned dead
`sc_wl_char`. The findings below are all minor clean-ups for the
parent to fix.

## 1. Correctness / traceability — no blocking findings

- S1: `Rewrite.v:2061` `resolve_ho_Some_cases` (plain/fresh dichotomy,
  via `resolve_Some_has_agent` + `resolve_Some_le_M` / `resolve_ho_split`);
  `resolve_ho_Some_has_agent` deleted (no occurrences left);
  `wire_block_iso` (`Rewrite.v:2489`) ends `Qed` with the `Himg_inj`
  endpoint-injectivity helper. `rocq_assumptions`: `wire_block_iso`
  and `raw_splice_iso_compat` depend only on
  `Stdlib.Logic.Classical_Prop.classic`.
- S2: `Commutation.v:18204` `cross_resolve_comm_ho` matches the plan's
  final (reversed, explicit-jump) statement exactly; converse pair
  `scN1_res_of_comb_ho` (`:17044`) / `scN2_res_of_comb_ho` (`:14594`)
  plus `_strong` forms, `comb_terminal_not_abcd` (`:16552`),
  `comb_commonality_r1_jump_rev` (`:14034`), and the strengthened
  `comb_resolve_exists_of_scN1_resolve` are all present.
- S3: `bridge_r1_x` (`:18684`), `bridge_r2_x_preimage` (`:18936`),
  `scN1_scN2_terminal_comm_map` (`:18281`),
  `scN2_res_comb_ho_strong` (`:17329`), `sc_wl_A_ho` (`:20216`),
  `sc_wl_B_nc_ho` (`:20288`), `sc_wl_X_ho` (`:20361`),
  `wl1p_partition` (`:22274`) / `wl2p_partition` (`:22514`),
  `wl2p_x` (`:17942`); `sc_wl_block` (`:22532`) is `Qed`, assembled
  from `sc_wl_A_ho` + `sc_wl_B_nc_ho` + `sc_wl_X_ho` + partitions.
  The `KNOWN GAP` comment above `sc_wl_block` is removed.
  `rocq_assumptions` on `sc_wl_block`, `cross_resolve_comm_ho` and
  `Commutation.step_commuting`: only `classic`, no `admitted` /
  `untrusted` — confirming `sc_wl_char` is not a dependency.
- S4: all five `ListNet` axioms replaced by `Lemma`s
  (`is_active_pair_has_agents` `:601`, `net_iso_pres_active_pair`
  `:614`, `net_iso_pres_fires` `:626`, `splice_iso_compat` `:649`,
  plus the pre-existing `step_commuting` `:177` now backing the new
  `NetSig.step_commuting` axiom, `NetSig.v:372`); `MakeMath`'s derived
  `step_commuting` is deleted and both call sites use
  `M.step_commuting` (`MakeMath.v:416, 545`).
- Admit audit: `git grep -n -E "Admitted|Axiom"` over the four
  implementation files shows only `Commutation.v:10151` (`sc_wl_char`,
  sanctioned). `Axiom` occurrences are confined to `NetSig.v`
  (interface parameters). No `Admit`/`Abort` anywhere in the diff;
  `git diff --check` is clean.
- Minor: `tasks/detailed_plan.md:109` still says "`cross_resolve_comm`
  is `Qed`" (the lemma is `cross_resolve_comm_ho`), and
  `tasks/detailed_plan.md:339` cites S4's worker commit `cedd256`
  rather than the cherry-picked `1607978` on the branch. Plan-text
  drift only. `Closes #94` is on plan commit `809e637`, not on the
  S4 worker commit as the plan's Spec section intended — harmless,
  the keyword is on the branch.

## 2. Statements — no findings

Spot-checked against the plan's final forms:

- `NetSig.v:253` `net_iso_pres_fires` and `:262` `splice_iso_compat`:
  `Hwf : well_formed N1` added after `Hiso`, matching the ListNet
  lifts and the `MakeMath.v:116, 122` call sites (the only caller).
  The `Hwf` is genuinely required: `net_iso_label` needs it
  (`NetIso.v:541-544`) and `raw_splice_iso_compat` is stated under
  the section's `HwfY`. Argument order differs from the source
  lemmas but the lifts adapt (`ListNet.v:658`).
- `NetSig.v:372` `step_commuting`: identical hypotheses/conclusion
  to `ListNet.v:177` and to `Commutation.step_commuting`.
- `bridge_r2_x_preimage`, `bridge_r1_x`, `scN2_res_comb_ho_strong`,
  `sc_wl_A_ho`, `sc_wl_B_nc_ho`, `sc_wl_X_ho`, `wl1p_partition`,
  `wl2p_partition`: statements match the plan (no `Hnoho`, no
  `HabM1`; `_ho` versions drop `Hnoho` from the `_noho` statements
  with identical conclusions). `sc_wl_X_ho` uses the broader
  `canon_rename_inj_on_wl2p` via the `NoDup_*` lemmas rather than the
  plan's aspirational `canon_rename_inj_on_wl2p_x` — no weakening.

## 3. Duplication — one minor finding

- **Minor — `Commutation.v:20420` `list_last_decomp` duplicates
  Stdlib.** `rocq_query Search (_ ++ _ :: nil)` returns Stdlib's
  `exists_last` (`l <> nil -> {l' & {a | l = l' ++ a :: nil}}`) and
  `app_removelast_last` (`l <> nil -> l = removelast l ++ last l d :: nil`),
  which subsume this 10-line induction. Replaceable by destructing
  `exists_last`.
- Sampled with `Search` and found **no** pre-existing same-shaped
  lemma for `comb_next_inj` (no `comb_next` injectivity in the
  base), `comb_walk_suffix_compat`, `canon_rename_inj_on_wl2p`,
  `crw1'_inj_on_wl2`, `is_crossing_r1_conn_eq_of_wire_link_scN2`,
  `scN2_res_comb_ho_strong`, `bridge_r1_x`, `bridge_r2_x_preimage`,
  or `orb_eq_of_disj_iff` (only `orb_comm`/`orb_assoc` hit).
  `canon_rename_inj_on_wl2p` / `crw1'_inj_on_wl2` / `crw2_inj_on_wl1`
  are parallel mirrors over different nets (`sc_N1` vs `N`) and
  endpoint maps, sharing the `rw*_inj_on_N_ports` helpers — not a
  duplication worth consolidating.

## 4. Dead code — minor findings

Occurrence counts (definition + every other mention) over the 127
new `Commutation.v` items: all but the items below have at least one
real caller. Worker J/K helpers (`comb_next_inj`,
`comb_walk_suffix_compat`, `jump_transfer(_r1)`,
`comb_terminal_pair_has_*_unique`, `walk_partner_prefix_far*`,
`is_crossing_*_eq_of_wire_link_*`, partitions) are all used.

- **Minor — `Commutation.v:18917`
  `bridge_r2_x_of_one_crossing_ho`** (worker E): zero callers; a
  thin corollary of `bridge_r2_x_of_one_crossing_ho_crossing`
  (`:18737`), which is what `bridge_r2_x_preimage` and
  `bridge_r2_x_of_one_crossing_ho`'s only use-site pattern call.
- **Minor — `Commutation.v:18332`
  `bridge_r1_x_of_one_crossing_ho`**: zero callers; superseded by
  `bridge_r1_x_of_one_crossing_ho_crossing` (`:18476`), which
  re-proves the same conclusion plus crossing instead of using it
  (only mention is the `_crossing` lemma's comment).
- **Minor — `Commutation.v:14594` `scN2_res_of_comb_ho` and
  `:17044` `scN1_res_of_comb_ho`**: non-strong versions with zero
  callers (only mentioned in the `_strong` comments); every caller
  uses the `_strong` forms.
- **Minor — `Commutation.v:20579` `walk_has_r2_jump`**: definition
  never used; `crossing_ep_iff_walk_r2` (`:20582`) inlines the
  same existential.
- Note (not a finding): `cross_resolve_comm_ho` (`:18204`) also has
  no callers, but it is S2's named deliverable, mirroring the
  pre-existing unused `cross_resolve_comm_noho`. Keep deliberately
  if it is the intended crux statement; otherwise remove.

## 5. Layering — no findings

No `Require Import` / `Import` changes in the diff at all
(`git diff 3201af9..HEAD -- src/ | grep -E '^[-+].*(Require|Import)'`
is empty). `INet` still imports no `Arch` module.

## 6. Style — no blocking findings

Naming (`_ho`, `_strong`, `_crossing`, `_r1`/`_r2` mirrors) follows
the surrounding conventions; no commented-out proof blocks in the
diff. (Missing comments on some new items are filed under Docs,
item 7, because the file's base rate is already ~30% uncommented.)

## 7. Docs — minor findings

- **Minor — stale pre-existing banners.** The `KNOWN GAP` comment
  itself was removed, but `Commutation.v:11531-11588` still opens
  "[PROOF PLAN for [sc_wl_block] — the live gap of #59 S4.]" with a
  superseded-plan body, and the cluster banner at
  `Commutation.v:10153-10156` still says "[sc_wl_block], admitted
  until S15". Both are factually wrong now that `sc_wl_block` is
  `Qed`. Pre-existing text, but the diff is the occasion to fix it.
- **Minor — 31 new items have no preceding comment**, e.g.
  `comb_next_inj` (`:20453`), `comb_walk_suffix_compat` (`:20471`),
  `canon_rename_inj_on_wl2p` (`:19216`),
  `crossing_ep_iff_walk_r2` (`:20582`), `comb_terminal_not_abcd`
  (`:16552`), the `NoDup_*` group (`:20173-20203`),
  `jump_transfer` (`:20940`), `list_last_decomp` (`:20420`).
  Headline S2/S3 lemmas (`cross_resolve_comm_ho`,
  `bridge_r1_x`, `sc_wl_*_ho`) do have comments. Consistent with
  the file's existing rate (136/445 uncommented at base), so this
  is a polish item, not a convention break.
- S4 source-naming is in place: `NetSig.v:253-261, 368-371` and
  `ListNet.v:626-648` name `net_iso_label` /
  `raw_splice_iso_compat` / `Commutation.step_commuting`. One gap:
  the group comment at `ListNet.v:611-613` does not name
  `NetIso.net_iso_pres_active_pair` specifically (the proof at
  `:620` uses it unqualified).
- Scope: `tasks/proof_notes/94/S3/` (8 analyst/global reports) is
  untracked while the S2 reports were committed. Commit or discard
  them explicitly before merge.
