# Detailed plan — #97: Indexed replicator system (binary-tree binder encoding, Δ-Nets §3)

Scope: new parallel modules in `src/LambdaCalculus/` — `IndexedAgents.v`,
`IndexedAgents.v`, `IndexedEncode.v`, `IndexedDecode.v`,
`IndexedSimRed.v`, `IndexedUnreachability.v`. The existing
(a,d,e) system (`Agents.v`, `Encode.v`, `Decode.v`) and its S1–S3 proofs are
left intact; build stays green after every subtask. No `Admitted`/`Admit`/`Abort`.

Reference: arXiv:2505.20314 (Δ-Nets), §2–§3. Decisions confirmed with the user
(2026-12-28): balanced split; remaining-context; prove the equal-level
unreachability invariant (rule uses full-tag equality regardless, so the
invariant is non-load-bearing for correctness).

## Locked design

- Agent: `Inductive idx_agent := IA | IE | ID (l d1 d2 : Z)`,
  `idx_arity (ID _ _ _) = 2` (arity preserved). `IA` = fan (Abs/App), `IE` = eraser.
  Level is `Z`, not `nat`: replica level `l_h + d_lo` can be negative for
  arbitrary tags (analysts 2/4, `Compute`-verified); non-negativity is a
  reachable-net invariant (S6), not a type. Encode produces `Z.of_nat` levels.
- Levels: outermost term 0; `App` argument level = `App` level + 1, function
  same; `Abs` body same level. Replicator level = abstraction level + 1.
- `occ_levels t n lvl : list nat` — occurrence levels of de Bruijn index `n`
  in `t`, traversal order (function before argument). Leaf delta =
  `occurrence_level − (abstraction_level + 1)` as `Z`; internal tree delta `0`.
- Binary tree at binders only: balanced split of the occurrence list
  (first `length/2` elements left); no `D`s at `App`.
  `n = 0` → `IE`; `n = 1` → direct wire `(a,2)`; `n ≥ 2` → tree.
- `encode_aux t ctx k lvl` with `ctx : list (list port_ref)` (per binder, its
  occurrence ports in order) and `EncResult` gaining `enc_ctx` (remaining
  context). `Ref` consumes the head of its entry; `App` encodes function then
  argument with the remaining context.
- Rules: `rule_ia_ia` (annihilate, aux 1–1 / 2–2, as today), `rule_ie_ie`,
  `rule_ie_ia` (2 `IE`, clone of current `rule_e_a`), `rule_ia_id (ID l d1 d2)` (2 exact `ID l d1 d2` + 2 `IA`, same internal
  grid as current `rule_a_d`), `rule_ie_id (ID l d1 d2)` (2 `IE`),
  `rule_id_id` (sextuple dispatcher on scalar `Z` args; lexicographic tag
  order as canonical lower/higher):
  - equal full tags → annihilate, aux 1–1 / 2–2;
  - distinct → replicate. Canonical order = lexicographic tag order
    `(l, d1, d2)` (for `l ≠ l'` this is the lower/higher order of the paper;
    for `l = l'` with different deltas the tie-break is arbitrary — that case
    is proved unreachable, see S6). RHS (lower-first coordinates):
    ids 0,1 = replicas of higher with levels `l_h + d1_lo`, `l_h + d2_lo`
    (deltas = higher's), ids 2,3 = exact copies of lower; internal links
    `(0,1)-(2,1)`, `(0,2)-(3,1)`, `(1,1)-(2,2)`, `(1,2)-(3,2)`; boundary
    hand-offs: lower aux 1,2 → `(0,0)`, `(1,0)`; higher aux 1,2 → `(2,0)`, `(3,0)`.
    The internal grid and hand-off pattern follow the paper's §2
    travel-through description; the statement-audit analyst must check it
    against PDF Figure 4.
- `decode`: `classify` matches `ID _ _ _` (transparent via `(d,0)`), as today.

### S1 proof decisions (from Phase 1 analysts, 2026-12-28)

- Generic per-shape lemmas, not per-family clones: `grid_rhs`/`grid_conn`
  (4 arity-2 agents), `pair0_rhs`/`pair0_conn` (2 arity-0 agents),
  `wire_conn` (empty RHS, arity 2+2), `nil_conn` (empty RHS, arity 0+0).
  One `wf_*`/`cv_*`/`hs_*` lemma per shape, instantiated by `reflexivity`.
- `idx_tag_lt` (bool lexicographic on `(Z × Z × Z)`, via `Z.ltb`/`Z.eqb`)
  + trichotomy + antisymmetry; `rule_id_id` sextuple dispatcher; `idx_rules`
  is a 9-case match returning the same rule for both argument orders.
  Distinct case: only `l_lo ≤ l_hi` holds (lexicographic, not strict level
  inequality) — no lemma may assume `l_lo < l_hi`.
- Export for S5/S6: `idx_rules_id_id_spec` and `rule_id_id_distinct_rhs_agents`.
- No `Z.to_nat` clamping anywhere; replica level is plain `Z.add`.

## Subtasks

### S1: Indexed agent system (`IndexedAgents.v`) [done] (d1f3a6e)

**Code:** New file `src/LambdaCalculus/IndexedAgents.v` (imports only
`LamaGraph.INet.Net`, `LamaGraph.INet.Agent`, Stdlib): `idx_agent`,
`idx_arity`, rule constructors `rule_ia_ia`, `rule_ie_ie`,
`rule_ia_id`, `rule_ie_id`, `rule_id_id` (with the lexicographic canonical
order and the equal/distinct cases), `idx_rules`, `idx_system`, plus
`idx_system_valid` / `idx_system_half_sym` proofs.
**Tests:** `idx_system` builds (i.e. all validity and half-symmetry proofs
close); no `Admitted`.
**Docs:** Module header stating the indexed-replicator design, the
level/delta meaning, and the binary-arity note; roqcdoc on `rule_id_id`
(distinct vs. equal case).

**Spec:**
- `idx_agent := IA | IE | ID (l : nat) (d1 d2 : Z)`; `idx_arity IA = 2`,
  `idx_arity IE = 0`, `idx_arity (ID _ _ _) = 2`.
- `idx_rules` is a total, symmetric table: `idx_rules α β = idx_rules β α`
  for all pairs. For `ID`–`ID` pairs the returned rule is defined from the
  lexicographically smaller tag as "lower" (see Locked design), returned
  identically for both argument orders; `ru_lhs` is the `(lower, higher)` pair.
- Prove `well_formed` and `conn_valid` for every rule family, for arbitrary
  `l, d1, d2, l', d1', d2'` (the RHS are fixed-shape fragments; only the
  agent tags in the RHS vary). Prove `conn_half_sym` for the symmetric-LHS
  cases (`IA–IA`, `IE–IE`, equal-`ID` annihilation); distinct `ID–ID` rules
  have `fst ≠ snd` LHS, hence vacuous.
- No dependence on `Agents.v`/`Encode.v` (new parallel system).

#### Proof Plan (synthesized from analysis-1..4)

- Final statement: `idx_system : System idx_agent` (closed, no axioms), with
  `ID (l d1 d2 : Z)`, `idx_arity` 2/2/0, `rule_ie_ia` included (9/9 pairs).
- Lemma decomposition (ordered):
  1. `idx_tag_lt` + `idx_tag_lt_true_iff`, `idx_tag_trichotomy`,
     `idx_tag_lt_antisym` / `idx_tag_lt_not_eq` (tag order, `Z`-only).
  2. Shape definitions: `grid_rhs`/`grid_conn`, `pair0_rhs`/`pair0_conn`,
     `wire_conn`; rule definitions (`rule_ia_ia`, `rule_ie_ie`,
     `rule_ie_ia`, `rule_ia_id`, `rule_ie_id`, `rule_id_id_ann`,
     `rule_id_id_rep`, sextuple dispatcher `rule_id_id`, `idx_rules`).
  3. `wf_empty`, `wf_pair0`, `wf_grid4` (generic; `wf_grid4` pilot first).
  4. `cv_wire`, `cv_nil`, `cv_pair0`, `cv_grid4` (generic).
  5. `hs_wire`, `hs_nil`.
  6. `rule_id_id_sym`, `rule_id_id_lhs`, `rule_id_id_half_sym`,
     `idx_rules_id_id_spec`, `rule_id_id_distinct_rhs_agents`.
  7. Assembly: `idx_rules_sym`, `idx_system_valid`, `idx_system_half_sym`,
     `idx_system`.
- Dependency graph: (1) → (2) → (3)/(4)/(5) independent per shape →
  (6) → (7). No induction anywhere; only `destruct` on constructors and
  boolean comparisons; `wf_*` via `constructor` + `repeat (try match …)`
  + `lia` (pilot `wf_grid4` first, then clone confidence); `cv_*` via
  `repeat split` + `Permutation_refl` / `perm_skip`/`perm_swap`.
- Independent groups: (3) and (4) are mutually independent once (1)+(2)
  are frozen — but all live in one file, so S1 is proved by a single
  worktree worker (no parallel workers; assignments would collide).
- Rejected alternatives: `nat` level with `Z.to_nat` clamp (silently
  changes the rule; analysts 2/4); per-family `wf_*`/`cv_*` clones
  (generic per-shape lemmas cover all families); `ID` as `idx_agent`
  pair dispatcher (sextuple dispatcher keeps `destruct` reduction clean).

### S2: Binary-tree binder encoding (`IndexedEncode.v`) [done] (0eef71c)

**Code:** New file `src/LambdaCalculus/IndexedEncode.v` (imports
`IndexedAgents`, `Huet.Terms`, `INet.Net`, Stdlib): local duplicates
`idx_use_count` / `idx_in_range` (do NOT import `Encode.v` — its
`EncResult`/`encode_aux`/`join`/`add_agent`/`add_link` are
`lam_agent`-specific), `occ_levels`, `split_half`, `TreeRes` /
`build_tree_aux` (fuelled) / `build_tree`, `EncResult` (with
`enc_ctx`), `encode_aux`, `encode`, plus the consumption invariant.
**Tests:** `Compute` probes: `encode (Abs (App (Ref 0) (Ref 0)))` is a
single `ID` with correct level/deltas; `encode (Abs (App (App (Ref 0)
(Ref 0)) (Ref 0)))` is a balanced tree (3 leaves, root splits 1/2 per
`length/2`); `encode` of a term with a 4-occurrence binder splits 2/2.
Proofs: `occ_levels_length`; `split_half` properties; `build_tree`
ports count / `NoDup` / id-range / root; `encode_aux` consumption
invariant; top-level remaining context `nil` for closed well-scoped
terms.
**Docs:** Header: §3 encoding, level/delta definitions, balanced-tree
convention, remaining-context invariant, fuelled-tree note.

**Spec:**
- `occ_levels t n lvl`: `Ref i` → `[lvl]` iff `i = n`; `Abs body` →
  `occ_levels body (S n) lvl` (index shifts; level does not);
  `App f a` → `occ_levels f n lvl ++ occ_levels a n (S lvl)`.
- `split_half l = (firstn (length l / 2) l, skipn (length l / 2) l)`,
  both non-empty when `length l ≥ 2`, lengths differ by ≤ 1, both
  strictly shorter when `length l ≥ 2`.
- `TreeRes := LeafRes (o : nat) | NodeRes (net : Net idx_agent)
  (root : port_ref) (ports : list port_ref) (k : nat)`.
  `build_tree_aux fuel occs start lvl`: `fuel = 0` or `occs = nil` →
  degenerate (worker freezes a total default, e.g. `LeafRes 0` for
  `fuel = 0`, `LeafRes 0` / empty handling for `nil` — never called
  with `length occs ≥ 1` and `fuel ≥ length occs` except via
  `build_tree`); `length occs = 1` → `LeafRes` of the sole occurrence;
  else split, allocate node id `start` first, build left from
  `S start`, right from left's `k`; node level `Z.of_nat (lvl + 1)`;
  child delta = `Z.of_nat o − Z.of_nat (lvl + 1)` if child is
  `LeafRes o`, else `0`; node ports = child ports (or
  `(start,1)`/`(start,2)` for leaf children), in order; root
  `(start, 0)`.
- `encode_aux (Abs body)`: `n = length (occ_levels body 0 lvl)`;
  `n = 0` → body with entry `nil :: ctx`, then `IA` at `k` and `IE` at
  `enc_k rb`, links `(k,1)`←body out, `(k,2)`←`(IE,0)`, out `(k,0)`;
  `n = 1` → body with entry `[(k,2)] :: ctx`, `IA` at `k`, out
  `(k,0)`; `n ≥ 2` → tree `build_tree (occ_levels body 0 lvl) (S k)
  lvl`, body entry = tree leaf ports starting at tree `k`, `IA` at
  `k`, links `(k,1)`←body out, `(k,2)`←tree root, out `(k,0)`. In all
  cases `enc_ctx = tl (enc_ctx rb)`.
- `encode_aux (App f a)`: function at `lvl` with `ctx`, argument at
  `S lvl` with the function's remaining context; `IA` links
  `(id,0)`←func out, `(id,2)`←arg out, output `(id,1)`.
  `encode_aux (Ref n)`: head of entry `n`, consume it.
- `encode t := enc_net (encode_aux t nil 0 0)`.
- Consumption: with `nth_entry ctx i := nth i ctx nil`,
  `nth_entry (enc_ctx (encode_aux t ctx k lvl)) i =
  skipn (idx_use_count t i) (nth_entry ctx i)` for all `i` (unconditional;
  `skipn` is total), and `length (enc_ctx …) = length ctx`.

#### Proof Plan (synthesized from analysis-1..4)

- Final statements: `occ_levels_length`, `split_half_lengths`,
  `split_half_nonempty`, `split_half_lt`, `build_tree_ports_length`,
  `build_tree_nodup_ports`, `build_tree_id_range`,
  `idx_encode_aux_consume`, `idx_encode_aux_ctx_length`,
  `idx_encode_ctx_nil` (closed-term corollary).
- Lemma decomposition (ordered): (1) `idx_use_count`/`idx_in_range`
  duplicates + `occ_levels`/`occ_levels_length`/`occ_levels_levels_ge`;
  (2) `split_half` lemmas via `Nat.div_mod_eq` + `Nat.mod_upper_bound`
  + `length_firstn`/`length_skipn` (never `lia` on bare `/`);
  (3) `build_tree_aux` spec by induction on `fuel` (not on the list:
  halves are `firstn`/`skipn` results, not structural subterms),
  statement quantified over `occs`, `start`, `lvl` with
  `1 ≤ length occs ≤ fuel`;
  (4) context helpers (`drop_head_at`, `nth_entry`/`skipn` facts);
  (5) `idx_encode_aux_consume` by induction on `t`, generalizing
  `ctx`/`k`/`lvl`, no hypotheses; `App` via `skipn_skipn` +
  `use_count` additivity; `Abs` via `tl` shift + `S i` index;
  (6) `ctx_adequate` (`≥` form: `use_count t i ≤ length (nth_entry
  ctx i)`) and the argument-adequacy derivation for `App`.
- Dependency graph: (1) → (2) → (3); (1) → (4) → (5) → (6); (3) → (5)
  only through the `n ≥ 2` Abs case's `enc_ctx = tl …` shape.
- Independent groups: (1), (2), (4) are mutually independent — but all
  live in one file, so S2 is proved by a single worktree worker.
- Rejected alternatives: importing `Encode.v` for `use_count` (lam_agent
  coupling, name collisions); structural recursion on the list for
  `build_tree` (guard checker rejects `firstn`/`skipn` halves — fuel
  required); `=` adequacy (breaks on the `n = 0` dummy entry and on
  `App` composition); `LeafRes` unit (parent cannot recover the leaf
  delta occurrence).

### S3: Well-formedness bundle (`IndexedEncode.v` continued) [done] (d4483dc)

**Code:** Continue `src/LambdaCalculus/IndexedEncode.v` (same file, so
no new module): generic `idx_rel_wf` (parameterised by agent type and
arity — `Encode.v`'s `rel_wf` is `lam_agent`-specific and must not be
imported), `idx_net_ok` record, `idx_encode_ok` record,
`idx_encode_aux_ok` theorem, `idx_encode_wf_closed` corollary.
**Tests:** `idx_encode_wf_closed` for closed well-scoped terms;
`Print Assumptions` stdlib-only; no `Admitted`.
**Docs:** Header section explaining the bundle (input `ctx` dangling
ends vs. remaining `rem` free ports), why generic, and what S4/S5
consume.

**Spec:**
- `idx_rel_wf (N : Net A) (Ar : A -> nat) (ctx rem : list (list port_ref))`:
  relative well-formedness tolerating dangling ends in `ctx` and free
  ports in `rem` (NoDup ids, link arity bounds, port injectivity,
  canonical link order).
- `idx_encode_aux_ok`: for `in_range t (length ctx)`, adequate `ctx`,
  fresh ids (`k` above all ids in `ctx` ports) and distinct `ctx`
  ports, `encode_aux t ctx k lvl` yields an `idx_net_ok` net with
  output free, remaining context as per S2 consumption, and next
  counter above all allocated ids. `idx_encode_wf_closed`: closed
  well-scoped `t` → `well_formed idx_agent idx_arity (encode t)`.
- Build-tree nets satisfy `idx_rel_wf` relative to their leaf ports.

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- **Phase 0 (prerequisite, parent-authorized):** wrap every link site
  in `mk_link` — all 8 `idx_add_link` arguments in `encode_aux` and
  the pair in `tree_res_link`. `idx_encode_wf_closed` is *false* for
  the current raw-pair encoding (verified by `Compute` in analysts
  1/2/3); S2's proofs are link-blind, so the wrap is churn-free.
  Verify `dune build` stays green after Phase 0 alone.
- Final statements: `idx_rel_wf` (generic over `A`, `Ar`; single flat
  `ctx : list port_ref`), `idx_net_ok` (11 fields as in analysis-2:
  `nok_rel`, `nok_npu`, `nok_ids`, `nok_kle`, `nok_ctxport`,
  `nok_ctxport'`, `nok_out_valid`, `nok_rem_free`, `nok_rem_fresh`,
  `nok_rem_nodup`, `nok_out_notin_rem`), `idx_encode_ok` (a
  `Definition` with hypotheses as arguments; bundles
  `idx_encode_aux_consume` + `idx_encode_aux_ctx_length`),
  `idx_encode_aux_ok`, `idx_encode_wf_closed`. Freshness is strict
  (`fst pr < k`); distinctness is `NoDup (flat_ctx ctx)`; `rem` is
  NOT a dangling-allowance argument of `idx_rel_wf`.
- Lemma decomposition: (1) context helpers (`flat_ctx`/`concat`
  membership, `NoDup`/`fresh` preservation under `idx_drop_head`,
  freshness/`NoDup`/adequacy propagation for `App` argument and
  `Abs` pushed entries — `nil`, `[(k,2)]`, tree ports);
  (2) generic net layer: `add_agent_g`/`add_link_g`/`join_g` twins
  with reflexivity equations, `has_agent`/`agent_label` lookups,
  `idx_rel_wf_ports_puamo`, preservation `idx_add_agent_rel_wf`,
  `idx_add_link_rel_wf`, `idx_join_rel_wf` (disjoint-use +
  dangling-transfer disjunction), lifted to `idx_net_ok`;
  (3) encoding facts: `idx_enc_out_valid` (needs `Hrange` +
  `Hadequate` — `Ref` head non-empty), shape lemmas
  (`idx_enc_out_Abs`/`_App`, link-membership lemmas via
  `mk_link_ends`), `build_tree_aux_rel_wf` by fuel induction
  (parallel to `build_tree_aux_spec`, plus child-link membership,
  leaf/root/port freeness);
  (4) `idx_encode_aux_ok` by induction on `t`, generalizing
  `ctx`/`k`/`lvl`, reverting all four hypotheses; corollary
  `idx_encode_wf_closed` via `idx_rel_wf` with empty `ctx`.
- Dependency graph: Phase 0 → (1)/(2)/(3) independent groups →
  (4). `idx_enc_out_valid` needs (2)'s lookup lemmas only; tree
  bundle needs (2) preservation or direct `constructor`.
- Single worktree worker (one file, append + Phase 0 edit).
- Rejected alternatives: proving `well_formed` without `mk_link`
  (false as stated); two-list `idx_rel_wf` (flat `ctx` matches
  `Encode.v:220` and keeps `rel_wf` transferable); `Record`
  `idx_encode_ok` (hypotheses-as-arguments `Definition` mirrors
  `Encode.v:351` and reverts cleanly in the induction).

### S4: Indexed decode and round-trip (`IndexedDecode.v`) [done] (9a6eb31)

**Code:** New file `src/LambdaCalculus/IndexedDecode.v`: `classify` /
`decode_port_fuel` / `decode_port` / `decode` for `idx_agent` (same
shapes as `Decode.v`, `ID _ _ _` transparent via `(d,0)`), and the
round-trip theorem `decode (encode t) = t` for closed well-scoped `t`
(`idx_in_range t 0`).
**Tests:** The round-trip theorem; `Compute` probes `decode (encode M) = M`
for `M` with 0/1/2/4-occurrence binders and nested binders. Mandatory
probe: `M := App (Abs (App (App (Ref 0) (Abs (Ref 0))) (Ref 0)))`
`(Abs (App (Ref 0) (Ref 0)))` — i.e. `\x. (x (\z. z) x) (\y. y y)` in
lambda notation (the `l_norm` term whose unique reachable NF decoded
to `Ref 0` under the old system in #67 S4; it must round-trip under
the indexed system).
**Docs:** Header: decode is recursive descent over canonical (encoded) nets
only; no claim for arbitrary reachable nets (canonicalisation is out of scope).

**Spec:**
- Fuel = `length (nt_links N)` as in `Decode.v`; `Ref 0` fallback on
  `None` / non-singleton interface (unreachable on encoded nets).
- Prove the round-trip by induction on the encoding invariant from S2/S3
  (consumption + tree transparency: decoding through an `ID` follows `(d,0)`
  to the sub-tree/binder, leaf ports read as `Ref` with the correct de
  Bruijn index after the remaining-context consumption lemmas).

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- Decode definitions: clone the agent-agnostic plumbing from
  `Decode.v` (`link_partner_rec`/`link_partner`, `index_of`,
  `decode_port_fuel_compute`, `decode_port_fuel_stable`) and
  re-instantiate `classify`/`decode_port_fuel`/`decode_port`/`decode`
  with `IA`/`ID`: `(a,0)` IA → `PC_Abs`, `(a,1)` IA → `PC_App`,
  `(d,1)`/`(d,2)` ID → `PC_ID` following `link_partner N (d,0)`,
  else `None`. `decode` fuel = `length (nt_links N)`, `Ref 0` fallback.
  S3 exported only `idx_enc_out_valid` — no shape/link-membership
  lemmas; derive them locally (`cbn` + `mk_link_ends`).
- Main lemma (ambient form — a body-only `decode_port_fuel_some` is
  *false* for the indexed encoding, verified by counterexample):
  `idx_decode_aux` as in analysis-2: `idx_extends N (enc_net
  (encode_aux t ctx k lvl))` (agent/link inclusion; partner-stability
  via `well_formed N` + `wf_ports`), `length dctx = length ctx`,
  `NoDup dctx`, every `p ∈ nth_entry ctx i` collapses to
  `nth_port dctx i` within `c` steps via `dup_chain_len`, the four
  `idx_encode_aux_ok` hypotheses, and
  `length (nt_links (enc_net …)) + c <= f` →
  `decode_port_fuel f N (enc_out …) dctx = Some t`.
  `dup_chain_len N p q l`: `l = 0` and `p = q`, or `p = (d,1)|(d,2)`
  with `agent_label N d = Some (ID _ _ _)` and
  `link_partner N (d,0) = Some q'` and `dup_chain_len N q' q l'`,
  `l = S l'`.
- Tree transparency: `idx_build_tree_decode` by fuel induction on
  `build_tree_aux` (children `LeafRes` via one `PC_ID` hop at
  `(start,1)`/`(start,2)`; `NodeRes` children via IH; fuel
  `Nat.pred (length occs)` hops); step-0 lemma
  `idx_tree_main_linked` (every non-root `ID` agent `d` in a tree net
  has `link_partner net (d,0) = Some (parent,1)` or `Some (parent,2)`,
  `~ port_used net root`) — append-only patch to `IndexedEncode.v`
  or proved locally from `build_tree_aux_wf`; prefer the patch for
  S5/S6 reuse.
- Interface group: `idx_encode_aux_free_char` (induction on `t`;
  *not* derivable from `idx_net_ok` alone) →
  `idx_encode_interface_singleton` → `idx_roundtrip`.
- Dependency graph: G0 plumbing → G1 `idx_extends` → G3 tree →
  G5 `idx_decode_aux` → interface → `idx_roundtrip`; G4
  (`idx_encode_aux_free_char`) independent of G3.
- Single worktree worker (new `IndexedDecode.v` + optional append-only
  `IndexedEncode.v` patch). Mandatory probe: `Compute (decode
  (encode M) = M)` for the `l_norm` term in Tests.
- Rejected alternatives: body-only `decode_port_fuel_some` (false);
  parameterising `Decode.v` over the agent type (clone the
  agent-agnostic parts instead); special leaf handling (leaf ports
  climb via `(d,1)/(d,2)` → `PC_ID` → `(d,0)` like any ID port).

### S5: Step simulation for the indexed system (single `rule_ia_ia`) [done] (81fc4d9)

**Code:** New file `src/LambdaCalculus/IndexedSimRed.v`: the one-step
decode simulation for a β-redex — `encode (App (Abs M) N)` steps by the
single `rule_ia_ia` splice to a net decoding to `subst N M`
(substitution, argument-first; **not** `App M N` and not net-equal to
`encode (subst N M)` — one shared copy of `N`, stale `ID` tags, which
`decode` ignores). **Tests:** `beta_sim_decode_idx` (sigT form);
`Compute` probes on `(λx. x x) (λy. y y)` first step and `n = 0/1/2/3`
occurrence cases.
**Docs:** Header stating the single-`rule_ia_ia` restriction (no `ID`/`IE`
rules fired) and why (mirrors #67 S3); note that the spliced net's tags
are stale and it is not a valid fresh encoding.

**Spec:**
- Reuse the ambient-context formulation of #67 S3 where possible; do not
  re-prove the splice mechanics from scratch — adapt `BetaSplice.v` /
  `SimRedDecode.v` lemmas to `idx_agent` (they are parameterized by the
  agent type only through `Agents.v` definitions; if adaptation is not
  mechanical, prove the single-splice lemma directly in the new file).

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- Corrected final statement: `beta_sim_decode_idx : forall M N,
  idx_in_range M 1 -> idx_in_range N 0 ->
  { N' : Net idx_agent & step idx_agent idx_system
      (encode (App (Abs M) N)) N' /\ decode N' = subst N M }`.
  The #67 files `BetaSplice.v`/`SimRedDecode.v`/`SimRedContext.v` do
  not exist on this branch; `SimRed.v` is `lam_agent`-specific.
  Prove the splice directly from the generic `INet` layer
  (`step_intro` + `net_iso_reflexive` on `raw_splice`).
- Single-source splice: `idx_beta_splice M N ctx k lvl := raw_splice
  idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) ctx k lvl))
  <argument agent id> k rule_ia_ia` (pair id written once). Entry
  port: `idx_splice_entry M ctx k lvl arg_out` = `arg_out` if
  `M = Ref 0` (the body output `(k,2)` is removed by the splice),
  else `enc_out (encode_aux M ctx k lvl)`.
- Ambient core `idx_splice_subst_decode_aux` (analysis-2): decode
  through the splice with the four `idx_encode_aux_ok` hypotheses,
  `Hdfresh`/`HnotID` analogues, `dup_chain_len` hypotheses into the
  splice net, and `length (nt_links (idx_beta_splice …)) + c <= f`.
  Core induction: `idx_decode_subst` on `M` (analysis-3 G4) with
  `depth`, `pref`/`dctx0`, `binder_rewire b arg_out` (rewrites a
  `(b,2)` output to `arg_out`), chain hypotheses split
  `i < depth` / `i = depth` / `i > depth`, and an `Harg` hypothesis
  decoding `arg_out` under any prefix of length `depth` to
  `lift_rec N 0 depth`. G3: argument-decode-under-prefix lemma
  (induction on `N`, prefix length `m`).
- Interface lemma `idx_beta_splice_interface` (singleton interface =
  `idx_splice_entry … :: nil`) — `decode` falls back to `Ref 0`
  without it. Assembly: top-level instance of the ambient core at
  `ctx = nil, k = lvl = 0, dctx = nil, c = 0`.
- Dependency graph: G0 shape/step + G1 wire/partner computation →
  {G2 chain preservation, G3 argument-under-prefix} → G4
  `idx_decode_subst` → interface + assembly. Decode is level-blind,
  so no level renormalisation; the `n = 0/1/≥2` occurrence split is
  confined to discharging the core's `dup_chain`/`Hpar` hypotheses.
- Single worktree worker (new file only).
- Rejected alternatives: claiming net/`net_iso` equality with
  `encode (subst N M)` (false — shared `N`, stale tags);
  reusing `idx_decode_aux` directly (its ambient statement is about
  `encode_aux` fragments, not spliced nets); dropping `HM`/`HN`
  (needed for `well_formed` in `step_intro`).

### S6: Unreachability invariant (`IndexedUnreachability.v`) [deferred] (S6a done: 7a17475; Tier 1+2: 3b33dcb; Tier 3: ade512b; idx_good''' : 17714a0; follow-up #102)

**Code:** New file `src/LambdaCalculus/IndexedUnreachability.v`: the
no-bad-`ID–ID`-active-pair invariant (equal-level active `ID–ID` pairs
have equal full tags; reachable `ID` levels are non-negative) for nets
reachable from `encode M`, via a strengthened port-level invariant if
needed, consuming S1's `idx_rules_id_id_spec` /
`rule_id_id_distinct_rhs_agents`.
**Tests:** The invariant theorem by induction on `step_star`; `Compute`
counterexample hunt first (statement audit): search small reachable nets
for a same-level, different-delta active `ID–ID` pair.
**Docs:** Header explaining why the invariant justifies level-only equality
in practice and why `rule_id_id` nevertheless checks full tags.

**Spec:**
- If the port-level strengthening is intractable, follow the Blocked
  protocol (Design Notes + report); S1–S5 stand regardless. Do not weaken
  `rule_id_id`.

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- Final statement: `idx_reachable_good : forall M N, step_star
  idx_agent idx_system (encode M) N -> idx_good N`, where
  `idx_good N := idx_agent_bounds N /\ idx_active_ok N /\
  idx_exposed_ok N`:
  - `idx_agent_bounds`: every `ID l d1 d2` in `N` satisfies
    `(1 <= l)%Z /\ (-1 <= d1)%Z /\ (-1 <= d2)%Z` (the inductive
    form; `(0 <= l)` alone is not inductive — a level-0 tag with
    delta `-1` as `hi` produces replica level `-1`). Public
    corollary: reachable `ID` levels are `>= 0`.
  - `idx_active_ok`: active `ID`–`ID` pair with `l = l'` has
    `d1 = d1' /\ d2 = d2'` (full-tag equality).
  - `idx_exposed_ok`: one-step lookahead for exposed `ID` agents at
    aux ports of redex agents (lo/hi aux links in the distinct
    `ID–ID` case, `IA–ID` case) — the part that makes the pairwise
    clause inductive. Its exact form is the main risk (analysis-2/3:
    the naive aux-main equation is refuted by a valid trace).
- Order of work (pilot-first): (1) `Compute` counterexample hunt +
  `rule_id_id` grid pilot; (2) base case `idx_good_encode`
  (no `idx_in_range` needed — unconditional via
  `occ_levels_levels_ge` + a new tag-shape induction over
  `build_tree_aux`, since `build_tree_aux_spec` is label-blind);
  (3) `idx_agent_bounds` preservation over all six rule families
  (the tractable S6a part — via `idx_rules_id_id_spec` /
  `rule_id_id_distinct_rhs_agents` and the lex-order level gap);
  (4) `idx_exposed_ok` preservation (S6b, hard). `net_iso` transfer
  of `idx_good` must be proved before any step case (step's
  `net_iso` premise). Splice bookkeeping via a new
  `raw_splice_agent_id_cases` classification (SpliceProps gives
  only forward preservation).
- Dependency graph: G0 splice classification + `net_iso` transfer →
  G1 base case → G3 bounds preservation → G4 exposed preservation →
  `idx_good_step` → `idx_reachable_good` (induction on `step_star`).
- Single worktree worker. If `idx_exposed_ok` is non-inductive or
  the preservation proof stalls (3 cycles, same failure pattern),
  stop and report Blocked with the exact stuck Goal + trace
  evidence; do not weaken `rule_id_id` or drop the active-pair
  clause. S6a results (bounds + base) still land as a checkpoint.
- Rejected alternatives: bare pairwise invariant (not inductive —
  fresh `ID` port-0s wire to far ends of redex aux links);
  `(0 <= l)` / `(0 <= l + d_i)` bounds (not inductive, analyst
  counterexamples); `idx_in_range` hypothesis on the base case
  (unnecessary — bounds hold for every `encode` output).

### S6b retry (global analysis, 2026-12-28)

Global analysis (global-1..4) verdict: frozen `idx_good` is not
inductive (statement gap — a concrete well-formed `idx_good` net
fires to a bad active pair via a wire step; no reachable example in
BFS depth 8). Retry with `idx_good' = idx_good /\ idx_auxaux_ok /\
idx_auxaux_wire_ok` (Tier 1: active-pair aux–aux clause, lower-agent
aux port only; Tier 2: wire-entry companion forbidding dangerous
aux–aux-linked `ID` pairs simultaneously main-exposed to the two
wired aux ports of a common active annihilation pair). Tier 2's own
inductiveness is the open core; if it stalls (3 cycles), Blocked
protocol again. User decision: attempt Tier 1 + Tier 2.

### S6b Tier 3 attempt (2026-12-28)

Tier 1 + Tier 2 refuted by `probe97_C` (3b33dcb): Tier 2 requires an
aux–aux link between far endpoints; `probe97_C` far endpoints are
only exposed by the fired pair. Tier 3 = plain wire-exposure clause:
for an active annihilation pair (`IA–IA`, plus the equal-tag
`ID–ID` variant), far endpoints `x`, `y` (ID, lex-distinct) wired
via `(x,0)–(a,i)` and `(y,0)–(b,i)` satisfy
`l' + d_i(x) = l -> d1 = d1' /\ d2 = d2'` (no aux–aux link
required). User decision: attempt Tier 3. If the chain-of-IA case
appears, Blocked protocol (do not invent Tier 4).

### S6b approach round (2026-12-28)

Tier 3 pinned shape refuted by `probe97_D` (ade512b): the shifted
equation `l' + d_i = l` is vacuous there; wire materializes original
levels. Four focused approaches: provenance (A) and shadow (B) and
levelled simulation (C) not viable as standalone devices;
counterexample synthesis (D) found the unshifted clause
`idx_auxaux_wire_exposure_eq` (`l = l' -> d1 = d1' /\ d2 = d2'` for
exposed far ends of an active `IA–IA` pair, lex premises dropped) —
semantically forced by `wire_conn`, BFS-validated (926 nets, 0 bad
pairs). User decision: attempt `idx_good'''` = `idx_good'` + eq
clause + `idx_auxaux_wire_exposure_id`. If this blocks, defer S6b
and finish #97 with S6a.

## Design Notes (discovered during implementation)

- S4 (9a6eb31): the pinned ambient `idx_decode_aux` statement is false
  without two extra hypotheses — `Hdfresh` (`fst r < k` for
  `r ∈ dctx`) and `HnotID` (no `dctx` port sits on an `ID` agent in
  `N`): an extra `ID` agent in an arbitrary ambient net can intercept
  a `dup_chain` and change the decoded `Ref`. Both are trivial at the
  top-level call (`dctx = nil`); S5 must carry them in any ambient
  generalisation. `idx_tree_main_linked` was proved locally in
  `IndexedDecode.v` (not patched into `IndexedEncode.v`).

- S5 (81fc4d9): `beta_sim_decode_idx` depends on
  `Classical_Prop.classic` (stdlib), inherited via the generic
  `raw_splice_wf` in the `INet` layer — the same dependency the old
  `SimRed.v` theorems carry. Not introduced by #97; de-classicising
  `raw_splice_wf` is a separate `INet` concern. S1–S4 remain closed
  under the global context. The statement uses `prod`, not `/\`
  (`step` is a `Type` inductive).

- S6 (7a17475, BLOCKED on S6b): S6a proved — `idx_good_encode` base
  case, `net_iso` transfer of `idx_good`, `idx_agent_bounds_raw_splice`
  (bounds preservation), `raw_splice_link_cases` (pilot hunt: 8 terms,
  0–10 steps, no bad pair). `idx_active_ok`/`idx_exposed_ok`
  preservation stalls on the both-fresh aux–aux subcase of rewired
  links: a pre-existing aux–aux link between the fired pair rewiring
  to fresh RHS main ports on each side can join a `hi`-replica
  `(hi_l + lo_d1, hi_d1, hi_d2)` with a `lo`-copy `(lo_l, lo_d1,
  lo_d2)` at equal level (`hi_l + lo_d1 = lo_l`, e.g. `lo_d1 = -1`,
  `hi_l = lo_l + 1`) with different deltas — no frozen `idx_good`
  clause rules this out (`idx_exposed_ok` covers aux links to
  `(e, 0)`, not aux–aux links; a plain "aux–aux only between IA"
  invariant is false after a distinct firing, whose `grid_rhs`
  internal links are aux–aux ID–ID). Needs an aux–aux tag-relation
  invariant. `rule_id_id` is NOT weakened; the invariant is
  non-load-bearing.

- S6b retry (3b33dcb, BLOCKED again): Tier 1 + Tier 2 definitions,
  `idx_good'_encode` base case, `idx_good'_net_iso` transfer, and
  formalized probes land — but `idx_good'_step` is refuted:
  `probe97_C` (IA/IA active pair, aux ports wired to `ID 6 0 0` and
  `ID 6 1 0`, no aux–aux link) satisfies `idx_good'`, yet its
  `rule_ia_ia` wire step materializes a bad active `ID–ID` pair
  (equal level 6, deltas 0 vs 1). Tier 2 requires an aux–aux link
  between the far endpoints; the `probe97_C` far endpoints are only
  exposed by the fired pair. Next candidate: a plain wire-exposure
  clause constraining wired far endpoints against the fired pair
  (chain-of-IA issue flagged in analysis). Invariant still
  non-load-bearing.

- S6b deferred to #102 (17714a0): `idx_good'''` unshifted eq clause
  (`l = l' -> deltas equal` for exposed far ends) — `net_iso` transfer
  and `probe97_C`/`probe97_D` refutation proofs land, but the encode
  base case (`idx_good'''_encode`) is blocked on a structural lemma
  needing freshness/id-disjointness, and preservation was not
  attempted. Four approach analyses (approach-1..4) rule out
  provenance/shadow/simulation as standalone devices.

### User guidance (verbatim, 2026-12-28)

- "Use binary tree as in 3."
- "1. Balanced split. 2. remaining-context. 3. prove unreachability invariant."
- "Do not forget to add \x.(x (\z.z) x) (\y. y y) as a test for round-trip."
