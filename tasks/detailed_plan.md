# Detailed plan — #97: Indexed replicator system (binary-tree binder encoding, Δ-Nets §3)

Scope: new parallel modules in `src/LambdaCalculus/` — `IndexedAgents.v`,
`IndexedEncode.v`, `IndexedDecode.v`, `IndexedUnreachability.v`. The existing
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
  reachable-net invariant (S2/S5), not a type. Encode produces `Z.of_nat` levels.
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
    is proved unreachable, see S5). RHS (lower-first coordinates):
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
- Export for S4/S5: `idx_rules_id_id_spec` and `rule_id_id_distinct_rhs_agents`.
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

### S2: Binary-tree binder encoding (`IndexedEncode.v`)

**Code:** New file `src/LambdaCalculus/IndexedEncode.v` (imports
`IndexedAgents`, `Huet.Terms`, `INet.Net`): `occ_levels`, `split_half`,
`TreeRes` / `build_tree`, `EncResult` (with `enc_ctx`), `encode_aux`,
`encode`. Delete-nothing: `prepare_Ds_rec` is not reused.
**Tests:** `Compute` probes: `encode (Abs (App (Ref 0) (Ref 0)))` is a single
`ID` with correct level/deltas; `encode (Abs (App (App (Ref 0) (Ref 0)) (Ref 0)))`
is a balanced tree (3 leaves, root splits 1/2 or 2/1 per `length/2`);
`encode` of a term with a 4-occurrence binder splits 2/2. Proofs:
`length (occ_levels t n lvl) = use_count t n`; `build_tree` ports count /
`NoDup` / id-range; `encode_aux` consumption invariant (entry lengths drop
by exactly the occurrence counts of the encoded subterm; top-level remaining
context is `nil` for closed well-scoped terms).
**Docs:** Header: §3 encoding, level/delta definitions, balanced-tree
convention, remaining-context invariant.

**Spec:**
- `occ_levels` as in Locked design; `split_half l = (first (length l / 2) l,
  rest)`, both non-empty when `length l ≥ 2`, lengths differ by ≤ 1.
- `build_tree` as in the plan discussion: `LeafRes` (no agent) vs.
  `NodeRes net root ports k`; node id allocated first, left child then right;
  leaf delta = `occurrence_level − (lvl+1)`, internal delta `0`; all nodes
  level `lvl+1`.
- `encode_aux (Abs body)`: `n = length (occ_levels body 0 lvl)`;
  `n = 0` → `IE` as today; `n = 1` → body with entry `[(k,2)]`;
  `n ≥ 2` → tree ids `S k .. S k + (n−1) − 1`, body ids from `S k + (n−1)`,
  entry = tree leaf ports; link `(k,1)` to body output, `(k,2)` to tree root.
- `encode_aux (App f a)`: function at `lvl`, argument at `S lvl` with
  remaining context; `IA` agent links `(id,0)`←func out, `(id,2)`←arg out,
  output `(id,1)`. `encode_aux (Ref n)`: head of entry `n`, consume it.
- `encode t := enc_net (encode_aux t nil 0 0)`.

### S3: Indexed decode and round-trip (`IndexedDecode.v`)

**Code:** New file `src/LambdaCalculus/IndexedDecode.v`: `classify` /
`decode_port_fuel` / `decode_port` / `decode` for `idx_agent` (same shapes
as `Decode.v`, `ID _ _ _` transparent via `(d,0)`), and the round-trip theorem
`decode (encode t) = t` for closed well-scoped `t` (`in_range t 0`).
**Tests:** The round-trip theorem; `Compute` probes `decode (encode M) = M`
for `M` with 0/1/2/4-occurrence binders and nested binders.
**Docs:** Header: decode is recursive descent over canonical (encoded) nets
only; no claim for arbitrary reachable nets (canonicalisation is out of scope).

**Spec:**
- Fuel = `length (nt_links N)` as in `Decode.v`; `Ref 0` fallback on
  `None` / non-singleton interface (unreachable on encoded nets).
- Prove the round-trip by induction on the encoding invariant from S2
  (consumption + tree transparency: decoding through an `ID` follows `(d,0)`
  to the sub-tree/binder, leaf ports read as `Ref` with the correct de
  Bruijn index after the remaining-context consumption lemmas).

### S4: Step simulation for the indexed system (single `rule_ia_ia`)

**Code:** New file `src/LambdaCalculus/IndexedSimRed.v`: the one-step
decode simulation for a β-redex — `encode (App (Abs M) N)` steps by the
single `rule_ia_ia` splice to a net decoding to `App M N` (substitution),
generalising the S2/S3 `beta_sim_decode` pattern of #67 to the indexed
system. **Tests:** `beta_sim_decode_idx` (sigT / ambient form as in #67 S3 if
needed); `Compute` probe on `(λx. x x) (λy. y y)` first step.
**Docs:** Header stating the single-`rule_ia_ia` restriction (no `ID`/`IE`
rules fired) and why (mirrors #67 S3).

**Spec:**
- Reuse the ambient-context formulation of #67 S3 where possible; do not
  re-prove the splice mechanics from scratch — adapt `BetaSplice.v` /
  `SimRedDecode.v` lemmas to `idx_agent` (they are parameterized by the
  agent type only through `Agents.v` definitions; if adaptation is not
  mechanical, prove the single-splice lemma directly in the new file).

### S5: Unreachability invariant (`IndexedUnreachability.v`)

**Code:** New file `src/LambdaCalculus/IndexedUnreachability.v`: the
no-bad-`D–D`-active-pair invariant (see Locked design) for nets reachable
from `encode M`, via a strengthened port-level invariant if needed.
**Tests:** The invariant theorem by induction on `step_star`; `Compute`
counterexample hunt first (statement audit): search small reachable nets
for a same-level, different-delta active `ID–ID` pair.
**Docs:** Header explaining why the invariant justifies level-only equality
in practice and why `rule_id_id` nevertheless checks full tags.

**Spec:**
- If the port-level strengthening is intractable, follow the Blocked
  protocol (Design Notes + report); S1–S4 stand regardless. Do not weaken
  `rule_id_id`.

## Design Notes (discovered during implementation)

### User guidance (verbatim, 2026-12-28)

- "Use binary tree as in 3."
- "1. Balanced split. 2. remaining-context. 3. prove unreachability invariant."
