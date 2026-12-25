# Proof Structure Analysis — B.2b: confluence (lens: Structure)

## Statement
Exact Rocq signature to be proved (module `MakeMath (M : NetSig)`):

```coq
Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
    (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
  { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
```

where (local to `MakeMath.v`):
```coq
Inductive step_star : M.Net -> M.Net -> Type :=
| step_star_refl : forall N, step_star N N
| step_star_cons : forall N N' P, M.step N N' -> step_star N' P -> step_star N P.
Definition step_star_iso (N1 N2 : M.Net) : Type :=
  { P : M.Net & step_star N1 P * M.net_iso P N2 }.
```

Unpacked: *if `N1` and `N2` are each reachable from `N` by a finite step
sequence up to renaming (`net_iso`), then `N1` and `N2` have a common reduct up
to renaming.* This is the Church–Rosser property of the quotient relation
`step_star_iso` (= `step_star` modulo `net_iso`).

## Landscape
Relevant existing lemmas/definitions/invariants (all in `src/INet/MakeMath.v`
unless noted; `M.*` = `NetSig` axioms in `src/INet/NetSig.v`):

- `diamond` (MakeMath, **Qed**) — the one-step diamond:
  `M.step N N1 -> M.step N N2 -> { P & step_star_iso N1 P * step_star_iso N2 P }`.
  Identical conclusion to `confluence`; the base case. Its case-split machinery
  (`M.step_decomp`, `M.pair_case_exists`, `M.fires_deterministic`,
  `M.step_commuting`, `M.splice_pres_fires`, `M.step_intro`,
  `M.step_iso_compat_l`, `M.orientation_symmetric_swap`) is the reusable core.
- `step_star_pres_wf`, `star_iso_source`, `step_star_iso_compat_source`,
  `step_star_trans`, `step_star_iso_trans` (MakeMath, Qed) — the
  reachability / iso-compatibility helpers (transitivity, source-iso transfer,
  wf propagation).
- `nf_no_step`, `nf_reachable_is_self` (MakeMath, Qed) — normal-form properties
  (consumed by `nf_unique`, not directly by `confluence`).
- `pair_disjoint_full`, `active_pairs_trichotomy` (MakeMath, Qed) — the
  same/swapped/disjoint case split behind `diamond`.
- `M.step_commuting`, `M.splice_pres_pair`, `M.step_preserves_pair`,
  `M.splice_pres_fires` (NetSig axioms) — the commutation / preservation
  principles (disjoint pairs commute; reducing one pair preserves every disjoint
  pair).
- `M.step_decomp`, `M.step_intro`, `M.fires_deterministic`,
  `M.fires_swapped_symmetric`, `M.orientation_symmetric_swap` (NetSig axioms) —
  step decomposition/introduction, rule determinism, swapped-orientation bridge.
- `M.net_iso_{refl,sym,trans,pres_wf}`, `M.pair_disjoint`,
  `M.is_active_pair_sym`, `M.pair_case_exists` (NetSig axioms) — iso
  equivalence, pair disjointness, the Type-sorted trichotomy witness.
- Concrete embedding lemmas (`src/INet/Step.v`): `atmost1_to_star_iso`
  (step → star_iso), `star_to_star_iso` (star → star_iso), `iso_to_star_iso`
  (iso → star_iso) — the bridges between the concrete and interface notions.
- Huet reference (`src/LambdaCalculus/Huet/Confluence.v`) — the parallel-moves /
  standardization argument (parallel reduction, strip lemmas, `parallel_moves`
  lemma) — the SN-free confluence template already in the codebase.

## Proposed proof structure

### The circularity (confirmed, with exact IH shapes)

**Candidate (a): direct double induction on the two `step_star` derivations.**
After destructuring the two `step_star_iso` sigs (`H1` gives `P1`,
`step_star N P1`, `net_iso P1 N1`; `H2` gives `P2`, `step_star N P2`,
`net_iso P2 N2`), the core is:
```coq
Lemma star_confluence (N P1 P2 : M.Net) (Hwf : M.well_formed N)
    (H1 : step_star N P1) (H2 : step_star N P2) :
  { P : M.Net & step_star_iso P1 P * step_star_iso P2 P }.
```
Double induction on `H1`, `H2`. In the `cons`/`cons` case
(`H1 = cons N N1' P1 Hstep1 Hss1`, `H2 = cons N N2' P2 Hstep2 Hss2`, with
`Hss1 : step_star N1' P1`, `Hss2 : step_star N2' P2`), the induction hypothesis
is `star_confluence N1' P1 P2'` for `P2'` reachable from `N1'` (i.e. it needs a
premise `step_star N1' P2'`). But the available tail is `Hss2 : step_star N2' P2`
— source `N2'`, **not** `N1'`. To feed the IH I would need `step_star N1' P2`,
which requires reconciling `N1'` and `N2'` — itself a confluence instance.
**CIRCULAR.** (The `refl`/`cons` and `cons`/`refl` cases are the peak case and
fail identically: the IH needs `step_star N P2` but only `step_star N'' P2` is
available.)

**Candidate (b): peak lemma + confluence.**
```coq
Lemma step_star_peak (N N' P : M.Net) (Hwf : M.well_formed N)
    (Hstep : M.step N N') (Hss : step_star N P) :
  { R : M.Net & step_star_iso N' R * step_star_iso P R }.
```
Induction on `Hss`. Base (`Hss = refl`, `P = N`): trivial, take `R = N'`
(`step_star_iso N' N'` by refl; `step_star_iso N N'` by the step). Cons
(`Hss = cons N N'' P Hstep2 Hss2`, `Hstep2 : M.step N N''`,
`Hss2 : step_star N'' P`): the IH from `induction Hss` would be
`step_star_peak N N' P Hstep Hss2` — but its last argument must be
`step_star N P`, whereas `Hss2 : step_star N'' P`. **The IH is ill-typed.** The
only way to obtain `step_star N P` is `step_star_cons N N'' P Hstep2 Hss2 = Hss`
— the *original* derivation. So the IH is on a same-sized derivation.
**CIRCULAR.** This is exactly the parent's finding, now pinned to the type.

**Root cause (both candidates):** the inductive step always produces two
derivations from a *common source* (the intermediate net `N1'`/`N2'`/`N''`)
that must be reconciled — and reconciliation *is* the confluence instance being
proved. No re-statement of the IH over the same two `step_star` derivations
escapes this, because the diamond hands back a `step_star_iso` (a common
*reduct*), not a direct step from the intermediate net to the other branch.

### Breaking the circularity: which of (i)–(iv) works

**(i) A different induction measure over the same two derivations — FAILS.**
- *Sum of lengths* `n1 + n2` (well-founded on `nat`): it works for the
  peak→confluence direction (the peak cons case invokes confluence on
  `k2 + (n-1) ≤ n < n+1`, strictly smaller). But the confluence `cons`/`cons`
  case routes both tails through the diamond's common reduct `u`
  (`step_star_iso N1' u`, `step_star_iso N2' u`, each of length `≤ 1`), then
  needs a *glue* `star_confluence u R1 R2` where `R1`/`R2` are the common
  reducts of `(u,P1)`/`(u,P2)`. In a non-terminating system the distance
  `u ->* R1` is **unbounded**, so the glue's measure is unbounded and does not
  decrease. The sum measure cannot control the glue.
- *Lexicographic* `(n1,n2)`: the second recursive call
  `star_confluence N2' P2 u` has measure `(n2-1, k2)`, which is **not** `<
  (n1,n2)` lexicographically whenever `n2-1 ≥ n1`. Fails.

**(ii) Mutual induction (peak + confluence together) — PARTIAL, still blocked.**
With the sum measure, the peak cons case invokes confluence on a strictly
smaller instance (good). But the confluence `cons`/`cons` case, if it invokes
the peak lemma, receives a common reduct `R` whose distance from the
intermediate net is unbounded, so the follow-up confluence call
`star_confluence N1' P1 R` has unbounded measure. The mutual induction removes
the *typing* circularity but not the *measure* circularity.

**(iii) Parallel-moves / standardization — WORKS (recommended).**
Introduce a *parallel move* `N ⇓ P` (simultaneous firing of a set of
pairwise-disjoint active pairs) and measure by the **number of pairs fired**
(the parallel-move weight). The weight strictly decreases under the merge:
merging two parallel moves fires the *union* of their pair-sets, and because
every two active pairs in a well-formed net are same-or-disjoint
(`active_pairs_trichotomy`) with deterministic rules (`M.fires_deterministic`)
and commuting disjoint splices (`M.step_commuting`), the union is a valid
parallel move and is a common reduct of both. The induction is on the weight of
the parallel moves, **not** on the length of the `step_star` derivations, so the
unbounded-glue problem never arises. This is the SN-free Church–Rosser argument
for interaction nets (Lamping 1990) and matches the Huet development already in
the tree.

**(iv) A different peak formulation / residual relation — equivalent to (iii).**
A "residual" relation (residual of a step through a reduction) is the dual
framing of the same standardization argument; it carries the same weight
measure and the same infrastructure cost. No cheaper variant was found: any
formulation that keeps the induction on the raw `step_star` lengths hits the
unbounded glue of (i)/(ii).

**Verdict on the measure question:** a non-circular induction measure **does**
exist — the **parallel-move weight** (count of fired pairs) — but it is not a
function of the two `step_star` derivation lengths; it lives on the auxiliary
`par_move` relation. The raw-length measures (sum, lex) are provably
insufficient (unbounded glue / non-decreasing second call).

### Lemma decomposition

1. **`par_move`** (new definition, no proof) — `N ⇓ P`: `P` is obtained from `N`
   by simultaneously firing a set of pairwise-disjoint active pairs. Sketch:
   ```coq
   Inductive par_move : M.Net -> M.Net -> Type :=
   | par_move_nil : forall N, par_move N N
   | par_move_cons : forall N N' P (a b : M.id) (r : M.Rule)
       (Hwf : M.well_formed N) (Hap : M.is_active_pair N a b)
       (Hf : M.fires N a b r)
       (Hdisj : (* (a,b) disjoint from every pair fired in the tail *))
       (Htail : par_move (M.splice N a b r) P),
       par_move N P.
   ```
   The `Hdisj` side-condition is the delicate part (see Risks). Justification:
   the relation that makes "one step commutes with a reduction" well-founded;
   the standardization argument is stated over it.

2. **`par_move_merge`** (the parallel-moves lemma — KEY) —
   ```coq
   Lemma par_move_merge (N P1 P2 : M.Net) (Hwf : M.well_formed N)
       (H1 : par_move N P1) (H2 : par_move N P2) :
     { P : M.Net & step_star_iso P1 P * step_star_iso P2 P }.
   ```
   Justification: two parallel moves from one source have a common reduct,
   obtained by firing the *union* of the pair-sets (valid by
   same-or-disjoint + determinism + commutation + preservation). This is the
   heart of the argument and is *simple* for interaction nets (no paving /
   simulation, unlike the λ-calculus).

3. **`step_is_par_move`** — `M.step N N' -> par_move N N'`. Justification: a
   single step is a 1-element parallel move (trivially disjoint).

4. **`par_move_star`** (new definition) + **`step_star_is_par_move_star`** —
   the reflexive-transitive closure of `par_move`, and
   `step_star N P -> par_move_star N P`. Justification: a `step_star` sequence
   is a sequence of 1-element parallel moves; this is the bridge that lets
   `confluence` consume the `step_star` hypotheses.

5. **`confluence`** — the main theorem. Justification: destructure the two
   `step_star_iso` sigs to `step_star N P1` / `step_star N P2`, lift them to
   `par_move_star` via (4), then close by well-founded induction on the merge
   weight (total number of pending parallel moves), applying `par_move_merge`
   (2) at each merge step, and re-wrap with `step_star_iso_trans` /
   `step_star_iso_compat_source` to land on `N1`/`N2`.

### Dependency graph
```
par_move (def) ─┬─ par_move_merge (KEY)
                ├─ step_is_par_move ─ step_star_is_par_move_star (+ par_move_star def)
                └─ confluence  (needs par_move_merge  AND  step_star_is_par_move_star)
```
`diamond` is not a dependency of the new lemmas but shares the exact
case-split machinery with `par_move_merge` (reuse its asserts).

### Independence marking (parallelizable groups)
- **Group 1** — `par_move` (+ `par_move_star`) definitions: independent, write
  first (no proof).
- **Group 2** — `par_move_merge` (KEY): depends only on Group 1 + `M` axioms +
  the `diamond` machinery.
- **Group 3** — `step_is_par_move` + `step_star_is_par_move_star`: depend only
  on Group 1.
- **Group 4** — `confluence`: depends on Groups 2 and 3 (the finale).

Groups 2 and 3 are **disjoint and parallelizable** (separate workers); Group 4
runs after both.

### Strategy per lemma
- **`par_move` / `par_move_star`**: definitions only. Tactic family: none
  (declaration). Decide inductive-with-`Hdisj` vs `sig`-bundled (see Risks).
- **`par_move_merge`**: induction on the two `par_move` derivations (or a
  direct structural argument on the pair-sets); case split on
  `M.pair_case_exists` for the single step's pair vs each pair in the other
  move (same / swapped / disjoint); build the merged net and the closing
  `net_iso` via `M.step_commuting` / `M.orientation_symmetric_swap` /
  `M.net_iso_trans` / `M.splice_pres_fires`. Tactic family: `induction`,
  `destruct (M.step_decomp …)`, `destruct (M.pair_case_exists …)`,
  `refine (existT …)`. Reuse the `diamond` disjoint-case asserts verbatim.
- **`step_is_par_move`**: direct — `refine (par_move_cons …)` with the
  1-element disjointness trivial. Tactic family: `refine`, `exact`.
- **`step_star_is_par_move_star`**: induction on the `step_star` derivation;
  each `cons` step is a 1-element parallel move via `step_is_par_move`.
  Tactic family: `induction`, `refine`.
- **`confluence`**: `destruct` the two `step_star_iso` sigs; lift to
  `par_move_star`; well-founded induction on the merge weight (a `nat` = total
  pending parallel moves); at each step apply `par_move_merge` to merge the
  heads and recurse on the smaller weight; close with `step_star_iso_trans` /
  `step_star_iso_compat_source` / `star_iso_source`. Tactic family:
  `well_founded_induction` (or a `Function`/`Fixpoint` with an explicit
  decreasing measure), `destruct`, `refine`, `apply`.

## Risks and open questions
1. **`par_move`'s disjointness side-condition is the main risk.** `splice`
   freshens agents, so the ids of "already-fired pairs" change after each
   splice; stating "`(a,b)` is disjoint from every pair fired in the tail"
   requires either threading a set of fired pairs through the inductive
   definition or switching to a `sig` that bundles the fired-pair set + result
   net + iso witness. This is a design decision the parent should settle before
   dispatch (it determines whether `par_move_merge`'s "union" argument is
   expressible). If neither formulation works over the interface, that is a
   **Blocked (missing infrastructure)** finding — not a reason to weaken the
   statement.
2. **Set-sized commutation.** `par_move_merge` needs the *union* of two
   disjoint pair-sets to be a valid parallel move. The interface only has the
   *pairwise* `M.step_commuting`. The union argument is obtained by iterating
   the pairwise law + `M.splice_pres_fires`/`M.splice_pres_pair` (preservation),
   but this iteration must be checked to go through over the interface. If a
   set-sized law is genuinely missing, report **Blocked (missing
   infrastructure)** with the exact principle.
3. **The measure is the parallel-move weight, NOT the `step_star` length.**
   Workers must induct on the weight of the `par_move`/`par_move_star`
   derivations. Inducting on the raw `step_star` lengths reproduces the
   unbounded-glue circularity of (i)/(ii) above and will stall.
4. **`par_move_merge` is the single hardest lemma.** It subsumes the `diamond`
   disjoint case at set size. Budget the most worker effort here; if it resists
   two approach families, trigger the Phase-3 global analysis.
5. **No SN available** (design.md: SN is an open conjecture, false for the
   general model) ⇒ Newman's lemma is off the table; the SN-free
   parallel-moves form is mandatory. Do not "strengthen" the conclusion to a
   common *normal form*.

## Recommendation
Top-3 recommended next steps:
1. **Settle the `par_move` definition first** (inductive-with-threaded-disjointness
   vs `sig`-bundled fired-pair set). This is the load-bearing design decision;
   prototype it in a rocq-mcp session and confirm `par_move_merge`'s "union of
   the pair-sets" is expressible before committing the whole shape. If it is not
   expressible over `NetSig`, escalate as **Blocked (missing infrastructure)**.
2. **Dispatch two parallel workers**: Worker A on `par_move_merge` (KEY, reusing
   the `diamond` case-split machinery + `M.step_commuting`/`M.splice_pres_fires`/
   `M.orientation_symmetric_swap`); Worker B on `step_is_par_move` +
   `step_star_is_par_move_star` (lightweight bridges). Both depend only on the
   `par_move` definition.
3. **Prove `confluence` last** by well-founded induction on the parallel-move
   merge weight (total pending parallel moves), applying `par_move_merge` at
   each merge and re-wrapping with `step_star_iso_trans` /
   `step_star_iso_compat_source` / `star_iso_source`. Explicitly instruct the
   worker to induct on the *weight*, not on the `step_star` lengths.
