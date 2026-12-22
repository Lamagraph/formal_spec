# Global Analysis — b2b-confluence (lens: Design gaps)

## Stuck goal

- **The confluence proof (`src/INet/MakeMath.v`) is UNSOUND.** It rests on an
  interface "killing invariant" that is **false** for the concrete model, and
  that invariant is **`Admitted`** in the concrete instance
  (`src/INet/ListNet.v:324`, `splice_preserves_killing`).
- Two variants of the false invariant are in play:
  - **Committed (HEAD `c3b6590`)**: `splice_preserves_killing` — "killing is
    stable under splicing". `Admitted` in `ListNet.v`. **False.**
  - **Uncommitted (working tree)**: `splice_ids_dead` — "fired ids are
    permanently dead". Rests on new interface additions (`has_agent`,
    `splice_reachable`, `is_active_pair_has_agents`). **False**, and the
    rewrite is **broken** (`dune build` fails at `MakeMath.v:622`:
    `M.sr_refl N` has type `splice_reachable N N` but `splice_reachable
    (splice N' a' b' r') N` is expected — the reachability induction step is
    never handled).
- **Root cause (confirmed against the concrete model):** the fresh-id scheme
  `fresh_id A N x = max_agent_id A N + 1 + x` (`Freshen.v:35`) **re-mints dead
  ids**. When a rule with an **empty RHS** fires and the fired pair contained
  the max agent id, `max_agent_id` *decreases*, and a later splice mints fresh
  ids from the lower base — re-using a previously-deleted id. The lambda
  calculus system has three empty-RHS rules (`LambdaCalculus/Agents.v`):
  `rule_a_a_rhs`, `rule_d_d_rhs`, `rule_e_e_rhs` (all `mkNet nil nil`). So a
  fired id can reappear as a fresh agent, and a new active pair can form around
  it — violating both `splice_preserves_killing` and `splice_ids_dead`.

## Statement correctness

- **Verdict: the CONFLUENCE STATEMENT is correct; the PROOF is unsound.**
- The statement (Church-Rosser up to `net_iso`: two nets reachable from `N`
  have a common reduct up to iso) is a known theorem for deterministic
  interaction nets (Lamping 1990). Nothing is wrong with what is being claimed.
- The defect is in the *witness*: the proof discharges a side-condition
  (the `par_move` mark's disjointness) using a killing invariant that the
  concrete model does not satisfy. The `Admitted` in `ListNet.v` is the tell —
  the invariant could not be proved because it is false.
- Evidence of falsity: `splice_kills_pair` (the *single*-splice form,
  `ListNet.v:225`) **is** provable and **is** proved (the fired agents are
  deleted and the fresh block sits strictly above `max_agent_id N ≥ a, b`).
  What fails is the *stability* under a *sequence* of splices
  (`splice_preserves_killing` / `splice_ids_dead`), exactly where the
  empty-RHS re-minting bites.

## Settings consistency

- **Mismatch: the interface killing invariant is inconsistent with the
  concrete fresh-id scheme.**
  - The invariant assumes `max_agent_id` is non-decreasing under splicing (so
    every fresh id is above every previously-used id, and a deleted id can
    never return).
  - The model permits `max_agent_id` to *decrease* (empty-RHS rules add no
    fresh agents), so a deleted id can be re-minted.
- The four uncommitted additions all rest on the false "permanently dead"
  premise and are mutually supporting:
  - `has_agent` (Parameter) — the agent-set predicate the dead-id law is
    stated in.
  - `is_active_pair_has_agents` (Axiom) — bridges a fired pair to the agent
    set so `splice_ids_dead` applies to `par_move` marks.
  - `splice_reachable` (Inductive) — the exact-splice reachability the dead-id
    law is quantified over.
  - `splice_ids_dead` (Axiom) — the false law itself.
- Removing the false law orphans all three supporters; they should go together.
- Note: the uncommitted edit to `net_iso_pres_fires` (adding the
  `well_formed N1` premise, `NetSig.v:364-368`) is a **correct** tightening
  (label transport needs `N1`'s agent ids unique) and is already discharged in
  `ListNet.v:466-487`. Keep it — it is unrelated to the dead-id premise.

## Landscape

Full current interface (`NetSig.v`, working tree). "LB" = load-bearing for
confluence via the parallel-moves route; "—" = not used by `MakeMath.v`.

| # | Law / component | One-line relevance | Status |
|---|---|---|---|
| P | `A Ar Net id port Rule` | the representation | keep |
| P | `well_formed`, `is_active_pair` | structural predicates | keep |
| P | `has_agent` | agent-set predicate for the dead-id law | **REMOVE** (uncommitted, false premise) |
| P | `net_iso`, `iso_map` | isomorphism + renaming | keep |
| P | `fires` | firing predicate (bundles rule-structure + orientation + table) | keep |
| P | `orientation_symmetric` | gates the swapped-orientation subcase | keep |
| P | `splice`, `step` | the operations | keep |
| 1 | `pair_disjoint` | two active pairs sharing an agent are the same pair | LB (trichotomy, diamond) |
| 2 | `is_active_pair_sym` | active pairs are symmetric | LB (trichotomy, diamond) |
| 3 | `is_active_pair_has_agents` | fired pair's agents are agents of the net | **REMOVE** (uncommitted, false premise) |
| 4 | `step_pres_wf` | a step preserves well-formedness | LB (confluence, nf_unique) |
| 5 | `step_preserves_pair` | a step preserves a disjoint pair up to iso | **UNUSED** in `MakeMath.v` (only a comment ref at `:145`) → REMOVE |
| 6 | `splice_pres_pair` | a splice preserves a disjoint pair at its ids | LB (`par_move` validity, diamond) |
| 7 | `splice_kills_pair` | a *single* splice kills the fired pair | LB (`par_move` side-condition); **TRUE**, proved in `ListNet.v:225` |
| 8 | `splice_reachable` | exact-splice reachability for the dead-id law | **REMOVE** (uncommitted, false premise) |
| 9 | `splice_ids_dead` | fired ids permanently dead over a splice sequence | **FALSE** (re-minting) → REMOVE |
| 10 | `splice_wf` | a splice of a firing rule preserves wf | LB (`par_move`, diamond) |
| 11 | `step_commuting` | disjoint steps commute (double-splice iso) | LB (`par_move_merge`, diamond); **already in the interface** (`NetSig.v:255`), discharged by `Commutation.step_commuting` (`ListNet.v:218`) — no lift needed |
| 12 | `pair_case_exists` | Type-sorted same/swapped/disjoint trichotomy | LB (diamond, `par_move` case splits) |
| 13 | `step_decomp` | a step decomposes into rule/pair/iso/wf/activity/firing | LB (diamond, `par_move`) |
| 14 | `step_intro` | a step can be formed from a firing splice | LB (`par_move`, diamond) |
| 15 | `step_iso_compat_l` | a step is compatible with a source iso | LB (`par_move`, confluence repack) |
| 16 | `splice_iso_compat` | a splice is compatible with a source iso | LB (`par_move_iso_transport`) |
| 17 | `net_iso_refl` | iso reflexive | LB (ubiquitous) |
| 18 | `net_iso_sym` | iso symmetric | LB (ubiquitous) |
| 19 | `net_iso_trans` | iso transitive | LB (ubiquitous) |
| 20 | `net_iso_pres_wf` | iso preserves wf | LB (confluence, nf_unique) |
| 21 | `net_iso_pres_active_pair` | iso preserves active pairs | LB (`par_move_iso_transport`) |
| 22 | `net_iso_pres_fires` | iso preserves firing (needs `well_formed N1`) | LB (`par_move_iso_transport`); the uncommitted `well_formed N1` tightening is **correct** — keep |
| 23 | `fires_deterministic` | the rule fired at a physical pair is unique | LB (diamond, `par_move`) |
| 24 | `fires_swapped_symmetric` | a rule firing at both orientations is symmetric | LB (diamond, `par_move`) |
| 25 | `orientation_symmetric_swap` | a symmetric rule splices the same at both orientations | LB (diamond, `par_move`); **`Admitted` in `ListNet.v:540`** (proof gap, not a soundness bug) |
| 26 | `splice_pres_fires` | a splice preserves firing of a disjoint pair | LB (`par_move`, diamond) |
| — | `splice_preserves_killing` | *(committed only)* killing stable under splicing | **FALSE**, `Admitted` in `ListNet.v:324` → REMOVE (already dropped from the working tree) |

**Load-bearing core for confluence** (the parallel-moves / standardization
route, Lamping 1990): `pair_disjoint`, `is_active_pair_sym`,
`pair_case_exists`, `step_pres_wf`, `step_decomp`, `step_intro`,
`step_iso_compat_l`, `splice_wf`, `splice_pres_pair`, `splice_pres_fires`,
`splice_kills_pair`, `step_commuting`, `splice_iso_compat`, the six `net_iso_*`
laws, `fires_deterministic`, `fires_swapped_symmetric`,
`orientation_symmetric_swap` — **plus a killing invariant** (see below).

## Global design gaps

**The one real gap:** the parallel-moves route needs a *stable* killing
invariant to maintain the `par_move` side-condition (`par_move_disjoint_from_
spliced`): once a pair `(a,b)` is fired, no pair of a later mark may touch
`(a,b)`. The single-splice form (`splice_kills_pair`) is true and proved; the
*sequence*-stable form is what the proof actually needs, and **both candidate
statements of it are false** for the current model because of re-minting.

This is a *layering* gap, not a missing-lemma gap: the math layer correctly
demands a splice-stable "fired ids stay dead" invariant, but the concrete
fresh-id scheme does not provide one. The interface cannot paper over it with
another false axiom — it must either (a) get the invariant from a model that
satisfies it, or (b) drop the id-based disjointness in favor of a notion that
is stable under re-minting.

**Proposed minimal interface**

- **REMOVE** (false premise / unused): `has_agent`, `is_active_pair_has_agents`,
  `splice_reachable`, `splice_ids_dead` (uncommitted); `splice_preserves_killing`
  (committed); `step_preserves_pair` (unused).
- **KEEP** (true, load-bearing): rows 1,2,4,6,7,10–26 above (i.e. everything
  load-bearing, including the *single*-splice `splice_kills_pair` and the
  corrected `net_iso_pres_fires`).
- **ADD — one killing invariant, stated so it is TRUE.** Two viable forms:
  1. **Model fix (recommended):** make freshening monotone — carry a
     high-water mark in the net (or otherwise guarantee `max_agent_id` never
     decreases) so a deleted id is never re-minted. Then the sequence-stable
     law is true and can be stated as
     `splice_ids_dead`-style "fired ids are absent from the agent set of every
     reachable net" (or the lighter `splice_preserves_killing`). This is the
     minimal change and keeps the entire existing `MakeMath.v` proof intact.
     A real RTL co-processor would use a monotone fresh-id counter, so this is
     also the more faithful model.
  2. **Math fix (larger):** drop id-based disjointness and track *agents*
     (a separate `Agent` type distinct from `id`) so "disjoint" means
     "different agents", which is stable under re-minting. This rewrites the
     `par_move` mark, its side-condition, and `par_move_disjoint_from_spliced`
     — a significant redesign of the math core.

**Is the `par_move` machinery removable (replaced by one-step-diamond +
strong-confluence⇒confluence)?** No — not without new strength:
- The one-step `diamond` is already proved over the interface (true laws only).
- But **local confluence does not imply confluence** without an extra
  hypothesis (SN, strong confluence, or perpetuity). This system has no SN
  (interaction nets can reduce forever), and strong confluence is *not* a
  consequence of the diamond alone. The parallel-moves merge
  (`par_move_merge`, the SN-free Church-Rosser core) is precisely the
  hypothesis that supplies the missing strength. So the `par_move` machinery is
  the load-bearing core, not removable ballast.
- The genuine simplifications are in the **interface**, not the machinery:
  delete the five false/unused components above, and collapse the two
  competing killing-invariant formulations into the single true one.

**Intended-design reconciliation (headers vs. reality):**
- `NetSig.v`'s header law-provenance list does **not** mention
  `splice_kills_pair`, `splice_preserves_killing`, `splice_ids_dead`,
  `splice_reachable`, `has_agent`, or `is_active_pair_has_agents` — the
  killing-invariant cluster was bolted on after the header was written and
  never reconciled. The header's intended set is the load-bearing core in the
  table above (rows 1,2,4,6,10–26), which is exactly the minimal interface
  *minus* a killing invariant.
- `MakeMath.v`'s header describes the parallel-moves route and lists
  `par_move_disjoint_from_spliced` as "the killing invariant" — consistent with
  the math needing *some* stable killing law, but the header does not pin down
  *which* law, which is how two false variants slipped in.

## Recommendation

1. **Revert the uncommitted dead-id cluster.** Drop `has_agent`,
   `is_active_pair_has_agents`, `splice_reachable`, `splice_ids_dead` from
   `NetSig.v`; restore `MakeMath.v` to the committed `splice_kills_pair`-based
   `par_move_disjoint_from_spliced` (the working-tree rewrite is both false and
   non-compiling); delete the orphaned `splice_preserves_killing` /
   `splice_ids_dead` discharges from `ListNet.v`. Keep the correct
   `net_iso_pres_fires` tightening. This restores a green, single-source
   interface and isolates the one real issue: the stable killing invariant.
2. **Escalate the killing-invariant design decision to the user** (it is a
   model-vs-math choice, not a proof detail): (a) **model fix** — make
   freshening monotone (high-water mark) so a true `splice_ids_dead` /
   `splice_preserves_killing` can be *proved* in `ListNet.v`, keeping all of
   `MakeMath.v`; or (b) **math fix** — switch the `par_move` mark from ids to
   agents so disjointness is re-minting-stable. Recommend (a) as the minimal,
   hardware-faithful change; record the decision in `tasks/detailed_plan.md`
   `## Design Notes`.
3. **Close the two `Admitted`s and prune the interface.** Once the killing
   invariant is settled, prove it in `ListNet.v` (replacing the
   `splice_preserves_killing` `Admitted`), prove `orientation_symmetric_swap`
   (currently `Admitted` at `ListNet.v:540`), and remove the unused
   `step_preserves_pair` from `NetSig.v`. Gate on `dune build` green with zero
   `Admitted` in the `INet` stack.
