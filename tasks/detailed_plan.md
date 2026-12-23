# Detailed Plan — Task #69: INet Representation-Independent Math Layer

**Task:** [#69](https://github.com/Lamagraph/formal_spec/issues/69)
**Branch:** `feature/69-innet-math-layer` (based on the #59 WIP tip `bf99b4f`)
**Commit scope:** `69-S<n>` (the task number). The final subtask's commit carries
`Closes #69`.

## Context (read first)

**Base state.** This branch is based on the #59 WIP (the unified `ru_conn` RHS
interface, wire-free `Net`, the `resolve_wire_endpoint` transitive wire
resolution). The build is **green-with-admits**: the #59 S4 proof work
(`sc_wl_char`, `sc_wl_block`, `r2_partner_resolves`, `wire_block_iso`,
`resolve_ho_Some_has_agent`, the hand-off contradiction admits) is **left in
place** per the standing directive *"leave the admits, refactor around them"* —
it is deferred to a later #59 subtask that runs **in the refactored modules**.
Phase 0 (commit `af74561`) neutralized the one hard focus error and restored
`Reducer.v` for the #59 model, so the branch builds.

**The admits that persist through ALL #69 subtasks** (do NOT touch, do NOT
remove; they move with their host lemma): `r2_partner_resolves` (~15848),
`sc_wl_char` (ends `Admitted.`), 4 freshened-case admits in `wire_block_iso`,
1 in `resolve_ho_Some_has_agent`, 3 hand-off contradiction admits. Total: 5
`Admitted.` + 13 `admit.` in `Rewrite.v`.

**The #59 model defect (carried, NOT fixed here).** `sc_wl_block` is **false as
stated** — a hand-off-terminal wire defect in `resolve_wire_endpoint` (when the
far endpoint is a hand-off port, `wire_partner_of` returns `None` and the
resolution dies; it should continue to the freshened port the hand-off targets).
User guidance (issue #59, verbatim): *"wire is reduction rule RHS only
primitive. No wires in interaction Net. In interaction net ports directly point
each other. Some rules contain wires."* The model fix is #59 S4 work, deferred.
#69 refactors **around** it. See the carried Design Notes below.

**Two-phase technical approach (approved, Option 1).** The monoliths are deeply
interleaved (the `rewire_endpoint` lemmas span lines 898–3650, interleaved with
the connection helpers and the `t_chain`/`t_nodup` machinery; the splice lemmas
interleave with the rewire lemmas through 9364). A direct split is error-prone.
So:
- **Phase A1 — in-file reorganization:** group each concern into a contiguous,
  dependency-ordered block (a named `Section`), moving items as needed. Each
  move keeps `dune build` green.
- **Phase A2 — the split:** extract each contiguous block into its own module.
- **Phase B — the abstract layer:** `NetSig` (module type), `MakeMath` (functor),
  `ListNet` (concrete instance).

**Adaptation to the #59 model (vs the issue's target layout).** The issue's
layout assumes the OLD model with a standalone `Wires.v` (transitive reduction).
#59 S1/S2 **deleted** that block; wires are now `ru_conn` boundary connections
(in `Agent.v`), materialized by `raw_splice` via `resolve_wire_endpoint`. So
**there is no `Wires.v`** — the wire-resolution machinery lives in the merged
`Splice.v` (Rewire mechanism + Splice construction; see the A1.2-merge design
note). Everything else in the issue's layout stands, except the `Rewire.v` /
`Splice.v` split is collapsed into one module (they are intertwined at the
lemma level).

## Adapted target layout

```
src/INet/
├── Agent.v          # Rule, System, endpoint/connection, conn_valid, sys_valid_*
│                    #   (+ orientation_symmetric, distinct_lhs)                 ~250
├── Net.v            # data model: port_ref, Net, lookup, well_formed,
│                    #   is_active_pair, link_unique, pair_disjoint              ~1,500
├── NetIso.v         # net_iso record + lemmas (refl/sym/trans, pres_wf,
│                    #   pres_active_pair, label, agent_fwd, inv_map)            ~1,800
├── Freshen.v        # fresh_id, freshen_pr + facts (notin_N/ids, inj, above_all)~350
├── Splice.v         # MERGED (Rewire + Splice): rewire_endpoint +
│                    #   resolve_wire_endpoint(_ho) + t_chain + t_nodup +
│                    #   connection/boundary helpers + raw_splice def +
│                    #   main-port facts + agent-label lemmas                    ~9,200
├── SpliceProps.v    # splice preservation LAWS: raw_splice_wf, pres_agent/label/
│                    #   pair, link_kept, step_preserves_pair                    ~1,000
├── Commutation.v    # shift, comm_map, step_commuting, raw_splice_iso_compat,
│                    #   step_iso_compat_l                                       ~4,300
├── Step.v           # step, step_star, step_star_iso, normal forms,
│                    #   step_pres_wf, active_pairs_trichotomy                   ~400
├── NetSig.v         # NEW — the interface (module type: predicates + splice/step
│                    #   + laws)                                                 ~200
├── MakeMath.v       # NEW — the math functor (trichotomy, diamond, confluence,
│                    #   nf_unique)                                              ~1,400
└── ListNet.v        # NEW — the concrete instance (assembles the modules, proves
                     #   NetSig)                                                 ~300
```

**Dependency order (acyclic, downward).** `Basics` → `Net` → `Agent` →
`NetIso` → `Freshen` → `Splice` (merged Rewire+Splice) → `SpliceProps` →
`Commutation` → `Step` → `NetSig` → `MakeMath` → `ListNet`. `INet` never
depends on `Arch`.

> **Note on the merged `Splice` module.** The issue's layout had separate
> `Rewire.v` and `Splice.v`. Investigation (A1.2-merge design note) showed the
> two are intertwined at the lemma level — the Rewire-region lemmas consume
> Splice defs/lemmas and vice-versa — so a clean two-module split would
> reintroduce a dependency cycle. They are therefore **one** self-contained
> module (`Splice.v`), internally ordered Rewire-defs → Splice-defs → lemmas.
> Within it, `rewire_endpoint`/`resolve_wire_endpoint` are consumed by
> `raw_splice` (the splice applies the rewire to each link).

## Execution order & subtask table

| Sub | Phase | Title | Gate |
|-----|-------|-------|------|
| A1.1 | A1 | Group the Freshen block | build green |
| A1.2a | A1 | Wrap the contiguous Rewire defs in a Section | build green |
| A1.2-merge | A1 | Move the Splice+Rewire region (519–9369) into the Rewire Section | build green |
| ~~A1.2b~~ | A1 | ~~Move the walk machinery~~ — superseded by A1.2-merge | — |
| ~~A1.2c~~ | A1 | ~~Move the interleaved rewire lemmas~~ — superseded by A1.2-merge | — |
| ~~A1.3~~ | A1 | ~~Group the Splice block~~ — superseded by A1.2-merge | — |
| ~~A1.4~~ | A1 | ~~Group the SpliceProps block~~ — skipped (intertwined + banner-crossing) | — |
| ~~A1.5~~ | A1 | ~~Group the Step block~~ — skipped (intertwined + banner-crossing) | — |
| A2.1 | A2 | Split `Net.v` → `Net` + `NetIso` | build green |
| A2.2 | A2 | Extract `Freshen.v` | build green |
| A2.3 | A2 | Extract the merged `Splice.v` (Rewire mechanism + Splice construction) | build green |
| ~~A2.4~~ | A2 | ~~Extract `Splice.v`~~ — superseded by A2.3 (merged module) | — |
| A2.5 | A2 | Extract `SpliceProps.v` | build green |
| A2.6 | A2 | Extract `Step.v` (first — Commutation depends on it) | build green |
| A2.7 | A2 | Extract `Commutation.v` + collapse `Rewrite.v` | build green |
| B.1 | B | Extract `NetSig.v` (the interface) | build green |
| B.1b | B | Finalize `NetSig` interface (confluence-support axioms) | build green |
| B.2 | B | Build `MakeMath.v` (the math functor) | build green |
| B.2b | B | Prove the 3 confluence theorems in `MakeMath.v` | build green |
| B.3 | B | Assemble `ListNet.v` (the concrete instance) | build green |
| B.4 | B | Docs + quality gate | build + rocqchk + doc green |

> **Ordering constraint.** A2 extractions must follow the dependency order
> (NetIso before Freshen before Rewire before Splice before SpliceProps before
> Commutation before Step). A1 reorg precedes A2 (the blocks must be contiguous
> before extraction). B follows A2 (the interface is extracted from the split
> modules).

> **Reorg-vs-extract economy.** Four blocks are already contiguous or nearly so
> (Freshen 40–560; Step 10242–11046; the `Commutation` and `RawSpliceIso`
> Sections). For those, A1 is a no-op or a light `Section` wrap and A2 is a
> direct cut. The reorg work concentrates in the interleaved middle (lines
> 68–9364), where the Splice def (472–530) sits *inside* the Rewire block and
> the Splice lemmas interleave with the Rewire lemmas.

---

## Phase A1 — in-file reorganization

Goal: make each concern a contiguous, dependency-ordered `Section` in
`Rewrite.v`, so A2 is a mechanical cut. **Every subtask ends with `dune build`
green.** Items move only to a position where all their dependencies are already
defined (dependency order: Freshen → Splice [merged Rewire+Splice] →
SpliceProps → Step → Commutation → RawSpliceIso). The admits move with their
host lemma and are never touched.

### A1.1: Group the Freshen block [done] 9ca7f47

**Code:** `src/INet/Rewrite.v` — wrap the Freshen items in `Section Freshen.` /
`End Freshen.`: `fresh_id` (40), `freshen_pr` (45), `port_ref_eqb` (53), and the
facts `fresh_id_gt_max` (530), `fresh_id_notin_N` (537), `fresh_id_inj` (549),
`freshen_pr_inj` (556). (`fresh_id_above_all` at 10742 stays in the Commutation
area — it is used by `comm_map`; do not move it here.)

**Tests:** none — pure reorganization. Gate is `dune build` green.

**Docs:** none (the block is self-documenting).

**Spec:**
- The Freshen items are already contiguous (40–560) and depend only on `Net`
  (`max_agent_id`, `has_agent`). Wrapping them in a `Section` changes nothing
  semantically (no `Variable`s are introduced; the section is purely a grouping
  marker for the A2 cut).
- If the `Section` wrap breaks any proof (it should not — sections only add a
  namespace scope, and these items use no section-local variables), STOP and
  report Blocked.

### A1.2a: Wrap the contiguous Rewire defs in a Section [done] 90c8a9c

> **Why A1.2 is split into a/b/c.** The original A1.2 (collect the whole Rewire
> concern) was too large for one subagent — it exhausted its context on the
> ~200-lemma classification step and failed with zero changes. It is now three
> micro-subtasks, each small enough to complete: (a) wrap the already-contiguous
> defs, (b) move the self-contained walk machinery, (c) move the interleaved
> rewire lemmas in small verified batches. Line numbers below are **post-A1.1**
> (the Freshen shift).

**Code:** `src/INet/Rewrite.v` — wrap the **already-contiguous** Rewire defs in
`Section Rewire.` / `End Rewire.`: the connection/boundary helpers (116–273:
`bound_pos_of`, `conn_contains_bound`, `conn_of_bound`, `is_handoff_conn`,
`is_wire_conn`, `handoff_port`, `wire_positions`, `far_endpoint_in`,
`far_endpoint`, `bound_port_of_pos`, `is_bound_port`, `is_wire_bound_pos`,
`link_incident_wire_bound`, `wire_partner_of`), the wire resolution (274–408:
`resolve_wire_endpoint`, `wire_link`, `port_ref_pair_eqb`, `remove_dup_links`,
`In_remove_dup_links`, `wire_links`, `wire_link_canonical`), and the endpoint
rewire defs (~474–512: `rewire_at_bound`, `rewire_endpoint`, `rewire_link`).

**Tests:** none — pure reorganization. Gate is `dune build` green.

**Docs:** none.

**Spec:**
- This is the EASY part: the defs are already contiguous (116–512). Just wrap
  them in a `Section`. The `End Rewire.` goes after `rewire_link` (~512),
  **before** `splice_agents` (~520) — the Splice defs are NOT in this section.
- Do NOT move anything in this subtask — only add the `Section`/`End Section`
  markers. If the contiguous range is not actually contiguous (an item from
  another concern is interleaved), STOP and report the exact interleaving.

> **DESIGN NOTE — Splice+Rewire merged into one module (user-approved,
> 2026-12-21).** Investigating the A1.2b "knot" (the walk machinery + the
> interleaved rewire lemmas, ~518–9369) showed the Splice and Rewire concerns
> are intertwined **at the lemma level**, not just the def level:
> - The Splice **defs** (`raw_splice`/`splice_agents`/`splice_links`) depend on
>   the Rewire defs (`rewire_link`/`wire_links`) — Splice is built on Rewire.
> - The Rewire-region lemmas (~906–9369) consume Splice items: `raw_splice`
>   (10×), `raw_splice_agent_label_fresh/kept` (3× each), `splice_links` (1×),
>   and `main_port_only_main_link` (31× — itself a Rewire lemma mis-filed under
>   Splice; it depends only on `rewire_at_bound`/`rewire_endpoint`).
>
> A clean two-module `Rewire.v` + `Splice.v` split is therefore **not
> achievable** without fragile per-lemma classification that risks
> reintroducing a dependency cycle. **Decision: merge Splice+Rewire into one
> self-contained module.** The reorg collapses to a **single contiguous move**:
> the region 519–9369 (Splice block 519–905 + Rewire block 906–9369) is moved
> verbatim into the `Section Rewire` (before `End Rewire.`). The region only
> references items defined before it (the Rewire/Freshen defs + imports), and
> internal order is preserved, so the move is forward-reference-safe. **Done**
> (see A1.2-merge below). Consequences:
> - **A1.2b, A1.2c, A1.3 are superseded** by this single move (no separate
>   walk-machinery move, no per-lemma rewire classification, no separate Splice
>   section).
> - **A2** extracts the merged block as **one module** (named `Splice.v`,
>   holding the Rewire mechanism + the Splice construction + all their lemmas +
>   the walk machinery), not two. See the A2 note below.

### A1.2-merge: Move the Splice+Rewire region into the Rewire Section [done]

**Code:** `src/INet/Rewrite.v` — move the contiguous region **519–9369** (the
Splice block: `splice_agents`/`splice_links`/`raw_splice` + the main-port /
agent-label facts; and the Rewire block: the rewire lemmas + the walk machinery
`t_step`/`t_chain`/`t_nodup`/`t_last`/`drop_last`/`pos_of` + their supporting
list lemmas) verbatim into the `Section Rewire`, just before `End Rewire.`.
After the move the `Section Rewire` spans 103–9368 and `raw_splice_wf`
(SpliceProps) follows at 9372.

**Tests:** none — pure reorganization. Gate is `dune build` green (verified).

**Docs:** none.

**Spec:**
- Single contiguous cut-and-paste; internal order preserved; the region only
  references items defined before line 519, so no forward reference is
  introduced. `dune build` green after the move.
- Supersedes A1.2b (walk machinery), A1.2c (interleaved rewire lemmas), and
  A1.3 (Splice block) — all three are subsumed by this one move.

### A1.2b: Move the walk machinery into the Rewire Section [superseded by A1.2-merge]

**Code:** `src/INet/Rewrite.v` — move the **walk machinery** (currently
~6401–9300) to the end of the `Section Rewire` block (just before `End
Rewire.`): `t_step`, `t_chain` (Inductive), the `t_chain_*` lemmas, `t_nodup`
(Inductive), the `t_nodup_*` lemmas, `t_chain_terminating_*`,
`wire_links_disjoint_ends`, and their supporting list lemmas (`in_app_l`,
`in_app_r`, `in_app`, `in_cons_front`, `in_split_eq`, `nat_eq_dec`, `in_map`,
`map_inj_nodup`, `occ_count_*`, `fold_right_sum_*`, `t_last`, `drop_last`,
`pos_of`, `cons_ne_nil`, `t_last_cons`).

**Tests:** none — pure reorganization. Gate is `dune build` green.

**Docs:** none.

**Spec:**
- The walk machinery is **self-contained**: it operates on `port_ref` lists +
  `wire_partner_of` (a Rewire def). It does not depend on the Splice defs or
  the interleaved rewire lemmas. So it can be moved as a unit.
- Move it as a contiguous block (it is already contiguous, ~6401–9300). Place
  it at the end of the Rewire Section (after the endpoint rewire defs, before
  `End Rewire.`).
- **Verify the block is contiguous first** (`grep -n` the first and last item;
  confirm no non-walk item is interleaved). If it is interleaved, move the
  walk items in dependency-ordered batches instead of one block.
- After the move, `dune build` must be green. The walk machinery's lemmas are
  used by the `sc_wl_char`/`sc_wl_block` proofs (in the RawSpliceIso WIP,
  ~22150+); those still resolve because the walk machinery is now defined
  earlier (in the Rewire Section).

### A1.2c: Move the interleaved rewire lemmas into the Rewire Section [superseded by A1.2-merge]

**Code:** `src/INet/Rewrite.v` — move the **rewire lemmas** (currently
interleaved with the splice lemmas, roughly 570–6400) into the `Section Rewire`
block, in dependency order. A lemma is **Rewire** if its *statement* (the `:`
part) mentions `rewire_endpoint`/`rewire_at_bound`/`resolve_wire_endpoint(_ho)`/
`wire_partner_of`/`wire_link(s)`/`bound_pos_of`/`bound_port_of_pos`/
`far_endpoint(_in)`/`handoff_port`/`is_wire_bound_pos`/`is_bound_port`/the
connection helpers. It is **Splice** if its statement mentions `raw_splice`/
`splice_agents`/`splice_links` (the whole-net construction) — those stay for
A1.3/A1.4.

**Tests:** none — pure reorganization. Gate is `dune build` green.

**Docs:** none.

**Spec:**
- This is the HARD part (the interleaving). Work in **small batches** (5–10
  lemmas), in dependency order (a lemma moves only after all lemmas it uses),
  running `dune build` after each batch. Must be green after each batch.
- **Classify first, write to a scratch file** (`/tmp/opencode/a12c_classify.txt`):
  `grep -nE "^(Lemma|Theorem) " src/INet/Rewrite.v | awk -F: '$1>=570 && $1<=6400'`
  and mark each Rewire (R) or Splice (S) per the rule. Use the scratch file as a
  stable reference; do NOT re-derive the classification repeatedly (that is what
  exhausted the prior attempt's context).
- When a lemma's statement mentions BOTH rewire and splice symbols, classify by
  the PRIMARY subject. If genuinely ambiguous, **leave it in place** (do not
  move it) and note it in your report — a lemma left in place is safer than a
  mis-move.
- Do NOT move `main_port_only_main_link`/`is_main_main_link_pos/neg` (Splice,
  A1.3). Do NOT touch any admit.
- If a batch breaks the build and you cannot fix it in 2 attempts, **revert
  that batch** and report Blocked with the exact error + which lemmas.
- You may complete this in multiple subagent rounds if needed (move a batch,
  commit, report; the next round continues from the scratch file). Each round
  must end green.

### A1.3: Group the Splice block [superseded by A1.2-merge]

**Code:** `src/INet/Rewrite.v` — collect the Splice concern into one contiguous
`Section Splice.` block, placed **after** the Rewire block (Splice depends on
Rewire):
1. **The splice definitions** (currently 472–530): `splice_agents`,
   `splice_links`, `raw_splice`.
2. **The main-port / agent-label facts** (currently interleaved 621–9364):
   `raw_splice_agent_label_fresh` (621), `raw_splice_agent_label_kept` (677),
   `main_port_only_main_link` (814), `is_main_main_link_pos/neg` (776/792),
   `agent_label_lookup_*` (574/604), `map_fst_filter_fst` (743),
   `nodup_fst_nodup` (755), `distinct_links_no_shared_end` (1759),
   `freshen_pr_not_agent_of_N` (1773), `link_end_agent_present` (1785), and the
   `rewire_link`-level facts that characterize the spliced links.

**Tests:** none — pure reorganization. Gate is `dune build` green.

**Docs:** none.

**Spec:**
- The Splice block is the `raw_splice` **construction** (the definitions + the
  facts that characterize what the construction does to agents/labels/main
  ports). It is **not** the preservation *laws* (those are SpliceProps, A1.4).
- Place the block after the Rewire block (the `raw_splice` def calls
  `rewire_link`/`wire_links`, which are Rewire).
- The `raw_splice` def itself (522) moves here from its current position inside
  the Rewire range.

> **DESIGN NOTE — A1.4/A1.5 skipped (user-approved, 2026-12-21).** Investigating
> the 9372–11054 region (the SpliceProps + Step + Commutation-helper items)
> showed the clean in-file reorg is **not worth the risk**:
> - **Lemma-level intertwining:** `raw_splice_pres_label`/`raw_splice_pres_agent`
>   (SpliceProps) depend on the `filter_lookup_kept` helper; the Step items
>   depend on `raw_splice_wf` (SpliceProps) + `is_active_pair_sym` (a helper).
>   The three groups are not cleanly separable.
> - **Banner-crossing:** six grouping banners ("The step relation", "The star
>   closure", "Normal forms and normalizability", "Pair preservation and
>   commutation", "Disjoint-pair commutation", "Confluence support lemmas")
>   each span multiple items and **cross the SpliceProps/Step boundary** (e.g.
>   "Pair preservation and commutation" covers both `pair_disjoint_full` [Step]
>   and `raw_splice_link_kept`/`raw_splice_pres_pair`/`step_preserves_pair`
>   [SpliceProps]). A section split would require re-cutting all six banners.
>
> **Decision: skip A1.4/A1.5.** The A2 split is **scatter-gather** (extracts
> items by name in dependency order; no contiguity required), so it does not
> need this reorg. Same end state, less risk. Consistent with the A1.2-merge
> decision (intertwined concerns are not force-separated).

### A1.4: Group the SpliceProps block [superseded — skipped, see design note]

**Code:** `src/INet/Rewrite.v` — collect the splice preservation **laws** into
one contiguous `Section SpliceProps.` block, placed after the Splice block:
`raw_splice_wf` (9364), `raw_splice_link_kept` (10460),
`raw_splice_pres_pair` (10566), `raw_splice_pres_label` (10867),
`raw_splice_pres_agent` (10912), `step_preserves_pair` (10698).

**Tests:** none — pure reorganization. Gate is `dune build` green.

**Docs:** none.

**Spec:**
- These are the **laws** the `NetSig` interface will require (A2/B): well-formed
  preservation, agent/label/pair preservation, link-kept, step-preserves-pair.
  They are the boundary between the concrete construction (Splice) and the
  abstract interface (NetSig) — that boundary is the point of #69, so it is a
  block boundary too.
- `step_preserves_pair` (10698) is grouped here (not in Step) because it is a
  *splice* law (it characterizes what a step does to the other pair); the `step`
  *relation* and its closure are the Step block (A1.5).

### A1.5: Group the Step block [superseded — skipped, see design note]

**Code:** `src/INet/Rewrite.v` — collect the Step concern into one contiguous
`Section Step.` block, placed after SpliceProps: `step` (inductive, 10242),
`step_pres_wf` (10254), `step_pres_wf_source` (10270), `step_iso_compat_r`
(10279), `step_star` (inductive, 10300), `step_star_trans` (10306),
`step_star_step_iso` (10325), `step_star_iso` (10347), `is_normal_form` (10355),
`normalizes_to` (10363), `is_normalizable` (10370),
`is_strongly_normalizable` (10378), `nf_no_step` (10382), `step_star_step`
(10393), `normalizes_to_of_nf` (10400), `is_normalizable_of_nf` (10408),
`pair_disjoint_full` (10423), `active_pairs_trichotomy` (10924),
`step_star_pres_wf` (10951), `star_iso_source` (10963), `atmost1_to_star_iso`
(10975), `star_to_star_iso` (10989), `iso_to_star_iso` (11001),
`star_from_nf_is_refl` (11016).

**Tests:** none — pure reorganization. Gate is `dune build` green.

**Docs:** none.

**Spec:**
- The Step block is the `step`/`step_star` relations, normal forms, and the
  `active_pairs_trichotomy` (the combinatorial fact the math theorems consume).
  It is already nearly contiguous (10242–11046); the reorg is a light `Section`
  wrap + pulling in `pair_disjoint_full`/`active_pairs_trichotomy` if they sit
  outside the range.
- `active_pairs_trichotomy` (10924) is the bridge to `MakeMath` (B.2): it is the
  concrete proof of the trichotomy law the interface will carry.

---

## Phase A2 — the split

Goal: extract each contiguous A1 block into its own module. **Every subtask ends
with `dune build` green.** Extraction recipe (per the `add-theory` skill): create
the new `.v` under `src/INet/` (dune auto-discovers it; no manifest edit), move
the block's items verbatim, add the `Require Import`s the block needs, add
`Require Import <NewModule>.` to the file that keeps the dependents, and update
the module header. Items move **verbatim** (no statement changes) — a statement
change is a red flag (STOP and report). The admits move with their host lemma.

### A2.1: Split `Net.v` → `Net` + `NetIso` [done] f52f656

**Code:** `src/INet/Net.v` (2196 lines) → keep the data model in `Net.v`; create
`src/INet/NetIso.v` for the isomorphism.
- **Stays in `Net.v`:** `port_ref` (38), `Net` record (58), `has_agent` (88),
  `has_link` (94), `port_used` (102), `PortRefOrder` (112), `well_formed` (190),
  `PortRefSort` (387), `port_ref_le` (392), the lookup/order lemmas,
  `is_active_pair` (928), `link_unique` (935), `pair_disjoint` (977), `WfNet`
  (1512).
- **Moves to `NetIso.v`:** `net_iso` record (1017), `net_iso_inv_map` (1244),
  `net_iso_reflexive` (1287), `net_iso_transitive` (1319), `net_iso_symmetric`
  (1386), and all the `net_iso_*` lemmas through the end of the file (pres_wf,
  pres_active_pair, label, agent_fwd, inv_map, `net_iso_on_wfnet` 1542, …).

**Tests:** none — pure refactoring. Gate is `dune build` green.

**Docs:** `Net.v` header (note the iso moved to `NetIso`); `NetIso.v` header
(one concern: the net isomorphism). Update `docs/design.md` target layout.

**Spec:**
- `NetIso` depends on `Net` (the `Net` record, `well_formed`, `has_agent`).
  `Net` does NOT depend on `NetIso` (acyclic).
- `Rewrite.v` (and later the split modules) `Require Import NetIso.` where they
  use `net_iso`.
- The `net_iso` record shape is unchanged (4 fields: `ni_map`, `ni_agents`,
  `ni_inj` over `has_agent`, `ni_links`) — the #59 S2 form.

### A2.2: Extract `Freshen.v` [done] 0fad974

**Code:** create `src/INet/Freshen.v` from the A1.1 `Section Freshen` block
(`fresh_id`, `freshen_pr`, `port_ref_eqb`, `fresh_id_gt_max`,
`fresh_id_notin_N`, `fresh_id_inj`, `freshen_pr_inj`). `Require Import Net.`.
`Rewrite.v` (and the later split modules) `Require Import Freshen.`.

**Tests:** none — pure refactoring. Gate is `dune build` green.

**Docs:** `Freshen.v` header (one concern: fresh-id minting + its facts).

**Spec:** `Freshen` depends on `Net` and `NetIso` (`max_agent_id` and
`list_max_upper_bound` live in `NetIso`; the verbatim `fresh_id_notin_N`
proof uses the latter). `port_ref_eqb` is a general helper; keep it here
(it is used by the rewire/splice for port equality).

### A2.3: Extract the merged `Splice.v` (Rewire mechanism + Splice construction) [done] 1c3e9a5

> **Merged module (per the A1.2-merge design note).** The Splice and Rewire
> concerns are intertwined at the lemma level and are extracted as **one**
> self-contained module, not two. This subtask absorbs the former A2.3
> (`Rewire.v`) and A2.4 (`Splice.v`).

**Code:** create `src/INet/Splice.v` from the A1.2-merge `Section Rewire` block
(the whole 103–9368 region): the Rewire mechanism (connection helpers +
`resolve_wire_endpoint` + `rewire_endpoint`/`rewire_link` + the rewire lemmas +
the `t_chain`/`t_nodup` walk machinery) **and** the Splice construction
(`splice_agents`, `splice_links`, `raw_splice` + the main-port/agent-label
facts). Internal order is preserved (Rewire defs → Splice defs → lemmas).
`Require Import Net. Agent. Freshen. NetIso.`. `Rewrite.v` and the later
SpliceProps/Commutation modules `Require Import Splice.`.

**Tests:** none — pure refactoring. Gate is `dune build` green.

**Docs:** `Splice.v` header (one concern: the endpoint-rewiring mechanism + the
`raw_splice` construction built on it + their joint lemmas + the walk
machinery). Note the #59 hand-off-terminal defect is carried (see Design Notes).

**Spec:**
- `Splice` depends on `Net`, `Agent` (the `connection`/`endpoint` types,
  `ru_conn`), `Freshen` (`freshen_pr`), `NetIso` (some lemmas reason about the
  spliced net up to iso). It is self-contained (no dependency on any later
  module) — that is the point of the merge.
- This is the largest module (~9,200 lines). It carries the `t_chain`/`t_nodup`
  inductives and the walk lemmas that the `sc_wl_char`/`sc_wl_block` proofs
  (in the RawSpliceIso block) build on.
- The admits in this range (if any rewire/splice lemma is admitted) move
  verbatim.

### A2.4: Extract `Splice.v` [superseded by A2.3 — merged module]

The separate `Splice.v` is folded into the merged `Splice.v` of A2.3 (the
Splice construction + its facts are extracted together with the Rewire
mechanism, since the two are intertwined at the lemma level). No separate
subtask.

### A2.5: Extract `SpliceProps.v` [done] a57899e

**Code:** create `src/INet/SpliceProps.v` by **scatter-gather** (A1.4 was
skipped, so the items are NOT a contiguous section): extract the 6 SpliceProps
laws by name from the interleaved 9372–11036 region — `raw_splice_wf` (9372),
`raw_splice_link_kept` (10468), `raw_splice_pres_pair` (10574),
`step_preserves_pair` (10706), `raw_splice_pres_label` (10875),
`raw_splice_pres_agent` (10920) — in that (dependency) order.
`Require Import Net. Agent. Freshen. Splice. NetIso.`. Dependents
`Require Import SpliceProps.`.

> **`filter_lookup_kept` placement.** `raw_splice_pres_label`/`_agent` use the
> `filter_lookup_kept` helper (10808). To avoid a SpliceProps↔Commutation
> cycle, `filter_lookup_kept` must live in a module SpliceProps depends on —
> put it in **SpliceProps.v** (it is a splice-support lemma), NOT Commutation.v.
> Verify no Commutation item needs it before finalizing (if one does, hoist it
> to `Splice.v` instead).

**Tests:** none — pure refactoring. Gate is `dune build` green.

**Docs:** `SpliceProps.v` header (one concern: the splice preservation laws —
the boundary the `NetSig` interface requires).

**Spec:** These are the **laws** (the `NetSig` axioms' concrete proofs, B.1).
They depend on the merged `Splice` module (Rewire mechanism + Splice
construction) + `NetIso`.

> **DESIGN NOTE — A2.6/A2.7 order corrected (2026-12-21).** The Commutation
> section uses `step_intro` (the `step` inductive's constructor), so
> **Commutation depends on Step**. The original plan had A2.6 (Commutation)
> before A2.7 (Step), which would fail (`Commutation.v` couldn't import a
> not-yet-created `Step.v`). Corrected order: extract **Step.v first (A2.6)**,
> then **Commutation.v (A2.7)** (which imports `Step`), then collapse
> `Rewrite.v`.

### A2.6: Extract `Step.v` [done] b155085

**Code:** create `src/INet/Step.v` by **scatter-gather** (A1.5 was skipped, so
the items are NOT a contiguous section): extract the Step items by name from
their two clusters — cluster 1: `step`, `step_pres_wf`, `step_pres_wf_source`,
`step_iso_compat_r`, `step_star`, `step_star_trans`, `step_star_step_iso`,
`step_star_iso`, `is_normal_form`, `normalizes_to`, `is_normalizable`,
`is_strongly_normalizable`, `nf_no_step`, `step_star_step`,
`normalizes_to_of_nf`, `is_normalizable_of_nf`, `pair_disjoint_full`; cluster 2:
`active_pairs_trichotomy`, `step_star_pres_wf`, `star_iso_source`,
`atmost1_to_star_iso`, `star_to_star_iso`, `iso_to_star_iso`,
`star_from_nf_is_refl` — in dependency order. Also extract `is_active_pair_sym`
(used by `active_pairs_trichotomy`) into `Step.v` (or a lower module if other
dependents need it). `Require Import Net. Agent. Splice. SpliceProps. NetIso.`.
Dependents `Require Import Step.`.

**Tests:** none — pure refactoring. Gate is `dune build` green.

**Docs:** `Step.v` header (one concern: the step relation, its closure, normal
forms, the trichotomy).

**Spec:** `Step` depends on `Net`, `Agent`, `Splice`, `SpliceProps`, `NetIso`.
It does NOT depend on `Commutation` (the dependency is one-way: Commutation
depends on Step).

### A2.7: Extract `Commutation.v` + collapse `Rewrite.v` [done] b6e5896

**Code:** create `src/INet/Commutation.v` from the `Section Commutation` block
**plus** the scattered Commutation helpers: `shift`, `comm_map`,
`fresh_id_above_all`, `splice_keep_keeps_fresh`, and the `step_commuting` /
`comb_resolve` / `raw_splice_iso_compat` machinery. (`filter_lookup_kept` is NOT
here — it went to SpliceProps.v in A2.5.) `Require Import Net. Agent. Freshen.
Splice. SpliceProps. Step. NetIso.` (note **Step** — the section uses
`step_intro`). Dependents `Require Import Commutation.`. Then **collapse
`Rewrite.v`**: after all blocks are extracted, `Rewrite.v` should hold only the
`Section RawSpliceIso` block (the WIP model-fix: `sc_wl_char`, `sc_wl_block`,
`wire_block_iso`, `r2_partner_resolves`, `resolve_ho_Some_has_agent`, the
hand-off admits) + `step_iso_compat_l`, `step_star_iso_tail`,
`step_star_iso_trans`. Rename the file's concern in its header to "the
raw-splice isomorphism (WIP model-fix)" — it is the home of the deferred #59 S4
work.

**Tests:** none — pure refactoring. Gate is `dune build` green.

**Docs:** `Commutation.v` header (one concern: the commutation isomorphism
witnesses — `comm_map`, `step_commuting`, the iso-compat laws). `Rewrite.v`
header (now the RawSpliceIso WIP module).

**Spec:**
- `Commutation` is the heaviest module. It carries `step_commuting` (the large
  `comm_map` construction) — the law `NetSig` will abstract (B.1). It depends
  on `Step` (uses `step_intro`). The `shift`/`comm_map` definitions move here
  (they are the commutation machinery, not the splice).
- After A2.7, `Rewrite.v` is the **only** file still carrying admits (the
  deferred #59 S4 work). All other split modules are admit-free.
- `step_iso_compat_l`/`step_star_iso_tail`/`step_star_iso_trans` stay in
  `Rewrite.v` (they are part of the RawSpliceIso WIP, not the Step relation).
  If they are cleanly separable from the WIP, move them to `Step.v` instead —
  decide by whether they reference the WIP lemmas.

---

## Phase B — the representation-independent math layer

Goal: introduce the three-layer design (the issue's "component-law-first
representation" principle, applied to the math layer). **Every subtask ends with
`dune build` green.**

> **Confluence-scope decision (user, 2026-12-21).** The `diamond`/`confluence`/
> `nf_unique` theorems do not exist yet in the concrete development — they are
> the deferred #59 S4 work (blocked on the `sc_wl_block` hand-off-terminal wire
> defect). Per the user's decision, `MakeMath` **states** all four theorems
> (trichotomy, diamond, confluence, nf_unique) over `NetSig`, **proves** the
> trichotomy, and carries the other three as `Admitted` (the deferral). This
> **introduces 3 new `Admitted`s** in `MakeMath.v` — a deliberate, user-approved
> deviation from the issue's "no new Admitted/Admit/Abort" criterion, so that the
> math layer has its complete structure now and the three proofs are filled in
> (over the interface) when #59 S4 completes. The concrete confluence-support
> lemmas (trichotomy, step/iso-compat, splice-preservation, star-iso closure)
> are **reused as the law proofs** (moved/re-homed, not re-proved).

### B.1: Create `NetSig.v` (the interface) [done] c96a9d3

> **DESIGN NOTE — interface shape corrected (user, 2026-12-21).** The originally
> prescribed `Module Type` was too minimal: 6 of the 10 concrete laws name
> projections a representation-independent interface must not expose
> (`has_agent`/`agent_label`, the iso's `ni_map`, the rule structure
> `ru_lhs`/`ru_rhs`/`ru_conn`/`conn_valid`), and `splice_pres_agent` is a
> list/permutation invariant that cannot abstract at all. Investigation of what
> the **math theorems actually consume** showed the interface can be both
> abstract and complete for all 4 theorems:
> - The **trichotomy** (the one proved theorem) needs only `pair_disjoint` +
>   `is_active_pair_sym` (`pair_disjoint_full` is derivable from `pair_disjoint`).
> - `step_commuting`'s *type* is already abstract (`net_iso` between the two
>   double-splices); the concrete projections are needed to *build* the witness
>   (B.3), not to *state* the law.
> - `splice_pres_agent` (list/permutation) and `splice_pres_label`
>   (agent-label) are **representation-specific invariants, not math laws** —
>   they stay in the concrete module.
>
> **Decision (user-approved): the FULL ABSTRACT INTERFACE** — carry the abstract
> structure + the 7 laws the 4 theorems consume, stated as abstractly as
> possible. Add `iso_map` (the iso's renaming) and `fires` (an abstract
> orientation/validity predicate replacing the concrete rule projections). Drop
> `splice_pres_agent`/`splice_pres_label`. `splice_iso_compat`/`has_agent` are
> NOT included now (confluence-support, needed only when the Admitted confluence
> theorems are filled in — add then if needed).

**Code:** new `src/INet/NetSig.v` — `Module Type NetSig` carrying:
- **Parameters:** `A : Type`, `Ar : A -> nat`, `Net : Type`, `id : Type`,
  `port : Type`, `Rule : Type` (opaque).
- **Structural predicates:** `well_formed : Net -> Prop`,
  `is_active_pair : Net -> id -> id -> Prop`, `net_iso : Net -> Net -> Type`,
  `iso_map : forall N1 N2, net_iso N1 N2 -> id -> id` (the renaming — NEW),
  `fires : Net -> id -> id -> Rule -> Prop` (abstract orientation/validity —
  NEW; the concrete instance, B.3, defines it as `well_formed (ru_rhs r) /\
  conn_valid ... (ru_conn r) /\ agent_label N a = Some (fst (ru_lhs r)) /\ ...`).
- **Operations:** `splice : Net -> id -> id -> Rule -> Net`,
  `step : Net -> Net -> Prop`.
- **Laws (Axioms — the instance, B.3, discharges each by `exact`-ing the
  concrete lemma, unpacking `fires`/`iso_map` as needed):**
  - `pair_disjoint` ← `Net.pair_disjoint`.
  - `is_active_pair_sym` ← `Step.is_active_pair_sym` (NEW).
  - `step_pres_wf` ← `Step.step_pres_wf`.
  - `step_preserves_pair` ← `SpliceProps.step_preserves_pair` (uses `iso_map`).
  - `splice_pres_pair` ← `SpliceProps.raw_splice_pres_pair`.
  - `splice_wf` ← `SpliceProps.raw_splice_wf` (uses `fires`).
  - `step_commuting` ← the abstract statement that the two double-splices of
    disjoint pairs are isomorphic: `net_iso (splice (splice N a b r1) c d r2)
    (splice (splice N c d r2) a b r1)`, with `fires N a b r1 -> fires N c d r2`
    preconditions (the concrete witness is `Commutation.step_commuting`).
- **Condition (Parameter, NOT a law):** `orientation_symmetric` — gates the
  confluence theorems (the swapped-orientation subcase); unused until B.2.
- **Dropped (representation-specific, stay concrete):** `splice_pres_agent`
  (list/permutation), `splice_pres_label` (agent-label), `splice_iso_compat`
  (confluence-support; add with `has_agent` when the confluence theorems are
  filled in).

**Tests:** none — the interface is a module type (no proofs). Gate is
`dune build` green (the module type checks).

**Docs:** `NetSig.v` header (one concern: the representation-independent net
interface — the laws the math theorems require). Cross-reference the concrete
lemma each law is lifted from, and note the `fires`/`iso_map` abstractions.

**Spec:**
- `NetSig` is **self-contained** (no `Agent`/`Net`/`Splice` dependency) — the
  laws reference only the interface's own components (`Net`/`id`/`port`/`Rule`/
  `well_formed`/`is_active_pair`/`net_iso`/`iso_map`/`splice`/`step`/`fires`).
- The laws are `Axiom`s in the module type (the instance provides the proofs).
- **Ground every law signature via `rocq_query`** on the concrete lemma before
  writing the `Axiom` — a law whose statement does not match the concrete lemma
  (modulo the `fires`/`iso_map` abstraction) is caught here (B.3 must discharge
  it by `exact`-ing the concrete lemma).
- `step_commuting` is stated as the abstract `net_iso` between double-splices
  (NOT the concrete witness type) — the double-splice is
  `splice (splice N a b r1) c d r2` (the second splice reuses the original
  `c d` ids; `splice` handles freshening internally).

### B.2: Build `MakeMath.v` (the math functor) [done] c3e5a00

**Code:** new `src/INet/MakeMath.v` — `Module MakeMath (M : NetSig)` proving,
using only the `M` laws (no lists, `Nat.eqb`, or `comm_map`):
- `active_pairs_trichotomy` — **PROVED** over the interface (the concrete proof
  is `Step.active_pairs_trichotomy`, 10924; generalize it over `M`).
- `diamond` — **STATED** (the one-step diamond:
  `forall N N1 N2, step N N1 -> step N N2 -> { M : Net & step_star_iso N1 M *
  step_star_iso N2 M }`, with `step`/`step_star_iso`/`net_iso` the interface
  versions). **PROVED in B.2b** (was `Admitted`, the #59 S4 deferral).
- `confluence` — **STATED** (the full confluence, from `diamond`).
  **PROVED in B.2b.**
- `nf_unique` — **STATED** (unique normal forms, from `confluence`).
  **PROVED in B.2b.**

**Tests:** the trichotomy proof checks; the three confluence theorems are
declared here and **proved in B.2b**. Gate is `dune build` green.

**Docs:** `MakeMath.v` header (one concern: the representation-independent math
core — proved once over the interface). Mark the three `Admitted` theorems with
a comment pointing to the #59 S4 deferral (the `sc_wl_block` defect).

**Spec:**
- `MakeMath` depends on `NetSig` only. It **never** references lists, `Nat.eqb`,
  or `comm_map` — that is the whole point (the math is representation-
  independent). If a proof step needs a list-specific fact, STOP and report
  Blocked (it indicates a law is missing from `NetSig`).
- The trichotomy proof is the concrete `Step.active_pairs_trichotomy`
  generalized: it consumes `M.pair_disjoint` + `M.is_active_pair_sym` + a
  derived `pair_disjoint_full` (proved in MakeMath from `M.pair_disjoint` alone)
  + `classic` (import `Stdlib.Logic.Classical`). It does NOT use
  `splice_pres_pair`/`step_preserves_pair` (those are for the diamond, not the
  trichotomy). Ground the concrete proof's structure via `rocq_query` and
  replay it over `M`.
- The three `Admitted` theorems are the user-approved deferral (see the
  Confluence-scope decision above). Their statements are the interface versions
  of the (future) concrete theorems.

### B.2b: Prove the 3 confluence theorems in `MakeMath.v` [done]

> **NEW (2026-12-21).** The three confluence theorems that B.2 left `Admitted`
> (the user-approved #59 S4 deferral) are now **proved** over the `NetSig`
> interface. This is the pure-math core of the task: it works ONLY over the
> `M : NetSig` interface (no lists, `Nat.eqb`, `comm_map`, or concrete INet
> modules). It is INDEPENDENT of B.3 (the concrete instance) — it needs only
> the finalized interface (B.1b).

**Code:** `src/INet/MakeMath.v` — replace each `Admitted.` on `diamond`,
`confluence`, `nf_unique` with a real proof. The interface (B.1b) supplies the
principles the proofs need: `step_decomp` (destruct a step to get the fired
rule + pair + iso witness), `step_intro` (build a step from a firing splice),
`step_iso_compat_l` (transfer a step across a source iso), `net_iso_refl`/
`sym`/`trans` (iso is an equivalence), `fires_deterministic` (the fired rule is
unique per physical pair), `fires_swapped_symmetric` + `orientation_symmetric_
swap` (the swapped-orientation subcase), `splice_pres_fires` (a disjoint pair
still fires after a splice).

**Proof structure** (the **parallel-moves / standardization** route — the naive
confluence-from-diamond induction on the two `step_star` sequences is
CIRCULAR, documented in `MakeMath.v`):
- **`diamond`** [Qed]: `step_decomp` both steps, trichotomy on `(a,b)`/`(c,d)`
  (same / swapped / disjoint); same+swapped by `fires_deterministic` (+
  `orientation_symmetric_swap`), disjoint by `step_commuting`.
- **`confluence`** [Qed]: via the **parallel-move** relation
  `par_move S N P` (fire the mark `S` — a list of pairwise-disjoint active
  pairs — from `N` to `P`, landing on the EXACT splice at each step). Core
  lemmas: `par_move_to_star` / `step_is_par_move` (bridges),
  `par_move_disjoint_from_spliced` (the "killing" invariant),
  `par_move_iso_transport` (carry a mark across an iso, existential target),
  `par_move_step_slide` [Qed] (one step commutes past a parallel move — the
  paving step; the WEAK form, no disjointness side-condition — a shared pair
  already in the mark is simply dropped), `par_move_merge` [Qed] (two parallel
  moves from `N` have a common reduct — the KEY lemma; induction on the first
  mark, trichotomy on the heads: same / swapped / disjoint), and
  `step_star_to_par_move` [Qed] (standardization: any `step_star` is a
  `par_move` up to iso). `confluence` then lifts the two `step_star_iso` to
  `par_move`s via `step_star_to_par_move`, merges, and repacks via
  `step_star_iso_compat_source`.
- **`nf_unique`** [Qed]: from `confluence` + `is_normal_form`.

#### Proof Plan (parallel-moves / standardization route — Phase 2 synthesis)

- **Final statements:**
  - `par_move_merge (N P1) (Hwf) (S1) (H1 : par_move S1 N P1) : forall (P2) (S2) (H2 : par_move S2 N P2), { P & step_star_iso P1 P * step_star_iso P2 P }` (the KEY lemma).
  - `confluence (N N1 N2) (Hwf) (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) : { P & step_star_iso N1 P * step_star_iso N2 P }`.
- **Lemma decomposition (final, ordered):**
  1. `par_move` (inductive, exact-splice mark) — DONE.
  2. `par_move_to_star` / `step_is_par_move` (bridges) — DONE.
  3. `par_move_disjoint_from_spliced` (the "killing" invariant) — DONE.
  4. `par_move_iso_transport` (carry a mark across an iso, existential target) — DONE.
  5. `par_move_step_slide` (one step commutes past a parallel move — the paving step; WEAK form, no disjointness side-condition) — DONE.
  6. `par_move_merge` (two parallel moves from `N` have a common reduct) — DONE.
  7. `step_star_to_par_move` (standardization: any `step_star` is a `par_move` up to iso) — DONE.
  8. `confluence` (lift two `step_star_iso` to `par_move`s, merge, repack) — DONE.
- **Dependency graph:** 1 → 2 → {3, 4} → {5, 7}; 5 → 6; {6, 7} → 8.
- **Independent groups:** all DONE. The merge (6) was the single hard core; per the proof-phase exception the parent drove it directly (3 prior subagent attempts on this proof failed). `step_star_to_par_move` (7) and `confluence` (8) followed mechanically from the merge.
- **Per-lemma strategy:**
  - `par_move_merge`: induction on `H1` (the `S1` mark); `intros P2 S2 H2`; `destruct H2` (nil / cons); head trichotomy via `M.pair_case_exists` (same / swapped / disjoint). *Same*: `fires_deterministic` + IH. *Swapped*: `fires_deterministic` + `orientation_symmetric_swap` + `par_move_iso_transport` + IH. *Disjoint*: the crux (below).
  - `confluence`: destruct the two `step_star_iso` sigs; lift each to a `par_move` via `step_star_to_par_move` (standardization); apply `par_move_merge`; repack via `step_star_iso_compat_source` (transport the merged `step_star` back across the source iso).
- **The disjoint-case crux (tail-collision):** in the disjoint-heads case, `(a,b)` [head of `S1`] may be a *shared* pair sitting in `S2'` [tail of `S2`], so `(a,b)` is not guaranteed disjoint from all of `S2` and `par_move_step_slide` cannot be applied directly. The common reduct is the net reached by firing the **union** of the two marks; the proof must fire the shared pair once. **RESOLVED** by the WEAK `par_move_step_slide` (no disjointness side-condition): a shared pair already in the mark is simply dropped and handled by the induction, so the slide applies unconditionally.
- **Rejected alternatives (and why):**
  - Naive confluence-from-diamond induction on the two `step_star` sequences — CIRCULAR (the IH is ill-typed; documented in `MakeMath.v`).
  - Sum / lexicographic measure double induction — CIRCULAR (unbounded glue in a non-terminating system; analysis-3).
  - Well-founded merge weight on a separate measure — the `par_move` mark already tracks the fired pairs, so the structural induction on the mark is the weight; no separate well-founded relation needed.

**Interface extension (recorded deviation from "interface is FIXED").** The
parallel-moves route required five laws absent from the B.1b interface, all
added to `NetSig.v` (committed `cfc777d`) and each discharged concretely by
B.3: `splice_iso_compat` (a single splice commutes with a source iso — the
missing law flagged by the analysts; discharger `Rewrite.raw_splice_iso_compat`),
`splice_kills_pair` (a splice removes the fired pair),
`splice_preserves_killing` (killing is stable under a disjoint splice — the
"killing invariant" the step-slide induction relies on),
`net_iso_pres_active_pair` (an iso preserves active pairs),
`net_iso_pres_fires` (an iso preserves firing).

**Tests:** the three theorems are `Qed`. Gate is `dune build` green.

**Spec:**
- **Pure math only**: the proofs use ONLY `M.*` interface components + the
  local `step_star`/`step_star_iso`/`is_normal_form`/`par_move` definitions. NO
  lists, `Nat.eqb`, `comm_map`, or concrete INet modules.
- **Interface extension recorded**: the five laws above were added to
  `NetSig.v` — a deliberate, recorded deviation from the original "interface is
  FIXED" constraint. Each is discharged concretely by B.3, so the interface
  stays faithful; no theorem statement was weakened.
- Do NOT touch `ListNet.v` (B.3 owns it).

### B.3: Assemble `ListNet.v` (the concrete instance) [done] aa52fff

> **DESIGN NOTE — confluence invariant restructured (2026-12-22).** B.3 hit a
> BLOCKING finding: `splice_preserves_killing` (NetSig.v:185) is UNSOUND for
> the concrete model (fully-proved counterexample — a pure-wire rule splice
> materializes a new main--main link between retained agents, creating an
> active pair absent from the source net). The confluence induction step
> (`par_move_disjoint_from_spliced`, MakeMath.v:602-625) depends on this axiom
> to maintain the invariant "no active pair touches `(a',b')`" through the
> tail mark — but that invariant is NOT splice-stable. **User decision
> (verbatim): "Restructure confluence invariant (Recommended)".** The fix:
> replace the weak invariant with a STRONGER, splice-stable one — "no agent of
> the current net has id `a'` or `b'`" (the "permanently dead" property, which
> holds because fresh ids are minted strictly above the pre-splice net's max
> agent id). This extends the interface (`has_agent`, `splice_reachable`,
> `splice_ids_dead`) and removes the false axiom. See the Design Notes section
> "B.3 BLOCKED (confluence invariant unsound, 2026-12-22)" for the full
> finding, counterexample, and design.
>
> **DESIGN NOTE — scope reduced (2026-12-21).** Grep verified that **no module
> outside `INet` uses the concrete math theorems** (`active_pairs_trichotomy`,
> `step_commuting`, `raw_splice_iso_compat`, `step_iso_compat_*`,
> `step_star_iso_*`, `pair_disjoint_full` — all "only INet"). So the
> "re-point dependents" step is **unnecessary** (no dependents), and the
> "delete concrete theorems" step is **deferred** (the concrete theorems are
> concrete theorems, potentially used within `INet`; the duplication with the
> abstract `MakeMath` theorems is acceptable — the concrete one is a concrete
> theorem, the abstract one is the math theorem). B.3 is therefore just: create
> the instance + `ListMath`, verify it checks.
>
> **The instance is a FUNCTOR over a PARAMETER MODULE** packaging `(A, S)`:
> Coq modules cannot be parameterized by values (`Module ListNet (A : Type)
> (S : System A)` is ill-formed — `Type` / `System A` are not module types) and
> cannot live in a Section. So we package the concrete parameters in a module
> `NetParam` (`Parameter A : Type; Parameter S : System A`) and make `ListNet`
> a functor over it: `Module ListNet (P : NetParam) : NetSig`, with
> `Ar := sys_arity P.S`. `System` is a `Record` (Agent.v), so it packages
> cleanly as a module parameter.

**Code:** new `src/INet/ListNet.v` — `Module Type NetParam` (packaging
`A : Type` + `S : System A`) + `Module ListNet (P : NetParam) : NetSig` (the
concrete instance) + `Module ListMath (P : NetParam) := MakeMath (ListNet P).`.
- **Instance fields:** `A := P.A`, `Ar := sys_arity P.S`, `Net := Net P.A`,
  `id := nat`, `port := port_ref`, `Rule := Rule P.A`,
  `well_formed := fun N => well_formed P.A Ar N`,
  `is_active_pair := fun N a b => is_active_pair P.A Ar N a b`,
  `net_iso := fun N1 N2 => net_iso P.A Ar N1 N2`,
  `iso_map := fun N1 N2 Hiso x => ni_map Hiso x`,
  `fires := fun N a b r => well_formed P.A Ar (ru_rhs r) /\ conn_valid Ar
  (ru_lhs r) (ru_rhs r) (ru_conn r) /\ agent_label P.A N a = Some (fst (ru_lhs r))
  /\ agent_label P.A N b = Some (snd (ru_lhs r))`,
  `splice := fun N a b r => raw_splice P.A Ar N a b r`,
  `step := fun N N' => Step.step P.A P.S N N'`.
- **Law proofs:** each `NetSig` law is discharged by `exact`-ing the concrete
  lemma (grounded in B.1), unpacking `fires`/`iso_map` as needed:
  - *Original 7:* `pair_disjoint` by `Net.pair_disjoint`, `is_active_pair_sym`
    by `Step.is_active_pair_sym`, `step_pres_wf` by `Step.step_pres_wf`,
    `step_preserves_pair` by `SpliceProps.step_preserves_pair`,
    `splice_pres_pair` by `SpliceProps.raw_splice_pres_pair`, `splice_wf` by
    `SpliceProps.raw_splice_wf`, `step_commuting` by the
    `Commutation.step_commuting` witness.
  - *Confluence-support 9 (B.1b):* `net_iso_refl`/`sym`/`trans` by
    `NetIso.net_iso_reflexive`/`symmetric`/`transitive`; `step_intro` by
    `Step.step_intro`; `step_iso_compat_l` by `Rewrite.step_iso_compat_l`;
    `step_decomp` by destructing the concrete `Step.step` and reconstructing;
    `fires_deterministic` from `sys_rules` being a function of the pair's
    labels (symmetric in the pair); `fires_swapped_symmetric` (a rule firing at
    both orientations has a symmetric LHS); `orientation_symmetric_swap`
    (splicing a symmetric-LHS rule at `(a,b)` ≅ at `(b,a)`); `splice_pres_fires`
    (a disjoint pair still fires after a splice).
- **`orientation_symmetric`** is the REAL condition (not a placeholder):
  `fun r => fst (ru_lhs r) = snd (ru_lhs r)`. The confluence theorems (B.2b)
  use it via `fires_swapped_symmetric` + `orientation_symmetric_swap`, so the
  instance must define it concretely and discharge those two axioms.

**Tests:** `ListNet : NetSig` checks (every law discharged); `ListMath` is
inhabited. Gate is `dune build` green.

**Docs:** `ListNet.v` header (one concern: the concrete list instance of
`NetSig` — assembles the split modules and discharges the laws). Note the
`fires`/`iso_map` definitions and the functor shape.

**Spec:**
- `ListNet` depends on all the concrete modules (`Net`, `Agent`, `NetIso`,
  `Freshen`, `Splice`, `SpliceProps`, `Commutation`, `Step`) + `NetSig`. It is
  the LEAF of the INet stack.
- **No re-pointing / no deletion** (see the design note): no external module
  uses the concrete math theorems, so there are no dependents to re-point, and
  the concrete theorems are kept (the duplication with the abstract `MakeMath`
  theorems is acceptable — the concrete one is a concrete theorem, the abstract
  one is the math theorem).
- `INet` still does not depend on `Arch` (verify the dependency direction).

### B.4: Docs + quality gate

**Code:** none (documentation + gate only).

**Tests:** the full quality gate: `dune build` green, `rocqchk` passes,
`dune build @doc` passes.

**Docs:**
- `docs/design.md`: record the decision (the three-layer design, the
  representation-independent math layer) and the new module layout (replace the
  old `Agent.v`/`Net.v`/`Rewrite.v` layout in the "Target module layout" section
  with the adapted 12-module layout). Note that the three confluence theorems
  (diamond/confluence/nf_unique) are now **proved** over the interface (B.2b),
  and that `ListNet` is a functor over a parameter module (Coq modules cannot
  take value parameters).
- Module headers: verify every split module's header states its single concern
  and cross-references its dependencies (the `documentation` skill).
- `docs/design.md` "INet encoding (task #9)": note the model is wire-free (wires
  are `ru_conn` RHS-interface connections, #59) and that the math layer is now
  representation-independent (#69).

**Spec:**
- The quality gate MUST pass (the `quality-gates` skill). If BLOCKED, fix every
  failure and re-run until PASS.
- This is the **last** subtask: the commit carries `Closes #69`.

---

## Context for subagents (accumulated digest)

- **Build gate:** `dune build` (Rocq 9.3). A checked proof is the verification;
  no separate test run. `rocqchk` is the independent re-check (the quality gate).
  See the `build` skill for exact commands.
- **Proof method:** rocq-mcp is the ONLY proving/investigation method
  (`rocq_start`/`rocq_check`/`rocq_step_multi`/`rocq_query`/`rocq_toc`/
  `rocq_assumptions`). `dune build` is the final gate, never a debugger. Run
  `rocq_health` once per session before `.v` work. See the `proving` skill.
- **This is a REFACTOR + a proof task.** A1/A2 are pure reorganization /
  extraction — items move **verbatim**, no statement changes. A statement change
  is a red flag (STOP and report). B.1 is a module type (no proofs); B.1b
  finalizes the interface (adds the 9 confluence-support axioms, `bfaa8af`);
  B.2 proves the trichotomy over the interface and states the three confluence
  theorems; **B.2b PROVES the three confluence theorems** (diamond/confluence/
  nf_unique) over the interface — the real proof content of #69; B.3 discharges
  all 16 interface laws (7 original + 9 confluence-support) by `exact`-ing the
  concrete lemmas, with `orientation_symmetric := fun r => fst (ru_lhs r) = snd
  (ru_lhs r)`.
- **State (2026-12-23):** B.1–B.3 all done. The 3 confluence theorems
  (diamond/confluence/nf_unique) are **proved** over the interface (`MakeMath.v`,
  B.2b); the concrete `ListNet.v` instance discharges all 16 laws, including the
  last crux `orientation_symmetric_swap` (the links subgoal, proved via the
  σ-invariance of the splice machinery — `aa52fff`). Only B.4 (docs + quality
  gate) remains.
- **The admits move with their host lemma.** The 5 `Admitted.` + 13 `admit.` in
  `Rewrite.v` (the deferred #59 S4 work) are never touched; they end up in
  `Rewrite.v` (the RawSpliceIso WIP module) after A2.7. Do NOT remove or weaken
  them.
- **`lia`/`nia` pitfall:** cannot reduce a `max`-defined term or `Nat.ltb`/`leb`;
  keep `max` opaque and use explicit bound lemmas; convert `ltb`/`leb` via
  `Nat.ltb_lt`/`Nat.leb_gt`.
- **`In` is a Fixpoint:** use `In_map`, `in_app`, `in_or_app`, etc.
- **`net_iso` is explicit:** an isomorphism is a witness to exhibit (a
  `Permutation`-based record), not a canonicalization function.
- **`mk_link` is a defined constant** (canonical link orientation); use
  `mk_link_img` in proofs, not `unfold mk_link`.
- **Rocq 9.3 bullets:** only `-`, `+`, `*` (no `•`).
- **Commit format:** `<type>(69-S<n>): <imperative summary>` + detailed body;
  exactly one subtask id per commit; `Closes #69` as a standalone line on the
  LAST subtask's commit (B.4).
- **Mirror the plan:** after marking a subtask done, post the updated plan to
  the #69 issue (first line `<!-- detailed-plan -->`).

---

## Design Notes (carried from #59 — the deferred model defect)

### The `sc_wl_block` hand-off-terminal wire defect (BLOCKING for #59 S4, carried by #69)

**Status:** BLOCKING for the confluence re-establishment (#59 S4). #69 refactors
**around** it — the defect and its admits move with the RawSpliceIso WIP module
(A2.7). The model fix is #59 S4 work, deferred.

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
hand-offs), so the r1 wire is never materialized. In `sc_N1` the same component
materializes (hand-off already freshened). Length equation fails: `1 ≠ 0`. No
renaming repairs a missing element.

**Root cause.** `resolve_wire_endpoint`: when the far endpoint `e` is a bound
port that is NOT wire-bound (i.e. a **hand-off** port), `wire_partner_of`
returns `None` and the resolution dies. Per the user guidance (wires are
RHS-only primitives materialized into direct port-to-port links), the resolution
should instead continue to the **freshened port** the hand-off targets. Same
*kind* of defect #59 S3 fixed (transitive wire resolution), but for the
hand-off case.

**Remaining work (actionable, for #59 S4 in the refactored modules):** make the
wire resolution follow hand-offs to the freshened port (changes `raw_splice`
semantics — re-check `raw_splice_wf` + the single-splice theorems); then re-prove
`sc_wl_block` + the confluence theorems; then fill in the three `Admitted`
theorems in `MakeMath` (B.2) over the interface.

**Admitted goals (persist through #69, move to the RawSpliceIso WIP module):**
`r2_partner_resolves`, `sc_wl_char` (ends `Admitted.`), 4 freshened-case admits
in `wire_block_iso`, 1 in `resolve_ho_Some_has_agent`, 3 hand-off
contradiction admits. Plus the 3 `Admitted` confluence theorems in `MakeMath`
(B.2, user-approved).

---

## Design Notes — B.1 BLOCKED (interface shape, 2026-12-21)

### Correct Design
`NetSig` (module type) is the representation-independent net interface: the
laws the math theorems (trichotomy, diamond, confluence, nf_unique) require.
The `ListNet` instance (B.3) discharges each law by `exact`-ing the concrete
lemma it is lifted from. The prescribed interface carries: Parameters `A`,
`Ar`, `Net`, `id`, `port`, `Rule`; predicates `well_formed`, `is_active_pair`,
`net_iso`; operations `splice`, `step`; and 10 laws (9 `Axiom`s + the
`orientation_symmetric` condition).

### Blocked Subtasks
**B.1** (Extract `NetSig.v`). The prescribed interface shape cannot carry 6 of
the 10 laws: their concrete statements reference structure that is not part of
the prescribed interface — and for two of them the reference is to a
list-specific type that does not abstract at all.

### Root Causes
Every law signature was grounded from its concrete lemma (source read of each
statement + `rocq_query` `Print`/`Check` on the section-local results
`step_commuting` / `raw_splice_iso_compat` and the supporting definitions).
The concrete statements reference the following, **none of which is in the
prescribed interface**:

- `has_agent : forall A, Net A -> nat -> Prop`
- `agent_label : forall A, Net A -> nat -> option A`
- `ni_map : net_iso A Ar N1 N2 -> nat -> nat` (the iso's map)
- `ru_lhs : Rule A -> A * A`
- `ru_rhs : Rule A -> Net A`
- `ru_conn : Rule A -> list (connection A)` — **LIST-specific**
- `conn_valid : forall A, (A -> nat) -> A * A -> Net A -> list (connection A) -> Prop` — **LIST-specific**
- `nt_agents : Net A -> list (nat * A)` — **LIST-specific**
- `fresh_id : A -> Net A -> nat -> nat`

Per-law grounding (✓ = generalizes cleanly over the prescribed interface):

| Law | Concrete lemma | Obstacle (concrete structure the statement needs) |
|---|---|---|
| `pair_disjoint` | `Net.pair_disjoint` | ✓ none |
| `splice_pres_pair` | `SpliceProps.raw_splice_pres_pair` | ✓ none |
| `step_pres_wf` | `Step.step_pres_wf` | ✓ none |
| `splice_pres_label` | `SpliceProps.raw_splice_pres_label` | `has_agent`, `agent_label` |
| `splice_pres_agent` | `SpliceProps.raw_splice_pres_agent` | `nt_agents` (list), `fresh_id`, `ru_rhs`, `Permutation`/`filter`/`map` — **cannot abstract** |
| `step_preserves_pair` | `SpliceProps.step_preserves_pair` | `ni_map` (the iso's map) |
| `splice_iso_compat` | `Rewrite.raw_splice_iso_compat` | `has_agent`, `ni_map` |
| `splice_wf` | `SpliceProps.raw_splice_wf` | `agent_label`, `ru_lhs`, `ru_rhs`, `ru_conn` (list), `conn_valid` (list) |
| `step_commuting` | `Commutation.step_commuting` | `agent_label`, `ru_lhs`, `ru_rhs`, `ru_conn` (list), `conn_valid` (list) |

Note: `step_preserves_pair` is consumed by the trichotomy (B.2), so even a
minimal interface needs `ni_map` exposed. The interface as prescribed is
therefore missing at least `iso_map`, and carrying the full law set would also
require `has_agent`/`agent_label` (from `Net`), the rule structure
`ru_lhs`/`ru_rhs`/`ru_conn`/`conn_valid` (from `Agent`), and — for
`splice_pres_agent` — the list-specific `nt_agents`/`fresh_id`. That breaks the
self-contained / representation-independent goal.

### Approaches Tried
- Grounded all 10 law signatures from the concrete lemmas (source read of each
  statement; `rocq_query` `Print` on `Commutation.step_commuting` and
  `Rewrite.raw_splice_iso_compat` for their full section-generalized types;
  `rocq_query` `Check` on `ni_map`, `agent_label`, `has_agent`, `ru_lhs`,
  `ru_rhs`, `ru_conn`, `conn_valid`).
- Matched each grounded statement against the prescribed interface shape.
  3 fit; 6 do not. No `.v` file was created (working tree clean).

### Remaining Work (design decision for the parent / user)
The interface needs a different shape. Candidate options:
- **Option A — expand the interface** to carry all 10 laws: add
  `has_agent : Net -> id -> Prop`, `agent_label : Net -> id -> option A`,
  `iso_map : forall N1 N2, net_iso N1 N2 -> id -> id`,
  `rule_lhs : Rule -> A * A`, `rule_rhs : Rule -> Net`,
  `rule_conn : Rule -> list connection` (+ a `connection` type),
  `conn_valid : A * A -> Net -> list connection -> Prop`,
  `agents : Net -> list (id * A)`, `fresh : Net -> id -> id`, and an `id`
  equality test (the concrete uses `Nat.eqb`). Carries all laws but makes the
  interface substantially more concrete (less representation-independent) and
  dependent on `Agent`/`Net`/`NetIso`.
- **Option B — reduce the law set** to only what the math theorems consume
  (`pair_disjoint`, `splice_pres_pair`, `step_preserves_pair`, `step_pres_wf`),
  dropping `splice_pres_agent` / `splice_pres_label` / `splice_wf` /
  `splice_iso_compat` / `step_commuting`. Keeps the interface minimal, but
  still needs `iso_map` (for `step_preserves_pair`), and the dropped laws are
  not carried.
- **Option C — middle ground**: carry the math-consumed laws plus a minimal
  supporting structure (e.g. add only `iso_map`, and re-state
  `splice_pres_label`/`splice_wf`/`step_commuting`/`splice_iso_compat` in terms
  of a smaller set of abstract predicates if possible).

### Admitted Goals
None introduced (no `.v` file created; working tree clean).

## Design Notes — B.3 BLOCKED (confluence invariant unsound, 2026-12-22)

### The `splice_preserves_killing` unsoundness (BLOCKING for B.3)

- **Finding:** `splice_preserves_killing` (NetSig.v:185) is UNSOUND for the
  concrete model. The axiom claims: if no active pair of `N` touches `(a,b)`,
  and `(c,d)` is an active pair of `N` firing rule `s`, then splicing `(c,d)`
  leaves `(a,b)` absent (no active pair of the result touches `(a,b)`).
- **Counterexample (fully proved in the rocq-mcp session, state 7268):**
  - Net `N0` (4 agents, all arity 1): agents `0,1,2,3` (labels `0,0,2,3`);
    links `(2,0)–(3,0)` [the active pair to splice], `(2,1)–(0,0)`,
    `(3,1)–(1,0)` [wire-boundary links].
  - Rule `r0` (pure wire): LHS `(2,3)`, empty RHS, one wire joining boundary
    positions 0 and 1.
  - The splice of `(2,3)` with `r0` removes agents `2,3`, drops the two
    wire-boundary links, and the rule's wire **materializes a new link between
    their far endpoints `(0,0)` and `(1,0)`** — creating a brand-new active
    pair `(0,1)` among *retained* agents.
  - All four hypotheses hold (instantiated `a=0, b=4, c=2, d=3, s=r0`):
    `well_formed N0` ✓, no active pair of `N0` touches `0`/`4` ✓ (only active
    pair is `(2,3)`), `(2,3)` active in `N0` ✓, `r0` fires at `(2,3)` ✓ (under
    a valid `System S0`). The conclusion FAILS: `splice_ap` proves `(0,1)` IS
    active in the splice, and `0 = a`.
  - The refutation is a checked lemma: `counterexample : ~(the law)`.
- **Impact:** B.3 is blocked (it must discharge `splice_preserves_killing` for
  the concrete instance, which is impossible — the law is false). B.2b's
  confluence is unsound: `par_move_disjoint_from_spliced` (MakeMath.v:602-625)
  uses this axiom as its induction step to propagate the invariant "no active
  pair touches `(a',b')`" through a parallel move. The base case
  (`splice_kills_pair`) is fine, but the induction step is exactly the false
  claim. The confluence theorem "checks" only because the axiom is assumed.
- **Root cause:** the law's reasoning ("the splice adds only fresh agents")
  ignores that **wire materialization can create active pairs among retained
  agents**. The invariant "no active pair touches `(a',b')`" is NOT
  splice-stable.

### User decision (verbatim)

> [USER GUIDANCE]: "Restructure confluence invariant (Recommended)"

### Design: replace the weak invariant with a splice-stable one

The weak invariant "no active pair of the current net touches `(a',b')`" is
NOT splice-stable (a wire-rule splice can create a new active pair among
retained agents that touches `(a',b')`).

The fix: replace it with a STRONGER, splice-stable invariant: **"no agent of
the current net has id `a'` or `b'`"**. This IS splice-stable, because fresh
ids are minted strictly above the pre-splice net's max agent id (and `a',b'`
≤ that max, being agents of the pre-splice net). So `a',b'` are "permanently
dead" after the splice: no future net in the derivation can have an agent with
id `a'` or `b'`.

**Interface changes (NetSig.v):**
1. Add `has_agent : Net -> id -> Prop` (a predicate for "a is an agent of N").
2. Add a `splice_reachable : Net -> Net -> Prop` inductive (captures "reachable
   by a sequence of exact splices").
3. Add a `splice_ids_dead` law: after splicing `(a,b)` from `N` (where `a,b`
   are agents of `N`), no agent of any net reached from the result (by a
   sequence of exact splices) has id `a` or `b`.
4. REMOVE the false axiom `splice_preserves_killing`.

**MakeMath.v changes:**
- Replace `par_move_disjoint_from_spliced`'s use of `splice_preserves_killing`
  with a proof using `splice_ids_dead`. The new invariant is "no agent of the
  current net has id `a'` or `b'`", maintained by induction on the mark using
  `splice_ids_dead`.

**ListNet.v changes:**
- Discharge the new `has_agent` parameter (by the concrete `has_agent`).
- Discharge the new `splice_ids_dead` law (by the concrete fresh-id argument:
  fresh ids are strictly above the pre-splice net's max agent id).
- Remove the `Admitted` `splice_preserves_killing`.

### The `splice_ids_dead` unsoundness (BLOCKING — second counterexample, 2026-12-22)

- **Finding:** the "permanently dead" invariant (`splice_ids_dead`) is ALSO
  UNSOUND for the concrete model. The design above assumed it is splice-stable
  because "fresh ids are minted strictly above the pre-splice net's max agent
  id, and `a',b'` ≤ that max". This is FALSE: the max agent id can DECREASE
  under a splice (when the fired pair includes the max agent and the rule's
  RHS is empty), so a LATER splice can re-mint a previously-dead id.
- **Counterexample (fully computed in the rocq-mcp session, state 7483):**
  - Label type `unit`, arity 1. Net `N0`: agents `0,1,2,3`; links
    `(2,0)–(3,0)` [active pair spliced first], `(0,0)–(1,0)` [preserved].
  - `r_empty`: LHS `(·,·)`, empty RHS. `s_one`: LHS `(·,·)`, RHS one agent id `0`.
  - Step 1: `N1 = splice N0 2 3 r_empty`. Agents `{0,1}`; the link
    `(0,0)–(1,0)` is preserved, so `(0,1)` is an active pair of `N1`.
    `max_agent_id` DROPS from `3` to `1` (the fired pair included the max
    agent `3`, and the empty RHS mints no fresh ids).
  - Step 2: `N2 = splice N1 0 1 s_one`. The fresh id is
    `max_agent_id N1 + 1 + 0 = 1 + 1 + 0 = 2`. So `N2` has agent `{2}` —
    the id `2` (fired in step 1) REAPPEARS as a fresh agent.
  - Computed: `nt_agents N1 = [0,1]`, `max_agent_id N1 = 1`,
    `nt_agents N2 = [2]`, `max_agent_id N2 = 2`.
- **Impact:** `splice_ids_dead` is false, so it CANNOT be discharged in
  ListNet.v, and the confluence re-proof (MakeMath.v) that relies on it is
  unsound. The interface redesign described above is based on a false premise.
- **Root cause:** the fresh-id scheme `fresh_id A N x = max_agent_id A N + 1 + x`
  keys off the CURRENT net's max, which is not monotone under splices. A
  splice whose fired pair contains the current max agent and whose RHS is empty
  lowers the max, so subsequent fresh ids can fall back onto previously-dead
  ids.

### Pure-math re-analysis (2026-12-22, per user direction)

The standard interaction-net confluence proof (Danos–Regis-Gianas "strong
confluence"; Huet's parallel moves / marking) rests on ONE structural fact,
NOT a "dead ids" invariant:

- **Redexes (active pairs) cannot overlap in a well-formed net**: two active
  pairs sharing an agent are the SAME pair. This is the interface law
  `M.pair_disjoint` (already present, discharged).
- The companion law `M.splice_kills_pair` (NetSig.v:188, TRUE, discharged in
  ListNet.v) says: every active pair of `splice N a b r` is disjoint from
  `(a,b)`. Together these are the whole disjointness machinery the standard
  proof needs.

**Why the "permanently dead" invariant was the wrong tool:**
`par_move_disjoint_from_spliced` (MakeMath.v:607) tries to show that a mark
`S''` fired from a *sequence* of splices starting at `splice N' a' b' r'` is
disjoint from `(a',b')`. `splice_kills_pair` covers only the FIRST net of the
sequence; extending it to all later nets is exactly the false "permanently
dead" claim (a later splice can re-mint `a'`/`b'`).

### The `par_move_disjoint_from_spliced` falsity (BLOCKING — third counterexample, 2026-12-22)

- **Finding:** the "local disjointness via `pair_disjoint`" direction (chosen
  by the user) does NOT rescue the claim. The claim
  `par_move_disjoint_from_spliced` itself is FALSE — not merely its proof via
  `splice_ids_dead`. A mark fired from `splice N' a' b' r'` can contain a pair
  that RE-MINTS and COLLIDES with `(a',b')`, so it is not disjoint from it.
- **Counterexample (fully computed + proved in rocq-mcp, state 7586):**
  - Label type `nat`, arity `fun _ => 0`. Net `N`: agents `0,1,2,3` (labels
    `0,1,2,3`); links `(2,0)–(3,0)` [active pair `(2,3)`], `(0,0)–(1,0)`
    [active pair `(0,1)`].
  - `r23`: LHS `(2,3)`, empty RHS. `s01`: LHS `(0,1)`, RHS two agents `0,1`
    linked `(0,0)–(1,0)`.
  - Step 1: `M = raw_splice N 2 3 r23`. Computed `nt_agents M = [0,1]` (ids
    `2,3` deleted; `max_agent_id` drops `3 -> 1`). `(0,1)` is an active pair
    of `M`.
  - Step 2: `K = raw_splice M 0 1 s01`. The RHS agents `0,1` are freshened to
    `fresh_id M 0 = 2` and `fresh_id M 1 = 3`. Computed `nt_agents K =
    [(2,0),(3,1)]`, `nt_links K = [(2,0),(3,0)]`. **Proved**
    `is_active_pair K 2 3` (lemma `K'_active`): the id `2` (fired in step 1)
    REAPPEARS and forms an active pair `(2,3)`.
  - The mark `S = [(0,1), (2,3)]` is a valid `par_move` from `M` (head `(0,1)`
    active at `M`, tail `(2,3)` active at `K`, disjoint). But
    `pair_disjoint_from_list 2 3 S` is FALSE: the tail pair `(2,3)` is NOT
    disjoint from the originally-fired pair `(2,3)`.
- **Impact:** `par_move_disjoint_from_spliced` is false, so the four call
  sites (MakeMath.v:674, 794, 910, 964) that use it to verify the
  `par_move_cons` disjointness side-condition are unsound. The whole B.2b
  confluence proof is unsound at a DEEPER level than the false axiom: the
  `par_move` inductive itself admits marks with re-mint collisions.
- **Root cause:** the `par_move` inductive (MakeMath.v:555) fires the mark's
  pairs in SEQUENCE — each pair is an active pair of the net AFTER the
  previous firings, not of the SOURCE net. This lets a later pair re-mint an
  id that an earlier pair deleted, creating a collision. The STANDARD
  parallel-moves proof never has this problem because its mark is a set of
  redexes of the SAME (source) net, fired simultaneously; disjoint redexes
  commute, so the firing order is irrelevant and no re-minting happens between
  firings.

### Synthesized fix (4-analyst re-analysis, 2026-12-22) — DROP `par_move`, use the bounded diamond

Four parallel read-only analysts re-analyzed the route (reports in
`tasks/proof_notes/69/b2b-confluence/analysis-{1,2,3,4}.md`). Three agree on
the route; the fourth (design-gaps) objected that the `par_move` machinery is
load-bearing and recommended a monotone fresh-id counter. **The objection is
resolved in favor of dropping `par_move`:** it considered only the UNBOUNDED
`diamond` (local confluence, which indeed does not imply confluence without
SN) and missed that the BOUNDED `diamond_bounded` (MakeMath.v:431, `Qed`,
currently dead code) is **strong confluence** — the one-step diamond with the
common reduct reached in **≤ 1 step per side** (verified directly: same/swapped
pair → 0 steps each; disjoint → exactly 1 step each). Strong confluence ⇒
confluence holds **without SN**, so the `par_move` machinery is removable and
**no killing invariant (hence no monotone counter) is needed**.

**Decisions (consensus + verified):**
- **KEEP the `fresh_id` scheme as-is** (statement-audit): it is correct for its
  local purpose (axiom-free `fresh_id_notin_N`/`fresh_id_gt_max`/
  `fresh_id_above_all`); a global counter is the wrong fix (513 references,
  representation change, does not simplify confluence). The strong-confluence
  route never needs a dead-id invariant.
- **DELETE the parallel-moves machinery** (MakeMath.v:528-970):
  `pair_disjoint_from_list`, `par_move`, `step_is_par_move`, `par_move_to_star`,
  `par_move_disjoint_from_spliced` (the unsound one), `par_move_iso_transport`,
  `par_move_step_slide`, `par_move_merge`, `step_star_to_par_move` (~400 lines).
- **PROVE confluence via the bounded diamond** (the standard SN-free route):
  1. `star_len_zero_is_refl` (NEW, trivial helper): `star_len N P H = 0 ->
     H = step_star_refl N` (case-split a ≤1-step `dia_side` witness).
  2. `strong_confluence` (NEW, the key lemma):
     `step_star_iso N N1 -> M.step N N2 -> { P & step_star_iso N1 P *
     step_star_iso N2 P }`. Single induction on the `step_star` derivation
     (destructure the `step_star_iso` sigma first); the cons case applies
     `diamond_bounded` to the peak and case-splits the ≤1-step witness
     (0-step closes directly via `step_star_iso_trans`; 1-step uses the IH on
     the strictly shorter tail). This is what BREAKS the circularity the prior
     B.2b analysis hit: SC is a separate lemma, not an IH.
  3. `confluence` (EXISTING theorem, statement UNCHANGED, proof REPLACED):
     single induction on the other `step_star` derivation, applying
     `strong_confluence` + IH. Repackage via `step_star_iso_trans` +
     `step_star_iso_compat_source` + the inline "iso ⇒ star_iso"
     (`{ N & step_star_refl N * iso }`).
  - Uses NO new `M.law`; only `diamond_bounded` + the already-proved helpers
    (`step_star_iso_trans`, `step_star_iso_compat_source`, `step_star_pres_wf`,
    `star_iso_source`, `M.net_iso_{refl,sym,trans,pres_wf}`, `M.step_pres_wf`).
  - `nf_unique` (MakeMath.v:1027) is already proved from `confluence` and keeps
    checking automatically.
- **CLEAN UP the interface** (all 4 analysts agree):
  - REMOVE (false premise / non-compiling, uncommitted): `has_agent`,
    `is_active_pair_has_agents`, `splice_reachable`, `splice_ids_dead`.
  - REMOVE (committed, false, `Admitted` in ListNet.v:324):
    `splice_preserves_killing`.
  - REMOVE (unused in MakeMath.v): `step_preserves_pair`.
  - KEEP the correct `net_iso_pres_fires` tightening (added `well_formed N1`
    premise, NetSig.v:364-368; discharged in ListNet.v:466-487) — unrelated to
    the dead-id premise.
  - The now-orphaned single-splice `splice_kills_pair` (TRUE, proved) may stay
    (harmless, potentially useful) or be pruned; decide at cleanup.
- **KNOWN DEBT (out of scope for B.2b, carried by #69/#59):** `step_commuting`
  is a Definition built on **Admitted** `sc_wl_block` (#59 S4, Commutation.v:
  11127), so the one-step commutation — and hence confluence — is admitted at
  that level until S4 is discharged. `orientation_symmetric_swap` is
  `Admitted` in ListNet.v:540 (proof gap, not a soundness bug). Both are
  inherited by the concrete `ListMath` instantiation; the INTERFACE theorem is
  valid regardless.

**Remaining work (actionable, pending user confirmation of the route):**
- Prove `star_len_zero_is_refl` + `strong_confluence` + new `confluence` proof
  in MakeMath.v (rocq-mcp; prototype `strong_confluence` first — the mixed
  0/1-step cases are the delicate spot).
- Delete the parallel-moves machinery; rewrite the stale doc comments (module
  header, `diamond_bounded`, `star_len`).
- Clean up NetSig.v (remove the dead-id cluster + `step_preserves_pair`);
  remove the corresponding ListNet.v discharges.
- ~~Prove `orientation_symmetric_swap` (ListNet.v:540, still Admitted).~~
  **SUPERSEDED** — the statement is FALSE as stated; see the Design Notes
  below (σ-invariance fix). The links subgoal is provable only after the
  `orientation_symmetric` predicate is strengthened to carry the interface
  half-swap invariance.
- Quality gate: `dune build` + `rocqchk` + `rocqdoc`.

## Design Notes — `orientation_symmetric_swap` FALSE as stated (σ-invariance fix, 2026-12-22)

### The finding

`orientation_symmetric_swap` (ListNet.v, the concrete discharge of the
NetSig.v:332 axiom) is **FALSE as stated**. Its premise
`orientation_symmetric r` is *label* symmetry only
(`fst (ru_lhs r) = snd (ru_lhs r)`); it does **not** constrain the rule's
interface `ru_conn`, which is what drives the splice's rewiring. The two
splices `splice N a b r` and `splice N b a r` are isomorphic **iff** `ru_conn`
is invariant under the boundary half-swap
`σ(i) = if i < K then K+i else i-K` (where `K = Ar (fst (ru_lhs r))`).

- **Counterexample** (4-analyst Phase-1, `tasks/proof_notes/69/
  orientation_symmetric_swap/analysis-{1,2,3,4}.md`; Analyst 2's is
  `vm_compute`-verified and independently re-checked): a well-formed net + an
  orientation-symmetric rule with an *interleaved* interface → the two
  splices' agent-pair port-pair multisets differ (a `net_iso` invariant), so
  **no** agent renaming reconciles them. The statement is not merely hard —
  it is false.
- **Soundness impact:** `fires` (ListNet.v:80) and `step` (Step.v:74) check
  only labels, `well_formed`, `is_active_pair`, `conn_valid`, `sys_rules` —
  none constrain interface symmetry. So an asymmetric-interface rule fires at
  both orientations (given `sys_rules α α = Some r`) and the diamond's swapped
  case (MakeMath.v:327/:457) invokes the false axiom. Confluence rested on a
  false axiom in the swapped subcase.

### Root cause

`orientation_symmetric` conflates two independent conditions:
1. **Label symmetry** — `fst (ru_lhs r) = snd (ru_lhs r)` (the two LHS agents
   share a label). Inferable from `fires` at both orientations
   (`fires_swapped_symmetric`).
2. **Interface half-swap invariance** — `ru_conn` is invariant under `σ`
   (modulo endpoint order). **Not** inferable from `conn_valid` (which only
   covers each boundary position and each RHS free port exactly once, with no
   cross-half relation), nor from `well_formed`, `sys_sym`, or the label
   symmetry. It is an **independent** constraint.

With a normalized rule set (`sys_sym` ⇒ one rule per unordered pair, shared by
both orientations), the rule `r` is the *same object* for `(a,b)` and `(b,a)`:
same `ru_rhs`, same `ru_conn`. The only difference between the two splices is
how the fixed interface is laid onto the boundary — a pure index remapping
(`bound_port_of_pos`). The model performs this remapping computationally but
never exploits the `σ`-relationship; without forcing `ru_conn` to be
`σ`-invariant, the two `σ`-related viewings can land on different RHS ports.

### User decision (verbatim)

> "By INs definition, RHS of reduction rule for a |><| b and b |><| a MUST be
> the same. It must be declared as meta level law."

Confirmed: the meta-level law is that a rule whose two LHS labels coincide has
a **half-swap-symmetric interface** — its wiring of the RHS into the net is the
same in either orientation. Declared as a **system invariant**
(`sys_half_sym`), so the diamond obtains it for free from the system (which is
in scope there) rather than threading a per-rule hypothesis.

### Design (Option A — strengthen `orientation_symmetric`)

The σ-invariance is folded INTO the `orientation_symmetric` predicate (rather
than a separate interface parameter), keeping the interface and the diamond
unchanged:

- **Agent.v** (new, before the Systems section): `half_swap K i`,
  `sigma_endpoint`, `sigma_conn`, `canon_conn` (quotient endpoint order), and
  `conn_half_sym A Ar r := Permutation (map (canon_conn ∘ sigma_conn K)
  (ru_conn r)) (map canon_conn (ru_conn r))` with `K = Ar (fst (ru_lhs r))`.
- **Agent.v** (`System` record): new field
  `sys_half_sym : forall α β r, sys_rules α β = Some r ->
  fst (ru_lhs r) = snd (ru_lhs r) -> conn_half_sym A sys_arity r`.
- **ListNet.v**: `orientation_symmetric r` strengthened to
  `fst (ru_lhs r) = snd (ru_lhs r) /\ conn_half_sym P.A Ar r`.
  `fires_swapped_symmetric` now produces the conjunction (the `conn_half_sym`
  conjunct from `sys_half_sym P.S`, extracting `sys_rules … = Some r` from
  `fires`). `orientation_symmetric_swap` now has the σ-invariance available —
  the links subgoal becomes provable (the crux, below).
- **LambdaCalculus/Agents.v**: `lam_system` provides `sys_half_sym` (proved for
  the three symmetric-LHS rules `rule_a_a`/`rule_d_d`/`rule_e_e`, all
  `σ`-symmetric).
- **NetSig.v**: doc comment for `orientation_symmetric` updated to the
  strengthened meaning (Parameter signature unchanged — it stays abstract).
- **MakeMath.v**: UNCHANGED — the diamond still calls
  `M.orientation_symmetric_swap N a b r1 Hos` with
  `Hos : M.orientation_symmetric r1`; the strengthened predicate now carries
  the σ-invariance the swap needs.

### The crux (links subgoal of `orientation_symmetric_swap`)

After the canonical reduction (all `splice_links` elements are `mk_link`-
canonical), the goal is
`Permutation (splice_links a b r) (splice_links b a r)` under the strengthened
`Hsym`. `splice_links a1 a2 r = P1 ++ P2 ++ P3` where P1 = rewired+filtered
original links, P2 = freshened RHS links (order-independent), P3 =
`wire_links`. Under `Hsym` (K = Ar(fst lhs) = Ar(snd lhs)),
`rewire_endpoint a1 a2 r (a1,p)` → `rewire_at_bound (p-1) (a1,p)` but
`rewire_endpoint a2 a1 r (a1,p)` → `rewire_at_bound (K+p-1) (a1,p)` — the
position mismatch is the crux; it resolves iff `ru_conn` is `σ`-invariant.
~6 splice lemmas rooted at `bound_port_of_pos_half_swap` (decomposition in
`analysis-1.md` / `analysis-3.md`). Proved with rocq-mcp (the `proving` loop).

#### Proof Plan (Option A — the crux under `conn_half_sym`)

**Final statement (the links subgoal of `orientation_symmetric_swap`):** under
`Hsym : orientation_symmetric r` (now = label symmetry ∧ `conn_half_sym A Ar r`),
with `ni_map = id` (valid: `splice_links` never names `a`/`b`, and
`splice_agents` is symmetric so the freshened RHS agents carry the same ids in
both orders — Analysis-4 Q1), prove
`Permutation (splice_links A Ar N a b r) (splice_links A Ar N b a r)`.

**Lemma decomposition** (helpers in `Splice.v` — it imports `Agent.v` and owns
the splice machinery; the final assembly is the links subgoal in `ListNet.v`):

1. `bound_port_of_pos_half_swap` — the core σ fact:
   `bound_port_of_pos K K a2 a1 (half_swap K i) = bound_port_of_pos K K a1 a2 i`
   (and the `a1<>a2` range forms). *Strategy:* `simpl` on the two `if`s + `lia`.
2. `rewire_endpoint_half_swap` — under `conn_half_sym` + `Hsym`,
   `rewire_endpoint A Ar N a1 a2 r e = rewire_endpoint A Ar N a2 a1 r e` for a
   boundary port `e` (trivial for non-`a1/a2` ports via `rewire_endpoint_kept`).
   *Depends on* 1 + `rewire_endpoint_a1/_a2` + the `σ`-invariance of
   `conn_of_bound` (from `conn_half_sym`). *Strategy:* case split on
   `e = (a1,p) | (a2,p) | other`; rewrite the position to `σ` of the other
   order's position; close by `conn_half_sym`.
3. `splice_filter_half_swap` — under `conn_half_sym` + `Hsym`, the P1 filter
   predicate `negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound
   A Ar a1 a2 r l)` equals its `a2 a1` twin. *Depends on* 1, 2 +
   `is_main_main_link_pos/_neg` (main–main is orientation-independent).
4. `splice_links_P1_half_swap` — `Permutation (P1 a1 a2) (P1 a2 a1)`.
   *Depends on* 2, 3. *Strategy:* `filter` equality (3) + `Permutation_map` with
   the pointwise `canon ∘ rewire_link` equality (2) + `mk_link_comm`/`_idempotent`.
5. `wire_links_half_swap` — `Permutation (wire_links A Ar N a1 a2 r)
   (wire_links A Ar N a2 a1 r)`. *Depends on* 1 + `conn_half_sym` +
   `wire_link_canonical`. *Strategy:* the `flat_map` over `ru_conn r` is permuted
   by the `σ` reindexing; `remove_dup_links` is Permutation-stable.
6. **LINKS assembly** (the `orientation_symmetric_swap` links subgoal,
   `ListNet.v`) — `Permutation (P1++P2++P3) (P1'++P2++P3')` by
   `Permutation_app` + `Permutation_trans` from 4, (P2 identical), 5.

**Dependency graph:**
```
bound_port_of_pos_half_swap (1)
        ├──> rewire_endpoint_half_swap (2) ──> P1_half_swap (4) ─┐
        ├──> splice_filter_half_swap (3) ─────> P1_half_swap (4) ─┤
        └───────────────────────────────────> wire_links_half_swap (5) ─┼──> LINKS (6)
```
**Execution:** the groups are sequential (1 → {2,3,5} → 4 → 6) and share
`Splice.v`, so the parent proves them directly via the `proving` loop (no
parallel workers — the only independent set {2,3,5} shares one file).

**Proof aids:** `rewire_endpoint_a1/_a2` (Splice.v:843/864),
`rewire_endpoint_kept` (:890), `is_main_main_link_pos/_neg` (:721/737),
`wire_link_canonical` (:338), `bound_pos_of_a1/_a2` (:1053/1068),
`bound_port_of_pos_inj` (:3423), `mk_link_idempotent/_comm` (Net.v:483/450);
Stdlib `Permutation_app/_trans/_map/_sym/_eq/_fequal/_cons/_nil`.

**Lemma 5 sub-decomposition (as proved).** `wire_links_half_swap` (5) was
proved via five σ-invariance helpers (all in `Splice.v`): `canon_idempotent`
(canonical form is idempotent), `wire_link_sigma_canon` (a wire link is
invariant up to canonical form under the half-swap), `NoDup_remove_dup_links`
(dedup is NoDup), `remove_dup_links_permutation` (dedup is Permutation-stable),
and `flat_map_ext_In` (pointwise `flat_map` congruence on list elements). The
LINKS assembly (6) additionally uses `splice_links_canonical` (every
`splice_links` link is already canonical, so the `mkNetIso` canonicalizing map
is the identity) and bridges the goal's re-associated map `M` to
`mk_link (fst l) (snd l)` via `map_ext` (pair-eta).
