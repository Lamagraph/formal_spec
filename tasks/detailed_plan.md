# Detailed Plan — Task #91: Strengthen the INet math core + split the monoliths

**Task:** [#91](https://github.com/Lamagraph/formal_spec/issues/91)
**Branch:** `feature/91-innet-strong-core`
**Commit scope:** `91-S<n>`
**Plan file:** `tasks/detailed_plan.md`

## Context (read first)

#69 built the representation-independent math layer: `NetSig` (interface) →
`MakeMath (M : NetSig)` (math functor) → `ListNet (P : NetParam)` (concrete
instance) → `ListMath := MakeMath ListNet`. It proved the **abstract**
confluence (`diamond` → `strong_confluence` → `confluence` → `nf_unique`) over
the interface. But two weaknesses remain:

1. **The interface assumes high-level axioms.** `NetSig` carries `step_commuting`
   (the one-step commutation), `splice_pres_fires`, and `step_iso_compat_l` as
   *axioms*. The analyses show these are grounded in *basic* network/rule
   properties, but the current interface is too poor to *state* those basic
   facts (it hides the splice internals: rewire, freshening, wire materialization,
   link structure). So the high-level facts must be assumed.
2. **The concrete confluence rests on an admit.** The diamond's disjoint-pair
   case uses the `step_commuting` axiom, whose concrete backing
   (`Commutation.step_commuting`) ends in the admitted `sc_wl_block`
   (Commutation.v:11127). So `ListMath.nf_unique` is *modulo* that admit.
   Discharging it unblocks #67 S5b/S6.

Additionally, the two concrete witness monoliths — `Splice.v` (≈10,940 lines)
and `Commutation.v` (≈11,184 lines) — are hard to navigate and maintain.

## Design decision (user-confirmed): **Option B now, Option C the goal**

- **Option B (this task):** enrich `NetSig` with an *abstract* splice
  decomposition (kept / fresh / wire blocks) + basic locality axioms, and
  **derive** `step_commuting` / `splice_pres_fires` / `step_iso_compat_l` in
  `MakeMath` from them. The interface stays representation-independent (no
  lists / nats).
- **Option C (end goal, flagged in `docs/design.md`):** expose the full splice
  mechanics (the rewire operation + the commutation renaming) and *construct*
  the isomorphism explicitly in `MakeMath`. Option B is the stepping stone.

## Key analysis findings (grounding)

- **`step_commuting` constructs** an iso `mkNetIso (comm_map …) sc_ni_agents
  sc_ni_inj sc_ni_links`. The agent side (`sc_ni_agents`, `sc_ni_inj`) and the
  kept/fresh link blocks (`canon_kept`, `canon_cfl1`, `canon_cfl2p`) are
  **fully proved** from basic splice/rewire/freshness facts. The **only live
  gap** is `sc_ni_links`'s wire block, `sc_wl_block` (admitted).
- **`sc_wl_block`** (`Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++
  wl1p)`) reduces to the **wire-partner congruence** — "wire-endpoint resolution
  is a congruence on the wire equivalence relation" — provable from the existing
  `t_chain` machinery (Splice.v 6292–9308) + one small helper
  (`t_chain_terminating_resolves_ho_handoff`). The other two admits
  (`r2_partner_resolves`, `sc_wl_char`) are **dead code** (a superseded
  strategy).
- **5 `NetSig` axioms are dead** in `MakeMath` (never referenced):
  `step_preserves_pair`, `splice_kills_pair`, `net_iso_pres_active_pair`,
  `net_iso_pres_fires`, `splice_iso_compat` — artifacts of an abandoned
  parallel-moves strategy.
- **The basic facts** the commutation rests on (all already proved concretely
  except the wire-partner congruence): splice agent/link decomposition
  (definitional), fresh ids above the base max, rewire identity off the fired
  agents, rewire preserves main-main / wire-bound tests, rewire fixes fresh ids,
  the endpoint crux (`comm_map ∘ rw2e ∘ rw1e = rw1'e ∘ rw2'e`), the endpoint
  bridge (`comm_map` commutes with the rewire), label preservation of disjoint
  agents.

## Execution order & subtask mapping

| Sub | Title | Phase | Depends on |
|-----|-------|-------|-----------|
| S1  | Drop the 5 dead `NetSig` axioms + fix the interface doc | 1 | — |
| S2  | Delete stdlib re-implementations + rename `link_eqb` (Splice.v) | 1 | — |
| S3  | Move `max_agent_id` to Net.v + misc misplacement fixes | 1 | S2 |
| S4  | Split Splice.v core (Boundary, WireResolve, Rewire, RawSplice) | 2 | S3 |
| S5  | Split Splice.v lookup / validity / injectivity | 2 | S4 |
| S6  | Split Splice.v wire props / separation / resolve-walk | 2 | S5 |
| S7  | Split Splice.v half-swap + consolidate half-swap defs | 2 | S6 |
| S8a | In-file reorg of Commutation.v — 5 cluster banners + extract Shift.v (stage 1) | 2 | S7 |
| S8b | ~~Split Commutation.v Section into 5 files~~ **DEFERRED** (infeasible as clean reorg; see S8b note) | 2 | S8a |
| S9  | Split Rewrite.v + SpliceProps.v + consolidate per-connection duality | 2 | S8a |
| S10 | Design spike: enriched `NetSig` (Block type + params + basic axioms) | 3 | S9 |
| S11 | Derive `step_commuting` in `MakeMath` (3-block permutation) | 3 | S10 |
| S12 | Derive `splice_pres_fires` + `step_iso_compat_l` in `MakeMath` | 3 | S11 |
| S13 | Update `ListNet` to discharge the basic axioms + flag Option C | 3 | S12 |
| S14 | Prove the wire-partner congruence (concrete) | 4 | S13 |
| S15 | Discharge `sc_wl_block` + verify concrete confluence trusted | 4 | S14 |

---

### S1: Drop the 5 dead `NetSig` axioms + fix the interface doc [done] d6db4a1

**Code:** `src/INet/NetSig.v` — remove the 5 axioms `step_preserves_pair`
(:146), `splice_kills_pair` (:173), `net_iso_pres_active_pair` (:294),
`net_iso_pres_fires` (:306), `splice_iso_compat` (:266). Remove their
provenance lines from the header comment (:31, :42, :258–265). Update the
header's law count (23 → 18).
**Tests:** none — pure interface reduction. Verify `MakeMath.v` and
`ListNet.v` still build (they do not reference the 5 axioms; confirmed by the
axiom-usage analysis: 0 proof-body uses).
**Docs:** Update the `NetSig.v` header: restate the laws against the actual
SN-free strong-confluence route (the current doc describes an abandoned
parallel-moves strategy). Update `docs/design.md`'s "16 interface laws" count
to the new count.

**Spec:**
- Delete the 5 `Axiom` declarations + their doc comments + header provenance
  lines.
- Grep-confirm no reference remains: `grep -rn "step_preserves_pair\|
  splice_kills_pair\|net_iso_pres_active_pair\|net_iso_pres_fires\|
  splice_iso_compat" src/INet/` returns only the concrete definitions in
  SpliceProps.v / Rewrite.v / NetIso.v (which stay — they are concrete lemmas,
  not interface axioms) and no `M.<axiom>` use in MakeMath.v.
- NOTE: `splice_kills_pair` is currently discharged *inline* in ListNet.v
  (:219–306). Removing the interface axiom means removing that inline proof too
  (the concrete fact, if still needed, becomes a standalone SpliceProps.v lemma
  in S3).
- `dune build` green.

### S2: Delete stdlib re-implementations + rename `link_eqb` (Splice.v) [done] e57a886

**Code:** `src/INet/Splice.v` — delete the re-implemented stdlib lemmas
`in_app_l` (:8492), `in_app_r` (:8503), `in_app` (:8511), `in_cons_front`
(:8525), `in_split_eq` (:8531), `in_map` (:8923), `existsb_true` (:3296),
`cons_ne_nil` (:6380), `nat_eq_dec` (:8651); replace their uses with the
`Stdlib.Lists.List` / `Stdlib.Arith.PeanoNat` versions. Rename
`port_ref_pair_eqb` (:290) → `link_eqb` (it is on `port_ref * port_ref`, i.e.
links).
**Tests:** none — pure refactoring (the stdlib lemmas are definitionally the
same). Verify the build.
**Docs:** none (internal helpers).

**Spec:**
- For each deleted lemma, confirm the stdlib equivalent has the same statement
  (e.g. `in_app : forall A (x : A) (l1 l2 : list A), In x (l1 ++ l2) <->
  In x l1 \/ In x l2`); update call sites.
- `nat_eq_dec` → `Nat.eq_dec` (note: the local one may have a specific
  decidability instance; check usages before replacing).
- Rename `port_ref_pair_eqb` → `link_eqb` everywhere (definition + uses).
- `dune build` green.

### S3: Move `max_agent_id` to Net.v + misc misplacement fixes [done] bf19631

**Code:** Move `max_agent_id` (:199), `nat_le_trans` (:203),
`list_max_upper_bound` (:211), `max_agent_id_notin` (:224),
`agent_id_le_max_agent_id` (:240) from `NetIso.v` → `Net.v` (they are pure net
facts, not iso facts). Move `filter_lookup_kept` (SpliceProps.v:1135) to a
list-facts home (or make it `Local`). Make `splice_kills_pair` a standalone
named lemma in `SpliceProps.v` (the concrete fact that `raw_splice` deletes the
fired agents) — only if still referenced after S1. Fix the `Commutation.v`
header inaccuracy (line 9 claims it develops `raw_splice_iso_compat`, which is
in Rewrite.v). Remove the duplicate "main port used only by main link" banner
in Splice.v (:718 / :750).
**Tests:** none — pure reorganization. Verify the build.
**Docs:** Update the `NetIso.v` / `Net.v` headers to reflect the move.

**Spec:**
- Move the 5 `max_agent_id` items to Net.v (after `well_formed`); update the
  `Require` in NetIso.v if it no longer needs them.
- `dune build` green.

---

### S4: Split Splice.v core (Boundary, WireResolve, Rewire, RawSplice) [done] 6f62103

**Code:** New files `src/INet/Boundary.v` (Splice.v :44–189: `bound_pos_of`,
`conn_of_bound`, `handoff_port`, `wire_positions`, `far_endpoint`,
`is_wire_bound_pos`, `wire_partner_of`, …), `src/INet/WireResolve.v` (:190–391:
`resolve_wire_endpoint`, `resolve_wire_endpoint_ho`, `wire_link`,
`remove_dup_links`, `wire_links`, `wire_link_canonical`), `src/INet/Rewire.v`
(:392–456: `is_main_main_link`, `rewire_at_bound`, `rewire_endpoint`,
`rewire_link`), `src/INet/RawSplice.v` (:457–514: `splice_agents`,
`splice_links`, `raw_splice`). `Splice.v` keeps the remaining sections and
`Require`s the new files.
**Tests:** none — pure reorganization (no proof-content changes). Verify the
build.
**Docs:** Each new file gets a rocqdoc header stating its role and its place in
the splice pipeline.

**Spec:**
- Cut the line ranges into the new files; add the `Require Import` lines
  (Boundary ← Net, NetIso, Agent; WireResolve ← Boundary, Freshen, Agent;
  Rewire ← Boundary, WireResolve, Agent; RawSplice ← Rewire, Freshen).
- `Splice.v` `Require`s Boundary, WireResolve, Rewire, RawSplice.
- Update `src/INet/dune` if it lists theories explicitly (it does not — it is a
  single theory, so no dune change needed; build order is by `Require`).
- `dune build` green; no lemma/definition renamed.

### S5: Split Splice.v lookup / validity / injectivity [done] 1bba204

**Code:** New files `src/INet/SpliceLookup.v` (:515–945: lookup/label/
main-port/rewire-characterization lemmas), `src/INet/RewireValid.v`
(:946–1699: connection-lookup facts + hand-off port uniqueness +
`rewire_endpoint_valid`), `src/INet/RewireInj.v` (:1700–3270:
distinct-links/shared-port lemmas incl. `rewire_endpoint_inj` :1832,
`rewire_endpoint_neq_fresh_link_end` :2464, `rewire_endpoint_distinct_ends`
:2602).
**Tests:** none — pure reorganization. Verify the build.
**Docs:** rocqdoc header per file.

**Spec:** As S4 (cut ranges, add Requires, Splice.v requires the new files).
Depends: SpliceLookup ← RawSplice, Rewire, Net, NetIso; RewireValid ←
SpliceLookup, Rewire; RewireInj ← RewireValid.

### S6: Split Splice.v wire props / separation / resolve-walk [done] b39cfa9

**Code:** New files `src/INet/WireResolveProps.v` (:3271–4426: wire-component
facts + reverse-resolution-chain lemmas), `src/INet/WireSeparation.v`
(:4427–6291: wire-link endpoint-separation lemmas + counting helpers),
`src/INet/ResolveWalk.v` (:6292–9308: `t_step`/`t_chain`/`t_last`/`drop_last`/
`t_nodup`/`pos_of` + ~50 walk-descent lemmas).
**Tests:** none — pure reorganization. Verify the build.
**Docs:** rocqdoc header per file; note in `ResolveWalk.v` that the
`t_chain` machinery is the concrete resolution-walk that Phase 4's
wire-partner congruence builds on.

**Spec:** As S4. Depends: WireResolveProps ← WireResolve, RewireValid;
WireSeparation ← WireResolveProps; ResolveWalk ← WireSeparation, WireResolve.

### S7: Split Splice.v half-swap + consolidate half-swap defs [done] 7bf03cd

**Code:** New file `src/INet/HalfSwap.v` (:9309–10940: all
half-swap/orientation-symmetry lemmas supporting
`ListNet.orientation_symmetric_swap`, incl. `splice_links_P1_half_swap`,
`wire_links_half_swap`, `splice_links_canonical`). Consolidate: move the
half-swap *definitions* (`half_swap` :222, `sigma_endpoint` :227,
`sigma_conn` :234, `canon_conn` :241, `conn_half_sym` :256) from `Agent.v` into
`HalfSwap.v` (definitions travel with their theory), OR move the lemmas into
Agent.v — pick the former (defs + theory together in HalfSwap.v).
**Tests:** none — pure reorganization. Verify the build.
**Docs:** rocqdoc header on HalfSwap.v stating it is the concrete discharge of
`NetSig.orientation_symmetric` / `orientation_symmetric_swap`.

**Spec:** As S4. Update `Agent.v` (remove the moved defs) and every file that
`Require`s them (they now come via HalfSwap.v). `dune build` green.

### S8a: In-file reorganization of Commutation.v (Stage 1 — make clusters portable) [done] 3b6cbcf

**Goal:** Reorganize `src/INet/Commutation.v` *in-file* so the code is logically
grouped into the five clusters and **prepared for splitting** — i.e. each
cluster is *portable* (can be moved to its own file without breaking the
cross-cluster lemma calls). Done in several build-checked steps (per user
guidance). NO file moves yet.

**The portability problem (why this stage exists):** the `Section Commutation`
preamble declares its context variables *parenthesized* (explicit section
arguments) plus propositional hypotheses. A lemma closed into another file's
Section must have those arguments supplied at every cross-file call site (or the
propositional ones become dangling metas). So the clusters must be made portable
*before* the file split.

**Steps (each build-checked; the exact portability mechanism — Modules vs.
explicit-parameter re-statement — is chosen during execution and recorded in the
commit body):**
1. **Group into clusters.** Reorder/delineate the lemmas into the five clusters
   (Agent 204–941, Link 942–3191, Crux 3192–4017, Resolve 4018–9868, Assemble
   9869–11184) with clear top-level banners. Pure reordering + comments.
2. **Make each cluster portable.** Adjust signatures / group into Modules so a
   cluster's lemmas carry their context explicitly (the derived definitions
   `sc_N1`/`sc_N2`/… are recomputed inside each cluster). Cross-cluster calls
   supply the context. Proof *bodies* are unchanged (names are preserved); only
   signatures and call sites are adjusted.
3. **Verify portability.** Confirm each cluster is self-contained (its only
   external dependencies are the earlier clusters' *public* lemmas, called with
   the context supplied).

**Tests:** none — reorganization. Gate: `dune build` green after every step.
**Docs:** cluster banners; a header note that the file is staged for the S8b
split.

**Spec:** `dune build` green; the five clusters are delineated and portable; no
proof-content (logical) changes. One commit: `refactor(91-S8a): reorganize
Commutation.v into portable clusters (stage 1)`.

### S8b: Split Commutation.v into files (Stage 2) — **DEFERRED**

**Outcome of S8a (executed):** the top-level (pre-Section) content was extracted
into `src/INet/Shift.v` (`shift`, `comm_map`, `fresh_id_above_all`,
`splice_keep_keeps_fresh`); `Commutation.v` now `Require Export`s it (facade
pattern, keeping `Rewrite.v`/`ListNet.v` resolving). The five clusters are
delineated with top-level banners in `Commutation.v`.

**Why the full Section split is deferred (not a clean reorg):** the
`Section Commutation` preamble declares its context variables *parenthesized*
(explicit section arguments) plus propositional hypotheses. Measured cross-cluster
call volume is **~114 sites** (Link→later alone ≈78: `canon_rename`×24,
`abcd_le_scM`×11, `sc_links_N2`×8, …). Supplying the ~15-arg context at each is
untenable; Rocq **forbids Modules inside Sections** (verified: "Modules and
Module Types are not allowed inside sections"); and record-bundling the context
is a large proof-content change (re-state ~30 cross-cluster lemmas + ~114 call
sites + field access throughout). So the Section stays in `Commutation.v`, now
navigable via the five cluster banners.

**Revisit condition:** if the record-bundling context (a `CommCtx` record passed
as a single argument to the cross-cluster lemmas) is deemed worthwhile, S8b can
resume from the S8a state (clusters already delineated, `Shift.v` already
extracted). Until then, `Commutation.v` is the single Section file with cluster
banners.

### S9: Navigability for Rewrite.v + split SpliceProps.raw_splice_wf + per-connection consolidation [done] c79ac6a

**REVISED (S8 lesson):** `Rewrite.v`'s `Section RawSpliceIso` (:53–2705) has the
SAME structure as `Commutation.v`'s Section — `Variables (A : Type) (Ar : A ->
nat) (Y X : Net A) (H : net_iso ...) (a b : nat) (r : Rule A) (Ha ...) (Hb ...)
(HwfY ...)` (explicit section variables + propositional hypotheses). So it CANNOT
be cleanly split into a separate file (same cross-file-context problem as S8b).
The Section stays in `Rewrite.v`; we add cluster banners for navigability instead.

**Code:**
1. **Rewrite.v cluster banners.** Delineate the `Section RawSpliceIso` into its
   logical parts (agent part :62–453, link part :454–2705, culminating in
   `raw_splice_iso_compat` :2699) with top-level banners (as S8a did for
   Commutation.v). Keep the step/iso-compat lemmas (`step_iso_compat_l` :2719,
   `step_star_iso_tail` :2766, `step_star_iso_trans` :2796) in `Rewrite.v`.
2. **Split `SpliceProps.v`'s `raw_splice_wf`** (:40–874) by `well_formed`
   conjunct into `src/INet/SpliceWf.v` (a single lemma split by conjunct — no
   Section-scope issue, so this is a clean move).
3. **Consolidate the per-connection/flattened duality:** move `agent_ports_of`
   (now in `RewireValid.v` post-S5) and `bound_seg` (now in `WireSeparation.v`
   post-S6) into `Agent.v` next to `agent_flat`/`bound_flat`, with the flattened
   forms as `flat_map` of them. VERIFY layering first (Agent.v is low-level; if
   the move creates a cycle, skip this item and note it).

**Tests:** none — pure reorganization. Verify the build.
**Docs:** rocqdoc headers; update `docs/design.md` module layout for the new
files.

**Spec:** `dune build` green. Update `docs/design.md`'s INet module list. One
commit: `refactor(91-S9): Rewrite.v cluster banners + split SpliceProps.raw_splice_wf + per-connection consolidation`.

---

### S10: Design spike — enriched `NetSig` (Block type + params + basic axioms) [done] 9f56535

**Code:** `src/INet/NetSig.v` — add the Option B enrichment:
- `Parameter Block : Type.` (the abstract splice block; opaque).
- `Parameter splice_decomp : Net -> id -> id -> Rule -> (Block * Block * Block).`
  (kept, fresh, wire).
- `Parameter splice_combine : Block -> Block -> Block -> Net.`
- `Axiom splice_is_decomp : forall N a b r, splice N a b r =
  splice_combine (fst (splice_decomp N a b r)) (fst (snd (splice_decomp N a b
  r))) (snd (snd (splice_decomp N a b r))).`
- Basic axioms: `kept_local`, `fresh_disjoint`, `rewire_identity_off_fired`,
  `label_preservation`, `wire_partner_congruence` (exact statements refined in
  this subtask's spike, grounded against the concrete lemmas catalogued in the
  analysis).
**Tests:** `ListNet.v` discharges each new parameter/axiom by `exact`-ing the
corresponding concrete lemma (the concrete counterparts are already proved,
except `wire_partner_congruence`, which is discharged by the still-admitted
`r2_partner_resolves` for now — S14 proves it). Verify the build.
**Docs:** rocqdoc on each new parameter/axiom stating the concrete lemma it is
lifted from; a header note that this is Option B (Option C flagged).

**Spec:**
- The spike: state the 5 basic axioms precisely, checking each against the
  concrete lemma it discharges (via `rocq_query` / `Print` on the concrete
  lemma). The `Block` type is opaque in the interface (the concrete instance
  defines it as the appropriate list/structure).
- `kept_local`: the kept block of `splice N a b r` is the original structure
  minus `(a,b)`, boundary-rewired; a disjoint pair `(c,d)` is untouched.
- `fresh_disjoint`: the fresh block is disjoint from any disjoint pair `(c,d)`.
- `rewire_identity_off_fired`: the boundary rewire is the identity off the
  fired agents.
- `label_preservation`: splicing at `(a,b)` preserves the labels of a disjoint
  pair `(c,d)`.
- `wire_partner_congruence`: wire-endpoint resolution is a congruence on the
  wire equivalence relation (two wire-bound ports resolving to the same
  endpoint have partners resolving to the same endpoint).
- `dune build` green; `MakeMath` still builds (it does not yet use the new
  axioms — S11 does).

### S11: Derive `step_commuting` in `MakeMath` [done] 9f56535

**Code:** `src/INet/MakeMath.v` — add `Theorem step_commuting` (the statement
currently an axiom in NetSig, now a theorem) proved from the basic axioms: the
two double-splices are isomorphic because the three blocks permute (kept equal
up to the commutation renaming, fresh permuted, wires permuted via
`wire_partner_congruence`). Remove the `step_commuting` axiom from `NetSig.v`.
**Tests:** the proof itself (a checked proof is the verification). Verify
`dune build` + `rocqchk`.
**Docs:** rocqdoc on the theorem stating the 3-block permutation strategy.

**Spec:**
- This is the core proof of the task. Strategy: build the iso by showing the
  agent blocks and link blocks correspond (the concrete witness is the
  template — `comm_map` / `sc_ni_agents` / `sc_ni_inj` / `sc_ni_links`).
- The wire block uses `wire_partner_congruence` (the one basic fact that was
  the gap).
- Use the `proving` skill (rocq-mcp) to develop the proof; ground every
  `M.<axiom>` use against the interface.
- `dune build` + `rocqchk` green; `Print Assumptions` on the new theorem shows
  only the basic axioms (no `step_commuting` axiom).

### S12: Derive `splice_pres_fires` + `step_iso_compat_l` in `MakeMath` [done] 9f56535

**Code:** `src/INet/MakeMath.v` — add `Theorem splice_pres_fires` (from
`label_preservation` + `fires_deterministic`) and `Theorem step_iso_compat_l`
(from the splice decomposition + the basic facts). Remove both axioms from
`NetSig.v`.
**Tests:** the proofs themselves. Verify `dune build` + `rocqchk`.
**Docs:** rocqdoc on each theorem.

**Spec:**
- `splice_pres_fires`: splicing at `(a,b)` preserves the firing of a disjoint
  pair `(c,d)` with `r2` — because `label_preservation` keeps the labels and
  `fires_deterministic` makes the rule a function of the labels.
- `step_iso_compat_l`: a step is compatible with a source iso — decompose the
  step, slide the splice across the iso via the decomposition, re-introduce.
- `dune build` + `rocqchk` green.

### S13: Update `ListNet` to discharge the basic axioms + flag Option C [done] ce31f99

**Code:** `src/INet/ListNet.v` — ensure each new basic axiom (S10) is
discharged by `exact`-ing the concrete lemma; the old high-level axioms
(`step_commuting`, `splice_pres_fires`, `step_iso_compat_l`) are gone (now
`MakeMath` theorems). `docs/design.md` — add the Option B decision + flag
Option C as the end goal.
**Tests:** none — wiring + docs. Verify `dune build` + `rocqchk` +
`dune build @doc`.
**Docs:** `docs/design.md`: update the "Representation-independent math layer"
decision — the high-level facts are now *derived* (Option B); Option C (full
mechanics, explicit iso construction) is the end goal.

**Spec:**
- Verify `ListMath.nf_unique`'s assumptions now flow from the basic axioms (the
  `wire_partner_congruence` axiom is still backed by the admitted
  `r2_partner_resolves` until S14).
- `dune build` + `rocqchk` + `dune build @doc` green.

### S14: Prove the wire-partner congruence (concrete)

**Code:** `src/INet/CommResolve.v` (or the file holding `r2_partner_resolves`
after S8) — prove `r2_partner_resolves` (the wire-partner congruence) from the
`t_chain` machinery + the new helper `t_chain_terminating_resolves_ho_handoff`.
Replace its `Admitted.` with the proof.
**Tests:** the proof itself. Verify `dune build` + `rocqchk`.
**Docs:** rocqdoc on the lemma stating the congruence property.

**Spec:**
- Per the strategy note (`tasks/proof_notes/59/S4/r2_partner_resolves-
  strategy.md`): mirror argument + shared-terminal argument over the `t_chain`
  machinery, plus the small helper `t_chain_terminating_resolves_ho_handoff`.
- Use the `proving` skill (rocq-mcp) to develop the proof.
- `dune build` + `rocqchk` green; `r2_partner_resolves` no longer admitted.

### S15: Discharge `sc_wl_block` + verify concrete confluence trusted [done — `sc_wl_block` left admitted, tracked by #93; see Revision 3]

**Code:** `src/INet/CommAssemble.v` — prove `sc_wl_block` (the wire-link
permutation) via the refined strategy (per-connection wire-link bridges using
the wire-partner congruence from S14 + `sc_far_endpoint` + `bridge_ep`).
Replace its `Admitted.` with the proof. Remove the now-dead `sc_wl_char` and
its dead dependents (`sc_far_endpoint_sym` if unused, the `cwl_comb` block).
**Tests:** the proof itself + the final trust check: `Print Assumptions` on
`ListMath.nf_unique` shows **no** `Admitted`/untrusted entries. Verify
`dune build` + `rocqchk` + `dune build @doc`.
**Docs:** Update the `CommAssemble.v` header (no longer "modulo
`sc_wl_block`"); update `docs/design.md` (concrete confluence fully trusted;
#67 S5b/S6 unblocked).

**Spec:**
- Per the proof plan embedded in Commutation.v (:11082–11124): decompose
  `sc_wl_block` into per-connection wire-link bridges (A: r1 wires, B: r2
  wires), each reducing to the wire-partner congruence (S14) +
  `sc_far_endpoint` + `bridge_ep`; combine by `Permutation_app` /
  `Permutation_app_comm`.
- Delete the dead code (`sc_wl_char`, `sc_far_endpoint_sym` if unused,
  `cwl_comb`/`cwl1_comb`/`cwl2_comb`).
- Final gate: zero `Admitted`/`admit` in the INet stack; `rocqchk` clean;
  `Print Assumptions ListMath.nf_unique` trusted.
- `Closes #91` on this (last) subtask's commit.

#### Proof Plan (synthesized from 4-analyst protocol, 2026-12-23)

**Final statement:** `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)` (immutable).

**Lemma decomposition (ordered, all `Local` in `Commutation.v` above `sc_wl_block`):**

| # | Name | Group | Statement (sketch) | Strategy |
|---|------|-------|--------------------|----------|
| 1 | `crossing_r1` | G0-def | `link_incident_wire_bound A Ar c d r2 l` (named predicate) | Definition |
| 2 | `crossing_r2` | G0-def | `link_incident_wire_bound A Ar a b r1 l` (named predicate) | Definition |
| 3 | `wl1p_nc` / `wl1p_x` | G0-def | Connection-level partition of `wl1p` (two `flat_map`s restricted by `crossing_r1`, each deduped) | Definitions |
| 4 | `sc_wl_partition` | G2 | `Permutation wl1p (wl1p_nc ++ wl1p_x)` | Complementary-filter split + `In_remove_dup_links` |
| 5 | `bridge_ep_r1` | G1 | `(comm_map sc_M sc_M1 sc_M2 (fst (rw1e e)), snd (rw1e e)) = rw1'e e` for `e` outside `c d` | Mirror of `bridge_ep` with `cm_fresh1` |
| 6 | `rename_reduce` | G1 | `map canon_rename cwl1s = map crw2' (filter P_cd wl1)` | `canon_rename_mk_link` + `bridge_ep` + `map_ptw_link` |
| 7 | `bridge_r1_nc` | G2 | Per-connection: non-crossing r1 wire of `N`, rewired by `rw2'e`, = corresponding `sc_N2` materialized link | `sc_far_endpoint` (nc branch) + `wire_link_Some_char` + `bridge_ep` |
| 8 | `bridge_r2_nc` | G2 | Per-connection: non-crossing r2 wire of `sc_N1`, renamed, = `crw1'` of `N` materialized link | `sc_far_endpoint_sym` (nc branch) + `bridge_ep_r1` |
| 9 | `bridge_r2_x` | G2 | Per-connection: crossing r2 wire of `sc_N1`, renamed, = `canon_rename` of crossing r1 wire of `sc_N2` | `r2_partner_resolves` (S14) + `sc_far_endpoint_sym` (x branch) + `bridge_ep_r1` |
| 10 | `sc_wl_A` | G3 | `Permutation (map canon_rename cwl1s) wl1p_nc` | `Permutation_map` + `bridge_r1_nc` + `rename_reduce` |
| 11 | `sc_wl_B` | G3 | `Permutation (map canon_rename wl2p) (cwl2s ++ wl1p_x)` | Split `wl2p` into nc/x; `Permutation_app` |
| 12 | `sc_wl_block` | G3 | The target | `rewrite map_app`; `Permutation_app` (A+B); `Permutation_app_comm`; `sc_wl_partition` |

**Dependency graph:**
```
G0-defs (1-3) ──────────────────────────────────────────────────────────────┐
G1: bridge_ep_r1 (5), rename_reduce (6) ───────────────────────────────────┤
G2: sc_wl_partition (4), bridge_r1_nc (7), bridge_r2_nc (8), bridge_r2_x (9) ──┤
G3: sc_wl_A (10), sc_wl_B (11) ────────────────────────────────────────────┤
G3: sc_wl_block (12) ──────────────────────────────────────────────────────┘
```

**Independent groups (for parallel workers):**
- Wave 1 (parallel): #4, #5, #6, #7, #8, #9 (all independent given G0-defs)
- Wave 2 (parallel): #10, #11
- Wave 3 (serial): #12

**Revision 2 (2026-12-23, post-`bridge_ep_r1`):**
- **#5 `bridge_ep_r1` DONE** (commit `cf076f0`). NOT a direct mirror of
  `bridge_ep`: the wire / no-connection case for `a b` ports needs
  `a <= sc_M1 /\ b <= sc_M1` (added as a premise). Unlike `c d` (which survive
  the r1 splice and are fixed by `cm_fixes_cd`), `a b` are removed by it, so
  they are not automatically in the `comm_map` identity block. Helper
  `handoff_in_rhs` added (the `In` premise `cm_fresh1` needs).
  **Open:** the (B)-side call sites (#8, #9) must establish `a <= sc_M1 /\
  b <= sc_M1` (or show the `a b` wire/no-connection case is unreachable there).
- **#6 `rename_reduce` refined:** `wl1_ends_in_N` shows wl1 endpoints are either
  *ports of N* or *fresh handoff targets of r1*. The port-of-N case closes via
  `bridge_ep`; the fresh-handoff case needs a companion (the endpoint is
  `fresh_id A N i`, and `comm_map` sends it to `fresh_id A sc_N2 i` via
  `cm_fresh1` — but `rw2e`/`rw2'e` fix it, so the goal is
  `canon_rename (fresh_id A N i, p) = (fresh_id A N i, p)` which is FALSE; the
  correct target is the sc_N2-fresh port). Re-derive the exact per-endpoint
  statement before proving.
- **Worker dispatch (Wave 1):** 4 parallel worktree workers, one per G2 lemma
  (#4 `sc_wl_partition`, #7 `bridge_r1_nc`, #8 `bridge_r2_nc`, #9
  `bridge_r2_x`). #6 `rename_reduce` is done by the parent in parallel (it is
  G1, not G2, and is the prerequisite for #10 `sc_wl_A`).

**Worker dispatch (ACTIVE, 2026-12-23):** 4 `general` subagents launched, each
in an isolated worktree (built green at `cf076f0`), proving via rocq-mcp:

| Worker | Lemma | Worktree | Session |
|--------|-------|----------|---------|
| A | `sc_wl_partition` (#4) | `/tmp/opencode/wt-s15-partition` | `ses_d5c939e07ffefKYi1z2y06khKw` |
| B | `bridge_r1_nc` (#7) | `/tmp/opencode/wt-s15-r1nc` | `ses_d5c939e06ffe43N9BA3Ryn2DZH` |
| C | `bridge_r2_nc` (#8) | `/tmp/opencode/wt-s15-r2nc` | `ses_d5c923062ffe1OY7qs1o93CUZ1` |
| D | `bridge_r2_x` (#9, crux) | `/tmp/opencode/wt-s15-r2x` | `ses_d5c92305fffe1zBXP1NKDfWHPD` |

Each reports `STATUS / LEMMA / REFINED / PROOF / INSERTED_AT / HELPERS_USED /
BUILD / NOTES` (C and D also report `HABM1_RESOLUTION`). Parent ingests each
lemma into the main tree at its designated anchor, then assembles G3.

- **#6 `rename_reduce` RE-DERIVATION (parent, pre-dispatch analysis):** the
  naive statement `map canon_rename cwl1s = map crw2' (filter P_cd wl1)` is
  **FALSE** for fresh-handoff endpoints. A wl1 endpoint is either a port of N
  (`wl1_ends_in_N`) or a fresh handoff target `freshen_pr A N pr =
  (fresh_id A N i, p)`. For the latter, `rw2e`/`rw2'e` both fix it (not a c/d
  bound port), but `comm_map` sends `fresh_id A N i` to `fresh_id A sc_N2 i`
  (middle branch, via `cm_fresh1`), so `canon_rename (crw2 l) ≠ crw2' l`.
  **Consequence:** `sc_wl_A` should NOT route through a `crw2'`-targeted
  `rename_reduce`; it goes directly through `bridge_r1_nc` (per-connection:
  `canon_rename (crw2 l) = l'` where `l'` is the sc_N2 materialization), lifted
  over the non-crossing connections. The exact `sc_wl_A` decomposition (and
  whether a corrected `rename_reduce` helper is still wanted) is finalized via
  rocq-mcp after the workers land (no pyrocq contention while they run).

**Revision 3 (2026-12-23, FINAL DECISION — `sc_wl_block` left admitted,
tracked by #93):** All 4 parallel workers failed (A silent, B token-limit, C
admitted its lemma, D BLOCKED with a detailed report). The parent took over and
cracked the setup for the partition-disjointness fact (extracted the two r1
connections + their crossing/materialization facts), but the crux in BOTH the
partition-disjointness and the crossing-bridge (`bridge_r2_x`) reduces to the
same **walk-level cross-resolution commutation** that does not yet exist in the
file:
  (1) *Partition disjointness:* two r1 connections materializing the *same*
      link in `sc_N2` must have the *same* `N`-crossing status. The step
      relating the `sc_N2` wire-resolution to the `N` wire-resolution is a
      major lemma (not yet confirmed true — if false, the connection-level
      partition is the wrong decomposition).
  (2) *Crossing bridge:* the `sc_N1` r2-resolution of an r1-jumped port
      equals (up to `canon_rename`) the `sc_N2` r1-resolution of the r1
      partner. `r2_partner_resolves` (S14) is N-resolution-only and does not
      lift to the `sc_N1`/`sc_N2` resolutions (Worker D's report: the r2-walk
      terminates at an r1-wire-bound but not r2-wire-bound N-terminal, leaving
      no r2-wire-bound port to feed it).

Per task guidance, `sc_wl_block` is **left `Admitted`** (flagged with a
`KNOWN GAP` comment in `Commutation.v`) and tracked by **issue #93**. The
lambda-calculus INet roundtrip is the intended source of concrete-net insight
for discharging it. **Deferred to a follow-up** (not this subtask): the dead
code removal below (`sc_wl_char` + `comb_*` web + `cwl_comb` block) — the build
is green with it in place, and the roundtrip is the priority. `sc_far_endpoint_sym`
stays (it is a proven lemma the (B)-side bridges would use once #93 lands).

**Key risks:**
- OQ-1: Partition at connection level (not link level) to avoid lifting subtlety.
- OQ-2: `bridge_r2_x` is the crux (crossing case); prime Phase-3 escalation candidate.
- OQ-3: Dedup multiplicity — connection-level partition handles it.
- OQ-4: `sc_far_endpoint_sym` (910 lines) is needed for (B); keep if used, delete otherwise.

**Dead code to remove (same subtask):**
- `sc_wl_char` (:9115) + helper band (:5993–6250)
- `comb_*` web (:970–9114, ~216 items, ~8k lines)
- `cwl_comb` block (:11121–11157)
- `sc_far_endpoint_sym` — decide at integration (keep if (B) uses it)

**Rejected alternatives:**
- `cwl_comb` common-target strategy: refuted by `probe-wire-bridge.md` (hand-off terminals).
- Link-level partition: lifting subtlety (two connections can materialize the same link with different crossing status).

---

## Design Notes (discovered during planning)

### Option B vs. Option C

- **Option B (this task):** the interface exposes an *opaque* `Block` type + the
  splice decomposition + 5 basic locality axioms. `MakeMath` derives the
  high-level facts by a block-permutation argument. The interface stays
  representation-independent (no lists/nats).
- **Option C (end goal):** the interface exposes the full splice mechanics (the
  rewire operation + the commutation renaming + the net's agent/link structure)
  and `MakeMath` *constructs* the iso explicitly. Stronger, but a richer / less
  abstract interface. Option B is the stepping stone; the `Block` abstraction
  is the seam where Option C would refine it into the concrete mechanics.

### The wire-partner congruence is the single missing basic fact

The commutation's wire block (`sc_wl_block`) is the only live gap. It reduces to
the wire-partner congruence ("resolution is a congruence on the wire
equivalence relation"), which is a genuine property of the rule/wire structure
(provable from the `t_chain` machinery + one helper). This is the fact that
Option B elevates to an interface axiom and Phase 4 proves concretely.

### Dead code to remove

`r2_partner_resolves` (becomes LIVE in S14 — it is the wire-partner
congruence), `sc_wl_char` (dead, superseded strategy — remove in S15),
`sc_far_endpoint_sym` (check usage — remove if dead in S15), the `cwl_comb`
block (dead — remove in S15).

### S8 two-staged split (user guidance, 2026-12-23)

> [USER GUIDANCE]: "Try two staged splitting. First stage: in-file code
> reorganization. Reorganize code such that it will bw logically grouped and
> prepared for splitting into several parts. It may be done in several steps:
> code moving and isgnatures ajuxtment, grouping into sections/modules. Each
> time you can check that hothing broken. Second stage: splitting into files."

**Why the one-shot 6-file split failed (root cause):** `Commutation.v` is one
giant `Section Commutation` whose preamble declares the context variables
*parenthesized* — `Variable (A : Type) (Ar : A -> nat) (N : Net A) (a b c d :
nat) (r1 r2 : Rule A).` — so they are **explicit** section arguments (this is
by design: `ListNet.v` supplies all of them explicitly when it calls
`step_commuting`). Within the single Section that is fine (the variables are in
scope by name). But once a lemma is closed into a *separate* file's Section,
its explicit section arguments must be **supplied at every cross-file call
site**; making them implicit instead leaves the *propositional* hypotheses
(`Hwf`, `Hap_ab`, …) as dangling metavariables. Hence a byte-identical split is
impossible — the split requires signature/call-site adjustment, which is exactly
what the two-staged approach schedules: do the adjustment **in-file** (where the
section scope is intact and every step is build-checkable), *then* split.

**The five logical clusters** (already in order in the file): Agent (204–941),
Link (942–3191), Crux (3192–4017), Resolve (4018–9868), Assemble (9869–11184).
Dependency DAG: Agent ← Link ← Crux ← Resolve ← Assemble (each later cluster
uses earlier clusters' lemmas).
