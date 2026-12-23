# Detailed plan — task #92: CLaSH-idiomatic Arch modularity (arch-composition refactor)

**Feature branch:** `feature/92-arch-composition` (= rebased `feature/65-s6a` tip
`57da874`: LTL machinery + A1-A10 single-`CtlAlloc` + A7a RhsShape).
**Commit convention:** `feat(92-S<n>): …`; the last subtask's commit carries
`Closes #92` as a standalone line.

## Goal

Make the `Arch` layer a **highly-modular, transparent** architecture using
CLaSH-idiomatic abstraction and composition (the CLaSH analysis,
`tasks/clash_analysis/SUMMARY.md`):

1. **Share by construction** — one label type `A` (and encoding `P`); every
   component is polymorphic in it; the composition instantiates it once and
   passes it to all components (never "prove `A = A'`").
2. **Single composition point** — one dedicated module is the only place
   components are wired; readable top-to-bottom.
3. **One concern per module** — split the monolithic files.
4. **LTL/CTL/CTL* utilization** — use the temporal machinery to
   simplify/automate existing proofs; **not** to rephrase them (the `LtlCu`
   pattern is a #83 non-goal and is removed).

Cross-links: #76 (A7b RhsShape wiring — resumes on top of this; the shared `A`
is by construction after Phase 1), #83 (LTL utilization — Phase 4).

## Phases

- **Phase 1 (S1–S5): shared context module (Option C).** Hoist `A`/`P` into a
  `ComputeUnitContext`; parameterize `LoaderParams`/`ReducerParams`/
  `ProcessorParams` by it; eliminate `RhsShapeParams`.
- **Phase 2 (S6): single composition point.** *(sketch — detail before exec)*
- **Phase 3 (S7+): file splitting.** *(sketch — detail before exec)*
- **Phase 4 (S?): LTL utilization — remove `LtlCu.v`.** *(sketch — detail before exec)*

---

## Phase 1 — shared context module (Option C)

**Grounded facts (live code):**
- `EncParams` is a record in `src/Arch/Agent.v` (line 68).
- Params module types (each carries `A`): `LoaderParams` (`A`,`P`,`le`,`D`) in
  `ActivePairsLoader.v:143`; `ReducerParams` (`A`,`S`,`P`) in `Reducer.v:212`;
  `ProcessorParams` (`A`,`P`,`D`) in `ReductionResultProcessor.v:114`;
  `RhsShapeParams` (`A`) in `RhsShape.v:60`.
- The composition references the shared `A` **only** via `reducer_cfg.A`
  (`rep_inv`/`unit_progress`/`one_step_soundness`/`inv_preservation` in
  `ComputeUnit.v`, `Core.v`, `Infra.v`, `MakeComputeUnit.v`; and
  `cu_init`'s `PreparedAgent reducer_cfg.A reducer_cfg.P` in
  `ComputeUnitProto.v:2921`). The loader's and processor's `A` are internal to
  their own modules (accessed as `cfg.A` there).
- The composition is **parametric**: `loader_cfg.A` and `reducer_cfg.A` never
  co-occur in one expression, so no unification is enforced in code — the
  per-component migration below is safe (each step is a compilable increment).
- Composition chain that must thread `ctx`: `MakeLtlCu` → `MakeComputeUnit`
  (`MakeComputeUnit.v:96`) → `Infra.MakeInfra` (`Infra.v:46`) → `MakeController`
  (`ComputeUnitProto.v:2840`) / `Core` (`Core.v:54`) / `ComputeUnitSig`
  (`ComputeUnit.v:138`). Part Sigs: `MemoryReaderSig`/`LoaderSig`
  (`ActivePairsLoader.v:182,307`), `MakeLoaderRequester`
  (`ComputeUnitProto.v:927`), `ReducerSig` (`Reducer.v:248`),
  `MemoryWriterSig`/`ReductionResultProcessorSig`
  (`ReductionResultProcessor.v:144,275`), `RhsMap`/`RhsMapLaws`/`RhsShapeSig`/
  `MakeRhsShape` (`RhsShape.v:71,79,101,145`).

### S1: Create the `ComputeUnitContext` module [done] `c2a5474`

**Code:** New file `src/Arch/ComputeUnitContext.v` with
`Module Type ComputeUnitContext` carrying `Parameter A : Type` and
`Parameter P : EncParams`. `Require Import LamaGraph.Arch.Agent` (for
`EncParams`). No existing code changes.
**Tests:** none — pure refactoring (a new module type; no proofs).
**Docs:** rocqdoc header stating the module's single responsibility (the shared
label type + encoding for the compute unit), its place in the `docs/design.md`
layout, and the Option C decision (share by construction, not by proof).
**Spec:**
- The context is the **single source** of the shared label type `A` and the
  encoding `P`.
- It is a **module type** (not a record) because the component params modules
  are module types parameterized by it (Rocq module-type parameters must be
  module types).
- It depends only on lower layers (`Agent` for `EncParams`).
- Standalone: no existing file is touched, so the build is trivially green.

### S2: Migrate the Reducer to the context [done] `eeaa965`

**Code:**
- `Reducer.v`: `ReducerParams (ctx : ComputeUnitContext)` — drop the `A` and `P`
  projections; keep `Parameter S : System ctx.A`. `ReducerSig (clk : ClockCfg)
  (ctx : ComputeUnitContext) (cfg : ReducerParams ctx)`. Rewrite internal
  `cfg.A`/`cfg.P` → `ctx.A`/`ctx.P`.
- Thread `ctx` through the composition chain (add a
  `(ctx : ComputeUnitContext)` binder and pass it to the reducer):
  `MakeLtlCu`, `MakeComputeUnit`, `Infra.MakeInfra`, `MakeController`, `Core`,
  `ComputeUnitSig`.
- Update the composition's `reducer_cfg.A`/`reducer_cfg.P` → `ctx.A`/`ctx.P`:
  `ComputeUnit.v` (`rep_inv`, `unit_progress`, `one_step_soundness`,
  `inv_preservation`), `Core.v` (`rep_inv`), `Infra.v` (`rep_inv`,
  `inv_preservation`), `MakeComputeUnit.v` (`rep_inv`),
  `ComputeUnitProto.v:2921` (`cu_init`'s `PreparedAgent`).
**Tests:** none — pure refactoring (the build is the gate).
**Docs:** update rocqdoc comments that name `reducer_cfg.A` to `ctx.A`; update
the params-module doc comments to say `A`/`P` come from the context.
**Spec:**
- The reducer's label type and encoding now come from the shared context; the
  composition's core laws are stated over `ctx.A`.
- The loader and processor still carry their own `A`/`P` (migrated in S3/S4);
  the composition stays parametric, so no unification is required yet.
- `dune build` green; 0 admits.

### S3: Migrate the Loader to the context [done] `cc0dea4`

**Code:**
- `ActivePairsLoader.v`: `LoaderParams (ctx : ComputeUnitContext)` — drop the
  `A` and `P` projections; keep `Parameter le : ctx.A -> ctx.A -> bool` and
  `Parameter D : Type`. `MemoryReaderSig (ctx : ComputeUnitContext)
  (cfg : LoaderParams ctx)`. `LoaderSig (clk : ClockCfg) (ctx :
  ComputeUnitContext) (cfg : LoaderParams ctx) (rd : MemoryReaderSig ctx cfg)`.
  Rewrite internal `cfg.A`/`cfg.P` → `ctx.A`/`ctx.P`.
- `ComputeUnitProto.v`: `MakeLoaderRequester (clk : ClockCfg) (ctx :
  ComputeUnitContext) (loader_cfg : LoaderParams ctx)`. Re-thread `ctx` in the
  composition (already present from S2).
**Tests:** none — pure refactoring.
**Docs:** update the rocqdoc comments (reader seam, loader contract) to name
`ctx.A`/`ctx.P`.
**Spec:**
- The loader's label type and encoding now come from the shared context.
- After S3 the loader's `A`/`P` are the **same** `ctx.A`/`ctx.P` as the
  reducer's — shared by construction.
- `dune build` green; 0 admits.

### S4: Migrate the Processor to the context [done] `4de9aad`

**Code:**
- `ReductionResultProcessor.v`: `ProcessorParams (ctx : ComputeUnitContext)` —
  drop the `A` and `P` projections; keep `Parameter D : Type`.
  `MemoryWriterSig (ctx : ComputeUnitContext) (cfg : ProcessorParams ctx)`.
  `ReductionResultProcessorSig (clk : ClockCfg) (ctx : ComputeUnitContext)
  (cfg : ProcessorParams ctx) …`. Rewrite internal `cfg.A`/`cfg.P` →
  `ctx.A`/`ctx.P`.
- Re-thread `ctx` in the composition (already present).
**Tests:** none — pure refactoring.
**Docs:** update the rocqdoc comments (writer seam, processor contract) to name
`ctx.A`/`ctx.P`.
**Spec:**
- The processor's label type and encoding now come from the shared context.
- After S4 all three main components (loader, reducer, processor) share
  `A`/`P` by construction.
- `dune build` green; 0 admits.

### S5: Migrate RhsShape to the context (eliminate `RhsShapeParams`) [done] `73627c3`

**Code:**
- `RhsShape.v`: delete `RhsShapeParams` (it only carried `A`).
  `RhsMap (ctx : ComputeUnitContext)`, `RhsMapLaws (ctx : ComputeUnitContext)
  (rm : RhsMap ctx)`, `RhsShapeSig (clk : ClockCfg) (ctx : ComputeUnitContext)`,
  `MakeRhsShape (clk : ClockCfg) (ctx : ComputeUnitContext)`. Rewrite internal
  `cfg.A` → `ctx.A` (in `rhs_map`, `step`, `cycle_bound`, `progress`, `state`).
**Tests:** none — pure refactoring.
**Docs:** update the rocqdoc comments; note that RhsShape now shares `A` with
the rest of the compute unit by construction (this is what enables A7b's wiring
in #76).
**Spec:**
- RhsShape no longer carries its own `A`; it takes the shared context.
- `dune build` green; 0 admits.

**Phase 1 complete** (S1–S5 committed; `dune build` green). All four components
(loader, reducer, processor, rhs-shape) share `A`/`P` by construction via
`ComputeUnitContext`.

---

## S6: Remove `LtlCu.v` (LTL utilization, part 1) [done] `1d571e3`

**Code:** Delete `src/Arch/LtlCu.v` (the `MakeLtlCu` functor + the LTL
rephrasings `ltl_inv_preservation` / `ltl_unit_progress` / `ltl_alloc12_range`
+ `tr_S`). Update the doc comments in `Ltl.v`, `LtlTac.v`, and
`LtlTacSelfTest.v` that reference `[LtlCu]` (they describe it as the
compute-unit application; reword to say the compute-unit application is
deferred / not in the tree). No dune manifest change (dune auto-discovers).
**Tests:** none — pure refactoring (file deletion + doc comments).
**Docs:** the doc-comment updates ARE the documentation; verify no dangling
`[LtlCu]` references remain (`grep -rn LtlCu src/` returns nothing).
**Spec:**
- `LtlCu` is the "rephrase existing lemmas in LTL form" pattern — a #83
  non-goal (a re-statement, not a simplification). It is uninstantiated
  (`MakeLtlCu` has no call sites) and its lemmas are referenced only in doc
  comments, so removal is safe.
- `MakeComputeUnit` remains a valid (uninstantiated) functor — a library
  component the concrete composition will instantiate; no instantiation is
  required in the tree.
- `dune build` green; 0 admits; `grep -rn LtlCu src/` returns nothing.

## S7: Deduplicate the iteration helpers + factor the `completed_reduction` block [done] `fd2ba3c`

**Code:** In `src/Arch/MakeComputeUnit.v`:
1. Eliminate the ~50 redundant local `assert (iter_S : …) { … }` /
   `assert (iter_comm : …) { … }` / `assert (iter_add : …) { … }` blocks that
   re-prove `Inf.iter_S`/`Inf.iter_comm` (already proven in `Infra.v:5493/5502`,
   aliased at the top of the module, :121–124). Replace each use of the local
   `iter_S`/`iter_comm`/`iter_add` with the top-level `Inf.iter_S`/`Inf.iter_comm`
   (or the module-level aliases).
2. Factor the ~27 repeated `unfold completed_reduction` + two-conjunct-split +
   `discriminate` blocks into a small helper tactic (e.g. `cr_split`) and use it
   at each site.
**Tests:** none — pure refactoring (the build is the gate; every touched proof
must still go through unchanged in content).
**Docs:** update any doc comment that references the local re-asserts; note the
dedup in the module header.
**Spec:**
- The local `assert` blocks shadow the top-level `Inf.iter_S`/`Inf.iter_comm`
  lemmas and re-prove them; eliminating them saves ~150–200 lines.
- The repeated `completed_reduction` blocks become one helper tactic.
- `dune build` green; 0 admits; no proof content changes (the dedup must not
  alter what is proved).

## S8: LTL prototype — estimate the pros of the temporal machinery [done] (disposable)

**Code:** A **prototype experiment** (a clearly-marked scratch module,
`src/Arch/LtlPrototype.v`) that takes ONE existing proof (`unit_progress_CtlGet`),
(a) applies the S7 dedup, (b) re-states it in LTL form, (c) proves it with the
`ltl_auto` cascade + the dedup. Measure the code size (native vs prototype).
**Result (lower-bound, on the current monolithic encoding):** Arm A (native FO +
domain macros) = 48 lines; Arm B (LTL + `ltl_auto`) = 49 lines (+2.1%).
`ltl_auto` is a **no-op** on the `BEven (global_cycle_bound s) (fun k => …)`
goal — it absorbs none of the content (witness, bound arithmetic,
`completed_reduction` discrimination, `well_configured` re-establishment are
100% manual in both arms). **This is a lower-bound measurement on the current
encoding, NOT a verdict on LTL for the target sig/clock design** (see the
correction on #92: the monolithic `iter step n s` encoding hides the temporal
structure; the sig/clock decomposition makes it first-class). Scratch file
removed; nothing committed.

---

# Organization phase (single composition point + file splitting)

**Goal:** make the code modular and readable (build stays green at each step)
so the sig/clock decomposition (next phase) is a contained rewrite of
already-organized code. **Pure organization — no proof-content changes.**

**Functor-splitting mechanic (the key risk-reducer):** each concern becomes a
sub-functor over the *same 15 params* that re-establishes the identical local
aliases (`t`/`step`/`Ctrl`/…), so the lemmas move **verbatim** (no reference
rewrites, no proof edits). The top-level `MakeInfra` becomes a thin composition
with one re-export `Definition` per moved lemma — so `MakeComputeUnit.v`'s
**1,613 `Inf.<name>` references stay unchanged**. No dune edits (rocq-dune
compiles in topological order, verified).

**Instantiation chain (current):** `MakeController` ← `Core.v:73` (`Ctrl`) ←
`MakeCore` ← `Infra.v:67` (`Core`) ← `MakeInfra` ← `MakeComputeUnit.v:111`
(`Inf`). `MakeComputeUnit` is instantiated nowhere (uninstantiated library
functor). The wiring is actually in `MakeController` (`ComputeUnitProto.v:2844`),
three levels deep.

**`Infra.v` concerns (12):** C1 core aliases + basic props (41–255); C2 GET
(256–1474); C3 FREE (1509–2441); C4 ALLOC/PA (2442–3362, 4117–4339); C5 SAVE +
eval (3363–3547); C6 bridges (4340–5011); C7 `inv_preservation` +
prepare/reduce/apply bridges (5012–5461); C8 iteration helpers (5493–5516); C9
stays + small progress (5462–6448); C10 big progress (6449–9183); C11
entry/quiescence (9184–9530); C12 step-preservation (9531–9928).
**`MakeComputeUnit.v` concerns (4, linear):** M1 composition+aliases+tactics
(97–176); M2 `ctl_forward`+`ctl_alloc12_range` (179–356); M3 the nine
`unit_progress_Ctl*` + ~30 helpers (357–6390); M4 the `unit_progress` assembly
(6391–6425).

**Definitional-equality risk (flagged):** a lemma in concern X that `rewrite`s a
lemma from concern Y now sees Y's module-qualified `Core`/aliases vs. the
top-level ones. They are **definitionally equal** (both reduce to the same
`MakeController` term), so it *mostly* works, but Coq's `rewrite` can be finicky
about module qualifiers. **Highest-risk sites:** the big progress lemmas (C10)
and the MCU `unit_progress_Ctl*` proofs. **Mitigation:** per-lemma `change` to
the common normal form or qualified `rewrite` — local, build-time-detected, no
proof-content change.

## S9: Fix the stale `MakeComputeUnit.v` header + add a composition map [done] `2186e7b`

**Code:** Rewrite the stale `MakeComputeUnit.v` header (lines 1–42) that wrongly
claims *that* file holds the role adapters / protocol instantiations — they are
in `ComputeUnitProto.v` (`MakeController`). Add a **composition map** documenting
the single top-to-bottom composition point: (1) instantiate the shared core
`Inf`, (2) re-export the core interface, (3) discharge the nine
`unit_progress_Ctl*`, (4) assemble `unit_progress`. **Docs only** — no code
change.
**Tests:** none (comment-only; the build is trivially green).
**Spec:**
- The header accurately describes the composition flow.
- The composition map names the four steps and points to `MakeController`
  (`ComputeUnitProto.v:2844`) as the actual wiring.
- `dune build` green; 0 admits.

## S10: Extract `MakeInfraCore` (C1 + C8) [done] `b478e57`

**Code:** New file `src/Arch/InfraCore.v` — a self-contained sub-functor
`MakeInfraCore` (same 15 params) holding C1 (core aliases + basic props:
`step_ctl`, `cu_drive_preserves_consistent`, `proto_consistent_preserved`) + C8
(iteration helpers `iter_S`, `iter_comm`, **and a new top-level `iter_add`**).
`Infra.v` is **unchanged** in this subtask (the extraction is additive; the
original content is deleted only in S18).
**Tests:** none — pure extraction (the build is the gate).
**Spec:**
- `MakeInfraCore` is a self-contained functor (depends only on `Core` + part
  Sigs).
- `iter_add` is now a top-level lemma (fixes the 16 local re-asserts in
  `MakeComputeUnit.v` — a genuine S7 leftover).
- `dune build` green; 0 admits.

## S11: Extract `MakeInfraGet` (C2, verbatim) [done] `bf9857f`

**Code:** New file `src/Arch/InfraGet.v` — sub-functor `MakeInfraGet` (same 15
params) holding C2 (GET: `get_traj`, `get_bridge`, `get_traj_S`, `PQ_S`,
`get_progress`, `pg_*`), moved **verbatim** (re-establishes the local aliases
from its own `Core.MakeCore` instantiation). `Infra.v` unchanged (deleted in S18).
**Tests:** none — pure extraction.
**Spec:** self-contained functor; lemmas verbatim; `dune build` green; 0 admits.

## S12: Extract `MakeInfraFree` (C3, verbatim) [done] `da74cad`

**Code:** New file `src/Arch/InfraFree.v` — sub-functor `MakeInfraFree` holding
C3 (FREE: `free_traj`, `free_traj_S`, `PF_PQ_S`, `pf_*`), moved verbatim.
`Infra.v` unchanged (deleted in S18).
**Tests:** none — pure extraction.
**Spec:** self-contained functor; lemmas verbatim; `dune build` green; 0 admits.

## S13: Extract `MakeInfraAlloc` (C4, both PA blocks reunited) [done] `6a2907c`

**Code:** New file `src/Arch/InfraAlloc.v` — sub-functor `MakeInfraAlloc`
holding C4 (ALLOC/PA: `pa_aux`, `alloc_traj_S`, `PA_PQ_S`, `pa_*` — the two
blocks at 2442–3362 and 4117–4339 **reunited** in one file), moved verbatim.
`Infra.v` unchanged (deleted in S18).
**Tests:** none — pure extraction.
**Spec:** self-contained functor; lemmas verbatim; `dune build` green; 0 admits.

## S14: Extract `MakeInfraSave` (C5, verbatim) [done] `bf3e81b`

**Code:** New file `src/Arch/InfraSave.v` — sub-functor `MakeInfraSave` holding
C5 (SAVE + eval: `save_traj`, `step_*_eval`, `traj_alloc_shape`), moved verbatim.
`Infra.v` unchanged (deleted in S18).
**Note (S15):** `traj_alloc_shape` is a C4 lemma (not C5) and was relocated to
`InfraAlloc.v` in S15 (its C4 home); `InfraSave` no longer holds it or depends
on `InfraAlloc`.
**Tests:** none — pure extraction.
**Spec:** self-contained functor; lemmas verbatim; `dune build` green; 0 admits.

## S15: Extract `MakeInfraBridge` (C6 + C7, verbatim) [done] `70e6203`

**Code:** New file `src/Arch/InfraBridge.v` — sub-functor `MakeInfraBridge`
holding C6 (bridges: `alloc_bridge`, `free1/2_bridge`, `save_bridge`, endpoints
`alloc1_endpoint_alloc_state` / `alloc2_entry_oom_guard`) + C7
(`inv_preservation` + prepare/reduce/apply bridges + `step_*_eval`), moved
verbatim (modulo mechanical module-alias qualification of cross-concern
references). Needs the C3–C5 trajectories (requires `InfraFree`/`InfraAlloc`/
`InfraSave`; `InfraGet` NOT needed — no `get_traj` refs).
**Non-convertible module projections.** Each C6 bridge is stated over its
trajectory's sub-functor (`alloc_bridge`/`alloc1_endpoint_alloc_state`/
`alloc2_entry_oom_guard` over `IA.*`, `free1/2_bridge` over `IF.*`,
`save_bridge` over `IS.*`). The C5 `step_alloc_eval`/`step_free1_eval`/
`step_free2_eval` are re-proven **locally** over `IA`/`IF` (the `IS` copies are
over `IS.t`, not convertible to `IA.t`/`IF.t`).
**`traj_alloc_shape` moved to `InfraAlloc` (C4 home).** The C4 shape lemma was
misplaced in `InfraSave` (S14); it is a C4 lemma (references `alloc_traj`,
`pa_aux`, `alloc_traj_from_checkready`, `pa_pq_no_done_before_impl_initial_aux`,
`PA_PQ_S`), so it was relocated to `InfraAlloc.v` (stated over IA's own local
aliases, unqualified) and removed from `InfraSave.v` (unused within IS).
`MakeInfraBridge` references it via its own `IA` module alias.
**Tests:** none — pure extraction.
**Spec:** self-contained functor; lemmas verbatim; `dune build` green; 0 admits.

## S16: Extract `MakeInfraStayProg` (C9) + `MakeInfraProgress` (C10) [done] `50fd6ca`

**Code:** New files `src/Arch/InfraStayProg.v` (sub-functor `MakeInfraStayProg`,
C9: stays + small progress) and `src/Arch/InfraProgress.v` (sub-functor
`MakeInfraProgress`, C10: big progress `alloc1/2_progress`, `free1/2_progress`,
`free1/2_stay_when_pending`), moved verbatim. **Highest definitional-equality
risk** (most cross-concern `rewrite`s) — mitigate with per-lemma `change` /
qualified `rewrite` if the build gate flags it.
**Tests:** none — pure extraction.
**Spec:** self-contained functors; lemmas verbatim; `dune build` green; 0 admits.

## S17: Extract `MakeInfraEntry` (C11) + `MakeInfraStepPres` (C12) [done] `82561c2`

**Code:** New files `src/Arch/InfraEntry.v` (sub-functor `MakeInfraEntry`, C11:
entry/quiescence) and `src/Arch/InfraStepPres.v` (sub-functor
`MakeInfraStepPres`, C12: step-preservation `cu_drive_preserves_ctl`,
`step_preserves_*`), moved verbatim.
**Tests:** none — pure extraction.
**Spec:** self-contained functors; lemmas verbatim; `dune build` green; 0 admits.

## S18: Rewrite `Infra.v` as a thin composition + re-export aliases [done] `20b281b`

**Code:** Rewrite `Infra.v` as a thin composition (~150 lines): instantiate each
sub-functor (`MakeInfraCore`, `MakeInfraGet`, …, `MakeInfraStepPres`) and add
**one re-export `Definition` per moved lemma**, so `MakeComputeUnit.v`'s 1,613
`Inf.<name>` references are **unchanged**. Delete the moved content from
`Infra.v`. **Critical gate** — `MakeComputeUnit.v` must compile unchanged.
**Tests:** none — pure reorganization (the build is the gate).
**Spec:**
- `Infra.v` is a thin composition (~150 lines) + re-export aliases.
- `MakeComputeUnit.v` compiles **unchanged** (the re-export aliases cover every
  `Inf.<name>` reference).
- `dune build` green; 0 admits.

## S19: Dedup the iteration-helper re-asserts (finish S7) [done] `4a61cff`

**Code:** Now that `iter_S`/`iter_comm`/`iter_add` are top-level (in
`MakeInfraCore`, S10), eliminate the 28 `assert (iter_S)` + 39 `assert
(iter_comm)` in `Infra*.v` and the 16 `assert (iter_add)` in `MakeComputeUnit.v`
(the file-ordering artifacts that S7 could not finish because the top-level
definitions were defined late / `iter_add` did not exist).
**Tests:** none — pure dedup (every touched proof still goes through).
**Spec:** 0 remaining `assert (iter_S|iter_comm|iter_add)`; `dune build` green;
0 admits; no proof-content change.

## S20: Split `MakeComputeUnit.v` per-phase [done] `9949431`

**Code:** Split `MakeComputeUnit.v` per-phase into 9 new `CU*.v` files (one per
`unit_progress_Ctl*` phase) + `CUHelpers.v` (the ~30 shared helpers), each a
sub-functor over the same 15 params. `MakeComputeUnit.v` becomes a thin
composition (~200 lines) + re-export aliases. The final `unit_progress`
assembly (M4) stays in `MakeComputeUnit.v`. **Split into S20a/S20b if it exceeds
one session.**
**Tests:** none — pure reorganization (the build is the gate).
**Spec:**
- 9 `CU*.v` + `CUHelpers.v` + thin `MakeComputeUnit.v` composition.
- The final `unit_progress` compiles; `dune build` green; 0 admits.

**Ordering:** `S9 → S10 → {S11,S12,S13,S14} → S15 → S16 → S17 → S18 → S19 →
S20`. Parallelizable after S10: S11–S14 and S17. Critical path: `S10 → S15 →
S16 → S18 → S19 → S20`.

---

# Sig/clock decomposition phase (deferred — detail after Organization)

**Goal:** decompose the monolithic compute-unit into CLaSH-idiomatic
sig/clock-equipped modules so the behavioral properties become **inherently
temporal** and the `Ltl`/`LtlTac` layer (currently self-test-only) becomes the
**proof medium**. **LTL incorporation is a hard driver** (user directive): the
signal types and property forms are chosen so the `LtlTac` recognizers *match*
(folded `LeadsTo`/`BAlways`/`BEven` form over `Rtl.sig (Prop)`, never the
unfolded `exists n, n <= bound` form that made S8 a no-op).

**Acceptance criterion:** after the refactor, the representative liveness/safety
properties are (a) stated over component signals in **folded temporal form**,
and (b) proved with the `Ltl`/`LtlTac` layer — or a small set of
content-equipped domain tactics layered on it — as the **proof medium**:
`ltl_leadsto`/`ltl_balways`/`ltl_beven` fire on the shapes, and the global law
is discharged by `LeadsTo_trans` over the local `LeadsTo` hypotheses (real work,
not a no-op). A decomposition that leaves any representative law in the unfolded
form, or that proves the global law by hand-`iter` bookkeeping instead of
`LeadsTo_trans`, **fails** this criterion.

**Shape (from the scope investigation):** each component (Loader / Reducer /
Processor / RhsShape / Controller) gets a sig/clock interface — named signals
(`Rtl.sig` waveforms), a gated step (`Rtl.reg_en` on its phase-enable), and its
local `progress` law re-stated in folded `LeadsTo` form over its own signals.
The composition is a single wiring point (phase → enables, outputs → completion
inputs, data-flow edges); the global law is `LeadsTo (global_cycle_bound s)
(phase = CtlGet) (phase = CtlIdle)` proved by a `LeadsTo_trans` chain over the
local laws. The clock tree is one global master clock with phase-enable gating
(the current time-multiplexed design made explicit). The local content (each
component's witness / per-phase progress) stays manual — its right home is a
small set of **content-equipped domain tactics** layered on `LtlTac`.

**Design decisions (locked with the user, 2026-12-23):**
1. **LTL incorporation: FULL.** Component signatures expose the state as a
   `Rtl.sig` waveform AND state the local `progress` laws in the **folded
   `LeadsTo` form**. The `Ltl`/`LtlTac` layer fires on the **local** laws; the
   global law is a `LeadsTo_trans` chain over them. (Not the "minimal" option —
   the user's standing directive that LTL incorporation is a hard requirement.)
2. **Controller FSM + the 4 protocol handshake FSMs (PG/PA/PS/PF): KEEP IN THE
   CONNECTOR.** Not extracted as components — extracting creates a circular
   dependency in the wiring (controller ↔ parts, protocol ↔ responder). The
   connector is the single, documented composition point (not "thin" in the
   strict CLaSH sense, but readable top-to-bottom).
3. **RhsShape: WIRE IT IN.** The LHS→RHS-sizes lookup feeds the alloc protocol's
   size derivation (replacing the direct `AgentSize` oracle). This is a
   **behavioral change** → a **separate subtask** (not part of the
   pure-Organization phase).

**Signature interface changes (consequence of decision 1):** all 9 component /
seam signatures (`LoaderSig`/`ReducerSig`/`ReductionResultProcessorSig`/
`RhsShapeSig`/`AllocatorSig`/`ActivePairsStorageSig`/`MemSig`/`MemoryReaderSig`/
`MemoryWriterSig`) expose the state as a `Rtl.sig` waveform + the local law in
the folded `LeadsTo` form; the 2 seams (`MemoryReaderSig`/`MemoryWriterSig`)
also gain a `clk : ClockCfg` param. `AgentSizeSig`/`AgentTag`/
`ComputeUnitContext` are **resources** (not components) — unchanged, passed to
the composition.

**The bridges' fate (consequence of the connector's `reg_en` wiring):** the 8
trajectory-equivalence bridges (`get_bridge`/`alloc_bridge`/`free1_bridge`/
`free2_bridge`/`save_bridge`/`prepare_bridge`/`reduce_bridge`/`apply_bridge`)
are **replaced** by the connector's wiring (the part's trajectory is the
composite's trajectory *by construction* via the `reg_en` phase-enable gating →
trivial definitional equalities). Only `inv_preservation` **survives**
(re-expressed as an `Always` law over the composite trace).

*(Detail the atomic subtasks after the Organization phase lands.)*
