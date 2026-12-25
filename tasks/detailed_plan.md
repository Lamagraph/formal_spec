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

## Phases (status aligned 2026-12-24)

- **Phase 1 (S1–S5) [done]:** shared `ComputeUnitContext` (Option C); `A`/`P`
  shared by construction; `RhsShapeParams` eliminated.
- **Phase 2 (S6–S9) [done]:** `LtlCu.v` removed (#83 non-goal), dedup of
  `iter_*` helpers, stale header/composition map fixed.
- **Phase 3 (S10–S20) [done]:** `Infra.v` split into 11 sub-functors + thin
  composition/re-export; `MakeComputeUnit.v` split into 9 per-phase `CU*`
  functors + thin composition; dead concrete `MakeRhsShape` removed.
- **Phase 4 (S21–S27, S31–S32) [done]:** `Rtl` gated-trajectory foundations;
  folded `LeadsTo` `progress_sig` + `Rtl.sig` state waveforms in all part/seam
  signatures; `ChannelSig` interface (Option 1) + shared `ChannelPhase` +
  width-parameterized cost model + all four channel instances; `clk` ripple.
- **Phase 5 (S29a–S29d, S30) [active]:** `reg_en`-gated single connector +
  definitional part trajectories + bridge deletion; additive global
  `unit_progress_sig` via `LeadsTo_trans`.

**Decisions locked (see #92 comments):**
- **Option 1 for channels** (`8022943827`): `ChannelSig` is an **interface only**
  over the generalized `Proto*` shape; no generic `MakeChannel`; `MakeProtocol`
  is dead code. Width is a CU-signature-level parameter (`ChannelWidth`)
  enabling per-instance communication-cost estimation (`transfer_cycles`).
- **S33 descoped** (`8023502502`): Infra call sites stay on the unfolded uniform
  `pprogress` core; folded `progress_sig` feeds S30. See Design Notes.
- **S28 / A7b transferred to #76** (`8023923217`, `8024499984`,
  `8024503705`): RhsShape wiring is #76's A7b, resumed on top of #92.
- **S29 = full `reg_en` rewrite + delete all bridges; S30 = additive
  `unit_progress_sig` via `LeadsTo_trans`** (user decisions, 2026-12-24).

**Next-step order:** finish S29a–S29d and S30 on this branch → code review →
quality gate → merge #92 to `dev` → resume #76 A7b on top (do not apply the
stale pre-rebase stash).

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

**The bridges' fate (consequence of the connector's `reg_en` wiring):** the 8
trajectory-equivalence bridges (`get_bridge`/`alloc_bridge`/`free1_bridge`/
`free2_bridge`/`save_bridge`/`prepare_bridge`/`reduce_bridge`/`apply_bridge`)
are **replaced** by the connector's wiring (the part's trajectory is the
composite's trajectory *by construction* via the `reg_en` phase-enable gating →
trivial definitional equalities). Only `inv_preservation` **survives**
(re-expressed as an `Always` law over the composite trace).

**Ordering:** `S21 → S22 → S22b → S31 → S32 → S33 → S34 → S35 → S29 → S30`;
S27 and S28 are independent (any time after S22b). **Critical path:**
`S21 → S22 → S22b → S31 → S29 → S30`.

## S21: Gated-trajectory foundations in `Rtl`/`Util` [done] `825f1ed`

**Code:** In `src/Arch/Rtl.v` (+ `src/Arch/Util.v` if needed), add the lemmas
that let a `reg_en`-gated waveform be reasoned about as an `iter` trajectory:
- `reg_en_iter` : if `en k = true` for all `k < n`, then
  `reg_en a0 en s n = iter (fun a => s (pred ...))` — stated precisely against
  the actual `reg_en`/`unfold` definitions (read `Rtl.v` first; the gated
  step reads `s k` at cycle `k`, so the trajectory form is a shifted `iter`).
- `sig_iter` : `fun k => iter step k s0` is the `sig` of the ungated register
  (`reg_init`/`unfold`) from `s0` — the bridge between the `iter` world
  (existing proofs) and the `sig` world (new signatures).
- `sig_const_step` / `en_true` helpers as needed by S22.
**Tests:** none — pure lemmas (build is the gate).
**Spec:** `dune build` green; 0 admits; every new lemma proved by induction on
the cycle count only (no component content).

## S22: The folded-law pattern in one signature (pilot: `ReducerSig`) [done] `d18f309`

**Code:** In `src/Arch/Reducer.v`, add to `ReducerSig` (keeping the existing
`step`/`done`/`cycle_bound`/`progress` Parameters):
- `sig_state : Rtl.sig state` (the state waveform from `init`) — as a
  `Parameter` with `sig_state 0 = init` and
  `sig_state (S k) = step (sig_state k)` laws (or a single `sig_state_unfold`
  law proved from `unfold`).
- `progress_sig : LeadsTo (cycle_bound init) (fun _ => busy (sig_state 0) = true)
  (fun k => done (sig_state k) = true)` — the folded form of `progress`.
  Prove it *from* `progress` (witness transport via S21) inside the signature
  file as a `Lemma` deriving `progress_sig` from the `progress` Parameter —
  no signature change to `progress` itself.
**Tests:** none — pilot only.
**Spec:** pattern frozen for S23–S27: (a) waveform Parameter + unfold law,
(b) folded `LeadsTo` law derived from the existing unfolded `progress`,
(c) `LtlTac` recognizer fires on the folded shape (verified in a throwaway
`Check`/self-test line, then removed). `dune build` green; 0 admits.

## S22b: Domain tactics layered on `LtlTac` [done] `de439c3`

**Code:** In `src/Arch/LtlTac.v`, add the small set of **content-equipped
domain tactics** the phase-law replacements (S23–S27) need — each a thin
combinator over existing `Ltl` lemmas, never a re-proof:
- `ltl_enable`: phase-enable gating — from a `reg_en` state waveform and an
  enable held `true` on `[0, k)`, rewrite the state at `k` via
  `reg_en_all_true` (S21) to the ungated trajectory.
- `ltl_sticky`: monotone/sticky predicate propagation — from `P` at cycle `k`
  and a step-preservation hypothesis, extend `P` to all later cycles (the
  `done_sticky` / `out_sticky` pattern).
- `ltl_first`: first-hit pinning — from `BEven` + `BAlways` of `~P` before the
  witness, pin the witness as the first `P` cycle (the `first_true` /
  first-Done pattern in `InfraProgress`).
**Tests:** extend `LtlTacSelfTest.v` with one self-test per tactic.
**Spec:** `dune build` green; 0 admits; each tactic is a combinator over
`Ltl`/`LtlTac` lemmas only (no duplicated `iter` bookkeeping).

## S23: Sig/clock conversion — `LoaderSig` + `MemoryReaderSig` (seam) [done] `993262c`

**Code:** `MemoryReaderSig` gained `clk : ClockCfg` (rippled through
`LoaderSig` and all instantiations); `sig_state` + `progress_sig` added to
both signatures; derived fields restated in `MakeReaderSeam.Rd`.
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on the waveform and folded law.
**Spec:** `dune build` green; 0 admits; all instantiations updated for `clk`.
*Note:* per S33 descope, Infra call sites remain on the unfolded `progress`
core; `progress_sig` feeds S30.

## S24: Sig/clock conversion — `ReductionResultProcessorSig` + `MemoryWriterSig` (seam) [done] `7b75a0b`

**Code:** `MemoryWriterSig` gained `clk : ClockCfg` (rippled through
`ReductionResultProcessorSig` and all call sites); `sig_state` +
`progress_sig` added to both; derived fields restated in `MakeWriterSeam.Wr`.
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on the waveform and folded law.
**Spec:** `dune build` green; 0 admits. Infra call sites remain on the
unfolded core (S33 descope).

## S25: Sig/clock conversion — `AllocatorSig` [done] `191e100`

**Code:** `sig_state ar fr s` + folded `progress_alloc_sig` /
`progress_free_sig` (`LeadsTo (cycle_bound s ar fr)`), derived from the
`progress_alloc` / `progress_free` parameters via `sig_state_iter`.
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on the held-input waveform and both folded laws.
**Spec:** `dune build` green; 0 admits; `AllocatorSig` already had `clk`.

## S26: Sig/clock conversion — `ActivePairsStorageSig` [done] `4b9ceb2`

**Code:** `sig_state gr sr s` + folded `progress_get_sig` /
`progress_save_sig` (`LeadsTo (cycle_bound s gr sr)`), derived from
`progress_get` / `progress_save` via `sig_state_iter`.
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on the held-input waveform and both folded laws.
**Spec:** `dune build` green; 0 admits.

## S27: Sig/clock conversion — `MemSig` [done] `0c88deb`

**Code:** `sig_state rin win s` + folded `progress_read_sig` /
`progress_write_sig` (`LeadsTo cfg.read_lat` / `LeadsTo cfg.write_lat`).
**Hard constraint preserved:** `Mem` stays an abstract `MemSig` param
everywhere; no compute-unit ↔ `Mem` dependency is introduced.
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on the held-input waveform and both folded laws.
**Spec:** `dune build` green; 0 admits; `grep` confirms no new `Mem`
instantiation in the compute-unit layer.

## S31: `ChannelSig` + shared phase + cost model [done] `f26fc10`, `48500e2`

**Code:** New file `src/Arch/ChannelSig.v`:
- `ChannelPhase` — the single shared phase inductive (all four `Proto*`
  functors previously each defined an identical copy; unified, with a
  `phase_of` window per functor). `MakeController`'s qualified
  `PG.CheckReady` etc. now use the shared constructors.
- `transfer_cycles width bits` = ceil(`bits` / `width`) with
  `transfer_cycles_0` / `transfer_cycles_covers` — the communication-cost
  model.
- `ChannelWidth (p)` — **compute-unit signature-level parameter bundle**:
  `width`, `width_pos`, `size : p.R -> nat`. Each future instance supplies
  its own width.
- `ChannelBody (p) (cfg) (Req) (Resp)` — the generalized shape
  (`Snap`/`state`/`phase_of`/`pstep`/`PQ` + `PQ_step`/`resp_valid`/
  `pprogress`/`correct`), plus the folded laws as `Definition`/`Lemma`
  over its own items (the S22 `ReducerSig` pattern): `sig_state`
  (projection of `PQ`), `is_done_at` / `is_handshake_at`,
  cost-aware `cycle_bound` (responder bound + 1 + transfer cost), and
  `progress_sig` (folded `LeadsTo`, derived from `pprogress`).
- `ChannelSig` — thin `Include (ChannelBody …)`; `MakeChannelSig` — the
  single generic wrapper (body → signature). No migration, no behavior
  change: the controller is untouched.
**Tests:** none — the build is the gate.
**Spec:** `dune build` green; 0 admits; no `MakeProtocol` shape used
(`MakeProtocol` is dead code, never instantiated — Option 1 decision,
#92 comment 8022943827).

## S32: Instantiate all four channels as `ChannelSig` [done] `f733fa8`

**Code:** In `ComputeUnitProto.v`, for each of Get/Alloc/Save/Free:
- a `ChannelWidth` bundle module (own `width` + `size` per channel);
- a thin `Body : ChannelBody …` alias module over the existing
  `state`/`phase_of`/`pstep`/`PQ`/`pcorrect` (`resp_valid` from the
  responder adapter), with `PQ_step` by `reflexivity`;
- `Module Sig := MakeChannelSig … Body.`
- `pprogress` in the uniform core form: Get/Alloc/Free project their
  existing `pprogress` (drop the first-`Done` minimality where present,
  convert `is_done_at` to `phase_of … = Done`); **Save** requires
  strengthening its `pprogress` statement (it currently proves only
  `is_done`) to the uniform core (`c > 0`, responder-trajectory equality).
**Tests:** none — the build is the gate.
**Spec:** `dune build` green; 0 admits; all four channels expose
`progress_sig`; `Proto*` unfolded `pprogress`/`pcorrect` retained as the
body sources.

## S29a: `reg_en`-gated part waveforms in the connector [done] `9b91182`

**Code:** Inside `MakeCore`/`CoreSig` in `Core.v` (local `Ctrl` alias only —
S18 convertibility trap; **no** standalone `Connector.v`), add
`Require Import Rtl.` / `Ltl.` (layering-safe, analysis-4 §5) and define:
- `cu_sig (s : t) : Rtl.sig t := Ltl.trace_of_step step s`
  (`step := Ctrl.cu_step`, `Core.v:285`; `Ltl.trace_of_step`, `Ltl.v:88`);
- per-part enable waveforms `en_stor`/`en_alloc`/`en_load`/`en_red`/
  `en_proc : Rtl.sig bool` — a **joint match on `(cu_ctl, cu_proto)`**, true
  exactly on the `cu_drive` driving arms (pinning the proto shape; false on
  invalid combinations, `ComputeUnitProto.v:3570`);
- per-part **candidate** waveforms `<p>_cand s k := p (cu_drive (cu_sig s k))`
  — **composite-referencing** (the pointwise part-step over the composite
  state at cycle `k`; NOT a held-input `Rtl.unfold` — see Proof Plan,
  rejected alternatives);
- per-part **gated waveforms** `<p>_sig s := Rtl.reg_en (p s) (en_<p> s)
  (<p>_cand s)` (`Rtl.reg_en`, `Rtl.v:170`);
- the five **wiring laws** `p (cu_sig s k) = <p>_sig s k` for
  `p ∈ {cu_stor, cu_alloc, cu_load, cu_red, cu_proc}` — unconditional (all
  start states, including invalid `cu_ctl`/`cu_proto` combinations).
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on the single wiring point: enable derivation (the
`cu_drive` validity window), candidate = pointwise part-step over the
composite state, data-flow edges, and why part trajectories are
`reg_en`-gated by construction.
**Spec:** `dune build` green; 0 admits; **all existing `*_bridge` lemmas and
their call sites stay untouched** in this increment (S29b/S29c migrate them);
the five wiring laws are the only reusable bridge-free equalities.

#### Proof Plan (synthesized from 4 analysts, `tasks/proof_notes/92/S29a/analysis-{2,3,4}.md`)

**Final statement.** For each part projection `p ∈ {cu_stor, cu_alloc,
cu_load, cu_red, cu_proc}`:
`Lemma wiring_<p> (s : t) (k : nat) : p (cu_sig s k) = <p>_sig s k.`
with `cu_sig s := Ltl.trace_of_step step s`, `<p>_sig s := Rtl.reg_en (p s)
(en_<p> s) (<p>_cand s)`, `en_<p> s k` = joint match on
`(cu_ctl (cu_sig s k), cu_proto (cu_sig s k))` true only on the driving arms,
`<p>_cand s k := p (cu_drive (cu_sig s k))`.

**Lemma decomposition (final, ordered):**
- **L1** `cu_drive_ctl : cu_ctl (cu_drive st) = cu_ctl st` — shared; every
  `cu_drive` branch keeps the phase (45 trivial cases).
- **L2a–e** `cu_step_<p> : p (cu_step st) = p (cu_drive st)` — ×5; every
  `cu_step` branch carries the part fields from `st' := cu_drive st`
  (~18 cases each using L1).
- **L3a–e** `en_<p>` — ×5 Definitions (joint match, no proof).
- **L4a–e** `<p>_cand` — ×5 Definitions (no proof).
- **L5a–e** `hrel_<p> : p (cu_drive (iter cu_step k s)) = if en_<p> s k then <p>_cand s k else p (iter cu_step k s)` — ×5 case analyses; the driven arms are reflexive (by L4), the non-driven arms close by `simpl`; **`repeat (rewrite let_pair_eq)`** is required in the stor/alloc driven arms to zeta-reduce the `pstep` pair-lets (cheatsheet (e): pair-`let` reduction barrier).
- **L6** `wiring_generic` — the **single** induction on `k`:
  `∀ A (p : t → A) s (en : nat → bool) (cand : nat → A), (∀ st, p (cu_step st) = p (cu_drive st)) → (∀ k, p (cu_drive (iter cu_step k s)) = if en k then cand k else p (iter cu_step k s)) → ∀ k, p (iter cu_step k s) = reg_en (p s) en cand k`.
- **L7a–e** `wiring_<p>` — ×5 instantiations of L6 with `cu_step_<p>` /
  `hrel_<p>`, then `unfold cu_sig, <p>_sig`.

**Dependency graph:** L1 → L2a–e; L3/L4 → L5a–e; {L2_p, L5_p} → L7_p via L6.
**Independent groups:** Group A (L1, L6 — shared, no per-part dependency)
then Group B (the 5 parts, disjoint).

**Per-lemma strategy + proof aids:**
- L1: `unfold cu_drive. destruct (cu_ctl st) eqn:Hph; destruct (cu_proto st) eqn:Hpr; simpl; reflexivity.`
- L2: `unfold cu_step. rewrite (cu_drive_ctl st). destruct (cu_ctl st) eqn:Hph; simpl; reflexivity.` (all branches yield `p st'`; the `if`-branches need no destruct — `simpl` computes the `mkCuState` projection).
- L5: `set (st := iter cu_step k s). unfold en_<p>, <p>_cand. destruct (cu_ctl st) eqn:Hph; destruct (cu_proto st) eqn:Hpr; repeat (rewrite let_pair_eq); simpl; reflexivity.`
- L6: `intros A p s en cand Hpf Hrel. induction k as [|k IH]. - apply reg_en_0. - rewrite reg_en_spec. rewrite <- IH. rewrite (Util.iter_S _ cu_step k s). rewrite (Util.iter_comm _ cu_step k s). rewrite (Hpf (iter cu_step k s)). exact (Hrel k).`
- L7: `unfold cu_sig, <p>_sig. apply (wiring_generic _ (fun st => p st) s (en_<p> s) (<p>_cand s)); [intros; apply cu_step_<p> | intros; apply hrel_<p>].`

**Rejected alternatives (and why):**
- **Held-input `Rtl.unfold` candidate (original sketch)** — REFUTED:
  `reg_en` gates a *fixed* candidate (1-cycle delay; `reg_en_all_true :
  reg_en a0 en s k = s (k-1)`), and a held-input part trajectory ignores the
  holding in disabled cycles. `Compute` counterexample: part step `x+1`,
  enabled at cycle 0 only, initial state 5 → held-input candidate gives 5
  where the actual part state is 6 at cycle 1 (analysis-2.md).
- **New `Rtl.gated_unfold` primitive (analysis-4)** — subsumed: the
  composite-referencing candidate + existing `reg_en` is the same object and
  reuses the S21 infrastructure (A3: registers are named `unfold` instances —
  `reg_en` already is one).
- **Five separate inductions** — the scaffolding (base `reg_en_0`; step
  `reg_en_spec` + `iter_S`/`iter_comm` + Hpf + Hrel) is identical; factored
  into L6 (analysis-3).
- **Standalone `Connector.v` functor** — S18 non-convertibility risk (a
  separately-instantiated `MakeCore` is not convertible); in-place
  `MakeCore`/`CoreSig` extension is lower risk (analysis-3 R5, analysis-4 §6).
- **Valid-state-only statement** (`proto_consistent s` hypothesis) — weaker;
  the joint-match enable makes the law unconditional (analysis-2).

**Placement:** declarations in `CoreSig` (before `End CoreSig.`, `Core.v:230`);
implementations in `MakeCore` (before `End MakeCore.`, `Core.v:501`), local
`Ctrl` alias only.

**Reconciliation with analysis-1 (lens: Infrastructure).** Lens 1's two
findings target the *earlier* formulation (conditional law with a
stay-window precondition + part-local candidate waveform): (1) the
"candidate off-by-one" is exactly the refuted held-input-candidate error
(see rejected alternatives above) — the composite-referencing candidate
`<p>_cand s k := p (cu_drive (cu_sig s k))` is the "one step ahead" object
lens 1 identifies, spelled directly; (2) the "state-argument mismatch
blocks the generic lemma for stor/alloc" applies only when the candidate
is a part-local waveform that the induction must expand via a candidate
recurrence. With the composite-referencing candidate passed **opaquely**
to `wiring_generic` (hypothesis `Hrel`), the induction step never expands
`cand k` in terms of `cand (k-1)`: the enabled arm is reflexive (both
sides are literally `p (cu_drive st)`) and the disabled arms close by
`simpl` (the arm carries `p` unchanged). No `wiring_law_joint` /
input-matching premise is needed. Lens 1's infrastructure catalog
(`reg_en_*`, `iter_S`/`iter_comm`, `let_pair_eq`, `step_*_eval`, S18
`Definition`-not-`Parameter` lesson) is incorporated.

## S29b: Restate the 5 channel bridges as connector joint wiring laws [done] `3acc2ef`

**Design note (user decision, 2026-12-24):** the 5 channel bridges prove the
**joint** (protocol × part) trajectory — both `cu_proto (iter step n s) =
PLGet gst` and `cu_stor (iter step n s) = stor`. The S29a part-only wiring
laws cover only the part component; the protocol component is irreducible
content. The bridges are therefore **restated in the connector** over
`cu_sig` (definitionally the same statement — `cu_sig s n = iter step n s` —
same proof content), satisfying the "no `*_bridge` lemmas remain" grep; the
proof content is preserved, not re-proven.

**Supporting cast (grounded 2026-12-24):** the 5 bridges reference the 4
protocol `*_traj` fixpoints (`get_traj` `InfraGet.v:106`, `alloc_traj`
`InfraAlloc.v:134`, `free_traj` `InfraFree.v:108`, `save_traj`
`InfraSave.v:126`) and 5 `step_*_eval` lemmas (`step_get_eval`
`InfraGet.v:121`, `step_alloc_eval` `InfraBridge.v:182`, `step_free1_eval`
:561, `step_free2_eval` :688, `step_save_eval` `InfraSave.v:220`) in their
statements/proofs. `Core.v` cannot import `Infra*` (dependency direction),
so the supporting cast **moves into `MakeCore` too** and is **re-aliased** in
the `Infra*` modules (`Definition X := Core.X.` — transparent to all existing
call sites, since every local `t`/`Ctrl`/`Stor`/`Alloc` alias is
definitionally the shared `Core` instance, S18). All 4 `*_traj` bodies
reference only `Ctrl.P*/Rp.step` + part types (available in `MakeCore`).

**Code (3 buildable increments):**
1. Move the 4 `*_traj` fixpoints into `MakeCore` (declare types in
   `CoreSig`); replace the local `Fixpoint` in `MakeInfraGet`/`MakeInfraAlloc`/
   `MakeInfraFree`/`MakeInfraSave` with `Definition X_traj := Core.X_traj.`.
2. Move the 5 `step_*_eval` lemmas into `MakeCore` (declare in `CoreSig`);
   replace the local copies in `MakeInfraGet`/`MakeInfraBridge` (IA/IF
   versions)/`MakeInfraSave`/`MakeInfra` with `Definition X := Core.X.`.
3. Move the 5 bridges into `MakeCore` as `joint_wiring_get`/`_alloc`/
   `_free1`/`_free2`/`_save`, restated over `cu_sig` (`iter step n s` →
   `cu_sig s n`; the `IA.t`/`IF.t`/`IS.t` spellings → the local `t`); declare
   in `CoreSig`. Delete the 5 old bridge lemmas + the `Infra.v` re-exports
   (`alloc_bridge` :390, `free1_bridge` :400) + the `InfraBridge.v` internal
   use (:335); migrate all call sites (`Inf.*`/`IB.*`/`ISP.IB.*`/local) to
   the connector names.
**Tests:** none — the build is the gate (no `Admitted` placeholders during
migration; each increment builds green before the next).
**Docs:** rocqdoc on the joint wiring laws: the protocol × part trajectory
over the composite trace, and their relation to the S29a part-only wiring
laws.
**Spec:** `dune build` green; 0 admits; `grep -E 'Lemma .*_bridge'
src/Arch/*.v` returns nothing; the 5 joint wiring laws check with unchanged
statements modulo `cu_sig`; all `*_traj`/`step_*_eval` call sites unchanged
(transparent re-alias).

## S29c: Delete the 3 direct-drive bridges (subsumed by the S29a wiring laws) [done] `a0798c9`

**Code:** The direct-drive bridges' content (`cu_load (iter step n s) =
iter Loader.step n (cu_load s)` under a stay-condition) is strictly
subsumed by the S29a wiring law (unconditional) + an all-true corollary.
Add the corollary in `Core.v`:
`wiring_all_true_<p> : (forall j, j < n -> en_<p> s j = true) -> <p>_sig s n = iter (<part step>) n (p s)`
(for `p ∈ {load, red, proc}`; proved by induction using the wiring law).
Then delete `prepare_bridge_aux`/`prepare_bridge` (`InfraBridge.v:943,1032`),
`reduce_bridge_aux`/`reduce_bridge` (:1083,1168),
`apply_bridge_aux`/`apply_bridge` (:1219,1305) + the `Infra.v` re-export
(:473); migrate all call sites to the wiring law / all-true corollary.
Verify no `*_bridge` lemma remains anywhere in `src/Arch/*.v` (~50 call
sites migrated across `Infra*`/`CU*`; bridge factoring #88 is thereby
superseded).
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on the all-true corollary (the stay-condition case of the
wiring law).
**Spec:** `dune build` green; 0 admits; `grep -E 'Lemma .*_bridge' src/Arch/*.v`
returns nothing; no consumer statement changed.

## S29d: Connector as the single documented wiring point + folded invariant [done] `b73c6eb`

**Code:** Finalize `Core.v`/`ComputeUnitProto.v` as the single composition
point: controller FSM + 4 protocol handshake FSMs (PG/PA/PS/PF) stay here
(decision 2), the 4 `ChannelSig` instances (S32) and the S29a `reg_en`
enables/data-flow edges are presented in one top-to-bottom wiring section;
add `inv_preservation_sig` — the `Ltl.Always` corollary of the surviving
`inv_preservation` over `cu_sig` (`Ltl.v:100`, `Always_BAlways` :190).
**Tests:** none — the build is the gate.
**Docs:** rocqdoc header / wiring map in `Core.v` and `ComputeUnitProto.v`;
check `docs/design.md` alignment per the `documentation` skill.
**Spec:** `dune build` green; 0 admits; connector readable top-to-bottom;
no `*_bridge` lemma remains; `inv_preservation_sig` checks.

## S30: Additive global law `unit_progress_sig` via `LeadsTo_trans`

**Code:** New file `src/Arch/CUGlobal.v` (functor over the
`MakeComputeUnit` parameters) or an additive section in `MakeComputeUnit.v`:
- `sig_state (s : Inf.t) : Rtl.sig Inf.t := Ltl.trace_of_step Inf.step s`
  (equivalently `Rtl.unfold s Inf.step (Rtl.sig_const tt)`; `Rtl.sig_iter`,
  `Rtl.v:281`);
- state the folded global law over the composite trace:
  `LeadsTo (Inf.Core.global_cycle_bound s) (fun k => k = 0 /\ Inf.Core.well_configured s /\ Inf.Core.has_reducible_pair s) (fun k => Inf.Core.completed_reduction s (sig_state s k))`
  (`Ltl.LeadsTo`, `Ltl.v:129`; `completed_reduction`, `Core.v:311`);
- prove it as a `Ltl.LeadsTo_trans` chain (`Ltl.v:271`) over the local folded
  `LeadsTo` laws: channel `progress_sig` (`ChannelBody`/`MakeChannelSig`),
  part `progress_sig` (`Reducer`, `Loader`, `MemoryReader`, `Processor`,
  `MemoryWriter`, `Allocator`, `ActivePairsStorage`, `Mem`), gated by the
  S29a `reg_en` enables; discharge each link with
  `ltl_leadsto`/`ltl_balways`/`ltl_beven` (`LtlTac.v:232–298`) and the S22b
  domain tactics `ltl_enable`/`ltl_sticky`/`ltl_first` (:425–457); sum link
  bounds ≤ `global_cycle_bound s` by `lia`. Where a phase link's folded law
  lacks a conjunct needed by the composite step, derive that single link
  from the existing `unit_progress_Ctl*` lemma via `unfold LeadsTo; sig_iter`
  (one line) so the chain remains `LeadsTo_trans`-composed.
- **`unit_progress` (`MakeComputeUnit.v:617`) is kept unchanged** (additive
  delivery, per user decision 2026-12-24); no native unfolded proof is retired.
**Tests:** none — the build is the gate.
**Docs:** rocqdoc on `unit_progress_sig` stating its relation to
`unit_progress` and the `LeadsTo_trans` chain.
**Spec:** acceptance criterion — global law in folded temporal form proved
by `LeadsTo_trans` over local folded laws with `LtlTac`/`ltl_*` firing;
`dune build` green; 0 admits in `src/Arch`; `rocqchk` clean;
`dune build @doc` clean.

**Done (2026-12-25, commit `8fb9e0c`):** all nine links proved in
`src/Arch/CUGlobal.v` (L4–L6, L8 and the `unit_progress_sig` assembly
in the final commit; L1–L3, L7, L9 earlier), `dune build` green, 0
`Admitted` in the file. Implementation notes (deviating from the
original proof plan above, as validated during proving): the links are
proved directly from the per-phase progress lemmas (`Inf.alloc1/alloc2
_progress`, `RD.reduce_progress_stay`, `Inf.apply_to_free1`,
`Inf.free1/2_progress`) rather than via channel `progress_sig` bridges;
bounds are re-indexed to the original entry state by threading
`cu_red`/`cu_proc` carries through the `at_*` predicates; the
`at_Free1`/`at_Free2` carries are `PF.Rp.cycle_bound ≤ cb A2`
inequalities (not `cu_alloc` equalities); `at_Save` is `cu_ctl`-only;
`unit_progress_sig`'s antecedent includes `cu_ctl s = CtlIdle`, and
the `s <> s'` close uses the `terminal_loader_populated` helper.

#### Proof Plan (synthesized from 4 Phase-1 analysts, `tasks/proof_notes/92/S30/analysis-{1..4}.md`)

**Statement (CONFIRMED CORRECT as-is — analyst-2 verdict, no revision).**
```coq
Definition sig_state (s : Inf.t) : Rtl.sig Inf.t := Ltl.trace_of_step Inf.step s.
Lemma unit_progress_sig (s : Inf.t) :
  Ltl.LeadsTo (Inf.Core.global_cycle_bound s)
    (fun k => k = 0 /\ Inf.Core.well_configured s /\ Inf.Core.has_reducible_pair s)
    (fun k => Inf.Core.completed_reduction s (sig_state s k)).
```
The `k = 0` pinning (identical shape to the channel `progress_sig` antecedent,
`ChannelSig.v:269`) collapses the `LeadsTo` to exactly the unfolded
`unit_progress` consequent; the bound matches; the `s <> s'` conjunct is
handled identically (the witness `n ≠ 0`, via `reduction_terminal_loader_populated`).
**The proof MUST be the `LeadsTo_trans` chain** (the acceptance criterion
requires "proved by `LeadsTo_trans` over local folded laws with `LtlTac`/`ltl_*`
firing") — NOT the trivial 4-line direct fold of `unit_progress` (which is
logically equivalent but does not satisfy the criterion).

**Home (layering — no cycle).** New file `src/Arch/CUGlobal.v`:
`Module MakeCUGlobal (clk) (ctx) (alloc_cfg) (Alloc) … (agent_tag)
(Inf : Infra.InfraSig clk ctx alloc_cfg Alloc …)` — the SAME parameter list +
`Inf` parameter as the `CU*` modules (`CUIdle.MakeIdle`, `CUIdle.v:31,45`).
`MakeComputeUnit` instantiates `Module Global := MakeCUGlobal … Inf.` (mirroring
the `Module Idle := CUIdle.MakeIdle … Inf.` pattern) and re-exports
`unit_progress_sig` (additive). Dune: add `CUGlobal.v` to the `Arch` library,
depending on `Infra` / `Core` / `Ltl` / `LtlTac` (no cycle: `MakeCUGlobal` →
`Infra` → `Core`; `MakeComputeUnit` → `MakeCUGlobal`). Fallback if the functor
setup fights us: an additive section in `MakeComputeUnit.v` after `unit_progress`.

**The chain (9 links over the composite trace `sig_state s k`).**
Intermediate predicates CARRY `well_configured` forward (DECISION — the next
link's local-law premises, e.g. "reducer busy", are `well_configured` conjuncts
that CANNOT be derived from the phase alone; rejected: minimal `cu_ctl = P`
(analyst-3) and entry-pinned `k = 0` (analyst-4, only valid for link 1)):
```
at_P s k := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = P
```
Links `Li : LeadsTo (ni s) (at_(P(i-1)) s) (at_(Pi) s)` for the phase sequence
`CtlIdle → CtlGet → CtlPrepare → CtlAlloc → CtlReduce → CtlApply → CtlFree1 →
CtlFree2 → CtlSave → CtlIdle`. The first link's antecedent is the entry
condition `fun k => k = 0 /\ well_configured s /\ has_reducible_pair s /\
cu_ctl s = P` (which implies `at_P s 0`); the assembly dispatches on `cu_ctl s`
(9 cases, as in `unit_progress`) and chains the links from the initial phase to
`CtlIdle` via `LeadsTo_trans`, then converts the terminal
`at_CtlIdle s j` to `completed_reduction s (sig_state s j)` (the `s <> s'`
conjunct via `reduction_terminal_loader_populated`).

| # | Link | Bound `ni s` | Discharger (local folded law) | Composite↔partial bridge |
|---|------|-------------|-------------------------------|--------------------------|
| L1 | Idle→Get | `1` | `step_idle_to_get` (1 step) | none (controller only) |
| L2 | Get→Prepare | `PG.Rp.cb (…) + 5` | PG **channel** `progress_sig` | `joint_wiring_get` + `get_traj_from_checkready` + `step_get_eval` |
| L3 | Prepare→Alloc | `Loader.cb` | **Loader** `progress_sig` | `wiring_all_true_load` + `step_prepare_eval` |
| L4 | Alloc→Reduce | `PA.Rp.cb (…) + PA.Rp.cb (…) + 7` | PA **channel** `progress_sig` (alloc1+alloc2, FOLDED into one link) | `joint_wiring_alloc` + `alloc_traj_from_checkready` + `step_alloc_eval` |
| L5 | Reduce→Apply | `Reducer.cb` | **Reducer** `progress_sig` | `wiring_all_true_red` + `reduce_stay_when_notdone` + `step_reduce_eval` |
| L6 | Apply→Free1 | `Processor.cb` | **Processor** `progress_sig` | `wiring_all_true_proc` + `step_apply_eval` |
| L7 | Free1→Free2 | `PF.Rp.cb (…) + 3` | PF **channel** `progress_sig` | `joint_wiring_free1` + `free_traj_from_checkready` + `step_free1_eval` |
| L8 | Free2→Save | `PF.Rp.cb (…) + 3` | PF **channel** `progress_sig` | `joint_wiring_free2` + `free_traj_from_checkready2` + `step_free2_eval` |
| L9 | Save→Idle | `1` | `step_save_eval` (1 step) + `s <> s'` via `reduction_terminal_loader_populated` | none (controller only) |

**Bound arithmetic (DECISION: exact unfolded-lemma bounds → sum = gcb).** The
per-link constants (get +5, alloc1 +3, alloc2 +4, free1 +3, free2 +3, plus the
two 1-step transitions L1/L9) sum to `5+3+4+3+3+1+1 = 20`, matching the leading
`20` of `global_cycle_bound s`; the part `cycle_bound` summands match the rest.
So `Σ ni = gcb s` **exactly** → the final weakening is a reflexive `lia`.
(If a link's bound is stated looser, `Σ ni <= gcb s` still closes by `lia`.)

**Fallback rule (guarantees the chain closes).** Where a phase link's folded law
lacks a conjunct the composite transition needs (most likely L2/L4/L7/L8, where
the channel `progress_sig` concludes only `phase = Done`), derive that single
link from the existing `unit_progress_Ctl*` lemma via `unfold LeadsTo; sig_iter`
(one line) so the chain stays `LeadsTo_trans`-composed. Record which links need
the fallback.

**Lemma decomposition (final, ordered).**
1. `sig_state_iter : forall s k, sig_state s k = iter Inf.step k s` — foundation
   (`unfold sig_state, Ltl.trace_of_step. reflexivity.`).
2. `at_P` (9 `Definition`s, one per phase) — foundation.
3. `LeadsTo_monotone : n <= m -> LeadsTo n φ ψ -> LeadsTo m φ ψ` — a 3-line
   additive helper in `Ltl.v` (NOT currently present; `BEven_monotone` exists
   but no `LeadsTo` monotonicity). Needed for the final bound weakening.
4. `link_idle_get` … `link_save_idle` (9 link lemmas, `Li` above) — the chain atoms.
5. `unit_progress_sig` — the assembly (dispatch on `cu_ctl s` + `LeadsTo_trans`
   chain + `lia` bound + `s <> s'` close).

**Dependency graph.** `sig_state_iter` + `at_P` + `LeadsTo_monotone` are
foundations (no deps). Each `Li` depends ONLY on the foundations + the relevant
local folded law + bridge law + `step_*_eval` + stay/preservation lemmas — **no
`Li` depends on any other `Lj`**. `unit_progress_sig` depends on all nine +
`LeadsTo_trans` + `LeadsTo_monotone`.

**Independent groups (4 parallel Phase-2 workers).**
- **Worker A (controller-only):** L1 `link_idle_get`, L9 `link_save_idle`.
- **Worker B (part-driven, `wiring_all_true_*`):** L3 `link_prepare_alloc`,
  L5 `link_reduce_apply`, L6 `link_apply_free1`.
- **Worker C (channel-driven, `joint_wiring_*`):** L2 `link_get_prepare`,
  L4 `link_alloc_reduce`.
- **Worker D (channel-driven, `joint_wiring_*`):** L7 `link_free1_free2`,
  L8 `link_free2_save`.
The assembly (`unit_progress_sig`) is the parent's serial finish after merging.

**Per-lemma strategy.** Common skeleton: `ltl_leadsto` (fires `intros k Hphi;
cbn`, leaving `exists j, k <= j <= k + ni /\ at_Pi s j`) → `destruct Hphi` for
the entry facts → obtain the witness `j` from the local folded law → `eexists j;
split; [lia | …]` → close `at_Pi s j` (the `well_configured` conjuncts via
`wc_reestablish`/`wc_close` + the `step_*_eval` transition). Part-driven links
lift the part `progress_sig` via `wiring_all_true_<p>` (the stay-window makes the
part on the composite trace equal its own `iter` trajectory); channel-driven
links lift the channel `progress_sig` via `joint_wiring_<phase>` +
`*_traj_from_checkready`. `ltl_enable`/`ltl_sticky`/`ltl_first` fire on the
`reg_en`/`iter`/`BEven` residuals.

**Rejected alternatives.** (1) Trivial direct fold of `unit_progress` (4 lines)
— rejected: does not satisfy the acceptance criterion (no `LeadsTo_trans` over
local folded laws). (2) Minimal `at_P := cu_ctl = P` (no `well_configured`) —
rejected: the next link cannot derive its local-law premises from the phase
alone. (3) Entry-pinned `at_P := k = 0 /\ …` — rejected: only valid for link 1,
not the intermediate links. (4) Splitting `CtlAlloc` into two links — rejected:
folding keeps the `LeadsTo_trans` chain clean (no complex alloc2-entry
intermediate predicate); the two sub-phases are chained INSIDE `link_alloc_reduce`.

**Top risks (from the analysts).** (1) Channel `progress_sig` too weak for the
composite transition (L2/L4/L7/L8) — mitigated by the fallback rule; PROBE L2
first. (2) Carry-through (`well_configured` re-establishment) per link — reuse
the `wc_reestablish`/`wc_close` machinery from the `unit_progress_Ctl*` proofs.
(3) `LeadsTo_trans` predicate unification between adjacent links — guaranteed by
the shared `at_P` predicate (consequent of `Li` = antecedent of `Li+1`).

**REVISED DESIGN (post-global-analysis, SUPERSEDES the channel-`progress_sig`
approach above).** The L2 probe BLOCKED on the channel `progress_sig` +
`joint_wiring` bridge (the 250-line re-proof of `get_progress`). Two
global-analysis analysts (`tasks/proof_notes/92/S30/global-analysis-{1,2}.md`)
resolved the design gaps:

- **The "local folded laws" are the PER-PHASE PROGRESS lemmas**
  (`get_progress`, `prepare_progress`, `alloc1_progress`/`alloc2_progress`,
  `reduce_stay_when_notdone`, `apply_to_free1`, `free1_progress`/`free2_progress`,
  `save_progress`, `step_idle_to_get`) — they are **already over the composite
  trace** (`iter step`) and **already proved** (NO bridge needed). The
  channel/part `progress_sig` + `joint_wiring` bridge approach is **REJECTED**
  (it is the 250-line re-proof of `get_progress`). Each per-phase progress lemma
  is converted to a `LeadsTo` link (a small wrapper); the `LeadsTo_trans` chain
  composes them.
- **Blocker (a) RESOLVED:** strengthen `at_Get` to carry
  `has_reducible_pair (sig_state s k)`. `has_reducible_pair` is a function of
  `cu_stor` alone; `step_idle_to_get` preserves `cu_stor`; the preservation is
  already proved inline in `unit_progress_CtlIdle` (CUIdle.v:479-494, 6 lines) —
  L1 copy-pastes it. All other `at_P` predicates are sufficient as-is (the
  `well_configured` arms carry every protocol-shape premise the dischargers
  need).
- **Blocker (b) RESOLVED (Option C):** re-index each link to measure progress
  from the **original entry state `s`** (not the phase-entry state `s1 =
  sig_state s k`), mirroring the `unit_progress_Ctl*` template (measure from
  `s`, preserve the other parts via `get_preserves_parts` CUGet.v:60, rewrite
  the downstream bound to `s`'s parts). The bound mismatch is **isolated to the
  PG (storage) summand** (the other 7 are preserved by `get_preserves_parts`).
  Option C avoids the mismatch entirely — **no new axioms, no calculus change**.
  **Fallback (Option A):** add a PG step-monotonicity axiom to
  `ActivePairsStorageSig` + prove `get_traj_cb_decreasing` (the PG analogue of
  `free_traj_cb_decreasing`, InfraFree.v:829) — a **spec change needing
  sign-off**. Option B (k-dependent `LeadsTo` bounds) is rejected (not
  expressible in the current calculus).
- **Critical subtlety (must probe):** the re-indexed `at_P` predicates ("the
  controller **enters** phase P at cycle `k`", not "is in phase P at cycle
  `k`") must unify cleanly for `LeadsTo_trans` (consequent of link `i` =
  antecedent of link `i+1`). **NEXT STEP:** `rocq_check`-probe the Option C
  re-indexing on the L1→L2 prefix. If it unifies + closes, use Option C; if
  not, fall back to Option A.

The scaffold (commit `a1c0046`) is mostly reusable: the link bounds are already
the proxy summands. Only `at_Get` needs strengthening, and the link proofs use
the per-phase progress lemmas (not the channel `progress_sig` + bridge).

---

## Design Notes (transfers / descopes / decisions — 2026-12-24)

### S28 / A7b transferred to #76

**User decision (2026-12-24):** "Move S28 to #76; finish #92 first (Recommended)".
S28 (RhsShape wiring, #92 comment `8023923217`) is **not** an active #92
subtask: it is #76's A7b, to be resumed on top of the post-#92 arch
(#76 comment `8024503705`). The pre-rebase A7b stash (`stash@{0}`) is stale
and must be re-derived, not applied. This removes the `[deferred]` blocker
from #92 so the task can proceed to review/merge once S29a–S29d and S30 land.

### S33 descoped (2026-12-24, #92 comment `8023502502`)

**User guidance (verbatim from the standing record):**
"S33 descoped (2026-12-24): Infra call sites stay on the uniform unfolded
pprogress core (ChannelBody). progress_sig deliberately carries only
phase=Done within cycle_bound; the machine-side proofs (InfraGet.get_progress
et al.) need the trajectory-connection conjunct (snd (PQ (c-1)) = iter ...)
and first-Done pinning, which live only in the unfolded core. Re-proving them
from progress_sig would duplicate the irreducible manual core. Folded
progress_sig is consumed by S30 (LeadsTo_trans global law). Bridges stay
until S29."

### S29 / S30 scope decisions (2026-12-24)

**User decisions:**
- "Full reg_en rewrite + delete all bridges" — S29 is **not** descoped to a
  documentation-only connector; the 9 `*_bridge` lemmas are deleted and their
  ~50 call sites migrated onto `reg_en`-gated part waveforms (S29a–S29d).
- "Additive unit_progress_sig via LeadsTo_trans (Recommended)" — S30 adds
  the folded global law and leaves the native `unit_progress` proof intact.

### S29a statement revision + channel-bridge treatment (2026-12-24, Phase 1)

**Finding (4-analyst Phase 1, `tasks/proof_notes/92/S29a/`):** the original
S29a sketch ("`reg_en` over held-input `Rtl.unfold` trajectories of the part
`step`") is **not provable**: `reg_en` gates a *fixed* candidate waveform
(1-cycle delay; `reg_en_all_true : reg_en a0 en s k = s (k-1)`), and a
held-input part trajectory ignores the holding in disabled cycles
(`Compute` counterexample in `analysis-2.md`). The corrected design keeps
the `reg_en` framing: the candidate is **composite-referencing**
(`<p>_cand s k := p (cu_drive (cu_sig s k))` — the pointwise part-step over
the composite state at cycle `k`), and the enable is the **`cu_drive`
validity window** (joint match on `(cu_ctl, cu_proto)`, pinning the proto
shape). The five wiring laws are then true and unconditional.

**User decision (2026-12-24):** "Restate as connector joint wiring laws
(Recommended)" — the 5 channel bridges (joint protocol × part laws; the
protocol component is irreducible content not covered by the part-only
wiring laws) are restated in the connector over `cu_sig` (same statement
modulo `cu_sig`, same proof content) under the names
`joint_wiring_get`/`_alloc`/`_free1`/`_free2`/`_save`; the 3 direct-drive
bridges are genuinely deleted (subsumed by the wiring laws + all-true
corollary). Net: 0 `*_bridge` lemmas remain; 5 proof contents preserved as
the connector's joint wiring laws.

### S18 Blocked — historical (2026-12-23)

**Blocked Subtask:** S18 (rewrite `Infra.v` as a thin composition + re-export
aliases). `MakeComputeUnit.v` does **not** compile unchanged under the
re-export plan.

**Root Cause (empirically confirmed via rocq-mcp).** The re-export plan relies
on the S16 finding that cross-path module projections become convertible "with
concrete closed args." That convertibility holds only when the functor
arguments are **concrete/closed**. But `MakeComputeUnit` is itself a **functor**
(uninstantiated library functor — its parameters `clk`/`ctx`/… are **bound**
during compilation). So during the compilation of `MakeComputeUnit.v`, the
sub-functor module instances are **not** convertible:

- `Goal (eq_refl : Ctrl.PF.state = IF.Ctrl.PF.state).` →
  `Error: cannot unify "Ctrl.PF.state" and "IF.Ctrl.PF.state"`.
- `Goal (eq_refl : Ctrl.cu_state = IPS.Ctrl.cu_state).` →
  `Error: cannot unify "Ctrl.cu_state" and "IPS.Ctrl.cu_state"`.

(each sub-functor re-instantiates `Core.MakeCore` over the *bound* params, so
`IC.Ctrl` / `IF.Ctrl` / `IPS.Ctrl` / … are distinct, non-convertible module
instances in the functor body).

**Why the `rewrite`s break.** Coq's `rewrite` matcher is not full
convertibility — it is syntactic matching up to weak normalization, and it does
not equate distinct module-instance projections. The 8 lemmas that
`MakeComputeUnit.v` uses under `rewrite` therefore fail: the re-export's LHS
carries the *sub-functor's* path (e.g. `Inf.IF.free_traj`, `Inf.IA.alloc_traj`,
`Inf.IA.Ctrl.PA.PQ`) while the goal carries the *top-level* alias
(e.g. `Inf.free_traj`, `Inf.alloc_traj`, `Inf.Ctrl.PA.PQ`). Convertible, but not
syntactically matched → `Error: Found no subterm matching …`.

**Unresolved `Inf.<name>` references (the `rewrite`-used lemmas):**
`Inf.alloc_traj_S` (×32), `Inf.cu_drive_preserves_ctl` (×25), `Inf.PA_PQ_S`
(×4), `Inf.step_ctl` (×2), `Inf.free_traj_S` (×2), `Inf.step_free1_eval` (×1),
`Inf.step_alloc_eval` (×1), `Inf.save_progress` (×1).

**Approaches tried:**
1. Bare `Definition <name> := <sub>.<name>.` re-exports → `rewrite` fails
   (module-qualifier mismatch; confirmed for `Inf.step_ctl`).
2. Explicit-statement `Lemma <name> … := exact (<sub>.<name> …).` re-stated over
   `Infra.v`'s local aliases → works **only** for lemmas living in
   `MakeInfraCore` (`IC`), whose `Ctrl`/`step`/`t` are the *same* module
   instance as the local aliases (`Inf.step_ctl` fixed this way). Fails for
   every lemma in a *different* sub-functor: `exact (IF.free_traj_S frst0 …)` →
   `Error: The term "frst0" has type "Ctrl.PF.state" while it is expected to
   have type "IF.Ctrl.PF.state"` (distinct module instances, not convertible in
   the functor body).

**Correct Design (the fix that makes the re-export plan viable).** The
sub-functors must **share a single `Core.MakeCore` instantiation** instead of
each re-instantiating it. Concretely: thread the already-instantiated core
module (its `Ctrl`/`t`/`step`/…) as an **extra functor parameter** into
`MakeInfraGet`/`MakeInfraFree`/`MakeInfraAlloc`/`MakeInfraSave`/
`MakeInfraBridge`/`MakeInfraStayProg`/`MakeInfraProgress`/`MakeInfraEntry`/
`MakeInfraStepPres` (drop their internal `Module Core := Core.MakeCore …` +
local-alias re-establishment, and use the passed-in core's aliases). Then every
sub-functor's `Ctrl`/`t`/`step` is the *same* module instance as `MakeInfra`'s
local aliases, the re-export LHSes become syntactically identical to the goal
subterms, and the `rewrite`s go through — `MakeComputeUnit.v` compiles
unchanged. This is a mechanical (but wide) change across the 9 non-core
sub-functor files created in S11–S17.

**Remaining Work:**
- Add a `(core : <core module type>)` parameter to the 9 non-core sub-functors;
  replace their internal `Core.MakeCore` instantiation + local aliases with the
  passed-in core's aliases; update their internal cross-references.
- Re-run S18 (thin composition + re-exports) on top.
- `dune build` green; `MakeComputeUnit.v` unchanged; 0 admits.

**Admitted Goals:** none.
