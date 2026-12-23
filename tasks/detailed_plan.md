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

## S7: Deduplicate the iteration helpers + factor the `completed_reduction` block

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

## S8: LTL prototype — estimate the pros of the temporal machinery

**Code:** A **prototype experiment** (a clearly-marked scratch module, e.g.
`src/Arch/LtlPrototype.v`, or a marked section) that takes ONE existing proof
(pick the best candidate — `ctl_alloc12_range` or a `unit_progress_Ctl*`
lemma), (a) applies the S7 dedup, (b) re-states it in LTL form, (c) proves it
with the `ltl_auto`/`ctl_auto` cascade + the dedup. Measure the code size
(native vs prototype) and readability.
**Tests:** the prototype must compile (the LTL-rephrased + automated proof goes
through).
**Docs:** a short report (on the task issue) comparing native vs prototype:
line count, proof structure, maintenance burden — estimating whether the LTL
machinery is worth adopting.
**Spec:**
- This is a **measurement**, not a commitment: it estimates the pros of LTL
  utilization so the user can decide whether to adopt it.
- The prototype is disposable (kept as a reference or discarded after the
  report); it is NOT part of the delivered spec.
- Report the findings; the user decides the next step.

## Deferred (detail before execution)

- **Single composition point** — make `MakeComputeUnit` the single, readable
  top-to-bottom composition point; clarify the `MakeComputeUnit` / `Infra` /
  `MakeController` relationship. *(larger; detail after S8)*
- **File splitting** — split the monolithic `Infra.v` (≈9927 lines) and
  `MakeComputeUnit.v` (≈6516 lines) into one-concern-per-module files. *(larger;
  detail after S8)*
