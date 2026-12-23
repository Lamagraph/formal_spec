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

### S5: Migrate RhsShape to the context (eliminate `RhsShapeParams`)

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

**Phase 1 done when S1–S5 are committed and `dune build` is green.**

---

## Phase 2 — single composition point *(sketch — detail before execution)*

### S6: Single composition point
**Goal:** make `MakeComputeUnit` the single, readable top-to-bottom composition
point; clarify the `MakeComputeUnit` / `Infra` / `MakeController` relationship
so the wiring is inspectable in one place (CLaSH "single composition point").
**Detail after Phase 1** (the structure is clearer once the context is in).

## Phase 3 — file splitting *(sketch — detail before execution)*

### S7+: One concern per module
**Goal:** split the monolithic `Infra.v` (≈9927 lines) and `MakeComputeUnit.v`
(≈6516 lines) into smaller, one-concern-per-module files (the `docs/design.md`
"one concern per module" rule). Preserve the dependency direction.
**Detail after Phase 2.**

## Phase 4 — LTL utilization *(sketch — detail before execution)*

### S?: Remove `LtlCu.v`; use the temporal machinery
**Goal:** remove `src/Arch/LtlCu.v` (the "rephrase existing lemmas in LTL form"
pattern — a #83 non-goal; confirmed uninstantiated, its lemmas referenced only
in doc comments). Update the doc comments in `Ltl.v` / `LtlTac.v` /
`LtlTacSelfTest.v` that reference it. Where the LTL/CTL/CTL* automation
genuinely simplifies/automates an existing proof (not rephrases it), apply it.
**Detail after Phase 3.**
