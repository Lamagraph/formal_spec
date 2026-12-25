# Detailed plan — task #76: A7b — wire `RhsShape` into the compute unit

**Feature branch:** `feature/76-a7b` (from `dev` @ `630651b`, #92 merged).
**Commit convention:** `feat(76-A7b<n>): …`; the last subtask's commit carries
`Closes #76` as a standalone line.
**Prerequisite state:** A1–A10 + A7a are on `dev` (`a7be92d` / `57da874`):
single `CtlAlloc`, generalized `Allocating (n, list nat)` requester aux,
`Allocating (0, [alloc_size, alloc_size])` two-element placeholder in
`init_alloc_proto`, size-1 `alloc_size`. A7b replaces the placeholder with
the per-agent size list from `RhsShape.out`. The stale pre-rebase
`stash@{0}` is **not** applied; everything is re-derived on the refactored
(#92) architecture.

## Goal

Thread the abstract `RhsShapeSig` part through the composition, drive it in
`CtlPrepare` from the loader's LHS pair, gate `CtlPrepare → CtlAlloc` on
`Rhs.out`, and take the alloc protocol's per-agent size list from
`RhsShape.out` — replacing the size-1 special cases (`alloc_size = 1`,
`[1, 1]` entry, `A1`/`A2` two-alloc proxies, first/second-entry `[1]`
disjunction) with per-agent-list versions, and re-prove the alloc-side
progress lemmas for a variable-length list.

Free side is **unchanged**: the LHS is a fixed pair, so `CtlFree1`/`CtlFree2`
(two frees) are already correct.

## Locked design decisions (verified against live code)

1. **Rhs input.** `Loader.out : state -> option (PrepareRes ctx.A ctx.P)`;
   `PPair pa1 pa2` gives the LHS pair `(pa_label pa1, pa_label pa2)`.
   `cu_drive`'s `CtlPrepare` arm steps `Loader` and steps `Rhs` with
   `rhs_input st` (derived from `Loader.out (cu_load st)`; `None` when the
   loader has not handled the pair or handled it as `PFail`).
2. **Guardrail additions (minimal, A7a style).**
   - `RhsShapeSig`: `init_out_none : out init = None`;
     `none_input_preserves_out : out s = None -> out (step s None) = None`
     (so `Rhs` stays unpopulated until the loader handles the pair).
   - `LoaderSig`: `out_stable : out s <> None -> out (step s) = out s`
     (value stability, not just `<> None` — required so the `Rhs` input is
     the *same* LHS pair on every cycle of the `Rhs.progress` iteration).
3. **Progress premise.** `RhsShapeSig.progress` needs
   `exists info, rhs_map lhs = Some info`. Since the LHS pair is only known
   once the loader handles it, this is threaded as an explicit hypothesis
   `Hrhs_total : forall lhs, exists info, Rhs.rhs_map lhs = Some info`
   through `prepare_progress`, `unit_progress_CtlPrepare`,
   `link_prepare_alloc`, `unit_progress`, and `unit_progress_sig`.
   (Totality of the rule map over LHS pairs is a genuine precondition of
   progress once `Prepare` is gated on `Rhs.out`.)
4. **Size list.** `alloc_sizes st : list nat := match Rhs.out (cu_rhs st)
   with Some info => rsi_per_agent info | None => nil end`.
   `init_alloc_proto st := (CheckReady, Allocating (0, alloc_sizes st),
   cu_alloc st)`. `ctl_prepare_done` requires both `Loader.out <> None`
   (as `PPair`) and `Rhs.out = Some _`. The old `alloc_size` is **deleted**
   (not kept as a head-projection alias: its `= 1` lemmas are the
   special cases being removed).
5. **Bounds / chain predicates (in `CoreSig` + `MakeCore` restatement).**
   - `alloc_chain_ok a sizes`: iterated `Alloc.alloc` of every size in
     `sizes` from `a` succeeds (`snd <> AOom` at each step) — replaces
     `a1ok`/`a2ok`.
   - `alloc_loop_bound a sizes := list_sum (map (fun n => PA.Rp.cycle_bound
     a (Some n) + 3) sizes)` — per-agent bound at the *initial* state;
     valid at later agents by `Alloc.cycle_bound_step_mono` iteration.
   - `alloc_chain a sizes`: the iterated alloc-result state. `global_cycle_bound`
     uses `PA` terms folded into `alloc_loop_bound (cu_alloc s) (alloc_sizes s)`
     and `PF` terms at `alloc_chain (cu_alloc s) (alloc_sizes s)`
     (replacing the two `A1`/`A2` proxies; `cycle_bound_alloc_free_mono`
     gives the free-bound monotonicity).
6. **Alloc progress, generalized.** `PA.pprogress` is already generic in
   the aux state and request. `InfraProgress.alloc1_progress`/`alloc2_progress`
   generalize to a single-agent step lemma (from `Allocating (i, a :: rest)`
   in `CheckReady`, reach `Allocating (S i, rest)` in `CheckReady` within
   `PA.Rp.cycle_bound (Rp.step A0 None) (Some a) + 3`, given
   `snd (Alloc.alloc A0 a) <> AOom`), plus an endpoint lemma identifying the
   post-agent `cu_alloc` with `fst (Alloc.alloc A0 a)`. `CUAlloc` iterates
   the single-agent step (induction on the remaining list) to `AllocDone`;
   `well_configured`'s `CtlAlloc` entry becomes: fresh `init_alloc_proto`,
   or `Allocating (i, rem)` in `CheckReady` where `rem` is a suffix of
   `alloc_sizes s` of length `i` consumed, with `alloc_chain_ok (cu_alloc s) rem`.
7. **`sig_state`/`progress_sig` on `RhsShapeSig`** (#76 comment 7, item 5):
   **descoped** — S30 already landed on the native per-phase lemmas, so no
   consumer needs the folded form. Revisit only if a later task requires it.

## Atomic subtasks

### A7b1: Thread `Rhs` through all functors + `cu_rhs` field [green]

Add `(Rhs : RhsShapeSig clk ctx)` after `Processor` in every functor that
takes the part list: `MakeController`, `CoreSig`, `MakeCore`,
`MakeInfra` + all 11 `Infra*` sub-functors, `MakeCUGlobal`, the 9 `CU*`
functors, `MakeComputeUnit`, `ComputeUnitSig` (if it re-instantiates).
Add `cu_rhs : Rhs.state` to `cu_state` (after `cu_proc`); `cu_init` uses
`Rhs.init`; every `mkCuState` construction carries `cu_rhs` unchanged
(`cu_drive`/`cu_step` arms, `Core` step-eval restatements). No behavior
change. `dune build` green.

### A7b2: `RhsShapeSig`/`LoaderSig` guardrails + `rhs_input`/`alloc_sizes` definitions [green]

Add the three `Parameter` guardrails (decision 2) and the definitions
`rhs_input`, `alloc_sizes` in `MakeController` (unused by `cu_drive` yet).
`dune build` green.

### A7b3: Drive `Rhs`, gate `Prepare`, alloc loop proofs, global re-proofs [green]

1. `cu_drive` `CtlPrepare` arm steps `Rhs` with `rhs_input st`;
   `ctl_prepare_done` gated on `Rhs.out = Some _`; `init_alloc_proto` from
   `alloc_sizes`; delete `alloc_size`.
2. `well_configured` (both copies) + `global_cycle_bound` (both copies)
   per decisions 5–6; `Rhs.out (cu_rhs s) = None` at `CtlIdle`/`CtlGet`/
   `CtlPrepare` entry.
3. `InfraEntry.alloc1_entry_alloc_size` → entry lemma: at the
   `CtlPrepare → CtlAlloc` step, `Rhs.out` is `Some _` and the new proto
   is `init_alloc_proto` (from `Rhs.out`); `CUIdle`'s
   `terminal_loader_populated` updated accordingly.
4. `InfraProgress`: single-agent alloc step lemma + endpoint lemma;
   `alloc1_progress`/`alloc2_progress` restated in terms of it;
   `Infra.v` re-exports updated.
5. `CUPrepare`: `prepare_progress` two-stage (loader, then `Rhs` via
   `Rhs.progress` + `Hrhs_total` + `out_stable`); `unit_progress_CtlPrepare`
   threaded with `Hrhs_total`; `cu_alloc`/`cu_red`/`cu_proc`/`cu_rhs`
   carry-throughs re-proved.
6. `CUAlloc`: iterate the single-agent step to `AllocDone`;
   `unit_progress_CtlAlloc` re-proved for the suffix entry shape.
7. `CUGlobal`: `link_prepare_alloc`/`link_alloc_reduce` re-proved with
   `Hrhs_total` and the new bounds; `unit_progress_sig` takes `Hrhs_total`;
   `MakeComputeUnit.unit_progress` threaded with `Hrhs_total`.
8. Fix all remaining breakage (`InfraBridge`, `InfraAlloc`, `CUHelpers`,
   `Core` step-eval lemmas, etc.). Final: `dune build` green, 0 `Admitted`,
   then code-review → quality-gates → merge to `dev` (`Closes #76`).

## Verification

- `dune build` green, zero `Admitted`/`Admit`/`Abort` (grep `src/Arch`).
- `rocqchk` over the build tree; `dune build @doc` exit 0.
- Axiom audit on the new/changed theorems via `rocq_assumptions`
  (no `untrusted` entries).
