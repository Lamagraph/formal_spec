# Code review — issue #120 (feature/120-dedicated-passes)

- Base: `dev` `eb85392`; HEAD: `55c06b1`
- Diff: `git diff dev...HEAD` — 12 files (11 `.v` + `tasks/detailed_plan_120.md`), 200 insertions / 314 deletions.
- Method: programmatic statement extraction (Lemma/Theorem text from the
  header to `Proof.` compared dev vs HEAD), `git grep` over dev and HEAD,
  diff inspection, and an incremental `dune build` (exit 0; only
  pre-existing deprecation/masking warnings).

## Findings

### 1. Minor — stale two-argument `wc_reestablish` example in the focus-semantics note

- **Severity:** minor (documentation only; no proof/build impact)
- **Location:** `src/Arch/Tactics.v:175`
- **Problem:** The focus-semantics note still shows the pre-S3 call form:

  ```text
  wc_reestablish s1 Hctl.  all: wc_close s1 p1 … pN.
  ```

  After S3, `wc_reestablish` requires the predicate argument(s)
  (`Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) constr(WC)` /
  the two-predicate form at `src/Arch/Tactics.v:280-283`), so the example
  as printed no longer parses. It is the only remaining two-argument
  example in `src/` (the header at `Tactics.v:26`, the definition comment
  at `Tactics.v:259`, and the `MakeComputeUnit.v:204` note were updated).
- **Fix:** Change the example to
  `wc_reestablish s1 Hctl WC.  all: wc_close s1 p1 … pN.`
  (or spell the predicate out as `Inf.Core.well_configured` at a concrete
  call site). No code change needed; rebuild the docs (`dune build @doc`)
  to confirm.

No other findings. In particular, no blocking findings.

## Checklist verification summary

### Statements byte-identical

- Programmatic extraction (header → `Proof.`) shows the statements of
  `alloc1_endpoint_alloc_state`, `alloc_suffix_endpoint_alloc_state`, and
  `alloc2_entry_oom_guard` in `src/Arch/InfraBridge.v`, and of
  `unit_progress_CtlFree1` / `unit_progress_CtlFree2` in
  `src/Arch/CUFree1.v` / `src/Arch/CUFree2.v`, are **identical** dev vs HEAD.
- Across all changed `.v` files, the Lemma/Theorem name sets are identical
  except for the single intended addition `unit_progress_free_suffix`
  (`src/Arch/CUHelpers.v`); no `Definition`/`Fixpoint`/`Inductive`/`Record`
  names changed. The only other apparent statement diffs
  (`get_drive_mem`, `step_idle_to_get`, `reduce_progress_stay`) are a
  leading blank line left by the removed tactic notation — the statement
  text is unchanged. No other Lemma/Theorem statement was altered.

### S1 — relocation / corollary soundness

- `alloc_suffix_endpoint_alloc_state` ends at `src/Arch/InfraBridge.v:478`
  (`Qed.`); `alloc1_endpoint_alloc_state` now sits at `:481-505`, and
  `alloc2_entry_oom_guard` at `:513`. The corollary is therefore after the
  lemma it uses and before its sole in-file caller
  (`alloc2_entry_oom_guard`, call at `:536`).
- No other file depends on the old position: the only other references are
  module-level functor calls `IB.alloc1_endpoint_alloc_state` in
  `src/Arch/InfraEntry.v:399,440` and `src/Arch/Infra.v:454`, plus prose
  mentions in `InfraEntry.v`, `InfraSave.v`, `InfraAlloc.v`, and
  `MakeComputeUnit.v` — all position-independent.
- The corollary instantiates `alloc_suffix_endpoint_alloc_state` with
  `i := 0`, `snap := IA.Ctrl.cu_alloc s`, `bases_rev := nil`, supplying
  `Hast0` (derived from `Halloc_sizes`) rewritten into `Hproto` and
  `Haux_pre`; `S 0` is convertible to `1` in the `Hauxn` premise. The
  argument order matches the suffix lemma's signature at `:274-291`.
  The ~190-line duplicate proof is gone; the build is green.

### S2 — generic `unit_progress_free_suffix` soundness

- `src/Arch/CUHelpers.v:1312-1348`. `destruct phase` enumerates all 9
  `ctl_phase` constructors (`src/Arch/ComputeUnitProto.v:2057`); the
  `try (exfalso; apply Hphase; reflexivity)` branch closes only the
  `CtlIdle` case. The remaining `repeat match … Hwc' : _ /\ _ …`
  discards left conjuncts until `Hwc'` is `parts_reachable s` — every
  `well_configured` arm in `src/Arch/Core.v` ends in `parts_reachable`,
  so the peel is depth-independent and reproduces the original
  Free1 (6 peels) / Free2 (5 peels) extractions; the following
  `destruct Hwc' as [Ha [_ _]]` extracts exactly `Alloc.reachable`, as
  before. `Hn_global` uses `tight s s eq_refl Ha`, `Hnonidle` follows
  from `Hctl` + `Hphase`, and `first_idle_completed` is applied exactly
  as in the originals. No conjunct used by the originals is dropped, and
  the generic lemma's conclusion is identical to both instantiations
  (which are byte-identical statements, now one-line `refine`s).
  The generic lemma is strictly more general (any phase with a
  `suffix`/`tight` pair), not weaker; the `free1_*`/`free2_*` signatures
  unify with `tight_bound` per instantiation (build green).

### S3 — parameterised `wc_reestablish`

- `src/Arch/Tactics.v:276-283`: `wc_reestablish_rest` is exactly the old
  tail (`first [ rewrite Hctl | unfold s1; rewrite Hctl ]; simpl;
  repeat split`); the one-predicate form unfolds `WC` (matching the five
  old `unfold Inf.Core.well_configured` locals) and the two-predicate
  form unfolds `WC1, WC2` (matching the old `MakeComputeUnit` double
  unfold). `Tactics.v` still imports only Stdlib + `Util`, so the
  `constr` predicate parameter preserves layering.
- All **7 migrated call sites** pass `Inf.Core.well_configured` and are
  otherwise unchanged: `src/Arch/CUApply.v:95`, `src/Arch/CUGet.v:493`,
  `src/Arch/CUGlobal.v:220,398,791`, `src/Arch/CUIdle.v:549`,
  `src/Arch/CUReduce.v:349` (all five files already `Require Import`
  `Tactics`). All **6** local definitions were removed.
- `MakeComputeUnit`'s definition had no invocations on dev (only the
  definition and its comment), so its removal is safe; its replacement
  comment correctly states how the two-predicate form would be used.
  No lemma/statement changes accompany the S3 migration.

### Admitted / axioms / pinned laws / scope

- No `Admitted`/`Admit`/`Abort`/`Axiom` was added in any `.v` file (the
  only such words in the diff are in `tasks/detailed_plan_120.md` prose).
  The new and corollary proofs depend only on pre-existing `Qed` lemmas,
  so no new axiom surface is introduced. No `REFAC-DISABLED` blocks added.
- The diff touches only the 11 `.v` files listed in the plan plus
  `tasks/detailed_plan_120.md`; no pinned law or other statement was
  modified.

## Result

1 minor documentation finding (above); no blocking findings.
