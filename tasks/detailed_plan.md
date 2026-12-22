# Detailed Plan — Task #78: Factor `well_configured` re-establishment (tactic + shared lemmas)

## Context

The `unit_progress` proof in `MakeComputeUnit.v` is assembled from 12 per-phase
lemmas that already compose (each proves progress to the next phase,
re-establishes `well_configured` for the next phase, then calls the next phase's
lemma). Across those lemmas there are **16 `well_configured` re-establishment
chunks** (`assert (Hwc_s* : well_configured s*)`), totalling **653 lines** in a
5811-line file.

This task removes the mechanical repetition in two ways:
1. A **`wc_reestablish` Ltac tactic** for the chunks whose conjuncts are all
   `rewrite Hpres. exact Horig.` (the **MECH** chunks).
2. **Shared sub-proof lemmas** for the near-identical sub-proofs repeated across
   the **COMPLEX** chunks.

## Scope (revised after grounding in the live codebase)

Grounding the plan in the live code (see the scope-revision comment on the
issue) shows the 16 chunks are **heterogeneous**, not uniformly mechanical:

| Category | Chunks (line) | Lines | Pattern | Addressed by |
|---|---|---|---|---|
| **MECH** | 1 (831), 4 (2067), 6 (2361), 11 (4321), 12 (4415), 15 (4874), 16 (5660) | 197 | `rewrite Hpres. exact Horig.` per conjunct (+ `exact Hproto`) | **`wc_reestablish` tactic** |
| **FREE2** | 2 (934), 3 (1197), 5 (2163), 7 (2457) | 100 | `change … with …` + lemma + **existential witness** | *out of scope* (future task) |
| **COMPLEX** | 8 (3658), 9 (4043), 10 (4147), 13 (4519), 14 (4623) | 356 | `change` + `pose proof` + many lemma apps + **repeated sub-proofs** | **shared lemmas** (the repeated sub-proofs only) |

- **In scope:** the 7 MECH chunks (tactic) + the repeated sub-proofs in the
  COMPLEX chunks (shared lemmas).
- **Out of scope:** the 4 FREE2 chunks (they need a different, harder tactic —
  a candidate for a future task) and the *substantive* (non-repeated) reasoning
  in the COMPLEX chunks.

**Target: ~200–250 lines removed from `MakeComputeUnit.v`** (measured
before/after in S4; the per-subtask deltas are recorded as they land).

## The `wc_reestablish` tactic (design)

Signature (an exported `Tactic Notation`, usable from the Ltac1 proof mode of
`MakeComputeUnit`):
```
wc_reestablish s1 Hctl Hpres_list Hproto
```
- `s1` — the next-phase state (a `set` binding or `iter Inf.step n s`).
- `Hctl` — the hypothesis `Inf.Ctrl.cu_ctl s1 = <next phase>`.
- `Hpres_list` — the list of preservation facts `<part> s1 = <part> s` (or
  `<part> (iter step n s) = <part> s`).
- `Hproto` — the phase-specific `cu_proto s1 = <proto>` fact.

Behavior — closes the goal `well_configured s1`:
1. `unfold well_configured, Inf.Core.well_configured.`
2. `rewrite Hctl.`
3. `simpl.`
4. `repeat split.`
5. For each conjunct subgoal, in order:
   a. `try assumption`
   b. for each `Hpres` in `Hpres_list`: `try (rewrite Hpres; assumption)`
   c. `try (exact Hproto)`
   d. if still open: `fail` with a message naming the conjunct.

**The two MECH sub-families (the key design constraint).** The preservation
facts come in two LHS forms, which determines whether `rewrite Hpres` matches
the goal directly:
- **MECH-A** (chunk 1): the fact is *stated* with the `s1` set-binding in the
  LHS — `Halloc_unchanged : cu_alloc s1 = cu_alloc s` (an `assert` that
  restates `apply_alloc_invariant_lt` with `s1`). `rewrite Hpres` matches the
  goal's `cu_alloc s1` directly.
- **MECH-C/D** (chunks 11, 12, 15, 16): the fact comes straight from the lemma
  with LHS `part (iter step n s)` — `Halloc_s1 : cu_alloc (iter step n s) =
  cu_alloc s` (a `pose proof`/`destruct`). The goal's `cu_alloc s1` must first
  be `change`d to `cu_alloc (iter step n s)` (or `s1` unfolded) before
  `rewrite` matches.

The tactic must handle **both**: for each conjunct, try `rewrite Hpres`
directly; if it does not close, `change`/unfold `s1` in the goal and retry. S1
prototypes this against one chunk of each sub-family.

## The shared sub-proof lemmas (design)

Both live in `MakeComputeUnit.v`, alongside the existing `alloc2_*` helper
lemmas (`alloc2_exit_alloc_eq_traj`, `alloc2_ready_at_transition`,
`alloc2_not_ready_at_1`, `alloc2_red_proc_stor_invariant_lt`).

### `alloc2_exit_proto_none`
The ~30-line `cu_proto = PLNone` sub-proof, repeated **verbatim** in chunks 8,
10, 14 (the CtlReduce-entry re-establishments). It shows the step from
`iter step (n-1) s` (still CtlAlloc2) to `iter step n s` (now CtlReduce) is the
CtlAlloc2→CtlReduce transition, which sets `cu_proto := PLNone`.

Statement (premises to be confirmed during S2 via `rocq_query` on
`Inf.step_alloc2_eval` / `Inf.Ctrl.ctl_alloc2_done`):
```
Lemma alloc2_exit_proto_none (s : t) (ast0 : Inf.Ctrl.PA.state) (n : nat) :
  Inf.Ctrl.cu_ctl s = CtlAlloc2 ->
  (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc2) ->
  n <> 0 ->
  Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
  Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLNone.
```
Relies on `Inf.step_alloc2_eval` (`Infra.v:3115`) +
`Inf.Ctrl.ctl_alloc2_done` (`ComputeUnitProto.v:3013`) +
`Inf.cu_drive_preserves_ctl`. Expected net saving ~54 lines (3 call-sites ×
~30 lines replaced by ~2-line calls, minus the ~30-line lemma).

### `alloc2_exit_pa_quiescent` (optional — S2 decides by measuring)
The PA.Rp.in_flight conjunct (~15 lines, incl. the `n <> 1` sub-proof),
repeated in chunks 8, 10, 14. Factoring the *whole* conjunct saves ~14 lines
net. **Note:** the `n <> 1` sub-proof *alone* is not worth a standalone lemma
(the definition costs as much as it saves) — only factor it as part of the
whole-conjunct lemma, and only if S2's measurement shows a net gain.

## Subtasks

### S1: Prototype the `wc_reestablish` tactic + measure [done] (ec87553)

**Code:** `src/Arch/Tactics.v` (add `wc_reestablish`),
`src/Arch/TacticsSelfTest.v` (self-test), `src/Arch/MakeComputeUnit.v` (apply
to chunks 1, 11, 16 — one of each MECH sub-family).
**Tests:** the self-test lemma checks; the 3 prototype chunks still check.
**Docs:** rocqdoc comment on the tactic (signature, behavior, the two
sub-families); update the `Tactics.v` header's shipped-tactic list.

**Spec:**
- Implement the tactic per the design above (handle both MECH sub-families via
  the try-`rewrite`-then-`change`/unfold fallback).
- Follow the existing `Tactics.v` pattern. Prefer a **pure Ltac1 `Tactic
  Notation`** if the logic (`unfold`/`rewrite`/`split`/`exact`/`try`) needs no
  Ltac2 feature; otherwise use the established `Ltac2 *_impl` + `Tactic
  Notation` bridge. S1 decides and records which.
- Add a self-test lemma to `TacticsSelfTest.v` exercising the
  `rewrite Hpres; assumption` / `exact Hproto` pattern (a synthetic
  conjunction goal is acceptable if a real `well_configured` goal is awkward to
  isolate).
- Apply the tactic to chunk 1 (MECH-A), chunk 11 (MECH-C), chunk 16 (MECH-D).
  Keep the preservation-fact `assert`s / `pose proof`s; replace only the
  `unfold; rewrite; simpl; repeat split; …` boilerplate.
- **Measure** the line delta on the 3 chunks; record it in the subtask report.
  If the tactic cannot handle a sub-family, **STOP and report** (do not force
  it) — the prototype exists to bound the risk.

### S2: Extract the shared sub-proof lemmas + apply to COMPLEX chunks [done] (6502b51)

**Code:** `src/Arch/MakeComputeUnit.v` (add `alloc2_exit_proto_none` [+
`alloc2_exit_pa_quiescent`]; apply to chunks 8, 10, 14).
**Tests:** the new lemmas check; the 3 COMPLEX chunks still check.
**Docs:** rocqdoc comment on each new lemma (what it captures, which chunks use
it).

**Spec:**
- Ground the exact premises of `alloc2_exit_proto_none` with `rocq_query` on
  `Inf.step_alloc2_eval` / `Inf.Ctrl.ctl_alloc2_done` /
  `Inf.cu_drive_preserves_ctl` before proving.
- Prove `alloc2_exit_proto_none`.
- Decide (by measuring) whether `alloc2_exit_pa_quiescent` is worth it; if so,
  prove and apply it.
- In chunks 8, 10, 14, replace the inline `cu_proto = PLNone` sub-proof with
  `exact (alloc2_exit_proto_none …)` (and the PA.Rp.in_flight conjunct with
  `exact (alloc2_exit_pa_quiescent …)` if that lemma is added).
- **Measure** the line delta; record it.

### S3: Apply the tactic to the remaining MECH chunks [done] (900e172)

**Code:** `src/Arch/MakeComputeUnit.v` (apply the tactic to chunks 4, 6, 12, 15).
**Tests:** the 4 chunks still check.
**Docs:** none (the tactic is documented in S1).

**Spec:**
- Apply `wc_reestablish` to chunks 4, 6 (MECH-B, chained rewrites) and 12, 15
  (MECH-C). Keep the preservation-fact `assert`s / `pose proof`s.
- **Measure** the line delta; record it.

### S4: Verify + measure total [done] (7b8be94)

**Code:** none (verification only).
**Tests:** `dune build` + `rocqchk` + `dune build @doc` all green.
**Docs:** record the total line delta (before/after `MakeComputeUnit.v`) in the
task issue.

**Spec:**
- Run the full quality gate (see the `quality-gates` skill).
- Measure the total line reduction in `MakeComputeUnit.v` (a before/after
  `wc -l`, cross-checked against the sum of the S1+S2+S3 deltas).
- Confirm no `well_configured` statement and no `unit_progress` theorem
  statement changed (pure proof-automation refactoring).
- Report the total; if it is < 200 lines, note the shortfall honestly.

## Design Notes (discovered during planning)

### The 16 chunks are heterogeneous (not uniformly mechanical)
The initial "~300 lines via one tactic" estimate assumed the chunks were
uniformly the `rewrite Hpres. exact Horig.` pattern. Grounding in the live code
shows three categories (table above). Only the 7 MECH chunks (197 lines) are
tactic-able; the 4 FREE2 chunks (100 lines) use a `change`+lemma+existential
pattern; the 5 COMPLEX chunks (356 lines) are substantive reasoning with
~135 lines of *repeated* sub-proofs. Hence the revised scope (tactic + shared
lemmas) and the ~200–250 line target.

### The two MECH sub-families
MECH-A (chunk 1) states its preservation fact with the `s1` set-binding in the
LHS; MECH-C/D (chunks 11, 12, 15, 16) use the lemma's `iter step n s` LHS. The
tactic must try `rewrite Hpres` and, on failure, `change`/unfold `s1` and
retry. This is the main implementation risk of S1.

### FREE2 chunks are out of scope
The 4 CtlFree2 chunks (2, 3, 5, 7) re-establish `well_configured` at the
CtlFree2 entry via `change (PF.Rp.in_flight …) with (Alloc.in_flight_free …)` +
`Alloc.idle_free_preserves_quiescence` + an existential witness
(`exists frst0'. exists t.` + 3 sub-asserts). The `wc_reestablish` tactic does
not handle this. They are a candidate for a future task (a second tactic or a
shared lemma for the CtlFree2 entry).
