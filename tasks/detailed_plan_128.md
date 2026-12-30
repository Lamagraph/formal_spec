# Detailed plan — #128 CUHelpers generics

Base: `dev` @ `e621e10` (#127 merged). Branch: `feature/128-cuhelpers`.
All four items are proof-body / new-helper work. **No statement changes**
except new helper lemmas in `CUHelpers.v`. Verify each generic via rocq-mcp
before applying it to instances. Gates per subtask: `dune build` +
`dune build @doc` green; final `rocqchk` in S5. No `Admitted`/`Admit`/
`Abort`. Pinned laws untouched. Call sites listed in the issue stay
untouched unless an item explicitly re-points them (item 3).

## S1 — Generic `iter_invariant_lt` in `CUHelpers.v` (~110–170 lines)

All 8 targets share one shape (verified by grep):

```
Lemma NAME (s : Inf.t) (n : nat) :
  Inf.Ctrl.cu_ctl s = PHASE ->
  (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = PHASE) ->
  Q (iter Inf.step n s) s.
```

Targets (7 converted): `CUAlloc.alloc_cu_load_invariant_lt` (:1011),
`CUAlloc.alloc2_red_proc_stor_invariant_lt` (:1082),
`CUAlloc.alloc_rhs_preserved_lt` (:1215), `CUHelpers.apply_alloc_invariant_lt`
(:472), `CUHelpers.apply_alloc_invariant` (:437, `<=` form — becomes a
3-line corollary of the `_lt` instance, premise `k <= n` restricts to
`k < n`), `CUPrepare.prepare_red_proc_stor_alloc_invariant_lt` (:181),
`CUReduce.reduce_alloc_proc_invariant_lt` (:172).

- Add `iter_invariant_lt` to `CUHelpers.v`, parameterised by `phase` and
  `Q : Inf.t -> Inf.t -> Prop` with `Hbase : Q s s` and a one-step
  preservation hypothesis `Hstep : forall t, Inf.Ctrl.cu_ctl t = phase ->
  Q (Inf.step t) t -> Q (Inf.step t) t` (shape to be confirmed against the
  existing bodies — `Hstep` wraps the existing `Inf.step_preserves_*`
  lemma, 1–3 lines; for `alloc_cu_load` the `step_alloc_eval` /
  `alloc_cu_load_drive` pair, ~5 lines). Multi-projection lemmas use a
  conjunction `Q`. Instances ~9 lines each. **Verify the `_le` boundary
  first**: `apply_alloc_invariant`'s corollary must not need the next-step
  fact.
- **Excluded**: `CUAlloc.alloc2_red_proc_stor_invariant_le` (:1109) — needs
  the next-step `ctl_alloc_done = false` fact via
  `alloc_step_done_false_of_stay`; leave hand-rolled.
- Call sites untouched: `CUAlloc.v:1322,1410,1530,1533`,
  `CUGlobal.v:460,693,773`, `CUReduce.v:313,343`,
  `MakeComputeUnit.v:168`.
- One commit per file touched (CUHelpers, CUAlloc, CUPrepare, CUReduce).

## S2 — `iter_pair_generic` in `CUHelpers.v` (~25–45 lines)

`CUPrepare.prepare_iter_pair` (:80–117, `Loader.joint_traj`) and
`CUHelpers.apply_iter_pair` (:940–987, `Processor.joint_traj`) are ~38-line
inductions differing only in projections/trajectory/eval lemma.

- Parameterise by pair projection, trajectory, `Hstay_proto`, `Heval`,
  `Hdrive_pair`, `Htraj_S`; instances ~10 lines each. **Verify
  `apply_iter_pair` end-to-end first** (the `destruct ctl_*_done` ending
  differs slightly) before converting `prepare_iter_pair`.
- Statements byte-identical. One commit per file.

## S3 — mem-carry corollaries (~35 lines)

`CUGet.get_drive_mem` (:69), `CUGet.get_step_mem` (:81),
`CUHelpers.free1_drive_mem` (:1043), `CUHelpers.free1_step_mem` (:1056) are
strict specializations of `CUHelpers.cu_drive_mem_carry` (:824),
`step_mem_eq_drive` (:840), `iter_mem_carry` (:859).

- Add `drive_mem_carry_of_phase` / `step_mem_carry_of_phase` (2–3 lines
  each, bridging the `cu_ctl s` vs `cu_ctl (cu_drive s)` hypothesis-form
  difference via `Inf.cu_drive_preserves_ctl`); delete the four lemmas and
  re-point 5 call sites (`CUGet.v:91,137,465`, `CUGlobal.v:340`,
  `CUHelpers.v:1076,1088` — the two CUHelpers sites are inside
  `free1_iter_mem`, which becomes an instance of the S1 generic induction).
  Note `free1_step_mem`'s premise is already drive-form; check each
  call-site argument form before re-pointing.
- Statements preserved, so call sites change only lemma name/qualifier.
  One commit per file.

## S4 — Cap bundle in `CUHelpers.v` (~28 lines)

`Hrhs_cap` / `Hpf_cap` / `Hworst_cap` asserts recur verbatim:
`CUPrepare:466-476`, `CUGet:544-554`, `CUAlloc:1770-1780`,
`CUGlobal:559-560` (rhs only) and `:936-939`, `:982-985` (pf only),
`CUReduce:425-429`. (Issue listed CUGlobal pf sites only; the `:559` rhs
site matches `rhs_cap` too — sweep every matching assert found by grep.)

- Add `rhs_cap`, `pf_cap`, `alloc_worst_cap` to `CUHelpers.v` (each 4–6
  lines: `unfold` + one `exact` over `Rhs.cycle_bound_reachable_le` /
  `Alloc.cycle_bound_reachable_le` / `Nat.mul_le_mono`). Sites become one
  `exact` each. Check `alloc_worst_cap` unification across the two unfold
  paths (`Inf.alloc_worst_bound, Inf.IC.Core.…` in CUPrepare/CUGet vs
  `Inf.Core.alloc_worst_bound` in CUAlloc) — if they do not unify, keep
  the CUAlloc assert hand-rolled and report.
- The `Loader`/`Processor` product caps differ in the `cycle_bound_init`
  seed — leave them. One commit per file.

## S5 — Review, quality gate, merge (parent)

- Whole-diff review of `git diff e621e10...HEAD`: no statement changes
  except new helpers, pinned laws untouched, all 7 invariant instances
  converted and `_le` excluded, no `Admitted`/`Admit`/`Abort`. Iterate to
  zero findings.
- Quality gate: `dune build`, `rocqchk` (background), `dune build @doc`.
- Fast-forward merge `feature/128-cuhelpers` into `dev`. Do not push unless
  asked. Last commit carries `Closes #128`.
