# Code review — issue #118 (verified proof golf)

- Branch: `feature/118-verified-golf`, HEAD `1257527`, base `dev` `4efda03`
- Range reviewed: `git diff dev...HEAD` (6 files: 5 `.v` files + `tasks/detailed_plan_118.md`)
- Verdict: **zero findings** — no blocking findings, no minor findings.

## Checklist verification summary

### 1. Statements byte-identical (proof bodies only)

`git diff -U0 dev...HEAD` shows every changed `.v` line inside a
`Proof. … Qed.` block. No added/removed line in any `.v` file starts a
`Lemma` / `Theorem` / `Definition` / `Fixpoint` / `Inductive` / `Module`
(the only `Admitted`/`Admit`/`Abort` matches in the diff are prose in the
plan document). Affected lemmas, statements unchanged:

- `src/Arch/CUGlobal.v:192` — `link_idle_get`
- `src/Arch/CUIdle.v:509` — `unit_progress_CtlIdle` (only proof line 526 changed)
- `src/Arch/ComputeUnitProto.v:435` — `corr_get_res`; `:542` — `corr_save_res`
- `src/Arch/InfraAlloc.v:335` — `pa_progress_mono`; `:1179` — `traj_alloc_shape`
- `src/Arch/InfraProgress.v:1126` — `free1_progress`

### 2. S1 replacements applied as reviewed

- `CUGlobal.v:195` — `destruct Hphi as [Hk0 [Hwc [Hred Hctl]]]` (was a 3-line chain).
- `CUGlobal.v:202` — single nested `destruct Hwc` with 16 `[` / 16 `]`,
  hypothesis names in dev order: `Hpg1, Hloadout, Hbusy, Hproc, Hsz1, Hsz2,
  Hps, Hpa, Hpa2, Hfree, Hdone, Hpf, Hpf2, Hproto_none, Hwr0, Hrd0, Hparts`.
- `CUIdle.v:526` — single nested `destruct Hwc`, 16 `[` / 16 `]`, same order
  except the `Hproto_none` step correctly preserves the discard:
  `[Hpf2 [_ [Hwr0 [Hrd0 Hparts]]]]`, matching dev's
  `destruct Hproto_none as [_ Hwc_rest]` followed by
  `destruct Hwc_rest as [Hwr0 [Hrd0 Hparts]]`.
- `ComputeUnitProto.v:450` (`corr_get_res`) and `:557` (`corr_save_res`) —
  each a single sentence:
  `all: (destruct Hmatch as [Hout_k _]; unfold <get|save>_res_of, out, step;
  rewrite Hgp; simpl; exact Hout_k).` The `set` / `rewrite … in *` / `change`
  ceremony is gone; the explanatory comment above the `destruct … eqn:Hgp`
  split is retained.

### 3. S2 replacements applied as reviewed; no `replaceAll` overreach

`InfraAlloc.v` has exactly three hunks (`git diff -U0`):

- `:344`, `:347`, `:350` (`pa_progress_mono`, CheckReady/Request/Wait only):
  `cbn [Ctrl.PA.pstep pa_aux Ctrl.PA.Rq.step Ctrl.PA.Rq.progress];
  destruct sizes as [|]; cbn; lia.` The Done and `AllocDone` branches are
  untouched.
- `:1216` — unified bridge:
  `assert (Hbridge_all : forall m, alloc_traj … (S m) = Ctrl.PA.PQ … m)`,
  with `Hbridge` proved by `exact (Hbridge_all n')` (`:1225`) and
  `Hbr_k'` by `exact (Hbridge_all k')` (`:1237`). No other proof in
  `InfraAlloc.v` was changed — the reported `replaceAll` overreach is not
  present in the committed diff (the pre-existing `rewrite Hbridge` at
  `:1634` is identical in `dev` and `HEAD`).
- `InfraProgress.v:1165` (`free1_progress`) — `H0` collapsed to the
  one-liner `assert (H0 : P 0 = false) by (unfold P; cbn; reflexivity).`
  The second, unrelated `H0` assert at `:1779` is untouched.

### 4. No `Admitted` / `Admit` / `Abort`; verified rejection not attempted

- `grep` for `Admitted|Admit|Abort` in all five changed `.v` files: no hits.
- `src/Arch/InfraBridge.v` is not in `git diff --name-only dev...HEAD`
  (diff is empty); the `repeat split` region around `:2674` is
  byte-identical to `dev`.

### 5. Pinned laws untouched

None of `src/Arch/ComputeUnit.v`, `src/Arch/MakeComputeUnit.v`, or
`src/Arch/Core.v` is in the changed file list, so all of the following are
unchanged: `ComputeUnitSig` (`ComputeUnit.v:148`),
`MakeComputeUnit.unit_progress` (`:590`) and `one_step_soundness` (`:650`),
and `Core.rep_inv` (`Core.v:985`), `Core.well_configured` (`:453`),
`Core.global_cycle_bound` (`:246`). The local aliases in `InfraAlloc.v:118-120`
and `InfraProgress.v:138-140` are likewise outside every hunk.

### 6. Remaining checklist items

- **Correctness / proofs:** no new theorems or definitions were added, so
  there is no new axiom surface; `dune build` exits 0 on HEAD (only
  pre-existing warnings, none on changed lines).
- **Duplication / layering / dead code / `REFAC-DISABLED`:** no imports,
  definitions, or cross-module dependencies were added; the bridge
  unification reduces duplication; no `REFAC-DISABLED` blocks in changed files.
- **Docs / style:** public lemma doc comments are unchanged; `git diff --check`
  is clean.

No findings to fix. Ready for the quality gate.
