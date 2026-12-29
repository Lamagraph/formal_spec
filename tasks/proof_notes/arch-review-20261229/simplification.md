# Arch tree — Review D: Proof simplification / golf candidates

Branch `dev`, HEAD `086f1de`. READ-ONLY review; no project files edited.
Method: `grep -n` + ~40-line windows, python proof-length scan (Lemma/Theorem…
Proof…Qed), `rocq_health` (Rocq 9.3.0 / pyrocq 0.2.0, ok), rocq-mcp
verification for top candidates. Pinned-law statements are out of scope
(`ComputeUnitSig`, `MakeComputeUnit.unit_progress`/`one_step_soundness`,
`Core.rep_inv`/`well_configured`/`global_cycle_bound`); only proof bodies.

Status: initial scan done; deep-dives in progress. Findings appended as
completed. Verified count so far: 0.

## Initial scan (tree-wide, corrected scan: 841 proofs; first pass merged
one-line `Proof. … Qed.` lemmas — discarded)

Longest proofs (statement…Qed):

| proof lines | file:range | name |
|---:|---|---|
| 803 | `CUAlloc.v:164-973` | `alloc_traj_ready_quiescent` |
| 624 | `InfraProgress.v:1126-1764` | `free1_progress` |
| 579 | `InfraBridge.v:2645-3250` | `alloc_traj_grants_inv` |
| 548 | `InfraAlloc.v:1176-1738` | `traj_alloc_shape` |
| 451 | `InfraGet.v:641-1100` | `get_progress` |
| 424 | `InfraProgress.v:1766-2198` | `free2_progress` |
| 390 | `InfraBridge.v:4431-4836` | `apply_entry_witnessed` |
| 361 | `InfraBridge.v:5980-6350` | `completed_reduction_noop_no_rule` |
| 324 | `CUAlloc.v:1347-1687` | `alloc_loop_to_reduce` |
| 316 | `InfraBridge.v:4839-5170` | `apply_entry_witnessed_drive` |

Negative results (not outliers): `Core.v` max 43 lines
(`joint_wiring_generic` 1900-1981); `ComputeUnitProto.v` max 31 lines
(`corr_get_res` 436-469) — 2896 lines are mostly definitions + 95 small
proofs; `MakeComputeUnit.v` only 2 proofs, max 32 lines
(`unit_progress` 588-633, `one_step_soundness` 648-673) — pinned laws
there are short. `CUAlloc.v` (not in the brief's list) is the tree's
worst outlier: `alloc_traj_ready_quiescent` 803 lines.

Anti-pattern counts (heaviest files): `cbn` 598 in `InfraBridge.v`, 333 in
`InfraAlloc.v`, 240 in `InfraProgress.v`; `unfold` 320 / 144 / 64;
`destruct` 1048 / 148 / 143; `assert` 453 / 234 / 88; `repeat (...)` 81 in
`InfraProgress.v`, 73 in `InfraAlloc.v`, 26 in `Core.v`. Tree-wide:
`exact` 2888, `destruct` 2742, `cbn` 2605, `assert` 2038, `unfold` 1454,
`lia` 1071, `rewrite … in` 903, `change` 507, `repeat (` 414.
`auto`/`eauto`/`intuition`/`firstorder`/`tauto` almost unused (13/76/1/0/0)
despite large conjunction/arithmetic tails. `wc_reestablish` is copy-pasted
as a `Tactic Notation` in 12 files (see finding 1, to be written).

`MakeComputeUnit.v` has only 2 proofs (686 lines, mostly definitions);
its pinned laws are not length outliers — check separately.
`Core.v` has 44 proofs; top outliers to be extracted below.

## Findings

### 1. `wc_reestablish` copy-pasted in 12 functor modules — info, plausible-unverified
- **Location:** identical 5-line `Tactic Notation` at `CUHelpers.v:55`,
  `CUApply.v:55`, `CUFree1.v:55`, `CUFree2.v:57`, `CUGet.v:58`,
  `CUIdle.v:57`, `CUPrepare.v:56`, `CUReduce.v:55`, `CUSave.v:56`,
  `CUAlloc.v:59`, `CUGlobal.v:116`; variant (extra `unfold well_configured`)
  at `MakeComputeUnit.v:220`. All 12 files already `Require Import …Tactics`.
- **Current cost:** ~60 duplicated lines + drift risk (the `MakeComputeUnit`
  variant already diverges).
- **Proposed:** parameterize the predicate as a `constr` argument in
  `Tactics.v` (`wc_reestablish s1 Hctl WC := unfold WC; …`) and delete the
  12 copies. **Not** a plain move: `Tactics.v` imports only Stdlib + `Util`
  (layering, header lines 11–12) and cannot name `Inf.Core.well_configured`
  — the copies exist because each is inside a functor with its own `Inf`
  parameter. A parameterized version must be verified in-context before
  adopting. Verified? **No (plausible-unverified).**

### 2. Manual `destruct …_rest` chains instead of one nested destruct — info, VERIFIED (CUGlobal)
- **Location:** `CUGlobal.v:194-217` (`link_idle_get`): 4-line `Hphi` chain
  + 15-line `Hwc` chain; same pattern at `CUIdle.v:515-528` (14 lines).
- **Current cost:** 19 lines, fragile to conjunct reordering.
- **Proposed (verified via `rocq_start`/`rocq_check`/`rocq_step_multi`,
  state after `ltl_leadsto` + `cbn in Hwc`):**
  ```coq
  destruct Hphi as [Hk0 [Hwc [Hred Hctl]]].
  destruct Hwc as [Hpg1 [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hps [Hpa
    [Hpa2 [Hfree [Hdone [Hpf [Hpf2 [Hproto_none [Hwr0 [Hrd0 Hparts]]]]]]]]]]]]]]]]]].
  ```
  Both close with identical hypothesis names/order as the manual chain.
  Precedent already in the same file: `link_get_prepare:313` and
  `unit_progress_sig:1146` use nested destructs. `CUIdle.v` needs the same
  treatment (its last step discards one conjunct — not verified).
  Verified? **Yes** for `CUGlobal.v:194-217`; CUIdle plausible-unverified.

### 3. `corr_get_res` / `corr_save_res`: two identical branches, `set`/`change` ceremony — info, VERIFIED
- **Location:** `ComputeUnitProto.v:436-469` and `:560-593`.
- **Current cost:** 31 + 30 lines; each branch repeats `unfold …; set
  (GP := …) in *; rewrite Hgp in *; simpl; destruct Hmatch …; unfold …;
  change (… = Some GPair … / SaveOk …); exact Hout_k`.
- **Proposed (verified: full proof finishes via `rocq_check`):** after
  `destruct (Stor.get_pair s) as [s' res] eqn:Hgp. destruct res as [[a1 a2]|].`
  (resp. `destruct (Stor.save_pair …) eqn:Hgp. destruct res.`), one sentence
  closes both branches:
  ```coq
  all: (destruct Hmatch as [Hout_k _]; unfold get_res_of, out, step;
        rewrite Hgp; simpl; exact Hout_k).
  ```
  (resp. `unfold save_res_of, out, step`). `rewrite Hgp; simpl` alone
  aligns the matches — the `set`/`rewrite in *`/`change` steps are
  redundant. Each proof drops to ~15 lines. Verified? **Yes** (both).

### 4. `cbn; repeat (rewrite let_pair_eq); cbn` — targeted `cbn […]` replaces it — info, VERIFIED (first branches)
- **Location:** `InfraAlloc.v:344-368` (`pa_progress_mono`): 6 near-identical
  branches; 32 occurrences of the exact chain in `InfraAlloc.v`, 403
  `repeat (rewrite let_pair_eq…)` tree-wide (`let_pair_eq` is `Basics.v:33`).
- **Current cost:** 3 tactics per branch, hiding which constants matter.
- **Proposed (verified on the CheckReady/Request/Wait goals after
  `destruct ph`, via `rocq_step_multi` + `rocq_check`):**
  ```coq
  cbn [Ctrl.PA.pstep pa_aux Ctrl.PA.Rq.step Ctrl.PA.Rq.progress];
  destruct sizes as [|]; cbn; lia.
  ```
  (`simpl; lia`, bare `repeat (rewrite let_pair_eq); cbn; lia` and
  `unfold …; cbn` variants all **fail** — `destruct sizes` is essential.)
  The Done/AllocDone-Done branches still need their `Rp.out` case splits.
  A file-local `Ltac unlet := repeat (rewrite let_pair_eq)` (plus an `in H`
  variant) in `Tactics.v` would collapse the remaining 403 occurrences
  syntactically — plausible-unverified, not needed for the verified win.
  Verified? **Yes** for the three identical branches.

### 5. `free1_progress` `H0` assert: 17 lines for `P 0 = false` — info, VERIFIED
- **Location:** `InfraProgress.v:1165-1181`.
- **Current cost:** 4 intermediate asserts (`Hbase`, `Hfst`, `Haux`) each
  proved by `reflexivity`, plus manual `unfold …; rewrite …; cbn`.
- **Proposed (verified via `rocq_start` + prefix replay + `rocq_step_multi`;
  all 5 candidates succeeded, simplest shown):**
  ```coq
  assert (H0 : P 0 = false) by (unfold P; cbn; reflexivity).
  ```
  Verified? **Yes.**

### 6. `traj_alloc_shape`: same bridge proof written twice — info, VERIFIED
- **Location:** `InfraAlloc.v:1213-1218` (`Hbridge`) and `:1228-1233`
  (`Hbr_k'` inside `Haux_pre_pq`) — identical `rewrite Hph0; rewrite Haux0;
  transitivity …; apply alloc_traj_from_checkready …; f_equal; exact Hstep_idle`,
  differing only in `n'` vs `k'`.
- **Proposed (verified: unified assert accepted via `rocq_step_multi`):**
  ```coq
  assert (Hbridge_all : forall m, alloc_traj (ph, aux, snap) A0 (S m)
        = Ctrl.PA.PQ (Allocating (i, a :: rest, bases_rev)) snap A0 m)
    by (intros m; rewrite Hph0, Haux0;
        transitivity (Ctrl.PA.PQ (Allocating (i, a :: rest, bases_rev)) snap
                        (Ctrl.PA.Rp.step A0 None) m);
        [apply (alloc_traj_from_checkready … m Hreq Hidle) | f_equal; exact Hstep_idle]).
  ```
  Then `Hbridge := Hbridge_all n'` and the inner proof is `exact (Hbridge_all k')`
  — saves ~6 lines and one copy of the `alloc_traj_from_checkready` call.
  Verified? **Yes** (the `forall m` assert; downstream uses are
  applications of it).

### 7. `alloc1_endpoint_alloc_state` appears to be a corollary of `alloc_suffix_endpoint_alloc_state` — info, plausible-unverified
- **Location:** `InfraBridge.v:272-479` (190 lines) vs `:489-693` (187 lines).
  `diff` of the two proof bodies: **24 diff lines** over 190. The first is
  the `i := 0, bases_rev := nil, snap := cu_alloc s` instance, with
  `init_alloc_proto s` unfolded to that triple (`Hast0`, lines 298-300).
  Its conclusion (`cu_alloc … = fst (Alloc.alloc …)`) is literally the
  second's.
- **Proposed:** prove the first in ~10 lines by applying the second with
  `i := 0, bases_rev := nil, snap := IA.Ctrl.cu_alloc s`, supplying `Hast0`
  (from `Halloc_sizes`) as the `cu_proto` premise. Saves ~180 lines.
- Verified? **No (plausible-unverified)** — the instance shape is
  diff-verified, but the application (hypothesis order, `Halloc_sizes`
  only feeding `Hast0`) was not run through rocq-mcp. Largest single
  saving in this review; worth a dedicated pass. No pinned-law statement
  is affected (both are internal bridge lemmas).

### 8. `alloc_traj_grants_inv` base case — `repeat split` golf ATTEMPTED, REJECTED (verified negative)
- **Location:** `InfraBridge.v:2674-2684` (11 lines: 9 sequential `split`s).
- Tried via `rocq_step_multi`: `repeat split; try reflexivity; try (intros …;
  destruct Hp); try apply NoDup_nil; …` and a `first […]` variant.
  Both left goals (first conjunct `pa_aux ast0 = …` needs `rewrite Hast0`
  before `reflexivity`, and `repeat split` over-splits the remaining
  conjuncts). The sequential `split` form is load-bearing as written.
  Do not re-attempt without a `split` that respects the nested
  `grant_facts` structure. Verified? **Yes — rejection verified.**

### 9. Non-findings (checked, no action)
- `Core.v` `joint_wiring_*` (6 × ~20 lines) already factor through
  `joint_wiring_generic` (`Core.v:1900`); only the `step_*_eval` name
  differs per phase. `Core.v` max proof 43 lines; `ComputeUnitProto.v`
  max 31; `MakeComputeUnit.v` max 32 — none are length outliers despite
  file sizes.
- `LtlTac`/`ctl_*` automation is used only in `CUGlobal.v` (11/12 proofs);
  the `Infra*`/`ComputeUnitProto` heaviest proofs conclude `exists n …`,
  not `LeadsTo`, so the tactics do not apply. `Tactics.v`'s
  `reduce_def`/`decide_eqb`/`pair_proj_eq` are used only in
  `TacticsSelfTest.v` — shipped but not adopted in hot modules (info;
  adopting them is a rewrite, not a proof golf).
- The other 500+ line proofs (`free1_progress`/`free2_progress`,
  `alloc_traj_grants_inv`, `traj_alloc_shape`, `CUAlloc.alloc_traj_ready_quiescent`
  803 lines) are case-analysis + `pprogress`-bridge structures, not
  single-tactic collapses; the only verified slice inside them is finding 6
  (and finding 5 for `free1_progress`). No blanket `lia`/`auto` replacement
  was verified — `auto`/`eauto`/`intuition` counts tree-wide are 13/76/1
  and the heavy proofs' goals are state equalities, not conjunctions.

## Coverage table

| File | Lines | Proofs | Deep-dive | Findings |
|---|---:|---:|---|---|
| `InfraBridge.v` | 6540 | 109 | top 12 + base-case attempt + endpoint diff | 7 (plausible), 8 (rejected) |
| `ComputeUnitProto.v` | 2896 | 95 | top 8 + `corr_*_res` verified | 3 (verified) |
| `Core.v` | 2376 | 44 | top 12 + `joint_wiring_*` diff | 9 (non-finding) |
| `CUGlobal.v` | 1231 | 12 | all 12, `link_idle_get` verified | 2 (verified) |
| `MakeComputeUnit.v` | 686 | 2 | both proofs read | 1 (variant), 9 |
| `InfraProgress.v` | 2201 | 11 | `free1_progress` prefix + `H0` verified | 5 (verified) |
| `InfraAlloc.v` | 1740 | 34 | `pa_progress_mono` + `traj_alloc_shape` verified | 4, 6 (verified) |
| `CUAlloc.v` (extra) | 1930 | 23 | outlier scan only (803-line top proof) | — |
| Tree-wide | — | 841 | anti-pattern counts, `wc_reestablish`/`let_pair_eq` greps | 1, 4 (global) |

Verified replacements: **5** (findings 2, 3 ×2 proofs, 4, 5, 6) + 1 verified
rejection (finding 8). Plausible-unverified: findings 1, 7 (and CUIdle
part of 2, global `unlet` of 4).

