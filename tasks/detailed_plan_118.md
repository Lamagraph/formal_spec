# Detailed plan — issue #118: verified proof golf

Source: Arch review 2026-12-29, `tasks/proof_notes/arch-review-20261229/
simplification.md` findings 1–6. All replacements were verified live via
rocq-mcp during the review. **Proof bodies only — no statement changes.**
Pinned laws (`ComputeUnitSig`, `MakeComputeUnit.unit_progress` /
`one_step_soundness`, `Core` `rep_inv` / `well_configured` /
`global_cycle_bound`) are untouched. Each worker re-verifies its
replacement via `rocq_start` / `rocq_check` before applying it, then
confirms with `git diff` that only proof bodies changed.

## S1: destruct collapse + corr_*_res (CUGlobal, CUIdle, ComputeUnitProto) [done] (d862d33)

Files (exclusively): `src/Arch/CUGlobal.v`, `CUIdle.v`, `ComputeUnitProto.v`.

1. `CUGlobal.v:194-217` (`link_idle_get`): replace the 4-line `Hphi`
   chain + 15-line `Hwc` chain with
   ```coq
   destruct Hphi as [Hk0 [Hwc [Hred Hctl]]].
   destruct Hwc as [Hpg1 [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hps [Hpa
     [Hpa2 [Hfree [Hdone [Hpf [Hpf2 [Hproto_none [Hwr0 [Hrd0 Hparts]]]]]]]]]]]]]]]]]]]].
   ```
   (Review-verified; identical hypothesis names/order.)
2. `CUIdle.v:515-528`: same pattern — apply the nested-destruct treatment
   but verify it separately first (its last step discards one conjunct;
   the review did not verify this one).
3. `ComputeUnitProto.v:436-469` (`corr_get_res`) and `:560-593`
   (`corr_save_res`): after the `destruct (Stor.get_pair …) eqn:Hgp.
   destruct res …` split (resp. `save_pair`), one sentence closes both
   branches:
   ```coq
   all: (destruct Hmatch as [Hout_k _]; unfold get_res_of, out, step;
         rewrite Hgp; simpl; exact Hout_k).
   ```
   (resp. `unfold save_res_of, out, step`). Drop the `set` / `rewrite
   in *` / `change` ceremony. Review-verified for both (~31 → ~15 lines
   each).

Gate: `dune build` + `dune build @doc` green; `git diff` shows only
proof bodies changed; no `Admitted`/`Admit`/`Abort`.

## S2: targeted cbn + unified bridge + H0 assert (InfraAlloc, InfraProgress) [done] (3689dcf)

Files (exclusively): `src/Arch/InfraAlloc.v`, `InfraProgress.v`.

1. `InfraAlloc.v:344-368` (`pa_progress_mono`): for the
   CheckReady/Request/Wait branches, replace
   `cbn; repeat (rewrite let_pair_eq); cbn; lia.` with
   ```coq
   cbn [Ctrl.PA.pstep pa_aux Ctrl.PA.Rq.step Ctrl.PA.Rq.progress];
   destruct sizes as [|]; cbn; lia.
   ```
   Review-verified on the three identical branches (`destruct sizes` is
   essential — the other variants fail). Done/AllocDone-Done branches
   keep their `Rp.out` case splits.
2. `InfraAlloc.v:1213-1233` (`traj_alloc_shape`): unify the two bridge
   asserts (`Hbridge`, `Hbr_k'` inside `Haux_pre_pq`) into one
   `forall m` assert:
   ```coq
   assert (Hbridge_all : forall m, alloc_traj (ph, aux, snap) A0 (S m)
           = Ctrl.PA.PQ (Allocating (i, a :: rest, bases_rev)) snap A0 m)
     by (intros m; rewrite Hph0, Haux0;
         transitivity (Ctrl.PA.PQ (Allocating (i, a :: rest, bases_rev)) snap
                         (Ctrl.PA.Rp.step A0 None) m);
         [apply (alloc_traj_from_checkready … m Hreq Hidle) | f_equal; exact Hstep_idle]).
   ```
   Then `Hbridge := Hbridge_all n'` and the inner proof is
   `exact (Hbridge_all k')`. Review-verified (the `forall m` assert;
   downstream uses are applications of it).
3. `InfraProgress.v:1165-1181` (`free1_progress`, `H0` assert): 17 lines
   → `assert (H0 : P 0 = false) by (unfold P; cbn; reflexivity).`
   Review-verified.

Gate: `dune build` + `dune build @doc` green; `git diff` shows only
proof bodies changed; no `Admitted`/`Admit`/`Abort`.

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: statements byte-identical,
each replacement actually applied as reviewed, no `repeat split` attempted
on `InfraBridge.v:2674-2684` (verified rejection in the review). Fix
findings iteratively to zero. Quality gate: `dune build`, `dune build
@doc`, `rocqchk`. Last commit carries `Closes #118`. Merge fast-forward
to `dev`; do not push unless asked.
