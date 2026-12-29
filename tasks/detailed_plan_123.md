# Detailed plan — issue #123: Round 2 verified proof golf

Source: Arch review round 2, `simplification.md` findings N1–N4,
N6–N9 (HEAD `ff178ff` after #121/#122). **Proof bodies only, no
statement changes.** Pinned laws untouched. Each replacement must be
re-verified via rocq-mcp before applying (tree moved since review).
`dune build` + `dune build @doc` green per subtask; `rocqchk` at end.

## S1: CUHelpers.ctl_forward 84 → ~13 lines [done] (f5b7379)

File: `src/Arch/CUHelpers.v` only. Replace the 9 phase branches × 2
done-branches (17 repetitions of a 3-line `assert (Hs …) … rewrite Hs.
cbn. reflexivity` block) with the sketch in issue #123 item 1
(`rewrite (Inf.step_ctl s)`, destruct `cu_ctl`/`cu_drive` with
`eqn:`, generic `Hs` assert via `Inf.cu_drive_preserves_ctl`, last
`CtlSave` branch `idtac`). Re-verify the whole proof closes via
rocq-mcp, then apply.

## S2: H0 one-liners + pa_progress_mono clarity [done] (1f44214)

Files: `src/Arch/InfraProgress.v`, `src/Arch/InfraGet.v`,
`src/Arch/InfraAlloc.v` only.

- `InfraProgress.free2_progress` `H0` (:1779-1794): 17 → 1 line
  `assert (H0 : P 0 = false) by (unfold P; cbn; rewrite Haux0; cbn;
  reflexivity).` (bare `free1` form without `rewrite Haux0` fails —
  verified negative in review; confirm again).
- `InfraGet.get_progress` `H0` (:668-687): 20 → 1 line
  `assert (H0 : P 0 = false) by (unfold P; cbn; unfold pg_is_loaded;
  cbn; reflexivity).`
- `InfraAlloc.pa_progress_mono` (:352-370): targeted `cbn
  [Ctrl.PA.pstep pa_aux Ctrl.PA.Rq.step Ctrl.PA.Rq.progress]; cbn;
  lia.` for the three AllocDone handshake branches, and same targeted
  `cbn […]` + trailing bare `cbn.` before the existing `destruct
  (Rp.out …)` for AllocDone-Done. Clarity only, line-neutral.

## S3: InfraStepPres Get carry asserts hoist (30 subproofs → 3) [done] (86b6959)

File: `src/Arch/InfraStepPres.v` only. Hoist `Hal`/`Hrd`/`Hpc` above
the `ctl_get_done` destruct (each: `unfold …cu_drive; destruct
(…cu_proto s); repeat (rewrite let_pair_eq); cbn; rewrite Hctl; cbn;
reflexivity` — `;`-chain over all 5 proto goals; an `all: (…)` form
with `.` separators is a syntax error). Both done branches end
`repeat split; assumption.` Proof 66 → ~20 lines. Then the `_stay`
twin (:588-636) by analogy — verify separately. Re-verify both via
rocq-mcp.

## S4: peel_last Ltac + 5 files + CUHelpers [done] (5 sites; ComputeUnitImpl/CUReduce-2nd stop at intermediates, left) 

Files: `src/Arch/Tactics.v`, `CUAlloc.v`, `CUPrepare.v`,
`CUReduce.v`, `ComputeUnitImpl.v`, `CUHelpers.v`. Add
```coq
Ltac peel_last H := repeat match goal with
  | H : _ /\ _ |- _ => destruct H as [_ H] end.
```
Sites: `CUAlloc.v:1816-1827`, `:1881-1892`; `CUPrepare.v:437-447`;
`CUReduce.v:412-421`, `:425-434`; `ComputeUnitImpl.v` (2 sites); the
inline copy in `CUHelpers.unit_progress_free_suffix` (:1337-1340) —
call `peel_last` there too. Caution (tested in review):
`repeat destruct Hwc' as [_ Hwc']` is **wrong** — it unfolds
`parts_reachable` and peels one level too far; the `match` form stops
at the opaque head constant. Verify in `CUReduce.unit_progress_CtlReduce`
first (8 lines → 1), then migrate.

## S5: residual Hrest destruct chains [done] (3cbf682)

Files: `src/Arch/CUGlobal.v`, `src/Arch/CUHelpers.v`,
`src/Arch/CUPrepare.v`. Nested destructs at `CUGlobal.v:451`
(12 destructs on one line), `:591-600`, `:841-849`, `:993-997`,
`CUHelpers.v:1207-1214`, `CUPrepare.v:~460` (`Hcb_load`). One nested
destruct each (sketch in issue #123 item 6). Bracket-counting care:
12 opens / 12 closes at `:451`. Verify each via rocq-mcp; if a chain
is not a pure conjunction peel, leave it and report.

## S6: Proto* pprogress transports [done] (945cf38; net -4 lines, structure single-sourced)

File: `src/Arch/ComputeUnitProto.v` only. Get (:1123-1159), Alloc
(:1391-1430), Free (:1894-1933) + reverse-direction copies in `Body`
modules (:1186-1197, :1461-1472, :1964-1975). Each dance collapses to
a single `;`-chain (sketch in issue #123 item 8); then extract one
helper per Proto module (`is_done_at_of_phase` /
`is_handshake_at_of_phase`, reverse for `Body`) so each site is
`apply …; exact H`. ~14 lines saved per Proto module. **Do not**
extract a functor-level `MakeHandshakeBundle` (sealing roles through
`RequesterSig`/`ChannelResponder` reintroduces `p.R` projections —
`ChannelSig.v:713-728`). Verify Get first end-to-end via rocq-mcp,
then Alloc/Free by analogy.

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: proof bodies only,
every replacement verified, no statement changes, no
`Admitted`/`Admit`/`Abort`. Quality gate: `dune build`, `dune build
@doc`, `rocqchk`. Last commit carries `Closes #123`. Merge
fast-forward to `dev`; do not push unless asked.
