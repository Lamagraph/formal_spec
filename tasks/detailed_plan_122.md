# Detailed plan — issue #122: Round 2 safe dedups

Source: Arch review round 2, `duplication.md` findings 2, 3, 11
(HEAD `51d7e55` after #121). Statements identical modulo name; proofs
compile identically. `dune build` + `dune build @doc` green per item.
No `Admitted`/`Admit`/`Abort`. Last commit carries `Closes #122`.

## S1: CUAlloc alloc1/alloc2 invariant pairs (~62 lines)

Files: `src/Arch/CUAlloc.v`, `src/Arch/MakeComputeUnit.v`.

`alloc2_red_proc_stor_invariant_lt` (:1084, 25 lines) vs
`alloc1_…_lt` (:1217) and `alloc2_…_le` (:1111, 37 lines) vs
`alloc1_…_le` (:1244): statements identical modulo name, proofs
line-for-line identical (including the call to
`Inf.step_preserves_red_proc_stor_in_alloc2`). Keep one pair (the
`alloc2_*`), retarget the three remaining call sites
(`CUAlloc.v:1382,1470,1593`) and the `MakeComputeUnit.v:187` alias,
delete the `alloc1_*` pair. Also fix stale `MakeComputeUnit.v:370,393`
comments describing an alloc1/alloc2 difference (and misattributing
`cu_red` preservation to the `lt` variant). Verify by grep that no
`alloc1_red_proc_stor_invariant` references remain after retargeting.

## S2: CUGlobal.terminal_loader_populated is a copy of CUIdle's (~47)

Files: `src/Arch/CUGlobal.v`.

`CUGlobal.v:1059–1107` vs `CUIdle.v:453–501`: identical statement,
49-line proof modulo the `I.` prefix (`CUGlobal.v:93` already
instantiates `Module I := CUIdle.MakeIdle …`). The
`CUGlobal.v:1053–1058` header claim distinguishing them is false —
both take exactly the two `cu_ctl` facts. Replace the body with
`Proof. exact (I.reduction_terminal_loader_populated s1 n Hctl Hidle). Qed.`
and correct the header claim. Call sites: `CUGlobal.v:1176`,
`CUIdle.v:602`, `MakeComputeUnit.v:202` (names unchanged, so no
call-site edits expected — verify by build).

## S3: delete dead ChannelSig.handshake_PQ (~19 lines)

Files: `src/Arch/ChannelSig.v`.

`handshake_PQ` (:741–759): used only recursively inside itself. No
consumer in `ComputeUnitProto.v`; its `handshake_HPQ_*` /
`handshake_PQ_step` lemmas were deleted in `eb85392`. The five
`handshake_Hhandshake_*` laws use only `handshake_pstep` /
`handshake_phase_of` / `handshake_pred`. Delete `handshake_PQ` and
check no reference remains (grep). (#124's Proto* aliasing pass is
deferred behind this task; if it later needs a PQ home it will
re-introduce a generic lemma deliberately.)

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: no statement changes
except deleted lemmas; retargetings complete; no `Admitted`/`Admit`/
`Abort`. Quality gate: `dune build`, `dune build @doc`, `rocqchk`.
Merge fast-forward to `dev`; do not push unless asked.
