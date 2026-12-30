# Detailed plan — issue #119: proof factoring (~430 lines)

Source: Arch review 2026-12-29, `tasks/proof_notes/arch-review-20261229/
duplication.md`. All duplicates are exact/near and compile identically —
maintenance risk, not correctness. **No statement changes** except where a
subtask explicitly introduces a generic lemma / `CoreSig` `Parameter` /
`MakeHandshake` functor, keeping all existing lemma names available as
1-line applications / re-exports unless the subtask retargets call sites.
`dune build` + `dune build @doc` green per subtask; `rocqchk` at the end.

## S1: InfraStepPres alloc1/alloc2 dedup (~120 lines) [done] (d438698)

Files: `src/Arch/InfraStepPres.v`, `CUAlloc.v`.

`step_preserves_red_proc_stor_in_alloc1` (404, 51 lines) vs `…_alloc2`
(263, 59 lines), and `…_alloc1_stay` (456, 72 lines) vs `…_alloc2_stay`
(323, 80 lines): statements identical modulo the `alloc1`/`alloc2` name.
Consumers: `CUAlloc.v:1096,1129` (alloc2) and `:1229,1262` (alloc1).
Determine which proof shape generalises (both compile against the
identical statement; the alloc2 pair handles the `PLAlloc` let-pair with
`set`/`change`/`destruct Hpair` vs direct `cbn` in alloc1), keep one
pair, retarget the four `CUAlloc.v` call sites, delete the other pair.

## S2: Proto* handshake via MakeHandshake (~110 lines) [done] (13f39b9)

**Deviation (review finding 2):** no `MakeHandshake` functor was delivered.
The implementation is a term-level polymorphic core in `ChannelSig.v`
(`handshake_pstep`/`handshake_PQ`/`handshake_pred` + eight laws proved
once), because a functor over `RequesterSig`/`ChannelResponder` seals the
roles behind `p.R` projections and breaks downstream `match` destructs
(rationale in `ChannelSig.v:673-692`). Net −16 lines; the five substantive
`Hhandshake_*` laws are single-sourced via `exact` transport.

Files: `src/Arch/ChannelSig.v`, `ComputeUnitProto.v`.

`ProtoGet`/`ProtoAlloc`/`ProtoSave`/`ProtoFree` re-define the same
handshake machine: `state`/`phase_of`/`pstep`/`PQ` (1010–1060,
1283–1333, 1557–1608, 1785–1835); `handshake` + `HPQ_S`/`HPQ_0`/
`Hhandshake_*` (1103–1156, 1375–1424, 1631–1680, 1877–1926); `PQ_step`
(1205, 1480, 1714, 1983). Proof bodies byte-identical modulo channel
names. `ChannelHandshake` (`ChannelSig.v:620–674`) already declares the
eight laws as `Parameter`s but no generic functor proves them. Add one
`MakeHandshake` functor in `ChannelSig.v` parameterised by
`(p, Req, Resp)` defining `state`/`phase_of`/`pstep`/`PQ`/`handshake`
and proving the eight laws once; each `Proto*` instantiates it and keeps
only its channel-specific `pcorrect`/`pprogress`. Consumers use
`Proto*.PQ`/`pstep` unqualified in several places — keep the qualified
names working (re-export from the instantiations) and do the migration
behind a green build, one channel at a time if needed. Also collapse the
`Module … : ChannelWidth` quartet (128/136/144/152, trivial `unfold …;
lia`) into the functor if it parameterises cleanly.

## S3: CoreSig promotion of cu_drive_preserves_ctl / step_ctl (~40 lines) [done] (eb2de60)

Files: `src/Arch/Core.v`, `InfraCore.v`, `InfraStepPres.v`,
`InfraStayProg.v`.

`cu_drive_preserves_ctl` in `InfraStepPres.v:149` and byte-identical
copies `…_IB` 564 / `…_IG` 577; `step_ctl` in `InfraCore.v:111` (31
lines) vs `InfraStayProg.v:163` (31 lines, byte-identical modulo `IB.`).
Sub-functors receive only `Core.CoreSig` and cannot import `InfraCore`.
Promote both to `Parameter`s in `CoreSig` (`Core.v:1065+`, precedent
`rep_inv_wf`/`wiring_*` at 1094–1116), prove them once in `MakeCore`
(and keep the `InfraCore.step_ctl` name as a 1-line alias if consumers
use it), and make the `InfraStepPres`/`InfraStayProg` copies 1-line
`exact (Core.…)` applications. Do NOT delete the copies without the
promotion.

## S4: ChannelSig type vs MakeChannelSig (~35–45 lines) [done] (286359d)

Files: `src/Arch/ChannelSig.v` (and consumers only if forced).

`Module Type ChannelSig` (`:332–409`) vs `Module MakeChannelSig`
(`:422-500`): same four `Definition`s and four lemmas with identical
proofs. Same pattern one layer down: `ChannelResponder`'s
`sig_state_iter`/`progress_sig` (157, 167) vs `ResponderSigState` (222,
232). **First verify whether Rocq retains `Module Type` proofs for
implementors** (experiment in a scratch file via rocq-mcp): if yes,
delete the `MakeChannelSig` copies; if no, `Parameter`-ify the type's
four lemmas (the `CoreSig` pattern) and keep single proofs in
`MakeChannelSig`. Keep `ChannelResponder`'s copy only if type proofs
prove load-bearing for responders.

## S5: small clusters (re-export, stay, cycle_bound, dead tactics) [done] (a0481cc)

Files: `src/Arch/Infra.v`, `InfraBridge.v`, `CUHelpers.v`, `CUPrepare.v`,
`Allocator.v`, `ActivePairsStorage.v`, `RhsShape.v`, `Util.v`,
`CUAlloc.v`, `CUApply.v`, `CUFree1.v`, `CUFree2.v`, `CUGet.v`, `CUIdle.v`,
`CUReduce.v`, `CUSave.v`, `CUGlobal.v`, `MakeComputeUnit.v`,
`InfraStepPres.v`.

1. `CUHelpers.step_apply_eval` (`CUHelpers.v:959`) re-proves
   `InfraBridge.v:836` — add the missing `Infra.v` re-export (pattern of
   `:531/544`) and delete `CUHelpers.v:959–977` (~17 lines).
2. `prepare_proto_stay` (`CUPrepare.v:62`) / `apply_proto_stay`
   (`CUHelpers.v:979`) byte-identical 17-line inductions — one generic
   lemma in `CUHelpers.v` parameterised by phase/`done` predicate/
   `step_*_eval`; `CUPrepare.v:62` becomes a 1-line application (~15).
3. `cycle_bound_reachable_le` proved 3× (`Allocator.v:419`,
   `ActivePairsStorage.v:428`, `RhsShape.v:170`) — generic `reachable_le`
   in `Util.v` over an abstract `reachable` predicate + `step_mono`/`init`
   hypotheses (needs a `Module Type`-style abstraction — a plain lemma
   over `step` does not suffice) (~8–10). The `cycle_bound_*` trio itself
   is `Parameter` interface, not duplication — do not touch.
4. Delete the 6 dead `wc_reestablish` definitions (12 defined, 6 used:
   keep `CUApply`, `CUGet`, `CUGlobal`, `CUIdle`, `CUReduce`,
   `MakeComputeUnit`; delete `CUAlloc:59`, `CUFree1:55`, `CUFree2:57`,
   `CUHelpers:55`, `CUPrepare:56`, `CUSave:56`) (~24).
5. `InfraStepPres.v:779-785` and `:788-794` prove the same `Hrs` assert
   twice (one per `ctl_get_done` branch) — hoist it above the destruct.

## S6: Ltac factorings (progress_*_sig, cu_step trios) [done] (fa23f11)

Files: `src/Arch/LtlTac.v`, `Tactics.v`, `Core.v`, `InfraBridge.v`,
`CUHelpers.v`, and the part signatures (`Allocator.v`,
`ActivePairsStorage.v`, `Mem.v`, `RhsShape.v`, `Reducer.v`,
`ReductionResultProcessor.v`, `ActivePairsLoader.v`, `ChannelSig.v`).

1. `progress_*_sig`: 13 `LeadsTo` foldings with the same 4-line proof
   (`Allocator.v:521,537`; `ActivePairsStorage.v:485,501`; `Mem.v:385,
   399`; `RhsShape.v:212`; `Reducer.v:512`; `ReductionResultProcessor.v:
   570`; `ActivePairsLoader.v:605`; `ChannelSig.v:167,232` + 397/488).
   One generic lemma in `LtlTac.v` (`leads_to_of_progress`) or an
   `ltl_progress` Ltac next to `ltl_leadsto` (`LtlTac.v:293`) (~25).
2. `Core` `cu_step_*`/`hrel_*` trios (`Core.v`: 1357/1369/1381,
   1410/1437/1464, 1426/1453/1480, 1498/1516/1560) and `step_*_eval`
   (`Core.v` 1767/1793/1818/1843/1870; `InfraBridge.v` 180/786/811/836;
   `CUHelpers.v:959` — note S5.1 may already remove the CUHelpers copy).
   `cu_step_eval` / `cu_step_carry` Ltac in `Tactics.v` (projections /
   phase / `done` predicates differ, so no single lemma statement
   covers the trios) (~25–30). Verify each Ltac use via rocq-mcp before
   applying.

## S7: dead protocol layer deletion (decision B7) [done] (e4e3d20)

Files: `src/Arch/Protocol.v`, `ChannelSig.v`, `ComputeUnitProto.v`
(consumers only if forced).

**Decision: delete.** `Protocol.MakeProtocol` (`Protocol.v:253`) is
never instantiated; `ChannelSig.v:133` `Module Type ChannelResponder`
re-declares `Protocol.ResponderSig`'s five fields minus
`resp_valid`/`correct`; `Protocol.v:269` `Inductive phase` is
constructor-identical to `ChannelSig.v:51` `Inductive ChannelPhase`.
Delete `MakeProtocol` + `ResponderSig` + `phase`; keep `RequesterSig`
(which `ChannelSig` reuses). Grep first for every use; if any consumer
genuinely needs `MakeProtocol`'s `pprogress`/`pcorrect` proofs, stop
and report Blocked with evidence (fallback: record `MakeProtocol` as a
reference construction in `Protocol.v` instead of deleting).

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: statements preserved
(except the intended new generic lemmas/`Parameter`s), all existing
lemma names still available, no `Admitted`/`Admit`/`Abort`, estimated
savings realised. Fix findings iteratively to zero. Quality gate:
`dune build`, `dune build @doc`, `rocqchk`. Last commit carries
`Closes #119`. Merge fast-forward to `dev`; do not push unless asked.
