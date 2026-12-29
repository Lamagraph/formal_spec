# Arch review — B: COMMENTS consistency

Scope: all 55 files in `src/Arch/*.v`, branch `dev`, HEAD `086f1de`.
Lens: post-#106 self-contained rocqdoc comment consistency.
Method: `grep -n` + ~40-line read windows; `rocq_query` spot-checks.
Pre-flight fact (given): `dune build @doc` warning-clean on forced rebuild — no rocqdoc-warning hunt.

Status: IN PROGRESS — findings appended per cluster as inspected.

## Findings

### Interim (clusters 1–2: foundational + signature-only modules)

1. **minor** — `src/Arch/ActivePairsLoader.v:1-76` (whole header): no `Layering` paragraph, unlike the other signature-only modules (`Allocator.v:72`, `Mem.v:100`, `ActivePairsStorage.v:61`). Header ends at the A10 paragraph. Imports (`ClockDomain`, `Util`, `Rtl`, `Ltl`, `LtlTac`, `Agent`, `ComputeUnitContext`, `Mem`, `MemContents`) are only discoverable from the `Require Import` block at lines 78–88. Fix: add a `Layering` paragraph matching the siblings.

2. **minor** — Decision-code provenance is external / inconsistent: `A1`–`A13` are defined only in `docs/principles-arch.md:22-142`, not in any `.v` file; `P1`–`P6` only in `docs/principles-project.md`, yet Arch uses `P1` (machine↔core correspondence, e.g. `Allocator.v:550`, `ActivePairsLoader.v:369`) and `P10` (wires unified with rewiring, `Reducer.v:83,88,189`) with no in-tree definition of `P10` (only inline glosses). `F` (joint-port laws, `Allocator.v:771`, `ActivePairsStorage.v:630`) and `D-list` (`Bram.v:47`) are likewise gloss-only. `Rtl.v:19-39` defines only A1–A8 (and glosses A1 correctly as combinational purity); elsewhere `A1` is glossed as the Mealy shape "pure `[state, input -> next-state, output]`" (e.g. `Mem.v:20`, `Allocator.v:18`, `ActivePairsStorage.v:52`), which is a different (if related) statement — a reader of rocqdoc alone cannot tell A1 has two glosses. Fix: either add a short "Decision codes" note to the first file using each code (or to `Rtl.v` for A*), and gloss `P10`/`F` once canonically; do not rely on `docs/` for self-containment.

3. **minor** — `src/Arch/LtlTac.v:45,62`: both `D4` and `D9` are titled "Cascade order" (D4 = `[eauto]` branches must not rewrite via `[Resolve]`; D9 = `[ltl_auto]` tries folded-form tactics before `[ltl_simpl]`). Same title, different cascades. Also `D1/D5/D8` are skipped in all three `*Tac` headers (`LtlTac`, `CtlTac`, `CtlStarTac`) with no note that numbering is global. Fix: rename one (e.g. D4 "eauto-branch rewrite restriction") and/or note the gaps.

4. **info** — `D2/D3/D7` are repeated near-verbatim in `LtlTac.v:36-61`, `CtlTac.v:41-55`, `CtlStarTac.v:49-61` (adapted per DB name). This is the only place D* are defined, so repetition is load-bearing for self-containment; acceptable, but it is the de-facto definition site — say so in one file or accept the triplication as convention.

5. **info (verified, no action)** — "No concrete instance exists yet" claims sampled are true: `AgentSizeSig.v:16`, `Mem.v:47`, `ActivePairsStorage.v:143`, `RhsShape.v:9` — grep of `src/` shows `AgentSizeSig`/`RhsShapeSig`/`LoaderSig` etc. occur only as functor parameters, never as instantiated modules. Provenance grep (`docs/|issue #[0-9]|task #[0-9]|\(S[0-9]+\)|tasks/`) returned **zero** hits in all 55 files.

6. **blocking** — 10 per-phase sub-functors have **no module header at all**: `CUAlloc.v`, `CUApply.v`, `CUFree1.v`, `CUFree2.v`, `CUGet.v`, `CUHelpers.v`, `CUIdle.v`, `CUPrepare.v`, `CUReduce.v`, `CUSave.v` all begin directly with `Require Import …` (e.g. `CUIdle.v:1`, `CUSave.v:1`). Every other headered file opens with a `( ** Module — …)` block stating What/Why; `MakeComputeUnit.v:35-38` even says "The per-phase concerns live in one-concern-per-file sub-functors ([CUGet], [CUPrepare], [CUAlloc], …)" without giving those files headers of their own. Worse, `CUSave.v` (83 lines) contains **zero comments anywhere** (grep for `(*`/`(**` = 0 hits), and `CUFree1.v`/`CUFree2.v` have only 2 inline proof comments each. Fix: add a 5–10-line header per file (phase, entry/exit, which `unit_progress_Ctl*` lemma it discharges, what it reuses from `Inf`/`CUHelpers`), mirroring `Infra*.v` headers.

7. **minor** — Provenance leftovers slip past the strict `\(S[0-9]+\)` grep because they carry letter suffixes: `Infra.v:19` and `Infra.v:432-433` ("moved to [Core] in S29b / were deleted in S29c"), `Core.v:1187` ("complement the S29a"), `MakeComputeUnit.v:252,490` ("S5d final piece" / "S5d, 10th per-phase lemma"), `InfraGet.v:98` ("Get-phase bridge (S5a)"), `InfraEntry.v:141` and `InfraStayProg.v:195` ("(S5d)"). Also undefined shorthand labels in banners/comments: `H2`–`H11` (`InfraEntry.v:191,225,287,363,451`), `G1`/`G3`/`G5` (`InfraBridge.v:397,471,685`; `InfraProgress.v:1211,1836`), `R1` (`InfraStepPres.v:147`), `DECIDE-L5` (`Protocol.v:204`), `DECIDE-11` (`Bram.v:70`). The strict grep returns zero, but the spirit (no task/subtask IDs in rocqdoc) is violated. Fix: drop the IDs, keep the factual sentence ("moved to [Core]", "the Get-phase bridge").

8. **minor** — Stale / self-contradictory counts and C8 claims: `Infra.v:14` and `Infra.v:205-206` credit `MakeInfraCore` with "C8 iteration helpers", but `InfraCore.v:24-25` says the helpers live in `Util` and `InfraCore.v:263-267` is an **empty** "(** ** Generic iteration helpers *)" banner directly above `End MakeInfraCore.` (nothing between). `MakeComputeUnit.v:27,33` says "nine [unit_progress_Ctl*] lemmas" while the file defines 12 `unit_progress_Ctl*` aliases (`MakeComputeUnit.v:172-201`, including `_tight`/`_suffix` variants) and `MakeComputeUnit.v:490` calls CtlIdle the "10th per-phase lemma" (there are nine phases). Fix: say "nine phases (12 lemmas incl. tight/suffix variants)" and delete the empty C8 banner / correct `Infra.v`.

9. **minor** — Layering paragraphs understate direct imports: `Mem.v:100-103` and `Allocator.v:72-75` say they `Require Import` only `ClockDomain` + `Util` (+ Stdlib), but both also import `Rtl`, `Ltl`, `LtlTac` (`Mem.v:131-133`, `Allocator.v:136-138`). `ActivePairsStorage.v:61-67` lists them correctly. Similarly `Protocol.v:49-51` ("above the part Sigs it is parameterized by") while it imports only `Util` + Stdlib (the role Sigs are defined in the same file), and `Core.v:18-19` ("depends only on the part Sigs and [ComputeUnitProto]") while importing `INet.*`, `Rtl`, `Ltl` directly. Fix: list the temporal-layer imports, or qualify ("above the part Sigs in the dependency graph").

10. **minor** — `InfraStayProg.v:19-20` claims it depends on `[InfraBridge] / [InfraGet]`, and imports `InfraGet` (`InfraStayProg.v:88`), but no `IG.` / `MakeInfraGet` instantiation exists in the file (only `IB := MakeInfraBridge`, line 147) and the Cross-concern paragraph (lines 23-33) mentions only `IB`. Either the import is dead or a dependency went unrecorded. Fix: drop the import + the `/ [InfraGet]` claim, or record what it is used for.

11. **minor** — Header style outliers: `Tactics.v:1-67` and `TacticsSelfTest.v:1-11` use 2-space indentation, no "Tactics — …" title line, and a `***)` close, unlike the ` * …` / ` *)` house style of the other 53 files. `ChannelSig.v:1-34` uses a `(**************************************************************************)` banner with three separate `(** … *)` blocks and no `Layering` paragraph (it has a "**No circularity**" block instead). `Bram.v` and `ClockDomain.v` likewise have no `Layering` heading (dependency prose instead, `Bram.v:14-22`, `ClockDomain.v:17-18`) — acceptable prose, but flagging the heading inconsistency. `MemContents.v` (12 lines) and `ComputeUnitProto.v` (19 lines) are terse but complete. Fix: normalize `Tactics*` indentation/title; add a one-line `Layering` sentence to `ChannelSig`/`Bram`/`ClockDomain` if the heading is to be mandatory.

12. **info** — Phrasing that checked out (no fix): Mealy/Moore is consistent under `Rtl.v:341-348` (Mealy output depends on state+input; Moore observation state-only) — `Allocator`/`Mem`/`ActivePairsStorage`/`Protocol.ResponderSig` have input-taking `*_out` windows and are called Mealy; `ActivePairsLoader`/`ReductionResultProcessor`/`Protocol.RequesterSig` have state-only windows and are called Moore even though `step` takes a response/ack. "Memory" (prose) / `Mem` (module) / `MemorySig` (signature) is used consistently; "writer" appears only for the `Bram` last-writer-wins rule (`Bram.v:46`) and "No separate writer seam" (`ReductionResultProcessor.v:37`) — no "reader" counterpart anywhere. Latency phrasing is uniform: `step` "advances … by one cycle", bounds as "within `[cycle_bound …]` cycles" (only `Mem` calls `cycle_bound` a "latency bound"; the others say "uniform bound"). Orientation is uniform: "in input order", "no orientation" (`ActivePairsLoader.v:19,28`; `Reducer.v:129,138`; `ReductionResultProcessor.v:77`). "Coq" vs "Rocq" slips remain in `LtlTacSelfTest.v:14`, `CtlTacSelfTest.v:23`, `Tactics.v:175,177` (cf. `CtlStarTacSelfTest.v:27`, `Rocq`).

13. **info (verified via `rocq_query`)** — Cross-refs spot-checked and resolving: `Bram` header theorems `storage_single_port`/`storage_dual_port`/`domain_crossing`/`preservation`/`conflict_resolution` (`Check`); `Rtl` `sig_gated`/`actor_at`/`mealy_at`/`moore_at`/`fsm_at` (`Check`); `Ltl` `LeadsTo`/`BAlways`/`BEven`/`BUntil` (`Check`); `ChannelSig` `transfer_cycles` (`Check`), `ChannelSig`/`MakeChannelSig`/`ChannelBody`/`ChannelWidth` (`About`/`Print`); `Mem.MemCfg` (`About`/`Print`), `ComputeUnitSig`/`cu_status`, `Core.MakeCore`, `LoaderSig`, `MakeInfraGet`, `MakeComputeUnit` (`About`). Note: `Check` on module-type names fails spuriously in file mode even for present names (`MemCfg`); `About`/`Print` is the reliable probe. Law-count claims also verified by grep: `Allocator` six, `Mem` six, `ActivePairsStorage` eight, `Reducer` six + `progress` + `corr_reduce`; `Ctl` "all six dualities" = 6 lemmas at `Ctl.v:136-189`.

## Coverage table

Every file: header read in a ≤45-line window (imports + first sections checked where a claim needed it); decision-code, provenance, Layering, phrasing, and cross-ref greps run repo-wide over `src/Arch/*.v`.

| File | How inspected |
|---|---|
| ActivePairsLoader.v | Header 1-124 (no Layering); `corr_prepare_joint`/`joint_step`/`feed_traj` verified by grep + `About LoaderSig` |
| ActivePairsStorage.v | Header 1-144; P1/F, eight-law count verified |
| Agent.v | Header 1-45 |
| AgentSizeSig.v | Header 1-35; "no concrete instance" verified by src-wide grep |
| Allocator.v | Header 1-124; Layering import omission; six-law count |
| Bram.v | Header 1-90; all 5 header theorems `Check`ed via rocq_query; (a)-(h) decisions |
| CUAlloc.v | No header (script + first 40 lines via pattern); comment-density count |
| CUApply.v | No header; comment-density count |
| CUFree1.v | No header; 1-40 read; 2 comments total |
| CUFree2.v | No header; comment-density count |
| CUGet.v | No header; 1-30 read |
| CUGlobal.v | Header 1-40; nine-link count checked |
| CUHelpers.v | No header; comment-density; H2 false alarm resolved |
| CUIdle.v | No header; 1-30 read |
| CUPrepare.v | No header; comment-density count |
| CUReduce.v | No header; comment-density count |
| CUSave.v | No header; 1-40 read; zero comments in file |
| ChannelSig.v | Header 1-40; `About`/`Check` for ChannelSig/MakeChannelSig/ChannelWidth/transfer_cycles |
| ClockDomain.v | Header 1-30 (no Layering heading) |
| ComputeUnit.v | Header 1-99; `About ComputeUnitSig`/`cu_status` |
| ComputeUnitContext.v | Header 1-45 (full file) |
| ComputeUnitImpl.v | Header 1-55; table verified against lines 100, 224-246 |
| ComputeUnitProto.v | Header 1-40; wiring-map section location verified |
| Core.v | Header 1-40; wiring-map / S29a checked; `About MakeCore` |
| Ctl.v | Header 1-60; six-dualities count verified |
| CtlStar.v | Header 1-70 |
| CtlStarTac.v | Header 1-84; D2/D3/D7 definitions |
| CtlStarTacSelfTest.v | Header 1-30 |
| CtlTac.v | Header 1-79; D2/D3/D7 definitions |
| CtlTacSelfTest.v | Header 1-30 |
| Infra.v | Header 1-40; S29b/S29c, C8 claims; re-export spot checks |
| InfraAlloc.v | Header 1-45 |
| InfraBridge.v | Header 1-60; inv_preservation(_sig) verified by grep |
| InfraCore.v | Header 1-35; empty "Generic iteration helpers" banner 263-267 |
| InfraEntry.v | Header 1-50; H2-H11 banners |
| InfraFree.v | Header 1-25 |
| InfraGet.v | Header 1-25; S5a banner |
| InfraProgress.v | Header 1-65; G5 comments |
| InfraSave.v | Header 1-45 |
| InfraStayProg.v | Header 1-65; dead InfraGet import verified |
| InfraStepPres.v | Header 1-45; step_get_eval home verified |
| Ltl.v | Header 1-74; `Check` LeadsTo/BAlways/BEven/BUntil |
| LtlTac.v | Header 1-79; D4/D9 duplicate title |
| LtlTacSelfTest.v | Header 1-20 |
| MakeComputeUnit.v | Header 1-99; nine-vs-12 count, S5d banners, functor binders |
| Mem.v | Header 1-124; Layering omission; six-law count; `About MemCfg` |
| MemContents.v | Header 1-15 (full file) |
| Protocol.v | Header 1-74; Layering / DECIDE-L5 |
| Reducer.v | Header 1-134; six-law count; P10 glosses |
| ReductionResultProcessor.v | Header 1-95; Moore classification vs Rtl definition |
| RhsShape.v | Header 1-80 |
| Rtl.v | Header 1-45; `Check` FSM primitives; A1-A8 definitions; Mealy/Moore records |
| Tactics.v | Header 1-70 (style outlier) |
| TacticsSelfTest.v | Header 1-15 (style outlier) |
| Util.v | Header 1-40 |

## Summary

**Counts: 1 blocking, 8 minor, 4 info** (findings 1-13; #5 is a verified no-action info, #13 a verified cross-ref info).

Headline: the 45 headered files are largely consistent (What/Why + Layering template, Infra* Why/Cross-concern/No-duplication template, uniform Mealy/Moore, latency, orientation, and Mem/Memory naming), but 10 CU* per-phase files have no header at all (CUSave has no comments), decision codes A*/P*/D*/F*/H*/G*/R* are gloss-only with their canonical definitions outside the .v tree, and several headers carry stale S29*/S5* provenance, under-stated import lists, or wrong counts (C8 / nine-vs-12).
