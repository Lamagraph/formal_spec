# Arch Design Consistency Review — Agent A

Branch: dev (HEAD 086f1de). Note: `git status` was not clean in this session (pre-existing `M src/LambdaCalculus/Lambda_to_IN.md` + untracked `tasks/`/`ScratchSimple.v`); no `src/Arch/` file was modified by this review.
Scope: src/Arch/*.v (55 files, 43120 lines)
Lens: DESIGN consistency
Status: COMPLETE

Pre-flight (given): `dune build @doc` is warning-clean on a forced rebuild.

## Findings

### Cluster 1 — Import DAG / layering

**Verified clean (no finding):**
- Acyclic: DFS over all `Require Import` edges in `src/Arch/*.v` (parsed programmatically) yields 0 cycles, 0 self-imports. No `INet`/`Basics` file imports `Arch` (grep `^(Require|Import).*Arch` in `src/INet/*.v`, `src/*.v`: empty).
- `Ctl*` frozen: only `CtlStar→Ctl`, `CtlTac→Ctl`, `CtlStarTac→CtlStar,Ctl`, and the two `*SelfTest`s import Ctl-family modules (see Cluster 4).

**1. [minor] `ComputeUnitImpl` is an orphan leaf — no importer in the tree**
- Evidence: `grep -rn ComputeUnitImpl src --include='*.v'` shows importers only inside `ComputeUnitImpl.v` itself / mentions in `ComputeUnit.v`+`MakeComputeUnit.v` comments; the programmatic DAG lists `ComputeUnitImpl importers: []`. Its header (`ComputeUnitImpl.v:45-52`) claims "Acceptance test. Instantiating this functor is the acceptance test" but nothing instantiates `MakeComputeUnitImpl`, so the `ComputeUnitSig` packaging proof is never exercised / type-checked against a caller.
- Suggested fix: either instantiate it somewhere (e.g. a `ComputeUnitImpl` self-test / the top-level composition consumer, if one exists) or record explicitly that it is a compile-only acceptance test (a green build *does* type-check the functor declaration `: ComputeUnitSig ...` at `ComputeUnitImpl.v:96-98`, so the claim is partly true). Clarify header to say "declaration type-checks", not "instantiation".

**2. [minor] `CUGlobal` import set is inconsistent with sibling `CU*` files**
- Evidence: `CUGlobal.v:56-62` imports `CUGet, CUIdle, CUPrepare, CUAlloc, CUReduce, CUApply, CUFree2` but not `CUSave` or `CUFree1` (it does not reference them — `grep CUFree1|CUSave CUGlobal.v` hits only `CtlFree1`/`CtlSave` phase names). It also omits `ChannelSig` yet uses `ChannelSig.CheckReady` (`CUGlobal.v:646,910,914,950`), compiling only via transitive loading through `Infra`/`Core`/`ComputeUnitProto` (see Finding 8). Sibling `CUIdle.v`/`CUPrepare.v` omit `ChannelSig` but do not reference it. Conversely `MakeComputeUnit.v:69-80` imports all ten `CU*` functors uniformly.
- Suggested fix: add `Require Import ChannelSig.` to `CUGlobal.v` (see Finding 8). Do not drop the other `CU*`/`Infra*` preamble imports wholesale: most are needed for the functor binder types (`ClockCfg`, `AllocatorSig`, …) or tactics (`wc_close` from `Tactics`), not for bare module-name use.

**3. [info] Layering is "all `CU*`/`Infra*` sit on `Core`+`Infra`" rather than foundations→parts→composition in import order — but it is acyclic and documented**
- Evidence: every `CU*` and every `Infra*` file imports the full part-Sig preamble (`Allocator, ActivePairsStorage, ActivePairsLoader, Reducer, … ComputeUnitProto, Core, Infra`); `Infra.v:64-73` imports all nine `Infra*`; `CU*` import `Infra` but no `Infra*` imports any `CU*`; `MakeComputeUnit` imports `Infra`+all `CU*`; `ComputeUnitImpl` imports only `MakeComputeUnit`. This is a strict tiering (parts → `Core` → `Infra*` → `Infra` → `CU*` → `MakeComputeUnit` → `ComputeUnitImpl`) with no upward edge.
- Suggested fix: none. Recorded so a future reviewer does not mistake the wide preamble imports for a layer violation. The wide preambles are a uniform template supplying the functor binder types (`ClockCfg`, `*Sig` types) and tactics; they are not evidence of an upward dependency.

### Cluster 2 — Sig / functor conventions, pinned laws

**Verified clean (no finding):**
- One clocked memory signature: `Mem.MemorySig (clk : ClockCfg) (cfg : MemCfg)` at `Mem.v:184`; `MemCfg` has exactly one field, `Parameter D : Type` (`Mem.v:152-156`), and `Mem.v:139-144` explicitly documents latency-as-law. `read_cap`/`write_cap` are `Parameter`s inside `MemorySig` (`Mem.v:258,263`), not in `MemCfg`.
- `ComputeUnitSig` single-sourced in `ComputeUnit.v:148-291`: `unit_progress` (`:254-257`), `one_step_soundness` (`:272-280`), `rep_inv` (`:221`), `well_configured` (`:234`), `global_cycle_bound` (`:209`) are `Parameter`s there only. `MakeComputeUnit` re-exports them as `Definition`s aliasing `Inf.Core.*` (`MakeComputeUnit.v:146-153`) and proves internal-form `Lemma unit_progress` (`:588`) / `one_step_soundness` (`:648`); `ComputeUnitImpl.MakeComputeUnitImpl : ComputeUnitSig …` (`ComputeUnitImpl.v:96-98`) discharges them. No second `ComputeUnitSig` declaration.
- `Core` single-source: `rep_inv_phase` (`Core.v:780`), `rep_inv := rep_inv_phase` (`:982`), `global_cycle_bound` (`:243`), `well_configured` (`:450`), `completed_reduction` (`:176`) are defined once in `CoreDefs` (`:92-1041`); `CoreSig` (`:1065`) and `MakeCore` (`:1318`) both `Include CoreDefs`, so sub-functors cannot diverge.
- Part Sigs are clock-pinned and port-driven: `AllocatorSig clk cfg` (`Allocator.v:209`, `step : t -> option nat -> option (nat*nat) -> t` at `:359`), `ActivePairsStorageSig clk …` (`:217`, `step … -> option unit -> option (nat*nat) -> t` at `ActivePairsStorage.v:367`), `LoaderSig clk …` (`ActivePairsLoader.v:139`, `step state -> option D -> state` at `:217`), `RhsShapeSig clk ctx` (`RhsShape.v:82`, `step … -> option (ctx.A*ctx.A) -> state` at `:95`), `ReductionResultProcessorSig clk …` (`:203`, `step state -> bool -> state` at `:391`), `ChannelSig (clk) (p) …` (`ChannelSig.v:332`).

**4. [minor] `ReducerSig.step` is not port-driven — input is baked into `init`**
- Evidence: `Reducer.v:412-418`: "`init pa1 pa2 bases` … The pair and the bases are **baked into** the state, so `step` needs no per-cycle input." `Parameter step : state -> state.` Contrast `AllocatorSig`/`LoaderSig`/`RhsShapeSig` which take a per-cycle port input. Documented, and `sig_state` (`Reducer.v:483-484`) wraps it as `fun st _ => step st` over a constant input, so it is an intentional A1/A2 exception, not an oversight.
- Suggested fix: none required. If the "port-driven" convention is to be enforced strictly, record this exception in the `ReducerSig` header's design note (it already explains the baking) — it is already there; no change needed. Flagged only so the convention audit is honest: 5 of 6 part Sigs are port-driven, Reducer is seeded-state.

**5. [minor] `AllocatorSig` mixes a pure time-free core (`alloc`/`free`, `Allocator.v:236,241`) with the clocked machine (`step`, `:359`) in one signature**
- Evidence: header at `Allocator.v:201-204` explicitly justifies keeping the pure core (A1) plus the machine (A2) in one Sig, with the machine reusing the same state `t`. `ActivePairsStorageSig` does the same (`get_pair`/`save_pair` pure ops above the `step` at `:367`).
- Suggested fix: none — documented and consistent between the two Sigs that do it. Noted because the prompt's "part Sigs port-driven" expectation is only half the story; the pure+machine hybrid is the deliberate pattern for stateful parts.

**6. [info] `MakeComputeUnit` is thin only in its alias layer; the file is 686 lines with per-phase `Definition` re-exports**
- Evidence: `MakeComputeUnit.v:129-153` instantiates `Infra.MakeInfra` + ten `CU*` sub-functors and aliases core names; lines `172-201` re-export nine `unit_progress_Ctl*` lemmas as `Definition`s; the final `unit_progress` assembly is at `:588-634` (dispatch) and `one_step_soundness` at `:648-674`. Header (`:35-38`) claims "this file is the thin composition over them".
- Suggested fix: none. The assembly proofs themselves are short dispatchers over the `CU*` lemmas; the bulk is re-export aliases. The "thin" claim holds for the proof content; the file length is aliasing, not logic.

### Cluster 3 — Latency caps

| Util.v | G + R (head :1-50) |

Counts: **blocking 0, minor 7 (Findings 1, 2, 4, 5, 7, 8, 9), info 7 (Findings 3, 6, 10, 11, 12, 13, 14)**. No cycle, upward import, INet→Arch edge, CTL production import, fixed-latency, or pure-`MemorySig` material was found. The main real design debt is the uninstantiated abstract layer (no concrete `MemorySig`/`AllocatorSig`/… instance; `MakeProtocol`/`phase` dead alongside `ChannelResponder`/`ChannelPhase`) and the `CU*` preamble/header inconsistency.

**Verified clean (no finding):**
- `MemCfg` = only `Parameter D : Type` (`Mem.v:152-156`). `read_cap`/`write_cap` are `Parameter`s inside `MemorySig` (`Mem.v:258,263`), bounded by `cycle_bound_read_le`/`cycle_bound_write_le` (`:276-277`, `:269-270`) for read-only/write-only shapes, and consumed by `Core.global_cycle_bound` (`Core.v:246,250`), `CUGlobal.gcb_Loader`/`gcb_Processor` (`CUGlobal.v:168,172`), and the per-phase proofs (`CUGet.v:511`, `CUApply.v:109`, …).
- No fixed-latency or pure-`MemorySig` material remains: `grep -rniE 'fixed.?latency|read_latency|write_latency|Parameter latency|Definition latency'` is empty; the only `MemorySig` is the clocked `Mem.MemorySig (clk) (cfg)` (`Mem.v:184`); `Bram`'s documented 1-cycle read latency (`Bram.v:42-44`) is a property of the concrete standalone model, proved via `reg_init` (A9), not a configuration constant of `MemorySig`.
- The other Sigs use a uniform `init_cycle_bound` + `cycle_bound_init` + `cycle_bound_step_mono` + `reachable` cap pattern (`Allocator.v:395,400,386,408`; `ActivePairsStorage.v:399,406,390,416`; `Reducer.v:456,458`; `Loader`/`Processor`/`RhsShape` seeded-init variants). `Mem`'s per-port `read_cap`/`write_cap` instead of a single `init_cycle_bound` is documented (`Mem.v:265-277`): caps exactly the shapes folded by `read_bound`/`write_bound`.
- `CUGlobal.gcb_*` (`CUGlobal.v:167-173`) are summands of `Core.global_cycle_bound`, not a second bound: the assembly closes the equality by `unfold … global_cycle_bound, gcb_*` + `lia` (`CUGlobal.v:1171-1172,1226`).

**7. [minor] Dead duplicate protocol layer: `Protocol.MakeProtocol` is never instantiated, and `ChannelResponder` / `ChannelPhase` duplicate `ResponderSig` / `phase`**
- Evidence: `Protocol.v:253` `Module MakeProtocol (p) (Req) (Resp)` proves `pprogress` (`:345`) / `pcorrect` (`:494`), but `grep -rn MakeProtocol src --include='*.v'` finds only its definition and comments (`ChannelSig.v:14-16` explicitly: "`[MakeProtocol]` is never instantiated"; `ComputeUnitProto.v:59,997,…` "they do not come from `[MakeProtocol]`"). `ChannelSig.v:133` `Module Type ChannelResponder` re-declares the same five fields as `Protocol.ResponderSig` (`Protocol.v:114-144`: `t`, `step`, `out`, `in_flight`, `cycle_bound`, `progress`) minus `resp_valid`/`correct`, with a documented rationale (`ChannelSig.v:126-132`: concrete responders carry a snapshot-aware `resp_valid`, so they do not inhabit `ResponderSig`). `Protocol.v:269` `Inductive phase := CheckReady | Request | Wait | Done` is constructor-identical to `ChannelSig.v:51` `Inductive ChannelPhase := CheckReady | Request | Wait | Done`, whose header claims to be "the **single** phase type of every channel".
- Suggested fix: either delete `MakeProtocol` + `ResponderSig` + `phase` (and keep `RequesterSig`, which `ChannelSig` reuses), or record in `Protocol.v` that `MakeProtocol` is a reference construction retained for the `pprogress`/`pcorrect` proofs only. Do not leave both responder Sigs as if both were live interfaces.

**10. [info] No concrete instance of any part Sig exists; `Bram` is an orphan standalone model**
- Evidence: `grep -rnE 'Module [A-Za-z_]+ : (MemorySig|AllocatorSig|LoaderSig|ReducerSig|ComputeUnitSig|…)' src` finds only the `MakeComputeUnitImpl : ComputeUnitSig …` functor declaration (`ComputeUnitImpl.v:96-98`) — no `Module X : MemorySig/AllocatorSig/…` instance anywhere. `Mem.v:180-183,256-257` records this as debt ("No instance exists yet, so satisfiability is unestablished"). `Bram.v` (1449 lines, `rocq_toc`-verified storage/domain-crossing theorems) has zero importers (`grep -rn 'Require.*Bram'` outside `Bram.v`: empty), although `docs/design.md:86` lists it in the tree and its header calls it a standalone core.
- Suggested fix: none for this review — the abstract/functorial design is intentional and the debt is recorded in `Mem.v`. Tracked here so the "one clocked `MemorySig`" claim is not misread as "a memory implementation exists". If `Bram` is meant to become the `MemorySig` instance, that wiring is missing.

### Cluster 4 — CTL / CTL* frozen

**Verified clean (no finding):**
- Production importers of the CTL family: none. The only `Require … Ctl*` edges are inside the family: `CtlStar→Ctl`, `CtlTac→Ctl`, `CtlStarTac→CtlStar,Ctl`, `CtlStarTacSelfTest→CtlStar,Ctl,CtlStarTac`, `CtlTacSelfTest→Ctl,CtlTac` (programmatic DAG scan). `grep -rn 'Ctl\.' src/Arch/*.v` outside `Ctl*.v` is empty; the one textual hit, `InfraStayProg.v:159` `[Ctl*] branches`, is controller phases (`CtlIdle` etc.), not the `Ctl` module. `CtlStar` uses `Ltl.Next/Until/BUntil` (`CtlStar.v:69-70`) without modifying `Ctl`/`Ltl`, per its header. `Ltl`/`LtlTac` are used broadly by production files (15 importers), as expected — only CTL/CTL* are frozen.

### Cluster 5 — Design principles (P1–P6, A1–A13) and one-source-of-truth

**Verified clean (no blocking finding):**
- A4/A5: `ClockDomain` is a record with a strictly-monotone embedding `cd_ticks` (`ClockDomain.v:56-60`, `cd_ticks_inj` at `:103`); `ClockCfg` (`:81-86`) is a module type so Sigs can be clock-parameterized (`AllocatorSig clk`, `MemorySig clk`, `ChannelSig clk`, …). All production Sigs take `clk` (unused-in-body = "pinning", documented e.g. `Allocator.v:195-200`, `Mem.v:175-177`). A6 machinery (`Rtl.Actor`, `sig_gated`, `ClockDomain.cd_uniform`) exists only in `Rtl`/`ClockDomain`/`Bram` — grep finds no use outside those three files; the production path is single-`clk` by construction, so there is no CDC crossing to isolate.
- A1–A3: `Rtl.unfold` (`Rtl.v:141`) is the single sequential lifting; each Sig's `sig_state` is a named `unfold` instance (`Reducer.v:483-484`, `Mem.v:369`, …); `Core.cu_sig` is `Ltl.trace_of_step` over `step` (`Core.v:586`); `step` everywhere is one-cycle (e.g. `ComputeUnitSig.step : t -> t`, `ComputeUnit.v:181`).
- A12/A13: `MemorySig` states read-at-complete/read-old, write-locality, `ryw` and in-flight laws (`Mem.v:287-448`); `Protocol.MakeProtocol` proves `pprogress`/`pcorrect` from role contracts (`Protocol.v:345,494`).
- One-source-of-truth for the pinned core: `rep_inv`/`well_configured`/`global_cycle_bound` are defined once in `CoreDefs` and `Include`d by both `CoreSig` and `MakeCore` (`Core.v:92,1081,1338`); every `Infra*`/`CU*`/`MakeComputeUnit` occurrence is a `Definition … := Core.…` / `exact (IA.…)` alias (checked e.g. `Infra.v:166-206`, `InfraBridge.v:137-152`, `MakeComputeUnit.v:146-153`), not an independent proof. `Infra.v` is delegation, not re-proof: 61 `Proof.` blocks are `exact (I*.…)`, with one original proof (`alloc_loop_bound_decreasing`, `Infra.v:487-508`).
- P1/P6: `MakeInfra` instantiates the ten `Infra*` sub-functors once (`Infra.v:98-134`) and `MakeComputeUnit` instantiates `MakeInfra` + ten `CU*` functors once (`MakeComputeUnit.v:129-140`); `InfraSig` (`Infra.v:878-896`) exists precisely to avoid re-instantiating `MakeInfra` per phase.

**8. [minor] `CUGlobal` uses `ChannelSig.CheckReady` without importing `ChannelSig`** — see Finding 2 evidence (`CUGlobal.v:646,910,914,950` vs import list `CUGlobal.v:28-64`). Suggested fix: add `Require Import ChannelSig.` to `CUGlobal.v`.

**9. [minor] Ten `CU*` files have no module header; the other 45 files do**
- Evidence: first line is `Require Import …` (no `( **`) in `CUAlloc.v`, `CUApply.v`, `CUFree1.v`, `CUFree2.v`, `CUGet.v`, `CUHelpers.v`, `CUIdle.v`, `CUPrepare.v`, `CUReduce.v`, `CUSave.v`. `CUGlobal.v` and every `Infra*.v` have a `( ** … * )` header stating purpose/layering, as do all foundation/part files.
- Suggested fix: add a short header to each (one concern, functor name `Make<Phase>`, takes `Inf : InfraSig`, proves `unit_progress_Ctl<Phase>` / helpers). Low cost, restores the "code is the specification, self-contained" convention.

**11. [info] `cu_status` terminal constructors are never produced**
- Evidence: `ComputeUnit.v:93` declares five constructors (`CuIdle | CuReducing | CuSucceeded | CuOom | CuNoRule`), but `Core.status` (`Core.v:151-156`) returns only `CuIdle` (for `CtlIdle`) or `CuReducing` (otherwise). The `Core.v:151-152` comment documents this ("the terminal statuses … are not yet produced — the concrete status refinement …"). `ComputeUnitImpl.v:39-43` relies only on the `CuIdle` iff `CtlIdle` half.
- Suggested fix: none blocking; the debt is recorded. If `status` is ever claimed terminal in a header, fix the header first.

**12. [info] `Infra.v` header misdescribes the re-export form**
- Evidence: `Infra.v:35-36` says moved lemmas "are re-exported one-per-lemma as `Definition <name> := <sub-functor>.<name>.`", but the file actually restates them as `Lemma … Proof. exact (IA.…). Qed.` (e.g. `Infra.v:166-171`).
- Suggested fix: correct the header sentence to "restated as `Lemma … Proof. exact (I*. …). Qed.`".

**13. [info] `ComputeUnitProto.v:43` is a bare, unused `Require`**
- Evidence: `Require LamaGraph.Arch.Ltl.` (no `Import`) — the only bare `Require` of a project module in `src/Arch/`. `grep -n 'Ltl\.' src/Arch/ComputeUnitProto.v` finds no use and no `Ltl` notation use; the file already `Require Import`s `Rtl`/`ChannelSig` (which import `Ltl`).
- Suggested fix: drop the line, or change to `Require Import` if a notation was intended.

**14. [info] P5 / catch-all size smells (documented, not blocking)**
- Evidence: `CUHelpers.v` (1288 lines) is a `MakeHelpers` functor mixing phase-rank, iteration-stickiness, free-trajectory and `pstep` lemmas with no header (see Finding 9); `InfraBridge.v` (6540 lines) bundles three concerns (C6 endpoints, C5 step-evaluation, C7 invariant); `ComputeUnitProto.v` (2896 lines) bundles role adapters + four protocol instantiations + `MakeController`. Each header enumerates its sub-concerns and the decomposition into `Infra*`/`CU*` files is the stated mitigation.
- Suggested fix: none now; if `CUHelpers` grows further, split by concern following the `CU*` pattern. `Util.v` (1077 lines) is explicitly a generic-facts home with a consolidation policy (`Util.v:14-33`), so it is not a catch-all in the P5 sense.

## Coverage

All 55 files were scanned at grep level (import DAG via a Python parser over all `Require` lines; top-level `Module Type`/`Definition`/`Lemma` name inventories; targeted greps for `read_cap`/`write_cap`, `MemorySig`, `Ctl*`, `Axiom`, `Admitted`, `MakeProtocol`, `ChannelPhase`, `sig_gated`, `Admitted`). Read windows (~40 lines) were taken for the files marked R; `rocq_toc` was run for the files marked T (absolute path, workspace set). `InfraBridge.v` was inspected by grep + head windows only, never read whole.

| File | Method |
|---|---|
| ActivePairsLoader.v | G + R (Sig/machine at :139-279) |
| ActivePairsStorage.v | G + R (Sig/machine at :217-419) |
| Agent.v | G + header grep |
| AgentSizeSig.v | G + R (full Sig :35-75) |
| Allocator.v | G + R (:180-419, pure core + machine) |
| Bram.v | G + R (head :1-120) + T |
| CUAlloc.v | G (imports, `MakeAlloc`, no-header check) |
| CUApply.v | G |
| CUFree1.v | G |
| CUFree2.v | G |
| CUGet.v | G + R (import order only) |
| CUGlobal.v | G + R (:155-244, gcb_* :167-173) |
| CUHelpers.v | G (no-header, functor) |
| CUIdle.v | G |
| CUPrepare.v | G |
| CUReduce.v | G |
| CUSave.v | G |
| ChannelSig.v | G + R (:1-95, :126-190, :330-360) |
| ClockDomain.v | G + R (:50-95) |
| ComputeUnit.v | G + R (:52-291, full Sig) + T |
| ComputeUnitContext.v | G + R (full, 45 lines) |
| ComputeUnitImpl.v | G + R (:1-120) + T |
| ComputeUnitProto.v | G + R (head :1-60) |
| Core.v | G + R (:92-260, :584-586, :780-982 greps) |
| Ctl.v | G + R (head :1-60) |
| CtlStar.v | G + R (head :1-70) |
| CtlStarTac.v | G |
| CtlStarTacSelfTest.v | G |
| CtlTac.v | G |
| CtlTacSelfTest.v | G |
| Infra.v | G + R (:1-160, :166-215, :487-530, :865-896) |
| InfraAlloc.v | G + R (alias/delegation spot-check :115-275) |
| InfraBridge.v | G + R (head :1-60, :130-175, :265-330 spot-checks only) |
| InfraCore.v | G |
| InfraEntry.v | G |
| InfraFree.v | G |
| InfraGet.v | G |
| InfraProgress.v | G |
| InfraSave.v | G |
| InfraStayProg.v | G |
| InfraStepPres.v | G |
| Ltl.v | G + R (:60-120) |
| LtlTac.v | G |
| LtlTacSelfTest.v | G |
| MakeComputeUnit.v | G + R (:1-170) |
| Mem.v | G + R (:125-304) + T |
| MemContents.v | G + R (full, 34 lines) |
| Protocol.v | G + R (:1-179, :245-275) |
| Reducer.v | G + R (:400-489) |
| ReductionResultProcessor.v | G + R (:425-470 joint_step) |
| RhsShape.v | G (Sig header :82-95, :229-231) |
| Rtl.v | G (unfold/sig_gated inventory) |
| Tactics.v | G (Tactic Notation inventory) |
| TacticsSelfTest.v | G |
