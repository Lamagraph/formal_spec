# Audit: `refactor-notes/` (README + 00–16) vs live `src/Arch/` — issue #106, S0

**Method.** Read all 17 note files in full. Checked every distinct decision/proposal
(grouped by decision, not per sentence) against the live tree with `grep -n`
(`src/Arch/*.v`, `src/INet/*.v`, `src/` layout). `rocq_health`: OK, Rocq 9.3.0.
No files edited except this report; no build run (read-only audit).

**README status line is stale, as instructed.** README claims `dev` at `f6f7b59`
with Phase 0 (#44) complete and the next task the explicit per-cycle machine.
Live HEAD is `7fc57a8` (`106-plan`); the modular part signatures (#45–#57), the
composition (#57/#65), `ChannelSig`/`ComputeUnitContext` (#92), and the loader
orientation removal (#100) have all landed since. Every verdict below is judged
by current code, not by README claims. Line numbers are as grepped at HEAD.

**Verdict definitions.** `applied` = exists in current code (file/definition named).
`superseded` = replaced by a named later decision/code. `stale` = the state
described no longer exists (intent, where any, is discharged elsewhere — noted).
`unapplied-but-intended` = explicitly deferred / left for scheduling in the note
or in a current header, nothing superseded it (evidence quoted).

| # | Decision (source file) | Verdict | Evidence |
|---|---|---|---|
| 1 | Two-layer gap: per-cycle primitives dead, `reduce_step` big-step over logical `Memory` (00-context, GI-1, 01 §4) | stale | No `src/Arch/Datapath.v` (only `Datapath.v.disabled`); `grep step_cycles src/Arch/*.v` empty; `Schedule.v` deleted. Intent discharged by `ComputeUnitSig`/`MakeComputeUnit` (rows 77, 168). |
| 2 | `Rtl` primitives inventory: `sig`/`unfold`/`reg_init`/`Mealy`/`Moore`/`Actor` as substrate (00-context) | applied | `src/Arch/Rtl.v` present and used: `Bram.v:322` `reg_init` in `read_data`, `Bram.v:1029` in `read_data_at`. |
| 3 | #28: extract generic helpers to `src/Arch/Util.v` (Stdlib-only bottom), delete Stdlib dupes (GI-2, 03 F-1, 05 S0.1) | applied | `src/Arch/Util.v` exists (e.g. `iter` lemmas at 479–516); commit `23d0a9f refactor(44-S0.1)`. |
| 4 | #30: asymmetric port fields, main `1+n` / aux `1+n+l+p`, `pack/unpack_pf_main/aux` (GI-3, 03 F-2, 05 S0.3) | applied | `Agent.v:83,88` `ep_b_main`/`ep_b_aux`; `Agent.v:135,148,161,170` main/aux pack/unpack; `Memory.v:876` `agent_bits := k + ep_b_main P + r * ep_b_aux P`; `Memory.v:924-925` per-index decode. |
| 5 | Target layout `Schedule`/`Datapath`/`Control` monolith (00-context, 04 §8) | superseded | Replaced by modular part Sigs + `ComputeUnitProto.v:2099` `ctl_phase` controller and `CU*`/`Infra*` modules; `Schedule.v` deleted, `Datapath.v` disabled. |
| 6 | Open questions: memory granularity; deterministic vs fair scheduling (00-context, GI-7) | superseded | Granularity resolved by word-level `Mem.MemorySig` (`Mem.v:187`, generic `D`); scheduling is the fixed controller FSM (`ComputeUnitProto.v:2099`), not a fairness condition. |
| 7 | `Schedule.v` scalar orphan → remove (01 §1, GI-8a, 03 D-4, 05 S0.2) | applied | `ls src/Arch/Schedule.v` fails; removal commit `aa21a48 refactor(44-S0.2)`. |
| 8 | `Bram.read_data_at` missing latency register (A9 inconsistency, 01 §3 B1, GI-8r, 03 C-4, 05 S0.4) | applied | `Bram.v:1024-1029`: `read_data_at` is `reg_init (sample 0) sample` ("latency = explicit register, A9"). |
| 9 | `conflict_resolution` lemma characterizing `apply_ops` priority (01 §3 B2, GI-8s, 03 C-5, 05 S0.5) | applied | `Bram.v:214 Lemma conflict_resolution`. |
| 10 | `read_data` cycle-0 reset quirk `m0 0` → uniform sample (GI-4, 01 §3 B8, 03 C-3, 05 S0.4, DECIDE-11) | applied | `Bram.v:322-327`: `read_data := reg_init (sample 0) sample` ("reset = uniform sample at cycle 0 (DECIDE-11)"). |
| 11 | `Datapath.v` "multi-cycle step state machine" misnomer (P3, GI-6, 01 §4 D1, 03 G-6) | stale | `Datapath.v` no longer in the live tree (`Datapath.v.disabled` only); per-cycle state now exists in the compute unit (`ComputeUnitImpl.v:94 step`). |
| 12 | `Memory.v` symmetric port encoding (01 §5 state description) | stale | Encoding is now asymmetric (row 4). |
| 13 | Dead public API / low-value lemmas: `valid_payload`, `pf_*_off`, `valid_ap_cell`, `ref_type`, `chan_dir_cases`, `tx_start`… (GI-8b/c, 03 G-1, 05 S0.2) | applied | `grep` finds none of `valid_payload\|valid_ap_cell\|valid_type_entry\|pf_flag_off\|chan_dir_cases\|transfer_cycles_sane\|tx_start` in `Memory.v`/`Channel.v`; removal commit `aa21a48`. |
| 14 | `Bram` duplication: `storage_domain` corollary, `storage_tdp` alias, `no_write_stability_global` clone (GI-8p, 03 G-5) | unapplied-but-intended | Still present: `Bram.v:861 Theorem storage_tdp`, `Bram.v:1283 Theorem storage_domain`. 03 G-5: "consolidate where the modules are touched. Low priority". |
| 15 | Channel TX conformance carries unused `ch_width>0` / `v<2^size` (GI-8g, 03 G-3) | unapplied-but-intended | `Channel.v:1150-1152 Lemma tx_fsm_conformance … : ch_width ch > 0 -> v < 2 ^ size -> …` still carries both. 03 G-3: "drop … as the modules are touched. Low priority". |
| 16 | `ch_dir` inert (prose-only half-duplex) → model arbitration or drop field (GI-8e, 03 G-2, 05 S1.2) | unapplied-but-intended | `grep ch_dir src/Arch/*.v` hits only `Channel.v:114-122` (declaration + record field); no logic references it and the field was not dropped. S1.2 ("decide the channel's duplex mode") never landed in code. |
| 17 | GI-9: split `rd_write_result` reduction/allocation coupling via `SpliceDesc` membrane (02, 06 §1, 04 §1) | applied | Split landed as `ReducerSig` (`Reducer.v:259`), `AllocatorSig` (`Allocator.v:207`), `ReductionResultProcessorSig` (`ReductionResultProcessor.v:199`); delta = `ReductionResult` (`Reducer.v:193-195`). Shape refined by P10 (row 72). |
| 18 | DECIDE-7 two-case type recovery: aux-field scan, else ap-partner/`ap_hint`, else main-port `pf_type` (GI-3, 03 F-2) | applied | `Memory.v:4202-4206 agent_type`: `agent_type_search P (in_aux_port_fields M) a`, fallback `type_table_lookup`; residual case documented at `Memory.v:4196-4201` (main-port `pf_type` / `ap_hint`); `agent_type_equiv` (M1) referenced at `Memory.v:4210+`. |
| 19 | GI-5: status physical encoding deferred to B4; status must be a register (02, 03 DECIDE-10) | superseded | Replaced by abstract `cu_status` window: `ComputeUnit.v:93 Inductive cu_status`, derived from controller phase `Core.v:150-155`. No physical encoding into `status_words` words exists; legacy logical `status` remains at `Control.v:421`. |
| 20 | A-1/A-2: controller + memory-unit + BRAM + channel bus decomposition (03 Theme A) | superseded | Monolithic controller/memory-unit superseded by 06 modular decomposition, realised as part Sigs + peer-to-peer `Protocol`/`ChannelSig` (rows 28, 160). No `Scheduler.v`/`MemModule.v`. |
| 21 | A-3/DECIDE-2: request/response protocol = opcode + address [+ data], multi-word sequence, OOM error opcode (03, 04) | superseded | Replaced by generic role protocol: `Protocol.v:113 ResponderSig`, `Protocol.v:194 RequesterSig`, `Protocol.v:252 MakeProtocol` over abstract `R`/`S` (`ProtocolParams`); no opcode/address framing. OOM handled per-phase (`ComputeUnitProto.v:811 AOom`). |
| 22 | A-4: machine autonomous, only step-enable/reset external (03) | applied | Composite transition is input-free: `ComputeUnitImpl.v:94 Definition step (s : t) : t := Impl.Inf.step s`. |
| 23 | A-5/DECIDE-5: single clock domain for v1 (03, 04) | applied | One `clk : ClockCfg` threaded through every Sig (`Allocator.v:207`, `Reducer.v:259`, `ComputeUnit.v:148`); multi-domain machinery (`Bram` actors) not used by the compute unit. |
| 24 | A-6/DECIDE-6: keep dynamic `ClockDomain` embedding, no static `DomainConfiguration` (03, 04) | applied | `ClockDomain.v:70-85 Module Type ClockCfg` wrapping `dom : ClockDomain`; no static domain configuration type in `src/Arch/`. |
| 25 | B-1: 6-phase controller `PhIdle/PhLoadPair/PhLoadAgents/PhApplyRule/PhWriteResult/PhUpdateStack` (03) | superseded | Controller is now 9 phases: `ComputeUnitProto.v:2099-2101 ctl_phase := CtlIdle \| CtlGet \| CtlPrepare \| CtlAlloc \| CtlReduce \| CtlApply \| CtlFree1 \| CtlFree2 \| CtlSave`. |
| 26 | B-2: in-flight context enumerated as explicit controller-state fields (03) | superseded | In-flight state is now distributed: per-part opaque states + protocol joint state (`Protocol.v:273 state := Req.t * Resp.t * phase`, `ChannelSig` joint state), not one controller field list. |
| 27 | B-3/B-4: controller emits high-level requests, consumes only channel rx (03) | superseded | Replaced by `MakeProtocol`/`ChannelSig` peer-to-peer handshake (`Protocol.v:252-273 pstep` advances both modules per phase). |
| 28 | B-5/B-6/E-3: derived quiescence flag; success/failure from status register (03) | applied | Per-port `in_flight_*_consistent` laws (`Allocator.v`, `ActivePairsStorage.v:568,593`, `Mem.v:496`), `ComputeUnit.v:204 completed_reduction`, status derived `Core.v:150-155`. |
| 29 | C-1: memory unit Mealy Idle→DrivePortOp→Respond, one-at-a-time (03) | superseded | Memory is now the two-port `Mem.MemorySig` (`Mem.v:187 step/read_out/write_out`); processor drives it via `wr_req`/`joint_step` (`ReductionResultProcessor.v:397,414-421`). |
| 30 | C-2/DECIDE-3: multi-region BRAM as one `PortOp` list per cycle (03, 04) | superseded | Composition uses word-level `MemorySig` instances (agents `mem_cfg` + active-pairs `ap_mem_cfg`, `ComputeUnit.v:153-155`); no `Bram` import in `ComputeUnit*.v`/`Core.v`/`Ctl.v`. |
| 31 | D-1/DECIDE-8: BRAM read latency subsumed into channel protocol, `step_cycles` unchanged (03, 04) | superseded | `step_cycles` is gone; latency is a `MemorySig` law: `Mem.v:348 progress_read`, `Mem.v:362 progress_write`, plus `ChannelSig` `transfer_cycles` cost model. |
| 32 | D-2/A11: cycle count is length of proved trajectory, not asserted (03, 04 §6) | applied | `global_cycle_bound` (`ComputeUnit.v:210`) + proved per-phase bounds `unit_progress_Ctl*` (`MakeComputeUnit.v:174-203`) and `unit_progress` discharged in `ComputeUnitImpl.v`. |
| 33 | D-3: apply-rule phase 1-cycle vs fused (off-by-one) (03) | stale | No apply-rule phase exists (row 25); counting is by `cycle_bound` sums, so the off-by-one question no longer arises. |
| 34 | E-1: refinement theorem "machine refines `reduce_step`" (03, 04 §6) | superseded | Refinement target is now the abstract model: `ComputeUnit.v:273-281 one_step_soundness` via `Step.step … N N'` (raw_splice-based), not `reduce_step`. |
| 35 | E-2: simulation invariant relating trajectory to logical step (03) | superseded | Replaced by `rep_inv` + `well_configured`: `ComputeUnit.v:215-235`, defined in `Core`. |
| 36 | E-4a: B5 Progress `∀t ∃t'≤t+K` (03, 04 §7, 05 S4.1) | applied | `ComputeUnit.v:255 unit_progress` (Parameter) discharged by `MakeComputeUnitImpl`/`MakeComputeUnit` per-phase lemmas. |
| 37 | E-4b: B5 Status stability (`in_progress^k·T^ω`) + No-in-flight-at-success (03, 04 §7, 05 S4.2/S4.3) | unapplied-but-intended | Not in the core-three; `ComputeUnit.v:44-46` header: "**termination / empty-stack-on-success / no-spurious-OOM** properties are B5-level, deferred." No status-stability lemma found. |
| 38 | E-5: data integrity via `Channel.transfer_correct` + `Bram` storage theorems (03) | superseded | Replaced by `Mem.v:451 ryw` (read-your-writes, full case) + part `corr_*` laws; `Channel.transfer_correct` is not in the datapath. |
| 39 | F-3: controller load/store branches on `j=0` vs `j≥1` (03) | superseded | Decoding is via swappable `DecodeSig` (`MemContents`): `ActivePairsLoader.v:138-151 prepare` over contents `c : nat -> mem_cfg.D`; no controller port-branching. |
| 40 | G-4: dead parameters (`step_*` `t1 t2`, `rd_update_stack`/`new_active_pairs` `A`/`cfg`, `alloc_search` `M`) (03) | stale | `Datapath.v` disabled (`step_*` gone); `grep Definition alloc_search Memory.v` finds none. |
| 41 | H-1: record silent #19 descoping in `docs/design.md` + issue comment (03, 05 S5.3) | stale | Process/docs item with no `src/Arch` artifact; the superseding design is the code itself (rows 20, 61). Not verifiable in `src/Arch/`. |
| 42 | H-2: update hub #13 / B5 #21 (03, 05 S5.3) | stale | Issue-level item, no `src/Arch` artifact; core-three laws landed but B5 properties (row 37) remain deferred. |
| 43 | H-3/05 S5.2: self-contained module headers / rocqdoc (03) | applied | Part headers record decisions in-code, e.g. `Reducer.v:47-103` (DECIDE-R8, six laws), `Allocator.v:83-127` (six laws, `adequate` rationale). |
| 44 | 04 §0/§3/§4: synchronous datapath = pure `machine_next` + one `Rtl.unfold` `machine_at` (04) | superseded | No `Machine.v`; composite is `ComputeUnitSig.step : t -> t` over a product state (`ComputeUnitImpl.v:94`), with folded `sig_state` laws per part (`Mem.v:383+`, `Allocator.v:515+`). |
| 45 | 04 §2: six modules Allocator/Reducer-core/APM/Scheduler/Memory/Bus (04) | superseded | Realised as six part Sigs + two seams + two AP components: `Allocator`, `Reducer`, `ActivePairsStorage`, `ActivePairsLoader`, `ReductionResultProcessor`, `Mem.MemorySig`, controller in `ComputeUnitProto.v:2099`, protocol in `Protocol.v`/`ChannelSig.v`. |
| 46 | DECIDE-4: channel conformance extended single-transfer → stream (04, 05 S1.1) | superseded | `Channel.v` still has only single-request conformance (`Channel.v:1150,1260`); the composition bypasses `Channel.v` via `ChannelSig` (`ChannelSig.v` header: "[MakeProtocol] is never instantiated, and the controller uses the generalized shape"). |
| 47 | DECIDE-9: OOM mid-step → pre-check availability (credit-based), no rollback (04) | unapplied-but-intended | `grep -rni "pre-check\|credit" src/Arch/*.v` finds nothing (only in `refactor-notes/`). Composition reacts to `AOom` per phase instead (`ComputeUnitProto.v:811`: "`AOom` leaves the state unchanged") — no pre-check. 04 table lists it as a recommendation; nothing superseded it. |
| 48 | DECIDE-10: status is a register, pin physical encoding (04) | superseded | Replaced by abstract `cu_status` window (row 19); physical encoding never pinned. |
| 49 | DECIDE-12: `SpliceDesc` 4-field delta (new_agents/rewired/new_wires/freed), no `kept` (06 §5, 03 I-1) | superseded | By P10: `ReductionResult` is a **2-field** delta (`Reducer.v:193-195 rr_nodes`/`rr_rewire`; no `freed`, no `rr_wires`). `SpliceDesc` survives only as a name in `Reducer.v:76,179` comments. |
| 50 | DECIDE-13: modules own their state; data / allocator-metadata split (06 §7, 07) | applied | `AllocatorSig.t` opaque (`Allocator.v:207`); `ActivePairsStorage.v:225 Definition t := Alloc.t * ApMem.t`; parts carry their own state through the composition. |
| 51 | DECIDE-14: bus as real module (waveform transformers) vs shared state (06 §7, 03 I-3) | superseded | Bus is now peer-to-peer protocol, not `Channel` waveform bus: `Protocol.v:252 MakeProtocol`, `ChannelSig.v` generalized channel shape. |
| 52 | DECIDE-15: one block-allocator, regions as `RegionCfg` parameter; AP separate stack (06 §7, 07) | applied | One `AllocatorSig clk cfg` (`Allocator.v:207`) parameterized by `RegionCfg` (`Allocator.v:155`); instantiated for agents and active-pairs; AP storage is a separate Sig (row 125). |
| 53 | DECIDE-16: scheduler = fixed combinator, not swappable policy (06 §7, 03 I-5) | applied | Fixed `MakeController` FSM `ComputeUnitProto.v:2099-2101` inside the `MakeComputeUnit` functor (`MakeComputeUnit.v:115`). |
| 54 | 04 §6: refinement implementation-independent, proved against contracts (04, 06 §6) | applied | `MakeComputeUnit` is parametric over the part Sigs; `ComputeUnitImpl.v` discharges `unit_progress` from `Impl` (part contracts). No `Admitted` found in `MakeComputeUnit.v`/`ComputeUnitImpl.v`/`ComputeUnitProto.v`/`Core.v`/`Infra*.v`/`CU*.v`. |
| 55 | 05 Phase 2 S2.1: files `ReducerCore.v`/`Allocator.v`/`ActivePairMgr.v`/`MemModule.v` (05) | superseded | Landed as `Reducer.v` / `Allocator.v` / `ActivePairsStorage.v` + `ActivePairsLoader.v` / `Mem.v` (`MemorySig`) / `ReductionResultProcessor.v`. |
| 56 | 05 S2.2: `Scheduler.v` (05) | superseded | Controller in `ComputeUnitProto.v:2099` (`MakeController`), no `Scheduler.v`. |
| 57 | 05 S2.3/S2.4: `MachineState`/`machine_next`/`machine_at` in `Machine.v` (05) | superseded | By `ComputeUnitSig` (`t`, `step`) + `MakeComputeUnitImpl` (row 44); no `Machine.v`. |
| 58 | 05 Phase 3 S3.1–S3.4: quiescence predicate, sim invariant, incremental phase refinement, full refinement (05) | superseded | By `rep_inv`/`well_configured` + per-phase `unit_progress_Ctl*` (`MakeComputeUnit.v:174-203`) + `one_step_soundness` (rows 34-36). |
| 59 | 05 S3.5: data integrity + no-in-flight-at-success (05) | superseded | Data integrity via `ryw` (`Mem.v:451`) and `corr_*`; no-in-flight via per-port `in_flight_*` + `completed_reduction` (row 28). |
| 60 | 05 S5.1: wire machine into `Correctness.v` (B4) (05) | stale | `src/Correctness.v` no longer exists (`find src -name '*.v'`); bridge is `ComputeUnitSig.one_step_soundness` (row 34). |
| 61 | 06 §4: reducer core `splice : System A → Net A → a → b → option SpliceDesc`, contract = isomorphic to `raw_splice` (06) | superseded | By `ReducerSig.reduce : PreparedAgent → PreparedAgent → list nat → option ReductionResult` (`Reducer.v:267-269`) with local laws; global `raw_splice` soundness moved to composition (row 116). |
| 62 | DECIDE-17: allocator two-port Mealy over `t`, no separate machine state (07) | applied | `Allocator.v:357 Parameter step : t -> option nat -> option (nat*nat) -> t`; `alloc_out` 363, `free_out` 368, `cycle_bound` 373. |
| 63 | DECIDE-18: `progress_alloc`/`progress_free`, per-request, uniformly bounded, held-request (07) | applied | `Allocator.v:484 progress_alloc`, `Allocator.v:494 progress_free`. |
| 64 | DECIDE-19: `ClockCfg` → `ClockDomain.v`, `iter` → `Util.v`; allocator no longer Stdlib-only (07) | applied | `ClockDomain.v:82 Module Type ClockCfg`; `Util.v:479+` `iter` lemmas; `Allocator.v` imports `ClockDomain` + `Util` (header, lines 74, 207). |
| 65 | Allocator six laws + contiguous-run `adequate` + `AOk` base-only (07) | applied | `alloc_from_free` 248, `alloc_now_live` 265, `free_restores` 272, `no_overlap` 303, `conserve` 321, `adequate` 337; `AllocRes := AOk : nat -> AllocRes \| AOom` (`Allocator.v:169`), `alloc : t -> nat -> t * AllocRes` (234). |
| 66 | Allocator: no-spurious-OOM out of scope; top-level reformulation to largest-contiguous-run deferred (07) | unapplied-but-intended | Still deferred in current header: `Allocator.v:127` "**Deferred scope** … and the top-level property reformulation to the largest-contiguous-run framing." No such theorem in `src/Arch/` (`grep largest-contiguous` only hits notes/headers). |
| 67 | Allocator concrete implementations + region instantiations deferred (07) | unapplied-but-intended | `grep "Module .* : AllocatorSig"` finds no inhabitant; `Allocator.v` header still lists concrete implementations as deferred scope. (AP stack itself superseded by row 125.) |
| 68 | DECIDE-R1: reducer single pure operation, no state (08) | superseded | Pure core kept (`Reducer.v:267 reduce`), but `ReducerSig` gained an opaque-state machine per DECIDE-R8: `state` 403, `init` 410, `step` 416, `busy`/`done`/`result` 420-431. |
| 69 | DECIDE-R2: 3-field result, no `freed` (08) | superseded | By P10 2-field `ReductionResult` (row 49). |
| 70 | DECIDE-R3: range bases aligned with allocator `AOk` base; counts from RHS (08) | superseded | `reduce` takes `bases : list nat` — one base per RHS agent (`Reducer.v:267-269`); wire range base `bw` gone (P10). |
| 71 | DECIDE-R4: orientation delegated to out-of-reducer preparer (08) | superseded | Orientation dropped entirely: `ActivePairsLoader.v:17-20` "Orientation by agent type (DECIDE-L1/L4) was never stated as a law and has been removed … no contract in this file orients pairs". |
| 72 | DECIDE-R5: boundary from aux port fields `(pf_addr, pf_port)` (08) | applied | `Agent.v:212 aux_target`, `Agent.v:224 boundary_targets`, `Agent.v:233 connected_boundary` (over `tl (pa_ports …)`, i.e. aux ports only). |
| 73 | DECIDE-R6: prepared agent = full decoded agent (08) | applied | `Agent.v:187 Record PreparedAgent` with `pa_label`/`pa_payload`/`pa_ports` (lines 187-190). |
| 74 | DECIDE-R7: local refinement, five/six laws; global `soundness` out of reducer contract (08) | applied | `Reducer.v:277 reduce_rule`, `294 result_nodes`, `333 rewire_old`, `346 rewire_new` (+ `result_nodes_at/bases` 310/322); global soundness is `ComputeUnitSig.one_step_soundness` (row 34). |
| 75 | DECIDE-R8: `ClockCfg` pinned, `progress` Parameter, pure core kept + machine added (08) | applied | `Reducer.v:259 Module Type ReducerSig (clk : ClockCfg) …`; `Reducer.v:469 progress`; state/machine at 403-431. |
| 76 | DECIDE-R9: `ReducerCfg` → `ReducerParams` (08) | applied | `Reducer.v:223 Module Type ReducerParams (ctx : ComputeUnitContext)`; `Datapath` record gone with `Datapath.v`. |
| 77 | Reducer ⚑ points: placement bijection; range type; orientation criterion (08) | superseded | Placement pinned by `result_nodes_at`/`result_nodes_bases` (`Reducer.v:310,322`); range type became `list nat` (row 70); orientation criterion dropped (row 71). |
| 78 | Reducer concrete implementation deferred (08) | unapplied-but-intended | No inhabitant: `grep "Module .* : ReducerSig"` finds none; 08: "All implementations deferred." |
| 79 | DECIDE-AP1: order-agnostic bag contract up to `Permutation` (09) | applied | `ActivePairsStorage.v:313-315 save_ok_adds` (`Permutation (stored s') …`), `336-338 get_some_removes`. |
| 80 | DECIDE-AP2: `stored` window = multiset of pairs; derived, not Parameter (09) | applied | `ActivePairsStorage.v:244 Definition stored`; state `t := Alloc.t * ApMem.t` (225). |
| 81 | DECIDE-AP3: capacity = backing allocator region size, no `CapCfg` (09) | applied | `ActivePairsStorage.v:306-307 capacity : length (stored s) <= alloc_cfg.rc_hi - alloc_cfg.rc_lo`; no `CapCfg` in the file. |
| 82 | DECIDE-AP4: two-port Mealy (get/save), independent ports, `GetRes`/`SaveRes` (09) | applied | `get_out` 373, `save_out` 379, `progress_get` 450, `progress_save` 460, `cycle_bound`. |
| 83 | DECIDE-AP5: storage backed by AP allocator + `MemSig`, no state of its own (09) | applied | `ActivePairsStorage.v:217-219` params `(Alloc : AllocatorSig …) (ApMem : Mem.MemorySig …)`; `t` defined as their product (225). |
| 84 | Storage eight laws (09) | applied | `init_empty` 298, `capacity` 306, `save_ok_adds` 313, `save_oom_full` 323, `save_oom_unchanged` 329, `get_some_removes` 336, `get_none_empty` 343. |
| 85 | Storage concrete implementations deferred (09) | unapplied-but-intended | No inhabitant of `ActivePairsStorageSig` in `src/Arch/`; 09: "All implementations deferred." |
| 86 | DECIDE-L1: loader is the out-of-reducer preparer (10) | applied | `ActivePairsLoader.v:14-20` role paragraph; `LoaderSig` 138. (Orientation part superseded, row 71.) |
| 87 | DECIDE-L2: single pure `prepare : rd.t → (nat*nat) → rd.t * option (…)` (10) | superseded | `prepare` is now over contents `c : nat -> mem_cfg.D` + `Dec.decode` (`ActivePairsLoader.v:138-151`); reader state threaded by the machine, not `rd.t`. |
| 88 | DECIDE-L3: reader as external `MemoryReaderSig` inside `ActivePairsLoader.v` (10) | superseded | By clocked `Mem.MemorySig` + separate `DecodeSig` (`MemContents`): `ActivePairsLoader.v:45,139-140`; `MemoryReaderSig` no longer exists. |
| 89 | DECIDE-L4: orientation by agent type, `le` reflexive parameter (10) | superseded | No `le`/`LoaderParams` in `ActivePairsLoader.v`; loader returns pairs "in input order" (`ActivePairsLoader.v:14-18`, #100). |
| 90 | DECIDE-L5: Moore machine with result window, `progress` on `out` (10) | applied | `init` 209/211, `out` 226, `progress` 329, `cycle_bound`, `in_flight` 399 — fed-trajectory variant (`feed_traj`, `progress_sig` 361). |
| 91 | DECIDE-L6: `PreparedAgent` + boundary vocabulary move to `Agent.v` (10) | applied | `Agent.v:187 PreparedAgent`, `212 aux_target`, `224 boundary_targets`, `233 connected_boundary`. |
| 92 | Loader three laws `prepare_failure`/`prepare_correct`/`prepare_oriented` (10) | superseded | `prepare_failure`/`prepare_correct` restated as proved `Lemma`s over `Dec.decode` (`ActivePairsLoader.v:162,175`); `prepare_oriented` dropped (row 89). |
| 93 | Loader concrete implementations deferred (10) | unapplied-but-intended | No inhabitant of `LoaderSig`; 10: "All implementations deferred." |
| 94 | DECIDE-M1: single `MemSig` interface, two ports, RYW couples them (11) | applied | `Mem.v:187 Module Type MemorySig` with `step`/`read_out`/`write_out`. (Name superseded: `MemSig` → `MemorySig`, row 94 note.) |
| 95 | DECIDE-M2: generic word type `D` as `MemCfg` parameter (11) | applied | `Mem.v:155-161 Module Type MemCfg. Parameter D : Type.` |
| 96 | DECIDE-M3: latencies `read_lat`/`write_lat` as `MemCfg` parameters (11) | superseded | `MemCfg` has only `D`; latency is `cycle_bound` + `progress_read`/`progress_write` laws (`Mem.v:172-186, 348, 362`). |
| 97 | DECIDE-M4: window is the contents `mem : t → nat → D` (11) | applied | `Mem.v:199 Parameter mem : t -> nat -> cfg.D.` |
| 98 | DECIDE-M5: no default value on `init` (11) | applied | `Mem.v:202-204` comment: "[init] carries no content guarantee (DECIDE-M5)". |
| 99 | DECIDE-M6: all addresses valid, no validity check (11) | applied | `mem : t -> nat -> cfg.D` is total; no address-validity parameter/law in `MemorySig`. |
| 100 | DECIDE-M7: two-port Mealy, held-request, state = `t` (11) | applied | `Mem.v:187+ step : t -> option nat -> option (nat * cfg.D) -> t`; `progress_read`/`progress_write` held-request laws. |
| 101 | DECIDE-M8: read-at-complete, read-old on same-cycle conflict (11) | applied | `Mem.v:290 read_out_correct` ("start-of-cycle contents; read-old"). |
| 102 | DECIDE-M9: RYW as `Parameter`, full case (11) | applied | `Mem.v:451 Parameter ryw` (arbitrary middle trajectory, no write to `a`). |
| 103 | Memory six contents laws + two progress laws (11) | applied | `read_out_correct` 290, `write_out_correct` 296, `write_local` 304, `no_write_no_change` 315, `no_write_req_no_completion` 325, `no_read_req_no_response` (in six-law list), `progress_read` 348, `progress_write` 362. |
| 104 | Memory concrete implementations deferred (11) | unapplied-but-intended | `Mem.v:172-186` header: "No instance exists yet, so satisfiability is unestablished (recorded debt)." |
| 105 | DECIDE-P1: processor = delta-applier + encoding boundary + boundary detector, local (12) | applied | `ReductionResultProcessor.v`: `apply` 245, `encode` 227, `new_boundary_pairs` 234; laws relational over seams' windows. |
| 106 | DECIDE-P2: writer seam = pure as-is `MemoryWriterSig`; reuse `save_pair` (12) | superseded | `MemoryWriterSig` gone; pure core operates on contents `nat -> mem_cfg.D` (`ReductionResultProcessor.v:245`), machine drives `MemClk` via `wr_req`/`joint_step` (397, 414-421). Storage reuse via `st.t` kept. |
| 107 | DECIDE-P3: symmetric input, re-encode at processor boundary (12) | applied | `ApplyDesc` carries symmetric `PreparedAgent` (`ReductionResultProcessor.v:113-126`); `encode` re-encodes (227). |
| 108 | DECIDE-P4: exact main→main boundary detection on symmetric form (12) | applied | `ReductionResultProcessor.v:234 Parameter new_boundary_pairs : ApplyDesc → list (nat*nat)`; global equivalence left to composition as specified. |
| 109 | DECIDE-P5: Moore machine + seven relational laws (12) | superseded | Now **six** laws: `encode_correct` 255, `nodes_written` 263, `rewire_applied` 273, `boundary_pairs_saved` 291, `no_fabrication` 309, `oom_only_on_save` 327 — `wires_written` removed by P10 (row 157). Moore machine kept: `init` 380, `done` 391, `res` 409, `progress`. |
| 110 | Processor concrete implementation / concrete encoding / concrete writer deferred (12) | unapplied-but-intended | No inhabitant of `ReductionResultProcessorSig`; 12: "All implementations deferred." |
| 111 | 13 P1: machine↔core correspondence laws, 5 parts (13) | applied | `corr_alloc`/`corr_free` (`Allocator.v`, header 42-43), `corr_get`/`corr_save` (`ActivePairsStorage.v:522,539`), `corr_reduce` (`Reducer.v` header 120, sig), `corr_prepare` (`ActivePairsLoader.v:375`), `corr_apply` (`ReductionResultProcessor.v:594`). |
| 112 | 13 P2: projection windows `result`/`rd_state`/`wr_state`/`st_state`/`res` (13) | superseded | `result` kept (`Reducer.v:431`), `st_state`/`res` kept (`ReductionResultProcessor.v:403,409`); `rd_state`/`wr_state` do not exist — replaced by fed/joint state (`feed_traj`, `joint_step` 414-421). |
| 113 | 13 P3: seam contracts — reader `mem`+`decode`+`read_correct`+`read_mem_stable`; writer `write_correct`+`write_local` (13) | superseded | Seams became `DecodeSig` + contents `(nat -> D)` + `MemorySig` (rows 88, 106); no `MemoryReaderSig`/`MemoryWriterSig` with those contracts. |
| 114 | 13 busy/in-flight windows, 4 parts (A10 quiescence) (13) | applied | Per-port `in_flight_alloc/free`, `in_flight_get/save`, `in_flight_read/write` (+`_consistent`); `Loader.in_flight` (`ActivePairsLoader.v:399-405`); `Reducer` has `busy`. |
| 115 | 13 P10: unified delta — drop `rr_wires`/`ad_wires`, full `PreparedAgent` nodes, wires unified with rewiring, isolated nodes forbidden (13) | applied | `Reducer.v:193-195` 2-field `ReductionResult`; `ReductionResultProcessor.v:124-126` 2-field `ApplyDesc`; `grep nt_wires src/INet/*.v src/Arch/*.v` empty (math cleanup #58 also landed). |
| 116 | 13 F: joint-port `progress_joint` + `corr_joint`, Allocator + Storage (13) | applied | `Allocator.v:772 progress_joint`, `784 corr_joint`; `ActivePairsStorage.v:633 progress_joint`, `636 corr_joint`. |
| 117 | 14 D1: abstract `ResponderSig`/`RequesterSig`, protocol as functor (14) | applied | `Protocol.v:113 ResponderSig`, `Protocol.v:194 RequesterSig`, `Protocol.v:252 MakeProtocol`. |
| 118 | 14 D2: per-port `in_flight` revision of #54 windows (14) | applied | `in_flight_alloc`/`in_flight_free`, `in_flight_get`/`in_flight_save`, `in_flight_read`/`in_flight_write` + per-port consistency laws (rows 114, 161-equivalent). |
| 119 | 14 D3: requester Moore + `req`/`consume`, `req_stable` (14) | applied | `Protocol.v:194-239 RequesterSig` (`step`, `req`, `consume`, `req_stable` 237). |
| 120 | 14 D4: serialized for v1, one request in flight (14) | applied | `MakeProtocol` single handshake `phase := CheckReady \| Request \| Wait \| Done` (`Protocol.v:268`); pipelined extension still absent (deferred as stated). |
| 121 | 14: `pprogress`/`pcorrect` proved from responder contracts (14) | applied | `Protocol.v:344 Lemma pprogress`, `Protocol.v:493 Lemma pcorrect`. |
| 122 | 15 D1: `cu_status` 5 constructors, global (15) | applied | `ComputeUnit.v:93 Inductive cu_status := CuIdle \| CuReducing \| CuSucceeded \| CuOom \| CuNoRule.` |
| 123 | 15 D2: composite state opaque `t` (15) | applied | `ComputeUnit.v:173 Parameter t : Type.`; product defined inside `MakeComputeUnit`. |
| 124 | 15 D3: `rep_inv : t → Net A → Prop` (P4) (15) | applied | `ComputeUnit.v:222 Parameter rep_inv`; defined `MakeComputeUnit.v:155 Definition rep_inv … := Inf.Core.rep_inv`. |
| 125 | 15 D4: core-three laws progress / one-step soundness / inv preservation (15) | applied | Parameters `ComputeUnit.v:255 unit_progress`, `273 one_step_soundness`, `289 inv_preservation`; discharged in `ComputeUnitImpl.v`/`MakeComputeUnit.v`. |
| 126 | 15 D5: auxiliaries `has_reducible_pair`/`completed_reduction`/`global_cycle_bound` (15) | applied | `ComputeUnit.v:196, 204, 210`. |
| 127 | 15 D6: two AP components (`ap_alloc`/`ap_mem`), storage backed, no `CapCfg` (15) | applied | `ComputeUnit.v:153-155` params `(ApAlloc : AllocatorSig …) (ApMem : Mem.MemorySig …)`; storage params at 131; `ComputeUnitContext` shares `A`/`P` by construction (`ComputeUnitContext.v:46-49`, #92 Option C — supersedes the note's "share by proof" concern). |
| 128 | 15/16 deferred: termination, empty-stack-on-success, no-spurious-OOM (15, 16) | unapplied-but-intended | `ComputeUnit.v:44-46`: "**termination / empty-stack-on-success / no-spurious-OOM** properties are B5-level, deferred." `grep` finds no such theorems in `src/Arch/`. |
| 129 | 16 D1: unique-handling `stable_*` laws on 2-port Sigs (16) | applied | `stable_alloc` `Allocator.v:810`, `stable_free` 876, `stable_get` `ActivePairsStorage.v:672`, `stable_save` 703, `stable_read` `Mem.v:593`, `stable_write` 610. |
| 130 | 16 D2: adapter functor over initial state `s0`, `resp_valid` keyed on pure core (16) | applied | `ComputeUnitProto.v:239 Module MakeAllocResponder`, `321 Module MakeFreeResponder` (plus Get/Save/Read/Write responders in the same file). |
| 131 | 16 D4: controller sequence `get → prepare → alloc×2 → reduce → apply → free×2 → save` (16) | applied | `ctl_phase` `ComputeUnitProto.v:2099-2101` (alloc combined as one `CtlAlloc` loop phase; `CtlFree1`/`CtlFree2` separate). |
| 132 | 16 D5: composite state = controller + part states + protocol phases (16) | applied | `MakeComputeUnit` state product over opaque part types (`MakeComputeUnit.v:115+`; `Core` `cu_state`). |
| 133 | 16 deferred: concrete part inhabitants (16) | unapplied-but-intended | No `Module … : AllocatorSig / ReducerSig / MemorySig / LoaderSig / ActivePairsStorageSig / ReductionResultProcessorSig` inhabitants in `src/Arch/`; guardrail rests on parametricity, as 16 states. |

## Unapplied-but-intended (consolidated)

1. **B5 remainder** — Status stability, No-in-flight-at-success, termination,
   empty-stack-on-success, no-spurious-OOM (rows 37, 128). Evidence:
   `ComputeUnit.v:44-46` still defers them.
2. **OOM pre-check (credit-based)** (row 47). No `pre-check`/`credit` in code;
   composition reacts to `AOom` per phase.
3. **Concrete inhabitants for every part Sig** — Allocator, Reducer, Storage,
   Loader, Memory, Processor (rows 67, 78, 85, 93, 104, 110, 133). Signatures
   are `Parameter`-only; satisfiability unestablished (e.g. `Mem.v:172-186`).
4. **Largest-contiguous-run reformulation** of top-level room properties
   (row 66), quoting `Allocator.v:127` deferred scope.
5. **Hygiene leftovers** — `Bram` duplication aliases `storage_tdp`/
   `storage_domain` (row 14), over-strong `tx_fsm_conformance` hypotheses
   (row 15), and inert `ch_dir` duplex decision (row 16, S1.2).

## Notes on judgement calls

- Rows 1, 11, 12, 33, 40, 41, 42, 60 are `stale` (described state gone),
  not `superseded`, where the replacement is not a single named later
  decision but the whole later architecture — except where the table names
  the replacement explicitly.
- `MemSig` → `MemorySig` (`Mem.v:187`) and `LoaderParams`/`ReducerParams`
  → `ComputeUnitContext` (#92 Option C) are renames/unifications, recorded
  under the affected rows (94, 127) rather than as separate verdicts.
- The early monolithic design (03 Themes A–B, 04 §1–§4) is `superseded`
  throughout by the 06/14/15/16 design, which is itself now `applied` in
  `Protocol.v` / `ComputeUnitProto.v` / `MakeComputeUnit.v` form.
