# Detailed plan — #100: Unify memory signatures on one contents view

Scope: `src/Arch/` memory-related signatures. Target: one transparent
contents view (`MemView` / `MemorySig`) with the clocked hardware layered
on top (`MemSig`); `MemoryBridge`, `LoaderParams`, `ProcessorParams`,
`MemoryReaderSig`, `MemoryWriterSig` deleted. Clock/sig/cycle-driven
design preserved: every machine keeps `step`/`cycle_bound`/`progress`/
`sig_state`/`progress_sig`/`corr_*` and `in_flight` windows; only
`rd`/`wr` renames in `LoaderSig`/`ProcessorSig` machine sections.
Pinned statements immutable: `ComputeUnitSig`,
`MakeComputeUnit.unit_progress`/`one_step_soundness`, `Core`'s
`rep_inv`/`well_configured`/`global_cycle_bound`. Per-subtask gate:
`dune build` green + `Print Assumptions` diff for the pinned laws
(baseline in S1; only drops allowed). No `Admitted`/`Admit`/`Abort`.
Non-goal: hoisting a single `cu_state.mem` (loader/processor keep their
own `Mem.t` copies via `rd_state`/`wr_state`).

Design decisions (from planning discussion, approved by "Go"):
- `MemorySig` lives in a new module `src/Arch/MemContents.v`, takes
  `(clk : ClockCfg) (ctx : ComputeUnitContext) (cfg : MemCfg)`,
  `Include (MemView cfg)`, adds `decode` + derived `read` laws.
- `LoaderParams.le` deleted outright: no law ever used it (DECIDE-L4
  was documentation-only). Adding an orientation law is a separate task.
- `ComputeUnitSig`'s unused `mem : MemSig` parameter is dropped (law
  statements verbatim; only the parameter list shrinks).
- Single task, one feature branch, subtasks S1–S6.

### S1: Delete dead clocked-port responders + pinned-law baseline [done] (d9fe6bc690453688a14ac31f23d940f37d42d0de)

**Code:** `src/Arch/ComputeUnitProto.v` — delete `MakeReadResponder`
and `MakeWriteResponder` (lines ~591–692; verified 0 instantiations
anywhere in `src/Arch`). No other code change.
**Tests:** `dune build` green. Baseline: `Print Assumptions` (via
rocq-mcp, position-based at the `Qed`) of `unit_progress`,
`one_step_soundness`, `inv_preservation`; save to
`tasks/proof_notes/100/pinned_assumptions.txt`.
**Docs:** remove/update any rocqdoc reference to the deleted functors
in `ComputeUnitProto.v` (grep first; if none, note in report).

**Spec:**
- Before any `.v` edit: run `rocq_health`; iterate with rocq-mcp only.
- Delete exactly the two functor blocks; keep `MakeGetResponder` /
  `MakeSaveResponder` / `MakeFreeResponder` untouched.

### S2: Extract `MemView` from `MemSig` [done] (df141dfdb1d40ca19c362c2d3cb93f677c6f6d78)

**Code:** `src/Arch/Mem.v` — new `Module Type MemView (cfg : MemCfg)`
with `t`, `mem`, `init` (statements/comments verbatim from `MemSig`);
`MemSig` becomes `Include (MemView cfg)` followed by the existing
machine, 6 laws, progress laws, `sig_state`/`progress_*_sig`, `ryw`,
`in_flight_*`, `stable_*` — unchanged.
**Tests:** `dune build` green; `git diff` shows law statements
byte-identical apart from the move/`Include`.
**Docs:** rocqdoc header for `MemView` (contents-only window; no clock,
no ports — the single source of truth for the contents view).

**Spec:**
- Reuse: the moved declarations are the existing `MemSig` ones; do not
  reword statements. `MemSig`'s `clk` binder stays on `MemSig` only.

### S3: One `MemorySig`; `LoaderSig`/`ProcessorSig` reparameterized; `MemoryBridge` deleted [done] (e0de78f)

**Code:**
- New `src/Arch/MemContents.v` (imports `Mem`, `Agent`,
  `ComputeUnitContext`): `Module Type MemorySig (clk) (ctx) (cfg)`,
  `Include (MemView cfg)`, `Parameter decode`, `Definition read`,
  derived `Lemma read_correct` / `Lemma read_mem_stable` (proofs
  reused verbatim from the old `MemoryReaderSig`, `rd` → `Mem`).
- `ActivePairsLoader.v`: delete `LoaderParams` and `MemoryReaderSig`;
  `LoaderSig (clk ctx) (mem_cfg : MemCfg) (Mem : MemorySig clk ctx mem_cfg)`;
  rename `rd` → `Mem` throughout the signature (pure core, machine,
  `rd_state`, `corr_*`, `rd_state_mem_stable` — **machine section
  changes only by rename**).
- `ReductionResultProcessor.v`: delete `ProcessorParams` and
  `MemoryWriterSig`; `ReductionResultProcessorSig (clk ctx) (mem_cfg)
  (Mem : MemorySig clk ctx mem_cfg) (ap_alloc_cfg) (ap_alloc)
  (ap_mem_cfg) (ap_mem) (st …)`; rename `wr` → `Mem` throughout
  (pure core, machine, `wr_state`, `corr_*`, `step_wr_state_local`, …).
- `ComputeUnitProto.v`: delete `MemoryBridge`. `MakeController`:
  drop `loader_cfg`/`Rd`/`proc_cfg`/`Wr`/`Bridge` binders in favour of
  `(mem_cfg : MemCfg) (Mem : MemorySig clk ctx mem_cfg)`; `cu_init`
  takes a single `m0 : Mem.t`; `seed_load` is
  `Loader.init p (Processor.wr_state (cu_proc st))` (no `rd_of_wr`).
- All functors threading the old binders (`Core.v`, `Infra.v`,
  `Infra*.v`, `CU*.v`, `MakeComputeUnit.v`, `ComputeUnitImpl.v`,
  `ComputeUnit.v`): replace `(loader_cfg) (Rd …) … (proc_cfg) (Wr …)
  (Bridge …)` by `(mem_cfg) (Mem …)` in headers and instantiation
  sites; semantic sites: `Core.mem_represents_wr0` drops
  `Bridge.transport_wr`, `rep_inv_phase` CtlGet arm premise
  `rd0 = Bridge.rd_of_wr (Processor.wr_state …)` →
  `rd0 = Processor.wr_state …`, `InfraBridge`'s
  `read_decode_rd0`/`wr_decode_to_mem` and `decode_transport` /
  `rd_of_wr_mem` rewrites collapse to reflexivity/unfold,
  `CUGet.v`/`CUGlobal.v` `seed_load_loaded` applications simplify.
**Tests:** `dune build` green. Pinned-law `Print Assumptions` diff vs
S1 baseline: only drops (bridge parameters). `grep` shows zero
remaining `MemoryBridge`/`LoaderParams`/`ProcessorParams`/
`MemoryReaderSig`/`MemoryWriterSig`/`rd_of_wr`/`decode_transport`/
`transport_wr` in `src/Arch`.
**Docs:** rocqdoc headers of `MemorySig`, `LoaderSig`,
`ReductionResultProcessorSig`, `MakeController` updated to describe
the single memory instance; remove stale bridge references.

**Spec:**
- Proof-bearing subtask: parent executes via the `proof-strategy`
  protocol; inner loop is rocq-mcp only.
- `rep_inv_phase` / `mem_represents_wr0` are `Definition`s (not
  pinned `Parameter`s): changing their statements is expected, but
  `ComputeUnitSig.rep_inv` and all pinned law statements must stay
  verbatim.
- No `cu_state` hoisting: `Loader.state`/`Processor.state` still
  carry `Mem.t` copies.

#### Proof Plan (synthesized from 4 Phase-1 analyses, 2026-12-28)

- **Final statements:** `MemorySig (clk) (ctx) (cfg)` in new
  `MemContents.v`: `Include (MemView cfg)`, `Parameter decode`,
  `Definition read`, `read_correct`/`read_mem_stable` copied verbatim
  from old `MemoryReaderSig`. Imports: `ClockDomain` +
  `LamaGraph.Arch.Mem`/`Agent`/`ComputeUnitContext` (no dune wiring
  needed — single `rocq.theory` stanza globs new files). `clk` kept
  (pinning-only, documented as pure view). `LoaderSig` /
  `ReductionResultProcessorSig`: `(mem_cfg : MemCfg) (Mem : MemorySig
  clk ctx mem_cfg)`, `rd`/`wr` → `Mem`, `cfg.D` → `mem_cfg.D`;
  window names (`rd_state`, `wr_state`, …) unchanged. `cu_init (m0 :
  Mem.t)`; `seed_load := Loader.init p (Processor.wr_state …)`.
  `Core.mem_represents_wr0` → `Mem.decode (Mem.mem w a)`;
  `rep_inv_phase` **CtlPrepare** arm (not CtlGet) premise →
  `rd0 = Processor.wr_state (Ctrl.cu_proc s)`.
- **Corrections to the S3 spec above:** (a) `ProtoGet` takes
  `(mem_cfg) (Mem)` and `MakeLoaderRequester` drops its dead
  `loader_cfg` binder (both unnamed in the original spec; file does
  not compile otherwise). (b) In `ComputeUnit.v`/`ComputeUnitImpl.v`
  the trailing clocked pair is renamed `(hw_mem_cfg) (hw_mem)` in S3
  (S5 deletes it); law statements stay verbatim. (c) Delete the
  now-tautological `InfraBridge.wr_decode_to_mem` (sole caller:
  `mem_splice_at`, becomes `exact Hdec`); keep `read_decode_rd0`
  with proof `rewrite Hrd; exact Hdec`.
- **Lemma decomposition (dependency order):** D1 `MemContents` →
  D2 `LoaderSig` + D3 `ProcessorSig` (independent, rename-only) →
  D4 `ComputeUnitProto` (`ProtoGet`/`MakeLoaderRequester`/
  `MakeController`/`seed_load*`) → D5 `Core` → D6 `InfraBridge`
  proof surgery (`mem_wr_decode_label`, `read_decode_rd0`,
  `wr_decode_to_mem` deletion, `prepare_entry`, CtlApply
  `decode_transport` rewrites at 2360/2363, get-entry witness) →
  D7 header/instantiation sweep (`Infra*`, `CU*`, `Infra`, `InfraSig`,
  `MakeComputeUnit`, `ComputeUnitImpl`, `ComputeUnit`) → V1 gate.
- **Proof strategies:** all proof edits are delete-a-rewrite /
  term-replace / `reflexivity` — no induction. `seed_load_loaded`
  etc. keep `unfold; rewrite; reflexivity`. CtlApply site is the
  only tactic-shape uncertainty; verify `Hdec` form via rocq-mcp
  before deleting rewrites.
- **Risks:** scripted rewriting only with the exact declaration
  pattern and `… loader_cfg Rd … proc_cfg Wr Bridge …` instantiation
  pattern; exceptions: `ComputeUnit.v` (lowercase `rd`/`wr`,
  `mem_cfg` collision), `ProtoGet`/`MakeLoaderRequester`, local
  `rd`/`rd0`/`wr0`/`wr'` variables (rename types only), doc comments
  (sweep stale names; never touch `JointTrajBridge`/`AllocJointBridge`
  prose). `Mem` binder shadows the imported `Mem` module — verified
  safe (no functor body uses unqualified `Mem.`). `DECIDE-L4`
  orientation prose in `ActivePairsLoader.v` must be rewritten when
  `le` is deleted (no law ever enforced it). No parallel workers:
  strict compile chain + shared header block; parent executes.
- **Gate:** `dune build` green; pinned-law `Print Assumptions` diff
  vs S1 baseline (only drops); zero-grep for
  `MemoryBridge|LoaderParams|ProcessorParams|MemoryReaderSig|MemoryWriterSig|rd_of_wr|decode_transport|transport_wr`
  in `src/Arch`.

### S4: Active-pairs storage on `MemView`; `MemSig` leaves the CU layer [done] (f368913, 85c7123)

**Code:** `ActivePairsStorageSig` takes `(Mem : MemView mem_cfg)`
instead of `(Mem : MemSig clk mem_cfg)` (body already uses only
`Mem.mem`/`Mem.init`). `MakeGetResponder`/`MakeSaveResponder`
drop their unused `ap_mem`/`ap_mem_cfg` binders; `ProtoGet`/`ProtoSave`
likewise. `ReductionResultProcessorSig`'s `ap_mem` becomes
`MemView`. All functor headers: `ApMem : MemSig` → `ApMem : MemView`
(no arity change there).
**Tests:** `dune build` green; `grep` shows `MemSig` referenced only
in `src/Arch/Mem.v` (and `MemContents`'s `Include` of `MemView`, not
`MemSig`).
**Docs:** rocqdoc headers of `ActivePairsStorageSig` and the
responders updated.

**Spec:**
- Pure type plumbing: proofs are opaque in `Stor`; any proof edit
  beyond header/rename indicates a missed site — investigate, do not
  weaken statements.

### S5: Drop the unused `mem : MemSig` from `ComputeUnitSig` [done] (8c7df10)

**Code:** `src/Arch/ComputeUnit.v` — remove `(mem_cfg : MemCfg)
(mem : MemSig clk mem_cfg)` from `ComputeUnitSig`; `ComputeUnitImpl.v`
— remove the binders and the forwarding argument. No other file
should reference them (grep to confirm).
**Tests:** `dune build` green; pinned-law statements and assumption
diff unchanged.
**Docs:** `ComputeUnitSig` header comment updated (remove the
`mem_cfg`/`mem` discussion).

**Spec:** Law statements verbatim — only the parameter list shrinks.

### S6: Documentation and diagram [done] (77d8972)

**Code:** `docs/cu-signatures.md` (Mermaid diagram + prose: single
`MemorySig`, no `MemoryBridge`/`LoaderParams`/`ProcessorParams`,
storage on `MemView`); `docs/design.md` only if it mentions the
deleted signatures (grep first). `tasks/global_plan.md`: add the
#100 completion entry when the last commit is on `dev` (parent step,
after merge — or leave to the merge step).
**Tests:** none — documentation only. Verify all diagram nodes /
links against the final signatures with grep.
**Docs:** the implementation IS the documentation.

**Spec:** This is the last subtask; its commit carries `Closes #100`
as a standalone line.
