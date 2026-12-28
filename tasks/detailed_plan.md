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

### S3: One `MemorySig`; `LoaderSig`/`ProcessorSig` reparameterized; `MemoryBridge` deleted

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

### S4: Active-pairs storage on `MemView`; `MemSig` leaves the CU layer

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

### S5: Drop the unused `mem : MemSig` from `ComputeUnitSig`

**Code:** `src/Arch/ComputeUnit.v` — remove `(mem_cfg : MemCfg)
(mem : MemSig clk mem_cfg)` from `ComputeUnitSig`; `ComputeUnitImpl.v`
— remove the binders and the forwarding argument. No other file
should reference them (grep to confirm).
**Tests:** `dune build` green; pinned-law statements and assumption
diff unchanged.
**Docs:** `ComputeUnitSig` header comment updated (remove the
`mem_cfg`/`mem` discussion).

**Spec:** Law statements verbatim — only the parameter list shrinks.

### S6: Documentation and diagram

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
