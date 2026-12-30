# Detailed plan — #99: shrink memory seams to pure parts

Task issue: #99. Branch: `feature/99-seam-shrink`. Step 1 (shrink) only —
Step 2 (reparameterize `LoaderSig`/`ProcessorSig` onto `MemSig`) is a
separate design task and is out of scope here.

## Context (verified 2026-12-28)

- `MemSig` (`src/Arch/Mem.v:194`) is already a single two-port memory.
  The seams are single-port views derived by holding the other port idle.
- `MakeReaderSeam`/`MakeWriterSeam` and `ReaderSeamData`/`WriterSeamData`
  (`src/Arch/ComputeUnitProto.v:729-940`) are never instantiated in-tree.
- No consumer uses the seams' clocked ports (`Rd.step`/`read_out`/
  `in_flight`/`cycle_bound`/`progress`/`sig_state`, `Wr.*` equivalents).
  Only the pure parts `t`/`mem`/`decode`/`read` are used.
- `MemoryWriterSig.write`/`write_correct`/`write_local` are referenced by
  no `ReductionResultProcessorSig` law (dead).
- `InfraBridge.v:3332-3339` uses `Rd.read_correct` and
  `Rd.read_mem_stable` — those laws must remain available (derived inside
  the shrunk module type from the `read` definition, as `ChannelSig`
  derives `sig_state_iter`/`progress_sig` inside its module type).
- Pinned statements (immutable): all of `ComputeUnitSig`,
  `MakeComputeUnit.unit_progress`/`one_step_soundness`, `Core`'s
  `rep_inv`/`well_configured`/`global_cycle_bound`. This task changes no
  pinned statement.

## Subtasks

### S1: Shrink `MemoryReaderSig` and `MemoryWriterSig` to pure parts [done]

**Result (2026-12-28, `637d9a0`):** both sigs are pure views only.
`MemoryReaderSig.read` is a `Definition`; `read_correct`/
`read_mem_stable` proved inside the module type (statements
byte-identical). One consumer fix in `InfraBridge.v` `prepare_entry`
(tactic adaptation to the transparent `read`, statement unchanged).
`dune build` green.

**Code:** `src/Arch/ActivePairsLoader.v` (`MemoryReaderSig`, line 187),
`src/Arch/ReductionResultProcessor.v` (`MemoryWriterSig`, line 149).
**Tests:** `rocq_compile_file` mode "full" on both files; then `dune build`
green (final gate). Zero `Admitted` introduced.
**Docs:** rocqdoc header/comment updates on both shrunk module types
stating they are pure views only (no clocked port).

**Spec:**
- `MemoryReaderSig`: keep `t`, `mem`, `decode`. Replace the `Parameter
  read` with `Definition read (s : t) (a : nat) : t * option (PreparedAgent ctx.A ctx.P) := (s, decode (mem s a))`.
  Delete the clocked-port section (`step`, `read_out`, `in_flight`,
  `cycle_bound`, `progress`) and the `sig` section (`sig_state`,
  `sig_state_iter`, `progress_sig`). Replace the `Parameter`
  `read_correct`/`read_mem_stable` with `Lemma`s proved inside the
  module type from the `read` definition (same statements, so
  `InfraBridge.v` consumers are unaffected).
- `MemoryWriterSig`: keep `t`, `mem`, `decode` only. Delete the clocked
  port (`step`, `write_out`, `in_flight`, `cycle_bound`, `progress`), the
  `sig` section, and the pure `write` + `write_correct`/`write_local`.
- Check imports after the deletions (`Rtl`, `Util` uses in the deleted
  sections) and remove any that become unused; keep the build warning-free
  beyond pre-existing warnings.
- Do not touch `LoaderSig`, `ReductionResultProcessorSig`, `MemoryBridge`,
  or any composition functor in this subtask.

### S2: Delete the seam functors and data bundles [done]

**Result (2026-12-28, `dede4d6`, Closes #99):** 248 lines deleted from
`ComputeUnitProto.v` (seam-adapters section + now-unused `Rtl`/`Ltl`
imports). Pinned-law audit: `unit_progress` = #98 snapshot minus the
accepted S6 `done_sticky` delta; `one_step_soundness`/
`inv_preservation` additionally drop `Rd.read`/`read_correct`/
`read_mem_stable` — a strengthening from S1's `Parameter`→`Definition`/
`Lemma` change (they no longer appear as functor-parameter axioms).
`docs/cu-signatures.md` updated in the close-out pass.

**Code:** `src/Arch/ComputeUnitProto.v` (delete `ReaderSeamData` line 736,
`MakeReaderSeam` line 741, `WriterSeamData` line 843, `MakeWriterSeam`
line 853, and their header comments).
**Tests:** `rocq_compile_file` mode "full" on `ComputeUnitProto.v`; then
`dune build` green. Pinned-law axiom audit: position-based `Print
Assumptions` on `unit_progress`, `one_step_soundness`,
`inv_preservation` in `src/Arch/ComputeUnitImpl.v` — identical to the
#98 S1 snapshot except the accepted #98-S6 delta (two dropped
`done_sticky` parameters in `unit_progress`).
**Docs:** update the `ComputeUnitProto.v` header/seam comment if it
references the deleted functors.

**Spec:**
- Delete the four declarations and their doc comments. Verify no other
  file references them (grep first).
- After deletion, `dune build` must be green with no new warnings.
- Commit carries a standalone `Closes #99` line.
