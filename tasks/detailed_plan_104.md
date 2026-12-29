# Detailed plan — #104: Signature unification (latency as exhibited property)

## Locked design

- Principle: no design parameters — latency is a signature property each
  implementation exhibits and proves (`cycle_bound` function + `progress`
  law + uniform caps as `Parameter`s with cap laws). #103 converted memory;
  this task extends the same shape everywhere.
- Decisions (user, 2026-12-29): (1) `ChannelWidth.size_pos : 0 < size r`
  added. (2) `RhsShape.cycle_bound_step_le` generalized to total
  `cycle_bound_step_mono`. (3) New `init_cycle_bound` caps are *consumed*
  in `Core.global_cycle_bound` now (reachability + step-monotonicity),
  not merely added.

## Subtasks

### S1: Remove `rc_cell_bits`; add `ChannelWidth.size_pos` [ ]

**Code:** `src/Arch/Allocator.v`: delete `RegionCfg.rc_cell_bits` (parameter,
doc, example) — `RegionCfg` survives on `rc_lo`/`rc_hi`.
`src/Arch/ChannelSig.v`: add `Parameter size_pos : forall (r : p.R),
0 < size r` to `ChannelWidth`; derive `transfer_cycles_pos` from
`size_pos` + `width_pos` via `transfer_cycles_covers`.
**Tests:** `dune build` green; grep confirms no `rc_cell_bits` references.
**Docs:** `RegionCfg`/`ChannelWidth` headers updated.

### S2: `init_cycle_bound` unification + consumption in `global_cycle_bound` (proof-bearing) [ ]

**Code:** add `init_cycle_bound` + `cycle_bound_init` to `AllocatorSig`
(both ports), `ActivePairsStorageSig` (get and save eval shapes), and
`RhsShapeSig` (init state, `None` eval); generalize `RhsShapeSig.
cycle_bound_step_le` to total `cycle_bound_step_mono` over all eval
inputs. Consume the caps in `Core.global_cycle_bound`: replace the
`PG.Rp`/`PS.Rp` entry-state `cycle_bound` evaluations, the
`Rhs.cycle_bound (cu_rhs s) None` term, and the `alloc_chain` bounds
with the new caps, discharging `cycle_bound <state> … <= init_cycle_bound`
from reachability (trajectories from `init`) + `cycle_bound_step_mono`.
Rework `CUGlobal` (`gcb_*`/link bounds) and any `CU*` lemma discharging
the old forms. Pinned law statements unchanged (`global_cycle_bound` is
a `Definition`).
**Tests:** `dune build` green; proof-strategy Phase 1 before proof work.
**Docs:** signature headers updated.

### S3: `sig_state` / `progress_sig` alignment [ ]

**Code:** add `sig_state` (Definition over held-input `iter`) +
`sig_state_iter` + derived `progress_sig` (`LeadsTo`, bound
`cycle_bound` at start state, trigger at cycle 0) to `RhsShapeSig`
(held `Some lhs`), `ChannelResponder` (held `r`), and `ChannelBody`
(PQ-based, alongside `pprogress`). `ReducerSig` already has both;
`LoaderSig` keeps feed + joint variants.
**Tests:** `dune build` green (additive derived lemmas only).
**Docs:** headers updated.

### S4: Docs [ ]

**Code:** `docs/cu-signatures.md` only if binders changed (expected:
none); `docs/design.md` gains the canonical latency-template decision.
**Tests:** `dune build` + `dune build @doc` green, zero
`Admitted`/`Admit`/`Abort`.
**Docs:** as above. Last commit carries `Closes #104`.
