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

### S1: Remove `rc_cell_bits`; add `ChannelWidth.size_pos` [x]

**Code:** `src/Arch/Allocator.v`: delete `RegionCfg.rc_cell_bits` (parameter,
doc, example) — `RegionCfg` survives on `rc_lo`/`rc_hi`.
`src/Arch/ChannelSig.v`: add `Parameter size_pos : forall (r : p.R),
0 < size r` to `ChannelWidth`; derive `transfer_cycles_pos` from
`size_pos` + `width_pos` via `transfer_cycles_covers`.
**Tests:** `dune build` green; grep confirms no `rc_cell_bits` references.
**Docs:** `RegionCfg`/`ChannelWidth` headers updated.

### S2: `init_cycle_bound` unification + consumption in `global_cycle_bound` (proof-bearing) [x]

#### Proof Plan (synthesized from Phase 1 analyses 1–4, 2026-12-29)

**Decision (user):** strengthen `well_configured` (entry premise) rather
than add a premise to pinned laws or use state-universal caps; cap
shapes **total** over both port inputs. All four analysts found the
original discharge unprovable: `well_configured`/`rep_inv_phase` never
imply `cu_alloc`/`cu_stor`/`cu_rhs` are `init`-reachable (countermodel:
quiescent non-`init` state with large `cycle_bound` satisfies all laws).
`PS` has no `global_cycle_bound` term — no summand added; the total
`cycle_bound_init` still covers the save shape.

- **Wave 0 — signatures (parallel, disjoint files).** In each Sig add
  `init_cycle_bound : nat` + total `cycle_bound_init`
  (`AllocatorSig`: `forall ar fr`; `ActivePairsStorageSig`:
  `forall gr sr`; `RhsShapeSig`: `cycle_bound init None <= cap` only),
  an `Inductive reachable` (step-closure from `init`; fallback:
  existential over `n` + input function if `Inductive` inside a
  `Module Type` fails), and derived `cycle_bound_reachable_le`
  (induction on the derivation; base `cycle_bound_init`, step
  `cycle_bound_step_mono`). `RhsShapeSig`: replace
  `cycle_bound_step_le` by total `cycle_bound_step_mono`; keep
  `cycle_bound_some_le_none`; fix the one `InfraStayProg.v` consumer.
- **Wave 1 — `Core.v`.** Define `parts_reachable s := Alloc.reachable
  (cu_alloc s) /\ Stor.reachable (cu_stor s) /\ Rhs.reachable (cu_rhs s)`;
  prove `parts_reachable_step` (case analysis on `cu_drive`/`cu_step`
  via the `cu_step_*` projection lemmas: carried parts reflexivity,
  stepped parts `reachable_step`). Append one trailing
  `parts_reachable s` conjunct to **every** `well_configured` arm
  (statements of `unit_progress` etc. unchanged — premise definition
  strengthened). Rewrite `global_cycle_bound` with constants:
  `Stor.init_cycle_bound`, `Rhs.init_cycle_bound`,
  `Rhs.max_agents * (Alloc.init_cycle_bound + 4)`, two
  `Alloc.init_cycle_bound`; keep `alloc_worst_bound`/`alloc_chain`
  Definitions (tight lemmas still use them).
- **Wave 2 — `CUHelpers.v` then `CUGlobal.v`.** `gcb_PG`/`gcb_Rhs`/
  `gcb_PA`/`gcb_PF` become the constants; link `Hn'` closures discharge
  via `cycle_bound_reachable_le` (destructed from the strengthened
  `well_configured`) + one step-mono where the entry state is stepped
  (`PG.Rp.step`); keep `at_*` PF carries; `unit_progress_sig` assembly
  collapses to `lia` on constants. Every `wc_reestablish` call site:
  add a `parts_reachable s1` preservation assert before the tactic
  (`wc_close` closes it by `assumption`); every positional
  `destruct Hwc ...` gains a trailing binding for the new conjunct.
- **Wave 3 — `CU*` files (parallel, disjoint).** Final discharges:
  replace `alloc_chain_mono`/`eq` chains with
  `cycle_bound_reachable_le` + `lia`; tight lemmas keep statements.
  `CUIdle.Hgcb` becomes `reflexivity`; `CUSave` unchanged.
  `MakeComputeUnit.v`/`ComputeUnitImpl.v` last (pinned statements
  untouched; they now supply reachability from the strengthened
  `well_configured`).
- **Rejected alternatives:** state-universal caps (stronger instance
  obligation, user declined); `parts_cb_caps` as separate premise
  (no top-level source — `MakeComputeUnit.unit_progress` takes
  `Core.well_configured` directly); deriving reachability from
  `rep_inv` (analysts 2/4: `rep_inv_phase` trajectories start from
  arbitrary entry states); per-port fixed-shape caps (user chose total).
- **Gate:** `dune build` green at each wave boundary; zero
  `Admitted`/`Admit`/`Abort`; pinned law statements verbatim
  (`unit_progress`, `one_step_soundness`, `inv_preservation`,
  `rep_inv`, `global_cycle_bound` shape).

**Code:** (as above; replaces the earlier S2 sketch.)
**Tests:** `dune build` green; proof-strategy Phase 1 done
(`tasks/proof_notes/104/S2/analysis-{1,2,3,4}.md`).
**Docs:** signature headers updated.

### S3: `sig_state` / `progress_sig` alignment [x]

**Code:** add `sig_state` (Definition over held-input `iter`) +
`sig_state_iter` + derived `progress_sig` (`LeadsTo`, bound
`cycle_bound` at start state, trigger at cycle 0) to `RhsShapeSig`
(held `Some lhs`), `ChannelResponder` (held `r`), and `ChannelBody`
(PQ-based, alongside `pprogress`). `ReducerSig` already has both;
`LoaderSig` keeps feed + joint variants.
**Review correction (104-review):** the `ChannelBody` item was
pre-satisfied via `ChannelSig` / `MakeChannelSig` (PQ-based
`sig_state` / `progress_sig` already present, no code change). The
actual S3 work was `RhsShapeSig`, `ChannelResponder`, and the four
`Make*Responder` adapters; the four adapters' duplicated
`sig_state` trios were then consolidated into the single generic
`ResponderSigState` functor (via `ResponderShape`) per review
Finding 1.
**Tests:** `dune build` green (additive derived lemmas only).
**Docs:** headers updated.

### S4: Docs [x]

**Code:** `docs/cu-signatures.md` only if binders changed (expected:
none); `docs/design.md` gains the canonical latency-template decision.
**Tests:** `dune build` + `dune build @doc` green, zero
`Admitted`/`Admit`/`Abort`.
**Docs:** as above. Last commit carries `Closes #104`.
