# Detailed plan — #98: whole-`Arch` proof dedup, generalization, simplification

Hub issue: #98. Adopted sub-issues: #85, #86, #87, #88, #89, #90, #83.
Branch: `feature/98-arch-dedup`. One feature branch, one merge to `dev`.

## Context (read first)

`src/Arch/` is ~51,600 lines with ~830 lemmas. Baseline (2026-12-28):
`dune build` green on `dev` (`317b5e1`); zero `Admitted`/`admit`/`Abort`
in `src/Arch/`. Largest files: `InfraBridge.v` (6,366), `Memory.v`
(6,197), `ComputeUnitProto.v` (4,121), `Core.v` (2,825). ~40 lemma names
already occur in more than one file. Clone families known a priori:
`*_stay` (idle/get/prepare/reduce/alloc/free/apply/save), `wiring_*` per
component (`wiring_generic` already exists in `Core.v`), `*_traj_S` /
`*_traj_cb_decreasing` per channel (PG/PA/PS/PF), `unit_progress_*`
family, trajectory-bridge lemmas.

## Pinning rule (user-confirmed, overrides "statement changes allowed")

Immutable statements — any change stops work and escalates:

- All of `ComputeUnitSig` (`src/Arch/ComputeUnit.v:150`): `t`, `init`,
  `step`, `status`, `has_reducible_pair`, `completed_reduction`,
  `global_cycle_bound`, `rep_inv`, `well_configured`, `unit_progress`
  (line 258), `one_step_soundness` (line 276), `inv_preservation`
  (line 292).
- `MakeComputeUnit.unit_progress` / `one_step_soundness`.
- `Core`'s `rep_inv` / `well_configured` / `global_cycle_bound`.

Phase lemmas, `*_stay`, `*_traj_*`, entry, wiring, and bridge lemmas are
free to restate/generalize. Before S1, snapshot `Print Assumptions`
(`rocq_assumptions`) for `MakeComputeUnitImpl`'s `unit_progress`,
`one_step_soundness`, `inv_preservation` into
`tasks/proof_notes/98/pinned_assumptions.txt`; diff after every subtask.

## Execution rules

- Fresh subagent per subtask (model `litellm/Muse-Glimmer-1.5-30B-NVFP4`);
  parent verifies and ingests the structured report.
- All `.v` work via rocq-mcp (`rocq_start`/`rocq_check`/`rocq_step_multi`/
  `rocq_query`/`rocq_toc`/`rocq_assumptions`); `dune build` is the final
  gate, never the debugger. `rocq_health` once per session (done:
  Rocq 9.3.0, pyrocq-server 0.2.0).
- Green build (`dune build`) per subtask; no `Admitted` left uncommitted.
- A scheme is kept only if it has >= 3 real instances.
- `CoreSig`/`MakeCore` are `Definition`s (not `Parameter`s): convertibility
  catches one-copy edits — until S2 unifies them, every `Core.v` change is
  applied byte-identically to both copies.
- Pre-existing dirty `src/LambdaCalculus/Lambda_to_IN.md` and untracked
  scratch (`ScratchSimple.v`, `tasks/clash_analysis/`, old
  `tasks/proof_notes/{65,76,92}/`) must never be committed by this hub.

## Subtasks

### S1: Inventory and baseline [done]

**Result (2026-12-28):** `tasks/proof_notes/98/inventory.md` (371 lines,
untracked) + `pinned_assumptions.txt`. 57 files, 51,600 lines, 892
lemma-like entries; 80 duplicate names (most are `Infra.v` delegates /
`MakeComputeUnit` aliases — genuine clones are functor-local + `CoreSig`
vs `MakeCore`); 0 `Admitted`/`REFAC-DISABLED`; `INet`→`Arch` deps: none.
Pinned laws: only genuine stdlib axiom is `Classical_Prop.classic`.
`dune build` green, `rocqchk` green (12m7s, 101 modules).

**Code:** No `.v` changes. Produce `tasks/proof_notes/98/inventory.md`
(untracked scratch, per convention).
**Tests:** `dune build` green (already baseline-verified); `rocqchk` run
once here and recorded.
**Docs:** None (scratch report only).

**Spec:**
- `rocq_toc` every `src/Arch/*.v`; record lemma counts per file.
- Duplicate-name inventory (names in >1 file) with file:line for each.
- Near-duplicate proof-body scan: group lemmas by tactic-sequence
  skeleton (e.g. `intros; simpl; ...`) and list clone families with
  estimated line counts.
- `Search` (via `rocq_query`) each suspected stdlib-shaped lemma against
  Stdlib; record hits.
- `REFAC-DISABLED` registry scan; layering scan (`Require` audit: `INet`
  must not depend on `Arch`).
- Snapshot pinned-law assumptions (see Pinning rule above).
- Output: ranked candidate list feeding S3–S12, each with estimated
  saving, statement-change? (yes/no), and risk.

### S2: `CoreSig`/`MakeCore` single-source decision [done]

**Result (2026-12-28, `53ec31e`):** implemented, not audit-only. The 48
shared definition bodies (41 `Definition` + 6 `Fixpoint` + `Parameter
init`) were code-identical in both copies; a new `CoreDefs` functor
(`Core.v:91`) holds them once and both `CoreSig` and `MakeCore` `Include`
it. `Core.v`: 2,825 → 2,333 lines; `dune build` green; pinned-law
assumption lists byte-identical to the S1 snapshot.

**Code:** `src/Arch/Core.v` only (both copies, byte-identically, if the
decision keeps two copies).
**Tests:** `dune build` green; pinned-law assumption diff clean.
**Docs:** rocqdoc comment on the chosen mechanism.

**Spec:**
- Investigate why two copies exist (see `Core.v` header, `CoreSig` at
  line 88): a functor application cannot be used as a module type, so
  `CoreSig` is the explicit interface and `MakeCore` the implementation.
- Decide: (a) keep two copies, (b) define `MakeCore` once and alias, or
  (c) parameterize sub-functors on `CoreSig` only. Record the decision
  and rationale in the commit message and S1's inventory follow-up.
- Implement only if the mechanism is mechanical and check time does not
  regress; otherwise record "keep two copies, byte-identical discipline"
  and close S2 as an audit with no code change. Do not merge a
  half-unification.

### S3: Stay-lemma scheme (#86) [done]

**Result (2026-12-28, `6dedbe0`, Closes #86):** `Util.stay_scheme`
(phase-parameterized, polymorphic over `T Phase Proto Q L`) replaces
8 trajectory stay proofs (prepare/reduce/apply/get/alloc1/alloc2 alias/
free1/free2), statements verbatim. `rep_inv_phase` stays heterogeneous
and kept; `free1_stay`/`free2_stay` consolidated into one `free_stay`
helper. Net −177 lines; `dune build` green; pinned diff clean.

**Code:** `src/Arch/InfraBridge.v`, `src/Arch/InfraStayProg.v`, and the
`CU*.v` phase files as needed.
**Tests:** All existing stay lemmas re-derived as instances; `dune build`
green; pinned diff clean.
**Docs:** rocqdoc on the scheme lemma stating the phase predicate it
generalizes.

**Spec:**
- Generalize `idle_stay`, `get_stay`, `prepare_stay`, `reduce_stay`,
  alloc/free/apply/save stay lemmas into one phase-parameterized lemma
  (phase predicate + per-phase window condition), keeping the scheme
  only if >= 3 instances are genuine.
- Delete the clones; keep thin instance wrappers only where the
  statement is needed verbatim by a consumer.
- `Closes #86` in the last commit of this subtask.

### S4: Progress-lemma scheme (#87) [done]

**Result (2026-12-28, `fee4e4c`, Closes #87):** the free-tail shape was
the only genuine common one. `CUHelpers.free2_suffix`/`free1_suffix`
single-source the PF trajectory + quiescence carry-through; CtlFree1/
CtlFree2 are direct instances, CtlApply and `reduce_suffix_tight` reach
them after their first leg, `unit_progress_CtlReduce`'s duplicate
~260-line proof deleted. CtlIdle/Get/Prepare/Alloc/Save keep distinct
tight suffixes (no common shape). Net −603 lines; all statements
verbatim; pinned diff clean (FNV-1a hashes match S1 snapshot).

**Code:** `src/Arch/CUGlobal.v`, `src/Arch/InfraProgress.v`,
`src/Arch/MakeComputeUnit.v`.
**Tests:** `unit_progress` (pinned) still proved; `dune build` green;
pinned diff clean.
**Docs:** rocqdoc on the scheme stating the bound decomposition.

**Spec:**
- Unify the `unit_progress_*` family (one per controller phase) into a
  scheme parameterized by phase + phase bound, with `unit_progress`
  assembled from it.
- Do not weaken any phase bound; the global bound decomposition must
  still sum to `global_cycle_bound`.

### S5: Bridge-lemma scheme (#88) [done]

**Result (2026-12-28, `0d5a286`, Closes #88):** `JointTraj` module type +
`JointTrajBridge` functor in `ChannelSig.v`; the five joint-state vs `PQ`
trajectory bridges (get/alloc/free) are instances via `GetJoint`/
`AllocJoint`/`FreeJoint` bundles. Net +199 lines (scheme + bundles cost
more than the deleted inductions). `dune build` + `rocqchk` green;
pinned diff clean.

**Process note:** the Alloc/Free instance proofs were initially iterated
with `dune build <file>.vo` (a deviation from the rocq-mcp-only rule);
they were re-derived interactively via `rocq_start`/`rocq_check`
(`proof_finished: true`) before acceptance. Future subtask prompts must
name `dune build <file>.vo` iteration as a hard violation.

**Code:** `src/Arch/InfraBridge.v` (primary), `src/Arch/Infra.v`.
**Tests:** All bridge consumers still compile; `dune build` green.
**Docs:** rocqdoc on the scheme.

**Spec:**
- Unify the 9+ trajectory-bridge lemmas (joint-state vs live-responder
  trajectory correspondence) into one scheme over the channel functor
  parameter; keep instances only where the statement differs in
  substance.

### S6: Bounded-first-witness + monotonicity (#85) [done]

**Result (2026-12-28, `0be2de1`, Closes #85):** `Util.first_true_or_all_false`,
`bounded_first_witness`, `traj_fst_mono`, `traj_snd_mono`, `leb_mono`;
`first_true`/`first_true_dec` deleted from `InfraGet`/`InfraStayProg`/`Infra`.
Net −71 lines (scheme cost +135, consumers −206). All proofs developed
interactively via rocq-mcp (compliance confirmed).

**Accepted pinned-assumption delta:** `unit_progress` now depends on two
fewer functor parameters (`Processor.done_sticky`, `Reducer.done_sticky`)
— a strengthening, since the old monotonicity argument needed them.
`one_step_soundness`/`inv_preservation` byte-identical. S13's audit must
expect exactly this delta vs the S1 snapshot.

**Code:** `src/Arch/Util.v` plus consumers of `first_true` / `*_mono`.
**Tests:** `dune build` green; no statement of a pinned law touched.
**Docs:** rocqdoc on the new first-witness lemma.

**Spec:**
- Replace ad-hoc `first_true` uses with one bounded-first-witness lemma
  (existence of a least witness below a bound, with the witness
  property and all smaller indices failing it).
- Unify the `*_mono` lemmas (trajectory monotonicity) into instances of
  one scheme over the trajectory function.

### S7: Shared trace-step lemma (#84) [done]

**Result (2026-12-28, `4b4b737`):** `iter_step`, `iter_add2`, `iter_add3`
added to `Util.v`; 106 `iter_S`+`iter_comm` sites across 19 files migrated
plus `iter_add` chains. Net −93 lines in `src/Arch`; `dune build` green;
pinned-law assumption lists identical to the S1 snapshot. `Util.iter`
itself untouched.

**Code:** `src/Arch/Util.v` plus consumers.
**Tests:** `dune build` green.
**Docs:** rocqdoc on the trace-step lemma.

**Spec:**
- Dedup the repeated `iter_S` / `iter_comm` / `iter_add` unfolding
  patterns into one shared trace-step lemma (and `iter` commutation
  helpers where the shape repeats >= 3 times). This subtask precedes
  S4/S8 because they consume it.

### S8: Channel trajectory scheme [done]

**Result (2026-12-28, `ee69211`):** `ChannelHandshake` + `ChannelProgress.pprogress`
in `ChannelSig.v` replace the four ~300-line duplicated `pprogress` proofs
(Get/Alloc/Save/Free handshake bundles in `ComputeUnitProto.v`). `*_traj_S`
proofs now delegate to the S5 `JointTraj` bundles; dead `save_traj_S`
deleted. Net −625 lines; `dune build` green; pinned diff = S6 delta only.

**Code:** `src/Arch/ChannelSig.v`, `src/Arch/ComputeUnitProto.v`
(`ProtoGet`/`ProtoAlloc`/`ProtoSave`/`ProtoFree`).
**Tests:** `dune build` green; channel progress laws unchanged.
**Docs:** rocqdoc on the `ChannelBody`-level scheme.

**Spec:**
- Lift the `*_traj_S` and `*_traj_cb_decreasing` proofs into one
  `ChannelBody`-level lemma parameterized by the channel instance;
  delete the four per-channel copies.
- Keep any channel-specific refinement (e.g. `ProtoAlloc` first-`Done`
  minimality) as a separate lemma on top of the scheme.

### S9: `Memory.v` hotspot [done]

**Result (2026-12-28, `c39973f`):** qualified ambiguous `Agent` import;
`nodup_inrange_tail`/`nodup_inrange_cons`/`dealloc_guard_props` scheme
for the 4 alloc/dealloc `*_pres_wf` lemmas; `Nat.eqb_refl` batching.
Net −31 lines; no check-time regression (file was never slow).
Pinned diff = S6 delta only.

**Code:** `src/Arch/Memory.v` (6,197 lines).
**Tests:** `rocq_compile_file` timing before/after; `dune build` green.
**Docs:** rocqdoc fixes found along the way.

**Spec:**
- Baseline timing first. Apply only S1-flagged dedup/golf wins;
  prefer stdlib lemma replacements verified mechanically with
  `rocq_step_multi` before flagging.
- Keep only changes that improve check time or clarity without
  regressing the other axis (golf rules).

### S10: `InfraBridge.v` hotspot [done]

**Result (2026-12-28, `78a97e4`):** `rep_inv_wf` single-sourced via a new
`CoreSig` Parameter (additive; `InfraBridge` delegates to `Core.rep_inv_wf`);
local `iter_S` deleted, sites migrated to `Util.iter_step`. Net −1 line —
honest small cleanup: the remaining mass is heterogeneous `rep_inv_phase`
entry proofs with no genuine scheme instance. Pinned diff = S6 delta only.

**Code:** `src/Arch/InfraBridge.v` (6,366 lines).
**Tests:** `dune build` green; pinned diff clean.
**Docs:** rocqdoc fixes found along the way.

**Spec:**
- Apply the S3/S5 schemes to the remaining entry/stay/wiring lemmas in
  this file; delete superseded clones (the #65 review already removed
  one dead `*_entry_same` chain — do not resurrect it).
- Any remaining duplicate `rep_inv_wf`-style helpers: consolidate.

### S11: `ComputeUnitProto.v` hotspot [done]

**Result (2026-12-28, `5d8bf0b`):** a first `Include`-based responder
functor broke downstream transparency and was reverted; replaced by a
standalone generic `snapshot_out_correct` lemma unifying the three
snapshot responders (`Alloc`/`Get`/`Save`). Net −11 lines (the generic
proof lives once; adapters keep local `Hcorr`/`Hstable` extraction).
Pinned diff = S6 delta only; `MemoryBridge` untouched.

**Code:** `src/Arch/ComputeUnitProto.v` (4,121 lines).
**Tests:** `dune build` green.
**Docs:** rocqdoc fixes found along the way.

**Spec:**
- Dedup requester/responder adapter boilerplate (`Make*Requester`,
  `Make*Responder`) flagged by S1; unify the seam-adapter pattern if
  S1 found a genuine common shape.
- Do not touch `MemoryBridge` semantics; `transport_wr` must keep the
  `match D_eq in _ = X return X with eq_refl => d end` form.

### S12: Measured golf pass [done]

**Result (2026-12-28, `8654506`):** `joint_wiring_generic` in `MakeCore`
replaces the five `joint_wiring_*` proofs (statements verbatim); dead
`Util.firstn_nil` deleted (exact stdlib hit). `sig_state_iter`/
`progress_sig` clones rejected (already 3–5 lines). Net −190 lines;
pinned diff = S6 delta only.

**Code:** Any remaining hotspot file flagged by S1.
**Tests:** Timing before/after per proof; keep only improvements.
**Docs:** None beyond rocqdoc fixes.

**Spec:**
- One golf pass per proof: explore with `rocq_start` +
  `rocq_step_multi` (standard tactics / stdlib lemmas), apply the
  winner, re-measure, keep only if an axis improves without regressing
  another. Record kept/rejected in the commit message.
- Statement changes here are forbidden (this is pure golf; S3–S8 own
  generalization).

### S13: Close-out [done]

**Result (2026-12-28):** Quality gate green on the final tree:
`dune build` (1m43s, exit 0, pre-existing deprecation warnings only),
`rocqchk -R _build/default/src LamaGraph $MODS` (exit 0, 12m53s,
"Modules were successfully checked"), `dune build @doc` (exit 0, 2s).
Axiom audit (position-based `Print Assumptions` in `ComputeUnitImpl.v`,
re-run after the S13 fix): exactly the S6 delta — `unit_progress` 118
names (pinned 120 minus `Processor.done_sticky` + `Reducer.done_sticky`);
`one_step_soundness` 130 and `inv_preservation` 125 byte-identical to
`tasks/proof_notes/98/pinned_assumptions.txt`; only genuine axiom
`Classical_Prop.classic`. Zero `Admitted`/`admit`/`Abort` in
`src/Arch/`; `grep -rn REFAC-DISABLED src/` clean.
Whole-diff review: one finding — `Util.iter_add3` (added in S7, last
consumer removed by S4) was dead; deleted in `64bf84a`, verified via
`rocq_compile_file` mode=check. No other findings (pinned statements
untouched: `ComputeUnit.v`/`ComputeUnitImpl.v`/`MakeComputeUnit.v`
unchanged; `Core` pinned definitions single-sourced byte-identically
in `CoreDefs`; `INet` untouched). `docs/cu-signatures.md` needs no
update: `CoreSig`'s binder list is unchanged (S10 added only the
internal `rep_inv_wf` Parameter, which the diagram does not show).
Sub-issue disposition: #85–#88 closed by their subtask commits (in
`Closes` lines; GitHub closes them on the `dev → main` release merge).
#89 left open — S8 covers `pprogress`, S11 covers snapshot responders,
but no `progress`-transfer or `pcorrect` scheme exists (evidence
comment on #89). #90 and #83 left open as separate LTL feature work
(the hub diff touches no `Ltl.v`; `Wait` is pre-existing on `dev` from
90-S1…S3). No `Closes #98` line: #98 stays open as the tracker for
#89/#90/#83; the parent merges this branch to `dev` after verifying
the S13 report.

**Code:** Dead-code deletions only, if any.
**Tests:** Quality gate: `dune build`, `rocqchk`, `dune build @doc`;
zero `Admitted` in `src/Arch/`; pinned-law assumption diff vs S1
snapshot; `grep -rn REFAC-DISABLED src/Arch` clean or registered.
**Docs:** Update `docs/cu-signatures.md` if any signature changed;
update `tasks/global_plan.md` hub status.

**Spec:**
- Full code-review pass over the hub diff (checklist: correctness,
  statements, proof best practices, duplication, layering, dead code).
- Fix findings in follow-up commits; iterate to zero.
- Merge `feature/98-arch-dedup` to `dev`; last commit carries
  `Closes #98` (sub-issues already closed by their own commits).
