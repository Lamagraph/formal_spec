# Detailed plan — task #65: guardrail proofs (`one_step_soundness` + `ComputeUnitSig` packaging)

**Feature branch:** `feature/65-guardrail-complete` (from `dev` after #70
merges; #70 first per `tasks/global_plan.md`).
**Commit convention:** `feat(65-S<n>): …`; the last subtask's commit carries
`Closes #65` as a standalone line.
**Prerequisite state:** `cu_step` drives the parts, `unit_progress` is
proved in `MakeComputeUnit` (with `Hrhs_total`/`Hppair` premises), and
`inv_preservation` is proved in `InfraBridge.v:722` — but **vacuously**:
`Core.rep_inv s N := well_formed ctx.A (sys_arity reducer_cfg.S) N` does
not mention `s`, so the proof is `exists N; exact Href`. #65's remaining
work is exactly what the stale comments in `InfraBridge.v:714-719` and
`ComputeUnit.v:210-217` anticipate: a real representation invariant, and
the soundness law on top of it.

## Goal

1. Strengthen `rep_inv` to relate the composite state `s` to the abstract
   net `N` (memory represents `N` under the encoding; storage holds
   exactly `N`'s active pairs; allocator consistent with the live agents).
2. Re-prove `inv_preservation` (and its `Ltl.Always` corollary
   `inv_preservation_sig`) for the strengthened invariant, per phase.
3. Prove `one_step_soundness`: a completed reduction from a state
   representing `N` with a reducible pair ends in a state representing
   `N'` with `Step.step ctx.A reducer_cfg.S N N'`.
4. Package a real `ComputeUnitSig` implementation (new functor
   discharging all three core laws + `init`).

## Acceptance status (from the issue body)

- [x] `cu_state` carries protocol-local state (done in #57/#92).
- [x] `cu_step` drives the active part via the `Proto*` channels (done).
- [x] `unit_progress` proved (done, modulo the premise gap in 65-S5).
- [ ] `one_step_soundness` proved — **this plan**.
- [ ] Real `ComputeUnitSig` implementation packaged — **this plan**.
- [ ] Build green; zero `Admitted`; `rocqchk` clean — gate, every subtask.

## Grounding (verified on `dev` @ `b034daa`)

- `src/Arch/ComputeUnit.v:144-279` — `Module Type ComputeUnitSig`:
  `Parameter`s `t`, `init`, `step`, `status`, `has_reducible_pair`,
  `completed_reduction`, `global_cycle_bound`, `rep_inv`,
  `well_configured`, `unit_progress`, `one_step_soundness`,
  `inv_preservation`. `one_step_soundness` (lines 266-269):
  ```coq
  forall (s s' : t) (N : Net ctx.A),
    rep_inv s N -> has_reducible_pair s -> completed_reduction s s' ->
    exists (N' : Net ctx.A) (w : Step.step ctx.A reducer_cfg.S N N'),
      rep_inv s' N'.
  ```
- `src/Arch/Core.v:169-170` and `:758-759` (both `CoreSig` and `MakeCore`
  copies) — `Definition rep_inv (s : t) (N : Net ctx.A) : Prop :=
  well_formed ctx.A (sys_arity (reducer_cfg.S)) N.` No proof consumes
  `rep_inv`'s content (`Infra.v`/`InfraBridge.v`/`InfraAlloc.v` only
  alias it), so strengthening it breaks no existing proof except
  `InfraBridge.inv_preservation`/`inv_preservation_sig`, which 65-S2
  re-proves.
- `src/Arch/InfraBridge.v:722-727` — current `inv_preservation` proof
  `exists N; exact Href` (vacuous, see above).
- `src/Arch/MakeComputeUnit.v:590` — `unit_progress` takes extra
  premises `(Hrhs_total : forall lhs, exists info, Rhs.rhs_map lhs = Some
  info)` and `(Hppair : forall j, Loader.out (iter Loader.step j
  (cu_load s)) <> None -> exists pa1 pa2, Loader.out ... = Some (PPair
  ctx.A ctx.P pa1 pa2))`. The signature's `unit_progress` has neither.
- `src/Arch/Core.v:122-124` — `completed_reduction s s' := cu_ctl s' =
  CtlIdle /\ s <> s'`. The controller is forward-only except the
  `CtlIdle -> CtlGet` reset, so a distinct `CtlIdle` endpoint forces one
  full pipeline traversal (the 65-S3 pipeline lemma).
- Part laws available (grounded): `ReducerSig.result_nodes` /
  `result_rewire` (`Reducer.v:286`); `ReductionResultProcessorSig.nodes_written`,
  `encode_correct`, `boundary_pairs_saved`, `no_fabrication`
  (`ReductionResultProcessor.v:377-423`); `MemSig.ryw` /
  `write_correct` / `write_local` (`Mem.v:368-404`, `222-227`);
  `AllocatorSig.corr_alloc` / `corr_free` / `cycle_bound_*` (bounds are
  target/size-uniform where needed); `LoaderSig.prepare_correct` /
  `prepare_oriented` (reader level only — **no law links `Loader.out`
  to the represented net**, which is why the `Hppair` bridge in 65-S5
  needs a decision).
- `INet.Rewrite.step_intro` / `raw_splice_wf` (per the issue body) —
  confirm exact signatures with `rocq_query` in 65-S3 before proving.

## Open design decisions (settle before 65-S1 / 65-S5)

- **D1 — Shape of the strengthened `rep_inv`.** Mid-pipeline states do
  not represent any single net under the naive three-conjunct form
  (after `CtlGet` the pair is popped from storage; after `CtlApply` the
  memory holds the new net while storage still holds the old active
  pairs). Candidates: (a) **phase-indexed** `rep_inv` — per-phase
  conjuncts, like `well_configured` (storage = active pairs of `N`
  minus the in-flight pair in `CtlGet`/`CtlPrepare`/`CtlAlloc`/
  `CtlReduce`; memory = spliced net in `CtlApply`/`CtlFree*`/`CtlSave`,
  storage catches up at `CtlSave`); (b) a single `rep_inv` carrying an
  explicit in-flight pair + pre/post-splice flag. (a) is recommended:
  it mirrors the existing `well_configured` pattern and the per-phase
  `CU*` proofs already carry phase-specific facts. **Decision needed
  from the user.**
- **D2 — `unit_progress` premise bridge for packaging.** Options:
  (i) add `rhs_map_total` to `RhsShapeSig` and a first-output `PPair`
  law to `LoaderSig` (part-contract additions; packaging discharges
  `Hrhs_total`/`Hppair` from them); (ii) strengthen
  `ComputeUnitSig.unit_progress` with the two premises (weakens the
  guardrail's clean form); (iii) derive `Hppair` from the strengthened
  `rep_inv` + a new loader-correctness law linking `Loader.out` to the
  represented net. (i) is recommended (keeps the signature's law
  unchanged, puts the assumptions where they belong — on the parts).
  **Decision needed from the user.**

---

### 65-S1: Strengthen `rep_inv` (definition only)

**Code:** `src/Arch/Core.v` — both copies (`CoreSig` line ~169 and
`MakeCore` line ~758): replace the `well_formed`-only body with the
strengthened, phase-indexed definition (exact conjuncts per D1).
`Infra.v` / `InfraBridge.v` / `InfraAlloc.v` aliases need no change
(they alias `Core.rep_inv`). `InfraBridge.inv_preservation` /
`inv_preservation_sig` will break — leave them for 65-S2 (commit 65-S1
must still build: see Spec).

**Tests:** `dune build` green. If the vacuous `inv_preservation` proofs
break, bridge them in 65-S1 with a *temporary* proof only if the
definition change is purely additive (e.g. keep `well_formed N` as one
conjunct and prove preservation of that conjunct only — no: do not
commit a weakened law; instead land 65-S1 and 65-S2's definition half
together if needed, or prove `inv_preservation` for the new definition
in 65-S1 and split the per-phase work into 65-S2). The subtask is
complete when the new `rep_inv` compiles and `inv_preservation` is
proved for it (possibly by reusing the phase lemmas from 65-S2 if the
split forces it — decide at execution, keep one green commit per
subtask).

**Docs:** `rep_inv` comment in both `Core.v` copies: what each phase's
conjuncts assert and why the invariant is phase-indexed; update the
`ComputeUnit.v:210-217` comment to match (it already describes the
target form). Update `InfraBridge.v:714-719` proof-strategy comment in
65-S2, not here.

**Spec:**
- Decide D1 first (user). Then define, e.g. for (a):
  - memory component: the `Mem` contents encode exactly the agents of
    `N` (via `mem` + the encoding, stated with the `Processor` /
    `MemSig` windows available in `MakeCore`'s scope — check what
    windows are in scope; the encoding lives in `ProcessorSig.encode` /
    `enc_nodes`, so state the component in terms of the parts' windows,
    not raw `Mem.mem` decoding, unless a decoding law exists);
  - storage component: `Stor.stored` = the active pairs of `N`
    (pre-splice phases) or of the spliced net (post-`CtlApply`), minus
    the in-flight pair when the controller is past `CtlIdle` and before
    `CtlSave` completes;
  - allocator component: allocated bases are exactly the live agents'
    cells, at oracle sizes (`agent_size` after #70).
- Keep `well_formed ctx.A (sys_arity reducer_cfg.S) N` as a conjunct in
  every phase (it is the part `inv_preservation`'s old proof used).
- No proof in the tree consumes `rep_inv`'s content except the two
  `InfraBridge` lemmas; verify with `grep -rn "rep_inv" src/Arch/` and
  `rocq_query` before editing.

### 65-S2: Re-prove `inv_preservation` (+ `inv_preservation_sig`)

**Code:** `src/Arch/InfraBridge.v` — replace the vacuous proofs of
`inv_preservation` (line 722) and `inv_preservation_sig` (line 745)
with per-phase preservation lemmas (one per controller phase, in
`InfraBridge` or a new `InfraRepInv.v` if the set grows past ~10 lemmas:
decide at execution by size; prefer `InfraBridge` while it fits).
The `Ltl.Always` corollary follows by induction on `k` from the
one-step law (as the current comment sketches).

**Tests:** `dune build` green; `rocq_assumptions` on
`inv_preservation` shows only part-Sig parameters (no `Admitted`).

**Docs:** `InfraBridge.v` proof-strategy comments on both lemmas:
per-phase argument (which component changes at each phase, which
`N'` is chosen, and which part law justifies it — e.g. `MemSig.write_local`
for `CtlApply`, `AllocatorSig.corr_alloc`/`corr_free` for the alloc/free
phases, storage `get_pair`/`save_out` for `CtlGet`/`CtlSave`).

**Spec:**
- For each phase `P` and state `s` in `P` with `rep_inv s N`, show
  `exists N', rep_inv (step s) N'`. Most phases keep `N' = N` (only
  undriven parts change); `CtlApply` is the splice point (choose `N'`
  from the reducer result / `raw_splice`); `CtlSave` restores the
  storage component for `N'`.
- Use the existing per-phase step-evaluation lemmas (`step_*_eval` in
  `InfraBridge`) and the part-preservation lemmas (`CU*` invariants,
  `InfraStepPres`) rather than unfolding `cu_step`.
- `inv_preservation_sig`: induction on `k` using the one-step law
  (`Ltl.Always` unfolds to a per-`k` existential).

### 65-S3: Completed-reduction pipeline lemma + terminal facts

**Code:** `src/Arch/CUGlobal.v` (or a new `CURepInv.v` if the lemmas are
soundness-specific): 
- `completed_reduction_pipeline`: if `completed_reduction s s'` and
  `cu_ctl s = CtlIdle`, then `s' = iter step n s` for some `n` with the
  trajectory passing through every phase in order (reuse the existing
  `at_*` / `link_*` infrastructure and `unit_progress_sig`'s chain —
  do not re-prove the links).
- Terminal facts: at the `CtlIdle` endpoint, the reducer has produced
  a result for a rule `r` of a pair from `N`, and the memory/storage
  components of `rep_inv s' N'` pin `N'` to `raw_splice N a1 a2 r`
  (via `result_nodes`/`result_rewire`, `nodes_written`,
  `boundary_pairs_saved`, `no_fabrication`, `MemSig.ryw`).

**Tests:** `dune build` green. `rocq_query` the exact statements of
`Rewrite.step_intro`, `raw_splice_wf`, `Step.step` before writing the
terminal-facts spec (grounding requirement).

**Docs:** Comments on both lemmas stating the pipeline-forcing argument
(forward-only controller + distinct `CtlIdle` endpoint) and the
terminal-facts chain (which part law gives which conjunct).

**Spec:**
- Pipeline lemma: from `completed_reduction s s'` (`cu_ctl s' =
  CtlIdle`, `s <> s'`) and `cu_ctl s = CtlIdle`, derive that the
  trajectory from `s` to `s'` contains a `CtlGet` step (the only
  successor of `CtlIdle`) and hence the full phase order; reuse
  `CUGlobal.at_*` / `link_*` and the `unit_progress_sig` decomposition
  where possible instead of a fresh rank argument (check `CUHelpers`
  phase-rank lemmas first).
- Terminal facts: at the endpoint, extract the reducer's `result`
  (`Reducer.result`), the rule `r` (`sys_rules cfg.S (pa_label pa1)
  (pa_label pa2) = Some r`), and show the endpoint's memory/storage
  components equal the splice of `N` at that pair.

### 65-S4: `one_step_soundness` assembly

**Code:** `src/Arch/MakeComputeUnit.v` (inside the functor, next to
`unit_progress`) — `Lemma one_step_soundness` with the signature's
exact statement (lines 266-269 of `ComputeUnit.v`), proved from
65-S1/S2/S3: pipeline lemma → terminal facts → `Step.step` witness via
`step_intro` + `raw_splice_wf` → endpoint `rep_inv` (65-S2's
per-phase preservation, iterated).

**Tests:** `dune build` green; `rocq_assumptions` on
`one_step_soundness` shows only part-Sig parameters + stdlib `classic`
(no `Admitted`, no project axioms).

**Docs:** Lemma comment: the soundness argument in one paragraph
(completed reduction forces the pipeline; the terminal state represents
the splice; `step_intro` lifts the splice to `Step.step`).

**Spec:**
- Statement exactly as `ComputeUnitSig.one_step_soundness` (no extra
  premises — unlike `unit_progress`, soundness needs no `Hrhs_total` /
  `Hppair`: the pipeline already ran).
- Proof: destruct `completed_reduction`; apply 65-S3's pipeline lemma;
  iterate 65-S2's `inv_preservation` along the trajectory to transport
  `rep_inv` to the endpoint; finish with the terminal facts and
  `step_intro`.

### 65-S5: `ComputeUnitSig` packaging functor

**Code:** New file `src/Arch/ComputeUnitImpl.v` with
`Module MakeComputeUnitImpl (…same parameters as MakeComputeUnit…) :
ComputeUnitSig …` — instantiates `MakeComputeUnit`, then discharges
every `Parameter`: `t`, `init`, `step`, `status`, `has_reducible_pair`,
`completed_reduction`, `global_cycle_bound`, `rep_inv`,
`well_configured`, `unit_progress` (bridging `Hrhs_total`/`Hppair`
per D2), `one_step_soundness` (65-S4), `inv_preservation` (65-S2).
Wire the new file into `src/dune` (dune discovers `.v` files from the
`rocq.theory` stanzas — verify whether a stanza entry is needed).
Update `MakeComputeUnit.v:95-99` header (it is no longer "not a
`ComputeUnitSig` implementation" — the packaging functor is).

**Tests:** `dune build` green; `rocqchk` clean; zero `Admitted`. The
packaging functor itself is the test: `ComputeUnitSig`'s Parameters
force every law to be supplied with the exact signature.

**Docs:** Module header for `ComputeUnitImpl.v`: the packaging map
(which `MakeComputeUnit` lemma discharges which `Parameter`, how the
premise gap is bridged per D2). `ComputeUnit.v` header: record that the
implementation is `MakeComputeUnitImpl`.

**Spec:**
- D2 decision first (user). Recommended (i): add `rhs_map_total :
  forall lhs, exists info, Rhs.rhs_map lhs = Some info` to
  `RhsShapeSig` and a first-output `PPair` law to `LoaderSig` (state it
  over the loader's entry state: the first `<> None` output of the
  `Loader.step` trajectory is `Some (PPair ctx.A ctx.P pa1 pa2)`);
  discharge both in the packaging functor. Alternative (ii): strengthen
  `ComputeUnitSig.unit_progress` with the premises and pass them
  through. Alternative (iii): derive `Hppair` from the strengthened
  `rep_inv` — needs a new loader-correctness law (none exists today);
  only if (i) is rejected.
- `init`: `MakeComputeUnit.init` (`Inf.init`) is already concrete —
  expose it directly; confirm no packaging module (`S0Of` etc.) is
  still needed (the #92 refactor made the inits part of the parts).
- Last subtask: commit carries `Closes #65`.

## Gate (whole task)

`dune build` green after each subtask; final gate additionally
`rocqchk` and `dune build @doc`. Code review → quality gate → merge to
`dev`.
