# Detailed plan — #103: Port-driven clock/sig-aware MemorySig (one thin word-level storage abstraction; drop MemView)

Scope: `src/Arch/` memory layer only. Reverses the direction of #100 (pure
contents threading) at the user's instruction (see Design Notes). Every
part signature becomes clock/sig-aware: `clk` binder, `step`, outputs,
`cycle_bound`, `progress`, `sig_state`/`progress_sig`, `in_flight`.
Latency is a signature law (`cycle_bound` + `progress_*`), never a config
constant — each `Sig` instance proves its own bound. Build stays green
after every subtask. No `Admitted`/`Admit`/`Abort`. Pinned law
*statements* (`unit_progress`, `one_step_soundness`, `inv_preservation`)
are immutable; their assumption lists legitimately grow (memory laws
appear), so S5 re-baselines instead of applying the "drops only" rule.

Reference shape: `AllocatorSig` (`src/Arch/Allocator.v`) — the alignment
target for every signature touched here. Contents laws carry over
verbatim from `MemSig` (`src/Arch/Mem.v`).

## Locked design

- **One memory signature.** `MemorySig (clk : ClockCfg) (cfg : MemCfg)`
  (cfg carries only `D : Type`): `t`, `mem`, `init`; two-port Mealy
  machine `step : t -> option nat -> option (nat * cfg.D) -> t`,
  `read_out` (raw word, `option cfg.D`), `write_out` (bool);
  `cycle_bound`; `progress_read` / `progress_write`; `sig_state` +
  `progress_read_sig` / `progress_write_sig`; `in_flight_read` /
  `in_flight_write` + consistency/held laws; the six contents laws
  (`read_out_correct`, `write_out_correct`, `write_local`, …) and `ryw`.
  Held-request handshake: a request is held on its port across its
  latency cycles until it completes.
- **`MemView` and `MemSig` are deleted.** No contents-only escape hatch
  remains. Every signature declares its own `t`/`init` (as `AllocatorSig`
  does); `MemView` existed only to de-duplicate two memory abstractions,
  and with one signature that justification disappears.
- **Decode moves out of memory.** Memory stores words and never decodes.
  New `DecodeSig (ctx) (cfg)` wrapper (`Parameter decode : cfg.D ->
  option (PreparedAgent ctx.A ctx.P)`) is a `LoaderSig` binder (module
  types cannot take term binders). `ActivePairsStorageSig` keeps its own
  `decode_pair`; the processor writes raw words.
- **Parts become port-driven.** `LoaderSig` and
  `ReductionResultProcessorSig` step on port inputs (read responses /
  write requests) and thread no `Mem.t` (`rd_state`/`wr_state` gone).
  `prepare` / `apply` stay as logical specifications; `corr_prepare_done`
  / `corr_apply_done` are restated over memory trajectories.
  `ActivePairsStorageSig` takes the clocked `MemorySig` and drives its
  ports internally (read for `get_pair`, write for `save_pair`);
  `corr_get` / `corr_save` relate trajectories.
- **One memory state in the composition.** `cu_state` gains one `cu_mem`
  field; `cu_drive` steps `Mem.step` in `CtlPrepare` (reads) and
  `CtlApply` (writes). The two-copy `rd_state`/`wr_state` equality
  proofs (`seed_load`, `rep_inv_phase` CtlPrepare arm) simplify or
  vanish. A phase-exclusivity invariant (only one part drives memory
  per phase) is stated and preserved.
- **S1 is additive** (new clocked `MemorySig` in `Mem.v`, qualified
  `Mem.MemorySig`, alongside the pure `MemContents.MemorySig`) so the
  build stays green; S6 deletes the old signatures and slims `MemCfg`.
  Until S6, no file may use the unqualified name `MemorySig` ambiguously.

## Subtasks

### S1: Clocked `MemorySig` + `DecodeSig` (additive signature) [done] (b448c44)

**Code:** `src/Arch/Mem.v`: new `Module Type MemorySig (clk : ClockCfg)
(cfg : MemCfg)` carrying `t`/`mem`/`init` + the machine, `cycle_bound`,
`progress_*`, `sig_state` + `progress_*_sig`, `in_flight_*` + laws, six
contents laws, `ryw` — body adapted from `MemSig` (ports/laws verbatim
where possible), latency restated against `cycle_bound` instead of
`cfg.read_lat`/`cfg.write_lat`. `src/Arch/MemContents.v`: new
`Module Type DecodeSig (ctx) (cfg)` (`Parameter decode`). Existing
`MemSig`, `MemView`, pure `MemorySig` untouched.
**Tests:** `dune build` green; the new signature has no instances yet —
verified by build only.
**Docs:** `Mem.v` header rewritten for the clocked signature; `DecodeSig`
doc comment.

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- Final statement: `Mem.MemorySig (clk : ClockCfg) (cfg : MemCfg)` appended
  after `End MemSig` in `src/Arch/Mem.v`; `DecodeSig (ctx) (cfg)` in
  `MemContents.v`. Existing `MemSig`/`MemView`/pure `MemorySig` untouched;
  `MemCfg` not slimmed (S6). Qualified name `Mem.MemorySig` everywhere;
  bare `MemorySig` must still resolve to `MemContents.MemorySig` (grep
  audit + build gate).
- Declaration order: inline `t`/`mem`/`init` Parameters (NOT
  `Include (MemView cfg)` — locked design, S6-ready); `step`/`read_out`/
  `write_out` verbatim; six contents laws verbatim; `cycle_bound :
  t -> option nat -> option (nat * cfg.D) -> nat` + `cycle_bound_step_mono`
  (Allocator form, documented as a restriction); `progress_read` /
  `progress_write` in the specialized MemSig form (request destructed as
  `Some a` / `Some (a, d)`, other port quantified arbitrarily), bounded by
  `cycle_bound s (Some a) win` / `cycle_bound s rin (Some (a, d))` at the
  **entry** state `s`; `sig_state` verbatim; `sig_state_iter` verbatim
  proof; `progress_read_sig` / `progress_write_sig` with the
  **syntactically identical** `cycle_bound` bound in `LeadsTo` and proof
  bodies copied verbatim (`lia` treats the bound as an opaque atom);
  `ryw` verbatim; per port: `in_flight_*` + `_consistent` verbatim, new
  `_held` (other port pinned idle, Allocator form), new
  `idle_*_preserves_quiescence`; `stable_read`/`stable_write` verbatim.
- `DecodeSig`: one `Parameter decode : cfg.D -> option (PreparedAgent
  ctx.A ctx.P)`, no `clk`, no laws.
- Rejected/deferred: `*_uniform` and pure-core mono laws (no memory
  analogue); `quiescent_no_*` (would forbid zero-latency memories — S5
  decision point); `progress_joint` (derived lemma, possibly unneeded
  under phase exclusivity — S5 decision point); general other-port
  `*_held` (stronger than Allocator precedent).
- Proofs: exactly three lemmas, no induction; `Mem.v` and
  `MemContents.v` independent (single worker/file each).

### S2: `LoaderSig` port-driven (proof-bearing) [done] (W1 9e28b7b, W2 ea97a70, W3 2efad3a, W4 14aade7)

**Code:** `src/Arch/ActivePairsLoader.v`: `LoaderSig` takes
`(Mem : Mem.MemorySig clk mem_cfg) (Dec : DecodeSig ctx mem_cfg)`;
`step` consumes read responses; no `Mem.t` in `init`/`state`; `prepare`
stays a logical specification, `corr_prepare_done` restated over memory
trajectories. Thread the binder-type update through `Core.v`,
`MakeComputeUnit.v`, `Infra*.v`, `CU*.v`, `ComputeUnitImpl.v` headers
(and bodies that used `Mem.read`/`decode`/`rd_state`).
**Tests:** `dune build` green after integration; proof-strategy Phase 1
(4 analysts) before any proof work.
**Docs:** `LoaderSig` header updated (port-driven, decode separate).

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- Final statement (frozen): `Module Type LoaderSig (clk) (ctx) (mem_cfg)
  (Mem : Mem.MemorySig clk mem_cfg) (Dec : DecodeSig ctx mem_cfg)`.
  `prepare : (nat -> mem_cfg.D) -> (nat * nat) -> option (PreparedAgent
  * PreparedAgent)` as a `Definition` from `Dec.decode`;
  `prepare_failure`/`prepare_correct`/`prepare_success` derived Lemmas.
  Machine: `init : (nat * nat) -> state`; `step : state -> option
  mem_cfg.D -> state`; Moore `req : state -> option nat`;
  `out`; `fetched_pair`. Feed machinery (Definitions):
  `feed_step c ls := step ls (match req ls with Some a => Some (c a) |
  None => None end)`, `feed_traj c := iter (feed_step c)`.
  `cycle_bound : state -> option mem_cfg.D -> nat` (Parameter) +
  `cycle_bound_step_mono`, `cycle_bound_some_le_none`,
  `init_cycle_bound : nat`, `cycle_bound_init : forall p inp, ...`.
  Req laws (Parameters): `req_init` (`req (init p) = Some (fst p)`),
  `req_consistent` (`out s = None <-> req s <> None`),
  `req_stable_waiting` (`inp = None -> req (step s inp) = req s`);
  `req_none_when_done` derived. `in_flight`/`in_flight_consistent`
  unchanged; `out_stable`/`out_sticky`/`fetched_pair_step` generalized
  over all inputs. `sig_state` over `feed_step` (Definition) +
  `sig_state_iter`/`progress_sig` derived Lemmas.
  `progress` (Parameter, two held-response phases): `forall s d1 d2,
  out s = None -> exists n1 n2, n1 <= cycle_bound s (Some d1) /\
  n2 <= cycle_bound (iter (fun s' => step s' (Some d1)) n1 s) (Some d2)
  /\ out (iter (fun s' => step s' (Some d2)) n2
        (iter (fun s' => step s' (Some d1)) n1 s)) <> None`.
  `corr_prepare` (Parameter, init): `forall p c, exists k,
  k <= 2 * cycle_bound (init p) None /\ match prepare c p with
  Some (pa1, pa2) => out (feed_traj c k (init p)) = Some (PPair ...)
  | None => ... = Some (PFail ...) end`.
  `corr_prepare_done` (Parameter): `out (feed_traj c k (init p)) =
  Some (PPair pa1 pa2) -> prepare c p = Some (pa1, pa2)`.
  **Dropped:** `init_out_ppair` (jointly unsatisfiable with
  `corr_prepare`'s PFail arm — analysis-2 catch), `rd_state`,
  `init_rd_state`, `rd_state_mem_stable`, old `progress`/`corr_*`.
- Composition staging (no `cu_mem` in S2): `cu_drive` `CtlPrepare` arm
  uses `feed_step (fun a => Mem.mem (Processor.wr_state (cu_proc st)) a)`
  (pure `Mem.mem` snapshot — the feed *is* `wr_state`, so
  `prepare_entry` stays provable); `rep_inv_phase` `CtlPrepare` arm
  restated over `iter (feed_step ...) k (Loader.init p)`; `seed_load :=
  Loader.init p`; `init_get_proto` filler := `Processor.wr_state
  (cu_proc st)` (ProtoGet 4-tuple kept — `rd0` is inert). S5 swaps the
  feed source to `Mem.read_out (cu_mem ...)`. `global_cycle_bound` uses
  `2 * Loader.init_cycle_bound`. `Hppair` premises restated conditioned
  on `prepare` success (from `mem_represents_wr0` + entry facts).
- Binder threading: consumers gain `(MemClk : Mem.MemorySig clk mem_cfg)
  (Dec : DecodeSig ctx mem_cfg)`; old pure `Mem` stays for
  `Processor`/`ProtoGet` until S3. `ReductionResultProcessorSig` gains a
  `Dec` binder and `Mem.decode` -> `Dec.decode` (header only in S2).
  `ComputeUnitSig`: `loader : LoaderSig clk ctx mem_cfg MemClk Dec`.
  Every new binder qualified `Mem.MemorySig`.
- Lemma decomposition (order): signature + derived lemmas ->
  `ComputeUnitProto` (`cu_init`/`init_get_proto`/`cu_drive`/`seed_load`)
  -> `Core` (`well_configured`/`rep_inv_phase`/`load_sig`/`wiring_*`) ->
  `InfraGet` (filler) -> `InfraBridge` (`prepare_stay`,
  `prepare_entry` hardest) -> `InfraStayProg` (`prepare_progress`) ->
  `Infra` re-export -> `CUGet`/`CUPrepare`/`CUGlobal`/`CUIdle` ->
  `MakeComputeUnit` -> `ComputeUnitImpl`. Binder-only files any time
  after `Core`. No intermediate green build (one topological pass).
- Rejected: pulling `cu_mem` into S2 (analysis-4) — snapshot feed keeps
  S2 honest without S5's state change; `awaiting` window (redundant
  with `req`); coupled `joint_step` progress (needs `cu_mem`); dropping
  ProtoGet `rd0` (churn, inert filler suffices); `prepare` over `Mem.t`
  (type mismatch with snapshot source).
- Satisfiability of the new law set is unestablished (no instance);
  recorded debt, as in S1.

### S3: `ReductionResultProcessorSig` port-driven (proof-bearing) [done] (W1 9cbd5f6, W2 0cd23d2, W3 b575b07, W4 5818b36; cap law f37e656)

**Code:** `src/Arch/ReductionResultProcessor.v`: takes
`(Mem : Mem.MemorySig clk mem_cfg)`; `step` consumes write inputs;
`wr_state` gone; `apply` stays a logical specification,
`corr_apply_done` restated over memory trajectories;
`step_wr_state_local` / `step_decode_rewire_label` restated over
`Mem.mem` of the stepped memory state. Thread through composition
headers/bodies.
**Tests:** `dune build` green; proof-strategy Phase 1.
**Docs:** signature header updated.

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- Final statement (frozen): `ReductionResultProcessorSig (clk) (ctx)
  (mem_cfg) (MemClk : Mem.MemorySig clk mem_cfg) (Dec : DecodeSig ctx
  mem_cfg) (ap_alloc_cfg) (ap_alloc) (ap_mem_cfg) (ap_mem : MemView)
  (st : ActivePairsStorageSig ...)`. Pure `Mem` binder removed from the
  signature (consumers keep it only for `ProtoGet`). `apply :
  (nat -> mem_cfg.D) -> st.t -> ApplyDesc -> (nat -> mem_cfg.D) * st.t
  * ApplyRes` (Parameter; contents function, not `Mem.t` — only
  `Mem.mem` pointwise is pinned by `Mem` laws). Laws restated over
  `c0`/`c'` + `Dec.decode`; `oom_only_on_save`/`boundary_pairs_saved`/
  `no_fabrication` kept verbatim apart from `wr0`/`wr'` dropping.
  Machine: `init : ApplyDesc -> st.t -> state`; `step : state -> bool
  -> state` (pre-step ack); Moore `wr_req : state -> option (nat *
  mem_cfg.D)`; `done`, `st_state`, `res`. Joint drive (Definitions):
  `joint_step (s, ms) := (step s (MemClk.write_out ms None (wr_req s)),
  MemClk.step ms None (wr_req s))`, `joint_traj := iter joint_step`.
  `wr_req_encode` (joint_traj from init, membership in `encode d`),
  `wr_req_stable_waiting`, `wr_req_none_when_done`, `wr_req_none_stable`,
  `done_res_consistent`, `res_stable`, `done_sticky` (all inputs),
  `init_done_false` (kept, drop `wr0`), `init_st_state`.
  `cycle_bound : state -> bool -> nat` + `cycle_bound_step_mono` +
  `init_cycle_bound` + `cycle_bound_init` (true only). `progress`
  (held `true`, Parameter) + `progress_joint` (Parameter, from any
  `k`: bound `S (cycle_bound (fst (joint_traj ... k)) true) *
  S (write_lat_bound ms0 d)`, `write_lat_bound` = fold max of
  `MemClk.cycle_bound ms0 None (Some aw)` over `encode d`). `sig_state`
  over joint product + `sig_state_iter` derived; `progress_sig`
  derived from `progress_joint`. `corr_apply_done` (Parameter, joint,
  pointwise `MemClk.mem (snd ...) = c'` + `st_state` + `res`);
  `corr_apply` derived; `step_wr_state_local` derived (Mem laws +
  `wr_req_encode`); `step_decode_rewire_label` Parameter (joint).
- `cu_mem` pulled forward into S3: `cu_state` gains `cu_mem :
  MemClk.t`; `cu_init` sets it from the clocked `m0`; `cu_drive`
  `CtlApply` is the `joint_step` pair (pre-step ack); `CtlPrepare`
  feed source becomes `fun a => MemClk.mem (cu_mem st) a`; `seed_proc`
  drops `wr0`; `init_get_proto` filler := `Mem.init`. `mem_represents_wr0`
  generalizes to `mem_represents (c : nat -> mem_cfg.D)`. S5 then only
  drives the read port in `CtlPrepare` + phase-exclusivity invariant.
- Storage `st.t`/`st_state` threading untouched; `cu_stor` not stepped
  in `CtlApply` (pre-existing separation preserved).
- Lemma decomposition (order): signature + derived lemmas ->
  `ComputeUnitProto` (`cu_mem`, `cu_init`, `cu_drive`, `seed_proc`) ->
  `Core` (`mem_represents`, `well_configured` CtlApply
  `in_flight_write` premise, `rep_inv_phase` CtlApply joint pin,
  `proc_sig`/`wiring_*` joint) -> `InfraBridge` (`apply_stay`,
  `corr_apply_done` transfers) -> `InfraStayProg` (`apply_to_free1`
  joint bound) -> `Infra`/`InfraGet` -> `CUGet`/`CUPrepare`/`CUGlobal`/
  `CUIdle`/`CUApply`/`CUAlloc` -> `MakeComputeUnit` ->
  `ComputeUnitImpl`. No intermediate green build (one topological pass).
- Rejected: contents-function ack feed (acks evolve with `Mem.t`);
  `apply` as `Definition`/over `Mem.t`; `wr_req` encode-order law;
  deriving `step_decode_rewire_label` from `Mem` laws (counterexample);
  `cycle_bound` `Definition` from `Mem` (off-by-one / non-monotone);
  `wr_req_consistent` (false in save phase); `init_done_false` drop
  (kept — implementations delay `done`).
- `oom_only_on_save` first conjunct is pre-existing satisfiability debt
  (implementation constraint: OOM save is a true allocator no-op);
  recorded, not fixed in S3. `st_state`/`res` orphan status preserved.

### S4: `ActivePairsStorageSig` drives clocked memory internally (proof-bearing) [done] (W1 2e7e7e6, single pass, dune green)

**Code:** `src/Arch/ActivePairsStorage.v`: binder becomes
`(ApMem : Mem.MemorySig clk ap_mem_cfg)`; `t := Alloc.t * Mem.t` unchanged in
shape but the machine drives `Mem.step` on get (read port) / save (write
port); `get_pair` / `save_pair` stay logical specifications over
`Mem.mem`; `corr_get` / `corr_save` restated over memory trajectories.
Thread through `Processor`/`Core`/composition headers.
**Tests:** `dune build` green; proof-strategy Phase 1.
**Docs:** storage header updated (no pure-view backing).

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- Final statement (frozen): `ActivePairsStorageSig (clk) (alloc_cfg)
  (Alloc) (ap_mem_cfg) (ApMem : Mem.MemorySig clk ap_mem_cfg)`.
  Internal drive: `t := Alloc.t * ApMem.t`, `init`, `stored` (via
  `ApMem.mem`/`ApMem.init`) shape-unchanged; `step : t -> option unit
  -> option (nat * nat) -> t`, `get_out`/`save_out`, `get_pair`/
  `save_pair` signatures verbatim (instance's `step` evaluates
  `ApMem.read_out`/`write_out` on `snd s` and steps `ApMem` internally —
  storage already owns the memory state, unlike Loader/Processor).
  `cycle_bound` stays a `Parameter` + new `cycle_bound_step_mono`
  (Allocator form, total). `progress_get`/`progress_save`, `sig_state`,
  `progress_*_sig` derived — verbatim. No `cycle_bound` Definition
  from `ApMem.cycle_bound` (write address/word not signature-visible).
- Correspondence: `stor_eq s1 s2 := fst s1 = fst s2 /\ forall a,
  ApMem.mem (snd s1) a = ApMem.mem (snd s2) a` (Definition) +
  derived `stored_stor_eq`. `corr_get`/`corr_save`/`corr_joint`
  restated with `stor_eq` replacing propositional state equality
  (unattainable: `ApMem.step` with `win = None` may advance metadata
  with `mem` unchanged); output conjunct stays FIRST in each arm so
  the three downstream `destruct Hmatch as [Hout _]` sites are
  verbatim. `progress_joint` derived from `progress_get`/
  `progress_save` + `stable_get`/`stable_save` (fallback: keep
  Parameter if the derivation fails).
- No-op laws strengthened: `save_oom_unchanged` and
  `get_none_unchanged` conclude `s' = s` (header already claims
  unchangedness; no consumers of the weak `stored`-only forms).
  All other contract laws verbatim. No `encode_pair` parameter.
- Threading: 28 files, binder-only (`MemView ap_mem_cfg` -> 
  `ApMem : Mem.MemorySig clk ap_mem_cfg`, qualified; consumers pass
  positionally, zero `ApMem.*` projections). `cu_drive` CtlGet/CtlSave
  unchanged; Processor binder-only. Expect one W1 pass landing green.
- Recorded debt: satisfiability for arbitrary `Alloc`/`ApMem`
  instances unestablished (no phase field in `t`; instance must encode
  in-flight state in `ApMem.in_flight_*` + deterministic recomputation).
  Internal drive is instance intent, not enforced by a law (no
  `ApMem.step` mention in signature) — accepted for S4.

### S5: Composition — one `cu_mem`, `cu_drive`, pinned laws (proof-bearing) [done] (W1 c562f51, W2 9e3a431, W3 8102b57, W4 8a88828, W5 be08a33; dune green)

**Tests note:** pinned-law `Print Assumptions` could not be re-run: the
lemmas live in the parameterized `MakeComputeUnitImpl` functor, and
`rocq_assumptions`/theorem-mode `rocq_start` cannot resolve them
without instantiation (pre-existing limitation, not an S5 regression).
Evidence instead: `dune build` green, zero `Admitted`/`Admit`/`Abort`,
every file gated `rocq_compile_file mode=full`.

**Code:** `src/Arch/ComputeUnitProto.v` / `Core.v`: `cu_state` gains
`cu_mem : Mem.t`; `cu_drive` steps `Mem.step` in `CtlPrepare`/`CtlApply`;
phase-exclusivity invariant stated + preserved in `Infra*`/`CU*`;
`seed_load` simplified; pinned laws re-discharged in
`ComputeUnitImpl.v` (statements verbatim).
**Tests:** `dune build` green; proof-strategy Phase 1; pinned-law
`Print Assumptions` re-baselined (memory laws appear; no new axioms
beyond `Classical_Prop.classic`).
**Docs:** `ComputeUnit`/`Core` headers updated.

#### Proof Plan (synthesized from analysis-1..4, 2026-12-28)

- `Mem.MemorySig` additions (new Parameters only): `cycle_bound_read_le :
  forall s a, cycle_bound s (Some a) None <= cfg.read_lat` (read
  analogue of `cycle_bound_write_le`; both caps reworked in S6);
  `in_flight_read_clear_on_response` and `in_flight_write_clear_on_ack`
  (response/ack ⇒ next window `false` — closes the zero-latency gap in
  `*_consistent`).
- `LoaderSig` joint drive (Processor pattern): `joint_step (ls, ms) :=
  (step ls (MemClk.read_out ms (req ls) None), MemClk.step ms (req ls)
  None)`, `joint_traj`, `read_lat_bound ms0 p := Nat.max (cycle_bound
  ms0 (Some (fst p)) None) (cycle_bound ms0 (Some (snd p)) None)`,
  `joint_sig_state` + `joint_sig_state_iter`. Derived: `joint_traj_0/S`,
  `joint_mem_invariant` (win=None freeze), `joint_out_stable`,
  `joint_fetched_pair`, `joint_write_quiescent`,
  `joint_req_none_read_quiescent`, `joint_step_read_correct`,
  `progress_joint_sig`. New Parameters (product bound — weaker/safer
  obligation; sum needs a nonexistent stutter law): `progress_joint`
  (from any `k`, bound `S (2 * cycle_bound (fst (joint_traj k (init p)
  ms0)) None) * S (read_lat_bound ms0 p)`), `corr_prepare_joint`
  (bound `S (2 * cycle_bound (init p) None) * S (read_lat_bound ms0 p)`,
  contents function `fun a => MemClk.mem ms0 a`), `corr_prepare_done_joint`.
  Feed laws (`feed_step`/`feed_traj`/`progress_sig`/`corr_prepare*`)
  KEPT in S5 (removal = separate cleanup).
- `ReductionResultProcessorSig`: derived `joint_wr_req_none_write_quiescent`
  (exit drain via `wr_req_stable_waiting` + `in_flight_write_clear_on_ack`).
- `cu_drive` `CtlPrepare` := `Loader.joint_step (cu_load st, cu_mem st)`
  pair; delete `cu_drive_cu_mem_prepare`/`cu_mem_prepare_stay`;
  `seed_load` unchanged (`Loader.init p`).
- `Core`: `load_sig`/`wiring_load`/`en_load_drives_loader`/
  `wiring_all_true_load` pair-valued over `joint_traj`; `global_cycle_bound`
  prepare term `2 * Loader.init_cycle_bound` →
  `S (2 * Loader.init_cycle_bound) * S (mem_cfg.read_lat)`; `rep_inv_phase`
  `CtlPrepare` := joint pin `(cu_load s, cu_mem s) = joint_traj k (init p)
  ms0` + entry `in_flight_write/read ms0 = false` + `mem_represents`
  over `ms0`; `CtlApply` gains `in_flight_read ms0 = false`; other arms
  append both-quiescent conjuncts at the END; `well_configured` appends
  both-quiescent conjuncts at the end of every arm. `mem_phase_exclusive`
  Definition (per-phase throughout form) + derived lemma from
  `rep_inv_phase` (not a top-level conjunct).
- Consumers: `InfraBridge` (`feed_traj_out_shape` → `joint_traj_out_shape`,
  `prepare_stay`/`prepare_entry` over joint pin, `corr_prepare_done_joint`),
  `InfraStayProg` (`prepare_progress` stage 1 via `progress_joint_sig`,
  bound `S (2 * cycle_bound (cu_load s) None) * S (read_lat_bound (cu_mem s) p) + Rhs.cycle_bound`),
  `CUPrepare`/`CUGlobal`/`CUIdle` (pair inductions, `cycle_bound_read_le`
  discharges). Pinned law STATEMENTS verbatim; `Print Assumptions`
  re-baselined (memory laws appear, no new axioms beyond classic).
- Worker order strictly topological W1→W5 (no parallel groups):
  W1 `Mem.v`+`LoaderSig`+`ProcessorSig` (additive, build stays green) →
  W2 `ComputeUnitProto`+`Core` → W3 `InfraBridge` → W4
  `InfraStayProg`/`Infra*` → W5 `CU*`+`MakeComputeUnit`+
  `ComputeUnitImpl`. Recorded debt: 5 new Parameters, no instances.

### S6: Delete old signatures, slim `MemCfg`, docs [done] (W1 befb83a, single pass, dune + @doc green)

**Code:** Delete `MemSig`, `MemView`, pure `MemorySig` (+ `read` /
`read_correct` / `read_mem_stable`); `MemCfg` keeps only `D`; remove
`MemContents.v` if it becomes empty (else keep only `DecodeSig`).
**Tests:** `dune build` green, `dune build @doc` green,
`grep -rn "MemView\|MemSig\|read_lat\|write_lat"` empty outside history;
zero `Admitted`/`Admit`/`Abort`.
**Docs:** `docs/cu-signatures.md` regenerated from sources;

#### Proof Plan (synthesized from analysis-1..2, 2026-12-28)

- `MemCfg`: only `Parameter D : Type` (delete `read_lat`/`write_lat`).
  `Mem.MemorySig` gains `Parameter read_cap : nat` and
  `Parameter write_cap : nat`; `cycle_bound_read_le`/`cycle_bound_write_le`
  retargeted to them. Names avoid the `read_lat`/`write_lat` substrings
  (grep gate). `Core.global_cycle_bound` + `CUGlobal` `gcb_Loader`/
  `gcb_Processor` use `MemClk.read_cap`/`MemClk.write_cap`; six `Hrl`/`Hwl`
  asserts retarget RHS only. Rename `read_lat_bound` → `read_bound`
  (Loader) and `write_lat_bound` → `write_bound` (Processor), 42 sites.
- Delete `MemView` + legacy `MemSig` (`Mem.v` contiguous cut); rewrite
  `Mem.v` module header. Delete pure `MemorySig` from `MemContents.v`;
  keep only `DecodeSig` (drop now-unused `ClockDomain` import).
- Pure `(Mem : MemorySig clk ctx mem_cfg)` binder deleted at 31 sites
  (27 files, `mem_cfg Mem MemClk` → `mem_cfg MemClk` patterns).
  `ProtoGet`: drop the 4th `rd0 : Mem.t` component entirely — state
  `ChannelPhase * Rq.t * Stor.t`, `snap := Stor.t`, `pstep`/`seed_load`
  patterns updated, `read_decode_rd0`/`get_traj_rd` deleted, `init_get_proto`
  filler gone, `InfraGet` `snap` retyped. `rd0` is provably inert
  (`pstep` carries it unchanged, never reads it).
- One topological pass (Mem.v → MemContents → Loader/Processor renames →
  ComputeUnitProto ProtoGet → Core → Infra*/CU*/MakeComputeUnit/
  ComputeUnitImpl sweep); no intermediate green build. Then docs:
  `docs/cu-signatures.md` regenerated from parsed headers,
  `docs/design.md` #65 record checked; `dune build @doc` green.
- Recorded debt: `read_cap`/`write_cap` are instance obligations (no
  instances exist).
`docs/design.md` standing-decision entry for port-driven memory;
`docs/cu-signatures.md` diagram no longer shows `MemView`/`MemSig`.

## Design Notes (discovered during implementation)

### User guidance (verbatim, 2026-12-28)

- "Bad way. All parts MUST be clock/sig-aware. If we need latency (eg for write/read) we can provide it as signature law/property auch taht each implemnenattion provide actual latency and other clock-dependent values"
- "So, option A: we need port-drivem sig/clock aware memory signature."
- "1. Raw word. 2. Memory segnature design must be aligned wit hother signatures. 3. Can we create just thin Memory abstarction for project. I still can not realize whet MemView is. I guess that memory is read-write abstarction for persistante storage. WE can have different implementations for such storage (Sig instatnces)."
- "Am i right taht port-driven memory better aligned with other components design?"

### Findings

- `read_lat`/`write_lat` are referenced only inside `src/Arch/Mem.v`
  (verified by grep) — slimming `MemCfg` breaks no consumer.
- `rd_state`/`wr_state` occur in 9 files (`ActivePairsLoader.v`,
  `ComputeUnitProto.v`, `Core.v`, `CUGet.v`, `CUGlobal.v`, `CUReduce.v`,
  `InfraBridge.v`, `InfraGet.v`, `ReductionResultProcessor.v`).
- `MemView`/`MemorySig`/`MemSig` are referenced in 27 `src/Arch/*.v`
  files — binder threading is the dominant cost of S2–S5.
- S2 design catch (statement-audit analyst, confirmed in proofs):
  old `init_out_ppair` was jointly unsatisfiable with `corr_prepare`'s
  `PFail` arm; dropped. `Hppair` premises now carry prepare-success
  (`Hprep_stored`/`Hprep_load`), discharged from `mem_represents_wr0`
  + `is_active_pair`. `mem_represents_wr0` restated over `Dec.decode`
  (single decode source; the pure `Mem.decode` is S3 leftover).
  `LoaderSig.progress_sig` is a `Parameter`, not derived: held-response
  `progress` does not determine the fed trajectory (no Some-invariance
  law); implementations discharge it alongside `progress`.
