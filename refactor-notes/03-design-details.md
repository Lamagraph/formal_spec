# 03 — Design Details to Discuss / Clarify / Redesign

Every design detail the migration must settle, grouped by theme. Each item: the
**question**, the **context/evidence**, and a **recommendation** where one is
clear. Items marked `[BLOCKING]` gate the design; the rest are refinements.
Cross-refs: GI-* = `02-known-issues.md`; D* = `04-target-design.md`.

> **Terminology note (modular decomposition).** The target design (04) is now
> decomposed into independent modules (06). Themes **B** ("the controller") and
> **C** ("the memory unit") were written against the earlier monolithic
> controller + memory-unit framing; read them as the detailed design of what is
> now the **scheduler** (the fixed combinator) and the **memory module**
> (wrapping `Bram`), respectively. The module-level forks are collected in
> **Theme I** (mirrored in 04 as DECIDE-12…16).

---

## Theme A — Overall architecture

**A-1 `[BLOCKING]` The machine's component decomposition.**
- Question: what are the components, and how are they wired?
- Context: the target (D§1) proposes CONTROLLER + MEMORY UNIT + BRAM + CHANNEL.
  The memory unit is what makes the channel structurally live (the bus, per #19).
- Recommendation: adopt the 4-component datapath. The memory unit is thin
  (request → port op → response). Confirm the user is comfortable adding a new
  component (vs. a direct-port design that leaves the channel semi-dead).

**A-2 `[BLOCKING]` Channel role (DECIDE-1).**
- Question: is the channel the controller↔memory bus, or are BRAM ports driven
  directly?
- Context: #19 says the reducer talks to the memory "through the channels." A
  direct-port design (D§1 alt (a)) leaves the channel out of the core datapath
  (semi-dead again — the original sin).
- Recommendation: **bus**. Only the bus design makes the channel live AND matches
  #19. Cost: a memory unit + a request/response protocol (A-3).

**A-3 `[BLOCKING]` The request/response protocol (DECIDE-2).**
- Question: what does a channel transaction carry, and how are multi-word
  reads/writes and OOM framed?
- Context: the current channel moves a single `size`-bit value `v` (one-shot).
  A bus needs opcodes (read/write/pop/push), addresses, data, and an OOM signal.
  The channel is half-duplex (one direction at a time), so a read is: send
  address (tx) → switch → receive data (rx).
- Recommendation: a small opcode field + address [+ data]; a multi-word read is
  a *sequence* of single-word transactions (one per `agent_words` word); OOM is
  an error opcode. **Needs a concrete framing** — this is the biggest new
  protocol design. Clarify: does the memory unit pipeline reads, or is it
  strictly one transaction at a time?

**A-4 The machine is autonomous (no external input).**
- Question: confirm the machine is a closed system (reduces until quiescent),
  driven only by an initial state + a "step requested" enable.
- Context: `machine_at` is `unfold st0 machine_next (sig_const ())` — autonomous.
  The only external signal is the step-enable (start a reduction) and the
  reset/init.
- Recommendation: confirm. The step-enable is a `sig bool` (gated by `reg_en`
  if needed). No other external input.

**A-5 Single vs multi clock domain (DECIDE-5).**
- Question: does the machine run in one domain or several?
- Context: the reducer, BRAM, and channel could in principle run on different
  domains. The `Rtl.Actor`/`sig_gated`/`Bram.ops_at` machinery supports it.
- Recommendation: **single domain** for the first cut (reducer domain ticks every
  global cycle). Multi-domain is a parameterization, not a redesign. Defer.

**A-6 Static vs dynamic domain view (DECIDE-6).**
- Question: add a static `DomainConfiguration` (period/edge/reset) alongside the
  dynamic `ClockDomain` embedding, or keep only the dynamic one?
- Context: Clash uses a static config; our `ClockDomain` is a dynamic embedding
  (strictly more general for proofs, A5).
- Recommendation: keep **only the dynamic** embedding. Do not add a static view
  (it would duplicate the tick function and weaken the uniform-for-all-frequencies
  proofs).

---

## Theme B — The controller (the fresh design)

**B-1 `[BLOCKING]` The controller's phase set and transitions.**
- Question: what are the phases, and what triggers each transition?
- Context: D§2.1 proposes PhIdle/PhLoadPair/PhLoadAgents/PhApplyRule/
  PhWriteResult/PhUpdateStack. Each phase is a sequence of channel transactions.
- Recommendation: adopt the 6 phases. **Clarify:** is PhApplyRule a *cycle* (it
  does a rule-table lookup — pure, but does it take a cycle?) or is it a
  combinational step within PhLoadAgents→PhWriteResult? The current `Schedule.v`
  gives it 0 local cycles (no transfer). In the machine, a pure lookup is a
  1-cycle combinational step (the FSM advances). Decide: 1 cycle, or fused.

**B-2 `[BLOCKING]` The in-flight context (A9).**
- Question: exactly which in-flight values are explicit fields of the controller
  state?
- Context: A9 requires ALL in-flight values (including latency) to be explicit.
  The controller must hold: the active-pair cell, the two agent addresses +
  dimensions, the decoded rule, the RHS splice plan, the index of the current
  RHS agent/wire, the in-flight transfer's `(size, value, cycle-index)`, and the
  accumulated `c_buf`.
- Recommendation: enumerate the fields precisely in the detailed plan. The
  `c_buf` (accumulated agent) is the trickiest — it grows over the load phase.
  Clarify: is `c_buf` a fixed-size register (sized to the max agent) or a
  growing structure? (Fixed-size register is cleaner for a hardware model.)

**B-3 The controller's output: how it drives the memory unit.**
- Question: does the controller emit a high-level request (opcode + address) or
  a low-level port op?
- Context: if the channel is the bus (A-2), the controller emits a *request*
  (opcode + address [+ data]) over the channel; the memory unit translates it to
  a port op. If direct ports, the controller emits the port op directly.
- Recommendation: with the bus design, the controller emits **requests**
  (high-level); the memory unit emits **port ops** (low-level). This keeps the
  controller region-agnostic and the memory unit the single place that knows the
  BRAM layout.

**B-4 The controller's input: how it consumes the read-data.**
- Question: does the controller read the BRAM read-data directly, or only via the
  channel rx output?
- Context: with the bus design, the read-data travels over the channel (memory
  unit → controller). The controller consumes the channel rx output, NOT the
  BRAM read-data directly.
- Recommendation: the controller consumes **only the channel rx output** (the
  bus is the sole data path). The BRAM read-data is an internal signal of the
  memory unit, not visible to the controller. This keeps the controller
  decoupled from the BRAM layout.

**B-5 Quiescence detection.**
- Question: how does the controller know a step is done (quiescent)?
- Context: quiescence = controller in PhIdle ∧ tx idle ∧ rx idle/done ∧ no BRAM
  write pending (A10). The controller must observe the tx/rx states (or a
  derived "no in-flight" flag).
- Recommendation: the controller observes a **derived quiescence flag** (a
  combinational function of the tx/rx states + its own phase). Clarify: does the
  controller see the tx/rx states directly, or a summarized flag? (Summarized
  flag is cleaner — the machine computes it combinationally.)

**B-6 Success / failure detection.**
- Question: how does the machine detect `st_succeeded` vs `st_failed`?
- Context: the logical `reduce_step` sets the status. The machine must replicate
  this: success = a reduction completed (RHS written, stack updated); failure =
  OOM (DECIDE-9). The status is a register (DECIDE-10).
- Recommendation: the controller sets the status register at the end of a step
  (success) or on an OOM opcode (failure). Clarify the exact trigger for
  `st_succeeded` (all reductions done = AP stack empty AND no in-flight).

---

## Theme C — The memory unit and the BRAM

**C-1 `[BLOCKING]` The memory unit's state and protocol.**
- Question: what is the memory unit's state, and how does it handle a
  request→port-op→response sequence?
- Context: the memory unit is a Mealy machine. Its state holds the in-flight
  request (opcode, address, word-index for multi-word) and the pending response.
- Recommendation: a small state machine: Idle → (request) → DrivePortOp →
  (next cycle, read-data valid) → Respond → Idle. Clarify: does it pipeline
  (start the next request while the previous response is in flight) or is it
  strictly one-at-a-time? (One-at-a-time is simpler and matches the channel's
  one-shot nature; pipeline is faster but harder to prove.)

**C-2 Multi-region BRAM (DECIDE-3).**
- Question: one BRAM with 4 address spaces (IN/AP/wires/types), or 4 separate
  BRAMs?
- Context: the logical `Memory` bundle has 4 regions. The `Bram` list core
  supports a list of `PortOp`s (one per port per cycle).
- Recommendation: **one `PortOp` list per cycle**, where the region is encoded in
  the address (region = address space). This reuses the `Bram` list core directly
  and keeps a single `mem_at`/`read_data`. Alternative: 4 separate BRAMs (cleaner
  separation, but 4× the waveform machinery). Lean: one list.

**C-3 The BRAM read-data reset quirk (DECIDE-11, GI-4/B8).**
- Question: resolve the `read_data` cycle-0 reset = `Some (m0 0)` (contents of
  address 0, independent of the read address).
- Context: preserved for rewrite-equivalence (D3) but a semantic wart. In the
  machine, the reset value matters (it is the read-data at cycle 0).
- Recommendation: make the reset the **uniform sample** `m0 (po_raddr op)` (or
  `None` at cycle 0). This is a clean fix; record the decision. (It changes the
  single-port equivalence slightly — confirm B4 still holds.)

**C-4 The `read_data_at` A9 inconsistency (GI-8r/B1).**
- Question: the multi-domain `read_data_at` has NO latency register (returns the
  pre-register sample, one cycle ahead of `read_data`).
- Context: the two read-data waveforms have different timing conventions.
- Recommendation: make `read_data_at` `reg_init`-based (consistent with
  `read_data`), shifting the multi-domain theorems by one global step. OR state
  clearly that it exposes the sample. The machine should use ONE convention.

**C-5 Conflict resolution (GI-8s/B2, A12).**
- Question: characterize the observable outcome of a same-cycle same-address
  write conflict (currently implemented by `apply_ops` "later overrides" but NOT
  proved).
- Context: A12 requires conflicts to be detected and resolved by a documented
  rule (or excluded by a precondition).
- Recommendation: add a `conflict_resolution` lemma (the priority outcome). In
  the machine, the memory unit should **avoid** conflicts (one write per address
  per cycle by construction) — state this as a precondition.

---

## Theme D — Timing and cycle-accuracy

**D-1 `[BLOCKING]` Read-latency placement (DECIDE-8).**
- Question: where does the BRAM's 1-cycle read latency sit relative to the
  channel protocol?
- Context: `step_cycles` counts only channel transfer cycles
  (`2 + ceil(size/width)` per transfer). If the machine pipelines BRAM reads on
  TOP of channel cycles, the count changes.
- Recommendation (from the draft): the BRAM read latency is **subsumed into** the
  channel protocol — the transfer's data cycles ARE the cycles in which the BRAM
  reads and the data is captured (address driven at the start of the data phase,
  data captured one cycle later, during the data phase). This keeps `step_cycles`
  **unchanged** (already proved and used). The alternative (read latency adds an
  extra cycle per read) would require revising `step_cycles` — avoid.
  **This is the single most important timing decision.** Confirm.

**D-2 The cycle count emerges from the trajectory (A11).**
- Question: confirm that `step_cycles` is the LENGTH of the proved trajectory,
  not an asserted count.
- Context: the refinement theorem (D§6) proves the machine reaches quiescence
  after exactly `step_cycles` ticks. The count is a theorem, not a definition.
- Recommendation: confirm. The `step_cycles` *definition* (the closed-form sum)
  stays as the *reference*; the refinement theorem proves the trajectory length
  EQUALS it. This is the A11 payoff.

**D-3 The apply-rule phase's cycle cost.**
- Question: does the pure rule-lookup phase take a cycle in the machine?
- Context: `Schedule.v` gives it 0 local cycles (no transfer). In the machine, a
  pure combinational step still advances the FSM by 1 cycle.
- Recommendation: the apply-rule phase is a **1-cycle** combinational step (the
  FSM advances). This means the machine's step length is `step_cycles + 1` (or
  the apply-rule cycle is folded into an adjacent phase). **Clarify** so the
  refinement theorem's count matches. (This is a subtle off-by-one that must be
  pinned down.)

**D-4 `Schedule.v`'s fate.**
- Question: what happens to `Schedule.v` (the dead scalar annotation, GI-8a)?
- Context: it is an orphan (nothing imports it). Its role (mapping phases to
  global cycles as scalar counts) is superseded by the trajectory.
- Recommendation: **remove** `Schedule.v` (or rework it into a *derived* view of
  the trajectory, if a phase→cycle map is still wanted for documentation). Its
  10 generic list/nat lemmas + the `transfer_start` prefix-sum move to `Util.v`
  (#28). Do NOT keep it as a parallel scalar annotation (it would duplicate the
  trajectory).

---

## Theme E — Correctness and the B5 properties

**E-1 `[BLOCKING]` The refinement theorem's statement.**
- Question: the exact statement of "the machine refines `reduce_step`."
- Context: D§6 sketches it. The precise statement must quantify over the
  quiescent state, the step, and the resulting quiescent state, and relate the
  machine's memory/status to the logical result.
- Recommendation: pin the exact statement in the detailed plan. It is the
  load-bearing lemma (A11). The proof strategy: a **simulation invariant**
  relating the machine trajectory to the logical step's phases (the machine's
  phase `t` corresponds to the logical phase at cycle `t`).

**E-2 The simulation invariant.**
- Question: what is the invariant that relates the machine trajectory to the
  logical step?
- Context: the refinement proof needs an invariant that holds at every cycle of
  the trajectory and relates the machine state to the logical step's progress.
- Recommendation: the invariant is "at cycle `t`, the machine's (phase,
  accumulated data, memory) corresponds to the logical step's (phase, partial
  result, memory)." This is the heavy part of the proof. Clarify the exact form
  in the detailed plan.

**E-3 Quiescence / no-in-flight (A10).**
- Question: the exact quiescence predicate, and the no-in-flight-at-success
  lemma.
- Context: D§6/§7. Quiescence = controller PhIdle ∧ tx idle ∧ rx idle/done ∧ no
  BRAM write pending.
- Recommendation: define `quiescent : MachineState -> Prop` precisely. Prove
  (a) the machine is quiescent exactly at step boundaries, (b) at the first
  `st_succeeded` tick, quiescent holds (B5 property 10).

**E-4 The B5 properties (Progress, Status stability, No-in-flight).**
- Question: the exact statements of the three B5 properties as trajectory
  predicates.
- Context: D§7. They are now stateable (A10) but not yet proved.
- Recommendation: state them precisely in the detailed plan. Progress needs a
  bound `K` (the max step length = `step_cycles` over all possible steps).
  Clarify: is `K` a fixed constant (the worst-case step) or a per-step bound?

**E-5 Data integrity.**
- Question: how is data integrity (the rx reconstructs the tx value; a write is
  observed by a later read) proved in the machine?
- Context: via `Channel.transfer_correct` + the `Bram` storage theorems.
- Recommendation: compose the existing lemmas. The channel conformance (single
  transfer) + the BRAM storage (single/dual port) give the data-integrity
  building blocks. The stream-level conformance (DECIDE-4) extends it to
  back-to-back transfers.

---

## Theme F — #28 (Util.v) and #30 (asymmetric port fields)

**F-1 `[BLOCKING]` #28: the Util.v extraction.**
- Question: which helpers go to `Util.v`, which are deleted (Stdlib dupes), which
  stay local?
- Context: GI-2/GI-8v. ~30+ generic helpers across Memory/Datapath/Schedule/
  Channel; ~12 are Stdlib dupes.
- Recommendation: follow the GI-2 grouping (Group A → Util.v, Group B → delete
  for Stdlib, Group C → keep local). This is a **prerequisite** subtask (before
  the machine). Confirm the grouping.

**F-2 `[BLOCKING]` #30: the asymmetric port-field encoding.**
- Question: the exact asymmetric layout, and the two-case type-recovery proof.
- Context: GI-3. Main port (j=0) = `(pf_flag, pf_type)` [`1+n` bits]; aux ports
  (j≥1) = full quadruple [`1+n+l+p` bits]. Changes `agent_bits`/`agent_words`/
  `agent_pf`/`agent_write`/`pack_pf`/`unpack_pf`/`valid_pf`/`in_wf` to be
  per-index-dependent.
- Recommendation: adopt the asymmetric layout. The **two-case type recovery**:
  (1) address-keyed scan over AUX fields only (common case); (2) fallback for the
  residual case (a main port wired to another agent's aux port) via the
  active-pair partner / `ap_hint` / the retained main-port `pf_type`. Pin the
  exact residual-case resolution (DECIDE-7). This is a **prerequisite** subtask
  (before the machine, since the machine's controller uses the encoding).

**F-3 #30's impact on the machine.**
- Question: how does the asymmetric encoding affect the controller's
  load/store logic?
- Context: the controller loads/stores agents using the encoding. With the
  asymmetric layout, the main port is smaller (`1+n` bits) than the aux ports
  (`1+n+l+p` bits).
- Recommendation: the controller's load/store logic branches on `j = 0` (main)
  vs `j ≥ 1` (aux). The `agent_bits`/`agent_words` formulas are updated. The
  two-case type recovery is used in PhLoadAgents (type recovery). Clarify the
  exact controller changes in the detailed plan.

---

## Theme G — Cleanup (dead code, over-strong hypotheses, duplication)

These are **hygiene** items that should be folded into the migration (they reduce
the surface the machine must refine and the proof burden). None is blocking, but
all improve the design.

**G-1 Dead code removal.**
- `Schedule.v` (orphan, GI-8a) — remove/rework (D-4).
- `Memory.v` dead public API (GI-8b): `valid_payload`, `pf_flag_off`/
  `pf_type_off`/`pf_addr_off`, `valid_ap_cell`, `valid_type_entry`, `ref_type`
  (+`ref_type_sound`).
- `Channel.v` low-value lemmas (GI-8c): `chan_dir_cases`,
  `transfer_cycles_sane`, `tx_start`/`tx_stop`/`tx_data_quiet`.
- `Datapath.v` vestigial deps (GI-8d): `Bram`/`mem_update` (never driven),
  `INet.Net` (no symbol referenced).
- Recommendation: remove all. Confirm before deleting (some may be wanted for
  documentation).

**G-2 The inert `ch_dir` field (GI-8e/C4).**
- Question: model the half-duplex arbitration, or drop the field?
- Context: `ch_dir` (`dir_one_way`/`dir_two_way`) is declared and described as
  "arbitrated by a direction control line," but NO computational logic references
  it. Half-duplex is prose-only.
- Recommendation: **either** model the arbitration (a direction control line in
  the channel FSM) **or** drop the field (+ `chan_dir` + `chan_dir_cases`). For
  the machine, if the channel is a full-duplex bus, drop `ch_dir`; if it is
  half-duplex (one direction at a time), model the arbitration. **Clarify** the
  channel's duplex mode (relates to A-3).

**G-3 Over-strong / vacuous hypotheses (M2).**
- GI-8g (Channel TX conformance: unused `ch_width>0`/`v<2^size`), GI-8h (Bram
  `no_conflict_at`/`write_effect`), GI-8i (Memory `ap_capacity_sane` vacuous
  premise, `wires_write_pres_wf` over-strong freshness), GI-8j (Schedule
  `phase_local_cycles_nonneg` vacuous, `step_schedule_monotone` hardcoded).
- Recommendation: drop the unused/vacuous hypotheses as the modules are touched.
  Low priority (they don't block the machine), but they reduce the proof surface.

**G-4 Dead / over-specialized parameters (M2).**
- GI-8k (Datapath `t1 t2` unused in `step_*`; `A`/`cfg` unused in
  `rd_update_stack`/`new_active_pairs`), GI-8l (Memory `alloc_search` unused `M`;
  `agent_write`/`pf_rewrite` unused `r`).
- Recommendation: drop the dead parameters. Low priority.

**G-5 Duplication.**
- GI-8m (Datapath field-preservation matrix), GI-8n (Datapath 4× case split),
  GI-8o (Memory wires↔types mirrors), GI-8p (Bram `storage_domain`/`storage_tdp`
  aliases), GI-8q (Schedule `phase_transfers`/`step_transfer_sizes` double
  enumeration).
- Recommendation: consolidate where the modules are touched. The Datapath
  field-preservation matrix (GI-8m) is the biggest win — a single general
  locality fact collapses most of it. Low priority (the machine re-derives these
  as trajectory properties, so the logical duplication matters less).

**G-6 The "multi-cycle step state machine" misnomer (GI-6/D1, P3).**
- Question: rename `reduce_step` or make the claim true?
- Context: the `Datapath.v` header calls `reduce_step` a "multi-cycle step state
  machine," but it is a big-step function (no per-cycle state).
- Recommendation: **make the claim true** — the machine IS a per-cycle state
  machine. `reduce_step` is renamed/re-described as the **functional
  abstraction** (the big-step reference), and the machine is the per-cycle
  refinement. Update the header. This resolves the P3 defect.

---

## Theme H — Documentation and process

**H-1 Record the silent descoping (GI-1, process obligation).**
- Context: #19 asked for the explicit datapath; the detailed plan silently
  dropped it (demoted the channel to a cost model). No decision record exists
  (violates P2).
- Recommendation: record the descoping in `docs/design.md` + a comment on #19
  BEFORE the migration. This is a process obligation, not a design detail, but
  it gates the work.

**H-2 Update the hub (#13) / B5 (#21).**
- Context: the hub promises an "RTL-like, cycle-precise and cycle-accurate
  model"; B5 requires the per-cycle properties. Both are only partly realized
  today.
- Recommendation: update #13/#21 to reflect that the per-cycle properties are
  now proved about the explicit machine. After the migration.

**H-3 The module headers / rocqdoc self-containment.**
- Context: the `.v` files are the specification (rocqdoc-rendered,
  self-contained). The new modules (allocator, reducer core, active-pair mgr,
  scheduler, machine) need headers that explain the design decisions (per the
  `documentation` skill).
- Recommendation: write the headers as the modules are created. The design
  decisions (DECIDE-*) are recorded in the headers (the rendered code is the
  spec).

---

## Theme I — Modular decomposition (the module-level design)

The target design (04) is decomposed into **independent modules with fixed
interfaces and parameterized implementations** (detail in
`06-modular-decomposition.md`). The forks below are the module-level decisions;
they are mirrored in 04 as DECIDE-12…16.

**I-1 The `SpliceDesc` shape (DECIDE-12) — LOCKED.**
- Context: the membrane between the reducer core (abstract) and the allocator
  (concrete).
- Options considered: (a) carry the abstract `Net A` directly; (b) a snapshot
  record with a `kept` field; (c) a delta record (no `kept`).
- **Decision: (c) the 4-field delta record** (new_agents / rewired / new_wires
  / freed). Rationale (06 §5): `kept` is redundant (the allocator preserves
  what it does not free), O(N) for an O(local) operation (wrong complexity for
  the per-cycle membrane), and leaks the surviving net across the membrane.
  Carrying `Net A` directly was rejected (leaks all of `raw_splice`'s
  structure).

**I-2 State ownership (DECIDE-13).**
- Context: does each module own its state, or do they all thread the shared
  `Memory P L` bundle?
- Recommendation: modules own their state (allocator owns the free-lists, APM
  owns the stack) — that is what makes the interfaces honest.

**I-3 Bus vs shared state (DECIDE-14).**
- Context: do modules talk over the `Channel` (waveform transformers, A7/A8) or
  call each other's combinational cores directly (state transformers)?
- Recommendation: bus as a real module — it is already proven (`Channel`, #38)
  and makes the design match the hardware.

**I-4 Granularity (DECIDE-15).**
- Context: one Allocator for all three regions, or three? One Reducer core, or
  split "rule lookup" from "splice"?
- Recommendation: one Allocator (regions are a parameter); one Reducer core.

**I-5 Scheduler's status (DECIDE-16).**
- Context: is the Scheduler itself a parameterized module, or the fixed
  combinator that wires the other five?
- Recommendation: the fixed combinator — it is the composition, not a swappable
  policy.
