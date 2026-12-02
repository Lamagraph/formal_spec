# 04 — Target Design: The Explicit Per-Cycle Machine (Modular)

**Status:** proposed target (the "what it should be"). This is a *fresh* design,
not a port of `reduce_step`. It reuses the existing `Rtl`/`Bram`/`Channel`
primitives (making them *live*) and decomposes the machine into **independent
modules with fixed interfaces and parameterized implementations**. The module
interfaces, contracts, and the `SpliceDesc` membrane are detailed in
`06-modular-decomposition.md`. Open decisions are flagged `[DECIDE]` and
collected in `03-design-details.md`.

> **Supersedes the monolithic controller.** An earlier draft of this design had a
> single `Rtl.Mealy` **controller** (six phases) driving a thin **memory-unit**
> translator. That design welded the *reduction* (the pure splice) and the
> *allocation* (slot assignment) into one controller, so neither could be swapped
> independently. The modular decomposition below breaks that coupling (GI-9): each
> concern is an independent module with a fixed interface and a parameterized
> implementation.

---

## 0. The core idea

The machine is a **synchronous datapath** composed of **waveform transformers**,
**decomposed into independent modules**. Each module is a function from input
waveforms to output waveforms (A7/A8) with a **fixed interface** (a signature) and
a **parameterized implementation**. The machine is their **composition**, wired by
the scheduler. The combinational core is a **pure, time-free** next-state function
(A1); the sequential lifting is the **one generic `Rtl.unfold`** (A2/A3).

This is the Clash pattern (study in `explicit-datapath-machine.md` §2): separate
the *combinational next-state logic* (pure functions, no time) from the
*sequential lifting* (register unfolding over the clock). Today's `reduce_step`
**conflates the two** — it is a big-step that performs the whole reduction at once
and returns the elapsed cycles as a side scalar (the exact A2 smell). The machine
separates them: the per-cycle behaviour *is* the state trajectory, and
"cycle-accurate" becomes a **proved property of that trajectory** (A11), not an
assumed count.

**The modular payoff:** the refinement theorem is stated against the modules'
**contracts**, not their implementations, so it is **implementation-independent** —
it holds for *any* allocator/reducer that meets its contract. Swapping the
allocation strategy (first-fit → pool) or the splice algorithm (`raw_splice` →
optimized) touches *only* that module; the rest of the machine and the proof are
unchanged.

**What this closes:** the two-layer gap (GI-1) and the reduction/allocation
coupling (GI-9). The `Bram`/`Channel`/`ClockDomain` per-cycle layers go from
*proved-but-dead* to *live inside the datapath*. B5's per-cycle properties
(Progress, Status stability, No-in-flight-at-success) become **stateable** as
predicates on the trajectory (A10).

---

## 1. The architecture

```
                   ┌───────────────────────────────────────────────────┐
                   │                     MACHINE                       │
                   │                                                   │
    (external)     │   ┌───────────┐                                   │
    reset/init ───►│   │ SCHEDULER │  (the fixed combinator: sequences  │
                   │   │   (FSM)   │   the phases, wires the modules)   │
                   │   └─────┬─────┘                                   │
                   │         │ drives / consumes                       │
                   │   ┌─────▼─────────────────────────────────────┐   │
                   │   │              BUS (Channel.v)              │   │
                   │   │            tx_fsm / rx_fsm               │   │
                   │   └───┬──────────────────────────────┬───────┘   │
                   │       │                              │            │
                   │   ┌───▼───────┐  SpliceDesc   ┌──────▼─────────┐  │
                   │   │  REDUCER  │──────────────►│   ALLOCATOR    │  │
                   │   │   CORE    │   (the what)   │   (the where)  │  │
                   │   │  (pure)   │               │   free-lists   │  │
                   │   └───────────┘               └──────┬─────────┘  │
                   │                                       │           │
                   │   ┌───────────────┐           ┌───────▼────────┐  │
                   │   │  ACTIVE-PAIR  │           │     MEMORY     │  │
                   │   │   MANAGER     │           │   (Bram.v)     │  │
                   │   │   (stack)     │           │ mem_at/read    │  │
                   │   └───────────────┘           └────────────────┘  │
                   └───────────────────────────────────────────────────┘
```

- **SCHEDULER** (the fixed combinator): the reducer FSM. Sequences the phases
  (idle → load pair → load agents → apply rule → write result → update stack),
  wires the other modules, detects quiescence/success. It is the *composition*,
  not a swappable policy.
- **REDUCER CORE** (NEW module): computes the **abstract** splice (remove `a`,`b`;
  insert the RHS; rewire the boundary links). Pure — no free-list, no addresses.
  Emits the `SpliceDesc`. Parameterized implementation (`raw_splice` / optimized).
- **ALLOCATOR** (NEW module): consumes the `SpliceDesc`, mints concrete addresses
  for the new agents (from the free-lists), frees the old ones. Owns the
  free-lists. Parameterized implementation (first-fit / pool / bitmap).
- **ACTIVE-PAIR MGR** (NEW module): the active-pairs stack (pop the pair to
  reduce, push the newly-created pairs). Owns the stack. Parameterized
  implementation (LIFO / FIFO / priority).
- **MEMORY** (REUSED, `Bram.v`): the BRAM-backed store. `mem_at` (contents) +
  `read_data` (1-cycle latency, read-old). A waveform transformer.
- **BUS** (REUSED, `Channel.v`): the communication fabric. `tx_fsm`/`rx_fsm` Mealy
  machines move a `size`-bit value over `2 + ceil(size/width)` cycles. This is
  what makes the per-cycle layers *live* (per #19's "talks to the memory
  **through the channels**").

The **`SpliceDesc`** is the membrane between the reducer core (abstract, `INet`
level) and the allocator (concrete, `Arch` level): the reducer core emits it (the
*what*), the allocator consumes it (the *where*). See
`06-modular-decomposition.md` §5.

`[DECIDE-1]` **Bus role.** The bus is the fabric between the scheduler-driven
modules and the memory. (The earlier "controller↔memory bus with a memory unit"
framing is subsumed: the memory unit's request→port-op translation is now the
*memory module's* interface, and the scheduler drives it.)

---

## 2. The modules

The six modules, each with a **fixed interface** and a **parameterized
implementation**. **Full interfaces, contracts, and the `SpliceDesc` are in
`06-modular-decomposition.md`.**

| # | Module | Job | State it owns | Fixed interface | Swappable implementation |
|---|--------|-----|---------------|-----------------|--------------------------|
| 1 | **Allocator** | assign / free concrete slots | `in_free`, `wires_free`, `types_free` | `alloc(region) → option (idx × St)`, `free(region, idx) → St` | first-fit · pool · bitmap |
| 2 | **Reducer core** | compute the *abstract* splice | none (pure) | `splice(S, N, a, b) → option SpliceDesc` | `raw_splice` · optimized |
| 3 | **Active-pair mgr** | the active-pairs stack | `ap_height` + stack words | `top → option cell`, `push(cell)`, `pop` | LIFO · FIFO · priority |
| 4 | **Scheduler** | sequence the phases | the FSM state | `next(MState) → (MState × Out)` | (fixed combinator) |
| 5 | **Memory** | the BRAM-backed store | `mem_in/ap/wires/types` | `read(region, idx)`, `write(region, idx, v)` | BRAM · regfile |
| 6 | **Bus** | the communication fabric | channel state | `send(msg)`, `recv → option msg` | handshake · credit |

**Mapping from the current code** (the `rd_*` functions in `Datapath.v`):

- **Active-pair mgr** ← `rd_load_pair` (pop) + `rd_update_stack` (push) +
  `new_active_pairs` (compute the newly-created pairs).
- **Reducer core** ← the rewire/splice half of `rd_write_result` + `rd_apply_rule`
  (rule lookup).
- **Allocator** ← the alloc/free half of `rd_write_result` (currently inline).
- **Memory** ← the `mem_in/ap/wires/types` fields of the `Memory P L` bundle.
- **Bus** ← the existing `Channel` (already proven, #38).
- **Scheduler** ← the sequencing currently inlined in `reduce_step`.

Each module's **combinational core** is pure and time-free (A1); each is lifted by
the one `Rtl.unfold` (A2/A3). The modules communicate over the bus (waveform
transformers, A7/A8) — the in-flight values are explicit fields of the module
states (A9).

---

## 3. The machine state and the combinational core

```
MachineState := {
  m_sched : SchedulerState,   (* the FSM: phase + in-flight context *)
  m_alloc : AllocState,       (* the free-lists *)
  m_apm   : APMState,         (* the active-pairs stack *)
  m_mem   : mem word,         (* BRAM contents; one per region *)
  m_bus   : BusState          (* the channel tx/rx state *)
}
```

The **combinational core** (pure, time-free, A1) — the whole machine's
next-state function, a composition of the module cores, wired by the scheduler:
```
machine_next (alloc, reducer, apm, mem, bus) (st : MachineState) : MachineState :=
  (* the scheduler decides the phase's actions *)
  let acts := sched_next st.m_sched in
  (* each module advances by its own core, driven by the bus *)
  { m_sched := sched_next' st.m_sched acts;
    m_alloc := alloc_next  alloc st.m_alloc (bus_rx st);
    m_apm   := apm_next    apm   st.m_apm   (bus_rx st);
    m_mem   := mem_next    mem   st.m_mem   (bus_tx st);
    m_bus   := bus_next    bus   st.m_bus   (bus_tx st, bus_rx st) }
```
Every line is a **pure function of the current state** — no time, no cycle
counter (A1). The read-data is computed from the *current* memory (read-old),
matching `Bram.read_data`'s 1-cycle latency (A9: the latency is explicit in the
BRAM's `reg_init`, not hidden).

**No circularity:** at cycle `k`, all inputs are functions of the states at
cycle `k` (the read-data at `k+1` depends on the memory at `k` and the port ops
at `k`, both already determined). The synchronous update is well-defined.

## 4. The sequential lifting (the "registers")

```
machine_at (alloc, reducer, apm, mem, bus) (st0 : MachineState) : sig MachineState :=
  unfold st0 (machine_next alloc reducer apm mem bus) (sig_const ())
```
`Rtl.unfold` is the **one** sequential primitive (A2/A3). Each module's state
(`m_sched`, `m_alloc`, `m_apm`, `m_mem`, `m_bus`) is a "register" — a slice of the
unfolded trajectory. There is no per-module parallel fixpoint (A3: the lifting is
thin and shared).

## 5. Clock-domain parameterization (A4/A5)

The machine runs in a `ClockDomain` (the existing strictly-increasing embedding).
For now: **single domain** (the reducer domain ticks every global cycle). The
`Rtl.Actor`/`sig_gated`/`Bram.ops_at` machinery already supports placing the BRAM
ports and the channel on (possibly different) domains — the multi-domain extension
is a parameterization, not a redesign (`[DECIDE-5]`). We keep the **dynamic**
embedding (tick function), not a static `DomainConfiguration` (`[DECIDE-6]`) — it
is strictly more general for proofs (A5).

---

## 6. The refinement theorem (implementation-independent, A11)

**Refinement.** The machine refines `reduce_step` **against the modules'
contracts**, not their implementations:

```
machine_refines_step :
  forall (alloc reducer apm mem bus),
    Allocator.contract alloc ->
    ReducerCore.contract reducer ->
    APM.contract apm ->
    Memory.contract mem ->
    Bus.contract bus ->
    (* from a quiescent state, the machine executes one logical reduce_step
       and returns to quiescence after exactly step_cycles ticks, with the
       memory/status matching the logical result *)
    machine_refines_step alloc reducer apm mem bus.
```

This is the A11 + modular payoff: "cycle-accurate" = *there exists a per-cycle
trajectory that realizes the computation and whose length matches the
protocol-derived count*, and the proof is **implementation-independent** — it
holds for *any* allocator/reducer that meets its contract. The count
`step_cycles` is no longer an assertion — it is the **length of a proved
trajectory**. `reduce_step` is kept **unchanged** as the functional spec / B4
correspondence target; the machine *refines* it.

**Supporting lemmas:**
- **Quiescence characterization:** `quiescent (machine_at … t) ↔` (scheduler in
  `PhIdle` ∧ bus idle ∧ no BRAM write pending). A predicate on the state (A10).
- **Data integrity:** via `Channel.transfer_correct` (the rx reconstructs the tx
  value) + the `Bram` storage theorems (a write is observed by a later read).
- **No-in-flight-at-success:** at the first `st_succeeded` tick, the quiescence
  predicate holds (B5 property 10, now stateable).

## 7. The B5 per-cycle properties (now stateable)

- **Progress:** `∀ t, ∃ t' ≥ t, t' - t ≤ K ∧ a reduction completes at t'` — a
  statement about the trajectory (a reduction completes = the scheduler returns
  to `PhIdle` with the reduction count incremented).
- **Status stability:** the status waveform is `in_progress^k · T^ω` — a
  statement about the status slice of the trajectory.
- **No-in-flight-at-success:** as above.

All three are **predicates on the trajectory** (A10) — impossible to state in the
current model (no trajectory, no in-flight state).

---

## 8. What is NEW vs REUSED

| Piece | Status | Notes |
|---|---|---|
| `Rtl` primitives (`sig`/`unfold`/`reg_init`/`Fsm`/`Mealy`/`Moore`/`Actor`/`sig_gated`) | REUSED | the substrate; unchanged. |
| `Bram` (`mem_at`/`read_data`/`PortOp`/multi-domain) | REUSED | the **memory module**; the scheduler drives it via the bus. |
| `Channel` (`tx_fsm`/`rx_fsm`/`transfer_correct`) | REUSED + EXTENDED | the **bus module**; needs stream-level conformance (`[DECIDE-4]`). |
| `Memory` layout/encoding | REUSED (as the *logical* reference) | the machine's memory module re-implements the access as port-op sequences; the logical `Memory` bundle stays the B4 reference. |
| `Control` (stack, status) | REUSED (logical) + REGISTERED | the status becomes a register in the machine (GI-5); the logical stack is the APM module's reference. |
| `reduce_step` | REUSED (functional spec) | unchanged; the refinement target. |
| **Allocator** | **NEW module** | free-list management; parameterized (first-fit / pool / bitmap). |
| **Reducer core** | **NEW module** | the abstract splice; parameterized (`raw_splice` / optimized). Emits `SpliceDesc`. |
| **Active-pair mgr** | **NEW module** | the stack; parameterized (LIFO / FIFO / priority). |
| **Scheduler** | **NEW** | the fixed combinator (the reducer FSM). |
| **`SpliceDesc`** | **NEW** | the membrane between the reducer core and the allocator. |
| **Machine composition** (`machine_next`/`machine_at`) | **NEW** | the synchronous datapath. |
| **Refinement theorem + quiescence** | **NEW** | the A11/A10 payoff, implementation-independent. |
| `Schedule.v` | **REMOVED/REWORKED** | it is a dead orphan (GI-8a); its generic helpers move to `Util.v` (#28). |

---

## 9. Folding in #28 and #30

**#28 (Util.v).** The new machine's modules do a lot of nat/bit/list arithmetic
(chunking, prefix sums, list scans). The ~30+ generic helpers currently buried as
`Local` in `Memory`/`Datapath`/`Schedule`/`Channel` (GI-8v) are extracted into a
shared `src/Arch/Util.v` (bottom of `Arch`, Stdlib-only) **before** the machine is
built, so the machine *uses* the shared helpers instead of re-deriving them.
Several are deleted in favor of Stdlib (`pow2_pos`, `mod_lt`, `range_lt`≈
`Nat.range`, `inb_nat`≈`list_elemb`, `rep_pf`≈`repeat`, …). This is a
**prerequisite** subtask, not part of the machine itself.

**#30 (asymmetric port fields).** The IN-region agent encoding becomes
**asymmetric**: the main port (j=0) stores only `(pf_flag, pf_type)` [`1+n` bits];
the aux ports (j≥1) store the full `(pf_flag, pf_type, pf_addr, pf_port)`
[`1+n+l+p` bits]. This shrinks the IN region by `N·(l+p)` bits and cuts
`agent_words`/traffic. Concretely it changes `agent_bits`/`agent_words`/
`agent_pf`/`agent_write`/`pack_pf`/`unpack_pf`/`valid_pf`/`in_wf` to be
**per-index-dependent** (a branch on `j = 0`). The **two-case type-recovery**
proof obligation arises: (1) address-keyed scan over AUX fields only (common
case); (2) fallback for the residual case (a main port wired to another agent's
aux port) via the active-pair partner / `ap_hint` / the retained `pf_type`. The
machine's reducer core / memory module use the asymmetric encoding when
loading/storing agents; the logical `Memory` reference is updated in lockstep (M1:
the encoding ships with its equivalence). See `[DECIDE-7]` for the exact
residual-case resolution.

---

## 10. The key design decisions (summary; detail in 03)

| # | Decision | Recommendation |
|---|---|---|
| DECIDE-1 | Bus role | the fabric between the scheduler-driven modules and the memory. |
| DECIDE-2 | Request/response protocol | opcode + address [+ data]; multi-word reads framed as a sequence; OOM signalled by an error opcode. |
| DECIDE-3 | Multi-region BRAM | one `PortOp` list per cycle addressing all regions (the existing `Bram` list core), or separate BRAMs. Lean: one list, region = address space. |
| DECIDE-4 | Channel conformance | extend from single-transfer to **stream** (back-to-back) conformance. |
| DECIDE-5 | Clock domain | **single** domain for now; multi-domain is a parameterization. |
| DECIDE-6 | Static vs dynamic domain | keep the **dynamic** embedding (`ClockDomain`). |
| DECIDE-7 | #30 residual-case type recovery | aux-field scan, else active-pair partner / `ap_hint`, else the retained main-port `pf_type`. |
| DECIDE-8 | Read-latency placement | **subsumed into the channel protocol** (data cycles ARE the BRAM read cycles); keeps `step_cycles` unchanged. |
| DECIDE-9 | OOM mid-step | **pre-check availability** (credit-based) before committing writes; no rollback. |
| DECIDE-10 | Status encoding | the status is a **register** in the machine; pin the physical encoding (interacts with quiescence/success detection). |
| DECIDE-11 | BRAM read-data reset | resolve the `m0 0` quirk (GI-4/B8): make the reset the uniform sample `m0 (po_raddr op)` or `None` at cycle 0. |
| **DECIDE-12** | **`SpliceDesc` shape** | **LOCKED:** the 4-field delta record (new_agents / rewired / new_wires / freed) — no `kept`; O(local) across the membrane, keeps `raw_splice`'s internals private. *(06 §5)* |
| **DECIDE-13** | **State ownership** | modules own their state (allocator owns the free-lists, APM owns the stack). *(06 §7.2)* |
| **DECIDE-14** | **Bus vs shared state** | bus as a real module (waveform transformers, A7/A8). *(06 §7.3)* |
| **DECIDE-15** | **Granularity** | one Allocator (regions are a parameter); one Reducer core. *(06 §7.4)* |
| **DECIDE-16** | **Scheduler's status** | the Scheduler is the fixed combinator (the composition, not a swappable policy). *(06 §7.5)* |
