# Explicit Datapath Machine (Option B) — Analysis, Clash Study, and Design

**Status:** Design proposal (under discussion). This document records the
analysis of the current `Arch` model's two-layer gap, a study of how Clash
separates combinational from sequential logic, and the proposed design for an
explicit per-cycle datapath machine. When the work is scheduled it will become
(a) a GitHub task issue, (b) a `docs/design.md` standing-decision entry, and
(c) a `tasks/detailed_plan.md`. No source file is changed by this document.
Guardrails distilled from this study: [`principles-arch.md`](principles-arch.md)
(family: [`principles-project.md`](principles-project.md),
[`principles-math.md`](principles-math.md)).

---

## 1. Problem: the current `Arch` model is two disconnected layers

### 1.1 What exists today

The `Arch` layer contains **two "RTL-ish" layers that are not wired together** —
they are joined only by a scalar cycle-count formula.

**Layer 1 — per-cycle hardware primitives (defined and proved, but never used by the machine):**

| Module | Content |
|---|---|
| `src/Arch/Bram.v` (1348 ln) | A genuinely cycle-accurate dual-port BRAM: `PortOp` (per-cycle port inputs), `step_mem` (single-cycle transition), `read_data` (1-cycle read latency, read-during-write = read-old), `mem_at`/`apply_ops` (time evolution), dual-port storage theorems, and the multi-clock-domain lift (`Actor`, `mem_at_global`, `domain_crossing`, `preservation`). |
| `src/Arch/ClockDomain.v` (206 ln) | Pure time embedding: a `ClockDomain` is a strictly-increasing embedding of a domain's local cycles into the global timeline. |
| `src/Arch/Datapath.v` part 1 (ln 160–727) | The channel: `Channel` (direction/width/control lines), `tx_signals` (signals driven in cycle *k*), `rx_reconstruct`, `tx_state`/`rx_state` (bare inductive labels, **no transition functions**), `transfer_cycles`, and `transfer_correct` (receiver reconstructs the sent value). |

**Layer 2 — the logical machine (what `reduce_step` actually is):**

| Module | Content |
|---|---|
| `src/Arch/Memory.v` (6351 ln) | Four regions as `mem` (= `nat -> D`, a total function) + bit-level encoding + allocators. Every manager (`alloc_in`, `dealloc_in`, `agent_write`, `pf_rewrite`, `wires_write`, …) is an **instantaneous total function** over the `Memory` bundle — no port ops, no read latency, no per-cycle state. `Memory.v` imports `Bram` only for the `mem`/`mem_update` aliases; it never uses `PortOp`/`step_mem`/`read_data`. |
| `src/Arch/Control.v` | Stack push/pop + status, likewise instantaneous. |
| `src/Arch/Datapath.v` part 2 (ln 727+) | `reduce_step : Memory * status -> Memory * status * nat`, a single total function composing five instantaneous phases (`rd_load_pair` is literally `ap_pop`; `rd_load_agents` is a direct bit-read; `rd_write_result` is direct alloc/write; `rd_update_stack` is direct push). The `Channel` parameter is used **only** for the scalar count `step_cycles = Σ transfer_cycles ch sizeᵢ` (ln 2261). |
| `src/Arch/Schedule.v` | Maps phases/transfers to global cycles — a post-hoc timing annotation. |

### 1.2 The gap (confirmed)

- There is **no `reducer ↔ channel ↔ memory` datapath**. The reducer reads/writes memory directly (zero latency).
- The channel's protocol machinery (`tx_signals`, `rx_reconstruct`, `tx_state`, `rx_state`) is **dead code w.r.t. the machine** — proved in isolation (`transfer_correct`) but never instantiated in the machine. `tx_state`/`rx_state` are even weaker than they look: bare inductive labels with *no transition functions*.
- The BRAM's per-cycle port-op model is likewise unused by the machine.
- "Cycle-accurate / cycle-precise" currently means only: the step's cycle *count* equals the sum of protocol costs, and the phase schedule is monotone/complete. There is **no per-cycle machine trajectory**, so there is nothing to be cycle-precise *about*.
- The header's "multi-cycle step state machine" is a misnomer: there is no per-cycle state; one `reduce_step` call jumps over all cycles at once.

### 1.3 Why it ended up this way (evidence chain)

1. **Issue #19 asked for the explicit datapath.** Its description says the reducer "talks to the IN memory, wires memory, and active-pairs stack **through the channels** defined in B2," and specifies a *quiescent-success* control design: the flip to `succeeded` is guarded by "no channel transfer in flight (none mid start/data/stop), and no memory write in flight (all writes landed per the BRAM's 1-cycle latency)."
2. **The detailed plan for #19 silently dropped both.** The plan (posted as a comment on #19 — the authoritative task spec) re-describes the reducer as five instantaneous phases over the logical memory and demotes the channel to a cycle-cost function. The words "quiescent," "in flight," and "through the channels" appear **nowhere** in the plan.
3. **The implementation faithfully follows the plan** (S1–S7, commits `91d6a91`…`436d8b2`).
4. **No decision record exists** — no `docs/design.md` entry, no issue comment. That violates the project's own principle that "each decision must be documented before implementation."

Likely motivation (inference, not recorded): **proof tractability.** An explicit datapath (reducer FSM + in-flight transfers + pipelined BRAM reads) has a much larger state space, and the B4 correspondence lemma against it would need a heavy simulation invariant. The logical model lets B3/B4 prove functional correctness (the splice) cheaply, with timing as a separate cost model.

### 1.4 Impact

- The hub's (#13) promise of an "RTL-like, **cycle-precise and cycle-accurate** model" is only partly realized: RTL-like in *memory layout/encoding* and in the *timing cost model*, but not in *datapath structure*.
- **B5's per-cycle properties can't be stated in their intended form.** B5 (#21) requires: *Progress* ("≥1 reduction completes in every window of K consecutive cycles"), *Status stability* ("status cell value is `in_progress^k·T^ω` over any execution"), and *No-in-flight-at-success* ("at the first `succeeded` cycle, no pending/in-flight memory writes, channel transfers, or partially-applied rules"). All three are properties of a per-cycle trajectory with in-flight actions in the state — none of which the current model has. They are statable only in weakened/trivial/vacuous form (K = steps, "in-flight" vacuous), or B5 forces introducing the explicit machine anyway.
- The channel and BRAM per-cycle layers remain dead weight: proved but unused.

---

## 2. Clash study

**Clash** (<https://clash-lang.org/>, packages `clash-lib` / `clash-prelude`) is a
functional hardware description language (Haskell-based) that compiles to
VHDL/Verilog/SystemVerilog. Its core ideas for separating combinational from
sequential logic, and for clock domains, map directly onto our setting. The
relevant APIs (from `clash-prelude` 1.10.4):

### 2.1 Separation of combinational and sequential logic

- **Combinational logic** = ordinary pure functions (transition functions,
  next-state logic, muxes). No time.
- **Sequential logic** = explicit register primitives, each parameterized by
  `Clock dom`, (`Reset dom`), `Enable dom`:
  - `delay clk en dflt s :: Signal dom a -> Signal dom a` — delays the signal by one cycle; the value at time 0 is `dflt`.
  - `register clk rst en i s :: Signal dom a -> Signal dom a` — delays by one cycle; sets the value to `i` the moment reset becomes active.
  - `dflipflop clk s :: Signal dom a -> Signal dom a` — flip-flop, clock only, initial value undefined.
  - Variants: `delayMaybe`, `delayEn`, `regMaybe`, `regEn`, `regEnN`.
- **FSM primitive** (`Clash.Explicit.Mealy.mealy` / `Clash.Explicit.Moore.moore`):
  ```haskell
  mealy :: (KnownDomain dom, NFDataX s)
        => Clock dom -> Reset dom -> Enable dom
        -> (s -> i -> (s, o))   -- combinational transition: state -> input -> (newstate, output)
        -> s                     -- initial state
        -> Signal dom i
        -> Signal dom o
  ```
  The FSM's *logic* (the transition function `s -> i -> (s, o)`) is a **pure
  combinational function**; the *clocking* (register + clock + reset + enable)
  is a **generic primitive** that lifts it to a synchronous sequential function.
  This is the "separated FSM primitive" pattern. The doc states: *"Synchronous
  sequential functions can be composed just like their combinational
  counterpart"* — thread `clk rst en` through and compose the signal functions.

### 2.2 First-class clock domains, parameterized

- `Signal (dom :: Domain) a`, `Clock dom`, `Reset dom`, `Enable dom` — everything
  is parameterized by a clock domain `dom`.
- `type Domain = Symbol`; a domain's behavior is described by a **static**
  `DomainConfiguration { _name, _period (ps), _activeEdge, _resetKind,
  _initBehavior, _resetPolarity }`.
- `KnownDomain dom` — a constraint indicating the circuit's behavior depends on
  the domain's properties (e.g. `DomainPeriod dom ~ 6000`).
- Multi-domain components take multiple `Clock dom` arguments. Clock-domain
  crossing (CDC) goes through `unsafeSynchronizer clkA clkB` wrapped in a dual
  flip-flop synchronizer: `delay clkB enB dflt . delay clkB enB dflt .
  unsafeSynchronizer clkA clkB`. The docs give explicit metastability guidance
  for multi-clock/reset combinations.

### 2.3 Components as signal transformers

A component is a function `Signal dom i -> Signal dom o` (or a multi-domain
variant). Composition is ordinary function composition. This is the cleanest way
to specify a datapath and to reason about it.

### 2.4 Models as per-cycle step functions over explicit state

`Clash.Explicit.BlockRam.Model` — a configurable model of a true dual-port BRAM:

- `cycleOne` / `cycleBoth` — *"Step through a cycle of a TDP block RAM"* —
  per-cycle step functions over **explicit state** (memory + **previous output
  values**, which is how read latency is modeled):
  `(config, prevOutA, prevOutB, memory, portA, portB) -> (updatedMemory, outA, outB)`.
- `tdpbramModel` — a full model **polymorphic in two clock domains** (`domA`,
  `domB`): takes `Clock domA` + port signals on `domA`, `Clock domB` + port
  signals on `domB`, and produces output signals on each domain.
- `TdpbramModelConfig` — a config record (write-enable interpretation, memory update).
- `getConflict` / `Conflict` — explicit conflict detection (read/write and write/write).

### 2.5 Mapping to our Rocq model

| Clash | Our Rocq model |
|---|---|
| `Signal dom a` (waveform) | `sig a := nat -> a` (values over the global timeline) — already used in `Bram.v` (`ops : nat -> PortOp`) |
| Combinational transition function `s -> i -> (s, o)` | A pure `machine_next : MachineState -> MachineInput -> MachineState` (no time) |
| `mealy` lifting (register + clock + reset + enable) | A sequential lifting `machine_at : MachineState0 -> (nat -> MachineInput) -> nat -> MachineState` (analogous to `mem_at` in `Bram.v`) |
| `Clock dom` / `DomainConfiguration` (static period/edge/reset) | `ClockDomain` (a strictly-increasing embedding of local cycles into the global timeline) — a *dynamic* embedding, more general for proofs (captures arbitrary relative frequencies/phases) |
| Multi-domain component (multiple `Clock dom`) | `Bram.v`'s `Actor` / `mem_at_global` / `domain_crossing` / `preservation` (multi-clock-domain lift) |
| `BlockRam.Model` (`cycleOne`/`cycleBoth` + `tdpbramModel`) | `Bram.v` (`PortOp` / `step_mem` / `read_data` with 1-cycle latency / `mem_at` / dual-port / multi-domain) — already very close |
| `unsafeSynchronizer` + dual FF (CDC) | Not yet present; needed only if the machine crosses domains |

**Key insight.** Clash separates the *combinational next-state logic* (pure
functions, no time) from the *sequential lifting* (register unfolding over the
clock). Our current `reduce_step` **conflates the two** — it is a "big-step"
that performs the whole reduction at once. The Clash-style fix: make the
combinational core explicit (a per-cycle next-state function) and lift it into a
per-cycle trajectory.

---

## 3. Proposed design (Option B, Clash-inspired)

The explicit machine is the primary "RTL-like" model. `reduce_step` is kept as
its **functional abstraction** (the B4 correspondence target, unchanged); the two
are related by a refinement theorem. No existing work is thrown away — it becomes
the abstraction the machine refines.

### 3.1 Waveform type

`sig a := nat -> a` — a value over the global timeline (Clash's `Signal dom a`).
Already used in `Bram.v`.

### 3.2 Machine state

`MachineState` bundles:
- the **reducer FSM state** (phase + sub-state + in-flight transfer context: value, size, cycle index);
- the **channel connector states** (tx state, rx state);
- the **`Memory P L` bundle** (the four regions + allocator state);
- the **status**;
- (possibly) **read-pipeline registers** for the 1-cycle BRAM latency.

### 3.3 Combinational core (pure, no time)

Per-component combinational next-state functions (the "combinational logic"):
- `reducer_comb : ReducerState -> ChIn -> MemReads -> (ReducerState, ChOut, MemWrites)` — the reducer's next-state logic (the FSM's combinational part).
- `tx_comb : TxState -> … -> (TxState, Signals)` — the transmitter's next-state + driven signals.
- `rx_comb : RxState -> Signals -> (RxState, option Data)` — the receiver's next-state + captured data.
- `step_mem : mem -> PortOp -> mem` — the BRAM's single-cycle step (existing in `Bram.v`).
- `machine_next : MachineState -> MachineInput -> MachineState` — the whole machine's next-state function (composition of the above).

### 3.4 Sequential lifting (the "registers")

`machine_at : MachineState0 -> (nat -> MachineInput) -> nat -> MachineState` —
unfolds `machine_next` over the global timeline (analogous to `mem_at` in
`Bram.v`, and to Clash's `mealy` lifting). Each component's state is a "register."

### 3.5 Clock-domain parameterization

The machine runs in a `ClockDomain` (our embedding). Components in different
domains are interleaved on the global timeline (the `Bram.v` `Actor`/
`mem_at_global` pattern). The reducer's FSM ticks on the reducer domain's ticks;
the BRAM ports tick on their respective domains.

### 3.6 Component composition

Each component is a signal transformer (input waveforms → output waveforms). The
machine is their composition. Reasoning is about waveforms, not about a monolithic tick.

### 3.7 Refinement theorem (the key lemma)

Starting from a **quiescent** state (between steps), the machine executes exactly
one logical `reduce_step` and returns to a quiescent state after exactly
`step_cycles` global ticks, with:
- the machine's memory = the logical step's result memory;
- the status updated identically.

Plus:
- **Quiescence / no-in-flight:** the machine is quiescent exactly at step
  boundaries; at the first `succeeded` tick there are no in-flight transfers or
  writes (this is B5's property 10, and it becomes stateable).
- **Data integrity:** via `transfer_correct` (channel) + the BRAM storage theorems.

### 3.8 What this achieves

- Makes the channel + BRAM per-cycle layers **live** (they become part of the machine's datapath).
- Makes "cycle-accurate / cycle-precise" a **proved property of the machine's trajectory** (not just the cycle count).
- Makes B5's per-cycle properties (Progress, Status stability, No-in-flight-at-success) **stateable and provable**.
- Preserves all existing work: `reduce_step` stays the functional spec (B4's correspondence target, unchanged); the machine is a refinement of it.

---

## 4. Open design decisions (to settle in the detailed plan)

1. **Where the BRAM's 1-cycle read latency sits relative to the channel protocol.**
   Current `step_cycles` counts only channel transfer cycles (`2 + ceil(size/width)`
   per transfer). If the machine pipelines BRAM reads *on top of* channel cycles,
   the count changes. The natural RTL reading: the channel is the bus between the
   reducer and the BRAM port, and read latency is part of the protocol (data
   arrives one cycle after the address is driven) — this must be pinned down so
   `step_cycles` stays the right count.
   **Recommended resolution:** the BRAM read latency is *subsumed into* the channel
   protocol — the transfer's data cycles are the cycles in which the BRAM reads and
   the data is captured (address driven at the start of the data phase, data
   captured one cycle later, during the data phase). This keeps `step_cycles`
   unchanged (it is already proved and used by `Schedule.v`). The alternative
   (read latency adds an extra cycle per read on top of the channel transfer)
   would require revising `step_cycles`, which is avoided.
2. **OOM mid-step.** The logical model treats the splice as atomic on failure (no
   partial changes). The machine must either **pre-check availability** before
   committing writes (credit-based flow control — what real hardware does) or
   **roll back**. A real design decision.
3. **Half-duplex arbitration** for two-way channels (the direction control line).
4. **Which clock domain** the machine runs in (likely single for now; `ClockDomain`
   supports several).
5. **Static vs. dynamic domain view.** Clash's domain is a *static*
   `DomainConfiguration` (period/edge/reset kind/init behavior/polarity); ours is
   a *dynamic* embedding (tick function). Decide whether to add a static
   configuration view alongside the dynamic embedding, or keep only the dynamic one.

---

## 5. Relationship to existing work

- **Reused (unchanged):** `Memory.v` (layout, encoding, allocators), `Control.v`
  (stack, status), `Datapath.v` part 1 (channel protocol, `transfer_correct`),
  `Bram.v` (BRAM model), `ClockDomain.v` (time), `Schedule.v` (phase timing),
  `reduce_step` (functional spec).
- **Added:** the explicit machine (waveform type, machine state, combinational
  core, sequential lifting, refinement theorem, quiescence / no-in-flight).
- **Possibly extended:** the channel (add transition functions for
  `tx_state`/`rx_state` if the machine needs them as stateful connectors);
  `Bram.v` (if the machine needs a `BlockRam.Model`-style per-cycle step with
  explicit output registers — though `step_mem`/`read_data` may suffice).

---

## 6. Proposed task breakdown (draft)

A new task (call it **B3.5**, inserted between B3 and B4):

| Subtask | Content |
|---|---|
| S1 | Waveform type + `MachineState` record. |
| S2 | Combinational core (per-component next-state functions: `reducer_comb`, `tx_comb`, `rx_comb`, `machine_next`). |
| S3 | Sequential lifting (`machine_at`). |
| S4 | Refinement theorem (machine refines `reduce_step`: after `step_cycles` ticks from a quiescent state, memory = logical result, status updated identically). |
| S5 | Quiescence / no-in-flight at step boundaries + at the first `succeeded` tick. |
| S6 | Integration + self-contained documentation (D8). |

---

## 7. Process obligations

- **Record the silent descoping** (a `docs/design.md` entry + a comment on #19):
  the reducer was implemented as a logical/behavioral model with the channel as a
  cost model, rather than the explicit datapath the issue asked for.
- **Update the hub (#13) / B5 (#21)** to reflect that the per-cycle properties are
  now proved about the explicit machine.

---

## 8. Sources

- Clash home: <https://clash-lang.org/>
- `clash-lib` (compiler as a library): <https://hackage.haskell.org/package/clash-lib>
- `clash-prelude` (Prelude library): <https://hackage.haskell.org/package/clash-prelude>
  - `Clash.Explicit.Signal` — `Signal`, `Clock`, `Reset`, `Enable`, `Domain`,
    `DomainConfiguration`, `KnownDomain`, `delay`/`register`/`dflipflop`,
    `unsafeSynchronizer`.
  - `Clash.Explicit.Mealy` / `Clash.Explicit.Moore` — `mealy`/`moore` FSM primitives.
  - `Clash.Explicit.BlockRam.Model` — `cycleOne`/`cycleBoth`, `tdpbramModel`,
    `TdpbramModelConfig`, `getConflict`/`Conflict`.
