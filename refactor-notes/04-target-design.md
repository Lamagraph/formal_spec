# 04 — Target Design: The Explicit Per-Cycle Machine

**Status:** proposed target (the "what it should be"). This is a *fresh* design,
not a port of `reduce_step`. It reuses the existing `Rtl`/`Bram`/`Channel`
primitives (making them *live*) and adds a controller + a machine composition.
Open decisions are flagged `[DECIDE]` and collected in `03-design-details.md`.

---

## 0. The core idea

The machine is a **synchronous datapath** composed of **waveform transformers**.
Each component (controller, memory unit, BRAM, channel) is a function from
input waveforms to output waveforms (A7/A8). The machine is their **composition**.
The combinational core is a **pure, time-free** next-state function (A1); the
sequential lifting is the **one generic `Rtl.unfold`** (A2/A3).

This is the Clash pattern (study in `explicit-datapath-machine.md` §2): separate
the *combinational next-state logic* (pure functions, no time) from the
*sequential lifting* (register unfolding over the clock). Today's `reduce_step`
**conflates the two** — it is a big-step that performs the whole reduction at
once and returns the elapsed cycles as a side scalar (the exact A2 smell). The
machine separates them: the per-cycle behaviour *is* the state trajectory, and
"cycle-accurate" becomes a **proved property of that trajectory** (A11), not an
assumed count.

**What this closes:** the two-layer gap (GI-1). The `Bram`/`Channel`/`ClockDomain`
per-cycle layers go from *proved-but-dead* to *live inside the datapath*. B5's
per-cycle properties (Progress, Status stability, No-in-flight-at-success) become
**stateable** as predicates on the trajectory (A10).

---

## 1. The architecture

```
                 ┌─────────────────────────────────────────────┐
                 │                 MACHINE                     │
                 │                                             │
   (external)    │  ┌──────────┐   channel    ┌──────────────┐ │
   reset/init ──►│  │CONTROLLER│◄────────────►│MEMORY UNIT   │ │
                 │  │ (Mealy)  │  (request/   │ (Mealy)      │ │
                 │  │          │   response)  │              │ │
                 │  └────┬─────┘              └──────┬───────┘ │
                 │       │ drives                   │ drives  │
                 │       ▼                          ▼         │
                 │  ┌──────────────────────────────────────┐  │
                 │  │            BRAM (Bram.v)             │  │
                 │  │   mem_at (contents) + read_data      │  │
                 │  │   (1-cycle latency, read-old)        │  │
                 │  └──────────────────────────────────────┘  │
                 └─────────────────────────────────────────────┘
```

- **CONTROLLER** (NEW): the reducer FSM. Coordinates the phases, decides what to
  read/write, accumulates loaded data, detects quiescence/success.
- **MEMORY UNIT** (NEW): sits on the memory side of the channel. Translates
  channel requests into `Bram.PortOp`s, drives the BRAM, and returns the
  read-data over the channel. This is what makes the channel *live* (it is the
  bus, per #19's "talks to the memory **through the channels**").
- **BRAM** (REUSED, `Bram.v`): the storage. `mem_at` (contents) + `read_data`
  (1-cycle latency, read-during-write = read-old). A waveform transformer.
- **CHANNEL** (REUSED, `Channel.v`): the bus. `tx_fsm`/`rx_fsm` Mealy machines
  move a `size`-bit value over `2 + ceil(size/width)` cycles.

`[DECIDE-1]` **Channel role.** Primary recommendation: the channel is the
**controller↔memory bus** (the diagram above), with a memory unit translating
requests to port ops. Alternatives:
  (a) *Direct ports* — the controller drives `Bram.PortOp`s directly; the
      channel is used only for inter-component links (then it is NOT in the
      core datapath and stays semi-dead — rejected, defeats the purpose).
  (b) *Hybrid* — addresses driven directly as port ops, data moved over the
      channel (asymmetric, awkward).
  The bus design (a memory unit) is the only one that makes the channel
  structurally live and matches #19. It costs a new memory-unit component + a
  request/response protocol (see `[DECIDE-2]`).

---

## 2. The components

### 2.1 The controller (NEW — the heart of the fresh design)

A `Rtl.Mealy` machine. Its **state** is the explicit in-flight context (A9):

```
ControllerState := {
  c_phase : Phase,            (* the current phase *)
  c_ctx   : PhaseCtx,         (* in-flight context for the current phase *)
  c_buf   : Buf               (* accumulated data: the agent being loaded/stored *)
}

Inductive Phase := PhIdle | PhLoadPair | PhLoadAgents | PhApplyRule
                  | PhWriteResult | PhUpdateStack.
```

`PhaseCtx` carries, per phase, the data needed to resume: the active-pair cell
(loaded), the two agent addresses + dimensions, the rule (decoded), the index of
the RHS agent/wire currently being written, the in-flight transfer's
`(size, value, cycle-index)`, etc. **Every in-flight value is an explicit field**
(A9) — there is no implicit "the result appears later."

Its **interface** (waveforms, A7/A8):
- **Inputs:** the channel rx output (`option nat`, the data arriving from the
  memory unit) and a *phase-enable* (whether a step is requested).
- **Outputs:** the channel tx request (`option (nat * nat)`, a `(size, value)`
  to send to the memory unit) and a *step-done* flag.

The controller's **combinational core** (pure, time-free, A1):
```
ctrl_next : ControllerState -> CtrlIn  -> ControllerState
ctrl_out  : ControllerState -> CtrlIn  -> CtrlOut
```
`CtrlIn`/`CtrlOut` are the per-cycle input/output bundles (the rx data, the tx
request, the step-done flag). No cycle counter, no "takes N cycles" (A1).

**The phases as control flow** (this is the *fresh* part — a hardware control
FSM, not a port of the five instantaneous functions):
- **PhIdle:** quiescent. If a step is requested and the AP stack is non-empty,
  issue a *pop* request over the channel → PhLoadPair. Else stay idle.
- **PhLoadPair:** capture the popped `ap_cell` from the rx data. → PhLoadAgents.
- **PhLoadAgents:** issue *read* requests for the two agents (one per word,
  `agent_words` words each); accumulate into `c_buf`. → PhApplyRule.
- **PhApplyRule:** decode the two types, look up the rule (pure, no memory).
  Compute the RHS splice plan. → PhWriteResult.
- **PhWriteResult:** issue *write* requests for each RHS agent (payload + port
  fields) and each RHS wire; dealloc the LHS agents. → PhUpdateStack.
- **PhUpdateStack:** issue *push* requests for the new active pairs. → PhIdle
  (quiescent, step done).

Each phase is a **sequence of channel transactions** (one per word / per agent /
per wire), so the phase spans multiple cycles *by construction* — the cycle
count *emerges* from the trajectory, it is not asserted (A11).

### 2.2 The memory unit (NEW)

A `Rtl.Mealy` machine on the memory side of the channel.
- **Input:** the channel rx output (a request: an opcode + address [+ data]).
- **Outputs:** the `Bram.PortOp` list (driven to the BRAM) and the channel tx
  request (the response: the read-data, or an ack).

It is a thin translator: request → port op(s) → (next cycle) read-data →
response. `[DECIDE-2]` the exact request/response encoding (opcode bits, how a
multi-word read is framed, how OOM is signalled) is an open detail.

### 2.3 The BRAM (REUSED)

`Bram.mem_at` (contents) + `Bram.read_data` (1-cycle latency, read-old). The
memory unit drives the port ops; the BRAM responds. The multi-region generalization
(IN/AP/wires/types) is the existing `Bram` list-of-`PortOp` core (one `PortOp`
per region per cycle, or separate BRAMs — `[DECIDE-3]`).

### 2.4 The channel (REUSED)

`Channel.tx_fsm`/`rx_fsm`. The controller's tx request drives the tx FSM; the tx
FSM's `Signals` drive the rx FSM; the rx FSM's `option nat` output feeds the
controller (and the memory unit, in the opposite direction). The existing
single-transfer conformance lemmas (`tx_fsm_conformance`/`rx_fsm_conformance`)
are the building blocks; a **stream-level** conformance (back-to-back transfers)
is needed for the machine (`[DECIDE-4]`, GI-8e/C5).

---

## 3. The machine state and the combinational core

```
MachineState := {
  m_ctrl : ControllerState,
  m_mc   : MemCtrlState,
  m_mem  : mem word,        (* BRAM contents; one per region in the full design *)
  m_tx   : TxState,
  m_rx   : RxState
}
```

The **combinational core** (pure, time-free, A1) — the whole machine's
next-state function, a composition of the component cores:
```
machine_next (st : MachineState) : MachineState :=
  let (tx_req, step_done) := ctrl_out st.m_ctrl (rx_out, ...) in
  let signals  := tx_out  st.m_tx  tx_req in          (* channel tx *)
  let rx_out   := rx_out  st.m_rx  signals in         (* channel rx *)
  let (port_ops, resp) := mc_next st.m_mc (rx_req) in (* memory unit *)
  let read_data := bram_read st.m_mem port_ops in     (* BRAM, read-old *)
  let mem'      := apply_ops st.m_mem port_ops in     (* BRAM write *)
  { m_ctrl := ctrl_next st.m_ctrl (rx_out, ...);
    m_mc   := mc_next'  st.m_mc ...;
    m_mem  := mem';
    m_tx   := tx_next st.m_tx  tx_req;
    m_rx   := rx_next st.m_rx  signals }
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
machine_at (st0 : MachineState) : sig MachineState :=
  unfold st0 machine_next (sig_const ())     (* autonomous: constant unit input *)
```
`Rtl.unfold` is the **one** sequential primitive (A2/A3). Each component's state
(`m_ctrl`, `m_mc`, `m_mem`, `m_tx`, `m_rx`) is a "register" — a slice of the
unfolded trajectory. There is no per-component parallel fixpoint (A3: the lifting
is thin and shared).

## 5. Clock-domain parameterization (A4/A5)

The machine runs in a `ClockDomain` (the existing strictly-increasing embedding).
For now: **single domain** (the reducer domain ticks every global cycle). The
`Rtl.Actor`/`sig_gated`/`Bram.ops_at` machinery already supports placing the
BRAM ports and the channel on (possibly different) domains — the multi-domain
extension is a parameterization, not a redesign (`[DECIDE-5]`). We keep the
**dynamic** embedding (tick function), not a static `DomainConfiguration`
(`[DECIDE-6]`) — it is strictly more general for proofs (A5).

---

## 6. The refinement theorem (the key lemma, A11)

**Refinement.** Starting from a **quiescent** state `q` (between steps) with
logical memory `M` and status `st`, the machine trajectory `machine_at q`
executes exactly one logical `reduce_step` and reaches a quiescent state `q'`
at global tick `t + step_cycles …`, where:
- the machine's memory at `q'` **equals** the logical step's result memory;
- the status at `q'` **equals** the logical step's result status;
- the trajectory is **quiescent exactly at step boundaries** (no in-flight
  transfer or write between steps).

This is the A11 payoff: "cycle-accurate" = *there exists a per-cycle trajectory
that realizes the computation and whose length matches the protocol-derived
count*. The count `step_cycles` is no longer an assertion — it is the **length
of a proved trajectory**. `reduce_step` is kept **unchanged** as the functional
spec / B4 correspondence target; the machine *refines* it.

**Supporting lemmas:**
- **Quiescence characterization:** `quiescent (machine_at q t) ↔` (controller in
  `PhIdle` ∧ tx idle ∧ rx idle/done ∧ no BRAM write pending). A predicate on the
  state (A10).
- **Data integrity:** via `Channel.transfer_correct` (the rx reconstructs the tx
  value) + the `Bram` storage theorems (a write is observed by a later read).
- **No-in-flight-at-success:** at the first `st_succeeded` tick, the quiescence
  predicate holds (B5 property 10, now stateable).

## 7. The B5 per-cycle properties (now stateable)

- **Progress:** `∀ t, ∃ t' ≥ t, t' - t ≤ K ∧ a reduction completes at t'` — a
  statement about the trajectory (a reduction completes = the controller returns
  to `PhIdle` with the reduction count incremented).
- **Status stability:** the status waveform is `in_progress^k · T^ω` — a
  statement about the status slice of the trajectory.
- **No-in-flight-at-success:** as above.

All three are **predicates on the trajectory** (A10) — impossible to state in
the current model (no trajectory, no in-flight state).

---

## 8. What is NEW vs REUSED

| Piece | Status | Notes |
|---|---|---|
| `Rtl` primitives (`sig`/`unfold`/`reg_init`/`Fsm`/`Mealy`/`Moore`/`Actor`/`sig_gated`) | REUSED | the substrate; unchanged. |
| `Bram` (`mem_at`/`read_data`/`PortOp`/multi-domain) | REUSED | the storage; the memory unit drives it. |
| `Channel` (`tx_fsm`/`rx_fsm`/`transfer_correct`) | REUSED + EXTENDED | the bus; needs stream-level conformance (`[DECIDE-4]`). |
| `Memory` layout/encoding/allocators | REUSED (as the *logical* reference) | the machine's memory unit re-implements the allocators as port-op sequences; the logical `Memory` bundle stays the B4 reference. |
| `Control` (stack, status) | REUSED (logical) + REGISTERED | the status becomes a register in the machine (GI-5); the logical stack stays the reference. |
| `reduce_step` | REUSED (functional spec) | unchanged; the refinement target. |
| **Controller** | **NEW** | the reducer FSM (the heart of the fresh design). |
| **Memory unit** | **NEW** | request→port-op translator (makes the channel live). |
| **Machine composition** (`machine_next`/`machine_at`) | **NEW** | the synchronous datapath. |
| **Refinement theorem + quiescence** | **NEW** | the A11/A10 payoff. |
| `Schedule.v` | **REMOVED/REWORKED** | it is a dead orphan (GI-8a); its generic helpers move to `Util.v` (#28). |

---

## 9. Folding in #28 and #30

**#28 (Util.v).** The new machine's controller and memory unit do a lot of
nat/bit/list arithmetic (chunking, prefix sums, list scans). The ~30+ generic
helpers currently buried as `Local` in `Memory`/`Datapath`/`Schedule`/`Channel`
(GI-8v) are extracted into a shared `src/Arch/Util.v` (bottom of `Arch`,
Stdlib-only) **before** the machine is built, so the machine *uses* the shared
helpers instead of re-deriving them. Several are deleted in favor of Stdlib
(`pow2_pos`, `mod_lt`, `range_lt`≈`Nat.range`, `inb_nat`≈`list_elemb`, `rep_pf`≈
`repeat`, …). This is a **prerequisite** subtask, not part of the machine itself.

**#30 (asymmetric port fields).** The IN-region agent encoding becomes
**asymmetric**: the main port (j=0) stores only `(pf_flag, pf_type)`
[`1+n` bits]; the aux ports (j≥1) store the full `(pf_flag, pf_type, pf_addr,
pf_port)` [`1+n+l+p` bits]. This shrinks the IN region by `N·(l+p)` bits and cuts
`agent_words`/traffic. Concretely it changes `agent_bits`/`agent_words`/
`agent_pf`/`agent_write`/`pack_pf`/`unpack_pf`/`valid_pf`/`in_wf` to be
**per-index-dependent** (a branch on `j = 0`). The **two-case type-recovery**
proof obligation arises: (1) address-keyed scan over AUX fields only (common
case); (2) fallback for the residual case (a main port wired to another agent's
aux port) via the active-pair partner / `ap_hint` / the retained `pf_type`. The
machine's controller uses the asymmetric encoding when loading/storing agents;
the logical `Memory` reference is updated in lockstep (M1: the encoding ships
with its equivalence). See `[DECIDE-7]` for the exact residual-case resolution.

---

## 10. The key design decisions (summary; detail in 03)

| # | Decision | Recommendation |
|---|---|---|
| DECIDE-1 | Channel role | **Bus** (controller↔memory) with a memory unit. |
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
