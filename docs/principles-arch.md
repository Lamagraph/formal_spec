# Design Principles — Arch (RTL-like layer)

Standing design guardrails for the **RTL-like (`Arch`) layer** — the concrete
co-processor model (`src/Arch/`). Part of the design-principles family; usage
and the alignment rule: [`principles-project.md`](principles-project.md).
Sibling: [`principles-math.md`](principles-math.md).

Distilled from the study of how **Clash** (a functional hardware description
language) separates combinational from sequential logic and treats clock
domains as first-class; the full analysis lives in
[`explicit-datapath-machine.md`](explicit-datapath-machine.md) (§2).

The load-bearing clusters are **A1–A3** (the combinational/sequential split)
and **A9–A11** (explicit state + trajectory-backed cycle-accuracy). Any
`Arch` component should be checked against all of them, with those clusters as
the minimum bar.

---

## Theme 1 — The combinational / sequential split (the core idea)

**A1. Combinational logic is pure and time-free.** All next-state and datapath
logic MUST be a pure function `(state, input) → (next-state, output)` with no
reference to cycles or time. Time enters *only* through the sequential lifting.
*Why:* Clash's `mealy` transition function `s -> i -> (s, o)` is pure; that
purity is what makes the logic testable in isolation, composable, and refinable.
*Smell:* a "next-state" function that takes a cycle counter, that says "this
takes N cycles," or that mutates a global clock.

**A2. Sequential logic is explicit register unfolding over a clock.** State
changes ONLY by explicit register primitives (delay / register / flip-flop)
parameterized by a clock (and reset / enable). There is NO implicit "the step
takes N cycles."
*Why:* a model that jumps over cycles has no per-cycle trajectory, so
cycle-precision is unprovable. Clash's `register clk rst en i s` is the unit of
state change.
*Smell:* a function whose input is a state and whose output is a state "after
the operation," with the elapsed cycles returned as a side scalar.

**A3. A machine is a pure core lifted by a thin, generic unfolding.** Define
(a) a pure `next : State → Input → State` and (b) a lifting
`at : State₀ → (nat → Input) → nat → State` that unfolds `next` over the
timeline. The lifting MUST be a thin, reusable wrapper, not re-derived per
machine.
*Why:* this is the `mealy` pattern — it separates *what* the machine computes
from *when* it updates, and it is what keeps refinement proofs tractable.
*Smell:* the per-cycle unfolding logic inlined into each component instead of
shared; or `next` and `at` defined as one monolithic function.

## Theme 2 — Time and clock domains are first-class

**A4. Clock domains are first-class parameters, never globals.** Every
sequential component MUST be parameterized by the clock domain it runs in; a
component spanning *k* domains takes *k* clock parameters.
*Why:* Clash threads `Clock dom` / `Signal dom a` through everything; hiding
the clock in a global makes multi-domain designs unsound (metastability) and
unprovable.
*Smell:* a register or FSM that "just ticks" with no domain argument; two
components that share a clock by implicit convention.

**A5. A clock domain is a precise embedding, not a vague frequency.** A domain
MUST be a strictly-monotone embedding (local cycle → global tick) with a
defined frequency (tick density) and phase (offset).
*Why:* only an explicit embedding lets you prove domain-crossing properties
*uniformly for all* relative frequencies/phases. (This is where our
`ClockDomain` is stronger than Clash's static `DomainConfiguration` — keep it
that way.)
*Smell:* a domain described only by a period number, with no tick function to
reason about.

**A6. Clock-domain crossing is explicit and isolated.** Crossing domains MUST
go through a named, isolated synchronization construct — never by direct
signal sharing.
*Why:* CDC is the top source of hardware bugs; Clash isolates it in
`unsafeSynchronizer` + a dual flip-flop so it is reviewable and provable.
*Smell:* a signal from domain A read directly by logic in domain B with no
synchronizer in between.

## Theme 3 — Components compose as signal transformers

**A7. A component is a function from input waveforms to output waveforms.**
Each component (FSM, channel, memory port) MUST be specified as
`(input signals) → (output signals)`, and the machine MUST be their
composition.
*Why:* Clash components are `Signal dom i → Signal dom o` and "compose just
like their combinational counterpart" — this is the only way to build a
datapath by composition and reason about it module-by-module.
*Smell:* a component specified as a procedure that reads/writes shared memory
instead of a waveform-to-waveform mapping.

**A8. Interfaces are waveforms, not scalars.** Component boundaries MUST carry
waveforms (values over time); a component's contract is stated in terms of its
input/output waveforms.
*Why:* a scalar interface hides the timing; a waveform interface makes timing
part of the contract and thus provable.
*Smell:* a component whose port is a single value with the timing described
only in a comment.

## Theme 4 — State is explicit and complete

**A9. All state, including latency, is explicit in the machine state.** If an
element has latency (e.g. a 1-cycle read), the in-flight values MUST be
explicit fields (registers) of the machine state — not an implicit "the result
appears later."
*Why:* Clash's `BlockRam.Model` carries `prevOutA` / `prevOutB` as explicit
state precisely to model read latency; without in-flight state you cannot
prove "no in-flight actions at success" or reason about mid-step behavior.
*Smell:* a memory read whose result is "available next cycle" with no register
holding the in-flight value.

**A10. Quiescence, progress, and termination are predicates on the state.**
These properties MUST be definable as predicates over the machine state (e.g.
"no transfer in flight" = a predicate on the state).
*Why:* they are stateable *only if* the in-flight actions live in the state;
otherwise the property has no referent.
*Smell:* a "the machine is idle" claim that requires inspecting prose rather
than a state field.

## Theme 5 — Cycle-accuracy is trajectory-backed

**A11. Cycle-accuracy is a proved property of a trajectory, not an assumed
count.** "Cycle-accurate" MUST mean: there exists a per-cycle trajectory of
the concrete machine that realizes the computation, and its length matches the
protocol-derived count. A model that only asserts a count has no trajectory
and is *not* cycle-accurate.
*Why:* a count without a trajectory is unfalsifiable — nothing can be wrong
with it, so it proves nothing.
*Smell:* a `cycles : nat` returned by a step with no per-cycle state sequence
backing it.

## Theme 6 — Hardware semantics are explicit, not inherited

**A12. Memory semantics are stated and proved.** A memory model MUST state its
read latency, read-during-write behavior, and conflict-resolution rule, and
prove its storage properties. Conflicts MUST be detected and either resolved
by a documented rule or excluded by a stated precondition.
*Why:* Clash's `BlockRam.Model` makes conflicts explicit (`getConflict`);
"it's a BRAM" is not a specification.
*Smell:* a memory with a same-cycle read/write conflict whose behavior is
"undefined" with no precondition ruling it out.

**A13. Protocols are specified as signal waveforms and proved correct.** A
communication protocol MUST be specified as the per-cycle waveforms it drives
and the value the receiver reconstructs, with its correctness (receiver
reconstructs the sent value) proved.
*Why:* a protocol described only in prose is not a spec; Clash specifies
`tx_signals` + `rx_reconstruct` and proves `transfer_correct`.
*Smell:* a "handshake" described in a comment with no waveform definition and
no reconstruction lemma.

---

## Source

Distilled from the Clash study in
[`explicit-datapath-machine.md`](explicit-datapath-machine.md) (§2). Clash
references: <https://clash-lang.org/>, `clash-prelude`
(`Clash.Explicit.Signal`, `Clash.Explicit.Mealy` / `Clash.Explicit.Moore`,
`Clash.Explicit.BlockRam.Model`).
