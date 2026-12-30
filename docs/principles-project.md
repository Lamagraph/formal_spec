# Design Principles — Project-Wide

Standing design guardrails that apply to the **whole project** — every layer,
every task. This file is the anchor of the design-principles family:

- [`principles-project.md`](principles-project.md) — this file (project-wide)
- [`principles-arch.md`](principles-arch.md) — the RTL-like (`Arch`) layer
- [`principles-math.md`](principles-math.md) — the mathematical core
  (`Basics`, `INet`)

## Family & alignment

The three files are one family of standing design guardrails and MUST be
mutually consistent. A principle stated generally lives in the most general
file it applies to; a layer file may *sharpen* a general principle for its
layer but must never weaken or contradict it. A detected conflict is recorded
(task issue / comment) and resolved before either file is changed.

## Usage

These are **guardrails, not suggestions.** Each principle is a prescriptive
rule (MUST / NEVER), the rationale (the *why*), and a **smell** — a concrete
red flag that a design is violating it. When designing, coding, proving, or
reviewing, check the work against the applicable family files; a hit on a
smell is a blocking finding.

The load-bearing principles are **P1–P6** here, alongside **A1–A3** and
**A9–A11** in [`principles-arch.md`](principles-arch.md).

---

**P1. A concrete model refines an abstract/functional model, and the
refinement is proved.** When you have a functional spec (a big-step) and a
concrete, finer-grained model (e.g. per-cycle), relate them by a *proved*
refinement theorem: from a quiescent state, the concrete model reproduces the
functional step's result after exactly the right number of steps.
*Why:* this is how you get both tractable functional proofs *and* a
fine-grained concrete model without duplicating the proof — the central lesson
of the two-layer gap (see
[`explicit-datapath-machine.md`](explicit-datapath-machine.md) §1).
*Smell:* a concrete model and a functional spec that are both "true" but with
no lemma connecting them; or the connection asserted in a comment.

**P2. Every design decision is recorded before implementation.** A decision —
especially a descoping or a choice between alternatives — MUST be written down
(task issue / design doc) *before* code is written.
*Why:* undocumented decisions are how a spec drifts from its intent; a silent
descoping is the worst case.
*Smell:* an issue that asks for X, a plan that builds Y, and no comment
explaining X→Y.
*Operational home:* the `workflow-management` skill (Core Rules).

**P3. A model's claims must match its structure.** If a model is named
"cycle-precise" or "a state machine," its structure MUST actually have a
per-cycle trajectory and explicit state. Naming a big-step function a "state
machine" is a defect, not a shorthand.
*Why:* the name is a claim; the structure must substantiate it, or the name
misleads every future reader.
*Smell:* a module header calling something a "multi-cycle state machine" where
one call jumps over all cycles.

**P4. Locality — a module owns its state; state is explicit, never ambient.**
A module MAY keep *inner* (encapsulated) state — that is what makes it a
self-contained unit. It MUST NOT read or write *shared global* (ambient)
state. Everything that crosses a module boundary is passed explicitly through
the module's declared interface. A shared *resource* (e.g. a BRAM — a shared
array of cells) is permitted, but it MUST be accessed **only through its
designated controller**; direct access to a shared resource from any other
module is forbidden. Logically, memory may be partitioned into independent
regions, each owned by its controller.
*Why:* Encapsulated inner state is what makes a module independently
understandable, testable, and provable; shared ambient state is what destroys
compositionality — it creates hidden coupling, so a module can no longer be
reasoned about in isolation. Routing every access to a shared resource through
a single controller keeps the coupling explicit and local. *(Sharpened in the
Arch layer by A4 — clocks are parameters, never globals — and A7 — a component
is a waveform-to-waveform function.)*
*Smell:* a module whose behavior depends on state not in its declared
interface (an implicit global); two modules that coordinate through an ambient
variable rather than an explicit interface; direct access to a shared resource
(e.g. a BRAM) from a module other than its controller.

**P5. Single responsibility — one module, one function.**
Each module has exactly one responsibility. If a module grows past a single
responsibility, split it.
*Why:* A module with one responsibility has a clear, stable interface and
composes and reuses freely; a module with several couples them, so a change to
one forces changes to the others and breaks reuse.
*Smell:* a module that does two things (e.g. a reducer that also owns the
channel protocol); a catch-all "utils"/"helpers" module; a module that grew by
accretion.

**P6. Compositionality — pure composition is how complexity is built.**
Complex designs are built by *composing* smaller modules; pure composition is
the primary mechanism for creating complex designs. **Locality (P4) and single
responsibility (P5) are what preserve it.**
*Why:* Composition is the only way to build complex designs that stay
understandable and provable — each module is reasoned about locally, and the
whole is their explicit composition. Anything that bypasses composition (a
monolith, a shared global) defeats this. *(Sharpened in the Arch layer by A7 —
the machine is the composition of its components — and A3 — a pure core lifted
by a thin generic unfolding.)*
*Smell:* a monolithic module that does the whole computation; a design whose
"glue" is implicit rather than an explicit composition; a component that cannot
be used in isolation.

---

## Source

Distilled from project practice and the two-layer-gap analysis in
[`explicit-datapath-machine.md`](explicit-datapath-machine.md) (§1.3).
