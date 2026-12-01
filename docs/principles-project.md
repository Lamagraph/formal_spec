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

The load-bearing principles are **P1–P3** here, alongside **A1–A3** and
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

---

## Source

Distilled from project practice and the two-layer-gap analysis in
[`explicit-datapath-machine.md`](explicit-datapath-machine.md) (§1.3).
