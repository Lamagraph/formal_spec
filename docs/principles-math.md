# Design Principles — Math (Basics / INet)

Standing design guardrails for the **mathematical core** — `src/Basics.v` and
`src/INet/` (encodings, equivalences, the abstract interaction-net model).
Part of the design-principles family; usage and the alignment rule:
[`principles-project.md`](principles-project.md).
Sibling: [`principles-arch.md`](principles-arch.md).

This file is seeded; grow it as the INet layer matures. A standing candidate
is the general form of A11 from [`principles-arch.md`](principles-arch.md):
*quantitative claims must be backed by constructed witnesses, not asserted
counts.*

---

**M1. An encoding ships with its equivalence to the reference.** Any new
encoding or algorithm variant MUST state its equivalence requirement ("must be
equivalent to X") and carry a proved equivalence lemma relating it to the
reference encoding.
*Why:* an encoding without an equivalence lemma is an unconnected island —
nobody can tell whether it computes the same thing, and the duplication check
has no anchor. Building the equivalence in from the start (rather than
retrofitting) keeps encodings composable.
*Smell:* a new encoding/variant with no equivalence lemma and no stated
"equivalent to X" requirement in the task.
*Operational homes:* the `planning` skill (task authoring: "Specify
equivalence requirements"); the `subtask-loop` skill (step 5, Equivalence
check).

**M2. Statements are as general as the task requires.** Theorem/definition
statements MUST be as general as the task requires and no weaker than needed;
no accidentally over-strong hypotheses; required polymorphism (over agent
arities, over the memory model, etc.) MUST be made explicit.
*Why:* an over-strong hypothesis silently narrows reuse; an under-general
statement forces bespoke re-statements at every use site — both are
duplication in disguise.
*Smell:* a lemma with a hypothesis no proof actually needs, or a definition
hardcoded to one arity/model where the task requires polymorphism.
*Operational home:* the `code-review` skill (Statements check).

---

## Source

Distilled from project practice (the existing operational checks referenced
above), framed as guardrails per the family convention.
