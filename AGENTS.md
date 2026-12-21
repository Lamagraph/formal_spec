# AGENTS.md

LamaGraph **formal_spec** is a Rocq development (Rocq 9.3, dune build, MIT)
giving a formal specification of an **interaction-nets-based co-processor
(accelerator) architecture**: the abstract interaction-net model, the concrete
architecture, and the equivalence between them.

This file is an **entrypoint / TOC only** — details live in the skills linked
below and in `docs/`.

## Start here

At the start of every session, load the `workflow-management` skill
(`.opencode/skills/workflow-management/SKILL.md`) first, before doing anything
else. It drives the loop: plan → feature branch → subtasks → review → quality
gate → merge, and points to the other workflow skills below.

Also load the design-principles family — `docs/principles-project.md`,
`docs/principles-arch.md`, `docs/principles-math.md` — the standing design
guardrails for the project. They apply to all design, coding, and proving
work; a hit on a smell is a blocking finding.

## References

References for writing and reviewing Rocq proofs. Consult them when writing
or debugging proofs, and when reviewing proof quality:

- **Project cheatsheet** — `docs/rocq-cheatsheet.md`: the first stop.
  Distilled from the two official sources below, plus field notes from proof
  subagents (symptom → fix). Its curation policy keeps the official content
  authoritative.
- **Rocq reference manual** — the authoritative reference for the Rocq
  language, tactics, and standard library:
  <https://rocq-prover.org/refman/index.html>
- **Coq tactics cheatsheet** — a quick tactic reference:
  <https://www.cs.cornell.edu/courses/cs3110/2018sp/a5/coq-tactics-cheatsheet.html>

## Main Principles

* **Documentation is about "What" and "Why". Skills are about "How".**
* This file is a short entry point for a fast, cold, error-free start.
* **Only one source of truth. No duplicates.** Each thing — in code, issues,
  PR descriptions, and docs — is described exactly once. Use generalization,
  cross-references, and links to avoid duplication. Find what you can to reuse
  before creating something new.
* **Adopt existing libraries, don't reinvent them.** Before defining
  foundational material, search for an existing Rocq/Coq library (opam,
  GitHub) and adopt it; only roll your own if nothing fits, and record the
  decision (see the `reusing` skill).
* **Source-of-truth hierarchy: code (`.v`), scripts, CI configs > docs.** If a
  fact can be extracted from the sources, scripts, or CI configs, it is not
  duplicated in docs. Docs hold only what cannot be unambiguously reconstructed
  from code: design decisions, non-trivial constraints. Skills stay thin
  pointers to docs, code, or CI — they never re-describe them.
* **A proof that compiles is the unit of verification.** A module that checks
  under `rocq` has all its definitions and proofs verified. There is no
  separate "test run" for a theorem. QuickChick and extraction tests apply to
  *definitions* where empirical checking adds value.
* **rocq-mcp is the only proving and investigation method — the build is the
  gate, not the debugger.** All proof development and all semantic
  investigation of `.v` files (signatures, bodies, computed values, axiom
  dependencies, existing lemmas) go through rocq-mcp (`rocq_start` /
  `rocq_check` / `rocq_step_multi` / `rocq_query` / `rocq_toc` /
  `rocq_assumptions`). `dune build` is ONLY the final gate — it is never a
  proof-debugging tool. Running `rocq c` or `dune build` to *debug* a proof is
  FORBIDDEN: the moment a proof fails, the next action is `rocq_start` at the
  error position. The `Write` → `dune build`/`rocq c` → `grep error` loop is
  the #1 anti-pattern — it re-pays the import cost every iteration and cannot
  see mid-proof state. Before any `.v` work, run `rocq_health` (once per
  session); if it fails, load the `doctor` skill — never fall back to the
  build loop as a proving method. (Working method: `subtask-loop` Prove / Test
  step; tool and recipes: `proving` skill.)
* **The RTL-like model is cycle-accurate and cycle-precise — and these
  properties are proved, not assumed.** The concrete co-processor model
  (`Arch`) is an RTL-like model of the hardware; the spec proves its
  cycle-accuracy and cycle-precision rather than taking them for granted.
  They are formalized and proved in the `.v` sources (the code is the
  specification); the design decisions behind their formalization are
  recorded in `docs/design.md`.
* **The Coq code is the specification.** The `.v` sources *are* the spec — not
  an implementation of an external document. No md or other file may carry
  specification content; `md` files are for development documentation only.
  Architecture-related design decisions are documented in the `.v` files
  (module headers / above the relevant definitions) so the rocqdoc-rendered
  code is **self-contained** and human-readable on its own — naming
  expressive, comments descriptive enough to stand without external
  explanation (see the `code-style`, `documentation`, and `add-theory`
  skills).
* **Tools, not instructions.** If an existing tool does the job, run the tool.
  No long manual procedures for regular tasks. If a regular task has no tool,
  the tool must be installed and configured appropriately.
* **Always learn, never forget** — encode patterns before the session ends.
* **Issues, pull requests, and their comments are a knowledge base.** Log
  task-related findings in the descriptions or comments of the respective
  issues/PRs. When facing a problem, first check whether a similar problem was
  already solved or described.

## Module layout

The target layout and the standing design decisions live in
[`docs/design.md`](docs/design.md) — the single source of truth for the
architecture. In short: `src/Basics.v` (leaf) → `src/INet/` (abstract model) →
`src/Arch/` (concrete co-processor) → `src/Correctness.v` (the equivalence).
Dependency direction is acyclic and points downward; `INet` never depends on
`Arch`.

## Skills

### Domain

| Skill | When to use |
|---|---|
| `.opencode/skills/build` | Building the project (compile + check) and running QuickChick / extraction tests |
| `.opencode/skills/add-theory` | Adding a new `.v` module to the specification |
| `.opencode/skills/build-docs` | Rendering the rocqdoc documentation |
| `.opencode/skills/doctor` | Diagnosing and recovering from toolchain / MCP / build problems (something is not working) |
| `.opencode/skills/code-style` | Rocq conventions before commit |
| `.opencode/skills/proving` | The MANDATORY method for any `.v` work: developing/debugging proofs, experimenting with tactics, and investigating definitions (signatures, bodies, computed behavior, dependencies) — rocq-mcp tools (the only proving method), coqtop REPL last resort |
| `.opencode/skills/golf` | Improving an existing proof (directness, clarity, check time, brevity) after it goes through |
| `.opencode/skills/proof-strategy` | Multi-agent proof protocol: 4-analyst structure phase, parallel worktree-isolated workers, global analysis on systematic struggle |

### Workflow / process

| Skill | When to use |
|---|---|
| `.opencode/skills/workflow-management` | Driving the overall task loop |
| `.opencode/skills/planning` | Global plans, atomic subtasks, task authoring |
| `.opencode/skills/subtask-loop` | Executing one atomic subtask |
| `.opencode/skills/git-workflow` | Branching, commits, merging |
| `.opencode/skills/reusing` | Finding existing code/docs to reuse, not duplicate |
| `.opencode/skills/user-guidance-transfer` | Recording user guidance verbatim |
| `.opencode/skills/documentation` | Mapping source changes to doc updates |
| `.opencode/skills/quality-gates` | The pre-merge gate that must pass |
| `.opencode/skills/code-review` | Whole-repo review before merge |
| `.opencode/skills/release` | Cutting a version of the specification |

Contribution templates (tasks, bugs, features) live under `.github/` and are
the source of truth for the required fields.
