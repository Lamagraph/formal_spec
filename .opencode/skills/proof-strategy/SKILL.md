---
name: proof-strategy
description: Use when a subtask introduces a proof (any theorem or lemma to be proved). Multi-agent proof protocol orchestrated by the parent: 4 parallel read-only analysts propose the proof structure (each writes a .md report), the parent synthesizes the best structure into the detailed plan, up to 4 parallel worktree-isolated workers prove independent parts, and on systematic struggle (Blocked or >=2 failed approach families) up to 4 analysts run a global analysis (statement correctness, settings consistency, design gaps) before the parent revises the plan or escalates.
---

# Proof Strategy (multi-agent proof protocol)

The outer orchestration for proofs. The **`proving` loop** (rocq-mcp — the
only proving and investigation method; coqtop REPL last resort) is the inner
loop its analysts and workers use (recipes and pitfalls: the `proving`
skill). Analysts and workers MUST use rocq-mcp and MUST NOT run `rocq c` or
`dune build` to debug a proof (the `proving` skill);
**subtask-loop** is the execution model (fresh subagents, parent as sole
interface to the user, report discipline, Blocked protocol). This skill
defines only the proof-specific deltas: the roles, the phases, the report
formats, and worktree isolation.

## When to use

Any proof-bearing subtask (definition: the proof-phase exception in the
`subtask-loop` Execution Model) runs this protocol — regardless of expected
size (pure-definition subtasks without proofs do not). The statement-audit
lens makes the structure phase cheap insurance: a wrong statement is caught
before proof effort is spent.

Per the proof-phase exception in the `subtask-loop` Execution Model, the
**parent executes the subtask cycle directly** for proof-bearing subtasks
(the steps and report format are unchanged); this protocol replaces only the
Prove step.

## Roles

- **Analyst** (Phases 1 and 3): fresh subagent, **read-only**. May read
  code/docs, run `dune build` (to resolve compiled `.vo` files), and use
  rocq-mcp read-only (`rocq_query` for `Search`/`Check`/`Print`/`Locate` and
  `Compute` counterexample probes, `rocq_toc`, `rocq_assumptions`; coqtop
  REPL only as a last resort when `rocq_health` confirms MCP is down — the
  `proving` skill). Must NOT edit `.v` files, commit, or modify plan files.
  Writes exactly one `.md` report at the path the parent specifies.
- **Worker** (Phase 2): fresh subagent working in **its own git worktree**.
  Proves its assigned lemmas, builds, and commits inside the worktree. Never
  touches the feature branch, plan files, or the user.
- **Parent**: orchestrates everything — spawns analysts/workers, synthesizes
  reports, integrates (squash-merge), commits on the feature branch,
  escalates blocks.

Every spawned subagent follows the `subtask-loop` execution model (fresh,
depth 1, parent as sole interface to the user); the parallelism here is the
sanctioned exception to its Sequential rule.

## Phase 1 — Structure (4 parallel analysts)

The parent spawns 4 analysts **in parallel**. Each prompt is self-contained
(subtask spec, the exact statement(s) to prove, the accumulated context
digest, proof aids — content per the `subtask-loop` parent duties) plus one
**lens**, and the instruction to load **this** skill and follow the Analyst
role — not the `subtask-loop` cycle (whose template would drag in Depth 1
and the full implement/commit/mark-done cycle). The four lenses are defined
once here and reused in Phase 3:

1. **Infrastructure** — what already exists (lemmas, definitions, invariants,
   tactics, Stdlib material) and how to build on it.
2. **Statement audit** — is the statement correct in global settings? Hunt
   counterexamples (`Compute` on concrete inputs, QuickChick probes); check
   statement ↔ actual definitions/encoding consistency.
3. **Structure** — lemma decomposition, induction strategy, dependency
   graph, which parts are independent (parallelizable).
4. **Design gaps** — global design gaps, missing infrastructure, layering
   issues, alternative formulations.

Each analyst writes its report to
`tasks/proof_notes/<issue>/<subtask>/analysis-<i>.md` (`i` = lens number,
fixed mapping). **Mandatory skeleton** (prevents omissions):

```
# Proof Structure Analysis — S<n>: <title> (lens: <name>)
## Statement
- Exact Rocq signature(s) to be proved
## Landscape
- Relevant existing lemmas/definitions/invariants (name, module, one-line relevance)
## Proposed proof structure
- Lemma decomposition (name, statement, one-line justification each)
- Dependency graph (which lemma depends on which)
- Independence marking (which lemmas can be proved in parallel)
- Strategy per lemma (induction / case split / tactic family)
## Risks and open questions
## Recommendation
- Top-3 recommended next steps
```

The analyst's final message is a 3–5 line summary pointing at the report
file.

## Phase 2 — Synthesis + parallel workers

The parent reads all 4 reports, compares the structures, and merges the best
one. The result is appended to `tasks/detailed_plan.md` as a
`#### Proof Plan` subsection under the subtask's entry — the detailed plan
is the single source of truth for subtask execution, and the existing issue
mirror (`scripts/sync_plan_comment.py`) carries it; there is no separate
proof-plan file and no second persistence channel:

```
#### Proof Plan
- Final statement(s)
- Lemma decomposition (final, ordered)
- Dependency graph
- Independent groups (for parallel workers)
- Per-lemma strategy + proof aids (tactics, Stdlib lemmas, patterns)
- Rejected alternatives (and why)
```

If the structure splits into **independent subgoals** (disjoint lemmas, no
mutual dependency), the parent spawns **up to 4 workers in parallel**, one
per independent group. Each worker gets a detailed guide: its worktree path,
the assigned lemmas with statements and strategies from the Proof Plan, the
context digest, proof aids, and the instruction to follow the Worker protocol
of this skill — not the `subtask-loop` cycle (in particular: never touch plan
files, never commit on the feature branch).

**Worker protocol:**

**Loop prevention (mandatory):** the worker must not spin — every turn ends in
a concrete tool call (no reasoning-only turns), no retrying a failed approach
(change strategy or report Blocked), and escalate on grind (stuck on the same
subgoal 2× → report the exact stuck `Goal` + what was tried). There is NO
tool-call cap (tool calls are cheap; hard lemmas need many iterations) — the
constraint is on *spinning*, not on volume. See the `subtask-loop` skill
"Child duties" for the full block.

1. Work only inside the assigned worktree — its own branch cut from the
   feature branch HEAD (harness worktree tool, or
   `git worktree add <dir> -b <branch> <feature-HEAD>`).
2. **Verify the worktree's rocq-mcp before proving** (the `proving` skill,
   "Worktree setup"): `dune build` green in the worktree, then
   `rocq_start` on a known-good theorem in the target `.v` returns a
   `state_id` (not a `rocq_error`). If it fails (e.g. an ambiguous bare
   import), report **Blocked** with the exact error — do not write
   unverified proofs or fall back to `dune build`-debugging.
3. Prove the assigned lemmas in a rocq-mcp session (`rocq_start` on the
   `.v` file **in the worktree**, `rocq_check` / `rocq_step_multi` to
   explore); write the working proofs into the file, then verify with
   `rocq_compile_file` (the session is stale after the file edit — do not
   continue it). **Large files:** follow the `proving` skill "Large files" —
   `rocq_start` loads the file into pyrocq, not the worker's context; work via
   targeted `grep -n` + ~40-line `read` windows and **never read the whole
   file** (a big file read whole silently blows the worker's context budget
   and it no-works).
4. Gate: `dune build` green **in the worktree** (per the `build` skill). No
   `Admitted`/`Admit`/`Abort`.
5. Commit in the worktree (checkpoint; the message is transient — the
   parent's squash commit carries the canonical message per
   `git-workflow`).
6. Report: status, lemmas proved, worktree commit hash, proof techniques
   that worked, pitfalls/dead ends. If stuck: **Blocked** with the handoff
   evidence below.

**Cycle discipline.** Each proving cycle is: explore (`rocq_check` /
`rocq_step_multi`) → write the winner to the file → checkpoint
(`rocq_compile_file` + `dune build` + worktree commit). At every
checkpoint, a 3-line **drift check** against the Proof Plan: still the
assigned lemma? still the planned strategy? any statement drift? Two
consecutive drifted checkpoints → stop and report **Blocked** with the
drift analysis.

- **Header fence.** The declaration header (statement) is immutable. If
  the statement looks wrong, stop and report **Blocked** — a statement
  revision is a design decision the parent escalates; never edit the
  statement to make a proof go through.
- **Stuck criteria (soft).** Stop and report **Blocked** when any of:
  the same failure pattern 2–3 times, the same build error twice, or no
  progress across 3 cycles. There is no hard cycle budget — the parent
  decides what happens next.
- **Handoff evidence.** A Blocked report must carry: the exact `Goal`
  state, the search queries attempted, the candidates tried with their
  `rocq_step_multi` outcomes, and the errors encountered.

Notes:

- A fresh worktree means a full `dune build` (slower first build) — the
  accepted cost of isolation.
- Assignments must be **disjoint** (distinct files where possible; disjoint
  regions if sharing a file) so the parent's merges are clean.
- If the proof does not split, a single worker (or the parent directly)
  follows the Proof Plan.

**Shared MCP backend.** All analysts and workers share the parent's single
rocq-mcp connection (one server process, one pyrocq). Parallel use is safe
by design — states are addressed by explicit `from_state` and
LRU-protected; the cost is latency, not correctness. Rules:

- A child must **never** call `rocq_start(..., force_restart=True)` — it
  kills pyrocq under every peer. If a `state_id` is lost, re-`rocq_start`.
- Each worktree auto-resolves its own workspace (the `dune-project`
  marker), so workspaces do not bleed across worktrees. But a worktree's
  `rocq_start` still requires the worktree to be **built** and the source to
  have **unambiguous imports** (a bare `Require Import X.` whose short name
  exists in >1 theory is ambiguous under rocq-mcp's `-R` load paths) — see
  the `proving` skill, "Worktree setup". The parent prepares each worktree
  (build + verify `rocq_start`) before dispatch.
- The parent may call `rocq_diag` between dispatches to spot contention
  (live states, memory, recent errors).

**Parent integration:**

1. Verify each worker report against reality (commit exists on the worktree
   branch, build green there).
2. Squash-merge each worker branch into the feature branch (sequentially),
   resolving any conflict (rare when assignments are disjoint).
3. One commit carrying the subtask's SN identifier (per `git-workflow`) —
   one commit per subtask is preserved.
4. Remove the worktrees (inspect before any force removal).
5. The parent's `dune build` after integration is the authoritative gate.

**Bounded uncommitted work:** workers commit checkpoints in their worktrees,
so the feature branch never holds more than one subtask's worth of
uncommitted work.

## Phase 3 — Global analysis on systematic struggle

**Trigger:** a worker reports **Blocked** on a goal, or the same goal fails
under **≥2 distinct approach families** (e.g. both induction and case split
fail). The problem may not be local — the statement or the global settings
may be at fault.

The parent spawns up to 4 analysts (the same 4 lenses, focused on the stuck
goal; each prompt includes the stuck goal's exact `Goal` state and the
approaches tried from the worker report). Each writes
`tasks/proof_notes/<issue>/<subtask>/global-analysis-<i>.md` with this
**mandatory skeleton**:

```
# Global Analysis — <stuck goal> (lens: <name>)
## Stuck goal
- Exact Goal state, module, approaches tried
## Statement correctness
- Verdict: correct | incorrect | unknown + evidence (counterexample term, or argument)
## Settings consistency
- Mismatches between the statement's assumptions and the actual definitions/encoding (or "consistent")
## Global design gaps
- Missing infrastructure/lemmas/definitions, layering issues (or "none found")
## Recommendation
- Concrete plan to proceed (revise statement / add infrastructure / new strategy / descope)
```

The parent synthesizes a verdict and acts:

| Verdict | Action |
|---|---|
| Statement incorrect | Escalate to the user (statement revision is a design decision) — per the `subtask-loop` Blocked Work Protocol |
| Settings inconsistent with the statement | Escalate to the user (encoding/definition change is a design decision) |
| Missing infrastructure (small) | Parent adds it to the Proof Plan and re-dispatches workers |
| Proof-strategy issue | Revised Proof Plan + guided workers (fresh worktrees, detailed hints from the analysis) |

Durable findings (wrong statements, design gaps) are recorded through the
**existing channels only**: `## Design Notes` in `tasks/detailed_plan.md`
(template per the `planning` skill) and/or issue comments per the Blocked
protocol. This skill defines no new persistence format.

## Boundaries

- The `proving` loop is the inner loop for analysts and workers (the
  `proving` skill).
- Execution model, report discipline, Blocked protocol, and "done" criteria:
  the `subtask-loop` skill.
- Commit format and merge procedure: the `git-workflow` skill.
- The Proof Plan and raw analyst reports: location and persistence rules per
  the `tasks/` README.
