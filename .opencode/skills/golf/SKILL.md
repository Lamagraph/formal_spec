---
name: golf
description: Use when improving an existing proof that already goes through — making it more direct, clearer, cheaper to check, or shorter. Not for creating missing proofs (the proving skill) and not for finding issues in a task diff (the code-review skill).
---

# Golf (improve an existing proof)

Improve a proof that already goes through: more direct, clearer, cheaper to
check, or shorter. **The statement is immutable** — golf changes only the
proof body (helper extraction allowed; statement changes are a design
decision — escalate).

## When to use

- A proof works but is longer or more indirect than it needs to be.
- `code-review` flagged an ad-hoc tactic sequence a standard tactic or a
  standard-library lemma discharges.
- A refactoring task targets proof quality (check time, compiled term size).

Not for: creating a missing proof (the `proving` skill), reviewing a task
diff (the `code-review` skill), or changing a statement (escalate).

## Axes (in priority order)

1. **Directness** — fewer intermediate lemmas; a standard tactic or a
   standard-library lemma discharging a hand-rolled sub-proof. Search first:
   `rocq_query("Search …")` and the `reusing` checklist.
2. **Clarity** — naming, structure, and rocqdoc comments that make the proof
   readable on its own (`code-style` conventions).
3. **Performance** — check time and compiled term size matter (extraction).
   Measure before and after: `rocq_compile_file(file, timing=True)` for
   per-sentence check times.
4. **Brevity** — last; never at the cost of clarity.

## Loop

1. **Baseline.** `rocq_compile_file(file, timing=True)` — record the
   per-sentence check times.
2. **Explore.** `rocq_start(file, theorem)` → `rocq_step_multi` with
   candidate rewrites (standard tactics, shorter tactic sequences, stdlib
   lemmas found via `rocq_query`).
3. **Apply.** Write the winner to the file; `rocq_compile_file(file,
   mode="check")`.
4. **Compare.** Re-measure; keep the change only if it improves an axis
   without regressing another. Stop when no axis improves measurably.
5. **Gate.** `dune build` green (the `build` skill); commit per
   `git-workflow` with the before/after measurement in the message.

## Boundaries

- Tactic authority: `docs/rocq-cheatsheet.md`; stdlib search: the `reusing`
  skill; interactive mechanics: the `proving` skill.
- One golfing pass per proof per task — record the outcome (kept / rejected,
  with measurements) in the commit message or the task record.
