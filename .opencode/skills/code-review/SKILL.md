---
name: code-review
description: Use after all subtasks are committed and before merging a task to dev. Perform a whole-repo review of the task's changes, iterate to zero findings.
---

# Code Review

Run after all subtasks are committed, before the quality gate and merge. Review
the entire repo's diff for the task and iterate until there are zero findings.

## Procedure

1. Determine the task's changes: `git diff --stat dev...HEAD` and
   `git diff dev...HEAD`.
2. Review against the checklist below.
3. For every finding, fix it in a follow-up commit on the same feature branch
   (one commit per subtask/fix as per `git-workflow`).
4. Repeat until zero findings.

## Checklist

- [ ] **Correctness** — every clause of the task issue (#N) is traceable to
      committed, checked Rocq. No `Admitted`/`Admit`/`Abort`.
- [ ] **Statements** — theorem/definition statements are as general as the task
      requires and no weaker than needed; no accidentally-overstrong hypotheses.
- [ ] **Proofs** — proofs are complete and not weakened; no goal discharged by
      `admit`/`exact I` on a wrong term. Axiom audit: `rocq_assumptions` on
      each new theorem (the `proving` skill) — any `untrusted` entry is a
      finding.
- [ ] **Proof best practices** — against the references in `AGENTS.md`
      (References): flag ad-hoc tactic sequences a standard tactic discharges
      (`tauto`, `firstorder`, `ring`, `omega`, `decide equality`, …),
      non-idiomatic tactic usage, and lemmas duplicating standard-library
      results. Verify a suspected simplification **mechanically** before
      flagging it: `rocq_start` at the lemma + `rocq_step_multi` with the
      candidate standard tactic (the `proving` skill) — a finding must
      actually close the goal.
- [ ] **Docs** — rocqdoc comments updated per the `documentation` skill; each
      public item states its contract.
- [ ] **Duplication** — no copy-pasted or near-identical lemmas/encodings (see
      `reusing`). Beyond visual scanning of the diff, run the mechanical check
      per the `proving` skill: `rocq_query` a `Search` of each new lemma's
      statement against the project + Stdlib; same- or similar-shaped hits
      are candidates for detailed analysis (consolidate, or justify the
      difference).
- [ ] **Layering** — dependency direction in `docs/design.md` respected
      (`INet` never depends on `Arch`; `Basics` depends on neither).
- [ ] **Design guardrails** — the changes satisfy the design-principles family
      (`docs/principles-project.md`, `docs/principles-arch.md`,
      `docs/principles-math.md`); a hit on a smell is a blocking finding.
- [ ] **Style** — `code-style` conventions clean; naming consistent with the
      codebase.
- [ ] **Dead code** — no unused imports, definitions, or commented-out proof
      blocks.
- [ ] **`REFAC-DISABLED` registry** — every `REFAC-DISABLED` block is
      registered in the plan/issue (with its re-enable criterion); none in
      `Rtl.v` (the generic primitive layer carries no disabled proofs).
- [ ] **Scope** — changes touch only what the task requires; no unrelated edits.

Zero findings means all boxes pass. Do not merge with known findings.
