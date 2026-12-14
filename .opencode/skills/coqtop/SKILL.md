---
name: coqtop
description: The default inner loop for proving: developing non-trivial proofs, the moment one fails under dune build, experimenting with tactics, and investigating spec definitions (signatures, bodies, computed behavior, axiom dependencies, existing lemmas). coqtop (Rocq 9.3's top-level); dune build + rocqchk remain the gate.
---

# coqtop (interactive proofs and code investigation)

The build is the gate (`docs/developer.md`); coqtop is the fast loop *inside*
it — the default working method for proofs — and the semantic lens on the
spec: it answers questions about types, bodies, computed values, and
dependencies that grep cannot.

## Launch recipes

Run `dune build` first so dependencies resolve to compiled `.vo` files.

```sh
# Fresh session with the project libraries (library root per src/dune):
coqtop -Q _build/default/src LamaGraph

# Land directly at a failing lemma: replays the file and stops in proof mode
# at the failure point, with full context:
coqtop -l src/Path/File.v -Q _build/default/src LamaGraph

# Scripted (non-interactive) tactic trial:
printf 'Goal <stmt>.\nProof.\n  <tactics>.\nQed.\nQuit.\n' \
  | coqtop -Q _build/default/src LamaGraph 2>&1 | grep -E 'Error|goal'
```

## Scenarios

- **Debug a stuck/failed proof.** `coqtop -l <file>` lands you in proof mode
  at the failure point with full context. `Show.` for the exact goals,
  `Print <hyp>.` / `Set Printing All.` for full terms. Experiment, `Undo n`
  to retreat, `Abort.` to discard. Port the working proof back; `dune build`.
- **Prototype tactics.** Try risky tactics (`destruct`, `inversion`,
  `case_analysis`) without touching the file; the `.v` stays clean until the
  proof works. The scripted trial above batch-tests candidates.
- **Inspect a definition.** `Check <ident>.` for the signature, `Print
  <ident>.` for the body, `Set Printing All.` for unreduced terms.
- **Probe behavior on concrete inputs.** `Compute <term>.` / `Eval
  vm_compute in <term>.` — guess invariants and hunt counterexamples before
  committing to a lemma (the manual precursor of QuickChick).
- **Check axiom dependencies.** `Print Assumptions <ident>.` — e.g. does a
  lemma rest on classical logic?
- **Find existing material.** `Search (forall …).` over the loaded
  environment (the `reusing` skill's checklist, executed live; also the
  `code-review` duplication check); `Locate <ident>.` to resolve a name.
  For names/occurrences/call sites, ripgrep the source — coqtop is
  semantic, ripgrep is syntactic.
- **Probe a conjecture.** State it as a `Goal`, see how far you get, then
  decide whether to commit it as a lemma.

## Investigation quick reference

Verified examples (illustrative — constants may move, the commands are
stable):

| Question | Command | Example output |
|---|---|---|
| Exact signature? | `Check LamaGraph.Arch.Datapath.data_cycles.` | `nat -> nat -> nat` |
| Actual body? | `Print LamaGraph.Arch.Datapath.data_cycles.` | `fun size width => Nat.div (size + width - 1) width` |
| Value on concrete inputs? | `Compute (LamaGraph.Arch.Datapath.data_cycles 10 3).` | `4` |
| Axiom dependencies? | `Print Assumptions LamaGraph.Arch.Datapath.data_cycles.` | `Closed under the global context` (none) |
| Where is a name defined? | `Locate LamaGraph.Arch.Datapath.ctrl_start.` | constant + shorter name in context |
| Existing lemma of this shape? | `Search (forall n : nat, n + 0 = n).` | `Nat.add_0_r` |

## Rocq 9.3 pitfalls (verified on this machine)

- **No `Backtrack`, no `Redo`** — only `Undo n`.
- **Queries consume undo slots**: `induction n. Show. Undo 1.` undoes the
  `Show`, not the `induction`. Confirm state with `Show.` after every `Undo`.
- **Arithmetic tactics need imports**: `Require Import Stdlib.micromega.Lia.`
  (lowercase `micromega`) for `lia`. There is no `omega`.
- **Exit code is always 0** — detect failure by grepping output for `Error:`.
- **`Search`**: fully-quantified patterns only (`Search (forall n : nat,
  n + 0 = n).`); searches only the loaded environment — `Require Import`
  what you need first.
- **`Locate` takes an unquoted identifier** — `Locate "Nat.add".` fails with
  "Unknown notation"; `Locate Nat.add.` works. No wildcard/module
  enumeration: ripgrep the source for that.
- `Show`/`Undo` are proof-mode commands; at toplevel they error.

## Boundaries

- Outer orchestration: the multi-agent proof protocol (analysts, workers,
  global analysis) lives in the `proof-strategy` skill; coqtop is the inner
  loop its analysts and workers use.
- Not a gate: a proof that checks in coqtop must still pass `dune build`
  (+ `rocqchk` at merge). The `.v` file is the single source of truth —
  nothing persists across coqtop sessions; port results back.
- For deep modules, loading the whole file is as slow as compiling it:
  `Require Import` the compiled dependencies and restate the lemma locally
  instead.
- Unclear kernel errors: consult `docs/rocq-cheatsheet.md` symptom → fix
  first (see the `build` skill).
