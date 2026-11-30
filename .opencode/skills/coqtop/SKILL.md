---
name: coqtop
description: Use when a proof fails or is stuck and you need to debug it interactively, or to experiment with tactics without touching the file. coqtop (Rocq 9.3's top-level) is the fast inner loop for hard proofs; dune build + rocqchk remain the gate.
---

# coqtop (interactive proof development)

The build is the gate (`docs/developer.md`); coqtop is the fast loop *inside*
it. Use it when `dune build` reports a stuck or failed proof and editing blind
is slower than experimenting live.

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

## The loop

1. `coqtop -l <file>` → you are in proof mode at the stuck point.
2. `Show.` to see the exact goals; `Print <hyp>.` / `Set Printing All.` for
   full terms.
3. Experiment. `Undo n` retreats; `Abort.` discards the whole attempt.
4. Port the working proof back into the `.v` file. `dune build` — the gate.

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
- `Show`/`Undo` are proof-mode commands; at toplevel they error.

## Boundaries

- Not a gate: a proof that checks in coqtop must still pass `dune build`
  (+ `rocqchk` at merge). The `.v` file is the single source of truth —
  nothing persists across coqtop sessions; port results back.
- For deep modules, loading the whole file is as slow as compiling it:
  `Require Import` the compiled dependencies and restate the lemma locally
  instead.
- Unclear kernel errors: consult `docs/rocq-cheatsheet.md` symptom → fix
  first (see the `build` skill).
