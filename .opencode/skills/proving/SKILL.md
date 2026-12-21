---
name: proving
description: The MANDATORY method for any .v work — developing or debugging proofs (including the moment one fails under dune build), experimenting with tactics, and investigating spec definitions (signatures, bodies, computed behavior, axiom dependencies, existing lemmas). rocq-mcp interactive tools (rocq_start / rocq_check / rocq_step_multi / rocq_query / rocq_toc / rocq_assumptions) are the only proving and investigation method; the coqtop REPL is a last resort only when rocq_health confirms MCP is down. dune build + rocqchk remain the final gate, never a debug tool.
---

# Proving (interactive proofs and code investigation)

rocq-mcp is the **only** method for proving and for semantic investigation of
`.v` files — the fast loop *inside* the build gate (`docs/developer.md`) and
the semantic lens on the spec: it answers questions about types, bodies,
computed values, and dependencies that grep cannot. `dune build` is ONLY the
final gate; it is never a proof-debugging tool.

**Mandatory backend: rocq-mcp** — the MCP server `rocq`, tools
`tools.rocq.rocq_*` via Code Mode. **Last resort: the coqtop REPL** (below),
only when `rocq_health` confirms MCP is down and the `doctor` recovery ladder
is exhausted.

## The anti-pattern (do not do this)

The `Write` → `dune build`/`rocq c` → `grep error` loop is the #1 anti-pattern:
it re-pays the import cost on every iteration and cannot see mid-proof state.
`rocq c` is denied by project policy; `dune build` is reserved for the final
gate. The moment a proof fails, the next action is `rocq_start` at the error
position — never re-reading the build log.

## Availability check (hard precondition)

Before ANY `.v` work, run `rocq_health` once per session — it confirms the
server is up and shows the resolved `rocq c` / `pyrocq-server` binaries and
versions. If it fails (server not connected — check `/mcps`), load the
`doctor` skill and run its recovery ladder. Do NOT fall back to the build loop
as a proving method; the coqtop REPL is only the last resort once `doctor`
confirms MCP is unrecoverable.

## Session workflow (the loop)

1. **Land at the proof.**
   - Lemma in a file: `rocq_start(file=<ABSOLUTE path>, theorem=<name>)` →
     initial goals + `state_id`.
   - After a `dune build` failure: `rocq_start(file=<ABSOLUTE path>,
     line=<L>, character=<C>)` at the error position (0-based) → the goals
     there. A start skips the bodies of `Qed` proofs above the target (like
     `rocq c -vos`) — faster than loading the whole file for deep modules.
   - Scratch: `rocq_start(preamble="Require Import …")` (see Scratch work).
2. **Explore tactics.**
   - `rocq_check(from_state=<S>, body="<sentences>")` — advance the state;
     on error, recover from the returned `last_valid_state_id`.
   - `rocq_step_multi(from_state=<S>, tactics=[…])` — try up to 20
     candidates at once, non-destructive, each timed. First-pass automation
     cascade (stop on first success): `reflexivity`, `auto`, `ring`, `lia`,
     `lra`, `nia`, `tauto`, `firstorder`, `intuition`, `eauto`, `decide`.
     Project-specific tactic pitfalls: `docs/rocq-cheatsheet.md`.
3. **Commit the winner to the file.** Edit the `.v` only with tactics you
   have seen close the goal.
4. **Check.** `rocq_compile_file(file=<ABSOLUTE path>, mode="check")` —
   incremental:
   rechecks only from the first changed sentence, reports up to 5 errors,
   captures the proof state at the first error. When green: `dune build`
   (the gate — the `build` skill).

## Large files (context economy)

A subagent's context is finite (the local model caps at 262k tokens). A large
`.v` file (e.g. a 15k-line module) **blows that budget if read whole** — the
failure mode is a silent no-work or an explicit context-exceeded error, not a
useful error message. The fix is to keep the file **out of the subagent's
context** and let pyrocq hold it:

- **`rocq_start` loads the file into pyrocq (the MCP server), not into the
  subagent's context.** The subagent only ever sees the small goals/states that
  come back. So the file's size is *not* a constraint on the subagent — only
  what the subagent *reads* is.
- **Never `read` the whole file.** Locate work with targeted `grep -n`
  (line numbers of the lemma, its helpers, the section banners) and small
  `read` windows (~40 lines) around each hit. Read a helper's *statement*
  (a few lines), not its proof body, unless you must.
- **`rocq_toc(file)`** gives a hierarchical outline (definitions/lemmas/sections)
  without loading bodies — use it to orient, then `grep`/`read` the specific
  region.
- **Budget rule of thumb:** keep cumulative `read` output well under a few
  thousand lines per subagent. If a task needs to touch many scattered regions,
  it is too big for one subagent — split it, or do it inline (the parent is
  more context-economical via targeted reads).

This is what makes a large module tractable for subagents *without* splitting
the file: the file lives in pyrocq, the subagent works on small windows.

## Scratch work

- **Preamble mode (preferred).** No file at all:
  `rocq_start(preamble="Require Import …")`, then
  `rocq_check(from_state=<S>, body="Goal <stmt>.\nProof.\n …")`. Imports
  stay warm across calls.
- Never `rocq c /tmp/<name>.v` for probes (reloads all imports per call).
  `/tmp` scratch *files* are rejected by the server's path containment
  (workspace is pinned at server start) — use preamble mode instead.
- Never create scratch files inside the repo.

## Investigation (semantic lens)

- `rocq_query(command, preamble=|file=|from_state=)` — `Search`, `Check`,
  `Print`, `Locate`, `About`, `Compute`. `preamble=` for import strings,
  `file=` for a `.v` whose definitions are in scope, `from_state=<S>` to
  query a *mid-proof* state (live hypotheses, opened scopes). `max_results=`
  limits broad searches.
- `rocq_toc(file)` — hierarchical outline of a file's definitions, lemmas,
  and sections.
- `rocq_assumptions(file, name)` — axiom dependencies of a theorem,
  classified: `admitted` / `classical_axioms` / `untrusted`. The first call
  fetches opaque proofs from `.vo` files (slow on heavy imports) — set
  `timeout=` high on the first call rather than retrying after a timeout.
- `rocq_verify(proof, problem_name, problem_statement)` — optional sandboxed
  check that a proof proves the stated statement (catches statement drift).
  Not a gate.
- For names/occurrences/call sites, ripgrep the source — MCP is semantic,
  ripgrep is syntactic.

Verified examples (illustrative — constants may move, the commands are
stable):

| Question | Tool call | Example output |
|---|---|---|
| Exact signature? | `rocq_query("Check LamaGraph.Arch.Datapath.data_cycles.")` | `nat -> nat -> nat` |
| Actual body? | `rocq_query("Print LamaGraph.Arch.Datapath.data_cycles.")` | `fun size width => Nat.div (size + width - 1) width` |
| Value on concrete inputs? | `rocq_query("Compute (LamaGraph.Arch.Datapath.data_cycles 10 3).")` | `4` |
| Axiom dependencies? | `rocq_assumptions(file=…, name="LamaGraph.Arch.Datapath.data_cycles")` | closed under the global context (none) |
| Where is a name defined? | `rocq_query("Locate LamaGraph.Arch.Datapath.ctrl_start.")` | constant + shorter name in context |
| Existing lemma of this shape? | `rocq_query("Search (forall n : nat, n + 0 = n).")` | `Nat.add_0_r` |

## MCP operational notes

- **Stale sessions.** A session reads the file at start and does not track
  later edits. After editing the file, start a fresh session (or heed the
  `stale_warning`); the compile is authoritative.
- **State loss.** A `state_id` may be evicted (LRU) or lost after a pyrocq
  restart: re-`rocq_start`. `force_restart=True` on `rocq_start` is a
  last-resort recovery primitive (RAM bloat, indexing corruption, a repeated
  "state expired") — in a multi-agent setup it kills pyrocq under every
  peer; never call it speculatively.
- **Timeouts.** Interactive calls accept a per-call `timeout=<s>` (capped at
  300 s); bump per call for compute-heavy tactics or heavy imports rather
  than assuming the 30 s default.
- **Paths: absolute.** Pass `file=` as an **absolute path** — the workspace
  is then auto-detected by walking up from the file to the `dune-project`
  marker, so each worktree resolves its own load paths. Relative paths
  resolve against the server's default workspace, which is pinned at server
  start from the launcher's directory and can be a stale, unrelated
  project — do not rely on it. Pass `workspace=` only to override
  (monorepos with nested projects).
- **Multi-agent.** Parallel callers share one server process; states are
  addressed by explicit `from_state` and LRU-protected, so parallel use is
  safe (cost: latency). `rocq_diag` shows live states, memory, and recent
  errors — call it between subagent dispatches to spot contention.
- **Worktree setup (rocq-mcp in a worktree).** A worktree's `rocq_start`
  works only when **both** hold: (a) the worktree is **built** (`dune build`
  green — a fresh worktree has no `_build`, so this is a full build), and
  (b) the source has **unambiguous imports**. rocq-mcp resolves imports via
  the `_RocqProject` `-R` prefixes, which do **not** replicate dune's
  library-relative resolution: a bare `Require Import X.` whose short name
  `X` exists in more than one theory (e.g. `Agent` in both `Arch` and
  `INet`) is **ambiguous** and `rocq_start` fails with "Required library X
  matches several files". Qualify such imports (`Require Import
  LamaGraph.Arch.Agent.`) — consistent with the codebase's existing
  qualified imports, works under both dune and rocq-mcp. A stale pyrocq
  cache can mask this (a session started before the ambiguity appears keeps
  working until a `force_restart`); do not rely on it.
- **Verify before proving (workers).** Before any proof work, confirm
  `rocq_start` on a known-good theorem in the target file returns a
  `state_id` (not a `rocq_error`). If it fails, report **Blocked** with the
  exact error — never silently fall back to writing unverified proofs or
  `dune build`-debugging.

## Last resort: coqtop REPL

Use ONLY when `rocq_health` fails AND the `doctor` recovery ladder is
exhausted (MCP confirmed unrecoverable). This is a degraded fallback, not a
proving method — recover rocq-mcp first (the `doctor` skill). Run `dune build`
first so dependencies resolve to compiled `.vo` files.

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

**REPL pitfalls (verified on this machine):**

- **No `Backtrack`, no `Redo`** — only `Undo n`.
- **Queries consume undo slots**: `induction n. Show. Undo 1.` undoes the
  `Show`, not the `induction`. Confirm state with `Show.` after every `Undo`.
- **Exit code is always 0** — detect failure by grepping output for `Error:`.
- `Show`/`Undo` are proof-mode commands; at toplevel they error.

**General Rocq 9.3 pitfalls (both backends):**

- **Arithmetic tactics need imports**: `Require Import Stdlib.micromega.Lia.`
  (lowercase `micromega`) for `lia`. There is no `omega`.
- **`Search`**: fully-quantified patterns only (`Search (forall n : nat,
  n + 0 = n).`); searches only the loaded environment — `Require Import`
  what you need first (in `rocq_query`: via `preamble=` / `file=`).
- **`Locate` takes an unquoted identifier** — `Locate "Nat.add".` fails with
  "Unknown notation"; `Locate Nat.add.` works. No wildcard/module
  enumeration: ripgrep the source for that.

## Boundaries

- Outer orchestration: the multi-agent proof protocol (analysts, workers,
  global analysis) lives in the `proof-strategy` skill; this is the inner
  loop its analysts and workers use.
- Not a gate: a proof that checks in the interactive loop must still pass
  `dune build` (+ `rocqchk` at merge). The `.v` file is the single source of
  truth — nothing persists across sessions; port results back.
- Unclear kernel errors: consult `docs/rocq-cheatsheet.md` symptom → fix
  first (see the `build` skill).
