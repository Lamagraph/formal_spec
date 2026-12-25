---
name: doctor
description: Use when something is not working — MCP tools failing or misbehaving, the toolchain resolving the wrong version, pyrocq crashes or timeouts, or the build behaving inconsistently. Structured diagnosis (rocq_health → rocq_diag → MCP connection → build state) and a recovery ladder, cheapest fix first.
---

# Doctor (diagnose and recover)

Structured diagnosis when something is not working. Diagnose in order
(cheapest first); stop at the first layer that explains the symptom. The goal
is to **recover rocq-mcp** — it is the only proving method. If the recovery
ladder is exhausted and MCP is still down, the outcome is **Blocked**
(escalate to the user), NOT a silent fallback to the build loop; the coqtop
REPL is only the last resort (the `proving` skill).

## Diagnosis ladder

1. **Toolchain** — `rocq_health`: is the server up? Which `rocq c` /
   `pyrocq-server` binaries and versions does it actually resolve? A
   version that differs from the project's (Rocq 9.3) means the server
   inherited the wrong opam environment at launch — fix the launch
   command (the `opam exec --switch=…` wrapper in the MCP config), then
   reconnect (`/mcps`).
2. **Runtime** — `rocq_diag`: pyrocq uptime, memory headroom, recent
   errors, live proof states. `pyrocq_restarted: True` in a recent
   response plus low memory headroom → accumulated state bloat.
3. **Connection** — MCP server not connected or tools missing: `/mcps` →
   reconnect. Still failing: check the server process exists
   (`pgrep -f rocq-mcp`) and its cwd/environment.
4. **Build state** — `dune build` inconsistent after manual edits or
   partial deletes: `dune clean` and rebuild (the `build` skill).

## Known field notes (verified on this machine)

- **Stale default workspace.** The server's default workspace is pinned at
  server start from the launcher's directory and can be a stale, unrelated
  project — relative `file=` paths then resolve against the wrong root.
  Always pass **absolute** file paths (the `proving` skill); the workspace
  auto-detects from the file's `dune-project` marker.
- **Stale sessions.** A session does not track file edits made after it
  started (`stale_warning`); restart with `rocq_start` after editing.
- **Lost `state_id`.** LRU eviction or a pyrocq restart drops states:
  re-`rocq_start`. `force_restart=True` is the last-resort recovery (RAM
  bloat, indexing corruption) — in a multi-agent setup it kills pyrocq
  under every peer.
- **Preamble caches.** The server writes `rocq_mcp_cache_*.v` files to its
  cwd (gitignored); they are regenerable — delete them if they accumulate.
- **Timeouts.** Interactive calls default to 30 s and are capped at 300 s;
  heavy imports or `vm_compute` need a per-call `timeout=` bump, not a
  retry after a timeout-induced pyrocq restart (the opaque-proof fetch
  cost survives the restart).

## Recovery ladder (cheapest first)

1. Retry the call (transient lock contention between parallel agents).
2. Re-`rocq_start` (lost/stale state).
3. Reconnect the MCP server (`/mcps`).
4. `rocq_start(..., force_restart=True)` (pyrocq in a bad state).
5. `dune clean` + rebuild (build-tree corruption).
6. Restart the OpenCode service (`opencode service restart`) — only if the
   service itself is unhealthy.

Steps 4–6 change **shared state** (other agents' pyrocq, the build tree,
the service). A subagent does not run them: it reports **Blocked** with
the diagnosis, and the parent decides (the `subtask-loop` execution model).

## Boundaries

- Diagnosis never edits `.v` files.
- Build commands and their semantics: the `build` skill; interactive
  mechanics: the `proving` skill.
