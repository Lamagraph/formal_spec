# Detailed plan — issue #121: Round 2 comment hygiene residuals

Source: Arch review round 2, `comments.md` + `design.md` (HEAD `77b45a9`).
Comment-only: **no statement or proof changes**. Sole code exception:
`AgentSizeSig.v` `Axiom` → `Parameter` (type unchanged).

Single subtask (one commit): fix all 12 findings from issue #121.

1. `Rtl.v:9-12` — "only [ClockDomain]" → "only [ClockDomain] and [Util]".
2. `Rtl.v:42-64` — decision-code note defines only A1–A8: extend with
   A9–A13 (one line each, from `docs/principles-arch.md:101-152`) or
   reword to "A1–A8 are defined here; A9–A13 in docs/principles-arch.md".
3. `Core.v:18` "leaf" → shared-core foundation/hub; add `Tactics` to
   Layering; `Core.v:1064` `Coq` → `Rocq`.
4. `Allocator.v:73-75` — "bottom / same level as [Util]" → above
   [Util]/[ClockDomain] (as `Mem.v:101-105` states).
5. `ComputeUnit.v` — Layering add `ClockDomain`/`AgentSizeSig`/
   `MemContents`; `[Mem]` → `[MemClk]` (:119,122,142); drop "six" or
   fix the part-Sig enumeration (:7-11, add RhsShapeSig/AgentSizeSig).
6. `Tactics.v:13-15` import claim add `Basics`; `:17` drop "four shipped
   tactics" count; `:40` drop "fifth candidate" for `pq_unfold`.
7. `InfraSave.v:209,227,241,243` — `G5` → `[in_flight_alloc_held]`.
8. `Reducer.v:98-113` — "six laws" → "six numbered laws plus three
   sub-laws (1b, 2b, 2c)".
9. `ChannelSig.v:1-2` — banner header → common `(**` / ` * <Module> — …` form.
10. `AgentSizeSig.v:56-57` — `Axiom` → `Parameter` (both).
11. P10 / `(F)` / `D-list`: define P10 once (first use in `Reducer.v`
    header); define `(F)` once or drop the code; `D-list` already has
    inline gloss — leave.
12. `Ctl.v` / `CtlStar.v` headers — add one sentence: production code
    must not import CTL.

## Gates

`dune build` + `dune build @doc` green. Verify comment-only by
stripping nesting-aware `(* … *)` from old vs new and diffing code
tokens (the `Axiom`→`Parameter` change is the sole exception — verify
its type is unchanged). No `Admitted`/`Admit`/`Abort`.

Last commit carries `Closes #121`. Merge fast-forward to `dev`; do not
push unless asked.
