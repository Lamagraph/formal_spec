# Detailed plan — #95: Reorganize and logically split `Commutation.v`

Scope: `src/INet/Commutation.v` only (20,362 lines, one `Section Commutation`,
5 cluster banners, 551 declarations, 546 `Local`, 5 exported). Goal:
reorganize *in file first* so splitting borders are obvious, re-phrasing
statements (generalizing) where needed. No mechanical cut-and-paste.
No statement weakening. `Print Assumptions` of the commutation witness
stays stdlib-only (`classic`). Each subtask is a compilable increment
(`dune build` green; `rocqchk` + `rocqdoc` at the end).

## S1: Mark the export surface [done]

- Dependency analysis (comment-stripped): 141 declarations are used by a
  later cluster. De-`Local`ize exactly those (137; 4 were already
  exported) so the split border is visible in the file: non-`Local` =
  cross-cluster, `Local` = cluster-internal. Pure marking change — no
  proof changes.
- Move the 11 context lemmas `Hca`…`Hdc` (line 1326, prove only from
  section hypotheses `Hdisj`/`Hap_ab`/`Hap_cd`) up to the PRE context
  block after `Hlink_cd` (line 97).

## S2: Split the monolithic Section into five Sections (in file) [done]

- Convert the single `Section Commutation` into five Sections
  (PRE+C1, C2, C3, C4, C5), each re-declaring the identical
  `Variable`/`Hypothesis` context. Proof bodies stay verbatim.
- Cross-Section uses need discharged arguments; restore short names
  with a generated `Local Abbreviation` prelude at the top of each
  subsequent Section (one line per non-`Local` declaration from
  earlier Sections, supplying exactly the discharged context args,
  in declaration order). Discharged signatures derived from `About`
  (authoritative), spot-checked.
- Caught by the first compile: `crw2'` was `Local` in LINK but used
  in RESOLVE — S1's `\b...\b` regex never matched `'`-suffixed names.
  Re-audit with a token regex found no other misses.
- After S2, splitting files is a pure move: each Section becomes a
  module, Abbreviation preludes stay, `Require` lines added.

## S3: Pilot split — Cluster 1 (AGENT) [done]

- Extract PRE+C1 into `CommutationAgent.v`. `Commutation.v` imports it;
  all exported C1 names become available across the border. Gate.

## S4–S6: Clusters 2, 3, 4 [done]

- Same pattern in dependency order: `CommutationLink.v`,
  `CommutationCrux.v`, `CommutationResolve.v`. Each imports all
  earlier layers; Abbreviation preludes resolve through the imports.

## S7: Cluster 5 + close-out [done]

- Extract C5 into `CommutationAssemble.v` (keeps `step_commuting`).
  `Commutation.v` was header-only afterwards and is removed; `ListNet`
  imports `CommutationAssemble` (qualified `step_commuting`
  repointed); `Rewrite` drops the vestigial `Commutation` import
  (`Shift` now imported directly).
- Verification: declaration name sets identical before/after
  (551 decls, 466 `Qed.`); `Print Assumptions` of
  `CommutationAssemble.step_commuting` lists only stdlib `classic`.
- Quality gate: `dune build` + `rocqchk` + `dune build @doc` all green.

## Final layout

`CommutationAgent` → `CommutationLink` → `CommutationCrux` →
`CommutationResolve` → `CommutationAssemble` (acyclic, INet-internal).
`ListNet` consumes `CommutationAssemble.step_commuting`; `Rewrite`
consumes neither directly.
