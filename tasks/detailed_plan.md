# Detailed plan — #95: Reorganize and logically split `Commutation.v`

Scope: `src/INet/Commutation.v` only (20,362 lines, one `Section Commutation`,
5 cluster banners, 551 declarations, 546 `Local`, 5 exported). Goal:
reorganize *in file first* so splitting borders are obvious, re-phrasing
statements (generalizing) where needed. No mechanical cut-and-paste.
No statement weakening. `Print Assumptions` of `ListMath.confluence` /
`ListMath.nf_unique` stays stdlib-only. Each subtask is a compilable
increment (`dune build` green; `rocqchk` + `rocqdoc` at the end).

## S1: Mark the export surface [in progress]

- Dependency analysis (comment-stripped): 141 declarations are used by a
  later cluster. De-`Local`ize exactly those; everything else stays
  `Local` (cluster-internal). Pure marking change — no proof changes.
- Move the 11 context lemmas `Hca`…`Hdc` (line 1326, prove only from
  section hypotheses `Hdisj`/`Hap_ab`/`Hap_cd`) up to the PRE context
  block after `Hlink_cd` (line 97), where `Ha`…`Hlink_cd` live.

## S2: Split the monolithic Section into five Sections (in file)

- Convert the single `Section Commutation` into five Sections
  (PRE+C1, C2, C3, C4, C5), each re-declaring the identical
  `Variable`/`Hypothesis` context. Proof bodies stay verbatim.
- Cross-Section uses need discharged arguments; restore short names
  with a generated `Local Abbreviation` prelude at the top of each
  subsequent Section (one line per non-`Local` declaration from
  earlier Sections, supplying exactly the discharged context args,
  in declaration order). Discharged signatures derived by transitive
  dependency analysis, spot-checked with `rocq_query Check`.
- After S2, splitting files is a pure move: each Section becomes a
  module, Abbreviation preludes stay, `Require` lines added.

## S3: Pilot split — Cluster 1 (AGENT)

- Extract C1 into its own module with its own `Section` re-declaring
  the shared context. `Commutation.v` imports it; all 17 exported
  C1 names become available across the border. Gate.

## S4–S6: Clusters 2, 3, 4, 5

- Same pattern in dependency order. C5 is terminal (exports nothing
  out); the final module keeps `step_commuting`. `ListNet` imports
  the last module instead of `Commutation` when that becomes true.

## S7: Close-out

- Code review of the #95 diff against the review criteria (correctness,
  dead code, duplication/reuse + tactics/abstraction, layering, proof
  quality, docs). Quality gate: `dune build` + `rocqchk` + `rocqdoc`.
  Merge to `dev`; last commit carries `Closes #95`.
