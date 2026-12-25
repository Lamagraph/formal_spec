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

## S2: Layer the clusters

- Reorder within the file so each cluster depends only on earlier
  layers and reads as one concern (definitions before their lemmas,
  context facts before rewiring facts). Only moves whose proofs use
  strictly earlier material; gate each move batch.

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
