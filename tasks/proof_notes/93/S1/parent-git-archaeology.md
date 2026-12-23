# Parent git-archaeology — sc_wl_char_sym history (fold into synthesis)

Non-overlapping verification of Analyst 4's git-history claim. Corrects and
enriches `analysis-4.md`.

## The role-swap has FAILED TWICE (systematic, not one-off)

Two full prove→delete cycles for `sc_wl_char_sym`, **both committed red and
reverted**:

| prove | delete | note |
|---|---|---|
| `827a97b` | `ebf9272` | "build was red on committed code" |
| `029ffa4` | `f1e82b5` | "build was red on committed code" |

The prove commits' messages claim "Verified via rocq MCP (whole file compiles)"
but the build was actually **red** — the role-swap produced a proof that *looked*
complete but had type errors that only surfaced at build time. This is exactly
the failure mode the statement-audit lens exists to catch. **Do not attempt a
blind 3rd role-swap.**

## Why the role-swap fails: the `comb_*` machinery is asymmetric

- Green `sc_wl_char` (Commutation.v:9115) resolves **r1**-wires in `sc_N2`
  (r2-first), `p` outside c/d. Hard case = far endpoint **r2**-wire-bound,
  handled by `r2_jump_Some_char` (6026) + `sc_far_endpoint` (5080).
- Mirror `sc_wl_char_sym` resolves **r2**-wires in `sc_N1` (r1-first), `p`
  outside a/b. Hard case = far endpoint **r1**-wire-bound, needing the
  **r1-mirror** of `r2_jump_Some_char` + `sc_far_endpoint_sym` (10081).

The `comb_*` web (`comb_next` 6766, `comb_resolve`, `comb_walk`, ...) is built
for **r1-as-main / r2-absorbed**. Mirroring to r2-as-main requires new
r1-mirror helpers — and those are exactly where the role-swap defects (swapped
`Hc1`/`Hc2`, `Hcd`/`Hap_ab` hypotheses → type errors) crept in.

## What the deletion removed (f1e82b5)

`sc_wl_char_sym` + 5 helpers created exclusively for it:
`sc_bound_r1_not_r2wb`, `comb_resolve_r1chain_step`,
`comb_walk_r1chain_reaches_esc`, `t_chain_not_last_step_r1`, `sc_f_not_r2wb`.

It also fixed a latent bug: `sc_p_no_link_when_none_r1`'s conclusion was
`sc_N2` but must be `sc_N1` (to match its live caller `sc_far_endpoint_sym`).
**Check that fix is still in place** before re-deriving the mirror.

## Survivors (still green, reusable)

- `r1_jump_Some_char` (6040) — the r1-mirror of `r2_jump_Some_char` **survived**
  the deletion (added in `029ffa4`, not in the delete list). Reusable.
- `sc_far_endpoint_sym` (10081) — green, the base congruence for the mirror.
- `sc_wl_char` (9115) — green, the template to mirror.

## The HO-resolution gap (critical)

The previous `sc_wl_char_sym` (and green `sc_wl_char`) are **plain**-resolution
(`resolve_wire_endpoint`). The #93 crux (`bridge_r2_x`) needs the **HO**
version (`resolve_wire_endpoint_ho`) because the materialized wire links use the
HO resolver. So even a correct plain `sc_wl_char_sym` is not sufficient — an
HO-reduction step (Analyst 4: via `resolve_ho_split`) is still required.

## Implication for the synthesis

The robust path is NOT a blind role-swap. It is a **careful re-derivation** that:
1. builds the r1-mirror helpers one at a time, each verified via rocq-mcp
   (catching type errors before they accumulate);
2. confirms the `sc_p_no_link_when_none_r1` fix is in place;
3. closes the HO-resolution gap via `resolve_ho_split` (not a new
   `comb_resolve_ho`);
4. uses the concrete crossing witness (`(\x.xx)((\y.y)(\z.z))`,
   `src/LambdaCalculus/Examples.v` `cross_*`) to validate each step.

## MAJOR REFRAME (post-Analyst-1/3): `sc_wl_char` is Admitted AND dead code

Verified directly in the current tree:
- `sc_wl_char` (9115) ends with `Admitted.` at **9939** (one lemma, `Proof.` at
  9119, no `Qed` in between). It is **not** a green `Qed` template.
- `sc_wl_char` is **unused** (only its def at 9115 + a comment at 5993). It is a
  dead-code "candidate tool," **not** in `sc_wl_block`'s dependency chain.
- Therefore the "mirror `sc_wl_char` → `sc_wl_char_sym`" strategy (Analyst 4)
  rests on a dead-code misunderstanding. `sc_wl_char` does NOT need to be
  (re-)proved for #93.

### The REAL dependency chain (from the KNOWN GAP comment, 11370-11388)

`sc_wl_block` (11389, `Admitted`) = `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)`.
It splits `wl1p` into non-crossing `wl1p_nc` (paired with `cwl1s`) and crossing
`wl1p_x` (paired with `wl2p`), via per-connection bridges built from
**`bridge_ep` / `bridge_ep_r1` + `sc_far_endpoint(_sym)`** (all green/Qed).
Two deep geometric facts block the discharge:
1. **Partition disjointness** — `wl1p_nc` / `wl1p_x` are disjoint (two r1
   connections materializing the same link in `sc_N2` have the same
   `N`-crossing status).
2. **Crossing bridge `bridge_r2_x`** — the `sc_N1` r2-resolution of an
   r1-jumped port equals (up to `canon_rename`) the `sc_N2` r1-resolution of
   the r1 partner. `r2_partner_resolves` (S14) is N-resolution-only and does
   not lift to the `sc_N1`/`sc_N2` resolutions.

Both reduce to the **walk-level cross-resolution commutation** (the crux).

### Corrected statement (Analyst 1, verified by Compute on the witness)

The task sketch was **off by one wire-partner hop on the RHS**. The correct
port-level correspondence is:
```
r2res_sc_N1 (r1_jump f) = canon_rename_port (r1res_sc_N2 f)
```
NOT `… (r1res_sc_N2 (wp_r1 f))`. The sketch mixed two endpoint correspondences
(C1/C2); both are needed for the link-level `bridge_r2_x`.

### Synthesis direction (revised)

Do NOT mirror `sc_wl_char`. Instead:
1. Prove the **partition-disjointness** fact (fact 1).
2. Prove the **walk-level cross-resolution commutation** (fact 2 / the crux),
   with the corrected statement above, inducting on the combined walk with a
   desynchronized-leg IH; `r2_partner_resolves` is the base congruence for
   internal crossing steps; the terminal (r1-wire-bound, not r2-wire-bound)
   closes by `cm_fixes_agent`/`cm_fresh1` with no r2 port to feed.
3. Assemble **`bridge_r2_x`** from the walk-level lemma + `bridge_ep`/
   `bridge_ep_r1` + `sc_far_endpoint(_sym)`.
4. Assemble **`sc_wl_block`** from `bridge_r2_x` + partition disjointness +
   `cwl1s`/`cwl2s`/`wl2p`/`wl1p`.
Validate every step against the concrete crossing witness
(`(\x.xx)((\y.y)(\z.z))`, `src/LambdaCalculus/Examples.v` `cross_*`).
