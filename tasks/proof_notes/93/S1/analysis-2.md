# Proof Structure Analysis — S1: Walk-level cross-resolution commutation (lens: Statement audit)

**Date:** 2026-12-23 · **Branch:** `feature/67-lambda-roundtrip` · **Method:**
static analysis + `Compute` probes on the concrete crossing net
(`t_cross = (\x. x x) ((\y. y) (\z. z))`, `src/LambdaCalculus/Examples.v`).
rocq-mcp healthy (Rocq 9.3.0); build green.

## Statement

**Verdict: the task's sketch is INCORRECT.** It carries one extra
`wire_partner_of` on the RHS that swaps the two endpoints. The corrected
statement is verified `Compute`-true on the concrete net; the sketch is
`Compute`-false there (counterexample below).

### The sketch as given (WRONG)

```
resolve_wire_endpoint_ho A Ar sc_N1 c d r2 <b2> (r1_jump f)
  ≈ canon_rename (resolve_wire_endpoint_ho A Ar sc_N2 a b r1 <b1> (wire_partner_of A Ar a b r1 f))
```

Reading it literally: LHS = `r2res_sc_N1 (r1_jump f)`, RHS =
`canon_rename (r1res_sc_N2 (wire_partner_of f))`. This mixes the LHS of the
correct form (an `r1_jump`) with the RHS of the *other* correct form (an
`r1res_sc_N2` of the *partner*). It is inconsistent.

### Corrected statement (the lemma `bridge_r2_x` actually needs)

Let `g` be an **r1-wire-bound** port (a boundary position of the crossing r1
wire) whose r1-resolution in `N` lands on an **r2-wire-bound** port. Then,
with the per-endpoint canonical rename
`cre e := (comm_map sc_M sc_M1 sc_M2 (fst e), snd e)` (the endpoint action of
`canon_rename`, `Commutation.v:883`):

```rocq
(* FORM 1 — in the task's r1_jump vocabulary *)
resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 (r1_jump g)
  = map cre (resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 g)
```

Equivalently (FORM 2, `g` replaced by its r1 partner; the two are the same
fact since `r1_jump g = r1res (wire_partner_of g)` and `wire_partner_of` is an
involution):

```rocq
resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 (r1res g)
  = map cre (resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 (wire_partner_of A Ar a b r1 g))
```

where `r1res g := resolve_wire_endpoint_ho A Ar N a b r1 sc_bb1 g`
(`Commutation.v:3977`).

**Precise pin-down of the sketch's placeholders:**
- `<bound>` on the LHS (the `sc_N1` r2-resolution) is **`sc_bb2`**
  (`Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))`, `Commutation.v:1006`) — the
  same bound `wire_link` uses (`max_steps`, `WireResolve.v:113`).
- `<bound>` on the RHS (the `sc_N2` r1-resolution) is **`sc_bb1`**
  (`Commutation.v:1005`).
- `canon_rename` (a *link* map, `Commutation.v:883`) must be applied
  **per-endpoint** here (`cre` above), because the lemma relates single
  resolutions, not a materialized link. `bridge_r2_x` lifts this to the link
  level by applying `cre` to both endpoints and re-canonicalizing with
  `mk_link` (which is exactly what `canon_rename` does to a pair).

**Premises the statement needs** (the crossing geometry):
1. `is_wire_bound_pos A Ar a b r1 g = true` (g is an r1 wire boundary port).
2. `r1res g = Some e` with `is_wire_bound_pos A Ar c d r2 e = true`
   (the r1-resolution of g crosses into the r2 boundary — this is what makes
   the component "crossing").
3. `r1_jump g <> None` (so the LHS is a real resolution; follows from the
   well-formedness of the crossing component).

Under these, both sides are `Some` and the equality is the intended one.
Stating it as an equality of `option`s (via `map cre`) keeps it total and
lets the `None`/`None` degenerate cases fall out.

### Why the sketch is wrong (endpoint bookkeeping)

In a crossing component the r1 wire `(bi1, bj1)` and the r2 wire
`(bi2, bj2)` are merged by an `(a/b)–(c/d)` link. Say `r1res bi1 = bi2`
(bi2 is the crossing port, r2-wire-bound). The two per-endpoint facts
`bridge_r2_x` needs are:

```
r2res_sc_N1 bi2 = cre (r1res_sc_N2 bj1)     (* crossing port  *)
r2res_sc_N1 bj2 = cre (r1res_sc_N2 bi1)     (* other port     *)
```

The first is FORM 2 with `g := bi1` (since `bi2 = r1res bi1` and
`wire_partner_of bi1 = bj1`). The second follows from FORM 1 with
`g := bi1` plus the r2-wire transitivity
`r2res_sc_N1 bj2 = r2res_sc_N1 (r1_jump bi1)` (both walk the same r2 wire to
the same external terminal). The sketch's RHS
`r1res_sc_N2 (wire_partner_of f)` matches *neither* endpoint correctly — it
pairs the `r1_jump`-side LHS with the partner-side RHS.

## Landscape

| Item | Location | Relevance |
|---|---|---|
| `r1res` / `r1_jump` | Commutation.v:3977 / :3982 | LHS/RHS building blocks; `r1_jump g = r1res (wire_partner_of g)` |
| `r2res` / `r2_jump` | Commutation.v:3964 / :3969 | the r2-side analogues (mirror) |
| `resolve_wire_endpoint_ho` | WireResolve.v:70 | the hand-off-aware resolver both sides use |
| `wire_partner_of` | Boundary.v:181 | the other side of a wire (involution on wire-bound ports) |
| `is_wire_bound_pos` | Boundary.v:161 | the crossing predicate (premise 2) |
| `sc_bb1` / `sc_bb2` | Commutation.v:1005 / :1006 | the two resolution bounds |
| `canon_rename` / `cm_pair_link` / `comm_map` | Commutation.v:883 / :877 / (AGENT cluster) | the canonical renaming; `cre` is its endpoint action |
| `sc_far_endpoint` / `sc_far_endpoint_sym` | Commutation.v:5080 / :10081 | pointwise far-endpoint characterizations of `sc_N2` / `sc_N1` in terms of `N` — the natural induction spine for the walk-level argument |
| `r2_partner_resolves` | Commutation.v:4931 | the N-resolution wire-partner congruence (S14); the crux is that it does **not** lift to the `sc_N1`/`sc_N2` resolutions — this lemma is the lift |
| `bridge_ep` / `bridge_ep_r1` | Commutation.v:11033 / :11151 | `canon_rename` commutes with the rewire (undoes the freshening-base shift); needed to push `cre` through the walk |
| `wire_link` / `wire_links` | WireResolve.v:105 / :159 | the materialized link `bridge_r2_x` ultimately assembles from the two per-endpoint facts |

## Proposed proof structure

*(Statement-audit lens: this section records the decomposition the corrected
statement implies, not a full tactic plan.)*

- **`cross_res_comm`** (the lemma above, FORM 1) — the walk-level
  cross-resolution commutation. Strategy: induction on the r2-walk in `sc_N1`
  (the `t_chain` machinery, cf. `r2_partner_resolves` body
  `Commutation.v:4952-5072`), with the step case reduced to
  `sc_far_endpoint_sym` (the `sc_N1` mirror) + `bridge_ep_r1` to push
  `cre` through each rewire. The base case (walk stops at a non-bound
  terminal) is `bridge_ep_r1` directly.
- **`cross_res_comm_other`** (the second per-endpoint fact,
  `r2res_sc_N1 bj2 = cre (r1res_sc_N2 bi1)`) — follows from
  `cross_res_comm` + the r2-wire transitivity
  `r2res_sc_N1 bj2 = r2res_sc_N1 (r1_jump bi1)` (a `far_endpoint`-symmetry /
  same-terminal fact, cf. `sc_walk_last_is_f` `Commutation.v:4907`).
- **`bridge_r2_x`** — assembles the two per-endpoint facts into the
  materialized-link equality
  `wire_link sc_N1 c d r2 cc2 = canon_rename (wire_link sc_N2 a b r1 cc1)`
  by `mk_link`-congruence + `wire_link_canonical`.

Dependency: `cross_res_comm` → `cross_res_comm_other` → `bridge_r2_x` →
`sc_wl_block`. The first two are the new work; `bridge_r2_x` is then
mechanical.

Independence: `cross_res_comm` and the r2-wire-transitivity helper are
independent and can be developed in parallel; `bridge_r2_x` depends on both.

## Risks and open questions

1. **The concrete net does NOT exercise the non-trivial `canon_rename`.**
   Here `sc_M=6, sc_M1=5, sc_M2=6`, so `comm_map 6 5 6` is the identity on
   every id that appears (`1`, `4` ≤ `5`); both materialized links compute to
   the *identical* `(1,0)-(4,0)`, not merely equal up to rename. The
   freshening-base shift (the whole reason `bridge_ep_r1` exists) is
   untested by this witness. A hand-off-crossing variant (a crossing port
   that is a fresh hand-off target of the other rule) is needed to
   `Compute`-check the `cre`-non-identity branch before trusting the
   statement globally. **This is the main residual risk on the statement.**
2. **Premise 2 (crossing) is essential.** Without it the equality is not
   generally true (the two wires are independent and the resolutions need not
   agree). The statement must carry the crossing premise, not be stated
   unconditionally over all r1-wire-bound `g`.
3. **Bound sensitivity.** Both sides use the `wire_link` bound
   (`sc_bb2` / `sc_bb1`). Using a smaller bound could make a side `None`
   while the other is `Some`; the statement is only well-posed at the
   `wire_link` bounds (or any bound ≥ the actual walk length).
4. **Option-totality.** Stating via `map cre` (equality of `option`s) avoids
   a side-condition explosion; if the proof is easier with explicit
   `Some`-premises, that is a presentation choice, not a statement change.

## Recommendation

Top-3 next steps:

1. **Adopt FORM 1 as the lemma statement** (drop the stray
   `wire_partner_of` from the RHS; use per-endpoint `cre`; bounds
   `sc_bb2`/`sc_bb1`). Record FORM 2 as the equivalent partner-vocabulary
   form. This is a statement correction, not a design change — the
   materialized-link target `bridge_r2_x` is unchanged and is
   `Compute`-confirmed on the witness.
2. **Build a hand-off-crossing witness** (a term whose crossing port is a
   fresh hand-off target of the other rule) and `Compute`-check FORM 1 on it,
   to close risk #1 (the non-identity `cre` branch) before dispatching
   workers. If no such lambda term exists, construct a small synthetic `Net`
   in a scratch preamble.
3. **Carry the crossing premise explicitly** (premises 1–3 above) in the
   lemma so the statement is not over-claimed; confirm with the structure
   lens (lens 3) that `sc_far_endpoint_sym` + `bridge_ep_r1` give the
   induction spine for the `sc_N1` r2-walk.
