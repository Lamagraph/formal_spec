# Probe: wire-link bridge crux (hand-off terminals)

Date: 2026-12-18. Method: self-contained `Compute` probe (`_probe.v`, run via
`rocq compile`), confirming the crux flagged by the 4-lens analysis before
committing to a proof strategy for `sc_wl_block`.

## Setup

- `r1p`: a=1, b=2, arity 1 each; position 0 (port `(1,1)`) is a **hand-off**
  to `(7,1)`.
- `r2p`: c=3, d=4, arity 1 each; wire `(EpBound 0, EpBound 1)` (ports `(3,1)`,
  `(4,1)`).
- `Np`: `(3,1)` (r2 wire-bound) linked to `(1,1)` (r1 hand-off-bound);
  `(4,1)` linked to `(5,1)`.

## Results

| Query | Result |
|---|---|
| `resolve_wire_endpoint … r2p … (3,1)` | `Some (1,1)` |
| `comb_resolve 10 (3,1)` (standalone mirror) | `Some (1,1)` |
| `is_wire_bound_pos … r1p (1,1)` | `false` (hand-off, not wire) |
| `is_wire_bound_pos … r2p (1,1)` | `false` |
| `rewire_endpoint … r1p (1,1)` | `(15,1)` (freshened) |
| `rewire_endpoint … r1p (5,1)` | `(5,1)` (no-op) |

## Conclusion

The r2-only resolution terminal **can** be an r1 *hand-off*-bound port. In that
case the rewire `crw1'` **freshens** the terminal (redirects to a fresh port),
while the combined resolution `comb_resolve` **stops** at it (hand-offs are not
jumped). Hence `cwl2s` (rewire-based) ≠ `cwl2_comb` (combined-resolution-based)
on hand-off terminals.

**The Proof Plan's `cwl_comb` intermediate is therefore not the right one.**

## Refined strategy

The **direct** relationship between the two splice orders still holds, because
both sides use *materialized* wire links (which account for freshening). The
key tool is the already-proven **`bridge_ep`** (line 21086): `comm_map`
commutes with the rewire, undoing the freshening-base shift in the hand-off
case. So:

- Relate `map canon_rename cwl1s` to the non-crossing part of `wl1p` (r1 wires).
- Relate `map canon_rename wl2p` to `cwl2s` (non-crossing r2) plus the crossing
  part of `wl1p` (crossing r2).
- Combine by `Permutation_app` / `Permutation_app_comm`.

The wire-link bridge lemmas (per-connection) are proved from `bridge_ep` + the
I3 mirrors (`sc_far_endpoint_sym`, `sc_wl_char_sym`).

## Second probe: non-crossing r1 wire (rewire no-op)

Setup: r1 wire `(1,1)-(2,1)` resolving to non-bound ports `(5,1)`,`(6,1)`; r2
hand-offs only (no r2 wires). Results:
- `resolve_wire_endpoint … r1q … (1,1)` = `Some (5,1)`; `(2,1)` = `Some (6,1)`.
- `wire_link … r1q (EpBound 0, EpBound 1)` = `Some ((5,1),(6,1))`.
- `rewire_endpoint … r2q (5,1)` = `(5,1)`; `(6,1)` = `(6,1)` (no-op).

So for a **non-crossing** r1 wire whose terminals are non-bound ports, the r2
rewire is a no-op and the bridge is immediate. The **crossing** case (terminal
is a c/d wire- or hand-off-bound port, rewire non-trivial) is the crux, handled
by `bridge_ep`.
