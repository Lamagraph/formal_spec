# Concrete two-splice example: `(\x.xx)(\x.x)`

**Purpose:** a real net exercising the sc_wl_block geometry (commutation of two
disjoint splices). Source: the step-by-step reduction in
`src/LambdaCalculus/Lambda_to_IN.md` (example 4), reproduced here with the
actual `encode`/`raw_splice` computations (rocq-mcp, Rocq 9.3).

**Term:** `(\x.xx)(\x.x)` = `App (Abs (App (Ref 0) (Ref 0))) (Abs (Ref 0))`.

## Encoding (N0)

Agents: `0(A) 1(D) 2(A) 3(A) 4(A)`.
Links: `(4,0)-(0,0)`, `(4,2)-(3,0)`, `(0,1)-(2,1)`, `(0,2)-(1,0)`,
`(1,1)-(2,0)`, `(1,2)-(2,2)`, `(3,1)-(3,2)`.

Mapping to the md's labels: agent 4 = outer application (a3), agent 0 = function
abstraction `(\x.xx)` (a0), agent 2 = inner application `x x` (a1), agent 3 =
argument abstraction `(\x.x)` (a2), agent 1 = duplicator (d).

## Reduction

- **Step 1** — active pair (4,0) [rule_a_a, the outer β-redex]:
  N1 = agents `1(D) 2(A) 3(A)`; links `(1,0)-(3,0)`, `(1,1)-(2,0)`,
  `(1,2)-(2,2)`, `(3,1)-(3,2)`.
- **Step 2** — active pair (3,1) [rule_a_d]:
  N2 = agents `2(A) 4(D) 5(D) 6(A) 7(A)`; links `(2,0)-(6,0)`, `(2,2)-(7,0)`,
  `(4,0)-(5,0)`, `(4,1)-(6,1)`, `(4,2)-(7,1)`, `(5,1)-(6,2)`, `(5,2)-(7,2)`.

### The two-active-pair state (N2)

Two **disjoint** active pairs (main ports linked):
- **(2,6)** — both `A`, main ports `(2,0)-(6,0)` → **rule_a_a**.
- **(4,5)** — both `D`, main ports `(4,0)-(5,0)` → **rule_d_d**.

They share no agents, so they can fire in either order. This is the sc_wl_block
scenario (two splices r1/r2 whose wire-links must commute).

## Both orders give the same normal form (confluence)

- **Order 1** (rule_d_d on (4,5) first, then rule_a_a on (2,6)):
  - O1a = agents `2(A) 6(A) 7(A)`; links `(2,0)-(6,0)`, `(2,2)-(7,0)`,
    `(6,1)-(6,2)`, `(7,1)-(7,2)`.
    (rule_d_d eliminated the duplicators and wired `(6,1)-(6,2)` and
    `(7,1)-(7,2)`.)
  - O1f = agent `7(A)`; link `(7,1)-(7,2)`.
- **Order 2** (rule_a_a on (2,6) first, then rule_d_d on (4,5)):
  - O2a = agents `4(D) 5(D) 7(A)`; links `(4,0)-(5,0)`, `(4,2)-(7,1)`,
    `(5,2)-(7,2)`, `(5,1)-(7,0)`.
    (rule_a_a eliminated the constructors and wired `(5,1)-(7,0)`; agent 4 port 1
    became free.)
  - O2f = agent `7(A)`; link `(7,1)-(7,2)`.

**Both orders yield the identical net:** a single `A` agent (id 7) with link
`(7,1)-(7,2)` — the encoding of `\x.x`. So `(\x.xx)(\x.x) →* \x.x`, and the two
splices commute.

## Wire-link trace (the commutation)

- Order 1: rule_d_d creates `(6,1)-(6,2)` + `(7,1)-(7,2)`; the subsequent
  rule_a_a on (2,6) absorbs `(6,1)-(6,2)` (its endpoints are the eliminated
  constructors' aux ports) and keeps `(7,1)-(7,2)`.
- Order 2: rule_a_a creates `(5,1)-(7,0)`; the subsequent rule_d_d on (4,5)
  absorbs `(5,1)-(7,0)` and keeps `(7,1)-(7,2)`.

The transient wire-links differ between the orders, but the **surviving**
wire-link (`(7,1)-(7,2)`) is the same — the multiset of surviving wire-links is
invariant, which is exactly what `sc_wl_block` (a `Permutation` of the wire-link
blocks) asserts.

## Caveat / next step

This example has **no wires** (all links are direct; no rewired-port
resolution). It exercises the *agent-elimination* half of the commutation but
not the *wire-resolution* half — the crux of the missing walk-level
cross-resolution commutation (#93). To exercise the wire-resolution aspect, a
term whose reduction creates a link that connects to a port which is itself part
of another splice's boundary (a "crossing" component) is needed.

---

# Crossing example: `(\x. x x) ((\y. y) (\z. z))`

**Purpose:** a real net where two splices' wire-resolution **crosses** — the
duplicator created by the outer redex has its wire-resolution go *through* the
inner redex's boundary. This is the #93 crux geometry.

**Term:** `(\x. x x) ((\y. y) (\z. z))` =
`App (Abs (App (Ref 0) (Ref 0))) (App (Abs (Ref 0)) (Abs (Ref 0)))`.

## Encoding (M0)

Agents: `0(A) 1(D) 2(A) 3(A) 4(A) 5(A) 6(A)`.
- Agent 6 = outer application; agent 0 = function abstraction `(\x.xx)`;
  agent 1 = duplicator (body `x x` uses `x` twice); agent 2 = inner application
  `x x`; agent 5 = argument application `(\y.y)(\z.z)`; agent 3 = `(\y.y)`;
  agent 4 = `(\z.z)`.

Two **disjoint** active pairs (main ports linked):
- **(6,0)** — both `A` → rule_a_a (the outer redex).
- **(5,3)** — both `A` → rule_a_a (the inner redex, the argument).

## The crossing

Fire the **outer** redex (6,0) first → M1 (agents `1(D) 2(A) 3(A) 4(A) 5(A)`).
The new link **`(1,0)-(5,1)`** connects the **duplicator's main port (agent 1)**
to **agent 5's result port** — and agent 5 is the inner redex. So the
duplicator's wire-resolution now runs *through* the inner redex's boundary.
This is the crossing component: one splice's (the outer redex's) wire goes
through the other splice's (the inner redex's) boundary.

## Confluence with the crossing

Both orders of firing the two redexes give the **identical** net:
- **Order 1** (outer (6,0) then inner (5,3)): M1f.
- **Order 2** (inner (5,3) then outer (6,0)): M2f.
- M1f = M2f = agents `1(D) 2(A) 4(A)`; links `(1,0)-(4,0)`, `(1,1)-(2,0)`,
  `(1,2)-(2,2)`, `(4,1)-(4,2)`.

The duplicator (agent 1) is connected to the inner redex's **result** (agent 4
= `\z.z`) and the inner application (agent 2 = `x x`). The crossing resolved
consistently in both orders.

## Full reduction to normal form

Continuing (the state after the crossing is the same two-active-pair shape as
the wire-free example):
- M3 = fire (4,1) [rule_a_d] → agents `2(A) 5(D) 6(D) 7(A) 8(A)` (two active
  pairs (2,7) [rule_a_a] and (5,6) [rule_d_d]).
- M4 = fire (5,6) [rule_d_d].
- M5 = fire (2,7) [rule_a_a] → **normal form**: a single `A` agent (id 8) with
  link `(8,1)-(8,2)` = the encoding of `\z.z`.

Matches the hand computation: `(\x.xx)((\y.y)(\z.z)) →* \z.z`.

## Insight for #93

The crossing is real and the commutation holds on this concrete net. The
duplicator's wire-resolution crosses the inner redex's boundary, yet the two
splices commute. This is exactly the scenario `sc_wl_block` / `bridge_r2_x`
must capture: the *walk-level* resolution of a wire that crosses another
splice's boundary must commute with that splice. The concrete net gives a
witness to check any candidate lemma against (both orders must yield the same
surviving wire-links, up to `canon_rename`).
