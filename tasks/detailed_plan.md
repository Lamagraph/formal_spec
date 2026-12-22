# Detailed Plan — Task #81: Concrete CTL layer (branching-time) + `ctl_auto` proof automation

## Context

Add a concrete **CTL (Computation Tree Logic)** layer to the **Arch** — a
**branching-time** specification language, mirroring the existing LTL layer
(which is the **linear-time** specification language over the deterministic RTL
trace). Scope: **core + proof automation** (the compute-unit demo is omitted per
user: "Just CTL + proofs automation").

**Positioning (user guidance, verbatim):** *"CTL is for future Arch, not for
INet. Focus on RTL and Arch."* — the CTL layer is a **generic** branching-time
logic over a **transition relation + paths**, to be instantiated by **future
Arch transition systems** (where the Arch exhibits non-determinism — e.g.
scheduling / reduction-order choices). It is **not** tied to the INet math
model. It sits in the Arch layer beside `Ltl.v` / `LtlTac.v`, on the same
RTL/Arch foundation.

**Why branching-time (and not over `Rtl.sig`).** The LTL layer is over
`Rtl.sig (Prop)` (= `nat -> Prop`) because the RTL model is **deterministic** —
one trace, so the operators range over that single timeline. CTL is
**branching-time**: it quantifies over **many** paths (one per
non-deterministic choice). A single `Rtl.sig` cannot express "for **all**
paths" / "there **exists** a path". So the CTL core is over a **transition
relation** `step : State -> State -> Prop` and **paths** `f : nat -> State`
derived from it — the standard concrete CTL formalization. This is what makes
`AF φ` (∀ paths, eventually φ) stateable, which LTL (one path) cannot.

**Concrete, not axiomatic.** Like the concrete LTL, the **semantics is the
model**: the operators are defined directly over the transition relation +
paths, and the standard CTL laws are discharged by plain path reasoning
(intros / exists / case analysis) — no abstract axiomatic system. The operators
double as a **specification language** for future Arch branching-time
properties.

## Module layout

New files in `src/Arch/` (auto-discovered by the `rocq.theory` stanza in
`src/Arch/dune` — **no dune wiring needed**; confirmed the stanza declares the
whole theory without enumerating modules):

| File | Role | Mirrors |
|---|---|---|
| `src/Arch/Ctl.v` | core: paths + 8 operators + law set + `ctl_scope` notation | `Ltl.v` |
| `src/Arch/CtlTac.v` | automation: `ctl_db` + skeleton tactics + `ctl_auto` cascade | `LtlTac.v` |
| `src/Arch/CtlTacSelfTest.v` | synthetic self-tests (skeleton + cascade suites) | `LtlTacSelfTest.v` |

Dependency direction: `CtlTac` depends on `Ctl`; `CtlTacSelfTest` depends on
both. `Ctl` depends on **no** Arch component (generic over a transition
relation) — only `Stdlib.Arith.PeanoNat` + `Stdlib.micromega.Lia` (for the
`m < n` until reasoning).

## Design

### Representation

A **path** from state `s` is a function `f : nat -> State` with `f 0 = s` and
`step (f n) (f (n+1))` for all `n` (an **infinite** step-sequence starting at
`s`). Paths are `Prop`-sorted (specification, not witness-carrying).

```
path (State : Type) (step : State -> State -> Prop) (s : State) (f : nat -> State) : Prop
  := f 0 = s /\ forall n, step (f n) (f (n+1)).
```

### The 8 operators (evaluated at state `s`)

| | Universal `A` | Existential `E` |
|---|---|---|
| Next ◯ | `AX φ s := forall s', step s s' -> φ s'` | `EX φ s := exists s', step s s' /\ φ s'` |
| Always □ | `AG φ s := forall f, path s f -> forall n, φ (f n)` | `EG φ s := exists f, path s f /\ forall n, φ (f n)` |
| Eventually ◇ | `AF φ s := forall f, path s f -> exists n, φ (f n)` | `EF φ s := exists f, path s f /\ exists n, φ (f n)` |
| Until U | `AU φ ψ s := forall f, path s f -> exists n, ψ (f n) /\ forall m, m < n -> φ (f m)` | `EU φ ψ s := exists f, path s f /\ exists n, ψ (f n) /\ forall m, m < n -> φ (f m)` |

All take explicit params `(State : Type) (step : State -> State -> Prop) (…)
(s : State)` (INet-style explicit params; the notation threads them via a
section).

### Law set (15 laws, all **constructive**, valid **without** a totality/divergence assumption)

The concrete setting has **no** "every state has a successor" assumption, so
laws that require extending a finite prefix to an infinite path are **excluded**
(e.g. `AG φ -> AX φ`, `AF φ -> EF φ`, `ψ s -> EU φ ψ s` are **not** valid here —
recorded as a design note). The law set is kept **fully constructive** (no
`classic` / `Classical_Prop`): **all 6 dualities are stated as one-way
implications** — the reverse (`<--`) is not constructively valid (it yields
`~~ φ`, not `φ`; an unbounded existential is not decidable, so
`~ (forall s', step s s' -> ~ φ s')` does not constructively yield
`exists s', step s s' /\ φ s'`). The one-way direction is the useful one
(`EX φ` ⇒ `~ AX ¬φ`). The 15 valid laws:

**Duality (6) — all one-way:**
1. `AX φ s -> ~ EX (fun s' => ~ φ s') s`
2. `EX φ s -> ~ AX (fun s' => ~ φ s') s`
3. `AG φ s -> ~ EF (fun s' => ~ φ s') s`
4. `EF φ s -> ~ AG (fun s' => ~ φ s') s`
5. `AF φ s -> ~ EG (fun s' => ~ φ s') s`
6. `EG φ s -> ~ AF (fun s' => ~ φ s') s`

**Distribution (4):**
7. `AG (fun s' => φ s' /\ ψ s') s <-> AG φ s /\ AG ψ s`
8. `AX (fun s' => φ s' /\ ψ s') s <-> AX φ s /\ AX ψ s`
9. `EF (fun s' => φ s' \/ ψ s') s <-> EF φ s \/ EF ψ s`
10. `EX (fun s' => φ s' \/ ψ s') s <-> EX φ s \/ EX ψ s`

**Implications (2):**
11. `AG φ s -> AF φ s` (φ at every position ⇒ φ at position 0)
12. `φ s -> AF φ s` (φ now ⇒ φ eventually on every path, at position 0)

**Until (3):**
13. `AU φ ψ s -> AF ψ s`
14. `ψ s -> AU φ ψ s` (ψ now ⇒ until satisfied immediately, witness n = 0)
15. `EU φ ψ s -> EF ψ s`

### Notation (`ctl_scope`)

A dedicated scope (delimiter `ctls`) with the standard CTL glyphs, in a section
threading `(State : Type) (step : State -> State -> Prop) (s : State)`:
`'AX' φ`, `'EX' φ`, `'AG' φ`, `'EG' φ`, `'AF' φ`, `'EF' φ`, `'A' φ 'U' ψ`,
`'E' φ 'U' ψ`. (Parse constraint, Rocq 9.3: a notation needs at least one
*symbol* — a glyph or a single-quote-escaped identifier; a bare letter is an
identifier, not a symbol. The unary operators therefore use a single-quote-
escaped identifier (`'AX'`, …) as the symbol; the until operators use
`'A'`/`'E'` + `'U'`. A bare `A`/`E` identifier for the path quantifier is not
viable: `A 'X' φ` and `E 'X' φ` would both normalize to `_ X _` and conflict.)

### Automation (`CtlTac.v`)

Mirrors `LtlTac.v` (D2 skeleton/residual separation, D3 hint-DB contract,
cascade driver). The **key difference** from LTL: CTL quantifies over **paths**
(functions `nat -> State`), so the universal-operator residuals (`AG`/`AF`/
`AU`) are about an **arbitrary path function** `f` — richer than LTL's
`nat`-timeline residuals.

- **`ctl_db`** hint DB: seeded with the 15 `Ctl` laws (for `eauto with ctl_db`).
- **`ctl_simpl`**: unfold the 8 operators to core form, then `cbn` (the
  `repeat match` + single-`unfold` structure — multi-constant `unfold` is a
  syntax error in Rocq 9.3; `cbn` does not delta-unfold constants applied to
  lambdas, so `unfold` is used).
- **Skeleton tactics** (recognize a goal shape, emit the mechanical skeleton,
  leave first-order residuals; **fail with a message** on a non-matching shape —
  D2):
  - `ctl_ax` — `|- forall s', step ?s ?s' -> ?body` → `intros s' Hstep` (residual `?body`).
  - `ctl_ag` — `|- forall f, path ?s ?f -> forall n, ?body` → `intros f Hpath n` (residual `?body`).
  - `ctl_af` — `|- forall f, path ?s ?f -> exists n, ?body` → `intros f Hpath` (residual `exists n, ?body`).
  - `ctl_au` — `|- forall f, path ?s ?f -> exists n, ?b1 /\ forall m, m < n -> ?b2` → `intros f Hpath` (residual `exists n, …`).
  - `ctl_ex` / `ctl_eg` / `ctl_ef` / `ctl_eu` — the **existential** operators: the path/state **witness is content** (the caller supplies it); the tactic recognizes the folded form and leaves the goal for the caller (or applies a `ctl_db` law if one matches).
- **`ctl_auto`** cascade driver (the entry point; **must close the self-test
  suite**): `repeat first [ assumption | lia | ctl_simpl; first [ ctl_au | ctl_af | ctl_ag | ctl_ax ] | (cbn; eauto with ctl_db) | (eauto with ctl_db) ]`. Ordering: the more-specific universal shapes (`AU` ⊂ `AF` ⊂ `AG` ⊂ the `forall f, path …` shape; `AX` is the `forall s', step …` shape) are tried most-specific-first so a general skeleton doesn't grab a specific shape with the wrong skeleton (mirrors LTL's D9 `ltl_leadsto`-before-`ltl_always` ordering).

**Honest limits** (recorded in the module header, mirroring `LtlTac.v`): not a
decision procedure / model checker; the existential-operator **path witness**
(which path, why it exists) is content the caller supplies; weakest for goals
whose universal residual needs a non-trivial path argument (the caller
discharges it).

## Subtasks

### S0: `Ctl.v` core (paths + 8 operators + 15 laws + `ctl_scope`) [done — 7526406]

**Code:** New file `src/Arch/Ctl.v`:
- rocqdoc module header (the "concrete CTL / branching-time / why-not-Rtl.sig /
  layering / notation / scope" narrative — mirror `Ltl.v`'s header structure).
- `Require Import Stdlib.Arith.PeanoNat. Require Import Stdlib.micromega.Lia.`
  (+ `Open Scope nat_scope.`).
- `Definition path`.
- 8 operator `Definition`s (`AX`/`EX`/`AG`/`EG`/`AF`/`EF`/`AU`/`EU`).
- 15 law `Lemma`s with proofs (the statements above; proofs by path reasoning —
  `intros` / `exists` / `split` / `destruct` / `lia`; the duality laws by the
  forward/backward arguments sketched in the design).
- `Declare Scope ctl_scope. Delimit Scope ctl_scope with ctls.` + the 8
  notations in a section threading `(State) (step) (s)`.

**Tests:** The 15 law proofs (proofs are the tests). `dune build` green with
`Ctl.v` (zero `Admitted`/`Admit`/`Abort`).

**Docs:** rocqdoc module header + per-definition/lemma comments (each law's
statement + a one-line "why it holds / why the excluded laws don't").

**Spec:**
- Ground the exact signatures via rocq-mcp (`rocq_start` on a scratch `Ctl.v`,
  `Check`/`Print` each operator) before writing proofs — catch any
  statement/definition mismatch up front.
- The 15 law statements are exactly as listed in the Design §Law set. Do NOT
  add the excluded laws (`AG φ -> AX φ`, `AF φ -> EF φ`, `ψ s -> EU φ ψ s`,
  `AU φ ψ -> AG (φ \/ ψ)`, `φ s -> EF φ s`) — they are invalid without a
  totality assumption; record them in the module header as "excluded (need
  totality)".
- Notation: `U` single-quote-escaped; the section threads `(State) (step) (s)`.

### S1: `CtlTac.v` skeleton tactics + `CtlTacSelfTest.v` skeleton suite [done — 1b17014]

**Code:**
- New file `src/Arch/CtlTac.v`: rocqdoc header (mirror `LtlTac.v`'s — the
  tactics, the design decisions D2/D3/D7/D9 analogues, the honest limits, the
  Rocq 9.3 pitfalls); `Require Import LamaGraph.Arch.Ctl. Require Import
  Stdlib.micromega.Lia.`; `Create HintDb ctl_db.` + `Hint Resolve <the 15 laws>
  : ctl_db.`; `ctl_simpl`; the skeleton tactics (`ctl_ax`, `ctl_ag`, `ctl_af`,
  `ctl_au`, `ctl_ex`, `ctl_eg`, `ctl_ef`, `ctl_eu`).
- New file `src/Arch/CtlTacSelfTest.v`: rocqdoc header (mirror
  `LtlTacSelfTest.v`); a `Section` with a **synthetic transition system** (a
  generic `State` type + a concrete `step` relation + a concrete `s` +
  predicates `P`/`Q`); the **skeleton self-tests** (`t_ctl_simpl`, `t_ctl_ax`,
  `t_ctl_ag`, `t_ctl_af`, `t_ctl_au`, + duality/distribution/until-law tests) —
  each closed by the corresponding skeleton tactic + the one residual the
  skeleton leaves.

**Tests:** `dune build` green with `CtlTac.v` + `CtlTacSelfTest.v` (the
skeleton self-tests pass).

**Docs:** rocqdoc headers + per-tactic/per-test comments (recognition form,
skeleton, residual — mirror `LtlTac.v`/`LtlTacSelfTest.v`).

**Spec:**
- The synthetic transition system: pick a small concrete `step` (e.g. over
  `State := nat` with `step i j := j = S i` — a single-successor chain, so
  paths are determined) OR a generic `Variable (State : Type) (step : State ->
  State -> Prop)` with hypotheses. Prefer the **generic** form (like
  `LtlTacSelfTest`'s `Variable (t : Type) (step : t -> t)`) so the tests pin
  the tactic contracts without a specific system.
- Self-test goals use the **operator form** (not pre-unfolded) so they exercise
  the full `ctl_simpl` pipeline (mirror `LtlTacSelfTest`).
- Universal-operator tests (`t_ctl_ag`, `t_ctl_af`, `t_ctl_au`) use **trivial**
  residuals (e.g. `fun s' => s' = s'`, `fun s' => True`) so the skeleton +
  `reflexivity`/`trivial` closes them — these pin the skeleton contracts.
- Existential-operator tests (`t_ctl_ef`, etc.) supply the path/state witness
  explicitly (content).
- Negative behavior (a tactic fails on a non-matching shape) is verified
  interactively during development, not committed (Coq has no "assert this
  tactic fails" idiom — mirror `LtlTacSelfTest`).

### S2: `ctl_auto` cascade + `CtlTacSelfTest.v` cascade suite [done — 7b81e15]

**Implementation note (deviation from the spec below):** the existential
tactics are **not in the cascade at all** (their witnesses are content), so no
`*_try` variants were needed; the cascade gained a `ctl_eexists` branch
(smallest witness `n = 0` for `exists n : nat, _` residuals — the trivial
`AF`/`AU` residuals that `eauto` alone cannot close).

**Code:**
- `src/Arch/CtlTac.v`: add the `ctl_auto` cascade driver (the structure in
  Design §Automation) + the `*_try` variants (fail-not-noop, so the cascade
  can't shadow the `eauto` branches — mirror `ltl_beven_try`/`ltl_buntil_try`).
- `src/Arch/CtlTacSelfTest.v`: add the **cascade suite** (`t_auto_ax`,
  `t_auto_ag`, `t_auto_af`, `t_auto_au`, + duality/distribution/until-law
  `t_auto_*` + edge cases) — each closed by `ctl_auto` **alone** (plus the one
  residual the cascade leaves for the caller, where noted).

**Tests:** `dune build` green; **the `ctl_auto` cascade closes the entire
self-test suite** (the "full cascade required" acceptance criterion).

**Docs:** rocqdoc comment on `ctl_auto` (the cascade structure, the ordering
rationale, the termination argument — mirror `ltl_auto`'s comment).

**Spec:**
- The cascade **must** close the cascade suite with no `Admitted`. If a
  self-test goal is not closable by the cascade as designed, **revise the
  self-test goal** (make the residual a law consequence / trivial) rather than
  weakening the cascade — the suite pins the cascade's contract.
- If the cascade proves intractable on a goal shape after genuine iteration
  (≥ 2 distinct approach families fail), escalate to a `proof-strategy`
  analysis before changing the cascade design; record the outcome in the module
  header's honest-limits section.
- Termination: every cascade branch closes the goal, strictly reduces the
  temporal structure (intros / unfold), or fails — no no-op branch (the `*_try`
  variants `fail 1`, not `idtac`).

### S3: docs + full quality gate [done — gate PASS: dune build + rocqchk + dune build @doc all green; no code changes needed]

**Code:** none (polish only — fix any rocqdoc gaps surfaced by the doc build).

**Tests:** The full quality gate (per the `quality-gates` skill):
- `dune build` green (zero `Admitted`/`Admit`/`Abort`).
- `rocqchk` passes.
- `dune build @doc` renders (the `build-docs` skill).

**Docs:** Verify the rocqdoc-rendered `Ctl.v` / `CtlTac.v` / `CtlTacSelfTest.v`
are self-contained and human-readable (module headers stand without external
explanation — the `documentation` skill). Update `docs/design.md` module layout
if the target layout should list the new Arch temporal modules (check whether
`Ltl.v`/`LtlTac.v` are listed; if not, leave `Ctl.*` unlisted for consistency —
the layout is "a target, not a mandate").

**Spec:**
- Run the gate on the integrated state; iterate to green.
- Confirm no new warnings introduced by the new files (the build log should not
  gain warnings from `Ctl.v`/`CtlTac.v`/`CtlTacSelfTest.v`).

## Risks

- **`ctl_auto` tractability (the main risk).** CTL residuals quantify over
  paths (functions `nat -> State`), richer than LTL's `nat`-timeline residuals.
  Mitigation: S1 ships the skeletons regardless; S2 iterates the cascade until
  it closes the suite, with the self-test goals designed to have law-consequence
  / trivial residuals; escalate to `proof-strategy` on systematic struggle.
- **Excluded-law confusion.** The invalid-without-totality laws (`AG φ -> AX φ`,
  etc.) are tempting to add but are **false** in the concrete setting. They are
  explicitly excluded and recorded; a subagent must not "fix" a failing proof by
  adding one.
