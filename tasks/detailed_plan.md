# Detailed Plan — Task #90: LTL `wait` (weak until) operator: `Wait` + core laws + notation

## Context

Add the **`wait`** (weak until, `W`) operator to the concrete LTL layer
(`src/Arch/Ltl.v`) — the weak counterpart of the existing `Until` (strong).
`wait` expresses "φ holds until ψ, **or forever**" — the form needed for
properties like "request eventually granted, or the machine stalls." Also cite
**coq-cds4ltl** (the source of the `wait` law set) as the reference in the
module header.

**Positioning.** The LTL layer is **concrete** (semantics over `Rtl.sig Prop`
= `nat -> Prop` traces; laws discharged by induction/case on `nat`). `Wait`
follows the same design: defined directly over the trace, laws proved
concretely. The law *statements* mirror coq-cds4ltl §3.9 (laws 169–254) but are
proved **concretely**, not imported — we adopt the theorem catalog, not the
axiomatic machinery ("adopt, don't reinvent" applied to the *statements*; the
*proofs* are ours).

**Scope.** Core `Wait` operator + 6 laws + notation + the reference citation.
**Out of scope** (follow-ups, only if a task needs them): a bounded `BWait`, and
registering `wait` in `ltl_db` / `ltl_auto`.

## Module layout

No new files. All changes in `src/Arch/Ltl.v` (auto-discovered by the
`rocq.theory` stanza in `src/Arch/dune` — no dune wiring needed):
- the module header (the coq-cds4ltl reference — S0);
- the `Wait` definition + `Wait_def` + notation (S1);
- the 5 core `wait` laws (S2).

## Design

### The operator

`Wait φ ψ k` (at cycle `k`) = "from `k`, either `φ` holds **forever** (at every
`i >= k`) or `φ` holds **until** `ψ` (some `j >= k` with `ψ j` and `φ` on
`[k, j)`)." This is the concrete form of coq-cds4ltl's `p W q ≈ □ p ∨ p U q`,
where `□ p` (from `k`) is the unbounded-always-from-`k` and `p U q` (from `k`)
is the existing `Until`:

```coq
Definition Wait (φ ψ : Rtl.sig Prop) : Rtl.sig Prop :=
  fun k => (forall i, k <= i -> φ i) \/ Until φ ψ k.
```

### Law set (6 laws, all **constructive**, discharged by induction/case on `nat`)

| Law | Statement | coq-cds4ltl | Proof sketch |
|---|---|---|---|
| `Wait_def` | `Wait φ ψ k <-> (forall i, k <= i -> φ i) \/ Until φ ψ k` | (169) | the definition unfolded (`unfold Wait; reflexivity`) |
| `Until_Wait` | `Until φ ψ k -> Wait φ ψ k` | (174) | `or_intro_right` (the until branch) |
| `Wait_perpetuity` | `(forall i, k <= i -> φ i) -> Wait φ ψ k` | (179) | `or_intro_left` (the forever branch) |
| `Wait_now` | `ψ k -> Wait φ ψ k` | (209) | `or_intro_right` + the existing `Until_now` (witness `j = k`) |
| `Wait_implies` | `Wait φ ψ k -> φ k \/ ψ k` | (206) | case on the disjunction; the until case splits `j = k` (→ `ψ k`) vs `S k <= j` (→ `φ k` by the `φ`-range) via `lia` |
| `Always_Wait` | `Always φ -> forall k, Wait φ ψ k` | (179, global) | `Always φ` gives `forall i, k <= i -> φ i` (restrict to `i >= k`) + `Wait_perpetuity` |

All 6 are **trivial-to-easy** in the concrete setting (the abstract versions in
coq-cds4ltl are hard because they're proved *in the logic*; here the semantics
is the model, so they're discharged by `lia` / case analysis).

### Notation

`ltl_scope` gains `φ 'W' ψ` for `Wait φ ψ` (level 90, right associativity —
mirroring `φ 'U' ψ`). The single-quote escape is required (a bare `W` is an
identifier, not a symbol); the symbol between the two term holes keeps it
parseable (the parse constraint in the module header).

## Subtasks

### S0: cite coq-cds4ltl in the `Ltl.v` header (doc-only) [done — 015e44f]

**Code:** `src/Arch/Ltl.v` — append the coq-cds4ltl reference to the "Why a
concrete LTL (and not an abstract one)" paragraph (after the sentence ending
`bounded liveness, response).`). No code change.

**Tests:** none — pure documentation (the build is unaffected by a comment).

**Docs:** the reference paragraph (exact text in the Spec).

**Spec:**
- Append, after the sentence ending `bounded liveness, response).`:
  > The representative of the abstract/axiomatic approach is
  > [coq-cds4ltl](https://github.com/jwiegley/coq-cds4ltl/tree/master/src) — a
  > calculational deductive system for LTL following Warford, Vega and Staley,
  > "A Calculational Deductive System for Linear Temporal Logic"
  > (<https://dl.acm.org/doi/10.1145/3387109>). It proves ~254 formula
  > equivalences *in the logic itself* over an abstract [next]/[until] with a
  > setoid equality. It is a **reference** (a source of potentially useful LTL
  > theorems), not a dependency: its theorems are stated over the abstract
  > operators and would need a bridge to our concrete [Rtl.sig (Prop)] semantics
  > to reuse, and it has no **bounded** operators (the ones that matter for
  > cycle-bounded hardware liveness).
- Match the existing header style (asterisk-comment block, `[bracketed]` code
  refs, the same line-wrap width).

### S1: `Wait` definition + `Wait_def` + notation [done — df54d42]

**Code:** `src/Arch/Ltl.v`:
- `Definition Wait (φ ψ : Rtl.sig Prop) : Rtl.sig Prop := fun k => (forall i, k <= i -> φ i) \/ Until φ ψ k.` (with a rocqdoc comment stating the "or forever / until" meaning + the coq-cds4ltl correspondence).
- `Lemma Wait_def (φ ψ : Rtl.sig Prop) (k : nat) : Wait φ ψ k <-> (forall i, k <= i -> φ i) \/ Until φ ψ k.` (proof: `unfold Wait; reflexivity`).
- `Notation "φ 'W' ψ" := (Wait φ ψ) (at level 90, right associativity, format "φ W ψ") : ltl_scope.` (with a rocqdoc comment).

**Tests:** `dune build` green with the new definition + `Wait_def` (zero
`Admitted`/`Admit`/`Abort`).

**Docs:** rocqdoc comment on `Wait` (meaning + coq-cds4ltl correspondence) +
`Wait_def` + the notation.

**Spec:**
- Ground the exact `Until` / `Always` signatures via rocq-mcp (`rocq_start` on
  `Ltl.v`, `Print Until` / `Print Always`) before writing — confirm the
  `Wait` body matches the actual `Until` definition.
- `Wait_def` is the definition unfolded — `unfold Wait; reflexivity` (or `tauto`).
- The notation mirrors `φ 'U' ψ` (level 90, right assoc, single-quote-escaped
  `W`).

### S2: the 5 core `wait` laws [done — e4db9a5]

**Code:** `src/Arch/Ltl.v` — the 5 law `Lemma`s (`Until_Wait`,
`Wait_perpetuity`, `Wait_now`, `Wait_implies`, `Always_Wait`) with proofs, each
with a rocqdoc comment (statement + one-line "why it holds").

**Tests:** the 5 law proofs (proofs are the tests). `dune build` green (zero
`Admitted`/`Admit`/`Abort`).

**Docs:** rocqdoc comment on each law (statement + why).

**Spec:**
- `Until_Wait`: `intro H. right. exact H.` (the until branch of the disjunction).
- `Wait_perpetuity`: `intro H. left. exact H.` (the forever branch).
- `Wait_now`: `intro H. right. apply Until_now. exact H.` (reuse the existing
  `Until_now` — order-independent).
- `Wait_implies`:
  ```
  intro H. destruct H as [Hforever|Huntil].
  - left. apply Hforever. lia.
  - destruct Huntil as [j [Hkj [Hψj Hφu]]].
    assert (Hcase : j = k \/ S k <= j). { lia. }
    destruct Hcase as [Hjk|HSkj].
    + right. subst j. exact Hψj.
    + left. apply Hφu. lia.
  ```
  (the `φ`-range `k <= i < j` with `i = k` gives `φ k` since `S k <= j` means
  `k < j`.)
- `Always_Wait`: `intros H k. left. intros i Hi. apply H.` (`Always φ` =
  `forall i, φ i`, restricted to `i >= k`).

### S3: full quality gate [done — gate PASS: dune build + rocqchk + dune build @doc all green; no new axioms; fixed the Wait comment bracket (d0f6c84)]

**Code:** none (verification only).

**Tests:** the quality gate — `dune build` + `rocqchk` + `dune build @doc`
(rocqdoc) all green; no new axioms.

**Docs:** confirm the rocqdoc renders the new header paragraph + `Wait` + laws
+ notation.

**Spec:**
- Run the gate per the `quality-gates` skill. It must show PASS.
- `Print Assumptions Wait.` / `Print Assumptions Wait_implies.` — no axioms
  (all constructive).

## Risks

- **Notation parse:** `φ 'W' ψ` must not collide with the existing `ltl_scope`
  notations. Mitigation: `W` is unused in `ltl_scope`; the single-quote escape +
  the symbol-between-holes keeps it parseable (checked against the parse
  constraint in the header). If it fails to parse, fall back to the named form
  (no notation) — the named `Wait` is the spec surface.
- **`Wait_implies` case split:** the until case needs the `j = k` vs `S k <= j`
  split. Mitigation: `lia` derives it from `k <= j` (the `lia` pattern used
  throughout `Ltl.v`).
