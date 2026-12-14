# Detailed Plan — Task #67: Lambda-calculus ↔ interaction-net round trip

**Task:** [#67](https://github.com/Lamagraph/formal_spec/issues/67)
**Branch:** `feature/59-innet-improvements` (shared worktree with hub #59, per user
instruction "parallel, same worktree, no conflicts")
**Commit scope:** `67-S<n>`
**Plan file:** `tasks/detailed_plan_67.md` (separate from #59's
`tasks/detailed_plan.md` because the two tasks run in parallel in one worktree —
documented deviation from the one-plan-file norm)

## Context (read first)

Goal: prove the IN math model is **correct** by establishing a faithful round trip
with the lambda calculus. The lambda-calculus side is the **source of truth**; the
IN side is what we validate. Two properties:

- **Round trip:** `decode (encode l) = l` (plain equality — de Bruijn indices, so
  there is **no α-equivalence** to quotient by).
- **Semantic preservation:** `lambda_nf l = decode (net_NF (encode l))` for
  normalizing `l`.

## Design decision (user-confirmed): **UNTYPED-FIRST**

The lambda side uses **Huet's `rocq-archive/lambda`** (the *pure / untyped* lambda
calculus, de Bruijn indices) as the **sole source of truth** for now. It covers
**all** examples — Church booleans/naturals, arithmetic, logic, the Y-combinator,
fib, factorial, even/odd mutual recursion — because every one of them is an untyped
de Bruijn term.

The **pi8027 STLC typed tier is DEFERRED** (see "Deferred" below): it needs
mathcomp (`ssrnat`/`seq`/`eqtype`), which is **not installable in this environment**
(the opam repo excludes mathcomp; no prebuilt `.vo`s on disk; only the foundational
SSReflect modules ship in `Stdlib.ssr`).

**Why untyped-first:**
- Huet is **plain Coq** (`Require Import Arith` → `Nat`; no mathcomp) ⇒ unblocked.
- **de Bruijn** ⇒ no α-equivalence (the round trip is plain equality).
- Huet already proves **`confluence_beta_reduction : confluence lambda red`**
  (Church–Rosser) + **uniqueness of normal forms** — exactly the metatheory the
  `net_NF` correspondence needs.
- All examples are expressible untyped, so nothing is lost by deferring the typed
  tier (only the STLC *typing* of the Church examples is deferred).

## Library: Huet `rocq-archive/lambda`

Gérard Huet, *Residual Theory in Lambda-Calculus* (INRIA Rocquencourt).
- **Terms:** de Bruijn — `Ref n / Abs / App`.
- **Reduction:** `red1` (β-step: `beta`, `abs_red`, `app_red_l`, `app_red_r`),
  `red` (transitive closure), `par_red` (parallel), `conv` (β-conversion).
- **Metatheory:** `confluence_beta_reduction : confluence lambda red` (Church–Rosser)
  + uniqueness of normal forms, proved via the Prism/Cube lemmas.
- **Era:** Coq V5.10/V6.3 (1993–99) ⇒ needs *mechanical* adaptation to Rocq 9.3
  (`simple induction` → `induction`; `trivial with arith` → `trivial`/explicit arith;
  `unfold all` → targeted `unfold`; old `Arith` API `compare`/`test`/`inleft`/`inright`/
  `pred` → `Nat.*` / `left`/`right`; `Require Import Arith` → `Require Import Nat`).
- **License:** **LGPL 2.1+** (keep per-file headers + attribution).

## The λ → IN translation

Follows `formal_spec/src/LambdaCalculus/Lambda_to_IN.md`: three agents — `a` (arity 2,
abstraction/application), `d` (arity 2, duplicator), `e` (arity 0, eraser) — six
interaction rules, inductive translation by lambda-term structure. The `(a,d,e)`
instantiation is the IN encoding of the lambda calculus (single tier now).

## Layering (new layer)

`Basics` → `INet` → **`LambdaCalculus`** → `Arch`. `LambdaCalculus` reuses `INet`
(downward) and the vendored Huet library (which sits below all project layers, like
Stdlib). `docs/design.md` module layout is updated in S2.

## Concurrency model (user-confirmed)

Two agents run in parallel in this worktree — the **lambda agent** owns
`src/LambdaCalculus/`, the **nets agent** owns `src/INet/` (finishing hub #59's S4
confluence). Disjoint files ⇒ no conflicts. When the lambda agent hits an IN-model
defect, it reports to the parent, who relays to the nets agent; the nets agent fixes
and reports back.

## Dependency on hub #59

`net_NF` (the IN normal form) is **unique** only once #59's S4 confluence is proved.
Therefore **S1–S4 are independent** of #59 confluence; **S5 (semantic preservation)
and S6 (examples)** require `net_NF` uniqueness and are **blocked until #59 S4 is
committed**.

## Execution order & subtask mapping

| Sub | Title | Depends on | Closes |
|-----|-------|-----------|--------|
| S1 | Vendor Huet `rocq-archive/lambda` (untyped) | — | — |
| S2 | Instantiate the IN model with `(a,d,e)` agents + 6 rules | S1 | — |
| S3 | Untyped `encode` + `decode` (Huet) | S1,S2 | — |
| S4 | Untyped round trip | S3 | — |
| S5 | Semantic preservation (untyped) | S4 + **#59 S4** | — |
| S6 | Examples + verification | S5 | `Closes #67` |

---

### S1: Vendor Huet `rocq-archive/lambda` (untyped tier)

**Code:** New dir `src/LambdaCalculus/huet/` with the `rocq-archive/lambda` sources
(`Terms.v`, `Redexes.v`, `Reduction.v`, `Substitution.v`, `Conversion.v`,
`Confluence.v`, `Cube.v`, `Marks.v`, `Residuals.v`, `Simulation.v`, `Lambda.v`,
`Test.v`). New `dune` stanza `(rocq.theory (name LamaGraph.LambdaCalculus.Huet)
(theories Stdlib))`. Adapt to Rocq 9.3 (mechanical, as listed above).
**Tests:** none — the library's confluence theorem (`confluence_beta_reduction`) is
checked by the build. A trivial `Check` of `lambda`, `red`, `confluence_beta_reduction`.
**Docs:** rocqdoc header noting the source (Gérard Huet, *Residual Theory in
Lambda-Calculus*, INRIA), the **LGPL 2.1+** license (keep per-file headers +
attribution), and that it is the **source of truth** for the round-trip.

**Spec:**
- Fetch `rocq-archive/lambda`, copy the `.v` sources into `src/LambdaCalculus/huet/`.
- Wire a `rocq.theory` stanza; make it build under Rocq 9.3.
- Record the API (`lambda` term type, `red1`/`red`, `conv`, `confluence_beta_reduction`)
  in a header comment for S3/S4.
- Also remove the now-deferred empty `src/LambdaCalculus/pi8027/` stub (typed tier
  deferred) so the tree is tidy.
- Split into S1a/S1b if adaptation is large; each leaves `dune build src/LambdaCalculus/`
  green.

### S2: Instantiate the IN model with `(a,d,e)` agents + 6 rules

**Code:** New `src/LambdaCalculus/Agents.v`. Define the label type for the three
agents (`a`, `d`, `e`), the arity function (`Ar a = 2`, `Ar d = 2`, `Ar e = 0`),
the six interaction rules as `Rule` values, and the `System` packaging them.
Update `docs/design.md` module layout to add the `LambdaCalculus/` layer.
**Tests:** Proof that the `System` satisfies `sys_valid` (each rule's RHS is
well-formed, `conn_valid` holds, LHS matches). This is the key correctness anchor:
the λ-calculus rules are a valid IN `System`.
**Docs:** rocqdoc on the `System` explaining the `(a,d,e)` encoding and mapping each
of the six rules to its λ-calculus meaning (β-reduction, duplication, erasure).
Update `docs/design.md` (module layout + a standing design decision recording the
untyped-first λ adoption: Huet `rocq-archive/lambda`, de Bruijn, confluence + unique
NF; typed tier deferred pending mathcomp).

**Spec:**
- Labels: an inductive `lam_agent` with constructors `A` (arity 2), `D` (arity 2),
  `E` (arity 0). `Ar : lam_agent -> nat`.
- The six rules from `Lambda_to_IN.md`, each as a `Rule lam_agent` with the
  appropriate `ru_conn` (the unified RHS interface). Map each rule's LHS pair and
  RHS net + connections exactly as in the md.
- `Definition lam_system : System lam_agent := mkSystem …`.
- `Lemma lam_system_valid : …` — the `sys_valid` obligation (the "equivalence to the
  reference" anchor per principle M1: the rules are a valid instantiation of the IN
  model).
- Reuse `LamaGraph.INet.Agent` (`System`, `Rule`, `conn_valid`, `sys_valid`) —
  do not re-encode.

### S3: Untyped `encode` + `decode` (Huet)

**Code:** New `src/LambdaCalculus/Encode.v` (`encode`) and `src/LambdaCalculus/Decode.v`
(`decode`).
**Tests:** `Lemma encode_wf : forall l, well_formed … (encode l)` — the encoded net is
well-formed. A small `Eval`/`Print` sanity check on `\x.x` and `\x.xx` matching the
md's examples.
**Docs:** rocqdoc on `encode`/`decode` stating the translation rules (inductive by
term structure) and the invariant (well-formedness).

**Spec:**
- `encode : Huet.lambda -> Net lam_agent` — inductive on the de Bruijn term:
  `Abs` → `a` agent; `App` → `a` agent; `Ref` (variable use) → `d` (duplicator) /
  `e` (eraser) as in the md. Closed terms only (no free vars).
- `decode : Net lam_agent -> Huet.lambda` — the inverse reading of the `(a,d,e)` net
  back to a de Bruijn term.
- Prove `encode_wf`.
- Reuse `LamaGraph.INet.Net` (`Net`, `well_formed`, `mkNet`).

### S4: Untyped round trip

**Code:** New `src/LambdaCalculus/RoundTrip.v`.
**Tests:** `Theorem roundtrip : forall l, decode (encode l) = l` (de Bruijn equality —
no α).
**Docs:** rocqdoc stating the round-trip theorem and that de Bruijn equality is the
right notion (no α-renaming to quotient by).

**Spec:**
- Prove `decode ∘ encode = id` (de Bruijn equality).
- Strategy: induction on the de Bruijn term; the `d`/`e` bookkeeping cancels under
  decode.
- This is the M1 equivalence lemma.

### S5: Semantic preservation (untyped)  **[blocked on #59 S4]**

**Code:** New `src/LambdaCalculus/SemPres.v`.
**Tests:**
- `Theorem sem_pres : forall l, normalizes l -> lambda_nf l = decode (net_NF (encode l))`
  (untyped is not strongly normalizing; stated for normalizing `l`; Huet's
  `confluence_beta_reduction` gives λ-side NF uniqueness, #59 S4 gives IN-side
  `net_NF` uniqueness).
**Docs:** rocqdoc stating the theorem and the SN caveat for the untyped tier.

**Spec:**
- Requires #59 S4 (confluence ⇒ `net_NF` unique) to be committed.
- Define `is_normal_form l` (no β-redex) and `normalizes l` (∃ nf, `red l nf` ∧
  `is_normal_form nf`); `lambda_nf l` for normalizing `l` is the unique NF (by Huet
  confluence).
- Relate the λ β-normalization (Huet `red`) to the IN `step_star` reduction to
  `net_NF`. The key lemma: one λ β-step corresponds to a bounded number of IN `step`s
  (and vice versa), so the normal forms agree under decode.
- Reuse `LamaGraph.INet.Rewrite` (`step`, `step_star`, `net_NF`, `is_normal_form`).

### S6: Examples + verification  **[blocked on #59 S4]**

**Code:** New `src/LambdaCalculus/Examples.v`.
**Tests:** For each example, a checked computation/proof that the λ-normal form equals
the decoded IN normal form (via S5):
- **Church encoding:** booleans, naturals; arithmetic (`add`, `mul`); logic
  (`and`, `or`, `not`).
- **Recursion via the Y-combinator:** `fib`, `factorial`, even/odd mutual recursion
  (on Church numerals).
**Docs:** rocqdoc with the example terms and their expected normal forms.

**Spec:**
- Define the example terms as untyped de Bruijn terms (Church arithmetic/logic;
  Y-combinator + recursion).
- For each, verify `lambda_nf l = decode (net_NF (encode l))` (a concrete instance of
  S5), and where useful, `Eval compute` the IN reduction to show the net shrinks to
  the expected `(a,d,e)` normal form.
- Final commit carries `Closes #67`.

---

## Deferred (typed tier — pending mathcomp)

The pi8027 STLC typed tier is deferred until mathcomp (`ssrnat`/`seq`/`eqtype`) is
provisioned (working opam repo or prebuilt `.vo`s for Rocq 9.3). When resumed:
- **D1:** Vendor pi8027 `STLC.v` (+ `coq/lib/`) — SSReflect from `Stdlib.Ssr`.
- **D2:** Typed `encode` + `decode` (pi8027 STLC term).
- **D3:** Typed round trip.
- **D4:** Typed semantic preservation + typed examples (Church arithmetic/logic with
  strong normalization).

## Design Notes (discovered during implementation)

- **Huet `rocq-archive/lambda` is untyped, not STLC** (confirmed by reading the
  sources). de Bruijn ⇒ no α-equivalence in the round trip.
- **mathcomp is not installable in this environment** (opam repo excludes it; no
  prebuilt `.vo`s on disk; only foundational SSReflect in `Stdlib.ssr`). Hence
  untyped-first; the typed tier is deferred.
- **Huet is LGPL 2.1+** (project is MIT). Source-level vendoring of a proof library
  is a non-issue in practice; keep per-file license headers + attribution.
- _(more to be populated as the subtasks run — confluence interactions, encoding
  subtleties)_
