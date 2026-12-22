# Detailed Plan — Task #82: Concrete CTL* layer (branching-time + LTL path formulas) + `ctlstar_auto` proof automation

## Context

Add a concrete **CTL\*** layer to the **Arch** — the full **branching-time**
specification language that generalizes **both** the existing CTL layer
(branching-time state operators) and the LTL layer (linear-time path operators).
Scope: **core + proof automation** (the compute-unit demo is omitted, as with
#81).

**Positioning (user guidance, verbatim):** *"Create CTL* on the top of existing
CTL and LTL. Same frame: core + automation for Arch."* — the CTL* layer is a
**generic** branching-time logic over a **transition relation + paths**, to be
instantiated by **future Arch transition systems**. It sits in the Arch layer
beside `Ctl.v` / `Ltl.v`, **reusing** both (not modifying them).

**Why CTL\* (and how it composes CTL + LTL).** CTL\* applies **path
quantifiers** (`A` = all paths, `E` = exists a path — from CTL) to **arbitrary
LTL path formulas** (`pX`/`pG`/`pF`/`pU` + the bounded `pBAlways`/`pBEven`/`pBUntil`
— from LTL), with **nesting**. CTL is the fragment where each path formula is a
*single* LTL operator (`AX = A(X)`, `AG = A(G)`, …); LTL is the fragment with
*no* path quantifiers (one path). So CTL\* is the **union** of the two: it
subsumes both, and the embedding laws (below) pin the connection to the
reference (`Ctl`).

**Decisions (user-chosen, 2026-12-22):**
- **Path-formula operators: standard + bounded.** The path formulas support the
  standard LTL operators (`pX`/`pG`/`pF`/`pU`) **and** the bounded LTL operators
  (`pBAlways`/`pBEven`/`pBUntil`), so CTL* can express cycle-bounded
  branching-time properties.
- **Automation: standalone cascade.** `ctlstar_auto` handles all CTL* goal
  shapes directly (it reuses `Ltl.Next`/`Ltl.Until`/`Ltl.BUntil` inside the
  operator definitions but does **not** delegate to `ltl_auto`).

**Concrete, not axiomatic.** Like the concrete CTL and LTL, the **semantics is
the model**: the operators are defined directly over the transition relation +
paths, and the standard CTL* laws are discharged by plain path reasoning
(intros / exists / case analysis) — no abstract axiomatic system. The operators
double as a **specification language** for future Arch branching-time
properties.

**Grounded design.** The operator set and law set below were **validated by a
rocq-mcp prototype** (all 29 laws check constructively; the two totality-reverse
embedding directions were confirmed unprovable without a totality assumption and
are excluded). The subagent should re-ground the exact signatures via rocq-mcp
before writing proofs (the section-dependent operators carry `State`/`step` as
leading binders, so the arities matter for `ctlstar_simpl`).

## Module layout

New files in `src/Arch/` (auto-discovered by the `rocq.theory` stanza in
`src/Arch/dune` — **no dune wiring needed**):

| File | Role | Mirrors |
|---|---|---|
| `src/Arch/CtlStar.v` | core: path formulas + path quantifiers + 29 laws + `ctlstar_scope` notation | `Ctl.v` + `Ltl.v` |
| `src/Arch/CtlStarTac.v` | automation: `ctlstar_db` + skeleton tactics + `ctlstar_auto` cascade | `CtlTac.v` |
| `src/Arch/CtlStarTacSelfTest.v` | synthetic self-tests (skeleton + cascade suites) | `CtlTacSelfTest.v` |

Dependency direction: `CtlStarTac` depends on `CtlStar`; `CtlStarTacSelfTest`
depends on both. `CtlStar` depends on `LamaGraph.Arch.Ctl` (for `path` + the
CTL operators, for the embedding laws) and `LamaGraph.Arch.Ltl` (for
`Next`/`Until`/`BUntil`), plus `Stdlib.Arith.PeanoNat` + `Stdlib.micromega.Lia`.

## Design

### Representation (two-level, faithful to CTL*)

CTL\* has two levels: **state formulas** (about a state) and **path formulas**
(about a path, at a position). Both are plain function types, so the
state↔path mutual recursion needs no inductive.

```
StateFormula := State -> Prop
PathFormula  := (nat -> State) -> (nat -> Prop)   (* given a path f, a trace over positions *)
```

### The operators

**Path-formula operators** (all trace-preserving — they take a path `f` and a
position `k`, and nest):

| Operator | Definition | Source |
|---|---|---|
| `lift φ` | `fun f k => φ (f k)` | state→path |
| `X ψ` | `fun f => Ltl.Next (ψ f)` | = `Ltl.Next` (reuse) |
| `U ψ χ` | `fun f => Ltl.Until (ψ f) (χ f)` | = `Ltl.Until` (reuse) |
| `G ψ` | `fun f k => forall j, k <= j -> (ψ f) j` | trace version (new) |
| `F ψ` | `fun f k => exists j, k <= j /\ (ψ f) j` | trace version (new) |
| `pBAlways n ψ` | `fun f k => forall j, k <= j <= k + n -> (ψ f) j` | trace version (new) |
| `pBEven n ψ` | `fun f k => exists j, k <= j <= k + n /\ (ψ f) j` | trace version (new) |
| `pBUntil n ψ χ` | `fun f => Ltl.BUntil n (ψ f) (χ f)` | = `Ltl.BUntil` (reuse) |

**Path quantifiers** (path→state, over `Ctl.path`):

| Operator | Definition |
|---|---|
| `A ψ` | `fun s => forall f, path State step s f -> (ψ f) 0` |
| `E ψ` | `fun s => exists f, path State step s f /\ (ψ f) 0` |

**Connectives** (on path formulas, for the duality/distribution laws):

| Operator | Definition |
|---|---|
| `pneg ψ` | `fun f k => ~ (ψ f) k` |
| `pand ψ χ` | `fun f k => (ψ f) k /\ (χ f) k` |
| `por ψ χ` | `fun f k => (ψ f) k \/ (χ f) k` |

All take explicit params `(State : Type) (step : State -> State -> Prop) (…)
(s : State)` (INet-style explicit params; the notation threads them via a
section). The path-formula operators depend only on `State` (not `step`); the
path quantifiers depend on `State`/`step`/`s`.

### Law set (29 laws, all **constructive**, valid **without** a totality/divergence assumption)

The concrete setting has **no** "every state has a successor" assumption, so
laws that require extending a finite prefix to an infinite path are **excluded**
(the two totality-reverse embedding directions — recorded below). The law set is
kept **fully constructive** (no `classic` / `Classical_Prop`): the dualities are
stated as **one-way implications** (the reverse is not constructively valid).
All 29 laws were validated by the planning prototype.

**Embedding (8)** — connecting CTL* to the CTL operators (the equivalence
anchor):
1. `emb_AG`: `AG State step φ s <-> A (pG (lift φ)) s` (equiv)
2. `emb_AF`: `AF State step φ s <-> A (pF (lift φ)) s` (equiv)
3. `emb_AU`: `AU State step φ ψ s <-> A (pU (lift φ) (lift ψ)) s` (equiv)
4. `emb_AX_fwd`: `AX State step φ s -> A (pX (lift φ)) s` (one-way)
5. `emb_EG`: `EG State step φ s <-> E (pG (lift φ)) s` (equiv)
6. `emb_EF`: `EF State step φ s <-> E (pF (lift φ)) s` (equiv)
7. `emb_EX_fwd`: `E (pX (lift φ)) s -> EX State step φ s` (one-way)
8. `emb_EU`: `EU State step φ ψ s <-> E (pU (lift φ) (lift ψ)) s` (equiv)

**Excluded (need totality):** `A (pX (lift φ)) s -> AX State step φ s` and
`EX State step φ s -> E (pX (lift φ)) s` — the reverse directions require
extending a single step to an infinite path (a totality assumption the concrete
setting lacks). Confirmed unprovable by the prototype.

**Duality (2)** — one-way:
9. `A_E_duality`: `A ψ s -> ~ E (pneg ψ) s`
10. `E_A_duality`: `E ψ s -> ~ A (pneg ψ) s`

**Distribution (2):**
11. `A_conj`: `A (pand ψ χ) s <-> A ψ s /\ A χ s`
12. `E_disj`: `E (por ψ χ) s <-> E ψ s \/ E χ s`

**LTL path-formula laws (9)** — over a fixed path `f` and position `k`:
13. `G_now`: `(pG ψ f) k -> (ψ f) k`
14. `now_F`: `(ψ f) k -> (pF ψ f) k`
15. `X_F`: `(pX ψ f) k -> (pF ψ f) k`
16. `U_F`: `(U ψ χ f) k -> (F χ f) k`
17. `now_U`: `(χ f) k -> (U ψ χ f) k`
18. `G_conj`: `(pG (pand ψ χ) f) k <-> (pG ψ f) k /\ (G χ f) k`
19. `F_disj`: `(pF (por ψ χ) f) k <-> (pF ψ f) k \/ (F χ f) k`
20. `F_not_Gneg`: `(pF ψ f) k -> ~ (pG (pneg ψ) f) k`
21. `G_not_Fneg`: `(pG ψ f) k -> ~ (pF (pneg ψ) f) k`

**Bounded path-formula laws (8)** — over a fixed path `f` and position `k`
(mirror `Ltl.v`'s bounded laws, shifted to position `k`):
22. `pBAlways_0`: `(pBAlways 0 ψ f) k <-> (ψ f) k`
23. `pBAlways_S`: `(pBAlways (S n) ψ f) k <-> (ψ f) k /\ (pBAlways n ψ f) (S k)`
24. `pBEven_0`: `(pBEven 0 ψ f) k <-> (ψ f) k`
25. `pBEven_S_split`: `(pBEven (S n) ψ f) k <-> (ψ f) k \/ (pBEven n ψ f) (S k)`
26. `pBAlways_pBEven_duality`: `(pBAlways n ψ f) k -> ~ (pBEven n (pneg ψ) f) k` (one-way)
27. `pBAlways_conj`: `(pBAlways n (pand ψ χ) f) k <-> (pBAlways n ψ f) k /\ (pBAlways n χ f) k`
28. `pBUntil_0`: `(pBUntil 0 ψ χ f) k <-> (χ f) k`
29. `pBUntil_S`: `(pBUntil (S n) ψ χ f) k <-> (χ f) k \/ ((ψ f) k /\ (pBUntil n ψ χ f) (S k))`

### Notation (`ctlstar_scope`)

A dedicated scope (delimiter `ctlstars`) in a section threading
`(State : Type) (step : State -> State -> Prop) (s : State)`:
- Path quantifiers: `'A' ψ`, `'E' ψ` (single-quote-escaped — a bare `A`/`E`
  identifier collides, per the #81 parse constraint). These **bind the state**:
  `'A' ψ` is `A State step ψ s` (likewise `E`).
- Path-formula operators (`pX`/`pG`/`pF`/`pU`/`pBAlways`/`pBEven`/`pBUntil`)
  and `lift` are used **by name** (plain application) — **no notation** (Rocq
  9.3 parse constraint, verified): a single-quote-escaped identifier notation
  for them is either a no-op alias (the unary `pX`/`pG`/`pF` take no section
  variables) or **unparseable at the use site** (the multi-argument
  `pU`/`pBAlways`/`pBEven`/`pBUntil` have adjacent term holes with no
  separating symbol — the `Ltl.v` constraint; an infix form would reserve the
  name and break plain application). The named form is the spec surface (the
  `Ltl.v` precedent for `BUntil`/`LeadsTo`).

### Automation (`CtlStarTac.v`)

Mirrors `CtlTac.v` (D2 skeleton/residual separation, D3 hint-DB contract,
cascade driver). The **key difference** from CTL: the goal is **two-level** — a
path quantifier (`A`/`E`) over a path formula (`pX`/`pG`/`pF`/`pU`/bounded). The
cascade peels the path quantifier (intros the path), then peels the
path-formula operator (intros the position / leave the existential for
`ctlstar_eexists`).

- **`ctlstar_db`** hint DB: seeded with the 29 `CtlStar` laws **plus**
  `Nat.le_0_r` (the `ctlstar_eexists` residuals carry a `0 <= 0` arithmetic
  conjunct from the `k <= j` bound at position 0; `eauto` closes it via this
  hint).
- **`ctlstar_simpl`**: unfold the CTL* operators to core form, then `cbn` (the
  `repeat match` + single-`unfold` structure — multi-constant `unfold` is a
  syntax error in Rocq 9.3; `cbn` does not delta-unfold constants applied to
  lambdas). The `context [Op _ …]` patterns need the right underscore count for
  each operator's arity (ground via `Check` before writing).
- **Skeleton tactics** (recognize a goal shape post-`ctlstar_simpl`, emit the
  mechanical skeleton, leave first-order residuals; **fail with a message** on a
  non-matching shape — D2):
  - `ctlstar_a` — `|- forall f, path _ _ _ f -> ?body` → `intros f Hpath`
    (residual `?body` = the path formula at position 0).
  - `ctlstar_e` — `|- exists f, path _ _ _ f /\ ?body` → **no-op** (the path
    witness is content; the caller supplies it). Not in the cascade.
  - `ctlstar_g` — `|- forall j, _ <= j -> ?body` → `intros j Hj` (residual
    `?body`).
  - `ctlstar_pbalways` — `|- forall j, _ <= j <= _ -> ?body` → `intros j Hj`
    (residual `?body`).
  - The **existential-over-position** operators (`pF`/`pU`/`pBEven`/`pBUntil`)
    unfold to `exists j, …` and are handled by `ctlstar_eexists` (no separate
    skeleton).
- **`ctlstar_eexists`** — for an `exists j : nat, ?body` residual, try the
  smallest witness `j = 0` (`eexists 0; (cbn; eauto with ctlstar_db)`); closes
  the trivial `pF`/`pU`/`pBEven`/`pBUntil` residuals at position 0 that `eauto`
  alone cannot (it finds no witness for `j`).
- **`ctlstar_auto`** cascade driver (the entry point; **must close the
  self-test suite**): `repeat first [ assumption | lia | ctlstar_simpl; first
  [ ctlstar_a | ctlstar_pbalways | ctlstar_g ] | ctlstar_eexists | (cbn; eauto
  with ctlstar_db) | (eauto with ctlstar_db) ]`. Ordering: the path quantifier
  (`ctlstar_a`) is outermost; within the path-formula skeletons,
  `ctlstar_pbalways` (two-bound `forall`) before `ctlstar_g` (one-bound
  `forall`) — most-specific-first.

**Honest limits** (recorded in the module header, mirroring `CtlTac.v`): not a
decision procedure / model checker; the existential path-quantifier **path
witness** (which path, why it exists) is content the caller supplies; weakest
for goals whose universal residual needs a non-trivial path argument.

## Subtasks

### S0: `CtlStar.v` core (operators + 29 laws + `ctlstar_scope`) [done — b10a770]

**Code:** New file `src/Arch/CtlStar.v`:
- rocqdoc module header (the "concrete CTL* / two-level / why-it-composes-CTL+LTL
  / layering / notation / scope" narrative — mirror `Ctl.v`'s header structure).
- `Require Import LamaGraph.Arch.Ctl. Require Import LamaGraph.Arch.Ltl.
  Require Import Stdlib.Arith.PeanoNat. Require Import Stdlib.micromega.Lia.`
  (+ `Open Scope nat_scope.`).
- `Definition StateFormula`, `Definition PathFormula`.
- The 8 path-formula operator `Definition`s (`lift`/`pX`/`pU`/`pG`/`pF`/
  `pBAlways`/`pBEven`/`pBUntil`) + the 3 connectives (`pneg`/`pand`/`por`).
  The `p` prefix is **required**: the `Ltl` until notation `φ 'U' ψ` reserves
  the identifier `U` (a bare `Definition U` is unparseable once `Ltl` is
  imported), and `pX`/`pG`/`pF` are renamed for consistency.
- The 2 path quantifier `Definition`s (`A`/`E`).
- The 29 law `Lemma`s with proofs (the statements above; proofs by path
  reasoning — `intros` / `exists` / `split` / `destruct` / `lia`; the embedding
  laws by the forward/backward arguments sketched in the design; the bounded
  laws by a `lia`-derived `k = j \/ S k <= j` case split — `Nat.le_gt_dec`
  does not exist in Rocq 9.3).
- `Declare Scope ctlstar_scope. Delimit Scope ctlstar_scope with ctlstars.` +
  the `A`/`E` notations in a section threading `(State) (step) (s)` (path
  operators by name — see the Notation section).

**Tests:** The 29 law proofs (proofs are the tests). `dune build` green with
`CtlStar.v` (zero `Admitted`/`Admit`/`Abort`).

**Docs:** rocqdoc module header + per-definition/lemma comments (each law's
statement + a one-line "why it holds / why the excluded laws don't").

**Spec:**
- Ground the exact signatures via rocq-mcp (`rocq_start` on a scratch
  `CtlStar.v`, `Check`/`Print` each operator) before writing proofs — catch any
  statement/definition mismatch up front. (The design is already validated by
  the planning prototype; this re-confirms the exact arities for the
  section-dependent operators.)
- The 29 law statements are exactly as listed in the Design §Law set. Do NOT
  add the excluded laws (`A (pX (lift φ)) s -> AX …`, `EX … -> E (pX (lift φ))
  s`) — they are invalid without a totality assumption; record them in the
  module header as "excluded (need totality)".
- The path-formula operators `pX`/`pU`/`pBUntil` **reuse** `Ltl.Next`/
  `Ltl.Until`/`Ltl.BUntil` (do not redefine them). `pG`/`pF`/`pBAlways`/
  `pBEven` are new trace versions (the `Ltl.Always`/`Eventually`/`BAlways`/
  `BEven` are global, not trace-preserving).
- Notation: only `'A'`/`'E'` (single-quote-escaped, bind the state); the path
  operators + `lift` by name (see the Notation section for the parse
  constraint). The section threads `(State) (step) (s)`.

### S1: `CtlStarTac.v` skeleton tactics + `CtlStarTacSelfTest.v` skeleton suite [done — 22b6da7]

**Code:**
- New file `src/Arch/CtlStarTac.v`: rocqdoc header (mirror `CtlTac.v`'s — the
  tactics, the design decisions D2/D3/D7 analogues, the honest limits, the
  Rocq 9.3 pitfalls); `Require Import LamaGraph.Arch.CtlStar. Require Import
  LamaGraph.Arch.Ctl. Require Import Stdlib.micromega.Lia.` (the `Ctl` import
  brings `path` into scope unqualified for the recognition patterns);
  `Create HintDb ctlstar_db.` + `Hint Resolve <28 of the 29 laws> :
  ctlstar_db.`; `ctlstar_simpl`; the skeleton tactics (`ctlstar_a`,
  `ctlstar_e`, `ctlstar_g`, `ctlstar_pbalways`) + the `ctlstar_eexists`
  residual helper.
  - **Deviations (Rocq 9.3, verified):** (1) `G_now` is **excluded** from the
    DB — its conclusion is a bare variable application `ψ f k` with no rigid
    constant anchor, which Rocq 9.3 cannot register as a hint ("cannot be used
    as a hint"; a rigid conclusion like `pG ψ f k` registers fine; proof style
    is irrelevant). (2) `Nat.le_0_r` (the plan's reference) does not exist in
    Rocq 9.3 (it is `Nat.le_0_l`); it is not needed — `eauto` closes `0 <= 0`
    on its own via the core DB. (3) The path-formula operators (`pG`/`pF`/
    `pU`/`pX`/`pBAlways`/`pBEven`/`pBUntil`) do **not** carry `step` as a
    leading binder (their bodies don't use it — only `State`); only the path
    quantifiers `A`/`E` do (via `path`). (4) `ctlstar_simpl` also unfolds
    `Ltl.Until`/`Ltl.BUntil` (which `pU`/`pBUntil` delegate to) — `cbn` does
    not delta-reduce them when applied to lambdas.
- New file `src/Arch/CtlStarTacSelfTest.v`: rocqdoc header (mirror
  `CtlTacSelfTest.v`); a `Section` with a **synthetic transition system** (a
  generic `State` type + a `step` relation + a state `s` + predicates `P`/`Q`);
  the **skeleton self-tests** — each closed by the corresponding skeleton
  tactic(s) + the one residual the skeleton leaves.

**Tests:** `dune build` green with `CtlStarTac.v` + `CtlStarTacSelfTest.v` (the
skeleton self-tests pass).

**Docs:** rocqdoc headers + per-tactic/per-test comments (recognition form,
skeleton, residual — mirror `CtlTac.v`/`CtlTacSelfTest.v`).

**Spec:**
- The synthetic transition system: a generic `Variable (State : Type) (step :
  State -> State -> Prop) (s : State)` + predicates `P Q : State -> Prop` (like
  `CtlTacSelfTest`) so the tests pin the tactic contracts without a specific
  system.
- **Path-quantifier tests:** `t_ctlstar_a : A (fun f k => f k = f k) s`
  (trivial path formula; `ctlstar_a` → `intros f Hpath` → `reflexivity`);
  `t_ctlstar_e (H : exists f, path s f /\ P (f 0)) : E (fun f k => P (f k)) s`
  (`ctlstar_e` → `exact H`).
- **Combined path-formula tests** (exercise the full two-level pipeline):
  `t_ctlstar_ag : A (pG (fun f k => f k = f k)) s` (`ctlstar_a` + `ctlstar_g` →
  `reflexivity`); `t_ctlstar_af : A (pF (fun f k => True)) s` (`ctlstar_a` +
  `ctlstar_eexists` → `trivial`); `t_ctlstar_au : A (pU (fun f k => True) (fun
  f k => True)) s` (`ctlstar_a` + `ctlstar_eexists` → `trivial`);
  `t_ctlstar_ax : A (pX (fun f k => f k = f k)) s` (`ctlstar_a` + `ctlstar_simpl`
  → `reflexivity`); `t_ctlstar_apbalways : A (pBAlways 0 (fun f k => f k = f k))
  s` (`ctlstar_a` + `ctlstar_pbalways` → `reflexivity`); `t_ctlstar_apeven : A
  (pBEven 0 (fun f k => True)) s` (`ctlstar_a` + `ctlstar_eexists` →
  `trivial`); `t_ctlstar_apbuntil : A (pBUntil 0 (fun f k => True) (fun f k =>
  True)) s` (`ctlstar_a` + `ctlstar_eexists` → `trivial`).
- Self-test goals use the **operator form** (not pre-unfolded) so they exercise
  the full `ctlstar_simpl` pipeline.
- The path formulas in the universal-operator tests are **trivial** (`fun f k
  => f k = f k`, `fun f k => True`) so the residuals are trivial — these pin the
  skeleton contracts.
- Negative behavior (a tactic fails on a non-matching shape) is verified
  interactively during development, not committed.

### S2: `ctlstar_auto` cascade + `CtlStarTacSelfTest.v` cascade suite [done — 262b2d1]

**Code:**
- `src/Arch/CtlStarTac.v`: add the `ctlstar_auto` cascade driver (the structure
  in Design §Automation) + the `ctlstar_eexists` helper.
- `src/Arch/CtlStarTacSelfTest.v`: add the **cascade suite** (`t_auto_a`,
  `t_auto_ag`, `t_auto_af`, `t_auto_au`, `t_auto_ax`, `t_auto_apbalways`,
  `t_auto_apeven`, `t_auto_apbuntil`, + a law-consequence goal + an edge case)
  — each closed by `ctlstar_auto` **alone**.

**Tests:** `dune build` green; **the `ctlstar_auto` cascade closes the entire
self-test suite** (the "full cascade required" acceptance criterion).

**Docs:** rocqdoc comment on `ctlstar_auto` (the cascade structure, the
ordering rationale, the termination argument — mirror `ctl_auto`'s comment).

**Spec:**
- The cascade **must** close the cascade suite with no `Admitted`. If a
  self-test goal is not closable by the cascade as designed, **revise the
  self-test goal** (make the residual a law consequence / trivial) rather than
  weakening the cascade — the suite pins the cascade's contract.
- The law-consequence goal exercises the `ctlstar_db` hints. **Deviation:** the
  plan's example `t_auto_ag_impl_af (H : A (pG (lift P)) s) : A (pF (lift P)) s`
  is **not closable** by the cascade (verified) — its residual `P (f 0)` needs
  `G_now` to be derived from `H : A (pG (lift P)) s`, but `G_now` is excluded
  from the DB (S1 finding). Revised to `t_auto_now_f (f) (H : P (f 0)) : pF
  (lift P) f 0`, which the cascade's `eauto with ctlstar_db` branch closes by
  applying the `now_F` hint (in the DB).
- Termination: every cascade branch closes the goal, strictly reduces the
  temporal structure (intros / unfold), or fails — no no-op branch.
- If the cascade proves intractable on a goal shape after genuine iteration (≥
  2 distinct approach families fail), escalate to a `proof-strategy` analysis
  before changing the cascade design; record the outcome in the module header's
  honest-limits section.
- **Deviation:** `ctlstar_simpl` also unfolds `Ltl.Next` (which `pX` delegates
  to) — without it the `pX` residual stays in the `Ltl.Next …` form and the
  cascade can't close `t_auto_ax`.

### S3: docs + full quality gate [done — gate PASS: dune build + rocqchk + dune build @doc all green; no code changes needed; CtlStar.* left unlisted in docs/design.md for consistency with Ltl.v/Ctl.v]

**Code:** none (polish only — fix any rocqdoc gaps surfaced by the doc build).

**Tests:** The full quality gate (per the `quality-gates` skill):
- `dune build` green (zero `Admitted`/`Admit`/`Abort`).
- `rocqchk` passes.
- `dune build @doc` renders (the `build-docs` skill).

**Docs:** Verify the rocqdoc-rendered `CtlStar.v` / `CtlStarTac.v` /
`CtlStarTacSelfTest.v` are self-contained and human-readable (module headers
stand without external explanation — the `documentation` skill). Update
`docs/design.md` module layout if the target layout should list the new Arch
temporal modules (check whether `Ltl.v`/`Ctl.v` are listed; if not, leave
`CtlStar.*` unlisted for consistency — the layout is "a target, not a mandate").

**Spec:**
- Run the gate on the integrated state; iterate to green.
- Confirm no new warnings introduced by the new files (the build log should not
  gain warnings from `CtlStar.v`/`CtlStarTac.v`/`CtlStarTacSelfTest.v`).

## Risks

- **`ctlstar_auto` tractability (the main risk).** CTL* residuals are two-level
  (path quantifier + path-formula operator), richer than CTL's single-level
  residuals. Mitigation: S1 ships the skeletons regardless; S2 iterates the
  cascade until it closes the suite, with the self-test goals designed to have
  law-consequence / trivial residuals; escalate to `proof-strategy` on
  systematic struggle.
- **Excluded-law confusion.** The invalid-without-totality laws (`A (pX (lift φ))
  s -> AX …`, etc.) are tempting to add but are **false** in the concrete
  setting. They are explicitly excluded and recorded; a subagent must not "fix"
  a failing proof by adding one.
- **Operator arity in `ctlstar_simpl`.** The section-dependent operators carry
  `State`/`step` as leading binders, so the `context [Op _ …]` patterns need the
  right underscore count. Mitigation: ground the exact arities via rocq-mcp
  (`Check` each operator) before writing `ctlstar_simpl`.
