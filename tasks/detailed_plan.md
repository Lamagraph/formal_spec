# Detailed Plan — Task #79: LTL proof-automation layer

## Context

Task #79 introduces the proof-automation mechanics that make the concrete LTL
layer (#77) pay for itself in proof effort, not just statement readability.
The model is total, deterministic, discrete-time (`step : t -> t` over a
`nat` timeline), so LTL goals have a fixed *shape* that is pure bookkeeping,
separable from the *content*:

1. **Skeleton automation (the big win).** A skeleton tactic recognizes a
   temporal goal shape, emits the mechanical skeleton (induction / intros /
   case split), and leaves **first-order residuals** (no temporal operators)
   that the existing machinery discharges.
2. **Equational automation.** `ltl_simpl` normalizes goals via the `Ltl` law
   set (the core step is `cbn` — unfolding the operators to their core forms).
3. **Residual delegation + hint database.** `ltl_db` (created in `LtlTac.v`,
   seeded with the `Ltl` laws; consumers register their own lemmas) feeds a
   residual cascade (`assumption` → `lia` → `eauto using ltl_db`).
4. **`ltl_auto` driver.** One entry point: normalize → skeleton rules →
   residual cascade.

**Honest limits (out of scope):** not a decision procedure / model checker
(bounded model checking via extraction is a future task); not a substitute
for the content (the `BEven` witness — which cycle, why the bound holds — is
the rank/progress engineering, untouched); weakest for unbounded liveness
(`Eventually`), which needs well-foundedness/rank, not a local rule.

**Ordering decision (user, recorded per P2):** this task develops **before**
the migration task (#80). The automation is self-validating without the
migration: `LtlCu.v` already carries three real LTL goals with real proofs;
each skeleton tactic is validated by rewriting one of those proofs to use it.
The migration (#80) is where the automation scales to the ~45 migrated goals.

**Branch:** `feature/79-ltl-automation`, cut from `feature/77-ltl-layer`
(merge chain: S6a → #77 → #79 → #80).

## Grounded signatures (live codebase, verified against the branch tip)

`Ltl.v` (272 lines) — operators (all over `Rtl.sig Prop` unless noted):

```
Definition trace (t : Type) : Type := Rtl.sig t.
Definition trace_of_step (t : Type) (step : t -> t) (s : t) : trace t := fun k => iter step k s.
Definition Next (φ : Rtl.sig Prop) : Rtl.sig Prop := fun k => φ (S k).
Definition Always (φ : Rtl.sig Prop) : Prop := forall k, φ k.
Definition Eventually (φ : Rtl.sig Prop) : Prop := exists k, φ k.
Definition BAlways (n : nat) (φ : Rtl.sig Prop) : Prop := forall k, k <= n -> φ k.
Definition BEven (n : nat) (φ : Rtl.sig Prop) : Prop := exists k, k <= n /\ φ k.
Definition Until (φ ψ : Rtl.sig Prop) : Rtl.sig Prop :=
  fun k => exists j, k <= j /\ ψ j /\ forall i, k <= i < j -> φ i.
Definition BUntil (n : nat) (φ ψ : Rtl.sig Prop) : Rtl.sig Prop :=
  fun k => exists j, k <= j <= k + n /\ ψ j /\ forall i, k <= i < j -> φ i.
Definition LeadsTo (n : nat) (φ ψ : Rtl.sig Prop) : Prop :=
  forall k, φ k -> exists j, k <= j <= k + n /\ ψ j.
```

Existing laws (15 — **extend, do not redefine**): `BEven_0`,
`BEven_S_split`, `BAlways_BEven_duality`, `Always_BAlways`, `BAlways_Always`,
`BAlways_conj`, `BAlways_S`, `BAlways_weaken`, `BEven_monotone`,
`LeadsTo_trans`, `Next_Always`, `Always_Next`, `Until_now`, `Until_step`,
`LeadsTo_refl`.

`LtlCu.v` (functor `MakeLtlCu` over the same part Sigs as `MakeComputeUnit`;
`CU := MakeComputeUnit …`; `tr s := trace_of_step CU.t CU.Inf.step s`;
`phase s := CU.Inf.Ctrl.cu_ctl s`):

```
Lemma tr_S (s : CU.t) (k : nat) : tr s (S k) = CU.Inf.step (tr s k).
  (* proved by cbn + CU.Inf.iter_comm *)

Lemma ltl_inv_preservation (s : CU.t) (N0 : Net reducer_cfg.A) :
  CU.rep_inv s N0 ->
  Always (fun k => exists (N : Net reducer_cfg.A), CU.rep_inv (tr s k) N).
  (* current proof: 12 lines — intro k; induction k; base exists N0;
     step destruct IH + pose proof (CU.Inf.inv_preservation …) + rewrite (tr_S s k) *)

Lemma ltl_unit_progress (s : CU.t) :
  CU.well_configured s -> CU.has_reducible_pair s ->
  BEven (CU.global_cycle_bound s) (fun k => CU.completed_reduction s (tr s k)).
  (* current proof: cbn. exact (CU.unit_progress s Hwc Hred). — definitional delegation *)

Lemma ltl_alloc12_range (s : CU.t) (n : nat) :
  phase (tr s 0) = CtlAlloc1 ->
  BAlways n (fun k => phase (tr s k) <> CtlReduce) ->
  BAlways n (fun k => phase (tr s k) = CtlAlloc1 \/ phase (tr s k) = CtlAlloc2).
  (* current proof: intros Hstart Hnoreduce k Hk. exact (CU.ctl_alloc12_range …). — definitional delegation *)
```

The delegated-to lemmas (the hint-DB candidates for S4):

```
CU.unit_progress (s : t) :
  well_configured s -> has_reducible_pair s ->
  exists n, n <= global_cycle_bound s /\ completed_reduction s (iter Inf.step n s).

CU.Inf.inv_preservation (s : t) (N : Net reducer_cfg.A) :
  rep_inv s N -> exists (N' : Net reducer_cfg.A), rep_inv (step s) N'.

CU.ctl_alloc12_range (s : t) (n : nat) :
  Inf.Ctrl.cu_ctl s = CtlAlloc1 ->
  (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlReduce) ->
  forall k, k <= n ->
    Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc1 \/
    Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc2.
```

Supporting facts:

```
Util.iter {A : Type} (f : A -> A) (n : nat) (a : A) : A :=
  match n with | O => a | S n' => iter f n' (f a) end.
  (* PREPEND form: iter f (S k) s = iter f k (f s) — NOT f (iter f k s).
     Hence tr s (S k) = iter step k (step s), and the equality with
     step (tr s k) is iter_comm, not definitional. *)

Tactics.iter_comm {A : Type} (g : A -> A) (k : nat) (a : A) :
  iter g k (g a) = g (iter g k a).
```

## Design decisions (recorded before implementation, P2)

- **D1 — Module placement.** New `src/Arch/LtlTac.v` (tactics only — no new
  hard proofs; the laws it searches over are already proved in `Ltl.v`).
  Sits directly on `Ltl.v`; consumers `Require Import` it. No dune change
  needed (the `src/Arch/dune` theory auto-discovers `.v` files).
- **D2 — Skeleton/residual separation.** Each skeleton tactic recognizes a
  temporal goal shape (post-`cbn`), emits the mechanical skeleton, and leaves
  first-order residuals. A tactic that does not recognize the shape **fails
  with a message** — it never silently does nothing.
- **D3 — Hint-DB contract (syntax corrected after S1 structure phase).**
  `Create HintDb ltl_db.` in `LtlTac.v` (**one word** — `Create Hint Database`
  is a syntax error in Rocq 9.3), seeded with the `Ltl` laws. Consumers
  register their own lemmas (S4: `LtlCu.v` registers `CU.unit_progress`,
  `CU.ctl_alloc12_range`, `CU.Inf.inv_preservation`, `tr_S`). `ltl_auto`'s
  cascade uses **`eauto with ltl_db`** (`with` takes databases; `using` takes
  terms — `eauto using ltl_db` fails with "variable not found"). Layering is
  respected: `LtlTac` knows nothing about the compute unit.
- **D4 — Cascade order (VERDICT: the equality-rewrite hypothesis is FALSE).**
  `repeat first [ assumption | lia | ltl_always_try | ltl_balways_try |
  ltl_leadsto_try | ltl_buntil_try | (ltl_simpl; eauto with ltl_db) |
  (eauto with ltl_db) ]`. **Verdict (verified by `dune build`, the
  deterministic gate — a scratch probe where `eauto with d4db` fails to close
  a trace-step goal that an explicit `rewrite (d4_tr_S k)` closes):**
  `eauto with <db>` does **NOT** rewrite non-equality goals using `Resolve`
  equality hints (it applies them only when the goal *is* the equality). So
  the trace-step case (goal 1's induction step) is **NOT** closed by the
  `eauto` branches — it needs the explicit step-law rewrite (D6). (One
  analyst reported D4=TRUE via rocq-mcp; that was a non-determinism artifact
  — both that analyst and the one who reported FALSE flagged the same
  rocq-mcp `eauto` flakiness and drew opposite conclusions. `dune build` is
  authoritative.) The `ltl_simpl`-first branch (not bare `cbn`) is for the
  definitional-delegation case (goals 2/3 in S4): the operators must be
  `unfold`ed before `eauto` can unify with the registered lemma.
- **D5 — Self-tests.** New `src/Arch/LtlTacSelfTest.v` (P5: one self-test
  module per tactics module, the `TacticsSelfTest.v` pattern). Negative
  behavior (a tactic fails on a non-matching shape) is verified
  interactively during development, not committed as a test (Coq has no
  "assert this tactic fails" idiom).
- **D6 — Step-residual closing (DECIDED in S1: D4 is false, so this is
  mandatory, not a fallback).** `ltl_always` stays **argument-free** (pure
  skeleton/residual — D2/D3 purity). The step residual (`?body[S k/k]` with
  `IH : ?body[k/k]` as a *hypothesis*) is closed by the **caller** via an
  explicit rewrite: the self-test uses `unfold tr; cbn. rewrite (iter_comm
  step k s).`, and S4's `ltl_inv_preservation` uses `rewrite (tr_S s k).`.
  The two original D6 options are both rejected: an optional Ltac step-law
  argument is awkward (Ltac has no native optional args — it would need two
  entry points or a dummy), and pre-applying the trace-step rewrite inside
  the tactic makes it trace-aware (violates D3 — the tactic must know
  nothing about traces). S3's `ltl_auto` driver may take the step law as an
  explicit argument at the *driver* level (the driver is where the user names
  the transition system) — to be settled in S3.
- **D7 — Notation (revised after S0 structure phase).** Dedicated
  `ltl_scope` in `Ltl.v`. The notations do not involve `sig`, so they are
  robust to consumers' import closures (the `Rtl.sig` shadowing lesson from
  #77 applies to the *operators*, which stay qualified). **Structural parse
  hazard (verified by two analysts under Rocq 9.3):** a notation with two
  adjacent term binders and no symbol between them (`□≤ n φ`, `φ U≤ n ψ`,
  `φ →≤ n ψ`) is unparseable — the first binder greedily absorbs the second
  as an application; level/format tweaks do not fix it. And a bare `U` is an
  identifier (zero symbols), so `φ U ψ` cannot be a notation without the
  single-quote escape `'U'`. **Adopted set (all verified parseable):**
  `□ φ`, `◇ φ`, `◯ φ` (prefix, level 80); `φ 'U' ψ` (infix, level 90, right);
  `n □≤ φ`, `n ◇≤ φ` (**bound-first**, level 80 — the bound on the far side
  of the operator removes the term-term adjacency). **Descoped:** the `U≤` /
  `→≤` glyph notations (their only parseable forms need a comma separator,
  `φ 'U≤' n , ψ` — parse-fragile and clunky; the named forms `BUntil n φ ψ` /
  `LeadsTo n φ ψ` are the spec surface). Rocq 9.3 syntax: `Declare Scope
  ltl_scope.` (`Create Scope` is gone) + `Delimit Scope ltl_scope with
  ltls.` (`with` keyword required).
- **D8 — `docs/design.md` untouched.** Its target-layout tree is
  intentionally coarse (it predates most of the current `Arch/` tree); #77
  set the precedent of carrying the LTL layering in the module headers. The
  `LtlTac.v` header states its place in the layout.

## Subtasks

### S0: `Ltl.v` — notation layer + law completion [done] (16a476d)

**Code:** `src/Arch/Ltl.v` — add `ltl_scope` + the 6 notations (D7 revised
set); add 4 laws (`BUntil_0`, `BUntil_S`, `Always_conj`, `BEven_at`).
**Tests:** the 4 new law proofs check under `dune build` (a checked proof is
the verification). Notation smoke-tests land in S1's self-test module (S0
compiles standalone with the notations unused — but each notation is
`Check`-smoke-tested interactively during development, since an unused
dead notation never fails to compile).
**Docs:** rocqdoc comment on each new law (statement + role in the
automation); a rocqdoc block introducing the notation scope (including the
parse-hazard rationale for the descope, per D7); module-header update
(mention the scope + the completed law set).

**Spec:**
- Notations (dedicated scope `ltl_scope`, delimiter `ltls`; D7 revised set —
  all verified parseable under Rocq 9.3):
  - `Notation "□ φ" := (Always φ) (at level 80, format "□ φ") : ltl_scope.`
  - `Notation "◇ φ" := (Eventually φ) (at level 80, format "◇ φ") : ltl_scope.`
  - `Notation "◯ φ" := (Next φ) (at level 80, format "◯ φ") : ltl_scope.`
  - `Notation "φ 'U' ψ" := (Until φ ψ) (at level 90, right associativity, format "φ U ψ") : ltl_scope.`
  - `Notation "n □≤ φ" := (BAlways n φ) (at level 80, format "n □≤ φ") : ltl_scope.`
  - `Notation "n ◇≤ φ" := (BEven n φ) (at level 80, format "n ◇≤ φ") : ltl_scope.`
  Scope plumbing: `Declare Scope ltl_scope.` + `Delimit Scope ltl_scope
  with ltls.` (Rocq 9.3 syntax).
- Laws (all constructive, over `Rtl.sig Prop`):
  - `Lemma BUntil_0 (φ ψ : Rtl.sig Prop) (k : nat) :
      BUntil 0 φ ψ k <-> ψ k.`
    The until base case (added per the structure phase — makes the BUntil
    law set uniform, base + step, like `BEven`'s `BEven_0` +
    `BEven_S_split`; simplifies S2's `ltl_buntil` `n = 0` branch and S3's
    bound-0 edge case).
  - `Lemma BUntil_S (n : nat) (φ ψ : Rtl.sig Prop) (k : nat) :
      BUntil (S n) φ ψ k <-> ψ k \/ (φ k /\ BUntil n φ ψ (S k)).`
    The until-decomposition — the skeleton law for `ltl_buntil`.
  - `Lemma Always_conj (φ ψ : Rtl.sig Prop) :
      Always (fun k => φ k /\ ψ k) <-> Always φ /\ Always ψ.`
  - `Lemma BEven_at (n : nat) (φ : Rtl.sig Prop) : φ n -> BEven n φ.`
- **Reuse:** the existing 15 laws (listed above) — extend, do not redefine.

#### Proof Plan

(Synthesized from the 4-analyst structure phase,
`tasks/proof_notes/79/S0/analysis-{1..4}.md` — ephemeral, not committed.)

- **Final statements:** the four laws above, unchanged (statement audit: all
  correct — hand + boolean-encoded computational grid over `n ∈ [0,4)`,
  `k ∈ [0,5)`, 9 predicate combos; no counterexample).
- **Lemma decomposition:** four independent leaves; no helper lemmas; no new
  imports (`PeanoNat` + `Lia` already imported).
- **Dependency graph:** empty — each law depends only on the operator
  definitions + `lia`. No use of any existing law.
- **Independent groups:** all four independent. **Single worker (the parent
  directly)** — all four analysts' cost recommendation (fresh worktree + full
  `dune build` per worker vs ~50 lines of already-verified proof).
- **Per-lemma strategy + proof aids** (all verified live in rocq-mcp by the
  analysts; file idiom: `split`/`intros`/`exists … lia`/`assert … lia` +
  `destruct`; no `cbn`/`unfold` in this file):
  - `BUntil_S` — no induction; witness destruct + `lia` case splits.
    Forward: `intros [j [[Hkj Hjn] [Hψj Hφu]]].` (the double-nested
    destruct pattern — `k <= j <= k + S n` is itself a conjunction; model:
    `LeadsTo_trans` L220). `assert (Hcase : j = k \/ S k <= j). { lia. }`
    (from `Hkj`; the idiom at L126/L259 — no `Nat.leb` needed). `destruct
    Hcase`: (i) `j = k`: `left. subst j. exact Hψj.`; (ii) `S k <= j`:
    `right. split.` — `φ k` by `apply Hφu. lia.` (`k <= k < j`); then
    `exists j.` (**the same witness `j`, NOT `j - 1`** — `j - 1` fails the
    lower bound `S k <= j - 1` at `j = S k`; `j` works because
    `k + S n = S k + n`) with `S k <= j` by the case hypothesis, `j <= S k +
    n` by `lia` (from `Hjn`), `exact Hψj`, and the range by `intros i
    [HSki Hij]. apply Hφu. lia.` (`S k <= i -> k <= i`). Backward: `intros
    H. destruct H as [Hψk|[Hφk Hus]].` (i) `Hψk`: `exists k. split. lia.
    split. exact Hψk. intros i Hi. lia.` (vacuous `k <= i < k`); (ii)
    `[Hφk Hus]`: `destruct Hus as [j [[Hskj Hjn] [Hψj Hφu]]]. exists j.
    split.` — `k <= j` by `lia` (from `Hskj`), `j <= k + S n` by `lia` (from
    `Hjn`), `exact Hψj`, and the range by the `Until_step` idiom (L256–262):
    `intros i [Hki Hij]. assert (Hcase : i = k \/ S k <= i). { lia. }
    destruct Hcase as [Hik|HSki]. - subst i. exact Hφk. - exact (Hφu i
    (conj HSki Hij)).`
  - `BUntil_0` — `split.` Forward: `intros [j [[Hkj Hjn] [Hψj _]]].
    assert (j = k). { lia. } subst j. exact Hψj.` Backward: `intro H.
    exists k. split. lia. split. exact H. intros i Hi. lia.`
  - `Always_conj` — direct mirror of `BAlways_conj` (L163) minus the bound:
    `split. - intros H. split. + intros k. exact (proj1 (H k)). + intros k.
    exact (proj2 (H k)). - intros [Hφ Hψ] k. split. exact (Hφ k). exact
    (Hψ k).`
  - `BEven_at` — generalization of `BEven_0` (L114): `intro H. exists n.
    split. lia. exact H.`
- **Pitfalls (do not rediscover):** (1) `BUntil` hypotheses destruct with
  the double-nested pattern `[j [[Hlo Hhi] [Hψ Hφr]]]` — a shallow pattern
  fails ("at most 2 introduction patterns"); (2) `lia` closes *atomic*
  goals — `split` to atoms first (model: `LeadsTo_trans` L223 `split. lia.
  lia.`); (3) the `lia`-produced dichotomy `j = k \/ S k <= j` is the file's
  established idiom (L126, L259).
- **Rejected alternatives (and why):** `j - 1` witness (fails at `j = S k` —
  negative probe verified); `Nat.leb` dichotomy (`lia` produces it directly);
  3 parallel workers (cost — one file, ~50 lines); `BUntil`-monotonicity,
  `LeadsTo`-to-`BUntil` bridge, `BAlways`-to-`Always` reverse (no concrete
  subtask needs them — **negative result recorded so S2/S3 do not
  re-litigate**); splitting `BUntil_S` into two direction lemmas (the file's
  idiom is monolithic `<->` proofs).

### S1: `LtlTac.v` — module skeleton + `ltl_db` + `ltl_simpl` + `ltl_always` + `ltl_balways` [done] (3c60ce1)

**Code:** new `src/Arch/LtlTac.v`; new `src/Arch/LtlTacSelfTest.v`.
**Tests:** self-tests `t_ltl_simpl`, `t_ltl_always`, `t_ltl_balways`
(synthetic trace setup below). The D4 hypothesis was **verified FALSE** via
`dune build` (see Proof Plan) — the self-test's step residual is closed by an
explicit `rewrite`, not by `eauto`.
**Docs:** `LtlTac.v` module header (single responsibility, place in the
layout per D8, the D2–D6 design decisions, the Rocq-9.3 pitfalls as
implementation notes); rocqdoc on each tactic (recognition condition,
residuals produced, failure behavior).

**Spec (corrected after the S1 structure phase — see Proof Plan):**
- `Require Import LamaGraph.Arch.Ltl.` (qualified — import-closure
  robustness, #77 lesson). Plain `Ltac` (Ltac1) — the `Tactics.v`
  `Tactic Notation` + `ltac2:(…)` bridge is **not** needed (the S1 tactics
  take no arguments and use only `match goal` / `intro` / `induction` /
  `unfold` / `cbn` / `fail`).
- `Create HintDb ltl_db.` (**one word** — `Create Hint Database` is a syntax
  error in Rocq 9.3) + seed with all 19 laws (the existing 15 + S0's 4):
  `Hint Resolve BEven_0 BEven_S_split BAlways_BEven_duality Always_BAlways
  BAlways_Always BAlways_conj BAlways_S BAlways_weaken BEven_monotone
  LeadsTo_trans Next_Always Always_Next Until_now Until_step LeadsTo_refl
  BUntil_0 BUntil_S Always_conj BEven_at : ltl_db.`
- `ltl_simpl` — normalize the goal: **`unfold` the LTL operators** (NOT bare
  `cbn` — `cbn` does not delta-unfold constants applied to lambdas in Rocq
  9.3), then `cbn` to clean up beta-redexes. Body:
  `repeat match goal with | |- context [Always _] => unfold Always |
  |- context [BAlways _] => unfold BAlways | |- context [BEven _] => unfold
  BEven | |- context [BUntil _] => unfold BUntil | |- context [LeadsTo _] =>
  unfold LeadsTo | |- context [Next _] => unfold Next | |- context
  [Eventually _] => unfold Eventually | |- context [Until _] => unfold Until
  end; cbn.` (the `context [Op _]` form handles nested operators; the
  `repeat` terminates because each `unfold` removes all conclusion
  occurrences of that operator; multi-constant `unfold` is a syntax error in
  Rocq 9.3, hence the `repeat match`). Contract: after `ltl_simpl`, the
  goal's temporal structure is visible to the skeleton recognizers.
- `ltl_always` — recognition (post-`ltl_simpl`): `|- forall k, ?body` (ANY
  body — the `?φ k` application-pattern is too restrictive: it misses `P (tr
  k)`, `exists`, `/\`, `\/` bodies, i.e. both real S4 targets), with a
  leading `|- forall k, k <= ?n -> _` guard that **fails with a distinct
  message** routing to `ltl_balways` (the guard is ordered first; `fail 1`
  in a `match goal with` branch fires — it does not fall through). Body:
  `ltl_simpl; match goal with | |- forall k, k <= ?n -> _ => fail 1
  "ltl_always: goal is BAlways-shaped (k <= n -> _), use ltl_balways" | |-
  forall k, ?body => intro k; induction k as [| k IH] | _ => fail 1
  "ltl_always: goal is not of the form 'forall k, _'" end.` Residuals: base
  `?body[0/k]`, step `?body[S k/k]` with `IH : ?body[k/k]` as a *hypothesis*
  (not a premise). Fails with a message on a non-matching shape (D2).
- `ltl_balways` — recognition (post-`ltl_simpl`): `|- forall k, k <= ?n ->
  ?body` (ANY body after the implication). Body: `ltl_simpl; match goal with
  | |- forall k, k <= ?n -> ?body => intros k Hk; cbn | _ => fail 1
  "ltl_balways: goal is not of the form 'forall k, k <= n -> _'" end.`
  Residual: `?body` with `Hk : k <= n`. Fails with a message on a
  non-matching shape (D2).
- Self-test setup (`LtlTacSelfTest.v`):
  ```
  Section LtlTacSelfTest.
    Variable (t : Type) (step : t -> t) (s : t).
    Definition tr (k : nat) : t := iter step k s.
    Variable (P : t -> Prop).
    Hypothesis H0 : P s.
    Hypothesis Hpres : forall x, P x -> P (step x).
  ```
  (imports: `LamaGraph.Arch.LtlTac`, `LamaGraph.Arch.Util` for `iter`,
  `LamaGraph.Arch.Tactics` for `iter_comm`. Layering-correct for a test
  module — it may import more than the module under test.) The statements
  use the **LTL-operator form** (not the pre-unfolded `forall` form) so the
  self-tests exercise the full `ltl_simpl` unfolding pipeline, matching the
  real S4 targets:
  - `t_ltl_simpl : Always (fun k => k = k)` — proof: `ltl_simpl. intros k.
    reflexivity.`
  - `t_ltl_always : Always (fun k => P (tr k))` — proof: `ltl_always.` then
    base `exact H0` (`tr 0` is definitionally `s`); step `unfold tr; cbn.
    rewrite (iter_comm step k s). exact (Hpres (tr k) IH).` (**no** `intros
    x H` — the IH is a hypothesis, not a premise; **`iter_comm step k s`**,
    not `iter_comm _ step k s` — the `_` fills the implicit `{A}` and shifts
    the args; `unfold tr; cbn` is required first because `rewrite` does not
    match modulo conversion — it must expose `iter step k (step s)`).
  - `t_ltl_balways : BAlways 3 (fun k => P (tr k) -> P (tr k))` — proof:
    `ltl_balways. intros. assumption.`
- **Reuse:** the `TacticsSelfTest.v` separate-module pattern (from #68/#78);
  `iter_comm` from `Tactics.v`. (The `Tactics.v` `Tactic Notation` bridge is
  NOT reused — plain `Ltac` suffices for argument-less tactics.)

#### Proof Plan

(Synthesized from the 4-analyst structure phase,
`tasks/proof_notes/79/S1/analysis-{1..4}.md` — ephemeral, not committed —
plus the parent's own decisive probes: a `dune build` D4 verdict, a clean
`fail`-fallthrough probe, and a `cbn`/`unfold` probe.)

- **Verdicts (load-bearing, all verified):**
  - **D4 is FALSE** — verified by `dune build` (the deterministic gate): a
    scratch probe where `eauto with d4db` fails to close a trace-step goal
    (`P (d4_tr (S k))` from `H : P (d4_tr k)` + `inv : forall x, P x -> P (S
    x)`, with `d4_tr_S : d4_tr (S k) = S (d4_tr k)` registered) that an
    explicit `rewrite (d4_tr_S k). exact (inv (d4_tr k) H).` closes. So
    `eauto with <db>` does NOT rewrite non-equality goals via `Resolve`
    equality hints (it applies them only when the goal *is* the equality).
    **D6 is mandatory.** (One analyst reported D4=TRUE via rocq-mcp; that was
    a non-determinism artifact — both that analyst and the one who reported
    FALSE flagged the same rocq-mcp `eauto` flakiness and drew opposite
    conclusions. `dune build` is authoritative.)
  - **`fail 1` in a `match goal with` branch FIRES** (does not fall through
    to the next branch) — verified by a clean single-tactic probe (BAlways
    goal → `Tactic failure: GUARD-FIRED`; Always goal → generic branch). So
    the simple guard form (no `tryif` wrapper) is correct. (Refutes the
    structure analyst's fall-through claim.)
  - **`cbn` does NOT delta-unfold constants applied to lambdas** (Rocq 9.3)
    — verified by parent probe: `unfold Always` / `red` work; `cbn` /
    `simpl` / `cbn delta [Always]` do not (a fresh local constant with the
    same shape behaves identically). So `ltl_simpl` is `unfold`-based.
    (Resolves the contract-audit vs design-gaps contradiction: the former's
    `Compute` probes measured full normalization, not the `cbn` tactic.)
- **Syntax corrections (4/4 analysts agree, all verified):** `Create HintDb`
  (one word); `eauto with ltl_db` (not `using`); `iter_comm step k s` (not
  `iter_comm _ step k s`).
- **Final tactic definitions:** as in the corrected Spec above (all verified
  end-to-end by the infrastructure analyst; the `ltl_always` guard form
  re-verified by the parent's clean probe).
- **D6 design decision (parent):** `ltl_always` stays argument-free (pure
  skeleton/residual — D2/D3 purity); the step residual is closed by the
  caller via explicit rewrite. See D6.
- **Self-test proofs:** as in the corrected Spec above (all verified to close
  — "No goals remaining" — by the infrastructure analyst; the LTL-operator
  statement forms chosen by the parent to exercise the full `ltl_simpl`
  pipeline).
- **Pitfalls (do not rediscover):**
  1. `eauto` does NOT close `exists` goals by context-witness search (only
     explicit `eexists w`) — S2's `ltl_beven` witness attempt and S3's
     cascade must handle `exists` explicitly.
  2. `eauto` does NOT rewrite via `Resolve` equality hints (D4 false) — the
     step residual needs an explicit rewrite.
  3. `rewrite` does NOT match modulo conversion — `unfold tr; cbn` first to
     expose `iter step k (step s)`.
  4. rocq-mcp `eauto` non-determinism (hint DBs are global to the pyrocq
     process; re-`Create HintDb` across sessions collides; batched
     `rocq_check` intermittently corrupts state) — treat a single `eauto`
     non-close as suspect and re-run; `dune build` is authoritative. Use
     `rocq_step_multi` per tactic during S3 cascade development.
  5. New `.v` files are picked up by a **full** `dune build` (a targeted
     `dune build <file>.v` is a no-op — `.v` is not a target; target the
     `.vo` or do a full build).
- **Rejected alternatives (and why):** `ltl_simpl := cbn.` (the plan's
  original — `cbn` doesn't unfold the operators); the `?φ k` recognition
  pattern (too restrictive — misses both real S4 targets); the `tryif`
  wrapper for the BAlways guard (unnecessary — the `fail 1` fires);
  `ltl_always` with an optional step-law arg (awkward Ltac) or pre-applied
  trace-step rewrite (violates D3); the structure analyst's D4=TRUE
  (refuted by `dune build`).
- **Worker assignment:** single worker = the parent directly (all four
  analysts' cost recommendation — ~60 lines of already-verified tactics +
  ~30 lines of self-tests; a fresh worktree + full `dune build` per worker
  is not worth it).

### S2: `LtlTac.v` — `ltl_beven` + `ltl_buntil` + `ltl_leadsto` [done]

**Code:** extend `src/Arch/LtlTac.v`; extend `src/Arch/LtlTacSelfTest.v`.
**Tests:** self-tests `t_ltl_beven`, `t_ltl_buntil`, `t_ltl_leadsto`
(synthetic).
**Docs:** rocqdoc on each tactic (recognition, residuals, failure behavior).

**Spec (as planned — superseded by the Proof Plan below, which records the
Rocq 9.3 corrections discovered during S2's 4-analyst structure phase +
parent probes):**
- `ltl_beven` — recognition (post-`cbn`): `|- exists k, k <= ?n /\ ?φ k`.
  Ordered residual attempts: (1) `assumption`; (2) **monotonicity** — a
  context hypothesis `H` of the (cbn'd) form `exists k', k' <= n' /\ ?φ k'`
  with `n' <= n` provable by `lia` → `eapply BEven_monotone; [ lia | exact
  H ]`; (3) **witness** — a context hypothesis `H : ?φ w` → `eexists w;
  split; [ lia | exact H ]`. If none apply, leave the goal unchanged (the
  witness is content — the caller supplies it).
- `ltl_buntil` — recognition (post-`cbn`, at a specific `k`): `|- exists j,
  ?k <= j <= ?k + ?n /\ ?ψ j /\ forall i, ?k <= i < j -> ?φ i`. Skeleton
  via `BUntil_S` (for `n = S n'`) / `BUntil_0` (for `n = 0`).
- `ltl_leadsto` — recognition (post-`cbn`): `|- forall k, ?φ k -> exists j,
  ?k <= j <= ?k + ?n /\ ?ψ j`. Skeleton: `intros k Hφk. cbn.`

**Proof Plan (S2 — synthesized from 4 analysts + parent probes; all verified
in scratch rocq-mcp sessions, then confirmed by `dune build`):**

*Recognition form (D7 — new decision):* each tactic recognizes the form its
*skeleton* needs. `ltl_beven` / `ltl_buntil` recognize the **folded** operator
form (their skeletons apply the `Ltl` laws, stated on the folded form —
`BEven_monotone`, `BUntil_S`, `BUntil_0`); they do **not** call `ltl_simpl`
(it would unfold the operator and break the law-rewrite). `ltl_leadsto`
recognizes the **unfolded** form (post-`ltl_simpl`; its skeleton operates on
the `forall`/`exists` structure). The S4 target `ltl_unit_progress`'s goal is
the folded `BEven` form (variable bound `CU.global_cycle_bound s`), confirming
the folded-form recognition for `ltl_beven`.

*`ltl_beven` (final):* recognition `|- BEven ?n ?phi` (folded). Ordered
attempts (`first` backtracks on a failing attempt; `idtac` fallback leaves the
goal unchanged): (1) `assumption`; (2) **monotonicity** — a context hypothesis
`H : BEven ?nb ?phi` (same predicate `?phi`, smaller bound `?nb`) →
`refine (BEven_monotone _ _ _ _ H); lia` (hole-filled `refine` threads the
bound/predicate by unification; `lia` closes `?nb <= ?n`). **The witness
attempt is DROPPED** — Ltac does not beta-reduce in pattern matching, so
`H : ?phi ?w` only fires for *constant* predicates, not the lambda waveforms
(`fun k => P (tr k)`) that dominate the `Ltl` layer (verified: the witness
attempt fails on `BEven 5 (fun k => P (tr k))` from `H : P (tr 4)`). The
"leave unchanged" fallback delegates the witness to the caller.

*`ltl_buntil` (final):* recognition `|- BUntil _ _ _ _` (folded). The bound
case-split is done by **ordered hole-filled law-rewrites** (not a syntactic
`n`-split — the bound is embedded in `k + n` and `cbn` does not reduce
`k + 0`): `rewrite (BUntil_S _ _ _ _)` succeeds iff the bound is a successor
`S n'` (goal → `?ψ ?k \/ (?φ ?k /\ BUntil ?n' ?φ ?ψ (S ?k))`); if that fails,
`rewrite (BUntil_0 _ _ _)` succeeds iff the bound is `0` (goal → `?ψ ?k`).
The residual is a **disjunction goal** — the caller branches it with `left`
(immediate) / `right` (deferred). If the bound is not a concrete numeral
(variable), both rewrites fail and the `idtac` fallback leaves the goal
unchanged.

*`ltl_leadsto` (final):* recognition (post-`ltl_simpl`) `|- forall k, ?body1
-> exists j, k <= j <= k + ?n /\ ?body2` (ANY body — the `?φ k`
application-pattern is too restrictive: it misses `P (tr k)` bodies).
Skeleton: `intros k Hphi; cbn`. Residual: `exists j, k <= j <= k + n /\
?body2` with `Hphi : ?body1`.

*Rocq 9.3 Ltac mechanics (verified, recorded in the `LtlTac.v` header):*
(1) a hypothesis pattern in `match goal with` **requires** a conclusion
(`H : <type> |- _`); a context-only pattern is a syntax error. (2) A
pattern-bound metavariable is referenced in the action by its **bare** name
(`w`, not `?w` — `?w` introduces a *new* anonymous binder, failing with
"cannot be used in a binder"); the robust way to thread a bound/predicate into
a law is a **hole-filled** term (`refine (BEven_monotone _ _ _ _ H)` /
`rewrite (BUntil_S _ _ _ _)`), which Rocq fills by unification. (3) `match
goal with` **backtracks** on RHS failure (and over hypotheses) — a clause whose
pattern matches but whose RHS fails silently tries the next clause; hence the
`first [ … | idtac "…" ]` structure (the `idtac` makes the `first` always
succeed). (4) Ltac does **not** beta-reduce in pattern matching (the
witness-attempt limitation). (5) Ltac hypothesis matching is **not**
conversion-aware — a folded pattern (`H : BEven ?n ?φ`) does not match an
unfolded hypothesis (`exists k, k <= n /\ φ k`), and vice versa. (6) `cbn`
does not reduce `k + 0` (`plus` recurses on its first argument, `k`, a
variable).

*Self-tests (waveform predicates; a `Q : t -> Prop` variable is added to the
section):* `t_ltl_beven` — `BEven 5 (fun k => P (tr k))` from `H : BEven 3
(fun k => P (tr k))` (monotonicity, `3 <= 5` by `lia`);
`t_ltl_buntil_immediate` — `BUntil 2 (fun i => P (tr i)) (fun i => Q (tr i))
k` from `HQk : Q (tr k)` (`ltl_buntil. left. exact HQk.`);
`t_ltl_buntil_deferred` — same goal from `Hdef : P (tr k) /\ BUntil 1 … (S k)`
(`ltl_buntil. right. exact Hdef.`); `t_ltl_leadsto` — `LeadsTo 3 (fun k => P
(tr k)) (fun k => P (tr k))` (`ltl_leadsto. eexists k. split. - lia. - exact
Hphi.`). The `BUntil`/`LeadsTo` self-tests use **waveform** predicates
(`fun k => P (tr k)`, type `nat -> Prop` = `Rtl.sig Prop`), not raw `P`/`Q :
t -> Prop` (a type error — `BUntil`/`LeadsTo` expect `Rtl.sig Prop`).

### S3: `LtlTac.v` — the `ltl_auto` driver + synthetic suite [done] (0f17fc9)

**Code:** extend `src/Arch/LtlTac.v` (`ltl_auto`); extend
`src/Arch/LtlTacSelfTest.v` (the suite).
**Tests:** the synthetic suite — one goal per shape (`Always`, `BAlways`,
`BEven`, `BUntil`, `LeadsTo`) closed by `ltl_auto` + a residual discharge;
edge cases: bound 0, a goal already closed by `assumption`, a `BEven`
needing monotonicity.
**Docs:** rocqdoc on `ltl_auto` (contract: what it does, what it leaves,
the termination argument).

**Spec:**
- `ltl_auto := ltl_simpl; repeat first [ assumption | lia | ltl_always_try |
  ltl_balways_try | ltl_leadsto_try | ltl_buntil_try | (cbn; eauto using
  ltl_db) | (eauto using ltl_db) ].` Each `*_try` is a non-failing
  shape-guarded variant of the corresponding skeleton (`match goal with
  <shape> => <skeleton> | _ => fail`).
- Termination: each skeleton step strictly reduces the temporal structure
  (`Always`/`BAlways`/`LeadsTo` → first-order; `BUntil (S n)` → `BUntil n`
  or first-order); the `eauto`/`cbn` branches either close the goal or fail
  (no no-op branch, so `repeat` cannot spin).
- **Verify (hypotheses):** (a) `eauto using ltl_db` uses `Resolve` equality
  hints for rewriting (the D4 trace-step case); (b) `eauto` closes `exists`
  goals by scanning the context for witnesses. If (a) fails → apply the D6
  fallback and record it.

### S4: Validation on real goals — rewrite the three `LtlCu` laws [done] (094cc39)

**Code:** `src/Arch/LtlCu.v` — register the CU lemmas in `ltl_db`; rewrite
the three proofs to use the tactics.
**Tests:** `dune build` + `rocqchk` on `LtlCu`; measure the proof-line delta
(record it in the commit message).
**Docs:** `LtlCu.v` header update (the laws are now discharged via the
`LtlTac` layer — the delegation pattern is unchanged, the bookkeeping is
automated).

**Spec:**
- Registration (in `MakeLtlCu`, after `tr_S`):
  `Hint Resolve CU.unit_progress CU.ctl_alloc12_range CU.Inf.inv_preservation
  tr_S : ltl_db.`
- `ltl_inv_preservation` — target proof (if the D4 hypothesis holds,
  `ltl_auto` closes it outright; otherwise the explicit skeleton):
  ```
  Proof.
    intro Hrep.
    ltl_always.
    - exists N0. exact Hrep.
    - intros [N H].
      rewrite (tr_S s k).
      exact (CU.Inf.inv_preservation (tr s k) N H).
  Qed.
  ```
  (12 lines → 8: the induction + `destruct IH` + `pose proof` bookkeeping is
  gone.)
- `ltl_unit_progress` — target: `Proof. intros Hwc Hred. ltl_auto. Qed.`
  (cascade: `cbn` → the goal is definitionally `CU.unit_progress`'s
  conclusion → `eauto using ltl_db` applies it.)
- `ltl_alloc12_range` — target: `Proof. intros Hstart Hnoreduce. ltl_auto.
  Qed.` (cascade: `cbn` → `BAlways` skeleton → the residual is closed by
  `eauto` via `CU.ctl_alloc12_range`.)
- If `ltl_auto` fails on a real goal: keep the explicit skeleton form for
  that goal, record the failure in a `## Design Notes` section below, and do
  not block the task (the per-goal fallback is the design, D2/D6).

#### Proof Plan (S4) — synthesized from 4 analysts + parent probes

**The validation revealed an `eauto` unification limitation in `ltl_auto`.**
`eauto with ltl_db`'s unification does **not** reduce a top-level folded
temporal operator (e.g. `BEven`) or a reducible bound (e.g.
`global_cycle_bound s`, a definition) enough to apply a **premise-carrying**
hint whose conclusion is the *unfolded* form. Verified by parent probe:
`eauto with <db>` on a folded `BEven` goal FAILS to apply a premise-carrying
hint (even after `unfold BEven` / `ltl_simpl`, when the bound is a reducible
definition). So the spec's target (`intros Hwc Hred. ltl_auto. Qed.` for
`ltl_unit_progress`) fails as written.

**Decision: keep `ltl_auto` as-is (S3's deliverable, unchanged); use the
verified hybrid for the one goal the cascade cannot close.** A cascade fix
(unfold-before-`eauto`, "D11") was prototyped and verified to close a
*variable*-bound folded `BEven`, but **reverted**: it does not close the real
`ltl_unit_progress` (whose bound `global_cycle_bound s` is a reducible
definition that `ltl_simpl`'s `cbn` expands, breaking the unification), and it
is a change to S3's deliverable (outside S4's stated scope). The `eauto`
unification limitation is recorded in the Design Notes as a follow-up.

- **Import (`LtlCu.v`):** add `Require Import LtlTac.` at the top level (before
  the module) — a prerequisite the spec omits (without it, `ltl_auto`/`ltl_db`
  are out of scope).
- **Registration (`LtlCu.v`, in `MakeLtlCu` after `tr_S`):**
  `Hint Resolve CU.unit_progress CU.ctl_alloc12_range CU.Inf.inv_preservation
  tr_S : ltl_db.` (verified to compile; all names resolve; `tr_S` is inert for
  these goals per D4 but registered for a future refined `rep_inv`).
- **Proof rewrites (`LtlCu.v`):**
  - `ltl_inv_preservation`: `intro Hrep. ltl_auto. Qed.` — **no step bullet**
    (the degenerate `rep_inv` ignores its state argument, so the step residual
    `exists N, rep_inv (tr s (S k)) N` is convertible to `IH` and auto-closed;
    better than the spec's `+ one step bullet` target). **Verified green.**
  - `ltl_unit_progress`: `intros Hwc Hred. ltl_auto. exact (CU.unit_progress s
    Hwc Hred). Qed.` — the **hybrid**: `ltl_auto` runs the cascade (a no-op
    here, since the `eauto` branch cannot apply `CU.unit_progress` — the
    unification limitation), then the explicit `exact` closes the goal (the
    goal is convertible to `CU.unit_progress`'s conclusion). **Verified green.**
  - `ltl_alloc12_range`: `intros Hstart Hnoreduce. ltl_auto. Qed.` — `ltl_simpl`
    unfolds `BAlways`, `ltl_balways` fires, the first-order residual is closed
    by `eauto with ltl_db` via `CU.ctl_alloc12_range`. **Verified green**
    (confirms the code-reasoned prediction).
- **Docs:** `LtlCu.v` header (the laws are now discharged via `ltl_auto` + the
  registered CU lemmas).
- **Design Notes:** record the `eauto` unification limitation (why
  `ltl_unit_progress` needs the hybrid), the reverted D11 prototype, and the
  degenerate-`rep_inv` fragility (a refined `rep_inv` would break the
  `assumption` closure of `ltl_inv_preservation`'s step and require the
  explicit step bullet).
- **Rejected alternatives:** (D11) cascade fix (unfold-before-`eauto`) —
  reverted (insufficient for the reducible-bound case; out of S4 scope); (C)
  keep the existing `cbn. exact …` proof for `ltl_unit_progress` — the spec's
  fallback, but the hybrid is strictly better (it runs the cascade, so a future
  cascade fix would automatically close it).

### S5: Docs + full quality gate [done] (e16ccc5)

**Code:** none (doc fixes only if the gate finds any).
**Tests:** `dune build` + `rocqchk` (all modules) + `dune build @doc` — all
green (the `quality-gates` skill).
**Docs:** final pass on the `LtlTac.v` header (the design narrative:
skeleton/residual separation, the hint-DB contract, the cascade order, the
honest limits); documentation-completeness checklist (every new public item
has a contract comment; `dune build @doc` renders).

**Spec:**
- Run the quality gate; fix every failure until PASS.
- Record the total proof-line delta for the three `LtlCu` laws (the S4
  measurement) in the commit message.
- The commit carries a standalone `Closes #79`.

## Design Notes (discovered during implementation)

### S4 — the `eauto` unification limitation (why `ltl_unit_progress` needs the hybrid)

The S4 validation (real CU-law goals) revealed a limitation of `ltl_auto`'s
residual discharge (`eauto with ltl_db`):

- **Symptom:** `ltl_unit_progress`'s goal `BEven (global_cycle_bound s) (fun k
  => completed_reduction s (tr s k))` is **convertible** to
  `CU.unit_progress`'s conclusion `exists n, n <= global_cycle_bound s /\
  completed_reduction s (iter Inf.step n s)` (so `exact (CU.unit_progress s Hwc
  Hred)` closes it), but `eauto with ltl_db` does **not** apply
  `CU.unit_progress` to it.
- **Root cause:** `eauto`'s unification does not reduce a top-level folded
  temporal operator (`BEven`) or a reducible bound (`global_cycle_bound s`, a
  definition) enough to match the hint's conclusion. Verified by probe:
  `eauto with <db>` on a folded `BEven` goal fails to apply a premise-carrying
  hint; it only succeeds when the bound is a *variable* (not a reducible
  definition).
- **Prototype (reverted):** a cascade fix ("D11") — replacing the `eauto`
  branches with `(ltl_simpl; eauto with ltl_db)` — was verified to close a
  *variable*-bound folded `BEven`, but **does not** close the real
  `ltl_unit_progress` (whose bound `global_cycle_bound s` is expanded by
  `ltl_simpl`'s `cbn`, breaking the unification). It was reverted because it is
  insufficient for the real goal and is a change to S3's deliverable (outside
  S4's scope).
- **Resolution:** `ltl_unit_progress` uses the **hybrid** `intros Hwc Hred.
  ltl_auto. exact (CU.unit_progress s Hwc Hred).` — `ltl_auto` runs the cascade
  (a no-op here), then the explicit `exact` closes the goal. This is strictly
  better than the spec's fallback (keep the existing `cbn. exact …` proof): it
  runs the cascade, so a future cascade fix would automatically close it.
- **Follow-up (out of scope for #79):** a stronger residual-discharge tactic
  (e.g. one that does full conversion-based unification, or that tries
  `eapply`/`exact` on the registered hints) would close `ltl_unit_progress` by
  `ltl_auto.` alone. Candidate for task #80 or a follow-up.

### S4 — the degenerate `rep_inv` makes `ltl_inv_preservation`'s proof fragile

`ltl_inv_preservation` closes by `intro Hrep. ltl_auto. Qed.` (no step bullet)
**only because** `CU.rep_inv` is degenerate (it ignores its state argument —
`rep_inv s N := well_formed … N`). The step residual `exists N, rep_inv (tr s
(S k)) N` is convertible to `IH : exists N, rep_inv (tr s k) N`, so `eauto`
closes it by `eassumption`. If `rep_inv` is **refined** to actually depend on
the state (the follow-up), the convertibility breaks and the proof would require
the explicit step bullet: `destruct IH as [N H]. exists N'. rewrite (tr_S s k).
exact (CU.Inf.inv_preservation (tr s k) N H).` (the `tr_S` rewrite is
load-bearing). The current one-line proof is correct for the degenerate
`rep_inv` but will break under refinement — the structure (induction +
`inv_preservation` + `tr_S`) is what the refined `rep_inv` will need.
