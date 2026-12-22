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
- **D3 — Hint-DB contract.** `Create Hint Database ltl_db` in `LtlTac.v`,
  seeded with the `Ltl` laws. Consumers register their own lemmas (S4:
  `LtlCu.v` registers `CU.unit_progress`, `CU.ctl_alloc12_range`,
  `CU.Inf.inv_preservation`, `tr_S`). `ltl_auto`'s cascade uses
  `eauto using ltl_db`. Layering is respected: `LtlTac` knows nothing about
  the compute unit.
- **D4 — Cascade order.** `repeat first [ assumption | lia | ltl_always_try |
  ltl_balways_try | ltl_leadsto_try | ltl_buntil_try | (cbn; eauto using
  ltl_db) | (eauto using ltl_db) ]`. The bare-`eauto` branch comes **after**
  the `cbn`-first branch: the definitional-delegation case (goals 2/3 in
  S4) needs `cbn` before `eauto` can unify with the registered lemma, while
  the trace-step case (goal 1's induction step) needs the `tr_S` equality
  hint to match the *un-cbn'd* `tr s (S k)` (after `cbn` it becomes
  `iter step k (step s)`, which `tr_S`'s LHS no longer matches).
  **Hypothesis to verify in S1/S3:** `eauto` uses `Resolve` equality hints
  for rewriting. If it does not → D6 fallback.
- **D5 — Self-tests.** New `src/Arch/LtlTacSelfTest.v` (P5: one self-test
  module per tactics module, the `TacticsSelfTest.v` pattern). Negative
  behavior (a tactic fails on a non-matching shape) is verified
  interactively during development, not committed as a test (Coq has no
  "assert this tactic fails" idiom).
- **D6 — Fallback if D4 fails.** `ltl_always` gains an optional step-law
  argument (the call site passes `tr_S s` as a template the tactic applies
  in the step goal after the induction), or the step residual is emitted
  with the trace-step rewrite pre-applied when the goal matches the trace
  shape. Decided in S1/S3 based on the interactive evidence; recorded in the
  commit message.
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

### S0: `Ltl.v` — notation layer + law completion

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

### S1: `LtlTac.v` — module skeleton + `ltl_db` + `ltl_simpl` + `ltl_always` + `ltl_balways`

**Code:** new `src/Arch/LtlTac.v`; new `src/Arch/LtlTacSelfTest.v`.
**Tests:** self-tests `t_ltl_simpl`, `t_ltl_always`, `t_ltl_balways`
(synthetic trace setup below); **verify the D4 hypothesis interactively**
(`rocq_start` at the synthetic `Always` goal; try the cascade with a
registered equality hint) before committing the cascade design.
**Docs:** `LtlTac.v` module header (single responsibility, place in the
layout per D8, the D2–D4 design decisions); rocqdoc on each tactic
(recognition condition, residuals produced, failure behavior).

**Spec:**
- `Require Import LamaGraph.Arch.Ltl.` (qualified — import-closure
  robustness, #77 lesson).
- `Create Hint Database ltl_db.` + seed with all 19 laws (the existing 15 +
  S0's 4): `Hint Resolve BEven_0 BEven_S_split BAlways_BEven_duality
  Always_BAlways BAlways_Always BAlways_conj BAlways_S BAlways_weaken
  BEven_monotone LeadsTo_trans Next_Always Always_Next Until_now Until_step
  LeadsTo_refl BUntil_0 BUntil_S Always_conj BEven_at : ltl_db.`
- `ltl_simpl` — normalize the goal: `cbn` (unfolds the LTL operators to
  their core forms: `Always` → `forall k, …`, `BAlways` → `forall k, k <= n
  -> …`, `BEven` → `exists k, k <= n /\ …`, `BUntil`/`LeadsTo` → their core
  forms). Contract: after `ltl_simpl`, the goal's temporal structure is
  visible to the skeleton recognizers.
- `ltl_always` — recognition (post-`cbn`): `|- forall k, ?φ k`, and **not**
  the `BAlways` shape (`forall k, k <= n -> _` must not match — the body of
  a `BAlways` goal is an implication, not an application of `?φ` to `k`).
  Skeleton: `intro k. induction k as [| k IH].` Residuals: `?φ 0` and
  `?φ k -> ?φ (S k)`. Fails with a message on a non-matching shape.
- `ltl_balways` — recognition (post-`cbn`): `|- forall k, k <= ?n -> ?φ k`.
  Skeleton: `intros k Hk. cbn.` Residual: `?φ k` with `Hk : k <= n`. Fails
  with a message on a non-matching shape.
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
  `LamaGraph.Arch.Tactics` for `iter_comm`.)
  - `t_ltl_always : Always (fun k => P (tr k))` — proof: `ltl_always.` then
    base `exact H0`; step `intros x H. … rewrite (iter_comm _ step k s).
    exact (Hpres x H).` (the step residual is `P (tr k) -> P (tr (S k))`;
    `tr (S k)` cbn-reduces to `iter step k (step s)`, which `iter_comm`
    rewrites to `step (iter step k s)` = `step (tr k)` — the exact tactic
    sequence is verified interactively).
  - `t_ltl_balways : BAlways 3 (fun k => P (tr k) -> P (tr k))` (or a
    `lia`-closable residual) — proof: `ltl_balways. …`.
  - `t_ltl_simpl` — a goal where `cbn` exposes the structure (e.g.
    `Always (fun k => k = k)` → `ltl_simpl. intros k. reflexivity.`).
- **Reuse:** the `Tactics.v` `Tactic Notation` bridge style + the
  `TacticsSelfTest.v` self-test pattern (both from #68/#78); `iter_comm`
  from `Tactics.v`.

### S2: `LtlTac.v` — `ltl_beven` + `ltl_buntil` + `ltl_leadsto`

**Code:** extend `src/Arch/LtlTac.v`; extend `src/Arch/LtlTacSelfTest.v`.
**Tests:** self-tests `t_ltl_beven`, `t_ltl_buntil`, `t_ltl_leadsto`
(synthetic).
**Docs:** rocqdoc on each tactic (recognition, residuals, failure behavior).

**Spec:**
- `ltl_beven` — recognition (post-`cbn`): `|- exists k, k <= ?n /\ ?φ k`.
  Ordered residual attempts: (1) `assumption`; (2) **monotonicity** — a
  context hypothesis `H` of the (cbn'd) form `exists k', k' <= n' /\ ?φ k'`
  with `n' <= n` provable by `lia` → `eapply BEven_monotone; [ lia | exact
  H ]`; (3) **witness** — a context hypothesis `H : ?φ w` → `eexists w;
  split; [ lia | exact H ]`. If none apply, leave the goal unchanged (the
  witness is content — the caller supplies it). The exact Ltac
  context-matching is developed interactively; the contract is the ordered
  attempts.
- `ltl_buntil` — recognition (post-`cbn`, at a specific `k`): `|- exists j,
  ?k <= j <= ?k + ?n /\ ?ψ j /\ forall i, ?k <= i < j -> ?φ i`. Skeleton
  via `BUntil_S` (for `n = S n'`): case split into goal 1 `?ψ k` (immediate)
  and goal 2 `?φ k /\ BUntil n' ?φ ?ψ (S k)` (deferred). For `n = 0`: the
  goal cbn/lia-reduces to `?ψ k`.
- `ltl_leadsto` — recognition (post-`cbn`): `|- forall k, ?φ k -> exists j,
  ?k <= j <= ?k + ?n /\ ?ψ j`. Skeleton: `intros k Hφk. cbn.` Residual:
  `exists j, k <= j <= k + n /\ ?ψ j` with `Hφk : ?φ k`.
- Self-tests: synthetic goals per tactic — e.g. `t_ltl_buntil`:
  `BUntil 2 P Q k` from `Q k` (immediate branch, `Until_now`) and from
  `P k /\ BUntil 1 P Q (S k)` (deferred branch); `t_ltl_leadsto`:
  `LeadsTo 3 P Q` from `LeadsTo_refl` or a context hypothesis.

### S3: `LtlTac.v` — the `ltl_auto` driver + synthetic suite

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

### S4: Validation on real goals — rewrite the three `LtlCu` laws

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

### S5: Docs + full quality gate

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

(empty — populated if a subtask hits a limitation)
