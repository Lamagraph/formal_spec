# Rocq/Coq Tactics Cheatsheet (project)

Distilled from the Rocq reference manual (rocq-prover.org/refman) and the Cornell CS3110 tactics cheatsheet, plus real errors hit in `src/INet/`.
Proof subagents: read this before writing proofs. Entries are symptom → fix.

**Curation priority:** content from the official sources (refman + Cornell) is
authoritative and takes priority. Findings collected from proof subagents are
supplementary — they only fill gaps the official sources do not cover, and must
never override, contradict, or dilute the official recommendations. When tuning,
keep the official backbone intact and append subagent findings only as clearly
secondary, gap-filling entries.

## (a) Common errors & how to fix them

- **"Found no subterm matching 'v' in H"** — `rewrite H in Hh` replaces LHS→RHS of `H` inside `Hh`; `rewrite <- H in Hh` reverses. Pick the direction that turns the hypothesis into what you need; a flipped `<-` is the usual cause.
- **`simpl` over-reduces `In a (a :: l)` to `True`** — Stdlib `In` is a Fixpoint, not an inductive. Use `in_eq`/`in_cons`, or `change (In a (a :: l)). left. reflexivity.`
- **`apply in_eq` breaks unification on an `In` goal** — `change` the goal to expose the disjunction first, then `left`/`right`.
- **`left`/`right` as terms build `Type`-valued `+`, not `Prop`-valued `\/`** — in term mode use `or_introl`/`or_intror`.
- **"Not an inductive definition" on `destruct`** — the target is a *defined* Prop (e.g. `is_id`). `intros` + `unfold` first, then `destruct`.
- **Bullet parse error** — bullets must strictly deepen as you nest (safe ladder `-` < `+` < `*` < `--` < `---`). Reusing a shallower bullet while a deeper focus is still open fails: `Wrong bullet -: Current bullet * is not finished`.
- **`map_map f g l`** — `f` is the INNER map, `g` the OUTER; easy to swap.
- **"No product even after head-reduction" on `apply H`** — `H` is exactly the goal type; use `exact H`.
- **`apply IH`/`exact IH` fails to unify** — induction hypotheses can be non-reduced (e.g. `filter P (u :: D')` stuck as `if P u then ...`). `change` to align the forms, or restructure (e.g. `apply Forall_map` to reduce a `Forall P (map f l)` goal to a per-element `P (f x)` goal).
- **"No such goal" after `f_equal`** — `f_equal` on an already-reflexive goal closes it; drop the extra tactic.
- **`pose proof t in H as [a | b]` is invalid syntax** — use `pose proof t as Ht. destruct Ht as [a | b].` or `destruct t as [a | b].`
- **`simpl` went too far / want to undo it** — `fold t` restores the folded term; prefer `cbn`/`cbv` for controlled reduction.
- **`apply` loops or picks the wrong candidate** — constrain the type: `apply (t : T)`, or use `exact`/`now` when the term is exactly the goal.
- **Goal is `False` with contradictory hypotheses** — `contradiction` (or `discriminate` for constructor equalities).

## (b) Core tactics (one line each)

- `intros [names]` — introduce `forall`s and implications; bare `intros` never fails.
- `simpl` / `simpl in H` — reduce the goal/hypothesis; never fails.
- `unfold d` / `unfold d in H` — expand a definition (needed when `simpl` won't).
- `change T` — rewrite the goal to a convertible term `T` (aligns forms for `exact`/`apply`).
- `rewrite H` / `rewrite <- H` / `rewrite H in Hh` — replace LHS↔RHS of `H` in the goal/hypothesis.
- `replace t with t'` — substitute `t'` for `t`, leaving `t = t'` as a subgoal.
- `apply t` — turn the goal into the premises of `t`; `apply t in H` transforms a hypothesis.
- `exact t` — close the goal with a term of exactly the goal type (use when `apply` fails).
- `assumption` / `trivial` / `auto` — close goals found in context / easy goals / by search.
- `reflexivity` — close `t = t` (with light reduction).
- `discriminate` — close goals from distinct constructors, or any goal given a false equality.
- `injection H as Ha Hb` — extract argument equalities from a constructor equality.
- `subst a b` — eliminate variables tied by an equality.
- `split` — split a `/\` goal into two subgoals.
- `destruct t as [...]` — case analysis; `[a | b]` for disjunctions, `[a b]` for conjunctions.
- `induction t as [| x IH]` — induction with named IH.
- `left` / `right` — pick a disjunct of a `\/` goal.
- `tauto` — propositional tautologies (constructive).
- `ring` / `lia` — arithmetic (need the corresponding `Require Import`).
- `by_contra H` — assume `~goal` as `H` and prove `False`.
- `pose proof t as Ht` — add a derived fact to the context.
- `set (x := t) in *` — bind a subterm to a name.
- `now t` — `exact t` that also clears the context.
- `vm_compute` / `native_compute` — fast evaluation of a term.
- `revert H` / `generalize t` — move a hypothesis back into the goal / add a fact to the goal.
- `done` — end the proof (like `Qed` inside a proof block).
- `abstract` — prove a subgoal as a separate lemma.
- `remember t as x eq` — introduce a let-binding with an equality.
- `inversion_clear H` — inversion + clear the original hypothesis.
- `fold t` — undo a reduction of `t`.
- `cbn` / `cbv` — controlled normalization (beta-iota-zeta).
- `Print t` / `Check t` — show the exact signature / type of a term (do this before `apply`).
- `Show` / `info_revert` / `info_remember` — inspect the current goal / hypotheses.
- `Print Assumptions` — list the axioms a proof depends on.

## (c) Stdlib list / Permutation / NoDup gotchas

- **Stdlib lemma arg orders differ from Coq** — always `Print` the exact signature before `apply`. E.g.:
  - `NoDup_remove_2 l l' a : NoDup (l ++ a :: l') -> ~ In a (l ++ l')` (args `l, l', a`, NOT `x, l, l'`).
  - `in_or_app l m a : In a l \/ In a m -> In a (l ++ m)`.
  - `NoDup_map_NoDup_ForallPairs f l : ForallPairs (fun x y => f x = f y -> x = y) l -> NoDup l -> NoDup (map f l)`.
- **`In` is a Fixpoint** — see (a); navigate membership with `in_eq`, `in_cons`, `in_app`, `in_map_iff`, `in_flat_map`, `In_map_inv`, `filter_In`.
- **`NoDup (flat_map f D)` / `NoDup (concat (map f D))`** — use `NoDup_concat` (needs `Forall NoDup (map f D)` + `ForallPairs` disjointness), or argue each block is `NoDup` and distinct blocks are pairwise disjoint.
- **`Permutation_refl`/`perm_nil` won't unify** — the type parameter is implicit; pass it explicitly or use `apply` (not `exact`).

**Frequently used lemmas (always `Print` before `apply`):**
- list basics: `app_nil_r`, `app_assoc`, `map_app`, `map_map`, `filter_app`, `flat_map_app`, `concat_map`, `length_app`, `length_map`, `length_filter`.
- membership: `in_app`, `in_or_app`, `in_map_iff`, `in_flat_map`, `In_map_inv`, `filter_In`, `in_eq`, `in_cons`.
- Forall: `Forall_app`, `Forall_map`, `Forall_filter`, `Forall_in`.
- Permutation: `perm_nil`, `Permutation_refl`, `perm_cons`, `perm_app`, `Permutation_trans`, `Permutation_sym`, `Permutation_length`, `Permutation_in`, `Permutation_noDup`.
- NoDup: `NoDup_nil`, `NoDup_cons`, `NoDup_app`, `NoDup_map`, `NoDup_filter`, `NoDup_remove`, `NoDup_remove_2`, `NoDup_concat`.

## (d) Proof patterns

- **Induction on `rtc` (connectivity)** — `rtc` is the reflexive-transitive closure; induct with `rtc_induction` (or `destruct` the `rtc` inductive: `rtc_refl` / `rtc_step`).
- **By-contradiction / classical splits** — `by_contra H` (assume `~goal`); `apply NNreflect` for `~~P -> P` (confirm availability first); case split via `destruct (classic P) as [Hp | Hnp]` or `excluded_middle_informative`.
- **NoDup of flat_map** — see (c): `NoDup_concat` + per-block `NoDup` + pairwise disjointness.
- **Permutation via NoDup + inclusion** — if both lists are `NoDup`, showing mutual inclusion (`In a l <-> In a l'` for all `a`) suffices; Stdlib `Permutation_noDup` does this directly.
- **Bool↔Prop bridges** — `andb_true_iff` (peels `&&` left-associatively, last operand first), `Nat.eqb_eq`, `Nat.ltb_lt`, `negb_true_iff`.
- **Pair injection** — `injection H as Ha Hb. subst a b.`
- **Membership navigation** — `in_flat_map`, `in_map_iff`, `filter_In`, `In_map_inv`.
- **`Forall` over a mapped list** — `apply Forall_map` reduces `Forall P (map f l)` to per-element `P (f x)` goals (avoids non-reduced IH problems, see (a)).
- **Equality manipulation** — `f_equal` to apply a function to both sides of an equality goal (mind the "No such goal" trap in (a)).
- **Induction discipline** — induct on the largest structure (`induction l as [| x xl IH]`); if the IH is too weak, strengthen the statement or `generalize dependent` the offending variable; `induction ... using` for custom principles.

## General tips

- Always `Print` a lemma before `apply` — Stdlib arg orders vary (see (c)).
- Prefer `exact`/`now` over `apply` when the term is exactly the goal type.
- Use `change` liberally to align goal/hypothesis forms before `exact`/`apply`.
- When stuck: `Show` + `info_revert` to see exactly what is in the context.

## (e) Field notes from proof subagents (secondary, gap-filling)

Real errors hit in `src/INet/` that the official sources above do not cover.
Supplementary only — the official backbone (a)–(d) takes priority.

- **Stdlib list/Permutation lemmas use implicit args** (`Set Implicit Arguments` in `List.v`/`Permutation.v`) — passing `l`/`f`/`A` explicitly to `NoDup_Permutation`, `NoDup_map_NoDup_ForallPairs`, `in_concat`, `in_map_iff`, `filter_In` fails ("expected to have type `NoDup ?l`"). Use bare `apply` (inference fills them) or `@lemma` to force all-args-explicit. Exception: `nodup_In`'s `decA` is *explicit* — `nodup_In Nat.eq_dec l x`.
- **A `let`-bound definition won't reduce on a variable arg** — `canon w` (`let (a, b) := w in …`) stays stuck under `simpl`/`cbn`; `rewrite H` fails "Found no subterm matching `fst w`". `destruct w as [a b]` first, then `simpl`.
- **`destruct w as [a b]` leaves `fst (a, b)` unreduced in hypotheses** — `rewrite H` fails "Found no subterm matching `fst (a, b)`". Run `simpl in H.` right after the destruct.
- **`rewrite` does not unfold a `set` local definition** — "Found no subterm matching". `unfold m.` first.
- **`rtc` induction interleaves premises and IHs** — `induction H as [ | x y Hxy | x y0 z H1 IH1 H2 IH2]` (premise, IH, premise, IH), not `… H1 H2 IH1 IH2`; `revert` an inequality hypothesis before the induction so the IH depends on it.
- **Term-mode `proj2 (andb_true_iff …)` doesn't instantiate its explicit args** — "expected to have type `?A /\ ?B`". Write `proj2 (andb_true_iff b1 b2) H` with `b1`, `b2` explicit.
- **`.` inside `repeat (tac1; tac2.)` terminates the tactic early** — "Syntax Error: Lexer: Undefined token" at `)`. Avoid `.` inside `repeat (…)`: use a single `exact` term or explicit bullets.
- **`destruct w as [a b]` eliminates `w`** — a later `exists w` fails "The variable w was not found". Use `(a, b)`.
- **`induction` drops non-dependent hypotheses from the IH** — the IH has fewer premises than the lemma's args, and `apply IH` can silently unify free variables. Prefer `pose proof (IH …) as H.`.
- **`/\` is right-associative — destructure `P /\ Q /\ R` (= `P /\ (Q /\ R)`) with the nested pattern `destruct H as [a [b c]]`** (yields `a : P`, `b : Q`, `c : R`). The flat pattern `destruct H as [a b c]` warns "Unused introduction pattern: c" and binds `b : Q /\ R` (the *wrong* type); the fully-nested `destruct H as [a [b [c]]]` fails "Unexpected name (no introduction patterns were expected in the branch)". Same for `split`: after the first `split`, the second goal is still `Q /\ R` and needs another `split`.
- **`X <-> Y` where `X` is a `Record` in `Set` fails "universe inconsistency: Cannot enforce Set <= Prop"** — `<->` needs both sides in `Prop`; a `Record` without `: Prop` lives in `Set`. State the reduction as two implications (`X -> Y` and `Y -> X`) instead.
- **`mkRec A Ar N1 N2 f …` fails "The term 'A' has type 'Type' while it is expected to have type '<field type>'"** — an `Arguments mkRec {A Ar N1 N2} _ _ _ _ _.` line makes the record params implicit, so passing them explicitly shifts them into the field slots. Omit them (`mkRec f _ _ _ _`, inferred from the goal) or force all-explicit with `@mkRec A Ar N1 N2 f …`.
- **Stdlib shadows `Nat.max_0_l` with the wrong orientation** — Stdlib's `max_0_l : forall n, max 0 n == n` (note `max 0 n`), so it does NOT prove `max n 0 = n`. For a `max n 0 = n` goal use `lia` (don't reach for `max_0_l`).
- **`lia` fails "Cannot find witness" when it reduces a `max`-defined term** — `lia` beta-reduces a definition like `max_id A N := max (max_agent_id A N) (max_wire_end A N)` and then cannot discharge the `max`. Keep the `max` opaque: do NOT `unfold` the `max`-defined term into `lia`; instead `assert` explicit bound lemmas (`max_agent_id_le_max_id`, `fresh_id_gt_max`, …) so `lia` sees only `<=`/`<` relations between named terms. For a `<=`/`<` contradiction, prefer `Nat.lt_irrefl` + `Nat.le_lt_trans` (pass the three `nat` args explicitly, and `change` the middle term to align the two hypotheses) over `lia`.
- **`unfold` does not beta-reduce its expansion** — after `unfold d`, if the expansion yields projections on literal pairs (`fst (t1, t2)`), `rewrite H` fails "Found no subterm matching `t1`". Delta-reduction ≠ beta-reduction: run `simpl.` after `unfold d.`.
- **`symmetry` is a tactic, not a term** — in term mode it fails ("The variable symmetry was not found"). Use `eq_sym H`. Mind orientation: `f_equal f H` on `H : a = b` gives `f a = f b`; for `b' = f a` from `H : f a = b'` use `f_equal f (eq_sym H)`.
- **`exact I.` as a goal dump** — an ill-typed `exact` fails with an error that prints the expected type, i.e. the current goal; a cheap alternative to `Show` when debugging.
- **`apply` of a map-equality lemma to a bare-list goal** — `apply (map_ptw f g l)` (conclusion `map f l = map g l`) fails to unify when the goal's RHS is a bare list, not syntactically `map g l`. Assert the equality first, then `rewrite H1. apply map_id.` (or `change` the goal to the `map g l` form).
- **Defined predicates with `*_In` bridge lemmas** — `has_agent` is a definition, not an inductive: `destruct` fails. Prefer the bridge lemma (`has_agent_In : has_agent A N a <-> In a (map fst (nt_agents N))`) + `in_map_iff` over `unfold` + `destruct`.
- **`left`/`right` on `In x (l1 ++ l2)`** — Stdlib `In` has no `app` case, so the goal stays stuck and `left`/`right` fail. Use `in_or_app` (forward) / `in_app_or` (backward).
- **Shadowing section variables** — local binders (`intros`, `destruct as`, `exists`) that reuse section-context names (`a`, `b`, `c`, `d`, `Hr1`, …) shadow the section variables and break later references; rename local binders to fresh names.
- **Resolving an `if` buried in a `let`-bound definition** — `dealloc_in` is `let pred := … in if list_elemb pred … then Some (mkMemory …) else None`. After `unfold dealloc_in in H`, `simpl in H` inlines the `let`, so the `if` condition becomes the *literal* lambda. To resolve the `if` via `destruct (list_elemb (fun p => …) l) eqn:Helem.`, first `cbn in H.` (inlines the `let`) and destruct the *literal* lambda term — destructing a `set`-alias spelling does NOT resolve the `if` (the `eqn` match is against the inlined term). Otherwise `H` stays an `if`-expression and `inversion H. subst M'.` fails "Cannot find any non-recursive equality over M'".
- **`inversion H. subst M'.` on `Some (record) = Some M'`** — works once the `if` is resolved (see above); `injection H` instead fails "Nothing to inject" in this setting. The record need not be a constructor-injective inductive — `inversion` on the `Some … = Some M'` equality yields the record equality and `subst M'` fires.
- **`rewrite` matches the goal syntactically, modulo the rewrite term's own reduction — NOT the goal's** — if `cbn`/`simpl` has expanded a `set` alias in the *goal* (e.g. `map (fun p => …) …`), a `rewrite` whose term still spells the alias (`map f …`) fails "Found no subterm matching". Fix: `change (… alias-spelled …).` to normalize the goal back to the alias form before the `rewrite`, or spell the explicit term in the `rewrite`. (Complements the existing "rewrite does not unfold a `set` local definition" note — that is the reverse direction.)
- **`cbn`/`simpl` do not delta-reduce a `set` alias applied in the goal** — `pred (s, r) = true` (with `set (pred := fun p => …)`) stays `pred (s, r) = true` under `cbn`/`simpl`. Normalize with `change (Nat.eqb s s && Nat.eqb r r = true).`.
- **`cbn` is lazy about subterms of stuck expressions** — `ranges_sum (in_alloc_ranges M ++ in_free M)`: the `++` is stuck (its first arg `in_alloc_ranges M` is not a list constructor), so `cbn` does NOT delta-reduce the inner `in_alloc_ranges M`. Reduce it with a targeted `rewrite (ranges_sum_app …)` or `change`, not `cbn`.
- **`lia` does not delta-reduce definitions when comparing subterms** — `ranges_sum (map f (in_alloc M))` and `ranges_sum (in_alloc_ranges M)` are definitionally equal, but `lia` reports "Cannot find witness" because it does not fold `in_alloc_ranges`. `change` one side to the other's spelling first, then `lia`.
- **`change` is sensitive to `+`-parenthesization** — `a + (b + c)` is NOT convertible to `(a + b) + c` (nat `+` is not definitionally associative). When `rewrite` leaves an explicit paren group (e.g. `… + (aw + ranges_sum nf)`), the `change` target must reproduce the exact parenthesization or it fails "Not convertible".
- **`rewrite H` vs `rewrite <- H` direction** — to replace the *RHS* of `H : LHS = RHS` occurring in the goal, use `rewrite <- H` (it rewrites `RHS` to `LHS`). A common slip when the goal's RHS is the lemma's conclusion.
- **Tuple `*` is LEFT-associative in Rocq 9** — `nat * nat * nat` = `(nat * nat) * nat`. So for `p : nat * nat * nat`: `fst p` is the *pair* `(start, k)`, the middle component is `snd (fst p)`, the last is `snd p`; destructure as `as [[a b] c]`. (Getting it backwards — assuming right-association — gives "The term `snd p` has type `nat` while it is expected to have type `(?A * ?B)`".)
- **`f_equal (fun q => …) H` leaves the lambda unreduced** in the new hypothesis — `simpl in H` is required before a later `rewrite` can find the projected subterm (otherwise "Found no subterm matching `fst (fst p')`").
- **`injection` is unreliable on equalities over destructured/substituted variables** — fails with "Cannot find any non-recursive equality over X" or "No such assumption". Use `f_equal` on the projections instead (works uniformly).
- **`In` destruct orientation** — `destruct H as [Hph | Hpt]` on `In x (h :: t)` yields `Hph : h = x` (head side first), so `f_equal`-derived equalities are oriented head-side-first; use `symmetry` when the goal expects the other direction.
- **`option` is `Some`-FIRST in this Rocq 9.3.0 environment** — `Print option` shows `Some : A -> option A | None : option A` (non-standard; stock Coq has `None` first). So `destruct o as [t' | ]` puts the `Some t'` branch **first**, `None` **second** (`list` is `nil`-first: `destruct l as [| h t]`). Always `Print` an inductive before trusting destruct branch order.
- **`destruct … eqn:H` rewrites every other hypothesis containing the destructed term** — after `destruct (inb_nat m l) eqn:Hfree`, any hypothesis containing `inb_nat m l` is *already* rewritten (an `if inb_nat m l then … else …` becomes `if true/false then …`). Do NOT follow with `rewrite Hfree in H` (the subterm is gone → "Found no subterm matching"); just `cbn in H` to reduce the now-constructor `if`.
- **`cbn in H` does not unfold a `Definition` with implicit args** — `H : type_slot_check M a m = Some t` stays opaque under `cbn in H`; an explicit `unfold type_slot_check in H` is required to expose the `if`-body. Prefer `unfold def in H` when you need to inspect a definition's body.
- **Extracting a structure from `Some X = Some M'` behind an `andb`-guarded `if`** — `injection`/`inversion` fail with "No primitive equality found" when the `Some` came from `if (A && B) then Some X else None`. Working pattern: `pose proof (f_equal (fun o => match o with Some z => z | None => M end) Hdealloc) as Hm. simpl in Hm. subst M'.`, then split the guard with `Bool.andb_true_iff`.
- **`NoDup (x :: l)` → tail `NoDup l`** — use `inversion Hnd` (yields `H2 : NoDup l` and `H1 : ~ In x l`). `NoDup_cons` is forward-only (it constructs, it does not deconstruct).
- **`In a (b :: l')` is an `or`** — `In a (b :: l') = (b = a) \/ In a l'`. To lift `In s rest` to `In s (sw :: rest)`, use `or_intror Hins` (not `right Hins`).
- **Prefer `discriminate H` over `inversion H` for constructor mismatches** — for `None = Some t`, `discriminate H` cleanly closes the goal; `inversion H` can leave the goal focused and trip "This proof is focused, but cannot be unfocused this way" when bullets are mismatched.
- **`apply L in H` conflicts with context variables sharing `L`'s bound-variable names** — if `L : … -> forall x, P x` and an `x` is already in context, `apply L in H` fails "Unable to find an instance for the variable x". Fix: `pose proof (L arg1 arg2 … x Hx) as Hnew` with all arguments explicit.
- **Deriving `~ (S s <= n)` from `(S s <=? n) = false`** — `assert (Hnot : ~ (S s <= n)). { intro H. pose proof (eq_trans (eq_sym (proj2 (Nat.leb_le (S s) n) H)) Hleb) as Hcontra. discriminate Hcontra. }`. Key: `eq_trans (eq_sym Htrue) Hfalse` composes `true = t` and `t = false` to `true = false`; the reverse composition gives `t = t` (useless).
- **`rewrite lemma in H` may not focus side goals in Rocq 9.3** — when the lemma has premises, the side goal may not be focused as expected and `{ exact proof. }` lands on the main goal. Pass the full proof term including premises: `rewrite (lemma a b c proof_of_premise) in H`.
- **`unfold` does not unfold inside nested opaque definitions** — `unfold wires_region_entries` does not unfold occurrences inside `wires_region_ends`. Use a comma-separated list: `unfold wires_region_ends, wires_region_entries`.
- **`in_map_iff` takes 3 explicit args** (`f`, `l`, `y`) in this Stdlib — `proj1 (in_map_iff _ _ _)`.
- **Pair equalities in Rocq 9.3** — `injection`, `destruct`, and `inversion` all fail on `(a, b) = (c, d)`. Use `f_equal fst` / `f_equal snd` to extract component equalities, then `simpl` to reduce `fst (a, b)` → `a`.
- **Nested `map` equality without `funext`** — to prove `map f (map g l) = map h l` where `h x ≡ f (g x)`: `exact (eq_trans (map_map _ _ _) (map_ext _ _ (fun x => eq_refl) _))`. `map_ext` (in `Stdlib.Lists.List`) replaces the need for `funext`.
- **`f_equal` takes no arguments in Rocq 9.3** — just write `f_equal.` repeatedly; do not write `f_equal (map _)` or `f_equal concat`.
- **The record-update `with` syntax is REJECTED by this Rocq 9.3.0 grammar** — `f with fa := 5` (and `f with (fa := 5)`) fail with "Syntax error: '.' expected after [gallina]" in every variant/compat mode. Update a record by calling its constructor directly: `mkFoo 5 (fb f)` (the `Memory.v`/`Control.v` pattern). (`match … with …` is unaffected — that is the `match` expression, not the record-update `with`.)
- **`simpl`/`cbn` do not delta-reduce a definition whose body is a lambda with an `if`** — e.g. `Bram.mem_update` (`fun a' => if Nat.eqb a' a then v else m a'`): a `rewrite`/`destruct` on the inner `Nat.eqb` test fails "Found no subterm matching" because the test never appears. `unfold mem_update. simpl.` first, then `rewrite`/`destruct`.
- **`injection H as Hpair` on `Some (a, b) = Some (c, M')` strips the `Some` AND decomposes the pair** — yields `Hpair : a = c` and rewrites `H` to `b = M'`. No `f_equal fst`/`f_equal snd` needed: `injection H as Hpair. subst M'.`, then `exact (eq_sym Hpair)` for the first component. (The `Some` wrapper is what makes `injection` succeed here; contrast the bare-pair case in the "Pair equalities" note.)
- **`_` in a lemma statement is not generalized** — `… = Some (_, M') -> …` fails "Could not find an instance for the following existential variables". Bind the anonymous component explicitly as a lemma parameter (e.g. `… = Some (c, M') -> …` with `c` a parameter).
- **`lia` cannot consume `Nat.eqb a b = false`** — to derive `a <> b`: if substituting makes the test computable, `assert (Hne : a <> b). { intro Heq. rewrite Heq in Hb. simpl in Hb. discriminate Hb. }`; otherwise derive `Nat.eqb a b = true` via `proj2 (Nat.eqb_eq a b)` and `rewrite … in Hb. discriminate Hb.`.
- **`lia` cannot handle products or `/`** — `lia` is linear arithmetic only: a goal containing a product (`dc * w`) or a division (`N / width`) fails "Cannot find witness" even when true, and `lia` also does not delta-reduce a user definition (e.g. `data_cycles size w`, even via `set`), so such a goal is opaque to it. Fix: `change` the goal to primitive terms (e.g. `(N / width) * width`) or `unfold` first, then discharge the product/division step with an explicit `Nat` lemma (`Nat.mul_succ_l`, `Nat.le_trans`, `Nat.div_mod_eq`, `Nat.mod_bound_pos`) — not `lia`. (Generalizes the `max`-specific note above.)
- **`rewrite H` rewrites H's LHS *everywhere*, including inside division subterms** — `rewrite H` on `H : N = width * (N / width) + r` rewrites the `N` *inside* `N / width` too, silently corrupting the division. For a targeted derivation use `f_equal` (e.g. derive `N - r = (N/width)*width + r - r` from `H`) or `replace … by`.
- **`simpl`/`cbn` do not reduce `n + 1` to `S n`** — `Nat.add` recurses on its *first* argument, so `dc + 1` stays stuck and a `match` on it does not fire. `rewrite Nat.add_1_r` (`n + 1 = S n`) first, then `unfold` + `simpl`. Equivalent route: `rewrite Nat.add_comm` turns `n + 1` into `1 + n`, which *does* reduce to `S n` (useful when `add_1_r` does not unify on a `set`-bound variable).
- **`change` requires strict convertibility — `(N/w)*w` and `w*(N/w)` are NOT convertible** — multiplication is not definitionally commutative. Pattern: `assert (H : N = width * (N / width) + r) { exact (Nat.div_mod_eq N width). }` then `rewrite Nat.mul_comm in H` to obtain the `(N/width) * width` form you can `change`/`rewrite` with.
- **`apply Nat.lt_irrefl. exact H.` fails** — it leaves `False` with a premise-shaped lemma. Close a `False` goal from an irreflexive `<` hypothesis with `exfalso. exact (Nat.lt_irrefl _ H).`.
- **`Nat.ltb_lt` / `Nat.eqb_eq` orientation** — both are iff's with **`proj1` = bool→rel, `proj2` = rel→bool**: to turn `k < dc` into `(k <? dc) = true` use `proj2`; to turn `(n <? n) = true` into `n < n` use `proj1`. (Complements the Bool↔Prop bridge note in (d); easy to get backwards.)
- **Proving `(n <? n) = false`** — `destruct (n <? n) eqn:H`: the `true` branch is refuted by `apply (proj1 (Nat.ltb_lt _ _)) in H. exfalso. exact (Nat.lt_irrefl _ H).`, the `false` branch is `reflexivity`.
- **rocqdoc: nested code references `[[…]]` trigger `warning: unterminated "]"`** — a `[` inside a `[…]` code reference (an interval like `[[k, k+n))` or a list literal) breaks the doc parser. Phrase around it (e.g. "occupies [n] consecutive bits starting at bit [k]").
- **Tooling: the `read` tool's `NNN: ` line prefix includes a trailing space** — indentation copied from the `read` display is one space wider than the file's actual bytes, which makes exact-match `edit`/script replacements fail to match. Verify with `repr()`/`od -c` when an exact-match edit mysteriously fails.
- **Inductive parameters are EXPLICIT in the constructors in this Rocq 9.3 toolchain** — for `Inductive status (P : EncParams) : Type := | st_in_progress : nat -> status P`, `Check st_in_progress` gives `st_in_progress : forall P : EncParams, nat -> status P` (P is an explicit `forall` binder, NOT implicit as in stock Coq). Use the constructor as `st_in_progress P n` (pass the parameter first), not `st_in_progress n`. Verified: on `st2 : forall P : nat, nat -> status2 P`, the term `st2 3` has type `nat -> status2 3` (P consumed explicitly), so `status2 5` is `st2 5 3`.
- **`simpl`/`cbn` do NOT delta-reduce a transparent `Definition` applied to variables** — in this Rocq 9.3 toolchain, `simpl` and `cbn` leave a pointwise definition applied to variables unreduced: `sig_map f (sig_const a) k` (and even the trivial `idf A a`, with `idf := fun A x => x`) stays stuck, so a goal like `sig_map f (sig_const a) k = f a` is NOT closed by `simpl` (it reports "remaining open goals"). `red`, `cbv`, and `unfold …; simpl` DO reduce it. Because the two sides are definitionally equal (pointwise unfolding), **`reflexivity` closes such goals directly** — use it for pointwise-unfolding equality lemmas. (Plan proof-hints that say "by `simpl`" assume stock-Coq `simpl` behavior, which does not hold here; `reflexivity` is the faithful substitute.)
- **`bool` is `true`-FIRST in this Rocq 9.3 toolchain** — `Print bool` shows `true : bool | false : bool` (non-standard; stock Coq has `false` first). So `destruct b as [ | ]` puts the `true` branch **first**, `false` **second** (contrast: `option` is `Some`-first, `list` is `nil`-first — see the `option` note). Mislabeled branches cost a debug cycle. Always `Print` an inductive before trusting destruct branch order.
 - **Grouped record field syntax `{ a; b : T }` fails sort inference in this Rocq 9.3 toolchain** — `Record R := mkR { a; b : nat }` fails with "Cannot infer this placeholder of type Type" at the FIRST field of the group (`a` gets an uninferable placeholder; the explicit record sort `: Type` does not help). Annotate every field explicitly: `Record R := mkR { a : nat; b : nat }` (verified: infers `R : Set`).
 - **Module-type parameters must be MODULE TYPES** — `Module Type F (cfg : T)` rejects a record type `T` ("T is not a module type") and `nat` alike. To parameterize an interface by a configuration, make the configuration a module type (`Module Type Cfg. Parameter x : nat. End Cfg.`) and reference its fields as `cfg.x` inside the parameterized signature. A record cannot serve as a module-type parameter (verified on this toolchain).
 - **Abstract declarations in a `Module Type` are `Parameter`s in Rocq 9** — `Type t.` fails ("The reference t was not found"), and `Definition f : T.` / `Theorem law : P.` OPEN PROOFS (the `End` then fails "Command not supported (Open proofs remain)"). Declare every abstract item — types, operations, and law statements — as `Parameter t : Type.`, `Parameter f : T.`, `Parameter law : P.`; an implementing module supplies the definitions and the proofs. (Stock-Coq `Type t.` / bodyless `Definition` / bodyless `Theorem` in module types no longer declare abstract constants.)
 - **`{struct (term)}` is not accepted** — the fixpoint annotation expects an identref after `struct`, not an arbitrary term: `Fixpoint f (lo hi : nat) {struct (hi - lo)} : …` fails "Syntax error: [identref] expected after 'struct' (in [fixannot])". Restructure the recursion to be structurally decreasing on a single argument (e.g. for a `[lo, hi)` range list, recurse on `hi` peeling the LAST cell: `match hi with O => nil | S h' => if Nat.leb lo h' then f lo h' ++ h' :: nil else nil end`).
- **Unqualified `Require Import Basics` silently loads `Corelib.Program.Basics`** — the project's `LamaGraph.Basics` is NOT found by the bare name (the Corelib library shadows it), so the import "succeeds" but the project's lemmas are missing, and a later `rewrite let_pair_eq` fails deep inside a `try`-swallowed tactic (see the `try … || …` note) — surfacing only as "Attempt to save an incomplete proof" at `Qed`. Always import project libraries by full name: `Require Import LamaGraph.Basics.`. Diagnose with `Locate Library Basics.` (prints which file was loaded).
- **`try t1 || t2` parses as `try (t1 || t2)`** — the `try` swallows the failure of BOTH branches, so a failing fallback leaves the goal silently open and the error only appears at `Qed` ("Attempt to save an incomplete proof"), far from the cause. Write `t1 || t2` WITHOUT the `try` when the fallback must succeed: a real failure then reports immediately at the tactic.
- **`discriminate H` fails "No primitive equality found" when `H`'s type is a `match` expression** — even when the match reduces to `False` (e.g. `H : match C with | C' => True | _ => False end` after `simpl in H`). Rocq 9.3's `discriminate` does not reduce the hypothesis's type first. Close such goals with `exfalso. apply H.` instead (the goal becomes `False`, and `apply H` unifies with the reducible match).
- **Pair-`let` with an opaque RHS is a reduction barrier** — `let (a, b) := X in U a b` with opaque `X` (e.g. a `Parameter`-typed protocol step) is NOT zeta-reduced by `cbn`/`simpl`/`cbv`/`red`/`unfold`, so projections of the let-bound record stay stuck (generalizes the `canon w` note above). Eliminate the pair-let with `LamaGraph.Basics.let_pair_eq`: `repeat (rewrite let_pair_eq)` turns it into `U (fst X) (snd X)`, which DOES reduce. Pattern (from `cu_drive_preserves_consistent`): `unfold P, drive; cbn; repeat (rewrite let_pair_eq); cbn; trivial.`
- **`destruct (proj st) eqn:H` degenerates when the goal depends on a SIBLING projection of the same record** — `destruct (cu_ctl st) eqn:Hph` while the goal also contains `cu_proto st` collapses to ONE subgoal and the `eqn:` hypothesis is absent ("The variable Hpl was not found"). Destruct the RECORD instead: `destruct st as [ph pr …]`, then `destruct ph, pr.`. All fields must be NAMED in the `as` pattern — `_` placeholders fail with "This variable is used in conclusion" when the goal depends on every field.
- **`cbn`/`simpl` do not delta-reduce a constant whose body is a normal form (non-productive delta)** — `Definition g : nat := 1.` stays `g` under `cbn`/`simpl` (in `g = 1`, in `0 < g`; same file OR loaded `.vo`), while `Definition dbl (n : nat) : nat := n + n.` applied to `0` DOES reduce (`dbl 0` → `0 + 0` → `0`). The delta is skipped when the body is already a normal form (no further redex to make progress). Symptom: `lia` on `0 < g` fails "Cannot find witness" (it sees `g` as an uninterpreted constant). Fix: `unfold g.` (or `cbn [g].`) before `lia`. `reflexivity` and `change (g) with 1` work WITHOUT unfolding (full conversion includes the delta). (Refines the "simpl/cbn do NOT delta-reduce a transparent Definition applied to variables" note: the operative criterion is productivity of the body, not the presence of variable arguments.)
- **A module constrained by a module type exposes its definitions as OPAQUE constants** — `Module M : T. Definition x := 5. End M.`: `Print M.x` shows `*** [ M.x : nat ]` (body hidden). Consequences: (1) `M.x` does NOT reduce under any tactic; (2) `M.x` is NOT convertible to `5` — `Lemma l : M.x = 5. Proof. reflexivity. Qed.` fails "Unable to unify 5 with M.x"; (3) a term of type `M.y` (with `Definition y := unit.`) rejects `tt : unit` ("The term tt has type unit while it is expected to have type M.y"). So a constrained module CANNOT serve as a computational oracle whose definitions must reduce. Pattern (used by `AgentSizeOne`/`AgentSizeOneInst` in `AgentSizeSig.v`): keep the implementation an **unconstrained** module (definitions stay transparent), and add a thin **constrained alias** module (`Definition x := Impl.x.` for each field) that the build checks against the signature.
- **Custom Arch tactics in `LamaGraph.Arch.Tactics`** (task #68) — three Ltac2-backed tactics remove recurring boilerplate; `Require Import LamaGraph.Arch.Tactics.` and use them in ordinary Ltac1 proofs:
  - `reduce_def c` ≡ `unfold c. simpl.` in the conclusion (single constant).
  - `decide_eqb a b H` asserts `H : Nat.eqb a b = true` for **convertible** `a b` — i.e. the `Nat.eqb X X` same-term pattern only (NOT `Nat.eqb X Y`, which needs a hypothesis).
  - `pair_proj_eq h Hf Hs` — from `h : (a, b) = (c, d)`, adds `Hf : a = c` and `Hs : b = d` (replaces the `pose proof (f_equal fst h) as Hf. pose proof (f_equal snd h) as Hs.` pair).
  - The fourth candidate, `pq_unfold` (target a single `S k` occurrence of a `PQ` trajectory), is **not shipped**: it needs `Std.change` with a `pattern`, an opaque primitive type not constructible from a `constr` in the raw Ltac2 API.
  - **Cross-module subtlety (why the design is split):** Ltac2 tactics are invisible from a default (Ltac1) proof, and `Ltac2 Notation`s do **not** export out of a module. `Set Default Proof Mode "Ltac2"` on a whole hot module breaks existing Ltac1 proofs (e.g. `unfold` on a local `set` binding fails "The reference … was not found"). So each tactic is a non-`Local` `Ltac2` impl (`*_impl`) + a thin Ltac1 `Tactic Notation` bridge that invokes it via the `ltac2:(x1 … xn |- tac)` quotation (binds `x1…xn` as `Ltac2.Ltac1.t` and yields an Ltac1 function of arity `n`; feed it the captured args, converting with `Ltac1.to_constr`/`Ltac1.to_ident` + `Option.get`). The `Tactic Notation` exports across modules (via the `ltac.notations` import category) and runs in the caller's Ltac1 mode — no proof-mode change.
  - **Pitfalls hit while building these:** (1) `Tactic Notation` entry syntax is `ENTRY(hole)` — `constr(c)`, `ident(h)` — NOT `c(constr)` (the latter errors "Unknown entry c"). (2) A `Tactic Notation` whose body calls `ltac2:(…)` is **not usable from the same file** it is defined in (a parser-registration quirk) but works from any module that `Require Import`s it — hence the self-tests live in a separate `TacticsSelfTest.v`. (3) An Ltac2 tactic body with a parameter list may be an application; with NO parameter list it must be a "syntactical value" — never wrap the body in `fun () => …` (that stores an uninvoked thunk; the tactic silently no-ops with a "should have type unit but has type unit -> unit" warning). (4) Ltac2 sum-type constructors are space-separated: `Std.AssertValue hf proof`, not `Std.AssertValue (hf, proof)`.
