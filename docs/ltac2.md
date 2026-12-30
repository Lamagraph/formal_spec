# Ltac2 (project notes)

Practical reference for writing **composite tactics** in this project (Rocq 9.3).
Authoritative source: the [Ltac2 chapter of the Rocq reference manual](https://rocq-prover.org/refman/proof-engine/ltac2.html).
This doc distills the parts we actually use, plus **project-specific gotchas** that the
refman does not warn about (they cost real debugging time).

Supplementary worked examples: [yiyunliu/ltac2-tutorial](https://github.com/yiyunliu/ltac2-tutorial)
(`tutorial0.v` = expressions/ADTs/proof-state API, `tutorial1.v` = proof by reflection,
`tutorial2.v` = Ltac1 wrappers). Useful for the import/sharing mechanics in §2 and §13.

Companion artifacts:
- `/tmp/opencode/ltac2_tactics.v` — the composite tactics for the `Rewrite.v` development.
- `/tmp/opencode/ltac2_test.v` — self-contained test (one lemma per tactic), must compile clean.

## 1. What Ltac2 is (vs Ltac1)

- **Ltac1** is the classic tactic language: `rewrite`, `intros`, `apply`, `destruct`,
  `lia`, … It is imperative, has no first-class values, and tactics are opaque
  thunks. It is what all existing proofs in this repo are written in.
- **Ltac2** is a small **typed functional** language embedded in Rocq. It has
  first-class values, functions, pattern matching, and quotations. You write Ltac2
  *values* (of type `tactic`, `constr`, `ident`, …) and then **expose** them as
  proof-mode tactics.
- Ltac1 and Ltac2 **coexist**. Enabling Ltac2 does *not* remove Ltac1. Inside an
  Ltac2 value, Ltac1 tactics are **not** in scope — you must wrap them (see §4).

## 2. Enabling Ltac2

```coq
From Ltac2 Require Import Ltac2.
```

This brings the `Ltac2` vernacular (defining Ltac2 values) and the `ltac1:(…)`,
`ltac2:(…)`, `constr:(…)` quotations into scope.

> **Gotcha (project):** enabling Ltac2 is *mostly* harmless to existing Ltac1 code,
> **except** for one class of breakage — see §8 (notation-keyword poisoning). If you
> add Ltac2 to a large existing file, expect to audit any `Ltac2 Notation` you add.

## 3. Defining an Ltac2 value

```coq
Ltac2 my_val : nat := 1 + 2.              (* a plain Ltac2 value *)
Ltac2 my_tac () : tactic := ltac1:(intros). (* a value of type `tactic` *)
Ltac2 my_tac2 (x: constr) : tactic := …    (* a function returning a tactic *)
```

An Ltac2 value of type `tactic` is **not** directly usable in proof mode. You must
expose it (§4).

## 4. Exposing a value as a proof-mode tactic (TWO steps)

**Step 1** — a Ltac2 value of type `tactic`.
**Step 2** — a `Ltac2 Notation` that names it:

```coq
Ltac2 cbnrefl () := ltac1:(cbn; reflexivity).
Ltac2 Notation "cbnrefl" := cbnrefl ().
```

Equivalent one-line, Ltac1-side form (often cleaner):

```coq
Tactic Notation "cbnrefl" := ltac2:(cbnrefl ()).
```

Either form makes `cbnrefl.` usable in proof mode.

## 5. Calling Ltac1 tactics from Ltac2 — wrap in `ltac1:(…)`

Ltac1 tactics are **not** in scope inside an Ltac2 value. Wrap them:

```coq
Ltac2 norm_reflex () := ltac1:(cbn; reflexivity).
```

### Passing Ltac2 values INTO the Ltac1 body — the `x |- tac` pipe

Bind identifiers before `|-` to the arguments that follow the closing paren. Use
`Ltac1.of_constr` for terms and `Ltac1.of_ident` for names (the `as`/`eqn:` targets):

```coq
Ltac2 replace_with (lhs: constr) (rhs: constr) :=
  ltac1:(lhs rhs |- replace lhs with rhs)
    (Ltac1.of_constr lhs) (Ltac1.of_constr rhs).
Ltac2 Notation "replace" lhs(constr) "with" rhs(constr) := replace_with lhs rhs.
```

## 6. Quotation types (do not mix these up)

| Quotation | Type | Meaning |
|-----------|------|---------|
| `ltac1:(…)` | `unit` | run Ltac1 for side effects; returns nothing |
| `ltac1val:(…)` | `Ltac2.Ltac1.t` | return an Ltac1 thunk (lazy) |
| `ltac2:(…)` *(from Ltac1)* | `unit` | run an Ltac2 value for side effects |
| `ltac2val:(…)` *(from Ltac1)* | `Ltac2.Ltac1.t` | return an Ltac2 thunk |
| `constr:(…)` | `constr` | build a term |
| `hyp @H` | `constr` | fetch hypothesis `H` as a `constr` (inside Ltac2) |

## 7. Eager-evaluation gotcha

`ltac2:(…)` with **no** bound variables is evaluated **eagerly** (at parse/elab time),
not lazily. If you need it lazy (e.g. as an argument to a Ltac1 tactical), use the
`idtac; ltac2:(…)` trick or bind a variable first.

## 8. ⚠️ CRITICAL project gotcha: notation keywords poison the global parser

**Symptom:** after adding a `Ltac2 Notation`, an *unrelated* Ltac1 tactic elsewhere in
the file fails with:

```
Syntax error: [ltac2_use_default] expected after [ltac2_expr] (in [ltac2_command]).
```

**Cause:** a `Ltac2 Notation` that uses a **colon-token** as a literal keyword —
specifically **`"eqn:"`** — registers that token as a Ltac2 keyword. The Ltac1
`destruct … eqn:H` syntax then no longer parses, because the parser tries to read
`eqn:` as an Ltac2 keyword.

**Confirmed by probe** (Rocq 9.3):
- `From Ltac2 Require Import Ltac2.` alone → `destruct E eqn:HEx` parses fine.
- Add `Ltac2 Notation "destr_eqn" t(constr) "eqn:" h(ident) := …` → `destruct E eqn:HEx`
  **breaks** with the syntax error above.
- Rename the keyword to a non-colon token, e.g. `"named"` → parses fine again.

**Safe keywords** (verified NOT to poison): `"in"`, `"with"`, `"as"`, `"named"`,
plain identifiers. These overlap Ltac1 syntax but are handled compatibly.

**Rule:** never use a **colon-token** (`eqn:`, or any `foo:`) as a `Ltac2 Notation`
keyword. If you need to name a destructuring equation, use a bare keyword like
`named` / `tag` / `as_eqn` (no colon).

## 9. Loading / using the composite-tactics file

The composite tactics live in a standalone file. Two ways to use them:

1. **`Load "<path>"`** at the top of the proof file (after the `Require`s). This is the
   cleanest — it exports every notation. **But** it executes the file's
   `From Ltac2 Require Import Ltac2.`, so the §8 gotcha applies to the *whole* file.
   Audit every `Ltac2 Notation` in the loaded file for colon-token keywords before
   `Load`-ing it into a large existing file.
2. **Copy the definitions** into the target file (same caveats).

> **Fallback (no Ltac2):** if a file is too large/risky to enable Ltac2 in, the same
> abbreviations can be written as **pure Ltac1** (`Ltac cbnrefl := cbn; reflexivity.`),
> which has zero parser side-effects. This is what `rb_work.v` currently uses while the
> Ltac2 file is being hardened.

## 10. Build-specific notes (Rocq 9.3)

- A top-level `idtac.` is **not** a valid vernac ("illegal begin of vernac"); end
  scratch files with a real command (`Goal … Qed.` / `Check …`).
- `[ t1 | t2 ]` as a standalone tactical parses as an `IntroOrPattern` ("range_selector"
  error); use `-` bullets / `{ … }` blocks instead.
- Importing the Ltac2 module makes any **plain `Ltac`** definition in the same file
  unbound (verified even inside a module, even defined before the import). So every
  tactic in a Ltac2-enabled file should be a genuine `Ltac2` value; the `unfold` step
  in an `unfold F. …` sequence stays explicit (it needs an evaluable reference and
  cannot be bridged into Ltac2).

## 11. Verification loop

Any change to the composite-tactics file must keep the test green:

```sh
cd /home/gsv/Projects/LamaGraph/formal_spec-innet
timeout 200 coqtop -l /tmp/opencode/ltac2_test.v -Q _build/default/src LamaGraph \
  < /dev/null > /tmp/opencode/ltac2_test.out 2>&1; echo "EXIT=$?"   # expect 0
grep -n "Error" /tmp/opencode/ltac2_test.out                         # expect no matches
```

## 12. ⚠️ CRITICAL: importing Ltac2 unbinds Ltac1 `Tactic Notation`s (incl. `lia`)

**Symptom:** after `From Ltac2 Require Import Ltac2.`, using `lia` (or `nia`,
`ring`, `tauto`, `firstorder`, `omega`, `intuition`, `contradiction`, or any
user `Ltac`/`Tactic Notation`) in proof mode fails with:

```
Error: Unbound value lia
```

even though `Print lia` still shows `Ltac lia := Zify.zify; (xlia zchecker)`.
A few Ltac1 *syntaxes* also fail to **parse**: `pose proof … as …` and
`replace X with Y by T`.

**Root cause (Rocq 9.3, documented — not a bug):** once Ltac2 is enabled, the
proof-mode parser resolves a bare identifier through the **Ltac2 table** (Ltac2
constants + the `Ltac2 Notation`s in `Notations.v`, auto-loaded with Ltac2). It
does **not** fall back to arbitrary Ltac1 `Tactic Notation`s. So tactics whose
name is in `Notations.v` (`rewrite`, `simpl`, `split`, `exists`, `injection`,
`pose`, `change`, `apply`, `exact`, `destruct`, `intros`, `assumption`, `auto`,
`reflexivity`, `exfalso`, `discriminate`, `subst`, `unfold`, `generalize`,
`symmetry`, `f_equal`, `constructor`, `left`, `right`, `first`, `repeat`,
`admit`, …) survive, but `Tactic Notation`s not in it (`lia`, `tauto`,
`contradiction`, …) become unbound. The refman states this explicitly:
*"Ltac1 tactics are not automatically available in Ltac2"*
([Ltac2 → Defining tactics](https://rocq-prover.org/refman/proof-engine/ltac2.html#defining-tactics)).

**Fix — wrap in `ltac1:(…)` and re-expose under the same name.** `ltac1:(…)` is
interpreted by the normal Ltac1 resolver (which *does* find `Tactic
Notation`s); the `Ltac2 Notation` re-exposes it in the Ltac2 table. This is
non-destructive (the original Ltac1 tactic is untouched) and needs **zero
changes to call sites**:

```coq
From Ltac2 Require Import Ltac2.
Require Import Stdlib.micromega.Lia.
Ltac2 lia_ltac1 () := ltac1:(lia).
Ltac2 Notation "lia" := lia_ltac1 ().
```

For the two *parse-failure* syntaxes, add an additive notation matching the
Ltac1 form:

```coq
Ltac2 pose_proof (t: constr) (h: ident) :=
  ltac1:(tt hh |- pose proof tt as hh) (Ltac1.of_constr t) (Ltac1.of_ident h).
Ltac2 Notation "pose" "proof" t(constr) "as" h(ident) := pose_proof t h.
Ltac2 replace_with (x: constr) (y: constr) :=
  ltac1:(xx yy |- replace xx with yy) (Ltac1.of_constr x) (Ltac1.of_constr y).
Ltac2 Notation "replace" x(constr) "with" y(constr) := replace_with x y.
```

**In `Rewrite.v`** the broken tactics are `lia` (202×), `pose proof … as …`
(167×), `tauto` (5×), `contradiction H` (3×), `replace … with …` (1×). The full
preamble restoring all of them (verified `EXIT=0` against the exact file
syntax) is in `/tmp/opencode/canonical_recipe.v`; full analysis + probe index in
`/tmp/opencode/ltac2_investigation.md`.

> **Fallback (no Ltac2):** if the preamble is not worth it, write the composites
> as plain `Ltac` (`Ltac cbnrefl := cbn; reflexivity.`) — zero parser
> side-effects, zero risk. See §9.

## 13. Sharing Ltac2 tactics across modules (import mechanics)

Per the [ltac2-tutorial](https://github.com/yiyunliu/ltac2-tutorial) (`tutorial0.v`):

- **`From Ltac2 Require Import Ltac2.`** does two things at once: it makes the
  `Ltac2` vernacular + stdlib (`Int`, `List`, `Std`, `Control`, `Constr`)
  available, **and** it switches the file's proof mode to *Ltac2 mode* — a bare
  identifier in proof mode resolves through the **Ltac2 table** (Ltac2 constants
  + the `Ltac2 Notation`s in `Notations.v`), not the Ltac1 table. This is the
  root cause of the §12 unbinding.
- **Cross-module sharing is just ordinary Coq import.** An `Ltac2` value (and its
  `Ltac2 Notation`) defined in module `M` is a top-level definition; any module
  that does `Require Import M.` (or `From P Require Import M.`) sees it in its
  Ltac2 table. There is no special "export tactic" mechanism — the notation
  travels with the module import. This is the mechanism #68 will use to put
  shared composite tactics in one module (`Tactics.v`) and `Require Import` it
  everywhere.
- **Namespace disjointness:** `Ltac2 foo () := ltac1:(foo).` creates `foo` in the
  *Ltac2* table, disjoint from the Ltac1 `foo`. The `ltac1:(…)` on the RHS refers
  to the Ltac1 one. So a wrapper and its wrapped tactic can share a name without
  clashing.
- **`Control.enter`** (Ltac2) is the explicit goal-focus: when a tactic produces
  multiple goals, Ltac2 does *not* auto-focus each one the way Ltac1's `;` does —
  wrap the per-goal tactic in `Control.enter` (the tutorial's `my_assumption'`
  example). Relevant if a composite tactic must act on every subgoal.
