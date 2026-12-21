# Detailed Plan — Task #77: Concrete LTL layer over the Rtl waveform model

## Context

Task #77 promotes the concrete LTL (Linear Temporal Logic) layer — validated by a
proof-of-concept over the compute unit — to a first-class module of the
specification. The layer is a clean, low-cost **specification language** for the
RTL-like model's **temporal properties** (safety, bounded liveness, response),
with the existing rank/invariant machinery as the discharge mechanism.

The PoC (the foundation this plan lands and extends) re-expressed three
compute-unit properties in LTL and proved them by delegation:

| Property | LTL form | Operator |
|---|---|---|
| `unit_progress` | `BEven (global_cycle_bound s) (fun k => completed_reduction s (tr s k))` | bounded ◇ (liveness) |
| `inv_preservation` | `Always (fun k => exists N, rep_inv (tr s k) N)` | □ (safety) |
| `ctl_alloc12_range` | `phase (tr s 0) = CtlAlloc1 -> BAlways n (fun k => phase (tr s k) <> CtlReduce) -> BAlways n (fun k => phase (tr s k) = CtlAlloc1 \/ phase (tr s k) = CtlAlloc2)` | bounded □ (safety, complex) |

**Why a concrete LTL (and not the external libraries).** An investigation of
`jwiegley/coq-cds4ltl` (an abstract axiomatic LTL logic) and `vellvm/ticl` (a
structural program logic over free monads with effects/choice) found both
mismatched: the former manipulates LTL *formulas* in the abstract (no connection
to a concrete `step : t -> t`), the latter targets *programs with
effects/nondeterminism/nontermination* (heavier than a total deterministic
transition system). A lightweight **concrete** LTL layer over the existing `Rtl`
waveform model (`sig A := nat -> A`) is the right vehicle: the semantics is the
model, so the standard LTL lemmas are trivial inductions, and the operators
double as a spec language. No new external dependencies.

**Base / dependency.** This branch (`feature/77-ltl-layer`) is based on
`baa6f23` (the tip of `feature/65-s6a`), **not** on `dev`. The LTL application
(`LtlCu`) depends on the in-progress S6a ComputeUnit structure
(`MakeComputeUnit` / `Infra` / `Core`). **Merge to `dev` is gated on the S6a
work landing first.** The `Ltl.v` layer itself (S1, S2) depends only on `Rtl` +
`Util` and is independent of S6a.

## Locked design decisions

- **D1 — Concrete, not axiomatic.** The LTL operators are defined concretely
  over `Rtl.sig (Prop)` (predicates over the `nat` timeline); their laws are
  discharged by plain induction / case analysis on `nat`. No abstract axiomatic
  system (contrast coq-cds4ltl).
- **D2 — Bounded fragment emphasized.** Hardware liveness is cycle-bounded, so
  the bounded operators (`BAlways`, `BEven`, `BUntil`, `LeadsTo`) are first-class
  alongside the unbounded ones.
- **D3 — Qualified `Rtl.sig`.** The waveform type is written `Rtl.sig`
  (qualified) throughout `Ltl.v`, because the unqualified name `sig` is shadowed
  by the standard-library sigma type `Corelib.Init.Specif.sig` in modules with a
  broad import closure (the PoC hit this clash in `LtlPoC.v` immediately).
  Qualifying keeps the layer robust to its consumers' imports.
- **D4 — Layering.** `Ltl` sits in the Arch layer directly above `Rtl` + `Util`;
  it depends on **no** Arch component above `Rtl`. It is a generic temporal layer
  over any `Rtl.sig t` trace. The compute-unit application (`LtlCu`) depends on
  `Ltl` + `MakeComputeUnit`.
- **D5 — Delegation, not re-proof.** The re-expressed laws are **definitionally
  equivalent** to the existing `MakeComputeUnit` / `Infra` lemmas (since
  `tr s k = iter step k s` and `phase (tr s k) = cu_ctl (iter step k s)`), so
  their proofs are direct delegations — no new hard lemmas.

## Subtasks

Each subtask is an atomic increment that compiles under `dune build` (zero
`Admitted`/`Abort`). Order respects the dependency chain. The PoC files
(`src/Arch/Ltl.v`, `src/Arch/LtlPoC.v`) are currently **uncommitted** in the
worktree; S1 lands them.

### S1 — Land the PoC foundation (Ltl.v + LtlPoC.v) `[done]` 62f10b2

**Code:** Commit the two PoC files as-is: `src/Arch/Ltl.v` (the operator + law
layer: `trace`, `trace_of_step`, `Next`/`Always`/`Eventually`/`BAlways`/`BEven`/
`Until`/`BUntil`/`LeadsTo` + 11 laws) and `src/Arch/LtlPoC.v` (the functor
`MakeLtlPoC` over the same 19 part-Sig params as `MakeComputeUnit`, with `tr`,
`tr_S`, `phase`, `phase_sig`, `ltl_inv_preservation`, `ltl_unit_progress`,
`ltl_alloc12_range`). No content changes — this subtask lands the validated PoC.

**Tests:** All 11 `Ltl.v` laws and the 4 `LtlPoC.v` lemmas are already proved
(PoC, verified via rocq-mcp). Confirm `dune build` + `dune build @doc` green.

**Docs:** Both files already carry rocqdoc module headers + per-item comments
(PoC). Confirm `dune build @doc` renders without error.

**Spec:**
- `git add src/Arch/Ltl.v src/Arch/LtlPoC.v` and commit
  `feat(77-S1): land the concrete Ltl layer + compute-unit PoC`.
- Pre-commit: confirm `dune build` exit 0 and `dune build @doc` exit 0.
- This clears the uncommitted PoC work (bounded-uncommitted-work rule).

### S2 — Extend the Ltl law set (induction-friendly laws) `[done]` 3378ef2

**Code:** Add four laws to `src/Arch/Ltl.v` (after `BAlways_conj`), each with a
rocqdoc comment. All four are **verified** (rocq-mcp, this planning session):

1. `BAlways_S (n : nat) (φ : Rtl.sig Prop) : BAlways (S n) φ <-> BAlways n φ /\ φ (S n)`
   — bounded-always splits into "within `n`" or "exactly at `S n`".
2. `BAlways_weaken (n m : nat) (φ : Rtl.sig Prop) : n <= m -> BAlways m φ -> BAlways n φ`
   — bounded-always weakens under a smaller bound.
3. `BEven_monotone (n m : nat) (φ : Rtl.sig Prop) : n <= m -> BEven n φ -> BEven m φ`
   — bounded-eventually strengthens under a larger bound.
4. `LeadsTo_trans (n m : nat) (φ ψ χ : Rtl.sig Prop) : LeadsTo n φ ψ -> LeadsTo m ψ χ -> LeadsTo (n + m) φ χ`
   — bounded leads-to is transitive (the response-composition law).

**Verified proofs** (use these exactly — see Design Notes for the Stdlib quirks
that shaped them):

```coq
Lemma BAlways_S (n : nat) (φ : Rtl.sig Prop) :
  BAlways (S n) φ <-> BAlways n φ /\ φ (S n).
Proof.
  split.
  - intros H. split.
    + intros k Hk. apply H. lia.
    + apply H. lia.
  - intros [Hn HSn] k Hk.
    destruct (Nat.leb k n) eqn:Hleb.
    + apply Hn. apply (Nat.leb_le k n). exact Hleb.
    + assert (Hnot : ~(k <= n)). {
        intro Hkn.
        apply Compare_dec.leb_correct in Hkn.
        rewrite Hkn in Hleb.
        discriminate Hleb.
      }
      assert (Heq : k = S n). { lia. }
      subst k. exact HSn.
Qed.

Lemma BAlways_weaken (n m : nat) (φ : Rtl.sig Prop) :
  n <= m -> BAlways m φ -> BAlways n φ.
Proof.
  intros Hnm H k Hk. apply H. lia.
Qed.

Lemma BEven_monotone (n m : nat) (φ : Rtl.sig Prop) :
  n <= m -> BEven n φ -> BEven m φ.
Proof.
  intros Hnm [k [Hk Hφ]]. exists k. split. lia. exact Hφ.
Qed.

Lemma LeadsTo_trans (n m : nat) (φ ψ χ : Rtl.sig Prop) :
  LeadsTo n φ ψ -> LeadsTo m ψ χ -> LeadsTo (n + m) φ χ.
Proof.
  intros H1 H2 k Hφk.
  destruct (H1 k Hφk) as [j1 [[Hk_j1 Hj1_kn] Hψ_j1]].
  destruct (H2 j1 Hψ_j1) as [j2 [[Hj1_j2 Hj2_j1m] Hχ_j2]].
  exists j2. split.
  - split. lia. lia.
  - exact Hχ_j2.
Qed.
```

**Tests:** The four proofs above (verified). Confirm `dune build` green.

**Docs:** rocqdoc comment on each new law (one line: the statement + its use).

**Spec:**
- Add the four lemmas to `src/Arch/Ltl.v` (after `BAlways_conj`, before
  `Next_Always`), using the verified proofs above.
- `Ltl.v` already `Require Import`s `Stdlib.Arith.PeanoNat` +
  `Stdlib.micromega.Lia`; `Nat.leb_le` / `Compare_dec.leb_correct` are in
  `Stdlib.Arith.PeanoNat` (no new import needed — confirm with `Locate`).
- Commit `feat(77-S2): extend the Ltl law set (induction-friendly laws)`.

### S3 — Rename LtlPoC → LtlCu + clean up the header `[done]` 73130ae (+95ee9a6 import cleanup)

**Code:** Rename `src/Arch/LtlPoC.v` → `src/Arch/LtlCu.v` (`git mv`), rename the
module `MakeLtlPoC` → `MakeLtlCu`, and rewrite the module header to drop the
"proof-of-concept / spike" framing in favor of a stable module header (per the
`add-theory` skill): single responsibility (the compute unit's temporal laws as
LTL, discharged by delegation), place in the `docs/design.md` layout (top of the
compute-unit stack, above `Ltl` + `MakeComputeUnit`), and the D1–D5 design
decisions that apply to it. Update the internal cross-references (`LtlPoC` →
`LtlCu`) in the header and any comments.

**Tests:** No proof changes — the 4 lemmas (`tr_S`, `ltl_inv_preservation`,
`ltl_unit_progress`, `ltl_alloc12_range`) are unchanged. Confirm `dune build` +
`dune build @doc` green.

**Docs:** The rewritten module header (rocqdoc). Confirm `dune build @doc`
renders without error and no stale `LtlPoC` references remain
(`grep -rn LtlPoC src/` must be empty).

**Spec:**
- `git mv src/Arch/LtlPoC.v src/Arch/LtlCu.v`.
- Rename `Module MakeLtlPoC` → `Module MakeLtlCu` and the matching `End
  MakeLtlPoC.` → `End MakeLtlCu.`.
- Rewrite the header comment block (lines 1–24 of the current `LtlPoC.v`):
  replace the PoC/spike framing with a stable module header. Keep the
  layering + scope content, re-framed as the module's standing responsibility.
- Commit `feat(77-S3): rename LtlPoC to LtlCu (stable module name)`.

## Design Notes (discovered during planning)

### B5 LTL statements are blocked on the status refinement

The deferred B5 properties (#21) that are most LTL-native — **status-stability /
terminal-absorption** (property 7: the status cell has the form
`in_progress^k · T^ω`) and **empty-stack-on-success** (property 5) — **cannot be
meaningfully stated-and-proved in this tree yet**:

- The `cu_status` type (`ComputeUnit.v`) has all five constructors
  (`CuIdle | CuReducing | CuSucceeded | CuOom | CuNoRule`), but the `status`
  projection (`Core.v`, line 102) is a **placeholder** that only ever returns
  `CuIdle` or `CuReducing`. The terminal statuses are unreachable, so any LTL
  property of the form "if `status = CuSucceeded` then …" is **vacuously true**
  in the current model — proving it now has no value.
- `ap_height` (the active-pairs stack height, `Memory.v`) exists but is a field
  of the `Memory` record; extracting it from the composite state `t`
  (`Ctrl.cu_state`) requires a projection chain not yet exposed.

**Remaining work (lands with #21 / the status-refinement task):** once the
terminal statuses are reachable via a real `status` projection and `ap_height`
is exposed from `t`, state `status_stability` and `success_stack_empty` in LTL
(as `Always` / `Until` properties over the `status` waveform) and prove them.
The `Ltl` layer is ready to express them; this task deliberately does not fake
vacuous proofs.

### Stdlib quirks (Rocq 9.3) that shaped the S2 proofs

Field notes from grounding the S2 law proofs — these cost real iteration and
will recur for any bounded-LTL proof in this tree:

- **`Nat.leb` returns `bool`, not `nat`.** `Nat.leb k n : bool` (written
  `k <=? n`). Comparing it to a `nat` literal (`Nat.leb k n = 1`) is ill-typed
  ("The term 1 has type nat while it is expected to have type bool"). The spec
  lemmas are `Nat.leb_le : (n <=? m) = true <-> n <= m` and
  `Compare_dec.leb_correct : n <= m -> (n <=? m) = true` (there is **no**
  `Nat.leb_correct` and **no** `Nat.le_S_n` in this Stdlib).
- **`lia` cannot prove disjunctions of the form `k <= n \/ k = S n`.** It fails
  with the misleading error "The term S n has type nat while it is expected to
  have type Prop". Workaround: case-split on the **bool** `Nat.leb k n`
  (`destruct (Nat.leb k n) eqn:Hleb`) and let `lia` prove only simple
  (in)equalities in each branch.
- **`lia` does not auto-use the bool `Nat.leb` spec.** Feed it explicitly:
  true-branch via `apply (Nat.leb_le k n). exact Hleb.`; false-branch by
  deriving `~(k <= n)` via contradiction (`intro Hkn. apply
  Compare_dec.leb_correct in Hkn. rewrite Hkn in Hleb. discriminate Hleb.`) and
  then `lia` proves the resulting equality.
- **Chained comparison desugaring.** `k <= j <= k + n` is `(k <= j /\ j <= k +
  n)`, so destructing `exists j, k <= j <= k + n /\ ψ j` needs the nested
  pattern `[j [[Hlo Hhi] Hψ]]` (a flat `[j [Hlo [Hhi Hψ]]]` fails with
  "Unable to find an instance for the variable k").
- **`omega` is not available** in this Stdlib (the import
  `Stdlib.micromega.Omega` does not resolve); use `lia`.
