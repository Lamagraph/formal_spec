# Proof Structure Analysis — B.2b: confluence (lens: Design gaps)

## VERDICT (design gaps)

**The `NetSig` interface is NOT sufficient to prove `confluence` by the
parallel-moves / standardization argument. A law is MISSING.**

The missing law is **`splice_iso_compat`** — *splicing is compatible with
isomorphism of the source net* (the single-splice analogue of
`M.step_commuting`). It is required to **compose the pairwise
`M.step_commuting` into the set-sized commutation** ("one step commutes with
the simultaneous firing of a set of disjoint pairs, up to renaming"), which is
the core of the parallel-moves argument. The pairwise `M.step_commuting` +
`M.splice_pres_fires` + `M.step_iso_compat_l` do **NOT** suffice: each pairwise
commutation changes the base net, and chaining them requires relating splices
at *different* base nets — exactly what `splice_iso_compat` provides and the
current interface lacks.

**Candidate missing axiom** (exact Rocq signature, to be added to `NetSig`):

```coq
(* Splicing is compatible with isomorphism of the SOURCE net: splicing [N1] at
   ([a],[b]) with [r] is isomorphic to splicing the isomorphic net [N2] at the
   images of ([a],[b]) under the iso, with [r]. The single-splice analogue of
   [step_commuting]; it is what lets the pairwise [step_commuting] be composed
   into the set-sized commutation the parallel-moves confluence argument needs.
   Lifted from LamaGraph.INet.Rewrite.raw_splice_iso_compat. *)
Axiom splice_iso_compat :
  forall (N1 N2 : Net) (Hiso : net_iso N1 N2) (a b : id) (r : Rule)
    (Hwf : well_formed N1)
    (Hap : is_active_pair N1 a b),
    net_iso (splice N1 a b r)
            (splice N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b) r).
```

- **One-line justification:** without it, the n-fold commutation
  `net_iso (splice (... (splice N a b r1) c1 d1 r1') ...) (splice (... (splice N c1 d1 r1') ...) a b r1)`
  cannot be built from the pairwise `step_commuting` (each composition step
  must slide an iso past a further splice, i.e. transport a splice across a
  source-iso).
- **Concrete discharger (ListNet instance):**
  `LamaGraph.INet.Rewrite.raw_splice_iso_compat` (Rewrite.v:2699), whose
  section variables are `(Y X : Net) (H : net_iso Y X) (a b : nat) (r : Rule)
  (Ha : has_agent Y a) (Hb : has_agent Y b) (HwfY : well_formed Y)` and whose
  conclusion is `net_iso (raw_splice Y a b r) (raw_splice X (ni_map H a)
  (ni_map H b) r)`. The interface's `is_active_pair N1 a b` premise is a
  faithful proxy for the concrete `has_agent Y a` / `has_agent Y b` (an active
  pair implies both agents exist), and is always available in the commutation
  argument (every splice is at an active pair).
- **Concrete-layer caveat:** `raw_splice_iso_compat` is currently established
  **modulo two admitted local lemmas** — `wire_block_iso` (Rewrite.v:2475,
  `Admitted` at 2633) and `resolve_ho_Some_has_agent` (Rewrite.v:2046,
  `Admitted` at 2054) — which S4 is discharging. So even after adding the
  axiom, the concrete instance is not fully proved until S4 completes. (Same
  status as `M.step_commuting`, whose concrete witness
  `Commutation.step_commuting` rests on the admitted `sc_wl_block`,
  Commutation.v:11127.)

**Secondary design gap (formulation, not a law):** the interface cannot
express *"a set of disjoint pairs."* The parallel-moves argument must
(introduce a `par_move` = simultaneous firing of a set of disjoint pairs and)
(drive confluence by a well-founded merge weight that counts pending
pair-firings). Both require quantifying over / counting the pairs fired by a
derivation, but `M.step_star` carries no record of *which* pairs were fired,
and the interface has no list/set type. This is a separate gap from
`splice_iso_compat` and needs its own design decision (see Risks #2).

---

## Statement
- Exact Rocq signature(s) to be proved (in module `MakeMath (M : NetSig)`):
  ```coq
  Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
      (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  ```
  with the local definitions:
  ```coq
  Inductive step_star : M.Net -> M.Net -> Type :=
  | step_star_refl : forall N, step_star N N
  | step_star_cons : forall N N' P, M.step N N' -> step_star N' P -> step_star N P.
  Definition step_star_iso (N1 N2 : M.Net) : Type :=
    { P : M.Net & step_star N1 P * M.net_iso P N2 }.
  ```

## Landscape
Relevant existing lemmas/definitions/invariants (name, module, one-line relevance).

**MakeMath.v (target) — all `Qed` except `confluence` (`Admitted`):**
- `diamond` — the one-step diamond (two steps from `N` have a common reduct up
  to iso). The 1-vs-1 base case; its disjoint subcase is exactly one
  application of `M.step_commuting`. The set-sized commutation is its
  generalization.
- `step_star_iso_compat_source`, `step_star_iso_trans`, `step_star_trans`,
  `step_star_pres_wf`, `star_iso_source` — the repackaging layer (strict-star
  ↔ star-iso, wf bookkeeping). All `Qed`; reusable as-is.
- `active_pairs_trichotomy`, `pair_disjoint_full` — the same/swapped/disjoint
  case split behind `diamond`; reused by the set-sized commutation.
- `nf_no_step`, `nf_reachable_is_self` — consumed by `nf_unique` (already
  proved from `confluence`).

**NetSig.v (the interface) — the 19 axioms, grouped by role:**
- *Iso equivalence:* `net_iso_refl`, `net_iso_sym`, `net_iso_trans`,
  `net_iso_pres_wf`.
- *Step decomposition / introduction / compat:* `step_decomp`, `step_intro`,
  `step_iso_compat_l`, `step_pres_wf`.
- *Pair structure:* `pair_disjoint`, `is_active_pair_sym`, `pair_case_exists`.
- *Disjoint-pair preservation:* `splice_pres_pair`, `splice_pres_fires`,
  `step_preserves_pair`, `splice_wf`.
- *Commutation:* `step_commuting` (**pairwise** only — the single-splice
  commutation is absent; see verdict).
- *Rule determinism / orientation:* `fires_deterministic`,
  `fires_swapped_symmetric`, `orientation_symmetric_swap`.
- **Absent (the gap):** any law of the form
  `net_iso N1 N2 -> net_iso (splice N1 a b r) (splice N2 (iso_map … a)
  (iso_map … b) r)` — i.e. `splice_iso_compat`. The nearest neighbours,
  `step_preserves_pair` (transports a *disjoint* pair across a *step*-iso) and
  `step_iso_compat_l` (transports a *step* across a source-iso but does not pin
  down the transported pair), do **not** supply it (see Risks #1 for the
  non-derivability argument).

**Concrete counterparts (consistency + dischargers):**
- `LamaGraph.INet.Rewrite.raw_splice_iso_compat` (Rewrite.v:2699) — the
  concrete `splice_iso_compat`; the discharger for the candidate axiom.
  Currently modulo two admits (S4).
- `LamaGraph.INet.Rewrite.step_iso_compat_l` (Rewrite.v:2719) — *uses*
  `raw_splice_iso_compat` internally (line 2734); confirms the concrete model
  has the law but the interface exposes only the derived `step_iso_compat_l`,
  not the primitive.
- `LamaGraph.INet.Commutation.step_commuting` (Commutation.v:11181) — the
  concrete pairwise commutation (discharger for `M.step_commuting`); currently
  modulo the admitted `sc_wl_block` (Commutation.v:11127, S4).
- `LamaGraph.INet.Step.step_star` / `step_star_iso` (Step.v:131–179) —
  definitionally identical to the MakeMath versions.
- `src/LambdaCalculus/Huet/Confluence.v` — the structural template
  (`parallel_moves` + `strip_lemma_r/l` + `lemma1/2`); concrete-syntax, not
  liftable, but confirms the argument shape.

## Proposed proof structure
(The structure below is the parallel-moves / standardization shape. It is
included to make the *dependency on the missing law* explicit: every route to
`confluence` funnels through the set-sized commutation, which needs
`splice_iso_compat`.)

**Lemma decomposition (name, statement, one-line justification each):**

1. **`splice_iso_compat`** (NEW AXIOM — the missing law; see verdict for the
   exact signature). Justification: the single-splice commutation; required to
   compose pairwise `M.step_commuting` into the set-sized commutation.
   **BLOCKS the proof if not added to `NetSig`.**
2. **`multisplice_commute`** (the set-sized commutation; new lemma):
   ```coq
   Lemma multisplice_commute (N : M.Net) (Hwf : M.well_formed N)
       (a b : M.id) (r1 : M.Rule) (Hap_ab : M.is_active_pair N a b)
       (Hf1 : M.fires N a b r1)
       (c d : M.id) (r2 : M.Rule) (Hap_cd : M.is_active_pair N c d)
       (Hf2 : M.fires N c d r2)
       (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d) :
     { P : M.Net & M.step (M.splice N a b r1) P * M.step (M.splice N c d r2) P
        * M.net_iso (M.splice (M.splice N a b r1) c d r2)
                    (M.splice (M.splice N c d r2) a b r1) }.
   ```
   (For the binary case this is `diamond`'s disjoint subcase; the *n*-ary
   generalization — moving `(a,b)` past a whole disjoint set — is what needs
   `splice_iso_compat` to iterate.) Justification: the set-sized commutation
   the parallel-moves argument drives on.
3. **`step_par_commute`** (one step commutes with a parallel move; new lemma):
   `M.step N N1` + `par N P` ⇒ `∃ N2 P2, par N1 N2 * M.step P P2 *
   M.net_iso N2 P2`. Justification: the peak/commutation lemma; the
   set-sized generalization of `diamond`. Depends on `multisplice_commute`
   (hence on `splice_iso_compat`).
4. **`par_confl`** (confluence of one parallel move; new lemma):
   `par N N1` + `par N N2` ⇒ common reduct up to iso. Justification: the
   Huet `parallel_moves` lemma; case-splits on the fired pairs via
   `active_pairs_trichotomy`, uses `multisplice_commute` in the disjoint
   subcase.
5. **`step_star_peak`** (the peak lemma; new lemma):
   ```coq
   Lemma step_star_peak (N N1 P2 : M.Net) (Hwf : M.well_formed N)
       (H1 : M.step N N1) (H2 : step_star_iso N P2) :
     { P : M.Net & step_star_iso N1 P * step_star_iso P2 P }.
   ```
   Justification: one step + a star derivation from the same source have a
   common reduct; the core the `confluence` reduces to. Proved from
   `step_par_commute` + the standardization bridge (or directly by
   well-founded induction on a merge weight).
6. **`confluence`** (the target; new proof, statement fixed): from
   `step_star_peak` + the repackaging layer (`step_star_iso_compat_source`,
   `step_star_iso_trans`). Justification: double induction on the two strict
   `step_star` derivations, each cons case reducing to `step_star_peak`.

**Dependency graph (which lemma depends on which):**
```
confluence
  └─ step_star_peak
       └─ step_par_commute
            └─ multisplice_commute  ◄── M.step_commuting (pairwise, existing)
                 │                       M.splice_pres_fires / M.splice_pres_pair (existing)
                 │                       M.step_iso_compat_l (existing)
                 └── splice_iso_compat   (NEW AXIOM — MISSING; blocks everything above)
  ├─ step_star_iso_compat_source / step_star_iso_trans / step_star_trans  (existing)
  └─ step_star_pres_wf / star_iso_source                                  (existing)
(par_confl is an alternative core to step_par_commute in the Huet shape;
 both depend on multisplice_commute, hence on splice_iso_compat.)
```

**Independence marking (which lemmas can be proved in parallel):**
- `splice_iso_compat` is an axiom (no proof) — it must be *added* first;
  everything downstream is blocked on it.
- Once the axiom exists, `multisplice_commute` (binary = `diamond`'s disjoint
  case, already `Qed`) and the repackaging layer are independent and parallel.
- `step_par_commute` / `par_confl` are independent of each other (both depend
  only on `multisplice_commute` + existing axioms) — parallel.
- `step_star_peak` depends on `step_par_commute` (serial after it).
- `confluence` depends on `step_star_peak` (serial, last).

**Strategy per lemma (induction / case split / tactic family):**
- `splice_iso_compat`: axiom (discharged concretely by
  `raw_splice_iso_compat`); no proof in MakeMath.
- `multisplice_commute` (binary): case split on `M.pair_case_exists`
  (same/swapped/disjoint); disjoint subcase = `M.step_commuting` +
  `M.splice_pres_fires` + `M.step_intro` (this is `diamond`'s disjoint case,
  already `Qed`). The n-ary iteration: induction on the set size, composing
  pairwise commutations with `M.net_iso_trans` **and `splice_iso_compat`** to
  slide each iso past the remaining splices. Tactic family: `destruct` /
  `induction` + `assert` + `refine (existT …)`.
- `step_par_commute`: case split on the trichotomy of the single step's pair
  vs each pair in the parallel set; disjoint subcase via
  `multisplice_commute`. Tactic family: `destruct (M.step_decomp …)` +
  `destruct (M.pair_case_exists …)` + `refine (existT …)`.
- `par_confl`: induction on the pair of parallel derivations (flat, so
  non-circular); trichotomy case split; disjoint subcase via
  `multisplice_commute`. Tactic family: nested `destruct` + `assert` +
  `refine (existT …)`.
- `step_star_peak`: well-founded induction on a merge weight (total pending
  firings) — **requires tracking the fired pairs (see Risks #2)**; or from
  `step_par_commute` + a standardization bridge. Tactic family:
  `well_founded_induction` / custom measure + `destruct` (sig) + `assert` +
  `refine (existT …)`.
- `confluence`: double `induction` on the two `step_star` derivations; base
  trivial; cons via `step_star_peak` + `step_star_iso_trans`. Tactic family:
  nested `induction` + `destruct` (sig) + `assert` + `refine (existT …)`.

## Risks and open questions

**RISK #1 (PRIMARY — the design gap): the interface is missing
`splice_iso_compat`; the pairwise `M.step_commuting` does NOT compose into the
set-sized commutation without it.**
- *Why the pairwise law is insufficient:* the set-sized commutation
  `net_iso (splice (... (splice N a b r1) c1 d1 r1') ...) (splice (... (splice N c1 d1 r1') ...) a b r1)`
  is a braid of pairwise commutations. Each pairwise `M.step_commuting` moves
  `(a,b)` past *one* S-pair **at a fixed base net**. After one such move the
  base net has changed, so the next move is at a *different* base net; relating
  the two base nets' splices requires
  `net_iso X Y -> net_iso (splice X c d r) (splice Y (iso_map c) (iso_map d) r)`
  — i.e. `splice_iso_compat`. Concretely, for n=2, moving `(a,b)` past `(c1,d1)`
  gives `splice (splice N a b r1) c1 d1 r1' ~ splice (splice N c1 d1 r1') a b r1`;
  to then move `(a,b)` past `(c2,d2)` one must slide that iso past the
  `(c2,d2)`-splice, which is exactly `splice_iso_compat`. No ordering of the
  pairwise commutations avoids this (checked for n=2 explicitly).
- *Not derivable from the existing axioms:* attempting to derive it from
  `M.step_iso_compat_l` + `M.step_intro` + `M.step_decomp` +
  `M.fires_deterministic` fails: `step_iso_compat_l` gives a step
  `N2 -> (splice N1 a b r)`, and `step_decomp` yields *some* pair `(c',d')`
  firing *some* rule `r'` in `N2` with `net_iso (splice N2 c' d' r') (splice N1 a b r)`
  — but nothing pins `c' = iso_map a` / `d' = iso_map b` / `r' = r`
  (`fires_deterministic` only equates rules for the *same physical pair*, and
  we don't know `(c',d')` is that pair). So the specific iso
  `net_iso (splice N1 a b r) (splice N2 (iso_map a) (iso_map b) r)` is not
  obtainable. `M.step_preserves_pair` is likewise insufficient (it transports a
  *disjoint* pair across a *step*-iso, not a splice across a source-iso).
- *Faithful and dischargable:* the concrete model HAS the law
  (`raw_splice_iso_compat`, Rewrite.v:2699), so the ListNet instance can
  discharge the candidate axiom — but only once S4 discharges the two admits
  it currently rests on (`wire_block_iso`, `resolve_ho_Some_has_agent`).

**RISK #2 (SECONDARY — formulation gap): the interface cannot express "a set
of disjoint pairs," which the parallel-moves argument needs.**
- The suspected route (per the task and the MakeMath.v:400–404 comment) is:
  "introduce a `par_move` = simultaneous firing of a set of disjoint pairs;
  prove one step commutes with a parallel move; drive confluence by a
  well-founded merge weight." Both the `par_move` definition and the merge
  weight quantify over / count the *pairs fired by a derivation*. But
  `M.step_star` carries no record of which pairs were fired, and the interface
  has no list/set type (by design — it is representation-independent). So
  `par_move` and the weight are **not expressible over the current
  interface**, independent of `splice_iso_compat`.
- This is a *separate* design decision from RISK #1: even after adding
  `splice_iso_compat`, the worker still cannot state `par_move` / the weight
  without either (a) extending the interface with a finite-set/sequence type
  over `M.id` (a representation leak — flag), or (b) finding a formulation of
  the peak lemma that avoids naming the fired-pair set (e.g. a well-founded
  measure defined directly on the two `step_star` derivations — but no such
  measure is known that decreases under the merge without counting pairs).
- *Open question for the parent:* is the intended S4 development expected to
  extend `NetSig` (contradicting the B.2b "interface is FIXED" constraint), or
  is there a known pair-set-free formulation of the peak lemma? If the former,
  the B.2b constraint must be relaxed; if the latter, it should be recorded in
  the Proof Plan before dispatch.

**RISK #3 (concrete-layer admits):** the concrete dischargers for the two
commutation laws are not yet fully proved: `raw_splice_iso_compat` rests on
admitted `wire_block_iso` (Rewrite.v:2633) + `resolve_ho_Some_has_agent`
(Rewrite.v:2054); `Commutation.step_commuting` rests on admitted `sc_wl_block`
(Commutation.v:11127). All are "being discharged in S4." So the *interface*
proof (MakeMath) can be completed once `splice_iso_compat` is added, but the
*concrete instantiation* (`Module ListMath := MakeMath ListNet`) inherits
these admits until S4 completes. This does not block the interface proof but
means the end-to-end (concrete) confluence is not yet axiom-free.

**RISK #4 (layering):** `MakeMath.v` is the correct home for the confluence
proof (representation-independent math core; the theorem is stated over the
interface so the fill-in is a single effort). The missing law belongs in
`NetSig.v` (an axiom the instance discharges), and the proof in `MakeMath.v`.
The layering risk is RISK #2: the proof may need concrete (set-of-pairs /
weight) facts the interface cannot express, which would force either an
interface extension (representation leak) or a reformulation. No other
concreteness leak was found: every *law* the argument needs is either present
or is the single candidate `splice_iso_compat` (which lifts cleanly from a
concrete lemma).

**Alternative formulations assessed (task question 2):**
- **(a) Parallel step + confluence of parallel steps + standardization (Huet
  shape, `src/LambdaCalculus/Huet/Confluence.v`):** most faithful to
  interaction-net semantics; the endorsed route. **Needs `splice_iso_compat`
  (RISK #1) AND a way to express the fired-pair set / weight (RISK #2).** The
  concrete instance can discharge `splice_iso_compat`
  (`raw_splice_iso_compat`); the set/weight expressibility is the open item.
- **(b) Residual relation:** residuals (which pairs survive a splice) are
  *partially* expressible — `M.splice_pres_pair` / `M.step_preserves_pair`
  give the residual of a disjoint pair (the same pair, at the same /
  `iso_map`-transported ids). But the full residual confluence argument still
  needs the set-sized commutation to show residuals commute, so it **does not
  avoid `splice_iso_compat`**. It also still needs to track the residual set
  (RISK #2). Not a workaround.
- **(c) A different reachability notion** (e.g. a "flat" / all-at-once
  reduction): changes the semantics (less faithful to the step-based model)
  and still needs the commutation law to relate flat and sequential reduction.
  Not recommended.
- **Conclusion:** no alternative formulation avoids the missing
  `splice_iso_compat`; (a) is the faithful route and is blocked on RISK #1
  (and RISK #2 for the set/weight).

## Recommendation
Top-3 recommended next steps:

1. **ESCALATE the missing law `splice_iso_compat` as a design gap (the
   verdict).** The interface is **NOT sufficient**: the pairwise
   `M.step_commuting` + `M.splice_pres_fires` + `M.step_iso_compat_l` do not
   compose into the set-sized commutation the parallel-moves argument requires.
   Per the B.2b constraint ("interface is FIXED … if a law is missing the
   worker must report Blocked"), the worker must report **Blocked (missing
   infrastructure)** carrying the exact candidate axiom (stated in the VERDICT
   block) and its concrete discharger
   (`LamaGraph.INet.Rewrite.raw_splice_iso_compat`, Rewrite.v:2699). The parent
   then decides: add the axiom to `NetSig.v` (a design decision) and re-dispatch,
   or revise the plan. Do **not** weaken the `confluence` statement and do
   **not** edit `NetSig.v` silently.

2. **Resolve the "set of disjoint pairs" expressibility question (RISK #2)
   before dispatch.** Determine whether the intended S4 development extends
   `NetSig` with a finite-set/sequence type over `M.id` (a representation
   leak to flag) or uses a pair-set-free formulation of the peak lemma / merge
   weight. Record the decision in the Proof Plan. If the interface must be
   extended, the B.2b "interface is FIXED" constraint must be explicitly
   relaxed by the parent — this is a second, independent design gap from
   RISK #1.

3. **De-risk the integration by drafting the repackaging layer now.** The
   `confluence`-from-`step_star_peak` repackaging
   (`step_star_iso_compat_source` + `step_star_iso_trans` + the double
   induction) is mechanical from existing `Qed` helpers and can be drafted
   immediately (it does not depend on the missing law). This isolates the
   blocked core (`step_star_peak` / `multisplice_commute` /
   `splice_iso_compat`) from the integrable periphery, so that once the parent
   resolves RISK #1 (and #2) the remaining work is a single, well-scoped
   fill-in. Also note for the parent: the concrete dischargers
   (`raw_splice_iso_compat`, `Commutation.step_commuting`) are currently
   modulo S4 admits (RISK #3), so the end-to-end concrete confluence is not
   axiom-free until S4 completes — sequence B.2b accordingly.
