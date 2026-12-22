# Proof Structure Analysis — B.2b: confluence (lens: Statement audit)

## Statement
Exact Rocq signature to be proved (module `MakeMath (M : NetSig)`):

```coq
Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
    (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
  { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
```

where (local to `MakeMath.v`):
```coq
Inductive step_star : M.Net -> M.Net -> Type :=
| step_star_refl : forall N, step_star N N
| step_star_cons : forall N N' P, M.step N N' -> step_star N' P -> step_star N P.
Definition step_star_iso (N1 N2 : M.Net) : Type :=
  { P : M.Net & step_star N1 P * M.net_iso P N2 }.
```

Unpacked, the statement is: *if `N1` and `N2` are each reachable from `N` by a
finite step sequence up to renaming (`net_iso`), then `N1` and `N2` have a
common reduct up to renaming.* This is the Church–Rosser (confluence) property
of the quotient relation `step_star_iso` (= `step_star` modulo `net_iso`).

## Landscape
Relevant existing lemmas/definitions/invariants (all in `src/INet/MakeMath.v`
unless noted; `M.*` = `NetSig` axioms in `src/INet/NetSig.v`):

- `step_star` / `step_star_iso` / `is_normal_form` (MakeMath) — the interface
  reachability / normal-form notions. `step_star_iso` is the "reachable up to
  renaming" relation the theorem is stated over.
- `diamond` (MakeMath, **Qed**) — the one-step special case:
  `M.step N N1 -> M.step N N2 -> { P & step_star_iso N1 P * step_star_iso N2 P }`.
  Identical conclusion to `confluence`; the base case of the confluence argument.
- `step_star_pres_wf` (MakeMath, Qed) — `step_star` preserves `well_formed`
  forward. Used to derive well-formedness of every intermediate net from `Hwf`.
- `star_iso_source` (MakeMath, Qed) — `step_star_iso N1 N2` + `well_formed N1`
  ⇒ `well_formed N2`. Derives `well_formed N1`/`N2` from `H1`/`H2` + `Hwf`.
- `step_star_iso_compat_source` (MakeMath, Qed) — transfers a `step_star`
  derivation across a SOURCE iso, up to renaming. The key "re-align the source"
  primitive the confluence proof needs.
- `step_star_trans` / `step_star_iso_trans` (MakeMath, Qed) — transitivity of
  the two reachability relations (the latter needs `well_formed` of the source).
- `nf_no_step` / `nf_reachable_is_self` (MakeMath, Qed) — a normal form has no
  outgoing step / the only net reachable from it is itself. Consumed by
  `nf_unique`.
- `active_pairs_trichotomy` / `pair_disjoint_full` (MakeMath, Qed) — two active
  pairs in a well-formed net are same / swapped / fully disjoint. The case split
  behind `diamond`.
- `M.step_commuting` (NetSig axiom) — the two double-splices of DISJOINT pairs
  are isomorphic. The core commutation principle the multi-step argument needs.
- `M.splice_pres_pair` / `M.step_preserves_pair` / `M.splice_pres_fires`
  (NetSig axioms) — reducing one pair preserves / keeps firing every disjoint
  pair. Lets a step be extended past a disjoint reduction.
- `M.step_iso_compat_l` / `M.net_iso_{refl,sym,trans,pres_wf}` /
  `M.step_decomp` / `M.step_intro` / `M.fires_deterministic` /
  `M.fires_swapped_symmetric` / `M.orientation_symmetric_swap` (NetSig axioms) —
  iso compatibility, iso equivalence, step decomposition/introduction, rule
  determinism, and the swapped-orientation bridge.
- Concrete counterparts (consistency reference): `LamaGraph.INet.Step.step_star`
  / `step_star_iso` (`src/INet/Step.v` lines 131–179) — **identical** definitions
  to the interface versions (modulo the `A`/`S` parameters). `Rewrite.v`
  `step_iso_compat_l` / `step_star_iso_tail` / `step_star_iso_trans` are the
  concrete analogues of the MakeMath helpers.

## Proposed proof structure
(My lens is the statement audit; the structure below is the correct
*parallel-moves / standardization* shape the statement invites. It is provided
so the parent can sanity-check that the statement is the right target for it —
the circularity notes in `MakeMath.v` lines 390–407 already rule out the naive
double induction.)

Lemma decomposition:
- `par_move` (new definition) — `N ⇓ P`: `P` is obtained from `N` by
  simultaneously firing a set of pairwise-disjoint active pairs. Justification:
  the standard non-circular confluence argument for interaction nets is stated
  over parallel moves; it is the relation that makes "one step commutes with a
  reduction" well-founded.
- `step_par_commute` (peak/commutation lemma) — `M.step N N1` + `N ⇓ P` ⇒
  `∃ N2 P2, N1 ⇓ N2 * P -> P2 * net_iso N2 P2` (up to renaming). Justification:
  this is the diamond generalized from "one step vs one step" to "one step vs a
  parallel move"; it is proved by the same trichotomy case split as `diamond`
  (same / swapped / disjoint), using `M.step_commuting` + `M.splice_pres_fires`
  + `M.step_iso_compat_l` for the disjoint case.
- `star_is_par_star` — `step_star N P` ⇒ `(⇓)* N P`. Justification: a single
  step is a parallel move of a 1-element set; iterate.
- `confluence` — from `step_par_commute` + `star_is_par_star`, interleave the
  two `step_star_iso` derivations (a well-founded weight = total number of
  pending pair-firings strictly decreases under each merge) to a common reduct
  up to renaming. Justification: the standardization argument; non-circular
  because the weight, not a sub-confluence instance, drives the induction.

Dependency graph:
`par_move` ← `step_par_commute` ← `star_is_par_star` ← `confluence`.
(`diamond` is a corollary of / shares the case-split machinery with
`step_par_commute` and can be reused as the 1-vs-1 base.)

Independence marking:
- `par_move` (definition) is independent and can be written first.
- `step_par_commute` depends only on `par_move` + the `diamond` case-split
  machinery + `M` axioms — independent of `star_is_par_star`.
- `star_is_par_star` depends only on `par_move` — independent of
  `step_par_commute`.
- So `step_par_commute` and `star_is_par_star` can be proved in **parallel**;
  `confluence` is the dependent finale.

Strategy per lemma:
- `par_move`: definition only (no proof) — an inductive / a `sig` bundling a set
  of disjoint pairs + the resulting net + the isomorphism witness.
- `step_par_commute`: case split on the trichotomy of the single step's pair vs
  each pair in the parallel set (same / swapped / disjoint); build the merged
  net and the closing `net_iso` via `M.step_commuting` /
  `M.orientation_symmetric_swap` / `M.net_iso_trans`. Tactic family:
  `destruct (M.step_decomp …)`, `destruct (M.pair_case_exists …)`, `refine
  (existT …)`.
- `star_is_par_star`: induction on the `step_star` derivation; each cons step is
  a 1-element parallel move. Tactic family: `induction`, `refine`.
- `confluence`: well-founded induction on the merge weight (total pending
  firings); each step applies `step_par_commute` to advance one derivation past
  the other, decreasing the weight. Tactic family: `well_founded_induction` /
  a custom `Fixpoint`-style measure, `destruct` the two `step_star_iso` sigs.

## Risks and open questions

**VERDICT: the statement is CORRECT (true in the global settings).** Evidence:

1. **It is the known theorem.** Interaction nets are confluent *modulo
   renaming* (Lamping 1990). The statement is exactly that property, with
   "renaming" encoded as `M.net_iso`. No counterexample exists for a faithful
   interaction-net model.
2. **The design intends it.** `docs/design.md` (task #9, lines 122–132) states
   the deliverable is "the one-step diamond, then confluence, then unique
   normal forms, for **general rules** (RHS may contain active pairs)," via the
   disjointness/commutation argument. Lines 133–142 confirm **strong
   normalization is NOT assumed** (open conjecture, false for the general
   model) — so the statement must be (and is) the SN-free CR form, not a
   "common normal form" form.
3. **The base case already holds.** `diamond` (the one-step instance) is
   `Qed` over the interface, and the build is green (`dune build` EXIT=0; the
   only `Admitted` in the INet stack is `confluence` itself). The one-step
   commutation that the S3 model defect had broken is fixed and verified.
4. **The axioms are sufficient and sound.** Every principle the multi-step
   argument needs is present as a `NetSig` axiom and each is lifted from a
   proved concrete lemma: `M.step_commuting` (disjoint pairs commute, up to
   iso), `M.splice_pres_pair` / `M.step_preserves_pair` / `M.splice_pres_fires`
   (a reduction preserves disjoint pairs), `M.step_iso_compat_l` +
   `M.net_iso_{refl,sym,trans,pres_wf}` (iso is a compatible equivalence),
   `M.step_decomp` / `M.step_intro` (step decomposition/introduction),
   `M.fires_deterministic` / `M.fires_swapped_symmetric` /
   `M.orientation_symmetric_swap` (rule determinism + swapped orientation).
   These are precisely the ingredients of the parallel-moves confluence proof.
5. **The encoding is the right notion and matches the concrete system.**
   `MakeMath.step_star_iso` is *definitionally identical* to
   `LamaGraph.INet.Step.step_star_iso` (`{ P & step_star N1 P * net_iso P N2 }`).
   It is the correct "reachable up to renaming" relation: `step_star` alone is
   **not** closed under isomorphism of its target in the zero-step case (two
   steps firing the same pair yield distinct representatives of one iso class),
   so a diamond/confluence stated with `step_star` alone would be false;
   `step_star_iso` fixes exactly that. The existential witness `P` in the
   conclusion is the right shape (a representative of the common-reduct iso
   class; both `N1` and `N2` reach it up to renaming).
6. **Consistency with `diamond` (one-step special case) — confirmed.** A single
   `M.step N N1` embeds into `step_star_iso N N1` by witnessing `P = N1` with
   `step_star_cons N N1 N1 H1 (step_star_refl N1)` +
   `M.net_iso_refl N1 (M.step_pres_wf N N1 H1)`. Substituting these for `H1`/`H2`
   makes `confluence`'s hypotheses exactly `diamond`'s, and the conclusions are
   *identical* (`{ P & step_star_iso N1 P * step_star_iso N2 P }`). The iso
   direction in `step_star_iso` (`net_iso P N2`, reduct→target) is consistent
   with how `diamond` builds its witnesses (e.g. same-pair case:
   `step_star_iso N2 N1` witnessed by `net_iso N2 N1`). No direction mismatch.
7. **`Hwf : M.well_formed N` is correctly placed and sufficient.**
   - *Sufficient:* well-formedness propagates forward along steps
     (`M.step_pres_wf` ⇒ `step_star_pres_wf`) and along isos
     (`M.net_iso_pres_wf`), so `well_formed N1`, `well_formed N2`, and every
     intermediate net in either derivation are derivable from `Hwf` + `H1`/`H2`
     (via `star_iso_source`). No extra well-formedness hypotheses on `N1`/`N2`
     are needed (adding them would be redundant, not corrective).
   - *Necessary / right place:* the `NetSig` laws the proof uses
     (`M.pair_disjoint`, `M.pair_case_exists`, `M.splice_pres_pair`,
     `M.splice_wf`, …) are all conditioned on `well_formed` of the net they act
     on, and `M.net_iso_pres_wf` takes the *source's* well-formedness as a
     premise (it does not let you derive `well_formed N` from `H1` alone). So
     the hypothesis must be supplied at the root `N`; it is in the right place.
   - *Edge cases checked:* both-zero-step (`N1 ~ N ~ N2` ⇒ join at `N1`),
     one-zero-step + one-step (transfer the step across the source iso via
     `M.step_iso_compat_l`), all close. No counterexample found by structural
     argument (same/swapped ⇒ deterministic + orientation-symmetric ⇒ isomorphic
     reducts; disjoint ⇒ `M.step_commuting` ⇒ isomorphic double-splices).

**Open questions / risks (proof-side, not statement-side):**
- **Naive double induction is circular** (documented in `MakeMath.v`
  lines 390–407): in the `step_star_cons` case the IH demands a step from the
  star's intermediate net to the single step's target, which `diamond` does not
  provide (it gives a `step_star_iso`, not a direct step). The plan's phrase
  "standard confluence-from-diamond / Tait argument" (`detailed_plan.md`
  line 775) may understate this — the correct route is the **parallel-moves /
  standardization** argument with a well-founded merge weight, which is what the
  code comment already prescribes. This is a proof-strategy issue; it does not
  affect statement correctness.
- **No SN available** ⇒ Newman's lemma is off the table; the proof must be the
  SN-free parallel-moves form. (Consistent with design.md: SN is an open
  conjecture, false for the general model.)
- **Cannot strengthen to "common normal form"** without SN. The current
  strength (common reduct up to renaming) is the maximal SN-free form and is
  exactly what `nf_unique` consumes. Do not "improve" the conclusion to a
  normal form.
- **Axiom-sufficiency for the parallel-moves lemma is the one thing to verify
  before committing to the proof shape:** in particular that
  `M.step_commuting` + `M.splice_pres_fires` + `M.step_iso_compat_l` suffice to
  show *one step commutes with the simultaneous firing of a set of disjoint
  pairs, up to renaming* (the set-sized generalization of `diamond`'s disjoint
  case). If a set-sized law is missing from `NetSig`, that is a Blocked
  (missing-infrastructure) finding — NOT a reason to weaken the statement.

## Recommendation
Top-3 recommended next steps:
1. **Keep the statement exactly as written.** It is correct: it is the
   SN-free Church–Rosser property of interaction nets modulo renaming, matches
   the concrete `Step.step_star_iso` definitionally, agrees with `diamond` on
   the one-step case, and `Hwf : well_formed N` is in the right place and
   sufficient. Do not add well-formedness on `N1`/`N2` (redundant) and do not
   change the iso direction or the conclusion shape.
2. **Prove it by the parallel-moves / standardization argument, not the naive
   double induction.** Introduce a `par_move` (simultaneous firing of disjoint
   pairs) relation, prove `step_par_commute` (one step commutes with a parallel
   move, up to renaming — the set-sized generalization of `diamond`) and
   `star_is_par_star` (in parallel), then drive `confluence` by well-founded
   induction on a merge weight. Reuse the `diamond` trichotomy case-split
   machinery and the existing helpers (`step_star_iso_compat_source`,
   `step_star_iso_trans`, `step_star_pres_wf`, `star_iso_source`).
3. **Before dispatching workers, confirm the interface is sufficient for the
   set-sized commutation lemma** (`step_par_commute`). If `NetSig` lacks a
   law needed to commute one step past a *set* of disjoint pairs (beyond the
   pairwise `M.step_commuting`), report **Blocked (missing infrastructure)**
   with the exact missing principle — per the B.2b spec, do NOT weaken the
   theorem's statement and do NOT edit `NetSig.v` silently.
