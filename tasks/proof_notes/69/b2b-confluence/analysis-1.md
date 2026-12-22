# Proof Structure Analysis — B.2b: confluence (lens: Infrastructure)

Re-analysis after the finding that the parallel-moves machinery is UNSOUND
(`par_move_disjoint_from_spliced` is FALSE — a later mark pair can re-mint an id
an earlier pair deleted, because `par_move` fires its mark in SEQUENCE). This
report answers the Infrastructure question: **what already exists to prove
confluence WITHOUT the parallel-moves machinery, and how do we build on it?**

Headline: **the needed infrastructure already exists and is currently dead
code.** `diamond_bounded` (MakeMath.v:431) is the *bounded* one-step diamond —
the common reduct is reached in **at most one step** on each side (up to iso).
That bound is exactly the hypothesis that lets the standard
"one-step-diamond ⇒ confluence" (peak-lemma) induction go through **without
termination and without parallel moves**. Only two new lemmas are required:
the peak lemma and the confluence theorem itself.

## Statement
- Exact Rocq signature(s) to be proved (in module `MakeMath (M : NetSig)`):
  ```coq
  Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
      (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  ```
  where the local definitions (MakeMath.v:72-88) are:
  ```coq
  Inductive step_star : M.Net -> M.Net -> Type :=
  | step_star_refl : forall N, step_star N N
  | step_star_cons : forall N N' P, M.step N N' -> step_star N' P -> step_star N P.
  Definition step_star_iso (N1 N2 : M.Net) : Type :=
    { P : M.Net & step_star N1 P * M.net_iso P N2 }.
  ```
  The reduction is **modulo `net_iso`** (reachability is `step_star_iso`, not
  bare `step_star`): the concrete `step_star` is not closed under target-iso in
  the zero-step case, so the diamond/confluence are stated "up to renaming".

## Landscape
Relevant existing lemmas/definitions/invariants (name, module, one-line relevance).

**MakeMath.v (target module) — the reusable core (all `Qed`):**
- `step_star` (inductive, `Type`-sorted, :72) — reflexive-transitive closure of
  `M.step`; `Type`-sorted so it eliminates into the `Type`-sorted sig goal.
- `step_star_iso` (def, `Type`-sorted, :87) — `{ P & step_star N1 P * M.net_iso P N2 }`;
  the "reachability up to renaming" notion in the statement.
- `star_len` (fixpoint, :409) — number of steps in a `step_star` derivation; the
  measure that makes the bound in `dia_side` checkable.
- `dia_side` (record, :418) — one side of the bounded diamond: `ds_Q`,
  `ds_Hs : step_star N1 (ds_Q)`, `ds_iso : M.net_iso (ds_Q) U`,
  `ds_bound : star_len N1 (ds_Q) (ds_Hs) <= 1`. **The `<= 1` bound is the load-bearing
  hypothesis of the whole standard route.**
- `diamond` (theorem, :297) — the one-step diamond = **local confluence**:
  `M.step N N1 -> M.step N N2 -> { P & step_star_iso N1 P * step_star_iso N2 P }`.
  Star-closure (unbounded). Sufficient to *state* the peak but NOT to close the
  peak-lemma induction (see below).
- `diamond_bounded` (lemma, :431) — the **bounded** one-step diamond:
  `M.step N N1 -> M.step N N2 -> { U & sigT (fun _ : dia_side N1 U => dia_side N2 U) }`.
  The common reduct `U` is reached from `N1` and `N2` in **at most one step each**
  (up to iso). **Currently DEAD CODE — defined but referenced nowhere** (grep over
  `src/` shows only its own definition/doc). This is the ready-made building block
  the standard route needs; the parallel-moves machinery was built instead and is
  now known unsound.
- `step_star_pres_wf` (:177), `star_iso_source` (:188),
  `step_star_iso_compat_source` (:203), `step_star_trans` (:226),
  `step_star_iso_trans` (:238) — the **modulo-iso repackaging layer**, all already
  proved. `step_star_iso_trans` (transitivity of `step_star_iso`) and
  `step_star_iso_compat_source` (transfer a strict star across a source iso) are the
  two workhorses the peak lemma / confluence repackaging needs.
- `nf_no_step` (:271), `nf_reachable_is_self` (:281) — normal-form helpers (used by
  `nf_unique`, already proved from `confluence`).

**NetSig.v (the interface) — the axioms the proof may use (`M.<law>`):**
- `step_commuting` (:255) — **IS exposed in the interface** (lifted from
  `LamaGraph.INet.Commutation.step_commuting`): the two double-splices of disjoint
  pairs are isomorphic. This is the law the diamond's disjoint subcase uses, and it
  is available to the functor as `M.step_commuting`. (Answers the task's question:
  it is NOT concrete-only.)
- `step_decomp` (:284), `step_intro` (:295), `step_iso_compat_l` (:309),
  `step_pres_wf` (:152) — step decomposition/introduction/source-iso/wf.
- `pair_case_exists` (:272) — the `Type`-sorted trichotomy (same/swapped/disjoint)
  witness the diamond case-splits on.
- `fires_deterministic` (:376), `fires_swapped_symmetric` (:385),
  `orientation_symmetric_swap` (:393) — close the same/swapped subcases.
- `splice_pres_pair` (:174), `splice_pres_fires` (:403), `splice_wf` (:243) — the
  disjoint subcase: a disjoint pair stays active/firing after the other splice.
- `net_iso_refl` (:335), `net_iso_sym` (:337), `net_iso_trans` (:339),
  `net_iso_pres_wf` (:346) — the iso equivalence + wf-preservation (needed to
  well-form the nets the isos are built on).
- NOT needed by the standard route (used only by the unsound parallel-moves
  machinery): `splice_kills_pair` (:188), `splice_ids_dead` (:228),
  `splice_reachable` (:203), `is_active_pair_has_agents` (:146),
  `splice_iso_compat` (:324), `net_iso_pres_active_pair` (:352),
  `net_iso_pres_fires` (:364), `step_preserves_pair` (:161). **The standard route
  needs a strictly smaller law set than the parallel-moves route.**

**Concrete modules (context, not used by the functor):**
- `Commutation.step_commuting` (Commutation.v:11181) — a `Definition` (a `net_iso`
  witness) resting on `sc_wl_block` (Commutation.v:11127, `Admitted`, the live gap
  of #59 S4). So the *concrete* one-step commutation is not fully proved; this does
  NOT block the *interface* proof (MakeMath uses the axiom `M.step_commuting`,
  discharged by the `ListNet` instance), but the concrete instantiation inherits the
  admit until `sc_wl_block` is discharged.
- `ListNet.v` — 2 `Admitted` (lines 324 `splice_preserves_killing`, 540): the
  concrete discharges of the killing laws the parallel-moves route leaned on.
- `Step.v` — concrete support lemmas (`step_star_trans`, `step_star_iso`,
  `active_pairs_trichotomy`, `pair_disjoint_full`, `star_iso_source`, ...); none is
  a confluence/peak theorem. No concrete Church-Rosser proof exists to lift.

## Proposed proof structure

**Verdict: the existing helpers ARE sufficient — no new interface law, no
parallel moves.** The standard rewriting-theory result is
"one-step diamond (bounded) ⇒ confluence", proved via the **peak lemma**. The
crux is the *bound*: a plain one-step diamond (`diamond`, star-closure) is only
*local confluence*, and local confluence does **not** imply confluence without
termination (Newman's lemma). But `diamond_bounded` closes each side in **≤ 1
step**, and that bound is exactly what makes the peak-lemma induction go through:
in the inductive step the bounded diamond produces a common reduct reached in ≤ 1
step from the intermediate net, so the leftover peak is either 0-step (closed
directly) or 1-step + star (the induction hypothesis). No termination, no marks, no
residuals.

**Lemma decomposition (name, statement, one-line justification each):**

1. **`diamond_bounded`** — ALREADY PRESENT (MakeMath.v:431), no work.
   ```coq
   Lemma diamond_bounded (N N1 N2 : M.Net) (H1 : M.step N N1) (H2 : M.step N N2) :
     { U : M.Net & sigT (fun _ : dia_side N1 U => dia_side N2 U) }.
   ```
   Justification: the bounded one-step diamond; the common reduct is reached in ≤ 1
   step on each side (up to iso). **M.laws used:** `step_decomp`,
   `pair_case_exists`, `fires_deterministic`, `fires_swapped_symmetric`,
   `orientation_symmetric_swap`, `splice_pres_pair`, `splice_pres_fires`,
   `step_commuting`, `step_iso_compat_l`, `splice_wf`, `step_intro`,
   `step_pres_wf`, `net_iso_refl/sym/trans`. (Same law set as `diamond`.)

2. **`peak_lemma`** — THE CORE (new). One step + a star derivation from the same
   source have a common reduct (up to iso).
   ```coq
   Lemma peak_lemma (N P : M.Net) (Hwf : M.well_formed N)
       (Hss : step_star N P) :
     forall (N1 : M.Net), M.step N N1 ->
       { Q : M.Net & step_star_iso N1 Q * step_star_iso P Q }.
   ```
   Justification: the standard peak lemma, stated with the one-step target `N1` as a
   trailing parameter so the induction on `Hss` generalizes it (the IH is then
   `forall N1', M.step N' N1' -> { Q & step_star_iso N1' Q * step_star_iso P Q }`,
   anchored at the intermediate `N'`). **M.laws used:** `diamond_bounded` (the
   bounded diamond), `step_star_iso_trans`, `step_star_iso_compat_source`,
   `step_star_pres_wf`, `step_pres_wf`, `net_iso_refl/sym/trans`,
   `net_iso_pres_wf`. (No `splice_*`/`fires_*`/`step_commuting` directly — those are
   all inside `diamond_bounded`.)

3. **`confluence`** — the target (new proof, statement fixed as above).
   ```coq
   Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
       (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
     { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
   ```
   Justification: unpack `H1`/`H2` into strict stars `step_star N P1`/`step_star N P2`
   + isos; induct on the first star; the cons case applies `peak_lemma` to the leading
   step + the second star, then the IH to merge; repackage the common reduct into
   `step_star_iso N1 P`/`step_star_iso N2 P` via `step_star_iso_trans` +
   `step_star_iso_compat_source`. **M.laws used:** `peak_lemma`,
   `step_star_iso_trans`, `step_star_iso_compat_source`, `step_star_pres_wf`,
   `step_pres_wf`, `net_iso_refl/sym/trans`, `net_iso_pres_wf`.

**Dependency graph (which lemma depends on which):**
```
confluence
  ├─ peak_lemma                         (the only new core proof)
  │    ├─ diamond_bounded               (EXISTING, currently dead code)
  │    ├─ step_star_iso_trans           (EXISTING)
  │    ├─ step_star_iso_compat_source   (EXISTING)
  │    ├─ step_star_pres_wf             (EXISTING)
  │    └─ net_iso_* / step_pres_wf      (M.laws)
  ├─ step_star_iso_trans                (EXISTING)
  ├─ step_star_iso_compat_source        (EXISTING)
  ├─ step_star_pres_wf                  (EXISTING)
  └─ net_iso_* / step_pres_wf           (M.laws)
```
Everything under `peak_lemma` already exists; the only new proof obligations are
`peak_lemma` and `confluence`.

**Independence marking (which lemmas can be proved in parallel):**
- Effectively **serial**: `peak_lemma` → `confluence`. There is a single new core
  lemma; `confluence` is a short repackaging on top of it. (Unlike the
  parallel-moves route, there is no fan-out of bridge lemmas to parallelize.)
- If desired, the repackaging tail of `confluence` (unpacking `H1`/`H2`, the base
  case, the final `step_star_iso_trans` assembly) can be drafted independently of the
  `peak_lemma` body, since it depends only on existing helpers — but the cons case
  of `confluence` needs `peak_lemma` to be `Qed`.

**Strategy per lemma (induction / case split / tactic family):**
- `peak_lemma`: `induction Hss as [N0 | N0 N' P Hstep Hss' IH]; intros N1 H1`.
  - Base (`P = N`): take `Q = N1` — `step_star_iso N1 N1` (reflexive) and
    `step_star_iso N N1` (the single step `H1`). Tactic: `refine (existT …)`.
  - Cons (`N -> N' ->* P`): `destruct (diamond_bounded N N1 N' H1 Hstep) as [U [ds1 ds2]]`;
    project `ds1`/`ds2` to `Q1`/`Q2` with `Hs1`/`Hs2` (the ≤1-step stars) and
    `iso1`/`iso2`. Then `destruct Hs2 as [N'0 | N'0 Q2' Q2 Hstep2 _]`:
    - **0-step** (`Q2 = N'`): close directly — `step_star_iso N1 N'` (via `U`:
      `N1 ->* Q1 ≅ U ≅ N'`) and `step_star_iso N' P` (the tail `Hss'`), compose with
      `step_star_iso_trans`; take `Q = P`. No IH.
    - **1-step** (`N' -> Q2`): apply `IH Q2 Hstep2 Hss'` to get
      `{ Q & step_star_iso Q2 Q * step_star_iso P Q }`; build `step_star_iso N1 Q2`
      (via `U`), compose with `step_star_iso_trans`; take `Q`.
    Tactic family: `induction` + `destruct` (sig/record) + `assert` +
    `refine (existT …)`; `lia`/`simpl` for the `star_len <= 1` bound if a numeric
    case split is preferred over destructing `Hs2`.
- `confluence`: `destruct H1 as [P1 [Hss1 Hiso1]]`; `induction Hss1 as
  [N0 | N0 N' P0 Hstep Hss1 IH]`.
  - Base (`P1 = N`): take `P = N2` — `step_star_iso N N2` (from `H2`) and
    `step_star_iso N2 N2` (reflexive).
  - Cons (`N -> N' ->* P0`): `destruct (peak_lemma N P0 Hwf Hss1 ... )` — actually
    apply `peak_lemma` to the leading step `Hstep : M.step N N'` and the second star
    (from `H2`, re-anchored at `N`); get `{ P & step_star_iso N' P * step_star_iso N2 P }`;
    then `IH` on `Hss1` merges `step_star_iso N' P` with `step_star_iso N' P0`;
    repackage to `step_star_iso N1 P`/`step_star_iso N2 P` via `step_star_iso_trans`
    + the isos `Hiso1`/`Hiso2`. Tactic family: nested `induction` + `destruct` (sig)
    + `assert` + `refine (existT …)`.

**Why this lifts cleanly to the modulo-iso setting (the task's specific question):**
The reduction is modulo `net_iso`/`step_star_iso`, and the standard result lifts
cleanly because (a) `diamond_bounded` is *already* stated modulo iso (its witness
`U` is reached up to `net_iso`, packaged in `dia_side`), and (b) the four
repackaging lemmas the proof needs — `step_star_iso_trans`,
`step_star_iso_compat_source`, `star_iso_source`, `step_star_pres_wf` — are
*already proved* in MakeMath.v (:177-267). The peak lemma and confluence are stated
directly in `step_star_iso`, so no new iso-composition law is required. The only
iso facts used are the interface's `net_iso_refl/sym/trans/pres_wf`.

## Risks and open questions
1. **The 0-step subcase of the peak lemma is the subtle spot.** When the bounded
   diamond's `N'`-side is 0 steps (`Q2 = N'`), the induction hypothesis does NOT
   apply (it needs a step `N' -> Q2`), so the goal must be closed *directly* by
   composing `step_star_iso N1 N'` (through `U`) with the tail `step_star_iso N' P`.
   This is sound but easy to get wrong (a worker may reflexively call the IH and
   stall). Mitigation: the strategy above isolates the 0-step case as "no IH, direct
   `step_star_iso_trans`".
2. **`step_star_iso` is a sigma, not an inductive** — the induction must be on the
   *underlying* `step_star` (destructure the sigma first). Both `peak_lemma` and
   `confluence` destructure `H2`/`H1` into `(P, Hss, Hiso)` and induct on `Hss`.
   This is mechanical but a frequent source of `refine`/`existT` friction.
3. **The bound `star_len <= 1` must actually be used to justify the 0/1 case split.**
   Destructing `Hs2 : step_star N' Q2` gives `refl` (0) or `cons` (≥1); the `<= 1`
   bound guarantees the `cons` branch is a *single* step (so `Hstep2 : M.step N' Q2`
   is the IH's one-step hypothesis). If a worker forgets to invoke the bound, the
   `cons` branch could be multi-step and the IH would not type-check. The bound is
   available as `ds_bound` in `dia_side`.
4. **`diamond_bounded` is dead code today** — it has never been exercised by a
   downstream theorem. It is `Qed`, but a worker should re-verify it compiles in the
   worktree before building on it (cheap: `rocq_start` on MakeMath.v and `Print
   diamond_bounded`). If it has a latent bug, the peak lemma inherits it.
5. **Concrete instantiation still inherits the `sc_wl_block` admit** (Commutation.v:11127)
   through `M.step_commuting`, and `ListNet.v` has 2 admits (324, 540). These do not
   affect the *interface* theorem's validity but mean the concrete `ListMath`
   instantiation is not yet axiom-free. Out of scope for B.2b but worth noting.
6. **`nf_unique` is already proved from `confluence`** (MakeMath.v:1027) and becomes
   real automatically once `confluence` is `Qed` — a dependent that must keep
   checking; no separate work.

## Recommendation
Top-3 recommended next steps:
1. **Delete the parallel-moves machinery and re-prove `confluence` via the bounded
   diamond.** Concretely: remove `par_move`, `pair_disjoint_from_list`,
   `step_is_par_move`, `par_move_to_star`, `par_move_disjoint_from_spliced` (the
   unsound lemma), `par_move_iso_transport`, `par_move_step_slide`, `par_move_merge`,
   `step_star_to_par_move` (MakeMath.v:528-970), and replace the `confluence` proof
   (:985-1020) with `peak_lemma` + the repackaging. This also lets the now-unneeded
   interface laws (`splice_kills_pair`, `splice_ids_dead`, `splice_reachable`,
   `is_active_pair_has_agents`, `splice_iso_compat`, `net_iso_pres_active_pair`,
   `net_iso_pres_fires`) be dropped from `NetSig.v` in a follow-up (shrinks the
   instance's obligation surface) — but that is a separate, optional cleanup.
2. **Prove `peak_lemma` first (the single new core lemma), in a worktree, via
   rocq-mcp.** Statement and strategy are fixed above; the only real decision is the
   0-step subcase (close directly, do NOT call the IH). Prototype the
   `destruct (diamond_bounded …)` + `destruct Hs2` skeleton with `rocq_check`/
   `rocq_step_multi` before writing the full proof. Verify `diamond_bounded`
   compiles first (Risk 4).
3. **Then prove `confluence` as a short repackaging on top of `peak_lemma`**
   (unpack `H1`/`H2`, induct on the first star, cons case = `peak_lemma` + IH +
   `step_star_iso_trans`). This is mechanical from existing helpers and can be
   drafted immediately once `peak_lemma` is `Qed`, de-risking integration. Confirm
   `nf_unique` still checks afterward.
