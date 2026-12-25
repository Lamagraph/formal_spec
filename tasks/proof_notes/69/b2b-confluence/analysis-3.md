# Proof Structure Analysis — B.2b: confluence (lens: Structure)

## Statement

Exact Rocq signatures to be proved (module `MakeMath (M : NetSig)`,
`src/INet/MakeMath.v`):

**Target (statement UNCHANGED — only the proof is replaced):**
```coq
Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
    (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
  { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
```

**New intermediate lemma (the key addition of this route):**
```coq
Lemma strong_confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
    (H1 : step_star_iso N N1) (H2 : M.step N N2) :
  { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
```
(one side a `step_star_iso`, the other a single `M.step` — the standard
"strong confluence" / strong Church–Rosser property.)

**Trivial helper (new):**
```coq
Lemma star_len_zero_is_refl (N P : M.Net) (H : step_star N P) :
  star_len N P H = 0 -> H = step_star_refl N.
```

Where (local to `MakeMath.v`, lines 72–88):
```coq
Inductive step_star : M.Net -> M.Net -> Type :=
| step_star_refl : forall N, step_star N N
| step_star_cons : forall N N' P, M.step N N' -> step_star N' P -> step_star N P.
Definition step_star_iso (N1 N2 : M.Net) : Type :=
  { P : M.Net & step_star N1 P * M.net_iso P N2 }.
```

Unpacked: *if `N1` and `N2` are each reachable from `N` by a finite step
sequence up to renaming (`M.net_iso`), then `N1` and `N2` have a common
reduct up to renaming.* Church–Rosser for the quotient relation
`step_star_iso` (= `step_star` modulo `net_iso`).

## Landscape

All in `src/INet/MakeMath.v` unless noted; `M.*` = `NetSig` axioms
(`src/INet/NetSig.v`).

**Reachability / iso helpers (all Qed, lines 72–287) — REUSED as-is:**
- `step_star` (72), `step_star_iso` (87) — the reachability notions.
- `step_star_pres_wf` (177) — `step_star` preserves `well_formed`
  (from `M.step_pres_wf`).
- `star_iso_source` (188) — `step_star_iso` carries wf source→target
  (from `step_star_pres_wf` + `M.net_iso_pres_wf`).
- `step_star_iso_compat_source` (203) — `N ≅ N1` and `N →* P`
  (plain `step_star`) ⇒ `step_star_iso N1 P`. Needs `well_formed N`.
  **The workhorse for threading an iso past a star derivation.**
- `step_star_trans` (226) — `step_star` transitivity.
- `step_star_iso_trans` (238) — `step_star_iso` transitivity. Needs
  `well_formed N1` (the source). **The workhorse for chaining
  `step_star_iso` segments.**
- `nf_no_step` (271), `nf_reachable_is_self` (281) — consumed by
  `nf_unique`, not by `confluence`.

**The one-step diamond (Qed) — REUSED as-is:**
- `diamond` (297): `M.step N N1 -> M.step N N2 ->
  { P & step_star_iso N1 P * step_star_iso N2 P }`. Confirmed the
  one-step peak property: two `M.step`s from `N` reach a common reduct
  `P` where **each side is `step_star_iso` (0-or-more steps, up to iso)** —
  NOT "exactly the commuting double-splice". In the same-pair and
  swapped-pair subcases the common reduct is `N1` itself (0 steps on both
  sides, up to iso); in the disjoint subcase it is the double-splice
  (exactly 1 step on each side). So the bound is "≤ 1 step per side".
- `pair_disjoint_full` (105), `active_pairs_trichotomy` (147) — the
  same/swapped/disjoint case split behind `diamond` (via
  `M.pair_case_exists`).

**The bounded diamond (Qed, lines 405–526) — REUSED as-is, currently DEAD CODE:**
- `star_len` (409, Fixpoint) — number of steps in a `step_star` derivation.
- `dia_side` (418, Record) — `{ ds_Q; ds_Hs : step_star N1 (ds_Q);
  ds_iso : M.net_iso (ds_Q) U; ds_bound : star_len N1 (ds_Q) (ds_Hs) <= 1 }`,
  i.e. "N1 reaches U by ≤ 1 step, up to iso".
- `diamond_bounded` (431): `M.step N N1 -> M.step N N2 ->
  { U & sigT (fun _ : dia_side N1 U => dia_side N2 U) }`. The one-step
  diamond with the witness length made explicit (≤ 1 step per side).
  **Grep-confirmed: referenced only by its own definition/doc — it is not
  used by the current `confluence` proof.** It was built for exactly this
  route and then bypassed when the parallel-moves route was chosen. Its doc
  comment (lines 427–430, "makes the confluence double induction on the sum
  of the two `step_star` lengths go through") is stale/misleading and should
  be rewritten to describe its actual role (the local→strong bridge).

**Parallel-moves machinery (lines 535–970) — BECOMES UNNECESSARY (delete):**
`pair_disjoint_from_list` (535), `par_move` (555), `step_is_par_move` (570),
`par_move_to_star` (583), `par_move_disjoint_from_spliced` (607, **the
unsound one** — the re-mint collision falsifies it), `par_move_iso_transport`
(647), `par_move_step_slide` (693), `par_move_merge` (808),
`step_star_to_par_move` (939). Grep-confirmed: used only inside
`MakeMath.v`'s current `confluence` proof (992–995); `ListNet.v` inherits
them opaquely via `Include MakeMath LN` (582) and no other module names
them. Deleting them removes ~400 lines including the unsound invariant.

**`M.laws` available (NetSig.v) — the new route needs NO new ones.**
`diamond_bounded` (the only net-structure lemma the new route leans on)
already discharges over: `M.step_decomp`, `M.pair_case_exists`,
`M.fires_deterministic`, `M.fires_swapped_symmetric`,
`M.orientation_symmetric_swap`, `M.splice_pres_pair`,
`M.splice_pres_fires`, `M.splice_wf`, `M.step_commuting`, `M.step_intro`,
`M.step_iso_compat_l`, `M.net_iso_{refl,sym,trans,pres_wf}`,
`M.step_pres_wf`. The new lemmas (`star_len_zero_is_refl`,
`strong_confluence`, new `confluence` proof) use **no `M.law` directly** —
only `diamond_bounded` + the existing helpers above.

## Proposed proof structure

### Why this route breaks the circularity the prior analysis hit

The prior B.2b structure analysis (B.2b/analysis-3.md) correctly proved the
*direct* double induction on the two `step_star` derivations circular: in the
`cons`/`cons` case the diamond hands back a common reduct `u` of the two
intermediate nets `N1'`, `N2'`, and extending `u` out to `N1`/`N2` requires
reconciling `N1'` vs `N2'` — itself a confluence instance at the original
source. It then rejected sum/lexicographic measures for that *same* direct
strategy (unbounded glue) and adopted parallel moves.

The **strong-confluence intermediate** is a different strategy that the prior
analysis did not consider, and it is non-circular:

1. **`strong_confluence` (SC)** is proved by a *single* induction on ONE
   `step_star` derivation (the star side). In the `cons` case
   (`N → N1'`, `N1' →* P1`) the **bounded** diamond is applied to the peak
   (`N → N1'`, `N → N2`), giving `u` with `N1' →*~ u` and `N2 →*~ u`, each
   **≤ 1 step**. The ≤ 1 bound is what the unbounded diamond lacks: it lets
   us case-split `N1' →*~ u` into (a) `N1' → u` (1 step) or (b) `N1' = u`
   (0 steps). In (a) the induction hypothesis (SC at `N1'`, for the strictly
   shorter derivation `N1' →* P1`) closes the peak (`P1` vs `u`); in (b) the
   case splits on `N2`'s ≤ 1 step to `u` and closes by transitivity /
   `step_star_iso_compat_source`. The recursive call is always on a
   **strictly shorter** derivation — no unbounded glue, no circularity.
2. **`confluence`** is then proved by a *single* induction on ONE
   `step_star` derivation (the `H2` side). In the `cons` case
   (`N → N2'`, `N2' →* P2`) SC is applied to (`N →*~ N1`, `N → N2'`) giving
   `u` with `N1 →*~ u` and `N2' →*~ u`; the induction hypothesis
   (confluence at `N2'`, for the strictly shorter `N2' →* P2`) closes
   (`P2` vs `u`); `N1 →*~ u →*~ P` and `N2 ≅ P2 →*~ P` finish it. SC is a
   *separate lemma* (not an IH), so applying it is not circular; the IH is a
   strictly smaller instance.

The cross-branch reconciliation (`N1` vs `N2'`) is done by SC; the
within-branch reconciliation (`P2` vs `u`, both from `N2'`) is done by the
IH at the *intermediate* net `N2'` — a smaller instance, not the original.
That is the precise sense in which the circularity is broken.

### Lemma decomposition (ordered)

1. **`star_len_zero_is_refl`** (NEW, helper)
   ```coq
   Lemma star_len_zero_is_refl (N P : M.Net) (H : step_star N P) :
     star_len N P H = 0 -> H = step_star_refl N.
   ```
   Justification: needed to case-split a `dia_side` witness on its ≤ 1-step
   bound (0 steps ⇒ the derivation is `refl`). M.laws: none (pure
   `step_star` inversion + `lia`).

2. **`strong_confluence`** (NEW, the key lemma)
   ```coq
   Lemma strong_confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
       (H1 : step_star_iso N N1) (H2 : M.step N N2) :
     { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
   ```
   Justification: the strong Church–Rosser property; lifts the one-step
   diamond to "star vs step". Proof: `destruct H1 as [P1 [Hss1 Hiso1]]`;
   induction on `Hss1 : step_star N P1`.
   - Base (`P1 = N`): `N1 ≅ N`; take `P = N2`; `step_star_iso N1 N2` by
     `step_star_iso_compat_source` (from `Hiso1` + the step `H2`),
     `step_star_iso N2 N2` by refl.
   - Cons (`N → N1'`, `N1' →* P1`): `diamond_bounded N N1' N2 Hstep H2`
     gives `U` with `dia_side N1' U` and `dia_side N2 U`. Case-split
     `ds_Hs : step_star N1' Q1` (bound ≤ 1):
     - `Q1` is 1 step from `N1'` (`N1' → Q1`): IH (SC at `N1'`, step
       `N1' → Q1`) gives common reduct `W` of `P1` and `Q1`; then
       `N2 →*~ Q2 ≅ U ≅ Q1 →*~ W`, so `N2 →*~ W`; and `N1 ≅ P1 →*~ W`.
     - `Q1 = N1'` (0 steps, by `star_len_zero_is_refl`): `U ≅ N1'`;
       case-split `N2`'s ≤ 1 step to `Q2 ≅ U`: if `N2 = Q2` then
       `N2 ≅ N1' →* P1 ≅ N1`, take `P = P1`; if `N2 → Q2` then
       `N2 →* P1` (through `N1'`), take `P = P1`.
   M.laws: none directly (via `diamond_bounded` + helpers
   `step_star_iso_trans`, `step_star_iso_compat_source`,
   `step_star_pres_wf`, `star_iso_source`, `M.net_iso_pres_wf`,
   `M.step_pres_wf`, `M.net_iso_{refl,sym,trans}`).

3. **`confluence`** (EXISTING theorem, statement unchanged, proof REPLACED)
   ```coq
   Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
       (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
     { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
   ```
   Justification: Church–Rosser. Proof: `destruct H2 as [P2 [Hss2 Hiso2]]`;
   induction on `Hss2 : step_star N P2`.
   - Base (`P2 = N`): `N2 ≅ N`; take `P = N1`; `step_star_iso N1 N1` by
     refl; `step_star_iso N2 N1` by "iso ⇒ star_iso" (`{ N2 & refl *
     net_iso N2 N }`) + `step_star_iso_trans` with `H1`.
   - Cons (`N → N2'`, `N2' →* P2`): `strong_confluence N N1 N2' Hwf H1
     Hstep` gives `U` with `N1 →*~ U` and `N2' →*~ U`; IH (confluence at
     `N2'`, for `N2' →* P2`, applied to `X = U`) gives `P` with
     `P2 →*~ P` and `U →*~ P`; then `N1 →*~ U →*~ P`
     (`step_star_iso_trans`) and `N2 ≅ P2 →*~ P` ("iso ⇒ star_iso" +
     `step_star_iso_trans`).
   M.laws: none directly (via `strong_confluence` + the same helpers).

**"iso ⇒ star_iso" micro-step** (no lemma needed, inline):
`M.net_iso N M` ⇒ `step_star_iso N M` by `existT _ N (step_star_refl N,
Hiso)` — the zero-step-up-to-iso inhabitant. Used repeatedly to convert an
iso into a `step_star_iso` segment for `step_star_iso_trans`.

### Dependency graph

```
star_len (def, EXISTS) ──┐
                         ├──> dia_side (def, EXISTS) ──> diamond_bounded (Lemma, EXISTS, Qed)
                         │                                                    │
star_len_zero_is_refl (NEW, trivial) ─────────────────────────────────────────┤
                                                                               │
step_star_iso_trans / step_star_iso_compat_source /                            │
step_star_pres_wf / star_iso_source / M.net_iso_* / M.step_pres_wf (EXISTS) ───┤
                                                                               ▼
                                                                    strong_confluence (NEW)
                                                                               │
                                                                               ▼
                                                                    confluence (proof REPLACED)
                                                                               │
                                                                               ▼
                                                                    nf_unique (EXISTS, unchanged)
```

### Independence marking (parallelizable groups)

- **Group A** — `star_len_zero_is_refl`: independent of everything; trivial;
  prove first (or in parallel with Group B's exploration).
- **Group B** — `strong_confluence`: depends on `diamond_bounded` (exists),
  Group A, and the existing helpers. The only substantial new proof.
- **Group C** — `confluence` proof replacement + deletion of the
  parallel-moves machinery + doc-comment updates: depends on Group B.

Groups A and B are largely independent (A is a one-liner B needs); B and C
are sequential. Realistically **one worker** does A → B → C in order (B is
the only non-trivial piece; C is a short proof plus deletion).

### Strategy per lemma

- **`star_len_zero_is_refl`**: `induction H; simpl; [lia | contradiction]`
  (or `inversion H; lia`). Tactic family: `induction`, `simpl`, `lia`.
- **`strong_confluence`**: `destruct H1`; `induction Hss1`; in the cons case
  `destruct (M.diamond_bounded ...)` — i.e. `destruct (diamond_bounded N N1'
  N2 Hstep H2) as [U [D1 D2]]`; then `destruct (proj_2 D1) as [Q1 [Hs1
  [iso1 bound1]]]` (the `dia_side` fields); `destruct Hs1` and use `bound1`
  + `star_len_zero_is_refl` + `lia` to kill the ≥ 2-step subcase; close each
  surviving case with the IH / `step_star_iso_trans` /
  `step_star_iso_compat_source` / inline "iso ⇒ star_iso". Thread
  `well_formed` via `M.step_pres_wf`, `step_star_pres_wf`,
  `M.net_iso_pres_wf`, `star_iso_source`. Tactic family: `destruct`,
  `induction`, `assert`, `refine (existT ...)`, `lia`.
- **`confluence` (new proof)**: `destruct H2`; `induction Hss2`; base by
  inline "iso ⇒ star_iso" + `step_star_iso_trans`; cons case:
  `destruct (strong_confluence N N1 N2' Hwf H1 Hstep) as [U [HU1 HU2']]`;
  `destruct (IH U HU2') as [P [HP2 HUP]]`; close with two
  `step_star_iso_trans` (one of them preceded by the inline "iso ⇒
  star_iso" for `N2 ≅ P2`). Tactic family: `destruct`, `induction`,
  `refine (existT ...)`, `exact`.

### Complexity comparison vs. the current parallel-moves route

| | Current (parallel moves) | This route (SC) |
|---|---|---|
| New/kept lemmas | `par_move` + 8 supporting lemmas (~10 items, ~400 lines) | 1 trivial helper + 1 lemma (`strong_confluence`) + replaced proof |
| Hardest proof | `par_move_merge` / `par_move_step_slide` (set-sized commutation, standardization; ~100+ lines each) | `strong_confluence` (single induction + ≤ 1-step case split + iso threading) |
| Soundness | `par_move_disjoint_from_spliced` **false** (re-mint collision) | rests on `diamond_bounded` (already Qed) + trivial helper |
| `M.laws` needed | incl. `splice_ids_dead`, `splice_kills_pair`, `splice_iso_compat`, `net_iso_pres_{active_pair,fires}` (the "permanently dead" cluster) | **none new**; the permanently-dead cluster becomes unused by the math core |
| Dead code after | — | `star_len`/`dia_side`/`diamond_bounded` go from dead to live |

Net: ~9 lemmas/definitions deleted, ~2 added. Strictly smaller surface, and
the unsound invariant disappears with the machinery.

## Risks and open questions

1. **Modulo-`net_iso` threading is the main (but manageable) complication.**
   `step_star_iso` is a sigma-type, not an inductive: every induction must
   first `destruct` the sig into (`step_star` derivation, `net_iso` witness)
   and induct on the derivation. Chaining segments needs
   `step_star_iso_trans`, which demands `well_formed` of the *source* of each
   segment — wf must be threaded at every junction (`step_star_pres_wf`,
   `star_iso_source`, `M.net_iso_pres_wf`, `M.step_pres_wf`). Converting an
   iso into a star-iso segment is the inline "iso ⇒ star_iso"
   (`{ N & refl * iso }`). None of this can *break* the argument (all the
   needed compat/trans/wf lemmas already exist and are Qed), but it is the
   bulk of the proof-writing effort and the likely source of grind.
2. **The ≤ 1-step case split is the delicate logical step.** It relies on
   `diamond_bounded`'s `ds_bound : star_len ... <= 1` plus
   `star_len_zero_is_refl` to reduce a `step_star` derivation of length ≤ 1
   to `refl` or `cons _ _ _ _ (step_star_refl _)`. If the worker tries to
   avoid the helper by `inversion`-ing the bound directly, expect minor
   friction; the helper makes it mechanical.
3. **`diamond_bounded`'s disjoint subcase gives exactly 1 step per side, the
   same/swapped subcases 0** — the case split in `strong_confluence` must
   handle the *mix* (side 1 at 0 steps while side 2 is at 1 step, and vice
   versa). The sketch above covers all four combinations; a worker who
   assumes "both sides have the same bound shape" will get stuck in the
   mixed cases.
4. **No SN is available** (design decision: SN is an open conjecture, false
   for the general model) — Newman's lemma remains off the table. This route
   is SN-free (the bounded diamond, not termination, controls the measure),
   so that constraint is respected. Do not "strengthen" the conclusion to a
   common *normal form*.
5. **Doc drift.** `diamond_bounded`'s doc comment (lines 425–430) and the
   module header (lines 27–44) describe the parallel-moves argument as the
   confluence proof; both must be rewritten when the proof is replaced.
   `NetSig.v` doc comments referencing `par_move` (lines 142, 201, 319) and
   the "permanently dead" laws (`splice_kills_pair` 188, `splice_ids_dead`
   228, `splice_iso_compat` 324, `net_iso_pres_active_pair` 352,
   `net_iso_pres_fires` 364) become orphaned by the math core — decide with
   the parent whether to keep those laws in the interface (other future
   theorems may use them) or prune them.
6. **Open question for the parent:** keep `diamond` (unbounded) alongside
   `diamond_bounded`? `diamond` is the user-facing one-step statement and is
   trivially derived from `diamond_bounded` (drop the bound); keeping both is
   cheap and documents the unbounded property. Recommend keeping.

## Recommendation

Top-3 recommended next steps:

1. **Prototype `strong_confluence` in a rocq-mcp session** (worktree, per the
   Worker protocol): `destruct H1`, `induction Hss1`, cons case via
   `diamond_bounded` + the ≤ 1-step case split. This is the only
   non-trivial new proof; if its mixed 0/1-step cases resist two approach
   families, trigger Phase-3 global analysis on that goal.
2. **On success, replace the `confluence` proof** (single induction on the
   `H2` derivation, applying `strong_confluence` + IH) and verify
   `nf_unique` still checks (statement unchanged, so it should).
3. **Delete the parallel-moves machinery** (`pair_disjoint_from_list`,
   `par_move`, `step_is_par_move`, `par_move_to_star`,
   `par_move_disjoint_from_spliced`, `par_move_iso_transport`,
   `par_move_step_slide`, `par_move_merge`, `step_star_to_par_move`),
   rewrite the stale doc comments (module header, `diamond_bounded`,
   `star_len`), and gate on `dune build`. Confirm with the parent whether the
   now-orphaned `NetSig` "permanently dead" laws stay in the interface.
