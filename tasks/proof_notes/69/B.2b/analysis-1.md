# Proof Structure Analysis — B.2b: confluence (lens: Infrastructure)

## Statement
- Exact Rocq signature(s) to be proved (in module `MakeMath (M : NetSig)`):
  ```coq
  Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
      (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
    { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
  ```
  where the local definitions are:
  ```coq
  Inductive step_star : M.Net -> M.Net -> Type :=
  | step_star_refl : forall N, step_star N N
  | step_star_cons : forall N N' P, M.step N N' -> step_star N' P -> step_star N P.
  Definition step_star_iso (N1 N2 : M.Net) : Type :=
    { P : M.Net & step_star N1 P * M.net_iso P N2 }.
  ```

## Landscape
Relevant existing lemmas/definitions/invariants (name, module, one-line relevance).

**MakeMath.v (target module) — all `Qed` except `confluence` (`Admitted`):**
- `step_star` (inductive, `Type`-sorted) — reflexive-transitive closure of `M.step`; the confluence proof inducts on it. `Type`-sorted (not `Prop`) so it can be eliminated into the `Type`-sorted sig goal.
- `step_star_iso` (definition, `Type`-sorted) — `{ P & step_star N1 P * M.net_iso P N2 }`; the "reachability up to renaming" notion in the statement. Chosen because `step_star` alone is not closed under target-iso in the zero-step case.
- `is_normal_form` (definition, `Prop`) — no active pair; used by `nf_unique` (already proved from `confluence`).
- `pair_disjoint_full` (lemma) — two *distinct* active pairs are fully disjoint (four inequalities); derived from `M.pair_disjoint` + `M.is_active_pair_sym` + `classic`.
- `active_pairs_trichotomy` (lemma) — two active pairs are same / swapped / disjoint; the case split used by `diamond` and (will be) the peak lemma.
- `step_star_pres_wf` (lemma) — `step_star` preserves well-formedness; establishes wf of intermediate nets.
- `star_iso_source` (lemma) — `step_star_iso` carries wf from source to target.
- `step_star_iso_compat_source` (lemma) — `step_star` is compatible with *source* iso: `net_iso N N1` + `step_star N P` ⇒ `step_star_iso N1 P`. **Key repackaging tool** (transfers a strict-star derivation across a source iso).
- `step_star_trans` (lemma) — `step_star` is transitive.
- `step_star_iso_trans` (lemma) — `step_star_iso` is transitive; composes star-iso derivations. **Key repackaging tool.**
- `nf_no_step` (lemma) — a normal form has no outgoing step.
- `nf_reachable_is_self` (lemma) — the only net reachable from a normal form is itself.
- `diamond` (theorem) — the one-step diamond: `M.step N N1` + `M.step N N2` ⇒ `{ P & step_star_iso N1 P * step_star_iso N2 P }`. The building block for the peak lemma. Already proved over the interface (case-splits on `M.pair_case_exists`).

**NetSig.v (the interface) — the axioms (building blocks), exact signatures:**
- `net_iso_refl : forall (N : Net), well_formed N -> net_iso N N.`
- `net_iso_sym : forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> net_iso N2 N1.`
- `net_iso_trans : forall (N1 N2 N3 : Net), net_iso N1 N2 -> net_iso N2 N3 -> net_iso N1 N3.`
- `net_iso_pres_wf : forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> well_formed N2.`
- `step_iso_compat_l : forall (N1 N2 M : Net), net_iso N1 N2 -> step N1 M -> step N2 M.`
- `step_pres_wf : forall (N N' : Net), step N N' -> well_formed N'.`
- `step_decomp : forall (N N' : Net), step N N' -> { r : Rule & { a : id & { b : id & { H : net_iso (splice N a b r) N' & well_formed N /\ is_active_pair N a b /\ fires N a b r } } } }.`
- `step_intro : forall (N N' : Net) (a b : id) (r : Rule), well_formed N -> is_active_pair N a b -> fires N a b r -> net_iso (splice N a b r) N' -> step N N'.`
- `step_commuting : forall (N : Net) (a b c d : id) (r1 r2 : Rule), well_formed N -> is_active_pair N a b -> is_active_pair N c d -> (a <> c /\ a <> d /\ b <> c /\ b <> d) -> fires N a b r1 -> fires N c d r2 -> net_iso (splice (splice N a b r1) c d r2) (splice (splice N c d r2) a b r1).`
- `splice_pres_fires : forall (N : Net) (a b c d : id) (r1 r2 : Rule), well_formed N -> is_active_pair N a b -> is_active_pair N c d -> (a <> c /\ a <> d /\ b <> c /\ b <> d) -> fires N a b r1 -> fires N c d r2 -> fires (splice N a b r1) c d r2.`
- `splice_pres_pair : forall (N : Net) (a b c d : id) (r : Rule), well_formed N -> is_active_pair N a b -> is_active_pair N c d -> (a <> c /\ a <> d /\ b <> c /\ b <> d) -> is_active_pair (splice N a b r) c d.`
- `splice_wf : forall (N : Net) (a b : id) (r : Rule), well_formed N -> is_active_pair N a b -> fires N a b r -> well_formed (splice N a b r).`
- `fires_deterministic : forall (N : Net) (a b c d : id) (r1 r2 : Rule), ((a = c /\ b = d) \/ (a = d /\ b = c)) -> fires N a b r1 -> fires N c d r2 -> r1 = r2.`
- `fires_swapped_symmetric : forall (N : Net) (a b : id) (r : Rule), fires N a b r -> fires N b a r -> orientation_symmetric r.`
- `orientation_symmetric_swap : forall (N : Net) (a b : id) (r : Rule), orientation_symmetric r -> net_iso (splice N a b r) (splice N b a r).`
- `pair_case_exists : forall (N : Net) (H : well_formed N) (a b c d : id), is_active_pair N a b -> is_active_pair N c d -> pair_case id a b c d.` (the `Type`-sorted trichotomy witness)
- `pair_disjoint : forall (N : Net) (H : well_formed N) (a b c d : id), is_active_pair N a b -> is_active_pair N c d -> a = c -> b = d.`
- `is_active_pair_sym : forall (N : Net) (a b : id), is_active_pair N a b -> is_active_pair N b a.`
- `step_preserves_pair : forall (N N' : Net) (a b c d : id) (r : Rule) (Hiso : net_iso (splice N a b r) N') (Hwf : well_formed N) (Hap_ab : is_active_pair N a b) (Hap_cd : is_active_pair N c d) (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d), is_active_pair N' (iso_map (splice N a b r) N' Hiso c) (iso_map (splice N a b r) N' Hiso d).`

**Stdlib material that helps:**
- `Stdlib.Logic.Classical` (already imported in MakeMath.v) — `classic` / `excluded_middle` for the `a = c` / `a = d` case splits (used by `active_pairs_trichotomy`, `pair_disjoint_full`, and will be used by the peak lemma).
- `sigT` / `existT` / `proj1_sig` / `proj2_sig` — manipulation of the `Type`-sorted sig goals (`step_star_iso` is a `sigT`; the proof must build `existT` witnesses and destructure `proj1_sig`/`proj2_sig`).
- `eq_sym` — symmetry of equality (used in `diamond`'s disjoint case to flip inequalities; will be needed again in the peak lemma's disjoint subcase).
- (If the parallel-moves route is taken) `Stdlib.Data.Nat` / well-founded induction — for a "weight" measure that decreases under the merge (see Risks).

## Proposed proof structure

**Verdict on sufficiency: the existing helpers are NECESSARY but NOT SUFFICIENT.** Every helper in MakeMath.v is a *support* lemma (wf-preservation, iso-transitivity, source-iso-compat, the one-step `diamond`). None of them is the **peak lemma** — the core of the Church-Rosser argument. The peak lemma is missing and is the real work. This matches the MakeMath.v:386-407 doc comment, which already diagnoses the circularity and names the fix ("the parallel-moves / standardization argument … the subject of the concrete S4 development").

**Why the naive proof is circular** (confirmed by analysis, matches MakeMath.v:391-400): the confluence reduces (by double induction on the two `step_star` derivations) to the **peak lemma** — one step + a star derivation from the same source have a common reduct. A naive induction of the peak lemma on the star derivation stalls in the `step_star_cons` case: after the `diamond` on the two steps out of the source, the leftover goal is a peak at the *intermediate* net `N'` (one step `N' -> Q` + the tail `step_star N' P2`), but the induction hypothesis is anchored at the *original* source `N`, not `N'`. Re-aligning the two divergent sources is itself a confluence instance. The double induction has the same stall.

**Lemma decomposition (name, statement, one-line justification each):**

The proof splits into (i) a *repackaging* layer (strict stars ↔ star-iso, all from existing helpers) and (ii) the *core* (the peak lemma, which needs new infrastructure).

1. **`step_star_peak`** (THE CORE — new):
   ```coq
   Lemma step_star_peak (N N1 P2 : M.Net) (Hwf : M.well_formed N)
       (H1 : M.step N N1) (H2 : step_star_iso N P2) :
     { P : M.Net & step_star_iso N1 P * step_star_iso P2 P }.
   ```
   Justification: the peak lemma — one step + a star-iso derivation from the same source have a common reduct. The `confluence` follows from it by double induction on the two `step_star` derivations (base/base trivial; cons/any reduces to `step_star_peak` + `step_star_iso_trans`). Stated with `step_star_iso` in the second hypothesis to match the `confluence`'s hypotheses and the double-induction IH's output.

2. **`confluence`** (the target — new proof, statement fixed):
   ```coq
   Theorem confluence (N N1 N2 : M.Net) (Hwf : M.well_formed N)
       (H1 : step_star_iso N N1) (H2 : step_star_iso N N2) :
     { P : M.Net & step_star_iso N1 P * step_star_iso N2 P }.
   ```
   Justification: unpack `H1`/`H2` into strict stars `step_star N P1`/`step_star N P2` + isos `net_iso P1 N1`/`net_iso P2 N2`; double-induct on the two strict stars, reducing each cons case to `step_star_peak`; repackage the common reduct `Q` into `step_star_iso N1 Q` / `step_star_iso N2 Q` via `step_star_iso_compat_source` + `step_star_iso_trans`.

**How `step_star_peak` is proved (the new infrastructure).** Two candidate routes:

- **Route A — parallel-moves / standardization (works with the FIXED interface; the MakeMath.v-endorsed route).** Introduce a *parallel step* `par N N'` (a "flat" simultaneous firing of pairwise-disjoint pairs) and prove the **parallel-moves lemma** by induction on the *pair* of parallel derivations (non-circular, because a parallel derivation is flat: decomposing it yields strictly smaller parallel derivations from the *same* source, so the IH applies). New lemmas:
  - `par` (new inductive, `Type`-sorted): a single parallel step from `N` to `N'` (simultaneous firing of pairwise-disjoint active pairs). **Challenge:** the disjointness side-condition ("the fired pairs are pairwise disjoint") is not directly expressible without tracking the fired pairs — see Risks.
  - `step_to_par : M.step N N' -> par N N'` (a single step is a parallel step).
  - `par_to_star : par N N' -> step_star N N'` (a parallel step is a star sequence).
  - `parallel_moves (N N1 N2) (Hwf) (H1 : par N N1) (H2 : par N N2) : { P & step_star_iso N1 P * step_star_iso N2 P }` (the non-circular core; case-splits on the fired pairs via `active_pairs_trichotomy`, uses `step_commuting` + `fires_deterministic` in the disjoint subcase).
  - `star_to_par_star : step_star N N' -> (par-star) N N'` (standardization: every star derivation is a sequence of parallel steps) — the hardest supporting lemma.
  - `step_star_peak` then follows from `parallel_moves` + `step_to_par` + `par_to_star` + `star_to_par_star`.

- **Route B — consumption property + set-based argument (SIMPLER, but requires an interface extension — a design decision).** Add to `NetSig`:
  ```coq
  Axiom step_consumes_pair : forall (N N' : Net) (a b : id) (r : Rule),
      net_iso (splice N a b r) N' -> ~ is_active_pair N' a b.
  ```
  (firing a pair removes its two agents, so the pair is not active in the target). Justification: this yields the **consumption property** — the pairs fired in any `step_star` derivation are pairwise disjoint (no agent is fired twice, since firing consumes its agents). With it, `confluence` is a short *set-based* argument: fire the *union* of the two derivations' fired-pair sets (a valid standard derivation, since the union is pairwise-disjoint) to get a common reduct `N3`; then `N1 ->* N3` (fire the second set minus the first, still active by iterated `splice_pres_pair`) and `N2 ->* N3` symmetrically. **Much simpler than Route A**, but it edits `NetSig.v`, which the B.2b spec forbids ("The interface is FIXED … Do NOT edit NetSig.v … report Blocked with the missing principle").

**Dependency graph (which lemma depends on which):**
```
confluence
  ├─ step_star_peak                      (the core)
  │    └─ [Route A] parallel_moves  ◄── step_commuting, active_pairs_trichotomy,
  │         │                            fires_deterministic, splice_pres_fires,
  │         │                            net_iso_* (all existing)
  │         ├─ step_to_par, par_to_star, star_to_par_star   (bridge lemmas)
  │         └─ par (new inductive)
  │    └─ [Route B] step_consumes_pair (new AXIOM) + splice_pres_pair
  │                 + a "derivation pairs are disjoint" lemma
  ├─ step_star_iso_compat_source         (existing — repackaging)
  ├─ step_star_iso_trans                 (existing — repackaging)
  ├─ step_star_pres_wf / star_iso_source (existing — wf bookkeeping)
  └─ step_star_trans                     (existing)
```

**Independence marking (which lemmas can be proved in parallel):**
- `step_to_par`, `par_to_star`, `star_to_par_star` are mutually independent (parallel).
- `parallel_moves` is independent of the bridge lemmas (depends only on existing axioms + `par`), so it can proceed in parallel with the bridge lemmas once `par` is defined.
- `step_star_peak` depends on `parallel_moves` + the bridge lemmas (serial after them).
- `confluence` depends on `step_star_peak` (serial, last).
- Under Route B, the "derivation pairs are disjoint" lemma and the set-based `confluence` are largely independent of the Route-A machinery.

**Strategy per lemma (induction / case split / tactic family):**
- `step_star_peak`: induction on the `step_star` (inside `H2 : step_star_iso N P2`). Base (`P2 = N`): trivial — take `P = N1` (reflexive star-iso on the left, the single step on the right). Cons: `step_decomp` the leading step, case-split on the two fired pairs via `active_pairs_trichotomy` / `M.pair_case_exists` (same / swapped / disjoint); same+swapped close by `fires_deterministic` (+ `orientation_symmetric_swap`) and `step_star_iso_compat_source`; disjoint delegates to the parallel-moves machinery (Route A) or the consumption property (Route B). Tactic family: `destruct`/`induction` + `assert` + `refine (existT …)`.
- `parallel_moves` (Route A): induction on the *pair* of parallel derivations; case-split on the fired pairs via `active_pairs_trichotomy`; disjoint subcase via `step_commuting` + `splice_pres_fires` + `step_intro`. Tactic family: `induction … using`/nested `destruct` + `assert` + `refine (existT …)`.
- `step_to_par` / `par_to_star` (Route A): direct — constructor / single `induction`.
- `star_to_par_star` (Route A): `induction` on the `step_star` (standardization); the crux is showing each step's fired pair is disjoint from the accumulated parallel step (consumption property, or tracked disjointness).
- `confluence`: double `induction` on the two `step_star` derivations; base/base by `step_star_refl` + `net_iso_refl`; cons/any by `step_star_peak` + `step_star_iso_trans`; repackaging via `step_star_iso_compat_source`. Tactic family: nested `induction` + `destruct` (sig) + `assert` + `refine (existT …)`.

## Risks and open questions
1. **Defining the parallel step `par` in the interface (Route A's main risk).** The disjointness side-condition ("the fired pairs in the parallel step are pairwise disjoint") is not directly expressible: `step_star` carries no record of *which* pairs were fired, and the interface exposes no set/list of ids. Options: (a) carry the fired pairs as an explicit parameter (changes `par`'s shape, ripples into every lemma); (b) define `par` as a `sigT` bundling a `step_star` witness + a disjointness proof (the disjointness proof itself needs a way to quantify over "the pairs fired in this derivation"); (c) drop the explicit `par` and prove `step_star_peak` by a *well-founded* induction on a "weight" measure (e.g. total number of fired pairs) that decreases under the merge — the MakeMath.v comment hints at this ("a well-founded 'weight' measure that decreases under the merge"). **(c) may avoid defining `par` altogether but needs a well-founded relation + the consumption property to bound the weight.**
2. **The consumption property is NOT in the interface.** It is a concrete-model fact (firing removes the two agents). It is *not* derivable from the current axioms (`splice` is a black-box parameter; nothing forces `~ is_active_pair (splice N a b r) a b`). Route B needs it as a new axiom (interface edit — forbidden by the B.2b spec, so it is an escalation / design decision). Route A *may* also need it (to bound the weight / to prove `star_to_par_star`). **Open question: is the consumption property admissible as an interface law, and does the concrete instance (B.3, `ListNet`) discharge it?** If yes, Route B is dramatically simpler and should be preferred (escalate to add the axiom). If no, Route A is mandatory.
3. **The concrete `step_commuting` rests on an `Admitted` lemma.** `LamaGraph.INet.Commutation.step_commuting` (Commutation.v:11181) is a `Definition` (a `net_iso` witness) built on `sc_wl_block` (Commutation.v:11125), which is `Admitted` ("the live gap of #59 S4"). So the *concrete* one-step commutation is not fully proved. This does **not** block the *interface* proof (MakeMath uses the axiom `M.step_commuting`, discharged by the B.3 instance), but it means the concrete S4 development is incomplete and the interface theorem's concrete instantiation will inherit the admit until `sc_wl_block` is discharged.
4. **No concrete confluence / peak / Church-Rosser proof exists to lift.** Grep over `src/INet/*.v` for `step_star_peak`, `confluence`, `peak`, `Church`, `parallel_moves`, `standardiz`, `Inductive par` finds **only comments**: Rewrite.v:2814-2832 is a header announcing the confluence development "is being re-established in S4" (no lemmas); MakeMath.v:401 mentions "parallel-moves / standardization" in a doc comment. The concrete INet modules contain only *support* lemmas (all `Qed`): `Step.v` (`step_star_trans`, `step_star_step_iso`, `step_star_step`, `atmost1_to_star_iso`, `star_to_star_iso`, `iso_to_star_iso`, `star_from_nf_is_refl`, `nf_no_step`, `step_star_pres_wf`, `star_iso_source`, `active_pairs_trichotomy`, `pair_disjoint_full`), `Rewrite.v` (`step_iso_compat_l`, `step_iso_compat_r`, `step_star_iso_tail`, `step_star_iso_trans`, `raw_splice_iso_compat`). **None is a confluence/peak theorem.** The only full Church-Rosser proof in the repo is `src/LambdaCalculus/Huet/` (`Confluence.v` `parallel_moves` + `strip_lemma_r/l` + `lemma1/2`; `Conversion.v` `Church_Rosser`), but it is concrete-syntax (marks / residuals / simulation / paving over lambda terms) and **cannot be lifted** to the representation-independent `NetSig` interface — its *structure* (parallel-moves lemma + strip lemma + `red ⊆ par_red` / `par_red ⊆ red*` bridges) is the template, not the proof.
5. **`nf_unique` is already proved from `confluence`** (MakeMath.v:419-438) and will become real automatically once `confluence` is `Qed` — no separate work, but it is a dependent that must keep checking.

## Recommendation
Top-3 recommended next steps:
1. **Resolve the consumption-property question first (decides Route A vs B).** Probe whether `~ is_active_pair (splice N a b r) a b` (or an equivalent "firing consumes the pair" law) holds in the concrete model and can be discharged by the future `ListNet` instance. If yes, **escalate to add it as a `NetSig` axiom** and take Route B (set-based argument) — it is far shorter and lower-risk. If no, commit to Route A. This is a design decision the parent must make; it is the single highest-leverage open question.
2. **Whichever route is chosen, isolate and state `step_star_peak` as the core lemma** (signature above) and prove the *repackaging* layer (`confluence` from `step_star_peak` + `step_star_iso_compat_source` + `step_star_iso_trans`) — the repackaging is mechanical from existing helpers and can be drafted immediately, de-risking the integration.
3. **For Route A, prototype the `par` definition (or the well-founded "weight" measure) in a throwaway rocq-mcp session** before committing to the full parallel-moves development, to confirm the disjointness side-condition is expressible over `NetSig` without editing the interface. If it is not expressible, fall back to the well-founded-weight formulation (which also leans on the consumption property — reinforcing step 1).
