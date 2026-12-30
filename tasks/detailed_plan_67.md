# Detailed Plan — Task #67: Lambda-calculus ↔ interaction-net round trip

**Task:** [#67](https://github.com/Lamagraph/formal_spec/issues/67)
**Branch:** `feature/59-innet-improvements` (shared worktree with hub #59, per user
instruction "parallel, same worktree, no conflicts")
**Commit scope:** `67-S<n>`
**Plan file:** `tasks/detailed_plan_67.md` (separate from #59's
`tasks/detailed_plan.md` because the two tasks run in parallel in one worktree —
documented deviation from the one-plan-file norm)

## Context (read first)

Goal: prove the IN math model is **correct** by establishing a faithful round trip
with the lambda calculus. The lambda-calculus side is the **source of truth**; the
IN side is what we validate. Two properties:

- **Round trip:** `decode (encode l) = l` (plain equality — de Bruijn indices, so
  there is **no α-equivalence** to quotient by).
- **Semantic preservation:** `lambda_nf l = decode (net_NF (encode l))` for
  normalizing `l`.

## Design decision (user-confirmed): **UNTYPED-FIRST**

The lambda side uses **Huet's `rocq-archive/lambda`** (the *pure / untyped* lambda
calculus, de Bruijn indices) as the **sole source of truth** for now. It covers
**all** examples — Church booleans/naturals, arithmetic, logic, the Y-combinator,
fib, factorial, even/odd mutual recursion — because every one of them is an untyped
de Bruijn term.

The **pi8027 STLC typed tier is DEFERRED** (see "Deferred" below): it needs
mathcomp (`ssrnat`/`seq`/`eqtype`), which is **not installable in this environment**
(the opam repo excludes mathcomp; no prebuilt `.vo`s on disk; only the foundational
SSReflect modules ship in `Stdlib.ssr`).

**Why untyped-first:**
- Huet is **plain Coq** (`Require Import Arith` → `Nat`; no mathcomp) ⇒ unblocked.
- **de Bruijn** ⇒ no α-equivalence (the round trip is plain equality).
- Huet already proves **`confluence_beta_reduction : confluence lambda red`**
  (Church–Rosser) + **uniqueness of normal forms** — exactly the metatheory the
  `net_NF` correspondence needs.
- All examples are expressible untyped, so nothing is lost by deferring the typed
  tier (only the STLC *typing* of the Church examples is deferred).

## Library: Huet `rocq-archive/lambda`

Gérard Huet, *Residual Theory in Lambda-Calculus* (INRIA Rocquencourt).
- **Terms:** de Bruijn — `Ref n / Abs / App`.
- **Reduction:** `red1` (β-step: `beta`, `abs_red`, `app_red_l`, `app_red_r`),
  `red` (transitive closure), `par_red` (parallel), `conv` (β-conversion).
- **Metatheory:** `confluence_beta_reduction : confluence lambda red` (Church–Rosser)
  + uniqueness of normal forms, proved via the Prism/Cube lemmas.
- **Era:** Coq V5.10/V6.3 (1993–99) ⇒ needs *mechanical* adaptation to Rocq 9.3
  (`simple induction` → `induction`; `trivial with arith` → `trivial`/explicit arith;
  `unfold all` → targeted `unfold`; old `Arith` API `compare`/`test`/`inleft`/`inright`/
  `pred` → `Nat.*` / `left`/`right`; `Require Import Arith` → `Require Import Nat`).
- **License:** **LGPL 2.1+** (keep per-file headers + attribution).

## The λ → IN translation

Follows `formal_spec/src/LambdaCalculus/Lambda_to_IN.md`: three agents — `a` (arity 2,
abstraction/application), `d` (arity 2, duplicator), `e` (arity 0, eraser) — six
interaction rules, inductive translation by lambda-term structure. The `(a,d,e)`
instantiation is the IN encoding of the lambda calculus (single tier now).

## Layering (new layer)

`Basics` → `INet` → **`LambdaCalculus`** → `Arch`. `LambdaCalculus` reuses `INet`
(downward) and the vendored Huet library (which sits below all project layers, like
Stdlib). `docs/design.md` module layout is updated in S2.

## Concurrency model (user-confirmed)

Two agents run in parallel in this worktree — the **lambda agent** owns
`src/LambdaCalculus/`, the **nets agent** owns `src/INet/` (finishing hub #59's S4
confluence). Disjoint files ⇒ no conflicts. When the lambda agent hits an IN-model
defect, it reports to the parent, who relays to the nets agent; the nets agent fixes
and reports back.

## Dependency on hub #59

`net_NF` (the IN normal form) is **unique** only once #59's S4 confluence is proved.
Therefore **S1–S4 and S5a (λ-side normalization theory) are independent** of #59
confluence; **S5b (λ↔IN correspondence + `sem_pres`) and S6 (examples)** require
`net_NF` uniqueness and are **blocked until #59 S4 is committed**.

**#59 S4 status (2026-12-23, post-#91):** #59's S4 concrete confluence is now
**committed** — its last admit, `sc_wl_block` (the wire-link commutation block),
was the target of #91 S15. A focused attempt (parent + 4 parallel workers)
cracked the setup but both the partition-disjointness and the crossing-bridge
reduce to a walk-level cross-resolution commutation that does not yet exist; per
task guidance `sc_wl_block` is **left `Admitted`** (flagged `KNOWN GAP` in
`Commutation.v`) and tracked by **issue #93**. Consequence for #67: S5b/S6 are
**unblocked to proceed** (the confluence is committed), but any `sem_pres` /
example that routes through `sc_wl_block` is **untrusted** until #93 is
discharged. The concrete nets produced here are the intended source of insight
for #93.

**Working strategy (user-directed):** drive S5b/S6 to produce **real net
examples** (encode a λ-term, reduce the net, decode) and use the concrete
geometry to investigate the `sc_wl_block` gap (#93). `net_NF` (the IN normal
form) does not exist yet — defining it + proving uniqueness (via the now-committed
confluence) is the first S5b piece.

## Execution order & subtask mapping

| Sub | Title | Depends on | Closes |
|-----|-------|-----------|--------|
| S1 | Vendor Huet `rocq-archive/lambda` (untyped) | — | — |
| S2 | Instantiate the IN model with `(a,d,e)` agents + 6 rules | S1 | — |
| S3 | Untyped `encode` + `decode` (Huet) | S1,S2 | [wip] encode `6941b0f`; decode def+link lemmas `5aa649f`; totality pending |
| S4 | Untyped round trip | S3 | [done] `aa8a232` |
| S5a | λ-side normalization theory | S1 | [done] `1874e9e` |
| S5b | λ↔IN correspondence + `sem_pres` | S5a, S4 + **#59 S4** | [wip] — reduction homomorphism + NF preservation + assembly |
| S6 | Examples + verification | S5b | [wip] concrete crossing/confluence witnesses `d8baa9b`; full Church/Y suite pending |

---

### S1: Vendor Huet `rocq-archive/lambda` (untyped tier)

**Code:** New dir `src/LambdaCalculus/huet/` with the `rocq-archive/lambda` sources
(`Terms.v`, `Redexes.v`, `Reduction.v`, `Substitution.v`, `Conversion.v`,
`Confluence.v`, `Cube.v`, `Marks.v`, `Residuals.v`, `Simulation.v`, `Lambda.v`,
`Test.v`). New `dune` stanza `(rocq.theory (name LamaGraph.LambdaCalculus.Huet)
(theories Stdlib))`. Adapt to Rocq 9.3 (mechanical, as listed above).
**Tests:** none — the library's confluence theorem (`confluence_beta_reduction`) is
checked by the build. A trivial `Check` of `lambda`, `red`, `confluence_beta_reduction`.
**Docs:** rocqdoc header noting the source (Gérard Huet, *Residual Theory in
Lambda-Calculus*, INRIA), the **LGPL 2.1+** license (keep per-file headers +
attribution), and that it is the **source of truth** for the round-trip.

**Spec:**
- Fetch `rocq-archive/lambda`, copy the `.v` sources into `src/LambdaCalculus/huet/`.
- Wire a `rocq.theory` stanza; make it build under Rocq 9.3.
- Record the API (`lambda` term type, `red1`/`red`, `conv`, `confluence_beta_reduction`)
  in a header comment for S3/S4.
- Also remove the now-deferred empty `src/LambdaCalculus/pi8027/` stub (typed tier
  deferred) so the tree is tidy.
- Split into S1a/S1b if adaptation is large; each leaves `dune build src/LambdaCalculus/`
  green.

### S2: Instantiate the IN model with `(a,d,e)` agents + 6 rules

**Code:** New `src/LambdaCalculus/Agents.v`. Define the label type for the three
agents (`a`, `d`, `e`), the arity function (`Ar a = 2`, `Ar d = 2`, `Ar e = 0`),
the six interaction rules as `Rule` values, and the `System` packaging them.
Update `docs/design.md` module layout to add the `LambdaCalculus/` layer.
**Tests:** Proof that the `System` satisfies `sys_valid` (each rule's RHS is
well-formed, `conn_valid` holds, LHS matches). This is the key correctness anchor:
the λ-calculus rules are a valid IN `System`.
**Docs:** rocqdoc on the `System` explaining the `(a,d,e)` encoding and mapping each
of the six rules to its λ-calculus meaning (β-reduction, duplication, erasure).
Update `docs/design.md` (module layout + a standing design decision recording the
untyped-first λ adoption: Huet `rocq-archive/lambda`, de Bruijn, confluence + unique
NF; typed tier deferred pending mathcomp).

**Spec:**
- Labels: an inductive `lam_agent` with constructors `A` (arity 2), `D` (arity 2),
  `E` (arity 0). `Ar : lam_agent -> nat`.
- The six rules from `Lambda_to_IN.md`, each as a `Rule lam_agent` with the
  appropriate `ru_conn` (the unified RHS interface). Map each rule's LHS pair and
  RHS net + connections exactly as in the md.
- `Definition lam_system : System lam_agent := mkSystem …`.
- `Lemma lam_system_valid : …` — the `sys_valid` obligation (the "equivalence to the
  reference" anchor per principle M1: the rules are a valid instantiation of the IN
  model).
- Reuse `LamaGraph.INet.Agent` (`System`, `Rule`, `conn_valid`, `sys_valid`) —
  do not re-encode.

### S3: Untyped `encode` + `decode` (Huet)

**Code:** New `src/LambdaCalculus/Encode.v` (`encode`) and `src/LambdaCalculus/Decode.v`
(`decode`).
**Tests:** `Lemma encode_wf : forall l, well_formed … (encode l)` — the encoded net is
well-formed. A small `Eval`/`Print` sanity check on `\x.x` and `\x.xx` matching the
md's examples.
**Docs:** rocqdoc on `encode`/`decode` stating the translation rules (inductive by
term structure) and the invariant (well-formedness).

**Spec:**
- `encode : Huet.lambda -> Net lam_agent` — inductive on the de Bruijn term:
  `Abs` → `a` agent; `App` → `a` agent; `Ref` (variable use) → `d` (duplicator) /
  `e` (eraser) as in the md. Closed terms only (no free vars).
- `decode : Net lam_agent -> Huet.lambda` — the inverse reading of the `(a,d,e)` net
  back to a de Bruijn term.
- Prove `encode_wf`.
- Reuse `LamaGraph.INet.Net` (`Net`, `well_formed`, `mkNet`).

### S4: Untyped round trip [done] `aa8a232`

**Code:** New `src/LambdaCalculus/RoundTrip.v`.
**Tests:** `Theorem roundtrip : forall l, decode (encode l) = l` (de Bruijn equality —
no α).
**Docs:** rocqdoc stating the round-trip theorem and that de Bruijn equality is the
right notion (no α-renaming to quotient by).

**Spec:**
- Prove `decode ∘ encode = id` (de Bruijn equality).
- Strategy: induction on the de Bruijn term; the `d`/`e` bookkeeping cancels under
  decode.
- This is the M1 equivalence lemma.

### S5a: λ-side normalization theory [done] `1874e9e`

**Code:** New `src/LambdaCalculus/SemPres.v`.
**Tests:**
- `red_from_nf : is_normal_form m -> red m n -> m = n`
- `nf_unique : forall l nf1 nf2, red l nf1 -> red l nf2 -> is_normal_form nf1 -> is_normal_form nf2 -> nf1 = nf2`
- `normalizes_of_nf : is_normal_form l -> normalizes l`
- `lambda_nf_red : forall l H, red l (lambda_nf l H)`
- `lambda_nf_nf : forall l H, is_normal_form (lambda_nf l H)`
**Docs:** rocqdoc on each definition and lemma.

**Spec:**
- Define `is_normal_form l` (no β-redex: `~ exists l', red1 l l'`) and
  `normalizes l` (∃ nf, `red l nf` ∧ `is_normal_form nf`); `lambda_nf l` for
  normalizing `l` is the unique NF (by Huet confluence).
- Prove the λ-side normalization metatheory: NFs are unique (via
  `confluence_beta_reduction`), `lambda_nf` reduces to an NF, etc.
- Purely λ-side: depends only on the Huet library (S1), not on the IN model.

### S5b: λ↔IN correspondence + `sem_pres`  **[wip]**

**Code:** Extend `src/LambdaCalculus/SemPres.v`.
**Tests:**
- `Theorem sem_pres : forall l, normalizes l -> lambda_nf l = decode (net_NF (encode l))`
  (untyped is not strongly normalizing; stated for normalizing `l`; Huet's
  `confluence_beta_reduction` gives λ-side NF uniqueness, #59 S4 gives IN-side
  `net_NF` uniqueness).
**Docs:** rocqdoc stating the theorem and the SN caveat for the untyped tier.

**Strategy (verified against the concrete geometry, 2026-12-24).** The clean
framing is **"encode commutes with normalization"**: prove
`net_NF (encode l) = encode (lambda_nf l)` *by construction*, then the round trip
gives `decode (net_NF (encode l)) = decode (encode (lambda_nf l)) = lambda_nf l`.
Because `net_NF N (H : is_normalizable N) := proj1_sig H`, constructing the
`is_normalizable (encode l)` witness as `encode (lambda_nf l)` makes the equality
hold definitionally — **no iso-invariance of `decode` is needed**.

Building blocks (in `Correspondence.v`, reusing `LamaGraph.INet.Step` + `ListMath`):
- **`LamParam` / `LamMath`** — instantiate `ListMath` over the `(a,d,e)` system:
  `Module LamParam. Definition A := lam_agent. Definition S := lam_system. End LamParam.`
  `Module LamMath := ListMath LamParam.` (gives `nf_unique`, `confluence`, …).
- **`net_NF`** — `Definition net_NF (N : Net lam_agent) (H : is_normalizable lam_agent lam_system N) : Net lam_agent := proj1_sig H.`
- **L2 `encode_pres_nf`** — `is_normal_form l -> is_normal_form (encode l)`.
  Structural: the only main-port↔main-port links in `encode l` are β-redexes
  (App.func→Abs.output). Empirically confirmed on `encode (λx. x x)` (links
  `(0,1)-(2,1),(1,2)-(2,2),(1,1)-(2,0),(0,2)-(1,0)` — no main↔main).
  **Status (2026-12-24, DONE):** All building-block lemmas proved and committed:
  `safe_ctx`, `nf_Abs`/`nf_App`, `enc_out_nonmain`, `no_active_if_port_unused`,
  `nodup_cons_fresh`, `fresh_cons`, `mk_link_nonmain_endpoint`,
  `mk_link_nonmain_pr`, `mk_link_not_both_main`, `mk_link_both_main`,
  `main_link_ends_are_agents`, `ds_net_no_main_link`, `tail_no_ds`,
  `tail_no_ds_l`, `app_tail_charge`, `app_link_disj`,
  `encode_aux_ap_implies_not_nf` (Ref+Abs+App, 0 admits),
  `encode_pres_nf` (contrapositive at top level).
- **L1 reduction homomorphism** — `red l l' -> step_star (encode l) (encode l')`,
  by induction on the `red1` derivation (Huet `red1` = `beta` + `abs_red` +
  `app_red_l` + `app_red_r`):
  - **`beta_sim`** — `step_star (encode (App (Abs M) N)) (encode (subst N M))`:
    fire `rule_a_a` (the β-redex) + the `D`/`E` interactions (the substitution).
  - **`abs_lift` / `app_lift_l` / `app_lift_r`** — a `step_star` in the sub-term's
    encoding lifts to the whole encoding (the sub-encoding is a subnet; its output
    port is free in the sub-encoding, so no firing pair is disturbed by the
    embedding link).

  **Proof strategy (2026-12-24, next session).** The contextual statement is the
  right one (the top-level `encode_sim_red1` is the `ctx = nil, k = 0` instance):

  ```coq
  Lemma encode_sim_red1_aux (M N : lambda) (ctx : list port_ref) (k : nat)
      (H : red1 M N) (Hsafe : safe_ctx ctx)
      (Hfresh : forall p, In p ctx -> fst p < k) (Hnodup : NoDup ctx)
      (Hrange : in_range M (length ctx)) :
    step_star lam_agent lam_system (enc_net (encode_aux M ctx k))
                                    (enc_net (encode_aux N ctx k)).
  ```

  **Infrastructure needed first (modularity lemmas, in `SimRed.v`):**
  1. `step_add_agent` — `step N N'` + `a` fresh in N ⇒
     `step (add_agent N a α) (add_agent N' a α)`. The fresh agent is not part of
     any active pair, so the same pair fires; `raw_splice` preserves it.
     **RESOLVED (2026-12-24):** `raw_splice` commutes **definitionally** with a
     fresh `add_agent` when the fresh id satisfies `k <= max_agent_id N`. In
     that regime adding agent `k` does not change `max_agent_id`, so `fresh_id`
     (and hence the freshened RHS ids) is unchanged and **no `net_iso` is
     needed** — the earlier shift/isomorphism approach is unnecessary. The full
     modularity chain is proved in `SimRed.v` (every lemma under the
     `k <= max_agent_id N` precondition): `max_agent_id_add_agent_le`,
     `fresh_id_add_agent_le`, `splice_agents_add_agent_le`,
     `freshen_pr_add_agent_le`, `rewire_at_bound_add_agent_le`,
     `rewire_endpoint_add_agent_le`, `far_endpoint_add_agent_le`,
     `nt_links_add_agent`, `handoff_expr_add_agent_le`,
     `resolve_wire_endpoint_ho_add_agent_le`, `rewire_link_add_agent_le`,
     `wire_link_add_agent_le`, `wire_links_add_agent_le`,
     `splice_links_add_agent_le`, and the key `raw_splice_add_agent_comm`.
     
     **Open check:** the encoding must place fresh agents at
     `k <= max_agent_id (sub-net)` for the lifting lemmas to apply — verify in
     the `encode_sim_red1_aux` cases. **Next steps:** (1) `step_add_agent` /
     `step_add_link` / `step_star_join` + star versions (by induction on the
     `step_star` derivation). (2) The four `encode_sim_red1_aux` cases.
  2. `step_add_link` — `step N N'` + link `l` between free ports of N ⇒
     `step (add_link N l) (add_link N' l)`. The link's endpoints are free, so
     they're not part of any active pair; `raw_splice` preserves the link.
  3. `step_star_join` — `step_star N1 N1'` + N1/N2 disjoint ⇒
     `step_star (join N1 N2) (join N1' N2)`. For the App case (three sub-nets
     joined). Requires: active pairs in `join N1 N2` are either in N1, in N2, or
     cross the join; a reduction in N1 doesn't touch N2's ports.
  4. Star versions: `step_star_add_agent`, `step_star_add_link` (by induction on
     the `step_star` derivation, using 1–2 for the step case).

  **Case analysis (once infrastructure is in place):**
  - `abs_red`: IH gives `step_star` on the body sub-net (context
    `(k,2)::ctx`, counter `S k`). Lift via `step_star_add_agent` (A at k is
    fresh) + `step_star_add_link` (link `(k,1)–enc_out rb` endpoints free).
    The E-agent case (unused bound var) needs an extra lift step.
  - `app_red_l` / `app_red_r`: IH gives `step_star` on the func/arg sub-net.
    Lift via `step_star_join` (the sub-net is one of the three joined sub-nets).
  - `beta`: the core simulation. `encode (App (Abs M) N)` has the β-redex
    (link1 = main↔main). Fire `rule_a_a` → the A agents annihilate, exposing
    the body/arg wiring. Then the `D`/`E` interactions perform the substitution
    (duplicating/erasing the bound variable's uses). The result is isomorphic to
    `encode (subst N M)`. This is the hardest case; likely needs a dedicated
    helper per substitution case (Ref/Abs/App of M).
- **`net_NF_encode`** — `forall l, normalizes l -> is_normalizable (encode l)`,
  witness `encode (lambda_nf l)` (from L1 + L2 + `in_range` preservation).
- **`sem_pres`** — `forall l, normalizes l -> lambda_nf l = decode (net_NF (encode l) (net_NF_encode l _))`
  (from `net_NF_encode` + the round trip `roundtrip`).

**Spec:**
- Requires #59 S4 (confluence ⇒ `net_NF` unique) to be committed — **done**
  (`confluence`/`nf_unique` in `MakeMath.v`, instantiated via `ListMath`).
- Reuse `LamaGraph.INet.Step` (`step`, `step_star`, `is_normal_form`,
  `is_normalizable`, `normalizes_to`) and `LamaGraph.INet.ListNet` (`ListMath`).

### S6: Examples + verification  **[wip]**

**Code:** Extend `src/LambdaCalculus/Examples.v` (already has the concrete
crossing/confluence witnesses `t_id_id`/`t_xx_x`/`t_cross` from `d8baa9b`).
**Tests:** For each example, a checked computation/proof that the λ-normal form equals
the decoded IN normal form (via S5b `sem_pres`):
- **Church encoding:** booleans, naturals; arithmetic (`add`, `mul`); logic
  (`and`, `or`, `not`).
- **Recursion via the Y-combinator:** `fib`, `factorial`, even/odd mutual recursion
  (on Church numerals).
**Docs:** rocqdoc with the example terms and their expected normal forms.

**Spec:**
- Define the example terms as untyped de Bruijn terms (Church arithmetic/logic;
  Y-combinator + recursion).
- For each, verify `sem_pres` (a concrete instance of S5b); where useful,
  `Eval compute` the IN reduction to show the net shrinks to the expected `(a,d,e)`
  normal form.
- **Caveat:** the Y-combinator does not normalize (untyped), so `fib`/`factorial`/
  even-odd are verified on *closed applications* that do normalize (e.g.
  `fib 3`), not on the open combinators.
- Final commit carries `Closes #67`.

---

## Deferred (typed tier — pending mathcomp)

The pi8027 STLC typed tier is deferred until mathcomp (`ssrnat`/`seq`/`eqtype`) is
provisioned (working opam repo or prebuilt `.vo`s for Rocq 9.3). When resumed:
- **D1:** Vendor pi8027 `STLC.v` (+ `coq/lib/`) — SSReflect from `Stdlib.Ssr`.
- **D2:** Typed `encode` + `decode` (pi8027 STLC term).
- **D3:** Typed round trip.
- **D4:** Typed semantic preservation + typed examples (Church arithmetic/logic with
  strong normalization).

## Design Notes (discovered during implementation)

- **Huet `rocq-archive/lambda` is untyped, not STLC** (confirmed by reading the
  sources). de Bruijn ⇒ no α-equivalence in the round trip.
- **mathcomp is not installable in this environment** (opam repo excludes it; no
  prebuilt `.vo`s on disk; only foundational SSReflect in `Stdlib.ssr`). Hence
  untyped-first; the typed tier is deferred.
- **Huet is LGPL 2.1+** (project is MIT). Source-level vendoring of a proof library
  is a non-issue in practice; keep per-file license headers + attribution.
- **S3 is encode-only so far.** The subagent that "finished S3" proved
  `encode_ok_thm` (0 admits) but **did not implement `decode`** — there is no
  `decode` anywhere in `src/LambdaCalculus/`. S4 (round trip) is therefore blocked
  on implementing `decode` first.
- **Decode design (the inverse read).** The output port of `encode_aux t ctx k`
  characterizes the term's top constructor (proved lemmas `enc_out_Ref/Abs/App`):
  - `Ref n` → output is a **context port** `nth_port ctx n`;
  - `Abs b` → output is **port 0** of a fresh `A` agent (body on port 1, bound var
    on port 2, or an `E` eraser on port 2 when the bound var is unused);
  - `App f a` → output is **port 1** of a fresh `A` agent (func on port 0, arg on
    port 2).
  So `decode` reads a port `p` against a context `ctx`: `p ∈ ctx` ⇒ `Ref` (index of
  `p` in `ctx`); `p = (a,0)` with `a : A` ⇒ `Abs`; `p = (a,1)` with `a : A` ⇒ `App`.
  The **hard part** is the `D` (duplicator) agents: a shared variable is duplicated
  into `(d,1)`/`(d,2)`, which become *context ports* in the modified func/arg
  contexts, so `decode` must mirror the encode's context modification
  (`prepare_Ds_rec`) to look up the right index. For a closed term the net has a
  **unique free port** (the output), so `decode (encode l)` starts from that port
  with the empty context. Termination/well-definedness of the graph traversal is the
  main proof obligation.
- **Decode implemented (S3, commit 5aa649f).** `src/LambdaCalculus/Decode.v`
  contains: `port_class`, `classify` (ctx-membership-first), `link_partner`,
  `decode_port_fuel` (fuel = depth budget, consumed only on recursive steps),
  `decode_port` (fuel = `length (nt_links N)`, `Ref 0` fallback), `decode`
  (closed net, unique free port). Plus the totality scaffolding: `fwd`,
  `fwd_plus`, `decode_acyclic`, `fwd_actual`, `link_partner_rec_sound`,
  `link_partner_find`, `rwf_ports_puamo`, `encode_ok_puamo`,
  `enc_out_body_neq_k1`, `enc_out_agent_lt_enc_k`, `enc_link_Abs_body`,
  `enc_link_App_func`, `enc_link_App_arg`. All build green, 0 admits.
- **BLOCKER: totality lemma (fuel sufficiency).** The remaining S3 obligation is
  `decode_port_fuel (length (nt_links N)) N (enc_out r) ctx <> None` on
  `encode_ok` nets. Root cause: the recursive calls in `decode_port_fuel` use the
  **total net** `N`, not the sub-net of the sub-term. So the IH (which is
  stated for the sub-net) cannot be applied directly. A **locality lemma** is
  needed: "adding the fresh A/E/D agents + links of the enclosing Abs/App does
  not change `decode_port_fuel` at the sub-term output port, because the
  traversal from that port never reaches the fresh agents."
- **Approaches tried for the locality/acyclicity proof:**
  1. **Max-element argument on A-id:** suppose a cycle exists; let `M` be the
     max A-id in it. An Abs output `(M,0)` steps to the body's output with
     A-id `> M` (contradiction) or a context port (terminal, contradiction). An
     App output `(M,1)` steps to func/arg outputs with A-id `< M`; from there,
     Abs steps can only reach A-ids `< M` (sub-encoding closure). Gap: proving
     the sub-encoding closure ("all A-ids in the func/arg sub-encoding,
     including bodies of Abs therein, are `< M`") requires `nok_ids` from
     `encode_ok` on the sub-encodings, which requires the IH — circular.
  2. **Direct induction on the term** for the totality lemma: blocked by the
     same locality issue (IH is for the sub-net, recursive call uses the total
     net).
  3. **Fuel accounting** (each step follows a unique link, so ≤ `length
     (nt_links N)` steps): reduces to acyclicity (can the traversal revisit a
     port?), which is the same problem.
- **Next steps (for the next session):**
  - Prove the sub-encoding closure lemma: for an App at counter `k` with fresh
    A counter `M = enc_k ra`, all agent ids in `enc_net rf` and `enc_net ra`
    (and in the bodies of Abs within them) are `< M`. This follows from
    `nok_ids` + `enc_k_ge` + `enc_k_Abs_gt` but needs to be stated as a
    standalone lemma (not buried in `encode_ok_thm`).
  - Use the sub-encoding closure to prove `decode_acyclic` for `encode_ok`
    nets via the max-element argument.
  - Alternatively, prove the locality lemma directly: show that
    `classify` and `link_partner` agree between the total net and the sub-net
    for the sub-term output port and all ports reachable from it.
  - Then prove the totality lemma and `RoundTrip.v`.
- **S5a: `normalizes` is a sigma type, not a `Prop` (S5a, commit `1874e9e`).**
  The task specified `normalizes l : Prop := exists nf, red l nf /\
  is_normal_form nf` and `lambda_nf` extracting the NF by matching on the
  existential. But CIC forbids eliminating a `Prop`-valued proof to produce a
  `Set`-valued term (`lambda` is in `Set`), so `lambda_nf : (normalizes l) ->
  lambda` cannot be defined by matching on a `Prop` existential. The standard
  Coq idiom — and the one the INet layer already uses (`Rewrite.is_normalizable`
  is a `Type`-sorted sig carrying the witnessing normal form) — is to make
  `normalizes l` the sigma type `{nf : lambda | red l nf /\ is_normal_form nf}`
  and project the NF with `proj1_sig`. NF uniqueness (`nf_unique`, via
  `confluence_beta_reduction`) is what makes `lambda_nf` well-defined.
- _(more to be populated as the subtasks run — confluence interactions, encoding
  subtleties)_
