# Proof Structure Analysis — S69: orientation_symmetric_swap LINKS crux (lens: INFRASTRUCTURE)

## Statement

The LINKS subgoal of `orientation_symmetric_swap` (`src/INet/ListNet.v:505`),
after the `mk_link_idempotent`/canonical reduction, is the crux:

```
Under  Hsym : fst (ru_lhs r) = snd (ru_lhs r)   (i.e. orientation_symmetric r):
    Permutation (splice_links P.A Ar N a b r) (splice_links P.A Ar N b a r)
```

Full outer statement being discharged:

```
Lemma orientation_symmetric_swap :
  forall (N : Net) (a b : id) (r : Rule),
    orientation_symmetric r ->
    net_iso (splice N a b r) (splice N b a r).
```

Note: **no** `well_formed N`, **no** `conn_valid … (ru_conn r)` hypothesis — the
only premise is `orientation_symmetric r` (label symmetry).

---

## ⚠️ HEADLINE FINDING — the crux is NOT provable as stated

**The crux is false under the stated hypothesis.** `orientation_symmetric r`
(label symmetry `fst (ru_lhs r) = snd (ru_lhs r)`) is **insufficient**; the
crux additionally requires the rule's **connection structure** `ru_conn r` to
be symmetric under the boundary **half-swap**. Label symmetry does not imply
connection symmetry, and no existing lemma bridges the gap — because the gap
is real, not a missing lemma.

This is a **statement / design issue**, not a missing-infrastructure issue.
It must be escalated (statement revision is a design decision per the
`subtask-loop` Blocked protocol). Details + verified counterexamples below.

### Root cause (why label symmetry is not enough)

`splice_links A Ar N a1 a2 r = P1 ++ P2 ++ P3` where (under `Hsym`, so
`Ar (fst (ru_lhs r)) = Ar (snd (ru_lhs r)) = K`):

- **P2** (freshened RHS links) is independent of the `a1/a2` order. ✓ symmetric.
- **P1** = `map (canon ∘ rewire_link a1 a2 r) (filter (¬ main_main ∧ ¬ wire_bound) (nt_links N))`.
- **P3** = `wire_links A Ar N a1 a2 r`.

Both P1 and P3 interpret the **fixed** list `ru_conn r` (a list of connections
over boundary positions `0 .. 2K-1`) through the **orientation-dependent**
port assignment `bound_port_of_pos K K a1 a2 i`:

- In order `(a1,a2)`: position `i` ↔ port `(a1, i+1)` for `i < K`, else `(a2, i-K+1)`.
- In order `(a2,a1)`: position `i` ↔ port `(a2, i+1)` for `i < K`, else `(a1, i-K+1)`.

So position `i` in the `(a1,a2)` order is the **same physical port** as
position `σ(i)` in the `(a2,a1)` order, where `σ` is the **half-swap**
(`σ(i) = K + i` if `i < K`, else `i - K`). Concretely, for the port `(a1, p)`:
its boundary position is `p-1` in order `(a1,a2)` but `K + (p-1)` in order
`(a2,a1)`.

Because `rewire_at_bound` looks up `conn_of_bound (ru_conn r) i` and
`is_wire_bound_pos` checks `is_wire_conn (conn_of_bound (ru_conn r) i)`, the
two orders look up **different positions** of the same `ru_conn r`. The two
splices coincide **iff** `ru_conn r` is invariant under `σ`. Nothing in
`orientation_symmetric` (nor in `conn_valid`, nor in `sys_valid`) enforces
that invariance.

### Verified counterexamples (rocq-mcp `Compute`, `A := unit`, `Ar _ := 1`,
`N = mkNet [(1,tt),(2,tt),(3,tt)] [((1,1),(3,1))]`, `a1 := 1`, `a2 := 2`)

| rule `r` (`ru_lhs = (tt,tt)`, so `Hsym` holds) | `splice_links … 1 2 r` | `splice_links … 2 1 r` | Permutation? |
|---|---|---|---|
| `cr`  : `ru_conn = [(EpBound 0, EpAgent (100,1))]` (asymmetric handoff) | `(3,1,(104,1)) :: nil` | `(1,1,(3,1)) :: nil` | **FAILS** |
| `crv` : `ru_conn = [(EpBound 0, EpAgent (100,1)), (EpBound 1, EpAgent (101,1))]`, `ru_rhs` free ports `(100,1),(101,1)` (**conn_valid-shaped**, both positions covered, handoffs to **distinct** agents) | `(3,1,(104,1)) :: nil` | `(3,1,(105,1)) :: nil` | **FAILS** |
| `cr2` : `ru_conn = [(EpBound 0, EpAgent (100,1)), (EpBound 1, EpAgent (100,1))]` (handoffs to the **same** agent — `σ`-symmetric) | `(3,1,(104,1)) :: nil` | `(3,1,(104,1)) :: nil` | holds |
| `cr3` : `ru_conn = [(EpBound 0, EpBound 1)]` (wire — `σ`-symmetric by nature) | `(5,1,(7,1)) :: nil` | `(5,1,(7,1)) :: nil` | holds |

The `crv` row is the decisive one: it satisfies the **boundary-coverage**
conjunct of `conn_valid` (positions `0,1` each in exactly one connection) and
has a well-formed RHS, yet the crux still fails. So adding `well_formed N`
and/or `conn_valid … (ru_conn r)` to the hypothesis would **not** rescue the
statement — only a genuine `σ`-symmetry of `ru_conn r` would.

**Conclusion:** the crux holds **iff** `ru_conn r` is invariant under the
half-swap `σ`. The stated hypothesis (`orientation_symmetric` = label
symmetry) is strictly weaker than that.

---

## Landscape

Existing lemmas/definitions relevant to the crux (name — module — one-line
relevance). All in `src/INet/Splice.v` unless noted.

**Definitions (the machinery the crux is built from):**
- `splice_links` (:483) — `P1 ++ P2 ++ P3`; the object of the Permutation.
- `rewire_endpoint` (:438) / `rewire_link` (:453) — endpoint redirection; the
  `a1/a2`-order dependence lives here (looks up `p-1` vs `K+(p-1)`).
- `rewire_at_bound` (:415) — `conn_of_bound (ru_conn r) i` → freshened handoff
  port or keep; the position lookup that differs between orders.
- `bound_pos_of` (:57) / `bound_port_of_pos` (:157) — the orientation-dependent
  position↔port bijection; the source of the `σ` mismatch.
- `is_main_main_link` (:397) — **orientation-independent** (see below).
- `link_incident_wire_bound` (:184) / `is_wire_bound_pos` (:170) — the filter's
  wire test; **NOT** orientation-independent (checks `conn_of_bound` at the
  order-dependent position).
- `wire_links` (:327) / `wire_link` (:273) / `wire_partner_of` (:190) — wire
  materialization; order-dependent through `bound_port_of_pos`.
- `mk_link` (`src/INet/Net.v:159`) — canonical orientation.

**Lemmas that DO exist and are usable (single-order characterizations):**
- `is_main_main_link_pos` (:721) / `is_main_main_link_neg` (:737) — the
  main–main test is orientation-independent. **Usable** for the filter's first
  conjunct.
- `rewire_endpoint_a1` (:843) / `rewire_endpoint_a2` (:864) — pin the exact
  boundary position each order uses (`p-1` vs `K+(p-1)`). **Usable** to expose
  the mismatch (they are precisely what make the two orders diverge).
- `rewire_endpoint_kept` (:890) — non-`a1/a2` endpoints are fixed. Usable.
- `rewire_endpoint_a1_handoff` (:1306) / `rewire_endpoint_a2_handoff` (:1361) —
  handoff case under `conn_valid`. Single-order only.
- `rewire_endpoint_inj` (:1832), `rewire_endpoint_valid` (:1480) —
  well-formedness ingredients, single-order.
- `wire_link_canonical` (:338) — wire links are `mk_link`-canonical. Usable for
  the canonical reduction.
- `wire_partner_sym` (:5275) — the `f ↔ fp` **involution** of the wire-partner
  relation (needs `conn_valid`). **Not** an `a1/a2`-swap lemma; does not help
  the crux.
- `far_endpoint_sym` (:3941) — symmetry of the far-endpoint relation on a
  well-formed net. Not an `a1/a2`-swap lemma.
- `bound_port_of_pos_inj` (:3423), `bound_pos_of_a1` (:1053) /
  `bound_pos_of_a2` (:1068), `bound_pos_of_bound_port_of_pos` (:4437) — the
  position↔port bijection facts. Usable to **state** the `σ` relation.
- `mk_link_idempotent` / `mk_link_comm` / `mk_link_eq_cases`
  (`src/INet/Net.v:483/450/613`) — canonical-orientation facts. Usable for the
  `map (mk_link …) = id` reduction.

**Lemmas that DO NOT exist (the gap):**
- **No** lemma relates `rewire_link a1 a2 r` to `rewire_link a2 a1 r`.
- **No** lemma relates `wire_links a1 a2 r` to `wire_links a2 a1 r`.
- **No** lemma states the filter (`is_main_main_link ∧ link_incident_wire_bound`)
  is symmetric in `a1/a2`.
- **No** predicate or lemma expresses `σ`-symmetry of `ru_conn r`.
- A grep for `symmetric|half_swap|mirror|swap_conn` across `src/INet/*.v` finds
  only (a) `orientation_symmetric`/`net_iso_symmetric`/`fires_swapped_symmetric`
  (label/iso symmetry), (b) `sys_sym` (rule-**table** symmetry, `Agent.v:234`),
  and (c) "Mirror of …" comments in `Commutation.v` (symmetric *versions* of
  other lemmas). None is a boundary-half-swap symmetry of a rule's connections.

---

## Answers to the lens questions

**Q1. A lemma stating `rewire_link a1 a2 r` and `rewire_link a2 a1 r` relate
under `Hsym`?**
**No — and it cannot be derived in general.** Under `Hsym` the two orders send
the port `(a1,p)` to `rewire_at_bound r (p-1) (a1,p)` vs
`rewire_at_bound r (K+p-1) (a1,p)` (exactly `rewire_endpoint_a1` vs
`rewire_endpoint_a2` with the roles swapped). These agree **iff**
`conn_of_bound (ru_conn r) (p-1)` and `conn_of_bound (ru_conn r) (K+p-1)` carry
the same handoff/wire status — i.e. **iff** `ru_conn r` is `σ`-symmetric. The
counterexample `crv` shows they disagree for a `conn_valid`-shaped rule. So the
needed lemma is **missing and unprovable** without the extra `σ`-symmetry
hypothesis.

**Q2. A lemma relating `wire_links a1 a2 r` and `wire_links a2 a1 r` under
`Hsym`?**
**No.** Same root cause: `wire_link` resolves `bound_port_of_pos K K a1 a2 i`
vs `… a2 a1 i`, i.e. positions `i` vs `σ(i)`. Equal **iff** `ru_conn r` is
`σ`-symmetric (a wire `(EpBound i, EpBound j)` in one order is
`(EpBound σ(i), EpBound σ(j))` in the other). Counterexample: any rule whose
wires are not `σ`-invariant.

**Q3. A lemma about the FILTER being symmetric in `a1/a2` under `Hsym`?**
**Partially.** The first conjunct `is_main_main_link` **is** symmetric
(`is_main_main_link_pos`/`_neg`). The second conjunct
`link_incident_wire_bound` is **not** symmetric in general (it checks
`is_wire_conn (conn_of_bound (ru_conn r) i)` at the order-dependent position
`i`); it is symmetric **iff** `ru_conn r` is `σ`-symmetric. So no unconditional
filter-symmetry lemma exists or can be proved.

**Q4. Which Stdlib Permutation lemmas assemble the final Permutation?**
(Only relevant **if** the `σ`-symmetry hypothesis is added.) The assembly is a
routine `app`/`trans`/`map` composition:
- `Permutation_app` — split `P1++P2++P3` into segments.
- `Permutation_trans` — chain the segment equalities.
- `Permutation_map` — push the `canon ∘ rewire_link` / `freshen` maps through.
- `Permutation_sym` / `Permutation_eq` / `Permutation_fequal` — turn pointwise
  equalities (from the `σ`-symmetry lemmas) into Permutations.
- `Permutation_nil`, `Permutation_cons`, `Permutation_snoc` — base/step.
- `Permutation_NoDup`/`Permutation_In` — if a `NoDup`/membership argument is
  needed for the `remove_dup_links` in `wire_links`.
None of these is the obstacle; the obstacle is the missing `σ`-symmetry
premises they would consume.

---

## Proposed proof structure

Because the crux is **not** provable under the stated hypothesis, there is no
valid lemma decomposition to propose for the statement as written. What follows
is the decomposition that **would** work **if** the statement is corrected to
carry the `σ`-symmetry hypothesis (the minimal correction). This is offered so
the parent can see exactly what the corrected proof would consume.

Let `σ_K(i) := if i < K then K + i else i - K` (the half-swap) and let
`conn_half_sym A Ar r` be the (new) predicate:
`ru_conn r` is invariant under `σ_K` — i.e. for every connection `c` at
positions `{i, j}` (wire) or `{i}` (handoff) in `ru_conn r`, the connection at
positions `{σ_K i, σ_K j}` (resp. `{σ_K i}`) carrying the **same** `EpAgent`
port is also in `ru_conn r` (and the multiplicity matches).

Corrected statement:
```
forall (N : Net) (a b : id) (r : Rule),
  orientation_symmetric r ->
  conn_half_sym P.A Ar r ->            (* NEW hypothesis *)
  net_iso (splice N a b r) (splice N b a r).
```

Lemma decomposition (each depends only on the ones above it):

1. `bound_port_of_pos_half_swap` —
   `bound_port_of_pos K K a2 a1 (σ_K i) = bound_port_of_pos K K a1 a2 i`
   (and the `a1<>a2` range forms). *Justification:* direct `simpl` on the two
   `if`s; the arithmetic is `lia`. This is the **core** `σ` fact everything
   reduces to.
2. `rewire_endpoint_half_swap` — under `conn_half_sym` + `Hsym`,
   `rewire_endpoint A Ar N a1 a2 r e = rewire_endpoint A Ar N a2 a1 r e` for
   every `e` that is a boundary port (and trivially for non-`a1/a2` ports via
   `rewire_endpoint_kept`). *Depends on* 1 + `rewire_endpoint_a1/_a2` +
   `rewire_at_bound` unfolding + the `σ`-invariance of `conn_of_bound` (from
   `conn_half_sym`). *Strategy:* case split on `e = (a1,p) | (a2,p) | other`;
   rewrite the position to `σ_K` of the other order's position; close by the
   `conn_half_sym` invariance.
3. `filter_half_swap` — under `conn_half_sym` + `Hsym`,
   `negb (is_main_main_link a1 a2 l) && negb (link_incident_wire_bound A Ar a1 a2 r l)`
   `= negb (is_main_main_link a2 a1 l) && negb (link_incident_wire_bound A Ar a2 a1 r l)`.
   *Depends on* 1, 2 (for the wire-bound conjunct) + `is_main_main_link_pos/_neg`.
   *Strategy:* `split`/`case` on the booleans; the main–main conjunct is
   orientation-independent; the wire-bound conjunct reduces to 1.
4. `P1_half_swap` — `Permutation (P1 a1 a2) (P1 a2 a1)`. *Depends on* 2, 3.
   *Strategy:* `filter` equality (from 3) + `Permutation_map` with the pointwise
   `canon ∘ rewire_link` equality (from 2) + `mk_link_comm`/`mk_link_idempotent`.
5. `P3_half_swap` — `Permutation (wire_links A Ar N a1 a2 r) (wire_links A Ar N a2 a1 r)`.
   *Depends on* 1 + `conn_half_sym` + `wire_link_canonical`. *Strategy:* show the
   `flat_map` over `ru_conn r` is permuted by the `σ_K` reindexing of positions;
   `remove_dup_links` is Permutation-stable.
6. `orientation_symmetric_swap` (LINKS) — `Permutation (P1++P2++P3) (P1'++P2++P3')`
   by `Permutation_app` + `Permutation_trans` from 4, (P2 identical), 5.

Dependency graph:
```
bound_port_of_pos_half_swap (1)
        ├──> rewire_endpoint_half_swap (2) ──> P1_half_swap (4) ─┐
        ├──> filter_half_swap (3) ───────────> P1_half_swap (4) ─┤
        └───────────────────────────────────> P3_half_swap (5) ─┼──> LINKS (6)
                                                                 │
                       (P2 identical — no lemma needed) ─────────┘
```

Independence marking (parallelizable): **1** is the root. Once 1 lands,
**2, 3, 5** are mutually independent (all depend only on 1 + `conn_half_sym`)
and can be proved in parallel; **4** depends on 2+3; **6** depends on 4+5.

Strategy per lemma: 1 = `simpl` + `lia`; 2 = case split on the endpoint agent +
rewrite-to-`σ` + `conn_half_sym`; 3 = boolean case split + 1; 4 =
`Permutation_map` + `filter` rewrite; 5 = reindexing + `Permutation` stability
of `remove_dup_links`; 6 = `Permutation_app`/`trans` assembly.

---

## Risks and open questions

1. **BLOCKING — statement is false as written.** Verified by `Compute`
   (counterexamples `cr`, `crv` above). The LINKS crux cannot be discharged
   under `orientation_symmetric` alone. This is not a tactic difficulty; it is
   a missing premise. **Escalate** (statement revision is a design decision).
2. **The `fires_swapped_symmetric` bridge is incomplete.** It (already
   discharged at `ListNet.v:492`) proves only **label** symmetry from
   `fires N a b r ∧ fires N b a r`. It does **not** establish the `σ`-symmetry
   of `ru_conn r` that the swap actually needs. So the "REAL condition"
   (`orientation_symmetric`) that gates the swapped-orientation subcase of the
   diamond is **under-specified**. The design comment at `ListNet.v:32` ("the
   REAL condition (not a placeholder)") is optimistic: label symmetry is not
   enough.
3. **Downstream impact.** `orientation_symmetric_swap` is consumed by the
   confluence (diamond) theorems at `MakeMath.v:327` and `:457` (the swapped-pair
   subcase). If the statement is corrected to require `conn_half_sym`, those
   call sites must supply it — which means the **system** must guarantee that
   rules for symmetric label pairs have `σ`-symmetric connections (a new
   `sys_valid` conjunct), or the diamond's swapped subcase is only valid for
   such rules.
4. **Open design question (for the parent/user):** which of these is intended?
   - (a) Strengthen `orientation_symmetric` to include `conn_half_sym`
     (changes the `NetSig` parameter's meaning + the `fires_swapped_symmetric`
     discharge).
   - (b) Add a `sys_valid` conjunct forcing `σ`-symmetry for symmetric label
     pairs, and thread it through to the call sites.
   - (c) Restate the axiom to compare `splice N a b r` against
     `splice N b a (swap_conn r)` for a new `swap_conn` operation.
   Each has different blast radius; (a) is the smallest and matches the
   "condition gates the subcase" intent, but it changes what
   `fires_swapped_symmetric` must prove.
5. **Scope note.** My counterexamples use `A := unit` (all labels equal), which
   is the *most* symmetric label situation possible — so the failure is purely
   about connections, not labels. This rules out "the labels are the problem."

---

## Recommendation

Top-3 recommended next steps:

1. **ESCALATE the statement.** Report **Blocked** on the LINKS crux with the
   verified counterexample (`crv`: a `conn_valid`-shaped, label-symmetric rule
   whose `splice_links` differ between the two orders). The crux is unprovable
   under `orientation_symmetric` alone; a `σ`-symmetry premise on `ru_conn r`
   is required. Do **not** attempt to force the proof through — it will not go
   through, and any "proof" would require an unjustified `σ`-symmetry assumption
   smuggled in.
2. **Decide the correction (design decision, parent/user).** Recommend option
   (a): extend `orientation_symmetric` to `fst (ru_lhs r) = snd (ru_lhs r) ∧
   conn_half_sym … r`, add the `conn_half_sym` predicate + the six lemmas in the
   "Proposed proof structure" (rooted at `bound_port_of_pos_half_swap`), and
   update the `fires_swapped_symmetric` discharge to also produce
   `conn_half_sym`. Confirm the blast radius on `MakeMath.v:327/:457` and on
   `sys_valid`.
3. **If the parent confirms the statement is intended to stay as-is**, then the
   correct action is to record a **Design Note** (per the `planning` skill) that
   the diamond's swapped-orientation subcase is only sound for
   `σ`-symmetric rules, and to descope/flag the confluence theorems accordingly —
   not to prove the false crux.

### Proof aids (for the corrected proof, once the statement is settled)
- Core `σ` fact: `bound_port_of_pos_half_swap` (new) — `simpl` + `lia`.
- Reuse: `rewire_endpoint_a1/_a2` (expose the position mismatch),
  `rewire_endpoint_kept`, `is_main_main_link_pos/_neg`, `wire_link_canonical`,
  `mk_link_idempotent/_comm`, `bound_pos_of_a1/_a2`,
  `bound_pos_of_bound_port_of_pos`.
- Stdlib: `Permutation_app`, `Permutation_trans`, `Permutation_map`,
  `Permutation_sym`, `Permutation_eq`, `Permutation_fequal`,
  `Permutation_cons`, `Permutation_nil`, `Permutation_NoDup`, `Permutation_In`.
- Tactic families: `simpl`, `lia`, boolean `case`/`split`, `Permutation_map` +
  pointwise `f_equal`, `filter`-rewrite via `Permutation_fequal`.
