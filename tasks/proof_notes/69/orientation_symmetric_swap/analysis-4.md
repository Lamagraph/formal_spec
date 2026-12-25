# Proof Structure Analysis — #69: orientation_symmetric_swap (lens: DESIGN GAPS)

## Statement

```coq
Lemma orientation_symmetric_swap :
  forall (N : Net) (a b : id) (r : Rule),
    orientation_symmetric r ->
    net_iso (splice N a b r) (splice N b a r).
```
where (concretely, `ListNet.v:89`)
```coq
Definition orientation_symmetric (r : Rule) : Prop :=
  fst (ru_lhs r) = snd (ru_lhs r).
```
No `well_formed` premise (must match `NetSig.v:332`).

---

## ⛔ HEADLINE FINDING — the statement is FALSE (counterexample verified by `vm_compute`)

This is a **blocking design gap**, not a proof-technique problem. The link-level
`Permutation` subgoal is not merely hard; it is **unsatisfiable** for the stated
premise. I constructed a concrete counterexample and evaluated both splices with
`rocq_query` / `Eval vm_compute`:

```coq
Definition A  := unit.
Definition Ar : unit -> nat := fun _ => 1.
Definition N : Net A :=
  mkNet A ((1,tt)::(2,tt)::(3,tt)::(4,tt)::nil)
         (((1,0),(2,0))::((1,1),(3,0))::((2,1),(4,0))::nil).
Definition rhs : Net A := mkNet A ((10,tt)::nil) nil.
Definition conn : list (connection A) :=
  (EpBound 0, EpAgent (10,0)) :: (EpBound 1, EpAgent (10,1)) :: nil.
Definition r : Rule A := mkRule (tt,tt) rhs conn.
```

Facts verified by computation:
- `orientation_symmetric r` holds: `fst (ru_lhs r) = snd (ru_lhs r)` computes to `tt = tt`.
- `N` is a well-formed net with a valid active pair `(1,2)` (distinct ids, in-range
  ports, port-injective, main-port link `(1,0)-(2,0)` present). So the
  counterexample is **not degenerate** — it sits exactly in the region the diamond
  exercises.
- The **agents** of the two splices are *equal* (not just permuted):
  `splice_agents A N 1 2 r = splice_agents A N 2 1 r = (3,tt)::(4,tt)::(15,tt)::nil`.
  (This is why the agents subgoal in `ListNet.v:514-526` closes easily.)
- The **links** of the two splices are **not permutations**:
  ```
  splice_links A Ar N 1 2 r  = (3,0,(15,0)) :: (4,0,(15,1)) :: nil
  splice_links A Ar N 2 1 r  = (3,0,(15,1)) :: (4,0,(15,0)) :: nil
  ```
  `Permutation (splice_links A Ar N 1 2 r) (splice_links A Ar N 2 1 r)` reduces to
  a literal list inequality that is **false**.

### Why it fails (mechanism)

`orientation_symmetric r` is **label equality** on the LHS (`ru_lhs r = (α,α)`),
which only forces `Ar (fst) = Ar (snd)`. It says **nothing** about the rule's
interface `ru_conn r`. The boundary of the pair is `[a1's ports 1..Ar α] ++ [a2's
ports 1..Ar α]`; swapping `(a,b)→(b,a)` **swaps the two halves of the boundary**, so
`a`'s port `p` reads connection position `p-1` in `(a,b)` but position `Ar α + (p-1)`
in `(b,a)`. `rewire_at_bound` then redirects to `freshen_pr` of whichever RHS port
those two *different* positions name. In the example, position 0 names RHS port
`(10,0)` and position 1 names `(10,1)`, so:

- `(a,b)`: link `(1,1)-(3,0)` → `(15,0)-(3,0)`; link `(2,1)-(4,0)` → `(15,1)-(4,0)`.
- `(b,a)`: link `(1,1)-(3,0)` → `(15,1)-(3,0)`; link `(2,1)-(4,0)` → `(15,0)-(4,0)`.

The far endpoints `(3,0)` / `(4,0)` are fixed by `N`, so the two multisets genuinely
differ. `conn_valid` (Agent.v:139) requires only that the `EpBound` positions and the
`EpAgent` ports each be covered *exactly once* — it imposes **no symmetry** across the
two boundary halves. Hence an orientation-symmetric rule (in the current sense) can
have an asymmetric interface, and the two splices are not isomorphic.

**Consequence:** the swapped-pair case of the diamond (`MakeMath.v:326-327`) invokes
`orientation_symmetric_swap` on exactly this shape of rule, so the **confluence
theorem is currently resting on a false axiom**. Discharging the `Admitted` by
proving the link `Permutation` is impossible; the statement must be revised first.

---

## Landscape

Relevant existing material (name — module — one-line relevance):

- `orientation_symmetric` — `ListNet.v:89` / `NetSig.v:107` — the (too-weak) premise; label equality only.
- `splice_links` / `splice_agents` / `raw_splice` — `Splice.v:483/461/511` — the three-part link build `P1 ++ P2 ++ P3` (rewired+filtered / freshened-RHS / wire materialization).
- `rewire_endpoint` / `rewire_at_bound` — `Splice.v:438/415` — orientation-dependent boundary redirect; the source of the asymmetry.
- `is_wire_bound_pos` / `link_incident_wire_bound` / `wire_links` — `Splice.v:170/184/327` — the P1/P3 interplay the task hints at; symmetric *only* when the wire/handoff pattern is symmetric.
- `conn_valid` (+ projections `conn_valid_bound/_agent/_nodup`) — `Agent.v:139/156+` — the *only* constraint on `ru_conn r`; covers positions/ports once, no cross-half symmetry.
- `net_iso` / `mkNetIso` / `ni_map` / `ni_links` — `NetIso.v:52` — the iso record; `ni_links` is the `Permutation` the proof must meet.
- `fires_swapped_symmetric` — `ListNet.v:492` / `NetSig.v:324` — the bridge that *produces* `orientation_symmetric r` in the diamond; itself true (follows from `fires`), so the false step is purely `orientation_symmetric_swap`.
- `diamond` swapped case — `MakeMath.v:320-345` — the consumer; needs `net_iso (splice N a b r1) (splice N b a r1)`.

---

## Proposed proof structure

**There is no proof structure to build for the statement as written — it is false.**
The honest "structure" is a *revision* plan. I address each lens question.

### Lens Q1 — is the raw link-level `Permutation` the right approach / non-identity `ni_map`?

- **Non-identity `ni_map` is a dead end.** The links of `splice_links a b r` never
  name `a` or `b`: every `a`/`b` endpoint is either redirected to a *freshened RHS
  port* (hand-off) or dropped-and-rejoined (wire). So any `ni_map` that only differs
  from the identity on `a`,`b` acts as the identity on every link, and `ni_links`
  reduces to the same `Permutation (splice_links a b r) (splice_links b a r)`. A map
  that permutes the *freshened* ports instead would have to be coherent with
  `freshen_pr` on both sides simultaneously and still cannot repair the mismatch,
  because the mismatch is between *which far endpoint* `(3,0)` vs `(4,0)` is paired
  with *which fresh port* — a property of the link multiset, invisible to an agent-id
  rename. So: no `ni_map` choice rescues it.
- **A higher-level "observable behavior" formulation does not exist yet and would not
  help.** Any such formulation ultimately quantifies over the same link multiset; the
  counterexample is a concrete net where the observable link structure differs. The
  defect is in the *premise*, not the altitude.

### Lens Q2 — MISSING INFRASTRUCTURE in `Splice.v`

The lemmas the (correct) proof will need, none of which exist today:

1. **`rewire_endpoint_swap`** — under a *genuine* interface-symmetry hypothesis
   `Hsym_conn`, `rewire_endpoint A Ar N a b r (a,p) = rewire_endpoint A Ar N b a r (b,p)`
   (and the `b↦a` twin). Currently unprovable because no `Hsym_conn` exists.
2. **`wire_links_swap`** — `Permutation (wire_links A Ar N a b r) (wire_links A Ar N b a r)`
   under `Hsym_conn`.
3. **`splice_links_swap`** — `Permutation (splice_links A Ar N a b r) (splice_links b a r)`
   under `Hsym_conn` (the composition of 1+2 plus the order-independence of P2).
4. **A definition of genuine interface symmetry** (the missing predicate, see Q5) —
   e.g. `conn_orientation_symmetric A Ar r : Prop`, asserting the connection list is
   invariant under the half-swap `i ↦ (if i < Ar α then Ar α + i else i - Ar α)` on
   `EpBound` indices. This is the real precondition the lemma needs.

None of 1–3 can be stated until 4 exists; 4 does not exist anywhere.

### Lens Q3 — LAYERING

- `orientation_symmetric_swap` belongs in `ListNet.v` (concrete instance) — correct.
- The helpers (1–4) belong in **`Splice.v`** (they are facts about the concrete
  splice, parameterized by `A Ar`), *not* in `ListNet.v`. Putting them in `ListNet.v`
  would bury reusable splice facts inside the instance and break the
  `Splice` → `ListNet` dependency direction.
- The **predicate** (4) is a property of a `Rule`'s interface and belongs with the
  rule/interface machinery — `Agent.v` (next to `conn_valid`) is the natural home,
  with the `NetSig`-level abstraction (a `Parameter`/`Axiom`) added in `NetSig.v` if
  the interface is to stay representation-independent.

### Lens Q4 — can we AVOID the lemma?

Checked `MakeMath.v:320-345`. The swapped case needs `net_iso (splice N a b r1)
(splice N b a r1)` to glue `N1 ≅ splice N a b r1` and `splice N b a r1 ≅ N2` into
`N1 ≅ N2`. Alternatives:

- **Weaker target:** the diamond only needs `N1` and `N2` to share a common reduct
  (`step_star_iso`), not `N1 ≅ N2` directly. But `N1`/`N2` *are* (up to the given
  isos) the two splices, so any common-reduct argument still has to relate the two
  splices — it lands on the same false statement. No escape.
- **Restructure to skip the swapped case:** not viable; `pair_case_exists`
  (`MakeMath.v:303`) partitions into same/swapped/disjoint and the swapped case is
  reachable (it is exactly the counterexample shape: two same-label agents, one rule).
- **Conclusion:** the lemma cannot be avoided; it must be made *true* by fixing the
  premise (or the splice). This is a design decision for the parent/user.

### Lens Q5 — RISK ASSESSMENT

- **Likelihood the statement is true as written: 0% (disproved).** Effort to "prove"
  it is unbounded because the goal is inconsistent with the definitions.
- **Deeper design issue: YES.** The splice encoding does *not* respect orientation
  symmetry under the current `orientation_symmetric`. The root cause is a
  **premise/encoding mismatch**: `orientation_symmetric` was defined as label
  equality (cheap, and sufficient for `fires_swapped_symmetric`, which only inspects
  labels), but `orientation_symmetric_swap` needs the *interface* to be symmetric.
  Two different notions of "symmetric" are being conflated under one name.

---

## Risks and open questions

1. **BLOCKING — false statement.** The `Admitted` cannot be discharged as-is. Any
   worker dispatched to "prove the link Permutation" will grind and report Blocked;
   the correct move is to stop and escalate the statement revision.
2. **Confluence is currently unsound.** `MakeMath.diamond` (and anything built on it)
   depends on this axiom. Until fixed, the confluence result is not a valid theorem.
   This should be surfaced to the user, not silently patched.
3. **Open design question — what is the *right* notion?** Three candidate fixes, each
   a design decision:
   - **(A) Strengthen the premise** to a genuine interface-symmetry predicate
     (`conn_orientation_symmetric`, Lens Q2.4) and prove `orientation_symmetric_swap`
     under it. Cost: new predicate + 3 splice lemmas; also must re-derive it from
     `fires` in the diamond (i.e. `fires_swapped_symmetric` would need to yield the
     stronger predicate — which it currently does **not**, so the diamond's `Hos`
     construction at `MakeMath.v:323-325` would also need revisiting).
   - **(B) Change the splice encoding** so the boundary redirect is orientation-
     invariant for self-pair rules (e.g. canonicalize the half-swap). Cost: touches
     the core `raw_splice` semantics and every `SpliceProps`/`Commutation` lemma that
     reasons about `rewire_endpoint` — high blast radius.
   - **(C) Weaken the conclusion** to a statement that is actually true (e.g. iso to a
     *third* net, or a multiset statement modulo the far-endpoint pairing). Cost: the
     diamond's gluing must be redone to consume the weaker fact.
4. **Open question — is (A) derivable in the diamond?** Even with a stronger
   `orientation_symmetric`, the diamond obtains `Hos` from
   `fires_swapped_symmetric` (labels only). If the stronger predicate is not a
   consequence of "fires at both orientations," the diamond cannot supply it and the
   swapped case still has no handle. This must be checked before committing to (A).

---

## Recommendation

Top-3 next steps (in order):

1. **Do NOT dispatch a worker to prove the link `Permutation`.** The statement is
   false (counterexample above). Escalate to the user as a **statement/encoding
   revision** (a design decision per the Blocked protocol) — present the
   `vm_compute` counterexample and the three candidate fixes (A/B/C) with the
   blast-radius notes in Risks #3.
2. **If the user picks (A)** (strengthen the premise — lowest blast radius, keeps the
   splice semantics intact): add `conn_orientation_symmetric` in `Agent.v`, add the
   three `Splice.v` swap lemmas (Q2.1–3), re-point `orientation_symmetric_swap` at the
   stronger premise, and **verify** that the diamond can derive the stronger predicate
   from `fires` (Risks #4) before any proving begins.
3. **Record the durable finding** in `tasks/detailed_plan.md` `## Design Notes` and on
   the #69 issue: "`orientation_symmetric` (label equality) is insufficient for
   `orientation_symmetric_swap`; the interface must be symmetric across the two
   boundary halves. Confluence currently rests on the false axiom."
