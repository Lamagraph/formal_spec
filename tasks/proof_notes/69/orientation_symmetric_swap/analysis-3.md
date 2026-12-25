# Proof Structure Analysis — S69: `orientation_symmetric_swap` LINKS subgoal (lens: STRUCTURE)

## Statement

- Exact Rocq signature(s) to be proved (the LINKS subgoal inside
  `orientation_symmetric_swap`, `src/INet/ListNet.v:505`):

  ```coq
  (* under Hsym : fst (ru_lhs r) = snd (ru_lhs r), with ni_map = id fixed: *)
  Permutation (map (fun l : port_ref * port_ref => mk_link (fst l) (snd l))
                 (splice_links P.A Ar N a b r))
              (splice_links P.A Ar N b a r)
  ```

  Since every element of `splice_links` is canonical (`mk_link`-form), the
  leading `map` is the identity, so this reduces to the **CORE**:

  ```coq
  Permutation (splice_links P.A Ar N a b r) (splice_links P.A Ar N b a r)
  ```

  The enclosing lemma fixes `ni_map = (fun x => x)` (the identity agent map)
  and `ni_inj = (fun a1 a2 _ _ Heq => Heq)`.

## Landscape

Relevant existing lemmas/definitions/invariants (name, module, one-line
relevance):

- `splice_links` (Splice.v:483) — the definition: `P1 ++ P2 ++ P3` where
  P1 = rewired+filtered original links, P2 = freshened RHS links,
  P3 = `wire_links`.
- `rewire_endpoint` (Splice.v:438) / `rewire_link` (Splice.v:453) — the
  endpoint/link rewiring; the crux of the orientation dependence.
- `wire_links` (Splice.v:327) / `wire_link` (Splice.v:273) — the materialized
  wire links; depend on `bound_port_of_pos` and
  `resolve_wire_endpoint_ho`.
- `is_main_main_link` (Splice.v:397) — orientation-independent (given).
- `link_incident_wire_bound` (Splice.v:184) / `is_wire_bound_pos`
  (Splice.v:170) — the filter predicate; **orientation-dependent** (uses
  `bound_pos_of` with the ordering's `(a1,a2)`).
- `bound_pos_of` (Splice.v:57) / `bound_port_of_pos` (Splice.v:157) — the
  boundary-position lookup and its inverse; the source of the orientation
  dependence.
- `conn_of_bound` (Splice.v:84) / `conn_contains_bound` (Splice.v:69) — the
  connection lookup (fixed, orientation-independent).
- `freshen_pr` (Freshen.v:40) / `fresh_id` (Freshen.v:35) — the port/id
  freshening (depends only on `N`, orientation-independent).
- `rewire_endpoint_a1` (Splice.v:843) / `rewire_endpoint_a2` (Splice.v:864) —
  the in-range rewiring reduces to `rewire_at_bound` at the ordering-specific
  position.
- `rewire_endpoint_a1_handoff` (Splice.v:1306) /
  `rewire_endpoint_a2_handoff` (Splice.v:1361) — the handoff rewiring yields
  `freshen_pr` of the connection's port.
- `rewire_endpoint_cases` (Splice.v:3496) — every rewire is a no-op or a
  redirection to a freshened port.
- `rewire_endpoint_inj` (Splice.v:1832) — injectivity of the rewire.
- `wire_partner_sym` (Splice.v:5275) — the wire-partner symmetry.
- `far_endpoint_sym` (Splice.v:3941) — the far-endpoint symmetry (needs
  `well_formed N`).
- `bound_port_of_pos_inj` (Splice.v:3423) — injectivity of
  `bound_port_of_pos`.
- `mk_link_idempotent` / `mk_link_comm` — canonical-link facts.
- `net_iso` (NetIso.v:52) — the isomorphism record; `ni_links` is a
  `Permutation` of the link lists **with the agent map applied to the agent
  component only** (port numbers are preserved).

## Proposed proof structure

### ⚠️ CRITICAL FINDING: the statement is FALSE

**The LINKS subgoal (and hence the enclosing lemma) is not provable, because
it is not true.** I constructed and **computationally confirmed** a
counterexample in which `orientation_symmetric r` holds, the rule is valid
(`conn_valid` + `well_formed (ru_rhs r)`), and `N` is well-formed, yet
`splice N a b r` and `splice N b a r` are **not isomorphic** (no agent map —
identity or otherwise — makes them isomorphic).

#### Counterexample (verified by `Eval vm_compute`)

Setup: `A := unit`, `Ar _ := 2` (so `K = 2`, boundary = 4 positions).

```coq
Definition N   := mkNet unit
                   [(0,tt),(1,tt),(2,tt)]            (* agents a=0, b=1, x=2 *)
                   [((0,1),(2,1))].                  (* one link (a,1)-(x,1)  *)
Definition rhs := mkNet unit
                   [(0,tt),(1,tt)]                   (* two RHS agents        *)
                   [((0,0),(1,0))].                  (* main-main link        *)
Definition conn : list (connection unit) :=
   (EpBound 0, EpAgent (0,1)) :: (EpBound 1, EpAgent (1,2)) ::
   (EpBound 2, EpAgent (0,2)) :: (EpBound 3, EpAgent (1,1)) :: nil.
Definition r   := mkRule ((tt,tt)) rhs conn.
```

Validity checks (all confirmed by computation):
- `bound_flat conn = [0,1,2,3]` = `seq 0 4` ✓
- `agent_flat conn = [(0,1),(1,2),(0,2),(1,1)]` is a permutation of
  `interface (ru_rhs r) = [(0,1),(0,2),(1,1),(1,2)]` ✓
- irreflexive + has-bound ✓ ⇒ `conn_valid` holds.
- `N` and `ru_rhs r` are well-formed ✓.
- `orientation_symmetric r`: `fst (ru_lhs r) = snd (ru_lhs r) = tt` ✓.

The two splices (computed):

```
splice_links A Ar N 0 1 r = [ ((2,1),(3,1)), ((3,0),(4,0)) ]
splice_links A Ar N 1 0 r = [ ((2,1),(3,2)), ((3,0),(4,0)) ]
```

(where `3 = fresh_id N 0`, `4 = fresh_id N 1`).

**Why they are not isomorphic.** A `net_iso` map renames agent ids only; it
preserves each port's **port number**. The multiset of port-number pairs is
therefore an isomorphism invariant:

- `splice(0,1)`: `{(1,1), (0,0)}`
- `splice(1,0)`: `{(1,2), (0,0)}`

These differ (`(1,1) ≠ (1,2)`), so **no** agent bijection can carry one link
multiset to the other. The two splices are genuinely non-isomorphic.

#### Mechanism (why the counterexample works)

Under `Hsym` (`K = Ar (fst lhs) = Ar (snd lhs)`), the two orderings induce the
position permutation `σ` on the boundary (swap the two halves):
`σ(i) = i + K` for `i < K`, `σ(i) = i - K` for `i ≥ K` (an involution). The
physical port at position `i` under `(a,b)` is the physical port at position
`σ(i)` under `(b,a)`. The connection list `ru_conn r` is **fixed**; only the
port↔position assignment changes.

In the counterexample, the port `(a,1) = (0,1)` sits at position `0` under
`(a,b)` (whose connection hands off to RHS port `(0,1)`) and at position `σ(0)
= 2` under `(b,a)` (whose connection hands off to RHS port `(0,2)`). The two
connections target RHS ports with **different port numbers** (`1` vs `2`), so
the rewired link gets port number `1` under `(a,b)` but `2` under `(b,a)`.
Because an iso map cannot change port numbers, the resulting nets are
non-isomorphic.

#### Root cause

`orientation_symmetric r` (= `fst (ru_lhs r) = snd (ru_lhs r)`) captures only
that the two LHS **labels** coincide. It does **not** constrain the rule's
**interface** (`ru_conn`). For the two splices to be isomorphic, the interface
must be *compatible* with the half-swap `σ` — specifically, the port-number
structure must be `σ`-invariant (the connection at position `i` and the
connection at position `σ(i)` must target RHS ports with the same port number,
and wires/handoffs must be paired consistently). Nothing in the current
formalization enforces this. `sys_valid` requires `conn_valid` and
`well_formed (ru_rhs r)`, but neither implies the `σ`-compatibility.

Consequently:
1. The **enclosing lemma** `orientation_symmetric_swap` is false as stated.
2. The **LINKS subgoal with `ni_map = id`** is false (the counterexample
   refutes it directly).
3. Even in cases where the two splices *are* isomorphic (e.g. the simple
   two-handoff case where port numbers match), the iso generally requires a
   **non-identity** agent map (a permutation of the freshened RHS agents that
   undoes the `σ`-reassignment). The current proof's choice of `ni_map = id`
   is therefore too restrictive even when the statement would be true.

### Consequence for the proof structure

There is **no valid proof structure for the statement as written**. Any
decomposition of the CORE `Permutation` would ultimately have to establish a
false claim. The work must first fix the statement; only then does a proof
structure exist.

### Proposed correction (design decision — escalate)

The statement needs an additional hypothesis ensuring the interface is
`σ`-compatible. Candidate formulations (the parent/user must choose):

- **(A) Interface-symmetry hypothesis.** Add a predicate
  `interface_sigma_symmetric r` asserting that `ru_conn r` is invariant under
  the half-swap `σ` in the strong sense needed (handoff port-numbers preserved,
  wires paired with their `σ`-image). The lemma becomes
  `orientation_symmetric r -> interface_sigma_symmetric r -> net_iso ...`.
- **(B) Strengthen `orientation_symmetric`.** Redefine it to include the
  interface symmetry: `fst lhs = snd lhs /\ interface_sigma_symmetric r`.
  This changes the meaning of an existing definition (ripple effects on
  `fires_swapped_symmetric` and the diamond).
- **(C) System-level restriction.** Require the *system* to assign only
  `σ`-compatible interfaces to symmetric pairs (a `sys_valid` strengthening).
  The lemma then holds for rules drawn from such a system, but the current
  statement quantifies over an arbitrary `r`, so the statement would still
  need a premise tying `r` to the system.
- **(D) Non-identity iso map + compatibility.** Keep the statement but (i)
  drop the fixed `ni_map = id` (construct the iso map explicitly as a
  permutation of the freshened RHS agents) and (ii) add the `σ`-compatibility
  hypothesis. This is the most faithful to the intended semantics but the most
  invasive to the existing proof skeleton.

Note: even option (D) **requires** the compatibility hypothesis — the
counterexample shows the bare statement is false regardless of the iso map.

### Proof structure *under* the corrected statement (option A/D sketch)

Assuming the `σ`-compatibility hypothesis is added, the CORE
`Permutation (splice_links(a,b)) (splice_links(b,a))` decomposes as follows.
Write `splice_links(o) = P1_o ++ P2 ++ P3_o` for ordering `o ∈ {(a,b),(b,a)}`
(`P2` is identical in both).

1. **`splice_links_app_perm`** (top-level driver):
   `Permutation (P1_ab ++ P2 ++ P3_ab) (P1_ba ++ P2 ++ P3_ba)`.
   Strategy: from `Permutation (P1_ab ++ P3_ab) (P1_ba ++ P3_ba)` (lemma 4) and
   `P2 = P2`, use `Permutation_app_*` / `Permutation_trans` /
   `Permutation_sym` to reorder the concatenations. Pure `Permutation`
   bookkeeping (Stdlib `Sorting.Permutation`).

2. **`sigma` + `sigma_involutive`** (new infrastructure):
   Define `σ` (the half-swap on `0 .. 2*K-1`) and prove `σ ∘ σ = id` and the
   range facts. Pure `nat` arithmetic (`lia`).

3. **`bound_pos_swap`** (new): for a boundary port `e` of `a` or `b` in range,
   `bound_pos_of K K b a e = Some (σ (bound_pos_of K K a b e))` (with the
   `None` case handled). Relies on `bound_pos_of_a1`/`bound_pos_of_a2`
   (Splice.v:1053/1068) and `σ` arithmetic. This is the bridge between the two
   orderings.

4. **`P1P3_perm`** (the crux):
   `Permutation (P1_ab ++ P3_ab) (P1_ba ++ P3_ba)`.
   Strategy: a **case split on each original link** `l ∈ nt_links N` (not an
   induction on a measure — the structure is local to each link). For each `l`,
   classify its two endpoints by (agent ∈ {a,b,other}) × (port in/out of
   range), and the connection kind (handoff/wire) at the relevant positions.
   Under the `σ`-compatibility hypothesis, show the *contribution* of `l` to
   `P1_ab ++ P3_ab` (either a rewired link in `P1` or a materialized wire link
   in `P3`) is matched by the contribution of `l` to `P1_ba ++ P3_ba`. Assemble
   the per-link matches into a `Permutation` via `Permutation_map` /
   `Permutation_filter` / `Permutation_app`.
   - Sub-case "endpoint on other agent / out of range": kept unchanged in both
     orderings (`rewire_endpoint_kept`, `rewire_endpoint_a1_out`,
     `rewire_endpoint_a2_out`) — trivially matched.
   - Sub-case "endpoint on `a`/`b` in range, handoff": the rewire targets
     `freshen_pr` of the connection's port; `σ`-compatibility ensures the
     port-number matches, so the two contributions are equal up to the fresh
     agent permutation (lemma 5).
   - Sub-case "endpoint on `a`/`b` in range, wire": the link is dropped from
     `P1` and re-joined in `P3`; `σ`-compatibility + `wire_partner_sym`
     (Splice.v:5275) + `far_endpoint_sym` (Splice.v:3941) ensure the materialized
     wire links match.

5. **`rewire_sigma_compat`** (new, the key handoff lemma): under
   `σ`-compatibility, for an in-range endpoint `e` of `a`/`b`,
   `rewire_endpoint(a,b,r) e` and `rewire_endpoint(b,a,r) e` are equal up to
   the fresh-agent permutation induced by `σ`. Built from
   `rewire_endpoint_a1`/`_a2` + `rewire_at_bound_handoff` + `bound_pos_swap`
   + the compatibility hypothesis.

6. **`wire_sigma_compat`** (new, the key wire lemma): under `σ`-compatibility,
   the multiset of materialized wire links is invariant under the ordering
   swap. Built from `wire_link` + `bound_port_of_pos` + `σ` +
   `wire_partner_sym` + `resolve_wire_endpoint_ho` facts.

#### Dependency graph

```
sigma, sigma_involutive  ─┐
bound_pos_swap ───────────┤
                          ├──> rewire_sigma_compat ──┐
(compat hypothesis) ──────┤                          ├──> P1P3_perm ──> splice_links_app_perm
                          ├──> wire_sigma_compat ────┘
(existing rewire/wire lemmas)
```

#### Independence marking (parallelizable)

- **Group 1** (independent): `sigma` + `sigma_involutive`, `bound_pos_swap`.
  Pure arithmetic / `bound_pos_of` facts; no dependence on the compatibility
  hypothesis.
- **Group 2** (depends on Group 1 + the hypothesis): `rewire_sigma_compat` and
  `wire_sigma_compat` (independent of each other — one is about handoffs/P1,
  the other about wires/P3).
- **Group 3** (depends on Group 2): `P1P3_perm`, then `splice_links_app_perm`.

Groups 1 and the two lemmas of Group 2 can be proved in parallel (4 workers).

#### Strategy per lemma

- `sigma`, `sigma_involutive`: `lia` / case split on `i < K`.
- `bound_pos_swap`: case split on the endpoint's agent and range; reuse
  `bound_pos_of_a1`/`_a2`; `lia` for the `σ` arithmetic.
- `rewire_sigma_compat`: case split on connection kind (handoff/wire/none);
  reuse `rewire_endpoint_a1`/`_a2`, `rewire_at_bound_handoff`,
  `rewire_at_bound_wire`; apply `bound_pos_swap` + the compatibility hypothesis.
- `wire_sigma_compat`: case split on the wire's two positions; reuse
  `wire_partner_sym`, `far_endpoint_sym`, `bound_port_of_pos_inj`; apply `σ`.
- `P1P3_perm`: per-link case split (as in 4); assemble with `Permutation_*`.
- `splice_links_app_perm`: `Permutation_app_*` / `Permutation_trans` /
  `Permutation_sym` bookkeeping.

#### Induction strategy

No induction on a measure is needed. The proof is a **pure case split on link
structure** (per original link `l`, classify endpoints and connection kinds).
The only "induction" is the standard list induction inside the
`Permutation_map`/`Permutation_filter` assembly, which Stdlib handles.

## Risks and open questions

1. **The statement is FALSE** (counterexample confirmed by computation). This
   is a blocking finding: the diamond proof in `MakeMath.v` (lines 327, 457)
   relies on `orientation_symmetric_swap`, so the diamond would be unsound.
   **Must be escalated to the user** — a statement revision is a design
   decision.
2. **The statement-audit lens (lens 2) should independently confirm** the
   counterexample with a `Compute` probe (I have already done so; the exact
   terms are in the report above for reuse).
3. **Which correction is intended?** Options A–D above have different ripple
   effects. Option B changes an existing definition (`orientation_symmetric`)
   used by `fires_swapped_symmetric` and the diamond. Option C changes
   `sys_valid`. The parent/user must decide.
4. **Is the `σ`-compatibility hypothesis the *right* one?** It is necessary
   (the counterexample shows the bare statement is false), but it may not be
   the most natural formulation. The intended semantics of an
   "orientation-symmetric rule" may call for a different (perhaps stronger or
   weaker) condition. This needs design input.
5. **The fixed `ni_map = id` is too restrictive** even when the statement
   would be true. If the correction keeps an existential over the iso map, the
   proof must construct a non-identity map (a permutation of the freshened RHS
   agents). This is additional work beyond the LINKS `Permutation`.
6. **`well_formed N` is not a premise** of the current statement. Some
   existing lemmas (`far_endpoint_sym`, `rewire_endpoint_inj`, etc.) require
   `well_formed N`. If the corrected proof needs them, a `well_formed N`
   premise may also be required (another statement change).

## Recommendation

Top-3 recommended next steps:

1. **Escalate to the user (blocking).** The statement
   `orientation_symmetric_swap` is false as written; the counterexample is
   confirmed by computation. Present the counterexample and the four correction
   options (A–D) and request a design decision on the revised statement.
2. **Have the statement-audit lens (lens 2) independently confirm** the
   counterexample (reuse the exact terms in §"Counterexample") and check whether
   any of the correction options is already implicitly assumed elsewhere in the
   spec (e.g. in `docs/design.md` or the system axioms).
3. **Defer the proof structure** until the statement is fixed. Once the
   correction is chosen, instantiate the lemma decomposition in
   §"Proof structure under the corrected statement" (Groups 1–3) and dispatch
   parallel workers on the independent groups.
