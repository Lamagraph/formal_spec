# Proof Structure Analysis — S2: orientation_symmetric_swap (lens: Statement Audit)

## Statement

The exact Rocq signature to be discharged (src/INet/ListNet.v:505-508):

```rocq
Lemma orientation_symmetric_swap :
  forall (N : Net) (a b : id) (r : Rule),
    orientation_symmetric r ->
    net_iso (splice N a b r) (splice N b a r).
```

where:
- `orientation_symmetric r = fst (ru_lhs r) = snd (ru_lhs r)` (ListNet.v:89-90).
- `splice N a b r = raw_splice P.A Ar N a b r` (ListNet.v:94-95), with `Ar := sys_arity P.S`.
- `net_iso` is the record in NetIso.v:52-65 (`ni_map`, `ni_agents`, `ni_inj`, `ni_links`).
- The interface (NetSig.v:332-335) has **NO** `well_formed N` premise; the concrete lemma must match.

## VERDICT: the statement is FALSE

**The statement is not true as stated.** There exists a **well-formed** net `N` and an
orientation-symmetric rule `r` such that `splice N a b r` and `splice N b a r` are **not**
isomorphic. Adding a `well_formed N` premise would **not** fix it (the counterexample net is
well-formed). The `Admitted` at ListNet.v:528 cannot be discharged with this statement.

### Counterexample (verified by `Eval vm_compute`)

**Setup** (agent labels `A = nat`; arity `Ar_probe` with `Ar_probe 0 = 2`, `Ar_probe 1 = 3`,
`Ar_probe 2 = 2`, `Ar_probe 3 = 2`):

- Net `N_probe` (**well-formed** — see "Well-formedness" below):
  - Agents: `a = (0, 0)`, `b = (1, 0)`, `c = (2, 1)` (labels 0, 0, 1).
  - Links: `((0,0),(1,0))`, `((0,1),(2,0))`, `((0,2),(2,1))`, `((1,1),(2,2))`, `((1,2),(2,3))`.
- Rule `r_probe` (orientation-symmetric, `ru_lhs = (0, 0)`):
  - RHS: agents `Y = (0, 2)`, `Z = (1, 3)`, no links.
  - Boundary (4 positions, `Ar 0 + Ar 0 = 2 + 2`), **interleaved** between Y and Z:
    - Position 0 (a's port 1): hand-off to `(Y, 0)`.
    - Position 1 (a's port 2): hand-off to `(Z, 0)`.
    - Position 2 (b's port 1): hand-off to `(Y, 1)`.
    - Position 3 (b's port 2): hand-off to `(Z, 1)`.

**Computed result** (`Eval vm_compute in nt_links (raw_splice nat Ar_probe N_probe 0 1 r_probe)`):

| splice | links | unordered port-pairs |
|---|---|---|
| `splice N 0 1 r` | `((2,0),(3,0))`, `((2,1),(4,0))`, `((2,2),(3,1))`, `((2,3),(4,1))` | `{0,0}`, `{0,1}`, `{1,2}`, `{1,3}` |
| `splice N 1 0 r` | `((2,0),(3,1))`, `((2,1),(4,1))`, `((2,2),(3,0))`, `((2,3),(4,0))` | `{0,1}`, `{1,1}`, `{0,2}`, `{0,3}` |

(Here `3 = fresh_id N 0` is the freshened `Y`, `4 = fresh_id N 1` the freshened `Z`, and `2`
is the surviving agent `c`.)

**Why they are not isomorphic.** A `net_iso` map `f : nat -> nat` renames agents but
**preserves ports**: the `ni_links` clause (NetIso.v:60-64) maps a link
`((a1,p1),(a2,p2))` to `mk_link (f a1, p1) (f a2, p2)`, and `mk_link` only re-orders the two
ends. Hence the **multiset of unordered port-pairs** over the links is an isomorphism
invariant. The two splices have different port-pair multisets (`{0,0}` occurs in the first but
not the second), so **no** `net_iso` exists between them.

The agents of the two splices are identical (`(2,1)::(3,2)::(4,3)::nil` in both), confirming the
difference is purely in the links.

### Root cause

The statement assumes only `orientation_symmetric r` (the two LHS labels are equal). But the
splice's **rewiring** depends on the rule's **boundary** (`ru_conn`), which assigns a's and b's
ports to boundary positions (Splice.v:438-450, `rewire_endpoint`):

- In `splice(a,b)`: a's port p → position `p-1`; b's port p → position `k + (p-1)` (k = Ar(fst lhs)).
- In `splice(b,a)`: b's port p → position `p-1`; a's port p → position `k + (p-1)`.

Swapping the orientation **swaps which boundary positions** a's and b's ports map to. Unless the
boundary's hand-off/wire structure at position i is "compatible" with the structure at position
k+i, the two splices produce **different link structures** that no agent renaming can reconcile.
`orientation_symmetric r` constrains only the LHS labels, **not** the boundary, so it is
**insufficient** to guarantee isomorphism.

## Answers to the critical questions

**Q1 — Is the statement TRUE without a `well_formed N` premise?**
**NO.** It is FALSE even *with* a `well_formed N` premise: the counterexample net `N_probe` is
well-formed (unique ids; valid links with in-range ports; port-injective; canonical links;
distinct ends — all verified). Adding `well_formed N` would not rescue the statement.

**Q2 — Is the identity iso the right choice?**
**NO.** The identity map is not the right choice in general:
- In the counterexample, **no** map (identity or otherwise) works — the splices are not
  isomorphic at all.
- Even when the splices *are* isomorphic (e.g. a **block-symmetric** boundary where a's ports
  all hand off to one RHS agent and b's to another), a **non-trivial** map (swapping the two
  freshened RHS agents) is what witnesses the iso, not the identity.
- The existing skeleton's use of the identity map (ListNet.v:513) is therefore not justified in
  general; the agents clause it proves (ListNet.v:514-526) is fine, but the links clause cannot
  be closed by the identity map.

**Q3 — Consistency of `orientation_symmetric r = fst (ru_lhs r) = snd (ru_lhs r)`.**
The definition is **consistent** with how the LHS symmetry is used in the splice
(`rewire_endpoint` uses `Ar (fst (ru_lhs r))` and `Ar (snd (ru_lhs r))`, equal under `Hsym`).
But it is **insufficient**: it constrains only the LHS labels, not the boundary (`ru_conn`),
which is what actually determines the rewiring and hence the link structure. No mismatch in the
encoding — the gap is that the premise is too weak for the conclusion.

## Landscape

- `net_iso` record (NetIso.v:52-65): `ni_map`/`ni_agents`/`ni_inj`/`ni_links`. The `ni_links`
  clause canonicalizes via `mk_link` and renames agents only (ports preserved) — the source of
  the port-pair invariant used above.
- `raw_splice` / `splice_links` / `rewire_endpoint` / `rewire_at_bound` (Splice.v:415-512): the
  rewiring machinery. `rewire_endpoint` (Splice.v:438-450) is where the orientation-dependent
  position assignment happens.
- `splice_agents` (Splice.v:461-463): symmetric in `a1, a2` (drops both, appends the same
  freshened RHS agents) — why the agents clause is easy.
- `orientation_symmetric` (ListNet.v:89-90): `fst (ru_lhs r) = snd (ru_lhs r)`.
- Call sites (MakeMath.v:327, :457): the swapped-pair case of the diamond. Premises available
  there: `well_formed N` (Hwf1), `fires N a b r1` (Hf1), `fires N b a r1` (derived from Hf2),
  `orientation_symmetric r1` (Hos). The statement consumes **only** `Hos`.

## Well-formedness of the counterexample net

`N_probe` satisfies all five `well_formed` conjuncts (Net.v:189-203):
- `wf_ids`: `NoDup [0;1;2]` — true.
- `wf_links`: every link joins present agents with in-range ports (a,b have arity 2 → ports
  0,1,2; c has arity 3 → ports 0,1,2,3; all link ports in range).
- `wf_ports`: the end-list `(0,0),(1,0),(0,1),(2,0),(0,2),(2,1),(1,1),(2,2),(1,2),(2,3)` is
  `NoDup` — verified by `Eval vm_compute`.
- `wf_canonical`: all five links satisfy `l = mk_link (fst l) (snd l)` — verified (all `true`).
- `wf_ends`: no link has equal ends — verified by inspection of the five links.

So the counterexample holds on a well-formed net; a `well_formed N` premise would not help.

## Risks and open questions

1. **Soundness of the confluence theorems.** MakeMath.v uses `orientation_symmetric_swap` in the
   swapped-pair case of `diamond`/`diamond_bounded` (:327, :457). If the statement is false,
   those theorems are proved *under a false assumption* — i.e. not actually proved. This is a
   soundness risk for the whole confluence result, not just this lemma.
2. **What is the correct statement?** The two splices are isomorphic iff the rule's boundary is
   "symmetric" under the half-swap (position i ↔ position k+i). Candidates for a corrected
   premise:
   - a boundary-symmetry condition on `ru_conn` (invariant under the half-swap); or
   - a reformulation in terms of the `step` relation rather than the raw `splice`; or
   - restructuring the confluence proof so the swapped case does not require this iso.
3. **Reachability.** The counterexample requires a system where `r_probe` fires at both `(a,b)`
   and `(b,a)` (set `sys_arity`/`sys_rules` accordingly). Such a system exists, so the
   counterexample **is** reachable in the confluence proof's context — the false axiom would be
   invoked on it.

## Recommendation

1. **Escalate to the user (statement revision is a design decision).** The statement is FALSE as
   stated; per the Blocked Work Protocol the parent must escalate rather than silently weaken or
   re-prove it. Carry the counterexample (above) as the handoff evidence.
2. **Pin down the correct formulation.** Determine the minimal premise that makes
   `splice N a b r ≅ splice N b a r` true (most likely a boundary half-swap symmetry on
   `ru_conn`, or a `step`-level reformulation). This is the crux of the fix.
3. **Audit the confluence proof's dependence.** Check whether `diamond`/`diamond_bounded` can be
   restructured to avoid the raw-splice swap iso, or whether a corrected statement suffices at
   the two call sites (where `well_formed N` and both `fires` are already available).
