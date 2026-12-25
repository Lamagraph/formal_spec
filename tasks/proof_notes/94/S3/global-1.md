# Global analysis — #94 S3 (Phase 3: two workers blocked)

- **Branch / HEAD:** `feature/94-confluence`, HEAD `2b559f1` (worker-e checkpoint
  on top of the `0eb618e` named in the tasking; `dune build` green per tasking,
  not re-run). No `.v` file was edited and nothing was committed. All probes
  below are in-memory `rocq-mcp` `Compute` checks (preamble imports + probe
  definitions mirroring the section-local definitions at
  `src/INet/Commutation.v:883-968, 11579-11600, 17927-17942`); the probe
  definitions were re-derived from those lines, and the baseline instance
  reproduces analysis-1's values exactly.
- **Method note:** instances 4 and 5 below were designed to satisfy the section
  hypotheses (`Hwf`, `Hap_*`, `Hdisj`, `Hr*`, `Hc*`, `Hol*`) — distinct agent
  ids, canonical/port-unique links, boundary and agent coverage checked by
  construction — but no proof term for those hypotheses was built in the
  probe. Positive instances therefore support, not prove, a statement;
  a refutation would need the hypotheses discharged. No instance refuting
  any of (a)–(d) was found.

## Statement

Target (the only `Admitted` in the file, `Commutation.v:18997-19000`):

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

Items audited, with the names used in the Phase-1 reports (the `_ho` lemmas
do not yet exist in the file):

| Item | Statement |
|---|---|
| (a) | `NoDup (map canon_rename wl2p_nc)` |
| (a') | `NoDup cwl2s` — injectivity of `crw1'` on the filtered `wl2` |
| (a'') | `NoDup (map canon_rename cwl1s)` — mirror NoDup bullet for `sc_wl_A_ho` |
| (b) | `wl1p_raw_disjoint`: `In l wl1p_raw_nc -> ~ In l wl1p_raw_x` (equivalently for the deduped `wl1p_nc`/`wl1p_x`) |
| (b') | `wl2p_raw_disjoint`: mirror, `wl2p_raw_nc` vs `wl2p_raw_x` |
| (c) | `sc_wl_B_nc_ho : Permutation (map canon_rename wl2p_nc) cwl2s` |
| (d) | `sc_wl_A_ho : Permutation (map canon_rename cwl1s) wl1p_nc` |

The `NoDup_Permutation` bullets are: (c) needs (a) and (a'); (d) needs
(a'') and `NoDup wl1p_nc` (trivial: `NoDup_remove_dup_links`).
`wl1p_nc`, `wl1p_x`, `wl2p_nc`, `wl2p_x` are all `remove_dup_links` of
raw `flat_map`s split by `is_crossing_*_conn`.

## Landscape

### Why global injectivity fails, and why that is not the question

`comm_map M M1 M2 x` (`Shift.v:52-55`) is the identity for
`x <= min M M1`, `shift M2 M x` for `x <= M1`, and `shift M M1 x`
otherwise. It is not injective on `nat`:

```
Compute (comm_map 5 6 4 5, comm_map 5 6 4 6) = (5, 5).
```

The collision is between the identity block and the `M1`-block, and it
needs `M2 < M`. But `M1`, `M2` are not free: if `r1`'s RHS is non-empty,
`sc_M1 = sc_M + 1 + U1` (`U1` = max RHS agent id of `r1`); if it is
empty, `sc_M1 <= sc_M` (max kept agent after removing `a,b`). Mirror for
`sc_M2`. The three endpoint classes that actually occur in a splice
resolution are therefore constrained in exactly the places where
`comm_map` collides — see the Verdicts.

### Endpoint classes of a splice resolution

For a `sc_N1` (`r2`) resolution, the banked
`scN1_res_of_comb_ho_strong` gives, per comb terminal `e`, either a
fresh-sc_N1 terminal (`freshen_pr A sc_N1 pr`, `r2` hand-off) or
`rw1e e`, which is `e` (unbound) or `freshen_pr A N pr` (`r1` hand-off,
`rw1e_fresh_of_handoff`). So every endpoint of a `wl2p` link is one of:

1. **plain** — an `N` agent id, not `c`/`d` in range (the comb terminal
   is wire-bound for neither rule);
2. **fresh_N** — `sc_M + 1 + u`, `u` an `r1` RHS agent id;
3. **fresh_sc_N1** — `sc_M1 + 1 + u'`, `u'` an `r2` RHS agent id.

The plain class is the load-bearing restriction: a plain terminal is
an agent of `N` other than `c,d`, hence it survives in `sc_N2`, so
`x <= sc_M2` (and, by the same argument on the `rw1e` side, `x <= sc_M1`
up to the port-0 caveat in Risks). The analogous three classes hold for
`wl1p` (with `sc_N2`) and for `N`-level `wl1`/`wl2` before rewiring.

### The walk transition, and why endpoint-determination fails but
### wire-level crossing may not

Let `T(s) = wire_partner_of (far_endpoint s)` when the far endpoint is
wire-bound, and stop (at the terminal / hand-off port) otherwise.
`T` is injective: `far_endpoint` is injective by `wf_ports` (a port
occurs in exactly one link) and `wire_partner_of` is an involution on
wire-bound ports. Hence the predecessor chain to a comb terminal is
unique — there is no branching. But a starting port `x` is
non-crossing iff the *suffix* of its chain from `x` contains no
`r2`-wire step, and a suffix can drop the `r2` step that an ancestor
had. So same `sc_N2` resolution does **not** imply same `N` resolution:

```
instance N2 (see Verdicts (b)):
  N-resolve (1,1) = Some (3,1)   sc_N2-resolve (1,1) = Some (5,1)
  N-resolve (1,3) = Some (5,1)   sc_N2-resolve (1,3) = Some (5,1)
```

Worker G's endpoint claim is false. The wire-level claim is different:
a wire connection `{u, s}` is a transition edge of a chain (or the
first-state pairing of two chains), and if an `r2` step sits at chain
position `k`, then every wire in that component crosses — wires at
position `<= k` through the `u`-side (whose segment runs back through
the `r2` state), wires after `k` through the `s`-side. So crossing
should be a function of the *pair* of comb terminals of the link, not
of the connection. This is the invariant to prove; it is not proved
yet, and it is not the endpoint statement.

## Verdicts

### (a) `NoDup (map canon_rename wl2p_nc)` — **TRUE (unproven, strong argument; not false)**

No counterexample was found, and the `(5,6,4)` triple that suggested
one is realizable but harmless. Instance 5 (`a=1, b=2, c=3, d=5`,
`r1` RHS agent `(0,0)`, arity 2, both positions hand-offs; `r2` RHS
empty, two wires):

```
(sc_M, sc_M1, sc_M2) = (5, 6, 4)          (* the prompt's triple *)
wl2p_nc = [((4,1),(6,1)); ((4,2),(6,2))]
map canon_rename wl2p_nc
       = [((4,1),(5,1)); ((4,2),(5,2))]   (* NoDup *)
```

`comm_map 5 6 4 6 = 5` does send the fresh_N id `6` onto `5`, but `5`
is `d`: a plain `r2`-resolution terminal is never `c`/`d` in range,
so no `wl2p_nc` link has a plain endpoint `5` to collide with. The
two fresh images differ by port number (`1` vs `2`).

Proof route (three classes, images pairwise disjoint):
- plain `x`: `x <= sc_M2` (kept in `sc_N2`; if `r2` RHS is non-empty
  `sc_M2 = sc_M + 1 + U2 > sc_M >= x`). Its `comm_map` image is `x`
  (when `sc_M1 >= sc_M`) or, when `sc_M1 < sc_M`, still `x` because a
  plain terminal is not `a`/`b` in range either, hence kept in
  `sc_N1` and `x <= sc_M1 = min sc_M sc_M1`.
- fresh_N `M+1+u`: image is `sc_M2+1+u` (both RHS non-empty) or
  `sc_M2+1+u` via the `shift M2 M` branch when `sc_M2 < sc_M`
  (then `r2` RHS is empty, so fresh_sc_N1 is absent). In both cases
  `> sc_M2 >=` every plain `x`, and `>= sc_M2+1 > sc_M1+1+U2`-range
  bound for fresh_sc_N1 images when both are present.
- fresh_sc_N1 `sc_M1+1+u'`: image `sc_M+1+u'`, which is `> sc_M >=`
  plain `x` and `<= sc_M+1+U2 < sc_M+2+U2 <=` every fresh_N image.

Within a class the map is injective (port preserved; `u`/`u'`
recovered from the image). Lift to links via `mk_link` canonicality
and per-endpoint injectivity. **Do not attempt global `comm_map`
injectivity** — it is false; the class restriction is essential.

### (a') `NoDup cwl2s` — **TRUE (unproven, same pattern)**

`crw1'` freshens only `a`/`b` hand-off endpoints, relative to `sc_N2`;
the filtered `wl2` excludes `r1`-wire-bound links, so `a`/`b`
endpoints are hand-off ports. Endpoint classes of `crw1' l`:
plain `N` ids not in `{a,b,c,d}`; fresh_N `sc_M+1+u'` (`r2`
hand-offs, untouched by `crw1'`); fresh_sc_N2 `sc_M2+1+u` (`a`/`b`
hand-offs). Plain `x` is kept in `sc_N2`, so `x <= sc_M2`; fresh_N
`<= sc_M+1+U2 = sc_M2` when `r2` RHS is non-empty (and absent when
empty); fresh_sc_N2 `>= sc_M2+1` exceeds both. Within-class
injectivity via `freshen_pr` injectivity plus uniqueness of the
hand-off port for a boundary position (`conn_valid`). Instance 5
again: `cwl2s = [((4,1),(5,1)); ((4,2),(5,2))]` — the fresh_sc_N2
id `5` numerically equals `d`, but no plain `5` occurs.

### (a'') `NoDup (map canon_rename cwl1s)` — **TRUE (unproven, same pattern)**

Composition `canon_rename ∘ crw2` on filtered `wl1`: classes are
plain (not `a`/`b`, and not `c`/`d` hand-off after `crw2` — those go
to fresh_sc_N1, and `c`/`d` wire-bound links are filtered out), so
plain `x <= min sc_M1 sc_M2`; fresh_N (`r1` hand-offs, image
`sc_M2+1+u > sc_M2`); fresh_sc_N1 (`c`/`d` hand-offs, image
`sc_M+1+u'`, between plain and fresh_N when both RHS are non-empty).
Instance 4 (below) gives `cwl1s = [((5,1),(23,1))]`,
`map canon_rename cwl1s = [((5,1),(16,1))]`. The `NoDup wl1p_nc`
bullet for (d) is free (`NoDup_remove_dup_links`).

### (b) `wl1p_raw_disjoint` — **TRUE (unproven-but-plausible; no counterexample after serious probing)**

No mixed-status duplicate was found. Probes `N2` and `N3` (longer
chains with one `r2` wire) give, e.g.:

```
N3: wl1p_raw_nc = nil
    wl1p_raw_x  = [((5,1),(5,2)); ((5,1),(5,2)); ((5,1),(5,2))]
```

— duplicates occur only *within* `x`, where `remove_dup_links`
already handles them; never across `nc`/`x`. The invariant to prove
is the wire-level one stated in Landscape: for an `r1` wire `cc`
with `sc_N2` link `mk_link t_e t_f`,

> `is_crossing_r1_conn cc = true` iff the maximal `T`-predecessor
> chain to `e` contains an `r2`-wire step, or the chain to `f` does.

The chain is unique by `T`-injectivity, so the right-hand side is a
function of the link alone. The proof skeleton: a wire is either a
first-state pairing `{s0_E, s0_F}` (crossing iff either chain has an
`r2` step — immediate) or a transition edge `{u_i, s_{i+1}}` in a
chain; if the first `r2` step of the chain is at position `k`, then
for `i < k` the `s_{i+1}`-side crosses (suffix contains the `r2`
step) and for `i >= k` the `u_i`-side crosses (its segment runs back
through `u_k`, whose far endpoint is the `r2` state). This replaces
Worker G's (false) endpoint determination. Hand-off terminals,
cycles/fuel, and the `is_main_main_link` clause need care — see
Risks — but none produced a counterexample.

### (b') `wl2p_raw_disjoint` — **TRUE (unproven-but-plausible)**

Mirror of (b) with `r1`/`r2` swapped: same `T`-chain argument, now
"contains an `r1`-wire step". No counterexample found (instance 5:
`wl2p_raw_nc = [((4,1),(6,1)); ((4,2),(6,2))]`,
`wl2p_raw_x = nil`).

### (c) `sc_wl_B_nc_ho` — **TRUE (unproven, supported by a nontrivial probe)**

Membership is the comb-terminal case split of analysis-1 §3
(`bridge_ep`/`cm_fresh1`/`cm_fresh2p`, `comb_terminal_not_abcd` +
`cm_fixes_agent` instead of `HabM1`), plus the HO existence form of
`resolve_N_Some_of_scN1_Some`. The `NoDup` bullets are (a) and (a'),
both TRUE above, so the `NoDup_Permutation` route is viable.
Nontrivial probe (instance 4: `a=1,b=2,c=3,d=4`, `r1` RHS agent `6`,
`r2` RHS agent `7`, `M=8, sc_M1=15, sc_M2=16`):

```
wl2p_nc = [((8,1),(15,1))]      (* 15 = fresh_N of r1 hand-off *)
map canon_rename wl2p_nc = [((8,1),(23,1))]
cwl2s = [((8,1),(23,1))]        (* 23 = fresh_sc_N2 of r1 hand-off *)
```

The identity lemmas of the `Hnoho` proof are false here (`15 ≠ 23`),
but the `Permutation` holds.

### (d) `sc_wl_A_ho` — **TRUE (unproven, supported by the same probe)**

Same probe: `cwl1s = [((5,1),(23,1))]` (`23` = fresh_sc_N1 of the
`r2` hand-off endpoint `(3,2)`), `map canon_rename cwl1s =
[((5,1),(16,1))] = wl1p_nc`. `NoDup` bullets are (a'') and the free
`NoDup wl1p_nc`.

## Risks and open questions

1. **Port-0 terminals.** The plain-class bounds assume a resolution
   terminal is never `(a,0)`, `(b,0)`, `(c,0)` or `(d,0)`. This
   should follow from `wf_ports`: port `0` of `a`/`c` (resp. `b`/`d`)
   already occurs in the main–main link, so it cannot be the far
   endpoint of a bound port. It is not banked as a lemma; all three
   NoDup arguments need it (or a direct `x <= sc_M1` / `x <= sc_M2`
   argument for the port-0 case, which fails as stated).
2. **Hand-off fresh variants in (b)/(b').** A comb terminal that is
   a hand-off port gives a fresh terminal (`freshen_pr A sc_N2 pr`
   or `freshen_pr A N pr`), not `e` itself. The invariant must be
   stated on the comb terminal `e`, and sameness of the fresh
   terminal must be shown to imply sameness of `e` (injectivity of
   `freshen_pr` plus uniqueness of the hand-off connection for a
   boundary position).
3. **Cycles and fuel.** `T` injective on a finite set gives chains
   or cycles; a cycle has `wire_link = None` (fuel
   `Ar(a)+Ar(b)` exhausted), so it contributes to neither raw list.
   The proof must route through `wire_link_Some_char` and the banked
   `scN*_res_of_comb_ho_strong` (arbitrary comb fuel `B`), not through
   an unbounded `T` iteration.
4. **Degenerate links `mk_link t t`.** If `Res(x) = Res(partner(x))`
   for a wire, the link is `(t,t)`; whether this can occur (and what
   crossing means then) was not settled by the probes. Likely ruled
   out by the first-state pairing argument, but it is a subcase to
   check explicitly.
5. **Membership halves of (c)/(d) are not yet banked HO.** The
   statements are supported, but the reverse directions still need
   the HO `resolve_N_Some` existence lemmas assembled with the
   per-endpoint comb equations. The blocked work was in the `NoDup`
   and disjointness bullets, not (primarily) membership.
6. **Probe limits.** Instances 2–5 were `Compute`-checked only;
   section hypotheses were verified by construction, not by proof
   terms. A future worker should re-verify instance 4/5 hypotheses
   once, then reuse them as regression probes.

## Recommendation

**Do not abandon the partition / `NoDup_Permutation` route — none of
(a), (a'), (a''), (b), (b'), (c), (d) is false.** The two blocks are
proof-route errors, not statement errors: global `comm_map`
injectivity (Worker F) and endpoint-level crossing determination
(Worker G). Pivot both workers to:

1. **Terminal classification + kept-agent bounds** — a lemma that
   every endpoint of `wl2p` (resp. `wl1`, `wl2`) is plain /
   fresh_N / fresh_sc_N1 (resp. mirror) with the bounds
   `plain <= sc_M1`, `plain <= sc_M2`, `M1 = sc_M+1+U1` or `<= sc_M`
   (and `M2` mirror), plus the port-0 exclusion. From this, (a),
   (a') and (a'') follow by the image-disjointness table above.
2. **`T`-injectivity and the wire-level crossing invariant** for
   (b)/(b') — uniqueness of the predecessor chain to a comb
   terminal, first-state pairing, and the position-`k` argument.
   State the invariant on comb terminals, with hand-off fresh
   variants folded in from the start.
3. Then discharge `sc_wl_A_ho` / `sc_wl_B_nc_ho` (membership as in
   analysis-1/2, `NoDup` from step 1) and the two partitions
   (step 2 + `remove_dup_links_app_disjoint`), and assemble
   `sc_wl_block` by `Permutation_app` as in analysis-2.

If step 2 stalls on hand-off/fuel details, the fallback is a raw
`flat_map` assembly — but there is currently no evidence that any
statement in the partition approach is false, so do not weaken
`sc_wl_block`, do not add `Hnoho` or `HabM1`, and do not switch
assembly strategy on speculation.
