# Proof Structure Analysis — S4: `sc_wl_block` (lens: Structure)

## Statement

Exact Rocq signature to be proved (line 19364):

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

Context (in scope, from the enclosing commutation section): `A Ar N r1 r2 a b c d`,
the two single splices `sc_N1` (r1 over N), `sc_N2` (r2 over N), the two
double splices `sc_N12` (r2 over sc_N1), `sc_N21` (r1 over sc_N2), the
disjointness of the agent pairs (`Hdisj`: `a`/`b` are not `c`/`d`), and the
bounds `sc_bb1`, `sc_bb2`, `sc_cb`.

Recall the blocks (lines 10778–10845):

- `wl1  = wire_links N a b r1`,  `wl2  = wire_links N c d r2`
- `wl1p = wire_links sc_N2 a b r1`, `wl2p = wire_links sc_N1 c d r2`
- `cwl1s = map crw2 (filter P2 wl1)` where `P2 l = ¬main_main(c d l) ∧ ¬inc_wb(c d r2 l)`
- `cwl2s = map crw1' (filter P1 wl2)` where `P1 l = ¬main_main(a b l) ∧ ¬inc_wb(a b r1 l)`
- `cwl_comb = cwl1_comb ++ cwl2_comb` (line 19335), the order-independent
  combined wire links (`comb_wire_link` via `comb_resolve sc_cb`).

The in-source plan (lines 19341–19363): prove both sides permute to `cwl_comb`,
then close by `Permutation_trans`.

## Landscape

Already available (cite by name):

- **`sc_wl_char`** (18427) — the single-splice↔combined bridge, sc_N2 side:
  `resolve_wire_endpoint A Ar sc_N2 a b r1 n p = Some t → ∃ t', comb_resolve (n+sc_bb2) p = Some t' ∧ t = rw2'e t'`
  (under `has_agent N (fst p)`, `fst p <> c`, `fst p <> d`). **Fully proven** — the
  template to mirror.
- **`sc_far_endpoint`** (14612) — the far-endpoint compatibility (the "crux" of the
  plan), sc_N2 side:
  `far_endpoint sc_N2 p = match far_endpoint N p with None⇒None | Some f ⇒ if is_wire_bound_pos c d r2 f then r2_jump f else Some (rw2'e f) end`.
  **Fully proven** — the template to mirror.
- **`r2res`** (13828) `= resolve_wire_endpoint N c d r2 sc_bb2`; **`r2_jump`** (13833)
  `= match wire_partner_of c d r2 f with Some f'⇒r2res f' | None⇒None`.
  **No `r1res` / `r1_jump` exist** — must be added (symmetric).
- **Endpoint rewires** (13004–13007): `rw1e` (N→sc_N1), `rw2e` (sc_N1→sc_N2),
  `rw1'e` (sc_N2→sc_N21), `rw2'e` (N→sc_N2). `rewire_endpoint` is the identity off
  its two agents (13009).
- **Link-block decompositions**: `sc_links_N2` (12792), `sc_links_N12` (12809),
  `sc_links_N21` (12855).
- **Assembly tool**: `perm_interleave` (19373) — `(x++l1++y++l2) ~ (y++l1'++x++l2')`
  from `l1~l1'`, `l2~l2'`. Used by the consumer `sc_ni_links` (19392).
- **Kept/fresh block tools**: `canon_kept` (19074), `map_ptw_link` (11918),
  `canon_cfl1`, `canon_cfl2p` (used in `sc_ni_links`).
- **Wire machinery**: `rewire_endpoint_fixed` (11136),
  `rewire_endpoint_pres_wb_ab_cd` (11241), `rewire_endpoint_pres_wb_cd_ab` (11327),
  `rw1_pres_wb2` (11415), `rw2'_pres_wb1` (11423), `rw1_fixes_c0` (11435),
  `rw1_fixes_d0` (11442), `rw2'_fixes_a0` (11512), `rw2'e_inj` (13941).
- **`sc_wl_char`'s reusable lemmas** (all in scope): `r1wb_not_r2wb` (17476),
  `r2seg_tc_cons` (17504), `r2seg_terminating` (17526),
  `filter_comb_walk_head_is_start` (17657), `sc_bound_r1_not_r2bound` (17697),
  `resolve_tchain_len` (17724), `t_chain_prefix_bound` (17789),
  `comb_walk_S_nonnil` (17837), `comb_walk_short_terminates` (17857),
  `comb_walk_stable_reduce` (17947), `r2seg_terminating_r1` (17995),
  `comb_walk_r1_tchain` (18147), `nodup_to_tnodup` (17232),
  `tnodup_to_nodup` (17244), `r2wb_nodup_len_bound` (17256).
- **`far_endpoint` basics**: `far_endpoint_sym`, `far_endpoint_Some_when_link`
  (14030), `far_endpoint_in_None_when_no_link` (14041),
  `far_endpoint_in_Some_of_unique` (14065), `r2_jump_Some_char` (15552).
- **Fresh-id separation**: `sc_p_not_in_cfl2` (13841), `sc_p_not_in_wl2` (14164),
  `fresh_id_above_all` (9647) — for the id-range discharge of the `cfl2` case.

## Proposed proof structure

### Strategy choice (evaluated)

- **(A) Both sides permute to `cwl_comb` via `Permutation_trans`** — the in-source
  plan. `cwl_comb` is already defined and "banked above" (19323–19335); reuses
  `sc_wl_char`; symmetric on both sides. **Recommended.**
- (B) Direct bijection LHS↔RHS — rejected: the two sides entangle the r1/r2
  connections differently (see Risks), so a direct bijection is harder to state
  and gives no reuse of `sc_wl_char`/`cwl_comb`.
- (C) Reuse `perm_interleave` (19373) alone — rejected as the *top-level* driver:
  it shuffles passenger blocks but does not by itself relate the wire blocks to
  `cwl_comb`. It remains useful *inside* the assembly (see `sc_wl_block_L/R`).
- (D) NoDup/multiset-count route — rejected: loses the constructive link
  correspondence and still requires the same chain accounting to get the counts.

### Lemma decomposition

**Infrastructure (definitions, no proof):**

- **D1** `r1res (f : port_ref) : option port_ref :=
    resolve_wire_endpoint A Ar N a b r1 sc_bb1 f.`
  (Symmetric to `r2res` 13828.)
- **D2** `r1_jump (f : port_ref) : option port_ref :=
    match wire_partner_of A Ar a b r1 f with
    | Some f' => r1res f' | None => None end.`
  (Symmetric to `r2_jump` 13833.)

**Group 1 — the symmetric bridge chain (mirrors the proven sc_N2 side):**

- **L1 `sc_far_endpoint_sym`** (the symmetric "crux"):
  ```coq
  Local Lemma sc_far_endpoint_sym (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpa : fst p <> a) (Hpb : fst p <> b) :
    far_endpoint A sc_N1 p
      = match far_endpoint A N p with
        | None => None
        | Some f => if is_wire_bound_pos A Ar a b r1 f
                    then r1_jump f else Some (rw1e f)
        end.
  ```
  Justification: exact mirror of `sc_far_endpoint` (14612) with r1↔r2, sc_N2↔sc_N1,
  `rw2'e`↔`rw1e`, `r2_jump`↔`r1_jump`. Discharged by the same
  `far_endpoint_sym` + wire-materialization argument.
- **L2 `sc_wl_char_sym`** (the symmetric bridge):
  ```coq
  Local Lemma sc_wl_char_sym (n : nat) (p : port_ref) (t : port_ref)
        (Hp : has_agent A N (fst p)) (Hpa : fst p <> a) (Hpb : fst p <> b) :
    resolve_wire_endpoint A Ar sc_N1 c d r2 n p = Some t ->
    exists t', comb_resolve (n + sc_bb1) p = Some t' /\ t = rw1e t'.
  ```
  Justification: exact mirror of `sc_wl_char` (18427); induction on `n`, case split
  on `far_endpoint sc_N1 p` via L1, then the r1-chain-absorption argument using the
  `comb_walk`/`r1seg` lemmas (mirror of the `r2seg_*` family).

**Group 2 — the N-side (surviving-block) bridges (coordinate bookkeeping):**

These relate the *surviving* single-splice wire links (rewired, and renamed on the
LHS) to the corresponding `cwl_comb` elements. For a surviving link the
single-rule resolution already agrees with the combined resolution (the terminal
is not wire-bound for the *other* rule, by the filter), so the only work is the
rewire/rename bookkeeping.

- **B3a `cwl1s_comb_eq`**: for `l` with `wire_link N a b r1 cc = Some l` and
  `P2 l` (survives the c d splice), `comb_wire_link a b r1 cc = Some l`.
  Justification: the r1-resolved terminals of a P2-surviving link are not
  r2-wire-bound, so `comb_resolve` stops where `resolve_r1` stopped.
- **B3b `cwl1s_renamed_id`**: for such `l`,
  `canon_rename (crw2 (rw2 l)) = l`.
  Justification: `rw2` (c d rewire) fixes the endpoints of a P2-surviving link
  (not incident to r2-wire-bound ports, not the c d main–main link) and
  `canon_rename`/`comm_map` is the identity on the resulting external ports —
  discharged by the rewire machinery (`rw2'_pres_wb1`, `rewire_endpoint_fixed`,
  `rw2'e_inj`) + the `comm_map`-fixes-external lemmas (cf. `cm_fixes_agent` 19294).
- **B4a `cwl2s_comb_eq`**: symmetric — for `l` with `wire_link N c d r2 cc = Some l`
  and `P1 l`, `comb_wire_link c d r2 cc = Some l`.
- **B4b `cwl2s_rewired_id`**: for such `l`, `crw1' (rw1' l) = l` (no `canon_rename`
  on the RHS). Mirror of B3b with r1'↔rw1'.

**Group 3 — the mixed-block (materialization) lemmas (the entanglement):**

The wire materialization of one rule, in the net where the other rule is already
spliced, must account for the combined links of **both** rules.

- **M1 `wl2p_block`**:
  ```coq
  Local Lemma wl2p_block :
    Permutation (map canon_rename wl2p)
                (cwl2_comb ++ cwl1_comb_drop).
  ```
  where `cwl1_comb_drop` is the sub-multiset of `cwl1_comb` contributed by the r1
  connections whose wire link is **dropped** by `P2` (i.e. incident to an
  r2-wire-bound port). Justification: by L2 each `wl2p` link is the
  combined-resolved pair rewired by `rw1e`; the r2 connections give `cwl2_comb`,
  and the r1 connections whose r1 chain ran into an r2 chain are re-materialized
  by the r2 splice (the "conservation" step).
- **M2 `wl1p_block`**:
  ```coq
  Local Lemma wl1p_block :
    Permutation wl1p (cwl1_comb ++ cwl2_comb_drop).
  ```
  where `cwl2_comb_drop` is the sub-multiset of `cwl2_comb` contributed by the r2
  connections whose wire link is dropped by `P1`. Justification: mirror of M1 via
  the *already-proven* `sc_wl_char` (sc_N2 side) — no new bridge needed.

**Group 4 — surviving-block assembly:**

- **S1 `cwl1s_block`**: `Permutation (map canon_rename cwl1s) cwl1_comb_keep`,
  where `cwl1_comb_keep` is the `cwl1_comb` sub-multiset for P2-surviving r1
  connections. From B3a+B3b + `map`/`filter`/`remove_dup_links` bookkeeping.
- **S2 `cwl2s_block`**: `Permutation cwl2s cwl2_comb_keep` (P1-surviving r2
  connections). From B4a+B4b.

**Group 5 — top-level assembly:**

- **A1 `sc_wl_block_L`**:
  `Permutation (map canon_rename (cwl1s ++ wl2p)) cwl_comb`.
  From S1 + M1 + `Permutation_app` + the partition
  `cwl1_comb = cwl1_comb_keep ++ cwl1_comb_drop` (up to `Permutation`).
- **A2 `sc_wl_block_R`**:
  `Permutation (cwl2s ++ wl1p) cwl_comb`.
  From S2 + M2 + `Permutation_app` + `cwl2_comb = cwl2_comb_keep ++ cwl2_comb_drop`.
- **`sc_wl_block`**: `apply (Permutation_trans A1 (Permutation_sym A2)).`

### Dependency graph

```
D1 ─┐
D2 ─┴─> L1 (sc_far_endpoint_sym) ─> L2 (sc_wl_char_sym) ─┐
                                                          ├─> M1 (wl2p_block) ─┐
B3a,B3b ─> S1 (cwl1s_block) ─────────────────────────────┤                    ├─> A1 (sc_wl_block_L) ─┐
                                                          │                    │                       ├─> sc_wl_block
B4a,B4b ─> S2 (cwl2s_block) ─────────────────────────────┤                    │                       │
sc_wl_char (existing) ─> M2 (wl1p_block) ────────────────┴────────────────────┴─> A2 (sc_wl_block_R) ─┘
```

- `D1,D2` ← no deps (definitions).
- `L1` ← `D2` (+ `far_endpoint_sym`, wire machinery).
- `L2` ← `L1` (+ `comb_walk`/`r1seg` lemmas).
- `B3a,B3b,B4a,B4b` ← rewire machinery + `comm_map` lemmas (independent of L1/L2).
- `S1` ← `B3a,B3b`; `S2` ← `B4a,B4b`.
- `M1` ← `L2` (+ chain accounting); `M2` ← `sc_wl_char` (existing) (+ chain accounting).
- `A1` ← `S1,M1`; `A2` ← `S2,M2`; `sc_wl_block` ← `A1,A2`.

### Independence marking (parallelizable groups)

- **Group 1** `{D1, D2, L1, L2}` — the symmetric bridge chain. Self-contained;
  mirrors the proven sc_N2 side. **Parallelizable.**
- **Group 2** `{B3a, B3b, B4a, B4b}` — the N-side surviving-block bridges.
  Independent of Group 1. **Parallelizable** (and internally B3∥B4).
- **Group 3** `{M1, M2}` — the mixed blocks. `M1` needs Group 1 (L2); `M2` needs
  only the existing `sc_wl_char`. `M1 ∥ M2` once their bridge deps are met.
- **Group 4** `{S1, S2}` — need Group 2. `S1 ∥ S2`.
- **Group 5** `{A1, A2, sc_wl_block}` — sequential tail; needs Groups 3+4.

Suggested worker split (≤4, disjoint regions of `Rewrite.v`):
- Worker 1: Group 1 (D1,D2,L1,L2).
- Worker 2: Group 2 (B3a,B3b,B4a,B4b).
- Worker 3: M2 + S2 (RHS-side pieces; M2 only needs the existing `sc_wl_char`).
- Worker 4: M1 + S1 (LHS-side pieces; M1 needs Worker 1's L2 — so either run
  Worker 4 after Worker 1, or fold M1 into the parent's integration).

Because `M1` depends on `L2` (Worker 1), the cleanest schedule is:
**Wave 1** = Workers 1+2 (Groups 1+2, fully independent); **Wave 2** =
Workers 3+4 (Groups 3+4); **Wave 3** = parent assembles Group 5.

### Strategy per lemma

- **D1,D2**: `Definition`, no proof.
- **L1**: mirror `sc_far_endpoint` (14612) tactic-for-tactic; `destruct
  (far_endpoint N p)`, `destruct (is_wire_bound_pos a b r1 f)`, use
  `far_endpoint_sym` + the r1 wire-materialization characterization (mirror of the
  `r2_jump` argument at 14623–14631).
- **L2**: mirror `sc_wl_char` (18427): `revert p t Hp Hpa Hpb; induction n`;
  base by `discriminate`; step by `unfold resolve_wire_endpoint`,
  `destruct (far_endpoint sc_N1 p)` via L1, then the r1-chain-absorption using the
  `comb_walk`/`r1seg` lemmas (mirror of the `r2seg_*` family). Budget: `n + sc_bb1`.
- **B3a/B4a**: `cbn` on `comb_wire_link`/`wire_link`; show the r1 (resp. r2)
  resolution terminal of a surviving link is not wire-bound for the other rule
  (by the filter `P2`/`P1` + `r1wb_not_r2wb`-style disjointness), so
  `comb_resolve` stops at the same port.
- **B3b/B4b**: `f_equal`/`change` to reduce to endpoint equalities; discharge each
  endpoint by the rewire machinery (`rw2'_pres_wb1`, `rewire_endpoint_fixed`,
  `rw2'e_inj`) + `comm_map`-fixes-external (cf. `cm_fixes_agent` 19294). Pure
  rewriting, no induction.
- **S1/S2**: `rewrite` the `wire_links`/`cwl*_comb` definitions to
  `remove_dup_links (flat_map …)`; `apply`/`constructor` the `Permutation` from the
  element-wise B-lemmas + `map`/`filter`/`remove_dup_links` lemmas
  (`In_remove_dup_links`, `In_In_remove_dup_links`).
- **M1/M2**: the chain-accounting step. `rewrite` `wl2p`/`wl1p` to
  `remove_dup_links (flat_map (wire_link sc_N1/sc_N2 …) (ru_conn …))`; use L2
  (resp. `sc_wl_char`) to rewrite each materialized link to its
  combined-resolved pair; then the **conservation** argument: the r2 (resp. r1)
  connections contribute `cwl2_comb` (resp. `cwl1_comb`), and the dropped
  opposite-rule connections are exactly re-materialized by this splice. Close with
  `Permutation_app` + the keep/drop partition.
- **A1/A2**: `Permutation_app` + `perm_interleave`-style regrouping + the
  keep/drop partition `cwl1_comb = cwl1_comb_keep ++ cwl1_comb_drop` (proved by
  `filter`/`append` bookkeeping over `ru_conn r1`).
- **sc_wl_block**: one line — `apply (Permutation_trans A1 (Permutation_sym A2)).`

## Risks and open questions

1. **The entanglement / conservation law (highest risk).** `wl2p` is indexed by
   r2 connections yet must account for the combined links of the r1 connections
   whose r1 chain ran into an r2 chain (dropped by `P2`). I could not fully
   confirm, from the definitions alone, that the re-materialized link for such an
   r1 connection is *exactly* present in `wl2p` (vs. merely multiset-equivalent
   after `remove_dup_links`). This is the crux of M1/M2 and the most likely place
   to get stuck. **Open question:** is the conservation exact per-connection, or
   only at the multiset level after dedup? A `Compute`/QuickChick probe on a
   concrete interleaved example (r1 chain hitting an r2 chain) would settle it
   before workers commit to M1/M2.
2. **`comb_resolve` is an interleaved walk, not `resolve_r2 ∘ resolve_r1`.** A
   port is never both r1- and r2-wire-bound (disjoint agents, `Hdisj`), and
   `comb_resolve` checks r1 before r2, so along a *pure* r1 chain it agrees with
   `resolve_r1`; but after an r2 jump the far endpoint can be r1-wire-bound again,
   so the walk can re-interleave. B3a/B4a rely only on the *surviving* case
   (terminal not wire-bound for the other rule), which avoids re-interleaving —
   but M1/M2 must handle the general interleaved case. Confirm the budget
   `sc_cb = sc_bb1 + sc_bb2` suffices for the interleaved walk (it should, by the
   `sc_wl_char` budget argument, but the symmetric `sc_bb1` budget in L2/M1 must
   be checked).
3. **`canon_rename`/`comm_map` bookkeeping (B3b/B4b).** The claim that
   `canon_rename ∘ crw2 ∘ rw2 = id` on P2-surviving links (and the RHS analogue
   without `canon_rename`) is a coordinate identity that hinges on the surviving
   links' endpoints being "external" (not fresh, not the spliced agents). If a
   surviving link's endpoint is a non-wire-bound port of a spliced agent, the
   identity may fail. **Open question:** can a P2-surviving r1 wire link have an
   endpoint that is a `c`/`d` port (non-wire-bound)? If yes, B3b needs the
   `comm_map`-shift case, not just the fix case.
4. **Keep/drop partition.** `cwl1_comb = cwl1_comb_keep ++ cwl1_comb_drop` (up to
   `Permutation`) requires splitting `remove_dup_links (flat_map … (ru_conn r1))`
   by the `P2` predicate on the *materialized* link. Dedup can move elements
   across the split if two connections materialize the same link. Low risk but
   needs a `remove_dup_links`-compatible partition lemma.
5. **MCP `\/` gotcha** (given): in L2/M1/M2 statements and proofs, avoid explicit
   type annotations containing `\/`; use `or` or `pose proof (lemma …) as H`.

## Recommendation

Top-3 next steps:

1. **Probe the conservation law before dispatching workers.** Run a `Compute` /
   QuickChick probe on a concrete net where an r1 wire chain hits an r2 wire
   chain (interleaved), and check that
   `multiset (map canon_rename (cwl1s ++ wl2p)) = multiset cwl_comb` and the RHS
   analogue. This validates the "both sides permute to `cwl_comb`" strategy and
   pins down whether M1/M2 conservation is per-connection or multiset-level
   (Risk 1). Cheap, and de-risks the hardest sub-lemmas.
2. **Dispatch Wave 1 in parallel**: Worker 1 on Group 1 (`D1,D2,L1,L2` — mirror
   `sc_far_endpoint`/`sc_wl_char`), Worker 2 on Group 2 (`B3a,B3b,B4a,B4b` —
   rewire/`comm_map` bookkeeping). These are fully independent and each is a
   mirror of already-proven material, so they are the lowest-risk, highest-value
   first moves.
3. **Then Wave 2** (Worker 3: `M2,S2`; Worker 4: `M1,S1`) and parent-assembled
   Wave 3 (`A1,A2,sc_wl_block`). Hold M1 until L2 (Worker 1) is merged, since
   M1 depends on it.

**Single hardest sub-lemma: `M1` (`wl2p_block`)** (and its mirror `M2`). It is the
only sub-lemma requiring the global chain-accounting / conservation argument —
showing that the r2 wire materialization in `sc_N1` re-materializes exactly the
combined links of the r1 connections dropped by `P2`, in addition to the r2
connections' own combined links, at the multiset level after `remove_dup_links`.
Every other sub-lemma is either a mirror of proven material (L1,L2), local
rewriting (B3*,B4*), or mechanical `Permutation` assembly (S*,A*). M1/M2 are where
the interleaved `comb_resolve` walk (Risk 2) and the dedup-sensitive partition
(Risk 4) meet, and where a wrong assumption about per-connection vs. multiset
conservation (Risk 1) would surface.
