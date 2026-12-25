# Global analysis — #94 S3: design gaps for (a) `canon_rename` injectivity on `wl2p_nc` and (b) `wl1p_nc`/`wl1p_x` disjointness

- **HEAD / branch at investigation:** `2b559f1` (`feature/94-confluence`), **not** the
  `0eb618e` stated in the tasking. All `file:line` references below are at `2b559f1`.
  The Phase-1 analyses (`analysis-{1..4}.md`) were at `6e75842`; since then the HO
  bridges have landed (see Landscape), so this report re-bases the two blocked facts
  (a)/(b) on the current file. `sc_wl_block` is still `Admitted`
  (`src/INet/Commutation.v:18997-19000`).
- **Lens:** design gaps / missing infrastructure only. No `.v` file was edited.
  Statements were checked with `rocq_query` (file mode, `src/INet/Commutation.v`);
  `comm_map 5 6 4 5 = comm_map 5 6 4 6 = 5` was verified by
  `Eval vm_compute in (comm_map 5 6 4 5, comm_map 5 6 4 6)`.

## Statement

Target, `Commutation.v:18997-18998` (inside `Section Commutation`, `:62-83`,
hypotheses `Hwf`, `Hap_ab`, `Hap_cd`, `Hdisj`, `Hr1`, `Hr2`, `Hc1`, `Hc2`, `Hol1`–`Hol4`):

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```

The two blocked facts, re-based at `2b559f1`:

(a) **NoDup / injectivity.** Any `NoDup_Permutation` discharge of the
non-crossing half (e.g. an HO `sc_wl_B_nc`: `Permutation (map canon_rename wl2p_nc) cwl2s`)
needs `NoDup (map canon_rename wl2p_nc)`. Since `wl2p_nc` is already
`NoDup` (`remove_dup_links`, `Commutation.v:17933`), this is injectivity of
`canon_rename` on `wl2p_nc`. `comm_map` alone cannot give it:
`comm_map M M1 M2 x = x` if `x <= min M M1`, else `shift M2 M x` if `x <= M1`,
else `shift M M1 x` (`src/INet/Shift.v:52-55`), and the `vm_compute` above
shows the two blocks collide. `sc_ni_inj` (`Commutation.v:797-799`) is
injectivity of `comm_map` on agents of `sc_N12` only — it does not apply to
`sc_N1` links.

(b) **Partition disjointness.** `wl1p_raw_nc` / `wl1p_raw_x`
(`Commutation.v:11587-11600`) and `wl2p_raw_nc` / `wl2p_raw_x`
(`:17927-17942`) split by `is_crossing_r1_conn` (`:11579-11584`) /
`is_crossing_r2_conn` (`:11605-11610`), both defined from the **N-level**
`wire_link`. After `remove_dup_links`, the parts are disjoint only if two
`r1` connections materialising the same `sc_N2` link have the same crossing
status. The `sc_N2` resolution does not determine the N resolution
endpoint-wise (the workers' `Compute` counterexample, consistent with the
prefix counterexample in §Proposed proof structure, (b) step 3): the same
comb terminal can be reached by a walk whose first jump is `r2` and by a
shorter suffix walk with no `r2` jump. The only plausible route is the
pair-level invariant: for a wire connection, crossing is a property of the
combined-walk component between its two comb terminals, not of one start.

## Landscape

### What has landed since Phase 1 (do not reprove)

- Forward `sc_N2 → comb`: `scN2_res_comb_ho_strong` (`:17329-17339`) and the
  strengthened trichotomy `comb_resolve_exists_of_scN2_resolve_ho`
  (`:14812`). Converse: `scN2_res_of_comb_ho_strong` (`:14660-14670`),
  `scN1_res_of_comb_ho_strong` (`:17110-17121`).
- Non-crossing bridges: `bridge_r2_nc_ho` (`:16350`), `bridge_r1_nc_ho`
  (`:17230-17234`, conclusion `canon_rename l1 = crw1' lN`), per-endpoint
  `bridge_r2_ep_ho` (`:16301`), `bridge_r1_ep_ho` (`:17183-17190`),
  `comb_of_N_resolve_non_r2_ho` (`:15714`), `comb_of_N_resolve_non_r1_ho`
  (`:15890`).
- Crossing bridges: `bridge_r1_x` (`:18684`), `bridge_r2_x_preimage`
  (`:18936-18941`). Partition bookkeeping: `wl_partition_raw`
  (`:17946`), `remove_dup_links_app_disjoint` (`:17980-17984`).

So (a) and (b) are the remaining inputs; the bridges are not.

### Combined walk

`comb_walk` (`:1017-1036`) and `comb_next` (`:6978-6993`): from a start `bs`,
take `far_endpoint A N bs`; if the far endpoint `e` is `r1`-wire-bound, jump
to `wire_partner_of … r1 e`; else if `r2`-wire-bound, jump to its `r2`
partner; else stop. `comb_resolve_from_walk` (`:1132-1137`) ties
`comb_resolve n p = Some e` to `comb_walk n p = pre ++ bl :: nil` with
`far_endpoint A N bl = Some e` and `e` unbound for both rules.
Existing: `comb_walk_suffix` (`:7822-7824`: a sub-walk from a node occurring
in a walk is the corresponding suffix), `comb_walk_prefix_of_terminated`
(`:8022-8025`), `comb_walk_stable_at_stop` (`:7970-7989`),
`comb_walk_prefix_mono` (`:7777-7806`), `comb_walk_succ` (`:7142-7146`,
requires a `comb_resolve` premise), `comb_walk_nodup_term` (`:7396-7398`).
`comb_walk_comparable` does not exist.

`comb_commonality_r1_jump` (`:14012`), `comb_commonality_r1_jump_rev`
(`:14034`), `comb_commonality_r2_jump` (`:14312`) and
`comb_resolve_of_r1res` (`:13965`), `comb_resolve_of_r2res` (`:14264`)
transport a `comb_resolve` result across a single-rule resolution chain.
They are **resolve-level**, not walk-list level; see the partner-reversal gap
below.

### Rewire maps — the mismatch behind (a)

```coq
(* link level, :887-890 *)  rw1  := rewire_link A Ar N     a b r1
                            rw2' := rewire_link A Ar N     c d r2
                            rw2  := rewire_link A Ar sc_N1 c d r2
                            rw1' := rewire_link A Ar sc_N2 a b r1
(* endpoint level, :3131-3134 *) rw1e := rewire_endpoint A Ar N     a b r1
                            rw2e := rewire_endpoint A Ar sc_N1 c d r2
                            rw1'e := rewire_endpoint A Ar sc_N2 a b r1
                            rw2'e := rewire_endpoint A Ar N     c d r2
```

`crw2` (`:955`) uses `rw2`/`rw2e`; `crw1'` (`:956`) uses `rw1'`/`rw1'e`.
The only injectivity lemmas in the file are the **N-relative** ones:

```coq
Local Lemma rw2'e_inj (x p : port_ref) :        (* :4153-4155 *)
  rw2'e x = p -> fst p <= max_agent_id A N -> x = p.
Local Lemma rw1e_inj (x p : port_ref) :        (* :4173-4175 *)
  rw1e x = p -> fst p <= max_agent_id A N -> x = p.
```

They are proved from `rewire_endpoint_char` (`:4115-4117`: rewire is
identity or a `freshen_pr`) plus `fresh_id > max_agent_id`. They do **not**
apply to `rw2e`/`rw1'e` (different nets), and even their own shape — an
output bound `<= max_agent_id A N` — misses the fresh-output case that
actually occurs for hand-off endpoints. There is no `rw2e_inj` and no
`rw1'e_inj` (`rocq_query` confirms).

Useful existing pieces for the correct versions: `rewire_to_freshen_is_handoff_bound`
(`src/INet/WireSeparation.v:1383-1394`: a `N`-port rewiring to a freshened
port is a hand-off boundary port, with `pos`/`c`/`handoff_port` witnesses),
`bound_pos_of_Some_inv` / `bound_port_of_pos_inj` (via
`Search bound_port_of_pos`), `sc_M1_ge_fresh1` (`:340-354`),
`fresh_id_scN1_gt_scM1` (`:3077-3080`). Missing mirrors:
`sc_M2_ge_fresh2` (proof is inline at `:648-659`, inside
`img_F2p_le_M2`) and `fresh_id_scN2_gt_scM2` (one `lia` after unfolding).

## Proposed proof structure

All lemmas are `Local Lemma`s inside `Section Commutation` (section
variables implicit in the statements below).

### Common core: comb-terminal inversion

```coq
Local Lemma comb_terminal_unique_of_sc_terminal (p t : port_ref) :
  is_wire_bound_pos A Ar a b r1 p = true ->
  resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 p = Some t ->
  exists! (B : nat) (e : port_ref),
    comb_resolve B p = Some e /\
    (t = rw2'e e \/
     exists pr i cc, is_bound_port … a b e = true /\
       wire_partner_of A Ar a b r1 e = None /\
       bound_pos_of … a b e = Some i /\ conn_of_bound A (ru_conn r1) i = Some cc /\
       In cc (ru_conn r1) /\ handoff_port A cc = Some pr /\
       t = freshen_pr A sc_N2 pr).
```

Skeleton: `scN2_res_comb_ho_strong` (`:17329`) for existence. Uniqueness:
if `t = rw2'e e` and `fst t <= max_agent_id A N`, `rw2'e_inj` (`:4153`)
gives `e = t`; if `t = freshen_pr A N pr` (the `rw2'e` fresh branch),
`rewire_to_freshen_is_handoff_bound` gives `e = bound_port_of_pos … pos`,
so `e` is determined by `pos`, and `pos` by `pr` through `conn_valid`
(`agent_flat` is a permutation, `src/INet/Agent.v:149-150`); if `t` is
`freshen_pr A sc_N2 pr`, the same argument with `bound_pos_of_Some_inv`.
**Gap:** `rewire_to_freshen_is_handoff_bound` needs `has_agent A sc_N2
(fst e)` for the `a b` hand-off ports; there is no `surv_scN2` helper
(the `sc_N1` analogue is `surv_scN1`, `:3188`). Prove a 10-line mirror
from `splice_agents` filtering, as in `sc_M1_ge_fresh1`.

### (b) Comb-walk comparability

**Step 1 — predecessor uniqueness.** True, and cheap.

```coq
Local Lemma comb_next_inj (x y z : port_ref) :
  comb_next x = Some z -> comb_next y = Some z -> x = y.
```

Skeleton: unfold `comb_next` (`:6978`), destruct `far_endpoint x` /
`far_endpoint y`. Both `r1`: `wire_partner_inj`
(`src/INet/ResolveWalk.v:152-158`, needs `Hap_ab`, `Hc1`) gives the two
far endpoints equal, then `far_endpoint_same_far_eq` (`ResolveWalk.v:87-89`,
`Hwf`) gives `x = y`. Both `r2`: symmetric. Mixed: `z` is then both
`r1`-wire-bound (partner of an `r1` far endpoint) and `r2`-wire-bound, so
`fst z ∈ {a,b} ∩ {c,d}` by `r1bound_ab_port` (`:6326`) /
`r2bound_cd_port` (`:6346`) via `wire_bound_implies_bound` — contradiction
with `Hdisj`. No `link_unique` call is needed directly; `link_unique`
(`src/INet/Net.v:1027`) is what `far_endpoint_same_far_eq` is built on
(through `wf_ports`). This is the step that makes the functional graph
`comb_next` a disjoint union of paths (indegree ≤ 1, outdegree ≤ 1).

**Step 2 — walk-only successor.** `comb_walk_succ` (`:7142`) needs
`comb_resolve … = Some t`; the walk-only version follows from
`comb_walk_suffix` (`:7822`):

```coq
Local Lemma comb_walk_succ_walk (B : nat) (p : port_ref) :
  forall (pre : list port_ref) (q r : port_ref) (rest : list port_ref),
    comb_walk B p = pre ++ q :: r :: rest -> comb_next q = Some r.
```

Skeleton: `comb_walk_suffix` gives
`comb_walk (B - length pre) q = q :: r :: rest`; destruct
`B - length pre` (0 is impossible, the walk would be `nil`); rewrite
`comb_walk_step` (`:6997`), destruct `comb_next q` (`None` gives
`q :: nil`, impossible; `Some e'` gives `e' = r` by injection).

**Step 3 — suffix compatibility.** True as stated, but **insufficient
alone** (see the false step below).

```coq
Local Lemma comb_walk_suffix_compat (B B' : nat) (p q bl : port_ref)
    (pre pre' : list port_ref) :
  comb_walk B p = pre ++ bl :: nil ->
  comb_walk B' q = pre' ++ bl :: nil ->
  comb_next bl = None ->
  (exists K, comb_walk B' q = K ++ comb_walk B p) \/
  (exists K, comb_walk B p = K ++ comb_walk B' q).
```

Skeleton: induction on `B`, generalising `B'`, `q`, `pre'`. Rewrite both
walks with `comb_walk_step` and destruct `comb_next p`, `comb_next q`.
If either is `None`, that head is `bl` and the other walk is
`pre' ++ bl :: nil`, so the trivial suffix (the other side) applies.
If both are `Some`, strip the heads (`comb_walk_step_Some`, `:7756`) and
apply the IH to the tails. Lift the IH: if the tail of `q` is
`K ++ tail_p`, either `K = nil` (then the tails are equal, their heads
are both successors of `p` and `q`, so `p = q` by Step 1, walks equal),
or `K = K0 ++ [prev]` (nonempty decomposition); then
`comb_walk_succ_walk` on the `q`-walk gives `comb_next prev = Some p'`,
and Step 1 gives `prev = p`, so the `q`-walk is `(q :: K0) ++ p`-walk.
The other IH case is symmetric. Budgets need no normalisation: the
`comb_next bl = None` hypothesis plus the head-peeling induction handles
`B`, `B'` directly; `comb_walk_stable_at_stop` / `comb_walk_prefix_of_terminated`
are only needed if the caller first wants a common budget.

**False step (do not use):** "same last port `bl` (hence same comb
terminal `e`, since `far_endpoint bl = Some e` and `far_endpoint` is
injective) ⇒ same `r2`-jump presence in the two walks." Counterexample
in the functional graph: walks `p :: x :: bl :: nil` (jump from `p` is
`r2`) and `q :: bl :: nil`, with `q = x` (forced by Step 1: both `x` and
`q` have successor `bl`, so their far endpoints coincide). The second
walk is a suffix of the first but has no `r2` jump. This is exactly the
workers' `Compute` counterexample to per-endpoint determination of the
N resolution. Suffix compatibility must be combined with the partner
structure.

**Step 4 — crossing, endpoint-wise, in walk terms.**

```coq
Local Definition comb_jump_is_r2 (x : port_ref) : bool :=
  match far_endpoint A N x with
  | Some e => negb (is_wire_bound_pos A Ar a b r1 e)
              && is_wire_bound_pos A Ar c d r2 e
  | None => false
  end.

Local Lemma crossing_ep_iff_walk_r2 (n : nat) (p qN : port_ref) :
  resolve_wire_endpoint_ho A Ar N a b r1 n p = Some qN ->
  (is_wire_bound_pos A Ar c d r2 qN = true <->
   exists x, In x (comb_walk n p) /\ comb_jump_is_r2 x = true).
```

Skeleton: induction on `n`, unfolding `resolve_wire_endpoint_ho`
(`src/INet/WireResolve.v:70-98`) and `comb_walk` together. Far endpoint
`r1`-wire-bound: both step to the partner, IH. Far endpoint `r2`-wire-bound
(and not `r1`): resolution returns it (left true), `comb_next` is `Some`
its partner, so `x = p` witnesses the right. Far endpoint unbound:
resolution returns it (not `r2`-wire-bound), walk is `p :: nil`, no jump.
`r1`-bound with partner `None` (hand-off): resolution returns
`freshen_pr A N pr` (not `r2`-wire-bound — the fresh-id argument already
used at `Commutation.v:13988-13997`), walk is `p :: nil`, no jump.

**Step 5 — partner reversal / component invariant. This is the critical
missing infrastructure.** Steps 1–4 give, for one connection `cc` with
partner starts `bi`, `bj`,

```
is_crossing_r1_conn cc = true
  <-> (walk_has_r2_jump (comb_walk bi) \/ walk_has_r2_jump (comb_walk bj))
       \/ (comb terminals are (c,0),(d,0))     (* main-main clause *)
```

(the main-main clause: `is_main_main_link c d l` at `:11582` forces the
two N terminals to be `(c,0)`, `(d,0)`, which are not wire-bound, so the
walks have no `r2` jump and the comb terminals are those main ports; the
converse — main-pair comb terminals ⇒ crossing — holds whether or not a
walk has an `r2` jump). What is missing is that the left-hand disjunction
depends only on the comb-terminal **pair**, not on which partner pair was
chosen. State it as:

```coq
Local Lemma comb_terminal_pair_has_r2_unique
    (bi bj bi' bj' : port_ref) (ei ej : port_ref) :
  is_wire_bound_pos A Ar a b r1 bi = true ->
  is_wire_bound_pos A Ar a b r1 bj = true ->
  wire_partner_of A Ar a b r1 bi = Some bj ->
  (* same three hypotheses for bi', bj' *)
  comb_resolve B1 bi = Some ei -> comb_resolve B2 bj = Some ej ->
  comb_resolve B1' bi' = Some ei -> comb_resolve B2' bj' = Some ej ->
  (exists x, In x (comb_walk B1 bi) /\ comb_jump_is_r2 x = true) \/
  (exists x, In x (comb_walk B2 bj) /\ comb_jump_is_r2 x = true)
  <->
  (exists x, In x (comb_walk B1' bi') /\ comb_jump_is_r2 x = true) \/
  (exists x, In x (comb_walk B2' bj') /\ comb_jump_is_r2 x = true).
```

(Orientation swap `ei ↔ ej` is handled by the symmetric case.) Proof
route: Step 3 makes each primed walk a suffix of an unprimed walk ending
at the same terminal. A suffix can *lose* an `r2` jump in the dropped
prefix (Step 3 false step). The compensation is the partner: if `bi'`
occurs in the `bi` walk, then `bj'` (its partner) is reached from the
predecessor of `bi'`, and the `bj'` walk visits, in reverse order, the
far endpoints of the prefix nodes — so an `r2`-bound prefix node becomes
an `r2` jump in the `bj'` walk. The needed lemma, in the form that makes
the induction go through, is:

```coq
Local Lemma walk_partner_prefix_far (B : nat) (p q : port_ref)
    (pre rest : list port_ref) :
  comb_walk B p = pre ++ q :: rest ->
  is_wire_bound_pos A Ar a b r1 q = true ->
  wire_partner_of A Ar a b r1 q = Some q' ->
  exists B', forall x, In x pre ->
    exists y, In y (comb_walk B' q') /\ far_endpoint A N y = Some x.
```

Then an `r2`-bound `x ∈ pre` gives `y ∈ comb_walk B' q'` with
`far_endpoint y = Some x`, i.e. `comb_jump_is_r2 y = true` (using
disjointness to exclude `x` being `r1`-wire-bound). **This lemma is not
proved and has no direct precedent:** `comb_resolve_of_r1res`
(`:13965-14006`) and `comb_resolve_of_r2res` (`:14264`) do the same
reversal at `comb_resolve` level by induction on the resolution fuel,
peeling one `comb_resolve` step with `far_endpoint_sym` and
`wire_partner_sym`; the walk-list version needs last-element
decomposition of `pre` plus `comb_walk_suffix` to re-anchor the induction
at the predecessor of `q`. Budget for a real proof, not a rewrite.

**Step 6 — disjointness.**

```coq
Local Lemma is_crossing_r1_conn_eq_of_wire_link_scN2
    (cc1 cc2 : connection A) (l : port_ref * port_ref) :
  In cc1 (ru_conn r1) -> In cc2 (ru_conn r1) ->
  wire_link A Ar sc_N2 a b r1 cc1 = Some l ->
  wire_link A Ar sc_N2 a b r1 cc2 = Some l ->
  is_crossing_r1_conn cc1 = is_crossing_r1_conn cc2.
```

Skeleton: `wire_link_Some_char` on both sides gives partner starts
(`wire_partner_of_bound_pos`, `wire_partner_sym`) and `sc_N2` terminals;
`mk_link` equality gives the terminal pair up to orientation; the common
core (comb-terminal inversion) gives the same comb-terminal pair
`{ei, ej}`; Step 4 + Step 5 give equality of the crossing booleans
(main-main clause via the `(c,0),(d,0)` terminal pair). The mirror
`is_crossing_r2_conn_eq_of_wire_link_scN1` is symmetric. Disjointness of
`wl1p_nc`/`wl1p_x` and `wl2p_nc`/`wl2p_x` then follows by unfolding the
raw definitions (`:11587`, `:17927`) and `In_remove_dup_links`, and
`remove_dup_links_app_disjoint` (`:17980`) closes the partition
`Permutation`s together with `wl_partition_raw` (`:17946`).

### (a) Link-level injectivity

**Step 1 — endpoint injectivity for the spliced-net rewires.** The
`rw1e_inj`/`rw2'e_inj` shape is right but the nets and bounds are wrong;
state the versions actually needed, on the domain that occurs in wire
links (N ports, or `freshen_pr A N` of an RHS port of the *other* rule):

```coq
Local Lemma rw1'_inj_on_N_ports (x y : port_ref) :
  (has_agent A N (fst x) \/ exists pr, x = freshen_pr A N pr /\
     In (fst pr) (map fst (nt_agents (ru_rhs r2)))) ->
  (same for y) ->
  rw1' x = rw1' y -> x = y.
Local Lemma rw2e_inj_on_N_ports (x y : port_ref) : (* mirror, r1 / sc_N1 *)
  (has_agent A N (fst x) \/ exists pr, x = freshen_pr A N pr /\
     In (fst pr) (map fst (nt_agents (ru_rhs r1)))) ->
  (same for y) ->
  rw2e x = rw2e y -> x = y.
```

Skeleton: `rewire_endpoint_char` (`:4115`) splits each of `rw1' x`,
`rw1' y` into identity / `freshen_pr A sc_N2 pr`. Identity/identity:
done. Identity/fresh: the identity output has agent `<= sc_M` (N port)
or `<= sc_M2` (`freshen_pr A N` of an `r2` RHS port, via the missing
`sc_M2_ge_fresh2`), while a fresh output has agent
`fresh_id A sc_N2 _ > sc_M2` — contradiction. Fresh/fresh:
`rewire_to_freshen_is_handoff_bound` (`WireSeparation.v:1383`) gives
`x = bound_port_of_pos … pos`, `y = bound_port_of_pos … pos'` with
`handoff_port` witnesses; `conn_valid`'s `agent_flat` permutation
(`Agent.v:149-150`) forces the same `handoff` port, hence the same
connection and `pos = pos'`, hence `x = y`. **Non-crossing is not used
here** — injectivity holds on the whole wire-link domain; the
non-crossing hypothesis only matters for the bridge applications below.
(Gap: the `has_agent A sc_N2` premise for `a b` ports in the fresh
inversion, as in the common core.)

**Step 2 — link-level.**

```coq
Local Lemma crw1'_inj_on_nc (l1 l2 : port_ref * port_ref) :
  In l1 wl2 -> In l2 wl2 ->
  is_crossing_r2_conn_of_link … = false -> (* equivalently: l1, l2 in the cwl2s filter *)
  is_crossing_r2_conn_of_link … = false ->
  crw1' l1 = crw1' l2 -> l1 = l2.
Local Lemma crw2_inj_on_nc (l1 l2 : port_ref * port_ref) :
  In l1 wl1 -> In l2 wl1 ->
  (* non-crossing for r1, i.e. in the cwl1s filter *) ->
  crw2 l1 = crw2 l2 -> l1 = l2.
```

Skeleton: `wire_link_Some_of_In_wire_links_r2` (`:17737`) writes each `l` as `mk_link qi qj` from a `wire_link N … = Some`
hypothesis, so endpoints are in the Step-1 domain; `crw1'` unfolds to
`mk_link (rw1'e qi) (rw1'e qj)` (as at `:17247-17252`). Endpoint
injectivity gives `{qi, qj} = {qi', qj'}` as a set; `l1`, `l2` are
`mk_link`-canonical, so `l1 = l2` (handle `qi = qj` separately — then
both endpoints of both links coincide by injectivity). This gives
`NoDup cwl2s` and `NoDup cwl1s` via `NoDup_filter` + `NoDup_map`.

**Step 3 — `sc_N1` link uniqueness given the N link (non-crossing).**

```coq
Local Lemma scN1_link_unique_of_N_link (cc1 cc2 : connection A) (lN l1 l2 : port_ref * port_ref) :
  In cc1 (ru_conn r2) -> In cc2 (ru_conn r2) ->
  wire_link A Ar N c d r2 cc1 = Some lN ->
  wire_link A Ar N c d r2 cc2 = Some lN ->
  is_crossing_r2_conn cc1 = false -> is_crossing_r2_conn cc2 = false ->
  wire_link A Ar sc_N1 c d r2 cc1 = Some l1 ->
  wire_link A Ar sc_N1 c d r2 cc2 = Some l2 -> l1 = l2.
```

Skeleton: per endpoint, `comb_of_N_resolve_non_r1_ho` (`:15890`) gives
the comb terminal `e` from the N terminal `q`, uniquely: either `q = e`,
or `q = freshen_pr A N pr` with `e = bound_port_of_pos … i` (uniqueness
by `bound_pos_of_Some_inv` + `conn_pos_in_range` range premise).
`scN1_res_of_comb_ho_strong` (`:17110`) then gives the `sc_N1` terminal
uniquely: `rw1e e` if `is_bound_port r2 e = false`, else
`freshen_pr A sc_N1 pr` with `pr` determined by `e`'s bound position.
This is the uniqueness content already implicit in the proof of
`bridge_r1_ep_ho` (`:17183-17225`, congruence on `i`/`cc`/`pr` at
`:17212-17214`). Mirror: `scN2_link_unique_of_N_link` via
`comb_of_N_resolve_non_r2_ho` (`:15714`) + `scN2_res_of_comb_ho_strong`.

**Step 4 — `canon_rename` injectivity on `wl2p_nc`.**

```coq
Local Lemma canon_rename_inj_on_wl2p_nc (l1 l2 : port_ref * port_ref) :
  In l1 wl2p_nc -> In l2 wl2p_nc ->
  canon_rename l1 = canon_rename l2 -> l1 = l2.
```

Skeleton: `In_remove_dup_links` + unfolding `wl2p_raw_nc` (`:17927`)
gives `cc1`, `cc2` with `wire_link sc_N1 … = Some l1/l2` and
`is_crossing_r2_conn = false`. `bridge_r1_nc_ho` (`:17230`) gives N
links `lN1`, `lN2` with `canon_rename l1 = crw1' lN1`,
`canon_rename l2 = crw1' lN2`; Step 2 gives `lN1 = lN2`; Step 3 gives
`l1 = l2`. Then `NoDup (map canon_rename wl2p_nc)` follows from
`NoDup_remove_dup_links` and injectivity on `In` elements (stdlib
`NoDup_map_inv` converse). The mirror for `wl1p_nc` / `crw2` /
`bridge_r2_nc_ho` (`:16350`) is symmetric.

### Unification assessment

Yes, partially — and the shared part is worth factoring once. Both (a)
and (b) need **"the link determines the walk path"**:

- (a) non-crossing: the N link determines the comb terminal
  (`comb_of_N_resolve_non_*_ho`), and the comb terminal determines the
  spliced link (`scN*_res_of_comb_ho_strong`). No jump occurs, so no
  partner reversal is needed; the common core (comb-terminal inversion)
  plus Step 3 is enough.
- (b) crossing: the `sc_N2` link determines the comb-terminal *pair*
  (common core), but a single endpoint's walk is only determined up to
  a suffix (Step 3). The pair-level invariant (Step 5) is the extra
  ingredient that (a) does not need.

What must **not** be unified: `canon_rename` injectivity. It is false in
general (the `vm_compute` above; `mk_link` also identifies orientations),
and `sc_ni_inj` covers only `sc_N12` agents. (a) works only because
`bridge_r1_nc_ho`/`bridge_r2_nc_ho` rewrite `canon_rename` of a
spliced link as a `crw` of the N link, moving injectivity to the
rewire level (Step 1–2), where `conn_valid` uniqueness — not `comm_map`
— does the work. (b) does not need `canon_rename` injectivity at all;
it needs walk comparability.

## Risks and open questions

1. **Step 5 (partner reversal) is the critical path and is unproved.**
   Suffix compatibility (Step 3) is provable from `comb_next_inj` +
   `comb_walk_succ_walk`, but the naive per-endpoint inference is false
   (concrete counterexample in Step 3). Whether `walk_partner_prefix_far`
   is true in the stated form, or needs the resolve-level formulation
   of `comb_resolve_of_r1res` (`:13965`), is the main open question.
   If it resists, the fallback is a resolve-level component invariant
   proved by induction on resolution fuel, carrying the `r2`-bound
   witness instead of a walk list.
2. **Main-main clause.** `is_main_main_link` (`:11582`) is not a jump
   phenomenon. The Step-5 invariant must be stated with the
   `(c,0),(d,0)` terminal-pair disjunct, or the main-main case will be
   silently dropped. Port-0 non-wire-boundness needs the small lemmas
   already used in `comb_terminal_not_abcd` (`:16552-16574`).
3. **Fresh-branch inversion.** `rw2'e_inj` (`:4153`) only fires when
   `fst p <= max_agent_id A N`; the `rw2'e e = freshen_pr A N pr`
   branch and the `freshen_pr A sc_N2 pr` branch escape it. Both the
   common core and Step 1 need `rewire_to_freshen_is_handoff_bound`
   plus a missing `has_agent A sc_N2`/`sc_N1` survival helper for the
   fired agents and `conn_valid` uniqueness of the `handoff` port
   (no existing lemma; from `agent_flat` permutation,
   `src/INet/Agent.v:149-150`).
4. **Missing trivial mirrors.** `sc_M2_ge_fresh2` and
   `fresh_id_scN2_gt_scM2` do not exist (the `sc_M1`/`sc_N1` versions
   are `:340` and `:3077`; the `sc_M2` bound is inline at `:648-659`).
   Cheap, but every `rw1'` argument needs them.
5. **Orientation / degeneracy.** `mk_link` equality is unordered;
   Steps 2–6 all need the `qi = qj` degenerate case handled, and the
   `ei ↔ ej` orientation swap in Step 6. `mk_link_comm` and the
   `PortRefOrder.leb` case split (as at `:17247-17252`) are the
   existing pattern.
6. **HEAD drift.** The tasking said `0eb618e`; the checkout is
   `2b559f1` with uncommitted `tasks/detailed_plan.md` changes. Workers
   should re-confirm their base and re-check line numbers before
   inserting; several HO lemmas cited above landed after Phase 1 and
   change what is still missing.
7. **Do not** attempt: `canon_rename` involution/idempotence,
   `canon_rename_inj` on all of `wl2p`/`wl1p` (only the `_nc` parts),
   `sc_ni_inj` on `sc_N1`/`sc_N2` links, or dropping `Hnoho` from
   `sc_wl_A`/`sc_wl_B_nc` (Phase-1 analyses 1–4; still valid).

## Recommendation

Do (a) first — it is independent of (b) and unblocks both non-crossing
halves. Order: `sc_M2_ge_fresh2` + `fresh_id_scN2_gt_scM2` (trivial
mirrors) → `rw1'_inj_on_N_ports` / `rw2e_inj_on_N_ports` → `crw1'_inj_on_nc`
/ `crw2_inj_on_nc` → `scN1_link_unique_of_N_link` (mirror) →
`canon_rename_inj_on_wl2p_nc`. Then attack (b) as a separate,
gated subtask: `comb_next_inj` → `comb_walk_succ_walk` →
`comb_walk_suffix_compat` (all provable from existing infrastructure),
then `walk_partner_prefix_far` / `comb_terminal_pair_has_r2_unique`
with `comb_resolve_of_r1res` as the template — do not start the
partition assembly on `remove_dup_links_app_disjoint` until the partner
lemma is proved or refuted. Factor the common core
(`comb_terminal_unique_of_sc_terminal`) once and reuse it in both.
