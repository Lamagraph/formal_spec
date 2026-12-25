# Statement-correctness audit — #94 S3 (`bridge_r2_x` / `bridge_r1_x` / `sc_wl_A` / `sc_wl_B_nc` / `sc_wl_block`)

- **HEAD / branch:** `6e75842`, `feature/94-confluence` (`dune build` green, per tasking).
- **Lens:** statement correctness only. No `.v` file was edited. No `rocq-mcp`
  tool was exposed in this session, so the counterexamples below are
  hand-computed directly from the definitions (every arithmetic step is
  `Shift.v:37-55` / `Freshen.v:35-41` unfolding once `sc_M, sc_M1, sc_M2`
  are identified). A worker should re-verify them with `vm_compute`
  before citing them as machine-checked.
- **Bottom line:** `bridge_r2_x` as stated (HO, `sc_N2 -> canon_rename -> sc_N1`)
  is **FALSE**, even with `HabM1`. Its mirror `bridge_r1_x`
  (`sc_N1 -> canon_rename -> sc_N2`) is **TRUE**. The `Hnoho` versions of
  `sc_wl_A` / `sc_wl_B_nc` do not drop `Hnoho` by deleting it — their
  identity lemmas are **FALSE** HO — but the two `Permutation` statements
  themselves are **TRUE** HO via the comb-terminal case split.
  `sc_wl_block` itself is **TRUE** as written, but only after replacing
  `bridge_r2_x` by a preimage form and proving partition /
  crossing-status well-definedness. The detailed_plan S3 blocker
  "canon_rename involution on sc_N2 wire links" does not exist.

## Statement

All lemmas live in `Section Commutation`
(`src/INet/Commutation.v:62-83`): variables `A Ar N a b c d r1 r2` with
`Hwf Hap_ab Hap_cd Hdisj Hr1 Hr2 Hc1 Hc2 Hol1`–`Hol4`.  No `Hnoho`
and no `HabM1 : a <= sc_M1 /\ b <= sc_M1` is available in general.
`sc_N1 := raw_splice A Ar N a b r1`, `sc_N2 := raw_splice A Ar N c d r2`
(`:101-102`); `sc_M := max_agent_id A N`, `sc_M1`, `sc_M2` similarly
(`:107-109`).

Targets audited, as tasked:

1. **HO `bridge_r2_x`** (mirror of `bridge_r2_x_noho`, `:14979`):
   ```coq
   In cc1 (ru_conn r1) -> is_crossing_r1_conn cc1 = true ->
   wire_link A Ar sc_N2 a b r1 cc1 = Some l1 ->
   exists cc2, In cc2 (ru_conn r2) /\
     wire_link A Ar sc_N1 c d r2 cc2 = Some (canon_rename l1).
   ```
2. **HO `bridge_r1_x`** (mirror): input `wire_link A Ar sc_N1 c d r2 cc2 = Some l2`,
   `is_crossing_r2_conn cc2 = true`, output `exists cc1, In cc1 (ru_conn r1) /\
   wire_link A Ar sc_N2 a b r1 cc1 = Some (canon_rename l2)`.
3. **HO `sc_wl_A`** (`:15956-15959`, currently `Hnoho`):
   `Permutation (map canon_rename cwl1s) wl1p_nc`; and **HO `sc_wl_B_nc`**
   (`:16718-16721`, currently `Hnoho`):
   `Permutation (map canon_rename wl2p_nc) cwl2s`.
4. **`sc_wl_block`** (`:17005-17008`, currently `Admitted`):
   `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)`.

## Landscape

### The three fresh bases, and why `canon_rename` is one-directional

`fresh_id A N a = max_agent_id A N + 1 + a` (`src/INet/Freshen.v:35-36`);
`freshen_pr A N pr = (fresh_id A N (fst pr), snd pr)` (`:40-41`).
`comm_map M M1 M2 x` (`src/INet/Shift.v:52-55`) is the identity for
`x <= min M M1`, `shift M2 M x` for `x <= M1`, else `shift M M1 x`.

The two banked fresh lemmas go **only one way** in `canon_rename`'s
direction (`sc_N12 -> sc_N21`):

- `cm_fresh1` (`:3027-3028`): `comm_map (fresh_id A N x) = fresh_id A sc_N2 x`
  (needs `In x (map fst (nt_agents (ru_rhs r1)))`).
- `cm_fresh2p` (`:3085-3086`): `comm_map (fresh_id A sc_N1 x) = fresh_id A N x`
  (no premise; such ids exceed `sc_M1` by construction).

There is no lemma `comm_map (fresh_id A sc_N2 x) = ...` and none
`comm_map (fresh_id A N x) = fresh_id A sc_N1 x`, and the definition
gives neither: `fresh_id A sc_N2 x = sc_M2 + 1 + x` falls in the
`shift M2 M` branch if `<= sc_M1` and in the `shift M M1` branch
otherwise, i.e. `comm_map (fresh_id A sc_N2 x)` is
`x + sc_M2 + 1 + (sc_M2 - sc_M)` resp. `x + sc_M2 + 1 - (sc_M1 - sc_M)`,
neither of which is `sc_M + 1 + x` in general.  The same applies to
`fresh_id A N x` with `x` an **r2**-RHS agent id: `cm_fresh1` is
inapplicable (wrong RHS), and arithmetically
`comm_map (sc_M + 1 + x) = sc_M2 + 1 + x` if `<= sc_M1`, else
`2*sc_M + 1 + x - sc_M1` — never `sc_M1 + 1 + x` except by coincidence.

`canon_rename l = mk_link (fst (cm_pair_link l)) (snd (cm_pair_link l))`
(`:883-884`), `cm_pair_link` applying `comm_map` to both endpoint ids
(`:877-879`); `canon_rename_mk_link` (`:10162-10165`) reduces it to
per-endpoint `comm_map`.  `wire_link` (`src/INet/WireResolve.v:105-119`)
materializes `mk_link qi qj` from `resolve_wire_endpoint_ho` in the
indicated net, and `resolve_wire_endpoint_ho` (`:70-98`) returns
`freshen_pr A N pr` at a hand-off terminal, with `N` the net passed in.
Hence a resolution in `sc_N2` can return `freshen_pr A sc_N2 pr`
(r1 hand-off) or, via `rw2'e` on an r2-hand-off terminal,
`freshen_pr A N pr`; a resolution in `sc_N1` can return
`freshen_pr A sc_N1 pr` (r2 hand-off) or, via `rw1e`,
`freshen_pr A N pr`.

The HO converse lemmas already banked in S2 classify exactly this:
`scN2_res_of_comb_ho_strong` (`:14660-14670`): from `comb_resolve B p = Some e`,
`p` r1-wire-bound, the `sc_N2` resolution is `Some (rw2'e e)` if `e` is
not r1-bound, or `Some (freshen_pr A sc_N2 pr)` if `e` is r1-bound
(hand-off); `scN1_res_of_comb_ho_strong` (`:16155-16165`) is the mirror
(`rw1e e` / `freshen_pr A sc_N1 pr`).  `rw2e_fresh_of_handoff` (`:16244-16250`)
gives `rw2'e e = freshen_pr A N pr` for an r2-hand-off `e`;
`rw1e_fresh_of_handoff` (`:16224-16229`) is the mirror.  The endpoint
bridges that *do* exist are in the forward direction only:
`bridge_ep` (`:11265-11267`, `comm_map (rw2e e) = rw2'e e`) and
`bridge_ep_r1` (`:11383`, still requiring `HabM1`).
`cross_resolve_comm_ho` (`:16913-16919`) is the proved HO crux in the
forward direction (`sc_N1` resolution -> `comm_map` -> `sc_N2` resolution);
the S2 issue statement in the reverse direction was found false
(`tasks/detailed_plan.md:99-107, 135-143`).

### Crossing predicates

`is_crossing_r1_conn cc` (`:11579-11584`) is `false` if
`wire_link A Ar N a b r1 cc = None`, else whether the **N** link is the
`c d` main link or incident to an r2-wire-bound port.  It is an
N-level, *wire-bound* (not *bound*) test: an N terminal that is an
r2-hand-off port makes the connection non-crossing, although the
`sc_N2` resolution then returns a freshened port.  `wl1p_raw_nc` /
`wl1p_raw_x` (`:11587-11600`) partition `wire_links sc_N2` by this
predicate and `wire_link A Ar sc_N2`; `wl2p_raw_nc` (`:16707-16713`) is
the `sc_N1` mirror (there is no `wl2p_x` yet).  `pred_iff_crossing`
(`:15918-15930`) / `pred_iff_crossing_r2` (`:16580`) are definitional
and need no `Hnoho`.  Under `Hnoho` the `*_noho` proofs can kill the
fresh disjuncts with `Hnoho` and use `comm_map_fixes_agent_ab`
(`:11241-11254`, `HabM1`); neither move is available HO.

## Verdicts

### 1. HO `bridge_r2_x` — **FALSE as stated**

Fresh `sc_N2` terminals occur under `is_crossing_r1_conn cc1 = true`,
and `canon_rename` does not send them to the `sc_N1` terminals.
Crossing only forces *one* N terminal of `cc1` to be r2-wire-bound;
the `sc_N2` terminals `qi, qj` are the comb terminals of the two
boundary ports after jumping over that r2 wire, and each comb
terminal `e` is independently unbound, r1-hand-off-bound, or
r2-hand-off-bound (see `scN2_res_of_comb_ho_strong`, above).  The
unbound case does survive without `HabM1` (via
`comb_terminal_not_abcd`, `:15597-15603`, + `cm_fixes_agent`,
`:11227`), but the two fresh cases fail:

- `qi = freshen_pr A sc_N2 pr` (r1 hand-off): the `sc_N1` resolution
  of the corresponding boundary port is `freshen_pr A N pr`
  (`scN1_res_of_comb_ho_strong`, left branch, via `rw1e`), while
  `comm_map (sc_M2 + 1 + u)` is a `shift M2 M` / `shift M M1` value,
  not `sc_M + 1 + u`.
- `qi = freshen_pr A N pr` (r2 hand-off, absorbed by `rw2'e`): the
  `sc_N1` resolution is `freshen_pr A sc_N1 pr`
  (`scN1_res_of_comb_ho_strong`, right branch), while
  `comm_map (sc_M + 1 + u)` is `sc_M2 + 1 + u` (if `<= sc_M1`) or
  `2*sc_M + 1 + u - sc_M1` — not `sc_M1 + 1 + u`.

**Counterexample 1 (r1-hand-off terminal).**  Label type `nat`;
`Ar 1=3, Ar 2=1, Ar 3=2, Ar 4=1, Ar 5=1, Ar 6=2, Ar 7=1`;
`a=1, b=2, c=3, d=4, t=5`, RHS agents `ra=6`, `rc=7`.
`N` agents `[(1,1),(2,2),(3,3),(4,4),(5,5)]`, links
`(1,0)-(2,0)`, `(3,0)-(4,0)`, `(3,1)-(1,1)`, `(3,2)-(1,2)`, `(1,3)-(5,1)`.
`r1` (LHS `(1,2)`, RHS `[(6,6)]`):
`(EpBound 0, EpAgent (6,1))`, `(EpBound 1, EpBound 2)`,
`(EpBound 3, EpAgent (6,2))`.  `r2` (LHS `(3,4)`, RHS `[(7,7)]`):
`(EpBound 0, EpBound 1)`, `(EpBound 2, EpAgent (7,1))`.
All section hypotheses hold (`Hwf`, `Hap_*`, `Hdisj`, `Hr*`, `Hc*`
by boundary/agent coverage, `Hol*` by lookup).  `sc_M=5`, `sc_M1=12`
(`ra` freshened to `12`), `sc_M2=13` (`rc` to `13`); `HabM1` holds.
`wire_link N a b r1 (wire) = ((3,2),(5,1))`, incident to r2-wire-bound
`(3,2)`, so `is_crossing_r1_conn = true`.
`wire_link sc_N2 a b r1 (wire) = ((5,1),(20,1))`:
`(1,2)`'s far endpoint in `sc_N2` is `(1,1)`, an r1 hand-off, so
`resolve_wire_endpoint_ho` returns `freshen_pr A sc_N2 (6,1) = (20,1)`.
`canon_rename ((5,1),(20,1)) = ((5,1),(13,1))`
(`comm_map 5 12 13 20 = shift 5 12 20 = 13`).
But `wire_link sc_N1 c d r2 (wire) = ((5,1),(12,1))`
(`(3,1)`'s far endpoint in `sc_N1` is the rewired `(1,1)`,
`freshen_pr A N (6,1) = (12,1)`).  `r2` has only this one wire
connection, so the existential fails.  This is the
`tasks/proof_notes/59/S4/crossing-analysis.md` instance recomputed
with the hand-off-aware resolver (`WireResolve.v:70-98`): with the
`_ho` resolver `wl1p` is non-empty, but it is the `sc_N1 -> sc_N2`
direction that holds, not this one.

**Counterexample 2 (r2-hand-off terminal, absorbed by `rw2'e`).**
Same arities/agents; `N` links `(1,0)-(2,0)`, `(3,0)-(4,0)`,
`(1,2)-(3,1)`, `(1,3)-(3,2)`, `(4,1)-(5,1)`.
`r1` as above.  `r2` (RHS `[(7,7)]`, arity 1):
`(EpBound 0, EpAgent (7,1))`, `(EpBound 1, EpBound 2)`.
`wire_link N a b r1 (wire) = ((3,1),(3,2))`, crossing via `(3,2)`.
`wire_link sc_N2 a b r1 (wire) = ((5,1),(13,1))`:
`(1,2)`'s far endpoint in `sc_N2` is the rewired `(3,1)`,
`freshen_pr A N (7,1) = (13,1)`.  `canon_rename` gives
`((5,1),(6,1))` (`comm_map 5 12 13 13 = shift 5 12 13 = 6`), whereas
`wire_link sc_N1 c d r2 (wire) = ((5,1),(20,1))`
(`(3,2)`'s far endpoint in `sc_N1` is `(3,1)`, an r2 hand-off, so the
resolution returns `freshen_pr A sc_N1 (7,1) = (20,1)`).
Again the only `r2` wire connection fails the claim.

**Minimal repair.**  Do not state the `canon_rename l1` form.  Replace
it by the preimage form (which is the form the assembly actually
needs for the reverse inclusion):

```coq
Local Lemma bridge_r2_x_preimage (cc1 : connection A) (l1 : port_ref * port_ref)
  (Hcc1 : In cc1 (ru_conn r1)) (Hcross1 : is_crossing_r1_conn cc1 = true)
  (Hw1 : wire_link A Ar sc_N2 a b r1 cc1 = Some l1) :
  exists cc2 l2, In cc2 (ru_conn r2) /\ is_crossing_r2_conn cc2 = true /\
    wire_link A Ar sc_N1 c d r2 cc2 = Some l2 /\ canon_rename l2 = l1.
```

Proof route: `resolve_N_Some` (HO, below) + `wire_link_Some_char`
to get the N link and the r2-wire-bound terminal `jN`; then the HO
one-crossing argument with `scN*_res_of_comb_ho_strong` and the
three-way case split of `cross_resolve_comm_ho` (`:16940-16979`).
A side condition excluding fresh terminals (e.g. `has_agent A N (fst qi)`)
would also make the original form true, but it is not the needed
statement and is false as a general restriction (Counterexample 1
is a genuine crossing component).

### 2. HO `bridge_r1_x` — **TRUE (no `Hnoho`, no `HabM1`)**

This is the direction `comm_map` is oriented.  From
`wire_link A Ar sc_N1 c d r2 cc2 = Some l2` with
`is_crossing_r2_conn cc2 = true`, extract (as in
`bridge_r1_x_noho`, `:15180-15203`, which is `Hnoho`-free apart from
the one-crossing call) an N terminal `jN` that is r1-wire-bound, and
apply a HO version of `bridge_r1_x_of_one_crossing` (`:15029-15041`).
Per comb terminal `e` (from `scN1_res_of_comb_ho_strong` for `l2`
and `scN2_res_of_comb_ho_strong` for the produced `cc1`):

- `e` unbound for both rules: `sc_N1` terminal `= e` (`rw1e e = e`),
  `sc_N2` terminal `= e`; `canon_rename` fixes `e` by
  `comb_terminal_not_abcd` (`:15597`) + `cm_fixes_agent` (`:11227`)
  — this replaces the `HabM1` use at `:15118-15121`.
- `e` r1-bound (hand-off): `sc_N1` terminal `= freshen_pr A N pr`
  (`rw1e_fresh_of_handoff`, `:16224`); `canon_rename` sends it to
  `freshen_pr A sc_N2 pr` by `cm_fresh1` (`:3027`, premise via
  `handoff_in_rhs`, `:11349`); the `sc_N2` resolution is exactly
  `freshen_pr A sc_N2 pr` (`scN2_res_of_comb_ho_strong`, right).
- `e` r2-bound (hand-off): `sc_N1` terminal `= freshen_pr A sc_N1 pr`;
  `canon_rename` sends it to `freshen_pr A N pr` by `cm_fresh2p`
  (`:3085`); the `sc_N2` terminal is `rw2'e e = freshen_pr A N pr`
  (`rw2e_fresh_of_handoff`, `:16244`).
- Both bound is impossible by `Hdisj` (as at `:16972-16979`).

Commonality is `comb_commonality_r1_jump_rev` (`:14034-14038`).
Note the produced `cc1` should be stated with
`is_crossing_r1_conn cc1 = true` (needed for the `wl1p_x` assembly):
it holds because `jN`'s far endpoint in `N` is the r2 boundary port
whose resolution stopped at `jN`, hence r2-wire-bound — the same
argument as the crossing extraction in the `_noho` proofs.  The
prompt's bare existential is true; state the strengthened form.

### 3. HO `sc_wl_A` / HO `sc_wl_B_nc` — **statements TRUE; identity lemmas FALSE**

The `Hnoho` proofs factor through identity lemmas that are false
without `Hnoho` (crossing excludes *wire*-bound, not *hand-off*,
terminals).  Counterexamples are the two instances above and mirrors:

- `crw2_id_of_noho` (`:15738-15745`, `crw2 l = l`): false.
  `l = mk_link (3,1) (5,1)` with `(3,1)` an r2 hand-off:
  `crw2` rewires by `r2` on `sc_N1`, giving
  `((5,1),(13,1))` (`freshen_pr A sc_N1 (7,1)`), not `l`.
  Mirror `crw1'_id_of_noho` (`:16307-16314`) is false likewise.
- `canon_rename_id_of_wire_link` (`:15859-15865`,
  `canon_rename l = l` for non-crossing N r1 links): false.
  N link `((5,1),(12,1))` from an r1 wire whose one terminal is an
  r1 hand-off (`freshen_pr A N (6,1) = (12,1)`), non-crossing (fresh
  terminals are not wire-bound): `canon_rename` maps `12` to `20`
  (`comm_map 5 12 13 12 = shift 13 5 12`), so the result is
  `((5,1),(20,1)) != l`.  Mirror `canon_rename_id_of_wire_link_r2`
  (`:16519-16525`) is false likewise (fresh_N r2-hand-off endpoint).
- `wire_link_scN2_eq_of_N` (`:15828-15834`, `wire_link sc_N2 = Some l`
  with the *same* `l`): false.  Counterexample 2's r2-hand-off
  instance restricted to a non-crossing connection: N link
  `((3,1),(5,1))` (`(3,1)` r2 hand-off, hence non-crossing), but
  `wire_link sc_N2 = ((5,1),(13,1))` (fresh_N).  Mirror
  `wire_link_scN1_eq_of_N` (`:16360-16366`) is false likewise.
- `resolve_N_Some_of_scN2_Some` (`:14750-14755`) /
  `resolve_N_Some_of_scN1_Some` (`:16616`): **TRUE HO as existence
  statements** (`exists q, resolve_wire_endpoint_ho A Ar N ... = Some q`).
  The current proofs kill hand-off branches with `Hnoho`
  (`:14820-14823`, `:14867-14870`, etc.); HO they return the
  `freshen_pr A N` terminal (or the r2-bound port `f`) instead of
  `exfalso`.  This needs a re-proof, not deletion of `Hnoho`, but it
  is not a statement blocker; it is exactly the step the reverse
  direction of `sc_wl_A` / `sc_wl_B_nc` uses (`:15998-16033`,
  `:16733-16761`).

The `Permutation` statements survive with the identity equations
replaced by comb-terminal equations.  For `sc_wl_A`: for a filtered
`l in wl1` with `is_crossing_r1_conn cc = false`, the two N
terminals are comb terminals `e` (or `freshen_pr A N` for r1-hand-off
`e`); `canon_rename (crw2 l)` is the `sc_N2` link by
`bridge_ep` (`:11265`, `e` case) / `cm_fresh1` (fresh case), and
`scN2_res_of_comb_ho_strong` gives the `sc_N2` resolution.  Converse:
a `sc_N2` link with `is_crossing = false` yields, via the HO
`resolve_N_Some`, an N link, and the same per-endpoint computation
gives `canon_rename (crw2 l) = x`.  Mirror for `sc_wl_B_nc`, using
`bridge_ep_r1`'s fresh case plus `cm_fixes_agent` +
`comb_terminal_not_abcd` for the unbound case (avoiding the
`HabM1` premise of `bridge_ep_r1` itself).  `pred_iff_crossing`
(`:15918`) / `_r2` (`:16580`) are already `Hnoho`-free.

### 4. `sc_wl_block` — **TRUE as written (no side condition), but not via `bridge_r2_x`**

The statement
`Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)`
(`:17005-17006`) is the correct forward-direction claim: `wl2p` is
`sc_N1`-side and `wl1p` is `sc_N2`-side (`:903-904`), exactly where
`cm_fresh1` / `cm_fresh2p` / `bridge_ep` apply.  In Counterexample 1
above, `cwl1s = cwl2s = []`, `wl2p = [((5,1),(12,1))]`,
`wl1p = [((5,1),(20,1))]`, and `canon_rename` maps the former to
the latter, so `sc_wl_block` holds there even though `bridge_r2_x`
fails.  The component picture (cf. `tasks/proof_notes/59/S4/crossing-analysis.md`,
whose "false" verdict used a non-hand-off resolver; at HEAD
`wire_link` uses `resolve_wire_endpoint_ho`, `WireResolve.v:70-98`,
which materializes fresh terminals) is: each crossing component
contributes one link to `wl2p` and one to `wl1p`, canonically
renamed by the three-way case split of `cross_resolve_comm_ho`;
non-crossing wires contribute to `cwl*` and to the opposite `wl*p`
via HO `sc_wl_A` / `sc_wl_B_nc`.

**NoDup / injectivity are not statement issues, but are proof
obligations.**  `Permutation` needs no `NoDup` and no global
injectivity: `comm_map` is *not* globally injective (e.g.
`M=5, M1=12, M2=3`: `comm_map 4 = 4` and `comm_map 6 = shift 3 5 6 = 4`),
and `mk_link` identifies orientations.  What the assembly needs is
injectivity only on `sc_N12` agents (`sc_ni_inj`, `:797-799`), plus
`canon_rename_mk_link` (`:10162`) to lift it to canonical links.
The real gaps are the ones already flagged at `:16995-17001`:
`wl1p_nc` / `wl1p_x` (and a new `wl2p_x`) partition lemmas, and
crossing-status well-definedness — two connections materializing
the same `sc_N2` link must have the same N-crossing status,
otherwise `remove_dup_links` of the concatenated raw lists and of
the separate raw parts differ in length and `Permutation`
`wl1p ~ wl1p_nc ++ wl1p_x` fails.  Component intuition says this
holds (crossing is a property of the alternating wire component,
not of the individual connection), but no lemma in the file
states it; it must be proved via comb terminals before
`NoDup_Permutation` can be applied.  `sc_links_N12` / `sc_links_N21`
(`:2932`, `:2978`) give `NoDup` of the ambient nets, which helps
once disjointness of the sub-blocks is known.

## Risks and open questions

1. **Do not try to prove HO `bridge_r2_x` / `bridge_r2_x_of_one_crossing`.**
   Both are false in the `canon_rename` form (Counterexamples 1–2).
   The repair is the preimage form in §1 (resp. the forward
   `bridge_r1_x` in §2).  The detailed_plan S3 blocker
   "`canon_rename` involution on `sc_N2` wire links" is a red herring:
   `canon_rename` is not an involution on any fresh block
   (`fresh_N -> fresh_sc_N2 -> shift M M1 (sc_M2 + 1 + u)`).
2. **Partition / well-definedness is the remaining hard lemma for
   `sc_wl_block`.**  Define `wl2p_x`; prove
   `Permutation wl1p (wl1p_nc ++ wl1p_x)`,
   `Permutation wl2p (wl2p_nc ++ wl2p_x)`, and the crossing-transfer
   facts for the produced connections (`is_crossing_r1_conn cc1 =
   true` in `bridge_r1_x`, `is_crossing_r2_conn cc2 = true` in the
   preimage form).  A mixed-status duplicate link would refute the
   partition lemma; none was found by hand, but this is unproved.
3. **HO `sc_wl_A` / `sc_wl_B_nc` need comb-terminal re-proofs, not
   `Hnoho` deletion.**  In particular the reverse directions need an
   HO `resolve_N_Some` plus identification of the `N` terminal with
   the comb terminal `e` (or `freshen_pr A N`), not the current
   `resolve_N_Some_of_scN*_Some` + `wire_link_scN*_eq_of_N` identity
   chain.  The strengthened `scN1` trichotomy (`:13690-13713`,
   fresh branches uninhabitable) may be reusable; the `scN2`
   trichotomy (`:13407-13412`) still has weak
   `is_fresh_handoff_target` branches.
4. **`HabM1` is dischargeable only via `comb_terminal_not_abcd`**
   (`:15597`), which needs a wire-bound start and unboundness of
   both rules.  Any use of `comm_map_fixes_agent_ab` (`:11241`) or
   `bridge_ep_r1` (`:11383`) in the new proofs should be routed
   through that lemma instead.
5. **Verification debt:** the two counterexamples above were
   hand-computed from `WireResolve.v:70-119`, `RawSplice.v:54-83`,
   `Shift.v:37-55`, `Freshen.v:35-41`.  Re-check with `vm_compute`
   (and, for Counterexample 1, confirm `sc_N1` / `sc_N2` link lists
   via `splice_links`) before using them to close a worker as
   `Blocked`.

## Recommendation

Restructure S3 around the forward direction only:

1. Prove HO `bridge_r1_x` (strengthened with
   `is_crossing_r1_conn cc1 = true`) from a HO
   `bridge_r1_x_of_one_crossing`, using
   `scN*_res_of_comb_ho_strong`, `comb_commonality_r1_jump_rev`,
   `comb_terminal_not_abcd`, `cm_fresh1`, `cm_fresh2p`.
2. Prove `bridge_r2_x_preimage` (not `bridge_r2_x`) by the mirror
   one-crossing argument; this gives the reverse inclusion for the
   crossing part.
3. Re-prove `sc_wl_A` and `sc_wl_B_nc` HO via the comb-terminal
   per-endpoint equations in §3 (dropping all five identity lemmas
   listed there), and HO `resolve_N_Some_of_scN*_Some` as existence.
4. Prove the `wl1p` / `wl2p` partitions with crossing-status
   well-definedness, then assemble `sc_wl_block` by
   `Permutation_app` / `Permutation_app_comm` from
   `sc_wl_A`, `sc_wl_B_nc`, and the crossing-block permutation
   from (1)+(2).  Do not add `Hnoho` or `HabM1` to `sc_wl_block`,
   and do not weaken it.
