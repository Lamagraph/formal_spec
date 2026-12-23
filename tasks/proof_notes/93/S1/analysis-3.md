# Proof Structure Analysis — S1: walk-level cross-resolution commutation (#93 crux) (lens: STRUCTURE)

Analyst 3 (Structure): lemma decomposition, induction strategy, dependency
graph, parallelizability. Read-only; no `.v` edits.

## Statement

The subtask is the **walk-level cross-resolution commutation** that unblocks
`bridge_r2_x` (the crossing bridge) and hence `sc_wl_block`
(`Commutation.v:11389`, currently `Admitted` at `:11392`).

Two levels, one geometric fact:

**(P) Port-level crux** (the lemma to prove). For an `r1`-wire-bound port `f`
whose `N`-far endpoint is `c d`-wire-bound (the *crossing*), with `r1` partner
`fp = wire_partner_of A Ar a b r1 f` and `r1_jump f = r1res fp` (the `r1`
resolution in `N` of `fp`):

```coq
(* sketched; exact premises to be pinned by the statement-audit lens *)
Local Lemma cross_resolve_commute (f fp t1 t2 : port_ref)
        (Hwpf : wire_partner_of A Ar a b r1 f = Some fp)
        (Hfwb : is_wire_bound_pos A Ar a b r1 f = true)
        (Hcross : <f's N-far endpoint is c d wire-bound>)
        (Ht1 : resolve_wire_endpoint_ho A Ar sc_N1 c d r2 sc_bb2 (r1_jump f) = Some t1)
        (Ht2 : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 fp          = Some t2) :
  (comm_map sc_M sc_M1 sc_M2 (fst t1), snd t1) = t2.
```

i.e. the `sc_N1` `r2`-resolution of the `r1`-jumped port equals the `sc_N2`
`r1`-resolution of the `r1` partner, up to the port-level `canon_rename`
(`comm_map` on the agent id). Direction matches the task sketch
(`sc_N1`-side = `canon_rename` of the `sc_N2`-side) and `bridge_ep`/`bridge_ep_r1`.

**(L) Link-level packaging** (`bridge_r2_x`, consumes P). For a crossing `r1`
wire connection `cc1` (boundary ports `bi,bj`) merged with `r2` wire connection
`cc2` (boundary ports `qi,qi'`):

```coq
Local Lemma bridge_r2_x (cc1 cc2 : connection A) (l1p l2p : port_ref * port_ref)
        (Hl1p : wire_link A Ar sc_N2 a b r1 cc1 = Some l1p)
        (Hl2p : wire_link A Ar sc_N1 c d r2 cc2 = Some l2p)
        (<cc1/cc2 crossing-merge premises>) :
  canon_rename l2p = l1p.
```

`bridge_r2_x` is `P` applied to each boundary-port pair, lifted through
`canon_rename_mk_link` (`Commutation.v:9950`).

> **Type note (open for lens 2):** the task sketch writes `canon_rename` around
> an `option port_ref`, but `canon_rename` is link-level
> (`Commutation.v:883`). The port-level renaming is
> `(comm_map sc_M sc_M1 sc_M2 (fst e), snd e)` (the body of `cm_pair_link`).
> I take (P) as the port-level fact and (L) as its link packaging.

## Landscape

All names below are `Local` in `src/INet/Commutation.v` unless noted. **Trust
status verified by grep: the only `Admitted.` in the file are `sc_wl_char`
(`:9939`) and `sc_wl_block` (`:11392`).** Everything else cited is `Qed`.

Proven, directly reusable:
- `sc_far_endpoint` (`:5080`, `Qed` `:5986`) — `far_endpoint` in `sc_N2` in
  terms of the `N` far endpoint + `r2_jump`/`rw2'e`. The `sc_N2`-side step rule.
- `sc_far_endpoint_sym` (`:10081`, `Qed` `:10987`) — mirror for `sc_N1`
  (`r1_jump`/`rw1e`). The `sc_N1`-side step rule. **Kept alive by #93** (plan
  Rev.3).
- `r2_partner_resolves` (`:4931`, `Qed` `:5072`) — the **N-level** wire-partner
  congruence (the base congruence). Proof shape: extract two `t_chain`s via
  `resolve_ho_gives_t_chain`, `t_chain_common_terminal` (FWD/REV), then
  `t_step_mirror_reach` + `t_chain_on_resolves_ho` / `t_chain_reach_terminating`
  + `t_chain_terminating_resolves_ho` (with `t_chain_terminating_len_bound`).
- `r1_jump_Some_char` (`:1040`), `r2_jump_Some_char` (`:6026`) — pin a
  `Some`-jump to a wire partner + its `N`-resolution.
- `sc_f_not_r1wb` (`:5997`) — `r2`-wire-bound ⇒ not `r1`-wire-bound (disjointness).
- `bridge_ep` (`:11033`), `bridge_ep_r1` (`:11151`) — `canon_rename` commutes
  with the `r2`/`r1` rewire (undo the freshening-base shift).
- `canon_rename_mk_link` (`:9950`) — `canon_rename` over `mk_link`.
- `comb_resolve`/`comb_walk` (`:980`/`:1017`), `comb_resolve_from_walk`
  (`:1132`), `comb_walk_reaches_last` (`:1042`), `comb_resolve_sim_r2` (`:6373`),
  `comb_resolve_r2chain_step`/`_stop` (`:6563`/`:6628`), `comb_resolve_mono`/
  `_ext` (`:6250`/`:6416`), `comb_resolve_result_in_N` (`:6479`) — the combined
  (r1∨r2) resolution web, all `Qed`.
- `t_chain` machinery, `src/INet/ResolveWalk.v` (all `Qed`): `t_step` (`:50`),
  `t_chain` (`:63`), `resolve_ho_gives_t_chain` (`:333`),
  `t_chain_common_terminal` (`:1261`), `t_step_mirror_reach` (`:1427`),
  `t_chain_on_resolves_ho` (`:1998`), `t_chain_reach_terminating` (`:2866`),
  `t_chain_terminating_resolves_ho` (`:2758`), `t_chain_terminating_len_bound`
  (`:2647`), `t_chain_elems_wire_bound` (`:1769`), `wire_bound_implies_bound`
  (`:1793`).
- `wire_partner_of` (`Boundary.v:181`), `is_wire_bound_pos` (`:161`),
  `resolve_wire_endpoint_ho` (`WireResolve.v:70`), `wire_link`/`wire_links`
  (`WireResolve.v:105`/`:159`).
- Concrete witness: `src/LambdaCalculus/Examples.v` `t_cross`/`cross_o1_2`/
  `cross_o2_2` + `cross_conf` (`vm_compute`), and
  `tasks/proof_notes/67/two-splice-example.md` (the crossing trace).

**Admitted — do NOT build on:** `sc_wl_char` (`:9115`, `Admitted` `:9939`) —
"r1 resolution in `sc_N2` = `comb_resolve` rewired by `rw2'e`". Any lemma that
routes through it is untrusted. (It was slated for deletion as dead code, plan
Rev.3; its `~800`-line proof body is present but closed with `Admitted`.)

## Proposed proof structure

### Lemma decomposition

| # | Name | Group | Statement (sketch) | One-line justification |
|---|------|-------|--------------------|------------------------|
| 1 | `sc_f_not_r2wb` | G0 | `is_wire_bound_pos A Ar a b r1 f = true → is_wire_bound_pos A Ar c d r2 f = false` | Mechanical mirror of `sc_f_not_r1wb` (`:5997`); the disjointness case-split used throughout the induction. |
| 2 | `scN2_step` | G1-helper | One `r1`-step of the `sc_N2` resolution of `p` (outside `c d`): `far_endpoint sc_N2 p = Some e` with `e = r2_jump f` (if `f` `r2`-wb) else `rw2'e f`, `f = far_endpoint N p` | Unfolds `sc_far_endpoint` into a *step* form the induction consumes; isolates the `r2_jump`/`rw2'e` fork. |
| 3 | `scN1_step` | G1-helper | Mirror of 2 for the `sc_N1` `r2`-resolution (`r1_jump`/`rw1e`) | Unfolds `sc_far_endpoint_sym` into step form. |
| 4 | `cross_jump_congr` | G1-helper | When the combined walk crosses an `r2` wire at `N`-terminal `f` (the crossing step), the `sc_N2` `r1`-resolution's `r2_jump f` equals (up to the `N`-level congruence) the `sc_N1` `r2`-resolution's continuation | This is where `r2_partner_resolves` (N-level) is the **base congruence**; lifts the N-level partner congruence across the single crossing step. |
| 5 | `cross_resolve_commute` | G1-CRUX | Statement (P) above | Induction on the combined walk; combines 2,3,4. The #93 crux. |
| 6 | `bridge_r2_x` | G2 | Statement (L) above | `cross_resolve_commute` per boundary-port pair + `canon_rename_mk_link` + `wire_link_Some_char`-style endpoint extraction. |

### Dependency graph

```
G0:  sc_f_not_r2wb (1)
          │
G1:  scN2_step (2) ─┐
     scN1_step (3) ─┼──► cross_jump_congr (4) ──► cross_resolve_commute (5)  [CRUX]
          │          │            ▲ uses r2_partner_resolves, t_chain web
          └──────────┴────────────┘
                                        │
G2:                              bridge_r2_x (6)  [uses bridge_ep(_r1), canon_rename_mk_link]
                                        │
                               (feeds sc_wl_block, :11389)
```

- (2) depends on `sc_far_endpoint` (+1 for the disjointness split).
- (3) depends on `sc_far_endpoint_sym` (+1).
- (4) depends on (2),(3) and `r2_partner_resolves` + the `t_chain` web.
- (5) depends on (1),(2),(3),(4).
- (6) depends on (5) + `bridge_ep`/`bridge_ep_r1` + `canon_rename_mk_link`.

### Independence marking (parallelizable)

- **Wave 1 (parallel, 3 workers):** (1) `sc_f_not_r2wb`, (2) `scN2_step`,
  (3) `scN1_step`. All are small, local, and mutually independent given the
  existing `sc_far_endpoint(_sym)`; (2)/(3) each only need (1) for one
  disjointness split, which can be inlined or taken as a premise.
- **Wave 2 (single worker, the crux):** (4) `cross_jump_congr`, then (5)
  `cross_resolve_commute`. (4) is the highest-risk piece (it is the lift of
  `r2_partner_resolves` across the crossing step) and should be attacked first
  and isolated so a failure there does not sink the whole induction.
- **Wave 3 (single worker):** (6) `bridge_r2_x` (mechanical once (5) lands).

The critical path is (1)→(2)/(3)→(4)→(5)→(6); the only real parallelism is
Wave 1. (4) and (5) are sequential (the induction consumes the congruence).

### Strategy per lemma

- **(1) `sc_f_not_r2wb`** — case split on the agent of `f` (`a`/`b`), then
  `Nat.eqb` against `c`/`d`, discharged by `Hdisj`. Tactic family:
  `destruct`/`simpl`/`discriminate` (clone of `sc_f_not_r1wb`).
- **(2)/(3) `scN2_step`/`scN1_step`** — `unfold sc_far_endpoint(_sym)`; case
  split on `far_endpoint N p` and the `is_wire_bound_pos` fork; `simpl`.
  Tactic family: `destruct`/`cbn`/`rewrite`. These are *characterization*
  lemmas (no induction).
- **(4) `cross_jump_congr`** — the lift of `r2_partner_resolves`. Mirror its
  proof shape: `resolve_ho_gives_t_chain` on the two `N`-resolutions feeding
  the crossing step, `t_chain_common_terminal` (FWD/REV), then
  `t_step_mirror_reach` + `t_chain_on_resolves_ho`. The delta from
  `r2_partner_resolves`: the terminal is an `r1`-wire-bound-but-not-`r2`-
  wire-bound `N`-port (Worker D's exact blocker, plan Rev.3), so the mirror
  must land on the `r1` partner via `sc_far_endpoint_sym` rather than a second
  `r2` wire. Tactic family: `t_chain` web + `assert`/`pose proof`.
- **(5) `cross_resolve_commute`** — **induction on the combined walk**
  (`comb_walk`), i.e. on the step budget `n` with the walk-list as the
  invariant carrier (the `comb_walk n p = pre ++ bl :: nil` decomposition à la
  `comb_walk_reaches_last`). IH: the commutation holds for the walk suffix.
  Step: peel one combined step; case-split on whether the step is (i) plain
  (both resolutions advance — use (2)/(3)), (ii) an `r2`-wire crossing (the
  `sc_N2` side jumps via `r2_jump`, the `sc_N1` side advances — use (4)), or
  (iii) an `r1`-wire step (the `sc_N1` side jumps via `r1_jump`, the `sc_N2`
  side advances — symmetric to (ii), uses the `r1` mirror of (4) or
  `sc_f_not_r2wb` to show it cannot occur mid-crossing). Budget bookkeeping via
  `comb_resolve_mono`/`_ext` if the `comb_*` web is used to bound the suffix.
  Tactic family: `induction`/`destruct`/`pose proof`/`rewrite`.
- **(6) `bridge_r2_x`** — extract the two boundary-port pairs from
  `wire_positions`/`bound_port_of_pos`; apply (5) to each; close with
  `canon_rename_mk_link` + `wire_link_canonical`. Tactic family:
  `unfold`/`apply`/`rewrite`.

### Induction strategy (the crux of this lens)

**Induct on the combined walk, not on a single resolution's depth.** Rationale:
the two resolutions (`sc_N2` `r1`-walk and `sc_N1` `r2`-walk) do *not* step in
lockstep — each compresses the *other* rule's wire sub-walks. A single-depth
induction on either resolution cannot express "one side jumped over the other
side's wire". The **combined walk** (`comb_walk`, which interleaves both rules'
jumps in `N`) is the common spine both resolutions project onto; inducting on
it lets one step-case handle the crossing (one side's wire = the other side's
jump) uniformly.

- **Induction variable:** the combined-walk budget `n` (equivalently, the
  `comb_walk n p` list, decomposed as `pre ++ bl :: nil`).
- **Invariant:** at the current walk position, the `sc_N2` `r1`-resolution
  terminal and the `sc_N1` `r2`-resolution terminal agree up to
  `canon_rename`.
- **Base congruence:** `r2_partner_resolves` (N-level) fires exactly at the
  crossing step (case (ii)); the plain step uses (2)/(3); the `r1`-wire step
  uses the symmetric congruence.
- **Why this mirrors `r2_partner_resolves`:** that lemma already does
  "two `t_chain`s with a common terminal ⇒ partners resolve to the same
  endpoint" via `t_chain_common_terminal` + `t_step_mirror_reach`. The walk-level
  lemma is the *iterative* version: apply that congruence at each crossing step
  of the combined walk, threading the IH through the plain steps.

## Risks and open questions

- **R1 (highest): the crossing-step lift (4).** Worker D (plan Rev.3) blocked
  precisely here: "the r2-walk terminates at an r1-wire-bound but not
  r2-wire-bound N-terminal, leaving no r2-wire-bound port to feed
  `r2_partner_resolves`." The fix is to feed `r2_partner_resolves` the *N-level*
  resolutions (which do have the needed `r2`-wire-bound ports) and use
  `sc_far_endpoint_sym` to translate the conclusion back to the `sc_N1` side —
  but this translation is unproven and is the actual crux. If (4) resists, this
  is the Phase-3 escalation point.
- **R2: statement direction / `canon_rename` level.** The sketch applies
  `canon_rename` to an `option port_ref`; the port-level vs link-level reading
  must be pinned (lens 2). I assume port-level (P) + link packaging (L).
- **R3: `resolve_wire_endpoint` vs `_ho`.** `wire_link` uses `_ho`;
  `sc_wl_char` (admitted) used the non-`_ho` variant. The crux must use `_ho`
  (hand-off terminals are real in the lambda nets). The hand-off disjunct of
  `resolve_ho_gives_t_chain` must be ruled out at the crossing (a freshened
  hand-off target is never an `a b`/`c d` bound port — cf. the
  `freshen_pr_not_bound` argument inside `sc_wl_char`).
- **R4: do not route through `sc_wl_char`.** It is `Admitted`; any dependency
  poisons trust. The `comb_*` web is `Qed` and safe to use for budget/walk
  bookkeeping, but the *resolution-equality* must come from the direct
  induction, not from `sc_wl_char`.
- **R5: budget adequacy.** The `sc_N1`/`sc_N2` resolutions use `sc_bb2`/
  `sc_bb1`; the combined walk may need `sc_bb1 + sc_bb2`. Confirm the bounds
  suffice (the `comb_resolve_mono`/`_ext` lemmas exist for this).
- **R6: partition-disjointness is a sibling crux.** Plan Rev.3 notes the
  *partition-disjointness* fact (two `r1` connections materializing the same
  `sc_N2` link have the same `N`-crossing status) reduces to the *same*
  walk-level commutation. This analysis targets the crossing-bridge half; the
  partition half should reuse (5) and is out of scope here but shares the
  infrastructure.

## Recommendation

Top-3 next steps:

1. **Attack (4) `cross_jump_congr` first, in isolation** (its own worktree):
   it is the single highest-risk lemma and the exact Worker-D blocker. Prove it
   as "lift `r2_partner_resolves` (N-level) across one crossing step, translating
   back via `sc_far_endpoint_sym`". Validate the statement against the concrete
   witness `t_cross` (`Examples.v`) with `rocq_query`/`Compute` before
   committing to the induction shape. If (4) is false as stated, that is a
   statement/design finding to escalate — do not bend the induction to hide it.
2. **Prove Wave 1 in parallel** — (1) `sc_f_not_r2wb`, (2) `scN2_step`,
   (3) `scN1_step` — three small, independent, mechanical lemmas; they de-risk
   the induction's step-cases and cost little.
3. **Then (5) `cross_resolve_commute`** by induction on the combined walk
   (budget `n`, `comb_walk`-list invariant), consuming (1)–(4); finally (6)
   `bridge_r2_x` mechanically. Keep every new lemma `Local` above
   `sc_wl_block` (`:11389`), and leave `sc_wl_char`/`comb_*` untouched (do not
   depend on the admitted `sc_wl_char`).
