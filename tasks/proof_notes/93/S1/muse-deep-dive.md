# Deep dive — INet confluence crux `cross_resolve_comm` (#93/#94)

Branch: `muse/crux-dig` (worktree `/tmp/opencode/wt-crux-muse`).
Method: `rocq_health` first; all investigation/proving via rocq-mcp
(`rocq_start`/`rocq_check`/`rocq_query`/`rocq_assumptions`); `dune build`
only as the initial worktree build, `rocq_compile_file` (check mode) as
the gate for the new lemmas. No `dune build`/`rocq c` debugging.

## Update (second dig) — steps 1 and 2 banked; commonality is the wall

Banked & `Qed` in this round:

- `2b889ed` — `comb_resolve_r2res_to_partner`,
  `comb_resolve_r2res_stop_or_fresh` (the `r2res`-segment lemmas).
- `a9cef83` — `comb_resolve_exists_of_scN2_resolve`: the HO converse of
  `sc_wl_char` in trichotomy form (see §(b) below for the corrected
  statement). Fuel induction on `n`; diversions discharged by the two
  `r2res` segment lemmas.
- `d0ef078` — mirror bridge: `rw1e_id_r2wb`, `rw1e_id_of_not_bound`,
  `scN1_direct_tstep`, `scN1_diversion_tstep` (via
  `r1seg_terminating_r2`), `scN1_stop`, `t_chain_head_r1`,
  `comb_walk_pure_r1`, `r1res_comb_pure`, `scN1_tstep_none_of_far`, and
  `comb_filter_r2_term` (terminating `sc_N1` chain from the r2 filter,
  last far endpoint `rw1e e`).
- `comb_terminal_unbound_of_noho` (pending commit): under a
  no-hand-off hypothesis on `ru_conn r1`/`ru_conn r2`, a combined
  terminal is bound by neither rule.

### Exact remaining gap: commonality of the combined terminal

With the no-hand-off hypothesis, the assembly reduces to one missing
fact. From `Hres` (via the trichotomy + `Hnoho`, killing the two fresh
disjuncts) get `B, e` with `comb_resolve B f = Some e`; then
`comb_filter_r1_term` + `resolve_ho_gives_t_chain` +
`t_chain_terminal_unique` give `t = rw2'e e`, and
`comb_terminal_unbound_of_noho` gives `rw2'e e = e`, so `t = e`.
What is still missing:

> **Commonality.** With `f' = wire_partner_of r1 f` and
> `j = r1res f'` (i.e. `r1_jump f = Some j`, `Hcross`:
> `is_wire_bound_pos r2 j = true`), prove
> `exists B', comb_resolve B' j = Some e` for the *same* `e`.
> Then `comb_filter_r2_term` + `t_chain_terminating_resolves_ho`
> (with `rw1e e = e`) closes C1, since `(comm_map (fst e), snd e) = e`
> for `fst e` outside `a b c d` (`cm_fixes_agent`; the in-range cases
> need `abcd_le_scM` + the `comm_map` definition).

Failed approach families on commonality (all verified dead ends):

1. **Existence via `comb_resolve_exists_of_scN1_resolve` (mirror).**
   Circular: it needs an `sc_N1` resolution of `j` to feed on, which
   is exactly the goal.
2. **`comb_resolve_r1res_to_partner` (mirror of
   `comb_resolve_r2res_to_partner`).** It reduces commonality to
   `comb_resolve B esc = Some e` where `esc` is the r2 partner of `j`.
   That is the same difficulty one level down (partner-terminal
   symmetry): no lemma relates `comb_resolve` from an r2 partner of a
   port to `comb_resolve` from the port's `r1_jump` source. (The r1
   mirror itself, via `comb_resolve_r1chain_step`/`_stop`, is
   mechanical and unproved.)
3. **Walk-suffix (`comb_walk_suffix` + `comb_resolve_in_walk`).**
   Needs `j ∈ comb_walk B f` or `f' ∈ comb_walk B f`. False in
   general: `comb_walk` from `f` goes to the partner of
   `far_endpoint N f`, not to `f'`; and `far_endpoint N f' = Some f`
   is not in the file (it would require: `f, f'` wire partners in
   `ru_conn r1` ⇒ a link between them in `N` — a `conn_valid` +
   active-pair link-incidence lemma that does not exist yet).

The exact stuck proof-state for the next attempt:

```
Hjump : r1_jump f <> None
Hcross : is_wire_bound_pos A Ar c d r2 j = true   (* j := r1_jump f *)
Hres : comb_resolve B f = Some e
|- exists B' : nat, comb_resolve B' j = Some e
```

with `j = r1res f'`, `f' = wire_partner_of A Ar a b r1 f`.
The single most promising next lemma is the **partner-terminal
symmetry**: `wire_partner_of A Ar a1 a2 r f = Some f' ->
comb_resolve B f = Some e -> exists B', comb_resolve B' f' = Some e`
(and symmetric), via the `conn_valid` link-incidence fact above.
Once it lands, commonality follows by
`comb_resolve_r1res_to_partner` + `comb_filter_r2_term`, and C1
closes under the no-hand-off hypothesis.

## What was proved (first dig, banked, `Qed`, no `Admitted`)

Commits:

- `acd83b0` — step helpers for the strengthened r1 bridge:
  `rw2e_id_r1wb`, `filter_comb_walk_head_is_start_r1`,
  `scN2_direct_tstep`, `scN2_diversion_tstep` (via
  `r2seg_terminating_r1`), `scN2_stop`, `comb_walk_pure_r2`
  (a combined walk with no r1-wire-bound element is an r2 `t_chain`
  in `N` ending at the combined terminal).
- `2c686f4` — `rw2e_id_of_not_bound`, `r2res_comb_pure`
  (a pure-r2 segment resolves in `N` to `rw2'e` of the combined
  terminal, plain and hand-off cases), `scN2_tstep_none_of_far`, and
  the key lemma:

```coq
Local Lemma comb_filter_r1_term (B : nat) (p e : port_ref)
  (Hres : comb_resolve B p = Some e) :
  filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk B p) = nil \/
  exists (h : port_ref) (tl : list port_ref) (last : port_ref),
    filter (fun x => is_wire_bound_pos A Ar a b r1 x) (comb_walk B p) = h :: tl /\
    t_chain A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) h (h :: tl) /\
    t_last (h :: tl) = Some last /\
    t_step A Ar sc_N2 a b r1 (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) last = None /\
    far_endpoint A sc_N2 last = Some (rw2'e e).
```

`rocq_assumptions comb_filter_r1_term`: only `Classical_Prop.classic`
(already used by the `t_chain` web); `admitted: []`.

This is the terminating strengthening of `comb_walk_r1_tchain` that
the prior rounds identified as missing, but with one essential
difference from their framing: it is stated **under a
`comb_resolve B p = Some e` premise**, which makes the stop/diversion
cases close (the tail-nil diversion case, which stalled every prior
attempt at the `W' = j :: tl W'` step, is handled by
`comb_walk_pure_r2` + `r2res_comb_pure`). The per-leg bridge itself
is therefore **not** the remaining gap.

## (a) Sharpest characterization of the exact missing fact

The crux still needs a lemma that is *not* a per-leg bridge. After
`comb_filter_r1_term` (and its mirror), the remaining gap is exactly:

> **Existence + commonality of the combined terminal.**
> Given `Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f = Some t`
> (with `Hf`, `Hcross` as in C1), there is **no `Qed` lemma** producing
> `B` and `e` with `comb_resolve B f = Some e`, nor relating that `e`
> to the combined terminal of the walk from `j = r1_jump f`.

Concretely, both bridges are conditional:

```
comb_filter_r1_term : comb_resolve B p = Some e ->  (terminating sc_N2 chain, far = rw2'e e)
comb_filter_r2_term : comb_resolve B p = Some e ->  (terminating sc_N1 chain, far = rw1e e)   (* mirror, not yet written *)
```

`Hres` gives, via `resolve_ho_gives_t_chain`, a terminating
`sc_N2` `t_chain` from `f`. To use `t_chain_terminal_unique` between
that chain and the filter chain, one must first exhibit `B, e` with
`comb_resolve B f = Some e`. The only existing lemma of that shape is
`sc_wl_char` (non-HO, `Admitted`, dead code — explicitly off-limits),
and `resolve_ho_split` only gives the non-HO resolution or a
freshened hand-off target. The needed HO converse is precisely the
missing fact; everything else in the assembly is then routine:

1. `comb_filter_r1_term` + `t_chain_terminal_unique` ⇒ `t = rw2'e e`
   (plain case; hand-off case gives `t = freshen_pr A sc_N2 pr` with
   `rw2'e e` the hand-off bound port).
2. Mirror `comb_filter_r2_term` on `comb_walk` from `j` ⇒
   `r2res_sc_N1 j = rw1e e'` for the combined terminal `e'` of the
   `j`-walk.
3. **Commonality:** `e' = e`. This is the genuine cross-net/cross-rule
   step: `j` is the far endpoint of the last element of the `N`-level
   `r1`-walk from the partner of `f`, and the `sc_N1` step from `j`
   (`scN1_step`) jumps *backwards* through that `r1` segment via
   `r1_jump` to the far endpoint of `f`. No existing lemma states
   this backward-jump/common-terminal fact.
4. Rewire commutation `(comm_map (fst (rw2'e e)), snd (rw2'e e)) = rw1e e`
   for the (plain) terminal `e` — via `cm_fixes_agent` when `fst e`
   is outside `a b c d` (the lambda wire-only case); see the
   statement caveat below.

## (b) Single most promising next move

Prove the HO converse of `sc_wl_char` in the form needed, *without*
routing through `sc_wl_char`:

```coq
Local Lemma comb_resolve_of_scN2_resolve (f : port_ref)
  (Hf : is_wire_bound_pos A Ar a b r1 f = true)
  (Ht : has_agent A N (fst f)) :
  forall t, resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f = Some t ->
  exists (B : nat) (e : port_ref),
    comb_resolve B f = Some e /\
    (t = rw2'e e \/ is_fresh_handoff_target A Ar sc_N2 r1 t).
```

Suggested proof shape (not yet attempted): induction on the
`sc_N2` resolution `t_chain` from `resolve_ho_gives_t_chain`.
A direct `t_step` step corresponds to one `comb_walk` step; a
diversion step (`far_endpoint sc_N2 p = r2_jump g`, from
`sc_far_endpoint`) corresponds to an `r2seg` block, for which
`r2seg_terminating_r1` / `comb_resolve_r2chain_step` already give the
`comb_resolve` unfolding. The length bound needed is *not*
`sc_cb` in general (a diversion can occur after each `r1` step), so
state the lemma existentially in `B` (or with
`B <= sc_bb1 * (sc_bb2 + 1) + 1`) rather than with `sc_cb`.
Then mirror `comb_filter_r2_term` (pure mechanical swap
`r1 <-> r2`, `sc_N2 <-> sc_N1`, `rw2'e <-> rw1e`), prove the
commonality lemma in step 3 above from `scN1_step` + `r1_jump` +
the `r1seg` mirror of `r2seg_terminating_r1`, and assemble C1.

## (c) Why the prior approaches failed, at proof-state level

- **Direct `r2_partner_resolves` on the goal** (worker 1):
  unification error — it concludes at the `N` level about the
  *partner* `jp`, while the goal is at the `sc_N1` level about `j`.
  Expected; the lemma is for internal steps only.
- **Standalone `cross_jump_congr`** (worker 2): it strips the
  desynchronized-leg IH. In proof-state terms, after
  `destruct (r2_jump g)`, the goal is a bare equality of two
  resolutions with no IH relating the remaining walks, so the
  `t_chain` mirror argument has nothing to attach to.
- **`comb_resolve` characterization via `sc_wl_char`**: blocked on
  `sc_wl_char` being `Admitted` (non-HO) and its mirror not existing.
  This round shows the *per-leg* half of that route can be done
  cleanly (`comb_filter_r1_term`), but the *existence* half is the
  part `sc_wl_char` was providing, and it is still missing.
- **Direct combined-walk induction**: the worker got the per-leg
  chains (`comb_walk_r1_tchain`) but could not show the first
  `r2`-wire-bound port equals `j`. The present work confirms that
  sub-step is closable *once a `comb_resolve` success premise is
  available* (via `filter_comb_walk_head_is_start_r1` +
  `comb_walk_pure_r2`), i.e. the stall was not the head step itself
  but the missing existence premise feeding the induction.

The exact stuck state for the next attempt is therefore:

```
(* after: pose proof (resolve_ho_gives_t_chain ... Hres) *)
Hres : resolve_wire_endpoint_ho A Ar sc_N2 a b r1 sc_bb1 f = Some t
|- exists (B : nat) (e : port_ref), comb_resolve B f = Some e
```

with `comb_filter_r1_term` (now `Qed`) waiting on exactly that
premise. Until that premise is produced, `t_chain_terminal_unique`
cannot be applied, and no amount of per-leg bridge work closes C1.

## Statement caveat (re-verified, not a Compute counterexample)

The `comm_map` direction in C1 is correct for plain terminals
(`fst e` outside `a b c d`, fixed by `cm_fixes_agent`). For a
hand-off terminal, `rw1e`/`rw2'e` freshen with different bases
(`N` vs `sc_N2`/`sc_N1`) and `cm_fresh1`/`cm_fresh2p` go in opposite
directions, so C1 as stated is not valid in full section generality;
it holds in the lambda wire-only system (no hand-off connections).
If the crux is ever reused outside that system, add a plain-terminal
side condition (e.g. on `e`: `is_bound_port` false for both rules,
equivalently `~ is_fresh_handoff_target` for the resulting `t` plus
`fst t` outside `a b c d`). No `Compute` counterexample was produced
in this round; this is a statement-shape risk, not a proven
counterexample, and `sc_wl_block`'s actual use should be checked
before strengthening.
