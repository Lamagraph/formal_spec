# Strategy report: the `Hagent` admit in `sc_wl_char` (hand-off branch)

**File:** `src/INet/Rewrite.v`
**Admit location:** lines 20423–20424, inside `Local Lemma sc_wl_char` (starts line 19884).
**Verdict:** **The admit as stated is not provable.** `has_agent A N ey` is *false* in the
surrounding context (`ey` is a freshened id, strictly above every agent of `N`). The
intended argument ("all links of `sc_N2` connect ports of `N`") is **false** for the very
link that carries `e`. The hand-off branch is not closable by the current proof skeleton;
the skeleton itself (the `exists e` at line 20394) is the defect. Details and the correct
fix below.

---

## 1. Exact context of the admit

The admit sits in the `n = S n'` case, branch `[e] not r1-bound in sc_N2: t = e`,
sub-goal `Hcomb_f' : comb_resolve sc_bb2 f' = Some e`, hand-off disjunct of
`resolve_ho_split`. Surrounding code (lines 20392–20427, verbatim):

```coq
             { (* [e] not r1-bound in sc_N2: [t = e] *)
               change (Some e = Some t) in H. injection H as Ht. subst t.
               exists e. split.
               { (* [comb_resolve (S n' + sc_bb2) p = Some e]: the combined
                    walk from [p] jumps to [f'] (the r2 partner of [f]), then
                    follows the r2 chain [f' -> ... -> e], which the [sc_bb2]
                    budget absorbs. [e] is not r1-wire-bound, so the walk
                    terminates at [e]. *)
                 assert (Hnb1e : is_wire_bound_pos A Ar a b r1 e = false).
                 { destruct (is_wire_bound_pos A Ar a b r1 e) eqn:Hwb1e.
                   { apply (wire_bound_implies_bound A Ar a b r1 e) in Hwb1e.
                     rewrite Hib_e in Hwb1e. discriminate Hwb1e. }
                   { reflexivity. } }
                 assert (Hcomb_f' : comb_resolve sc_bb2 f' = Some e).
                 { pose proof (resolve_ho_split A Ar N c d r2 sc_bb2 f' e Hresf') as Hsplit.
                   destruct Hsplit as [Hplain|Hfresh].
                   { (* plain r2-resolution: the combined walk follows it *)
                     exact (comb_resolve_sim_r2 sc_bb2 f' e Hplain Hnb1e). }
                   { (* hand-off: [e] is a freshened target (not in [N]), but [e]
                        is the far-endpoint of [p] in [sc_N2]; all links in [sc_N2]
                        connect ports of [N], so [e] is a port of [N]. Contradiction. *)
                     destruct Hfresh as [pr [Hhc Heq]].
                     destruct Hhc as [c' [Hcin Hhop]].
                     destruct e as [ey eq].
                     assert (Hnoagent : ~ has_agent A N ey).
                     { intro Hag.
                       apply (freshen_pr_not_agent_of_N A N pr ey eq).
                       { symmetry in Heq. exact Heq. }
                       { exact Hag. } }
                     (* [e] is a port of [N]: it is the far-endpoint of [p] in
                        [sc_N2], and all links in [sc_N2] connect ports of [N]. *)
                     assert (Hagent : has_agent A N ey).
                     { admit. }
                     exfalso.
                     apply Hnoagent.
                     exact Hagent. } }
```

### Hypotheses in scope at the admit (with origins)

Outer section context (`Section Commutation`, lines 11047–11068):
- `Hwf : well_formed A Ar N`
- `Hap_ab : is_active_pair A Ar N a b`, `Hap_cd : is_active_pair A Ar N c d`
- `Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d`
- `Hr2 : well_formed A Ar (ru_rhs r2)`, `Hc2 : conn_valid A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2)`
- `sc_N2 := raw_splice A Ar N c d r2` (line 11087); `sc_wf2 : well_formed A Ar sc_N2` (line 15646)
- `sc_bb2 := Ar (fst (ru_lhs r2)) + Ar (snd (ru_lhs r2))` (line 11978)
- `r2res f := resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 f` (line 14925)
- `r2_jump f := match wire_partner_of A Ar c d r2 f with Some f' => r2res f' | None => None end` (line 14930)

Walked into by `sc_wl_char` (lines 19884–20405):
- `Hp : has_agent A N (fst p)`, `Hpc : fst p <> c`, `Hpd : fst p <> d` (lemma params)
- `H : resolve_wire_endpoint A Ar sc_N2 a b r1 (S n') p = Some t` (after `subst t`, `t = e`)
- `Hfe_sc : far_endpoint A sc_N2 p = Some e` (line 19895)
- `HfeN_destr : far_endpoint A N p = Some f` (line 19900)
- `Hwb2 : is_wire_bound_pos A Ar c d r2 f = true` (line 19903, `true` branch)
- `Hwpf : wire_partner_of A Ar c d r2 f = Some f'` (from `r2_jump_Some_char`, line 16859)
- `Hresf' : r2res f' = Some e` (i.e. `resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 f' = Some e`)
- `Hib_e : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b e = false` (line 19915, `false` branch)
- `Hnb1e : is_wire_bound_pos A Ar a b r1 e = false` (line 20400)

Inside the hand-off disjunct (lines 20413–20420):
- `Hfresh : is_fresh_handoff_target A Ar N r2 e`
- `pr : port_ref`, `Hhc : exists c', In c' (ru_conn r2) /\ handoff_port A c' = Some pr`, `Heq : e = freshen_pr A N pr`
- `c' : connection A`, `Hcin : In c' (ru_conn r2)`, `Hhop : handoff_port A c' = Some pr`
- `ey : nat`, `eq : e = (ey, snd e)`
- `Hnoagent : ~ has_agent A N ey` (already established, via `freshen_pr_not_agent_of_N`)

**Goal at the admit:** `comb_resolve sc_bb2 f' = Some e`.
**Admit sub-goal:** `has_agent A N ey`.

---

## 2. Why the intended argument fails

The comment's argument is: "`e` is the far-endpoint of `p` in `sc_N2`; all links in
`sc_N2` connect ports of `N`; so `e` is a port of `N`."

The universal premise is **false**. `sc_N2`'s links decompose as (lemma `sc_links_N2`,
line 13887):

```coq
nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2
```

with (lines 11860, 11885, 11930, 11874):
- `crw2' l = mk_link (fst (rw2' l)) (snd (rw2' l))`, `rw2' l = rewire_link A Ar N c d r2 l`
- `Lk2 = filter (fun l => negb (is_main_main_link c d l) && negb (link_incident_wire_bound A Ar c d r2 l)) (nt_links N)`
- `cfl2 = map (fun l => mk_link (freshen_pr A N (fst l)) (freshen_pr A N (snd l))) (nt_links (ru_rhs r2))`
- `wl2 = wire_links A Ar N c d r2`

Three blocks, and **two of them carry non-`N` endpoints**:

1. **`cfl2` (fresh RHS links):** every endpoint is `freshen_pr A N _`, i.e. a fresh id
   `fresh_id A N x = max_agent_id A N + 1 + x`, which is **not** an agent of `N`
   (`fresh_id_notin_N`). So `cfl2` links do *not* connect ports of `N`.

2. **`wl2` (materialized wire links):** each element is
   `wire_link A Ar N c d r2 c = Some (mk_link qi qj)` where
   `qi = resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 bi`,
   `qj = resolve_wire_endpoint_ho A Ar N c d r2 sc_bb2 bj`
   (`wire_link`, line 284; `sc_bb2 = aa + ab` is exactly the `max_steps` used).
   The resolver is **hand-off-aware**, so a resolution endpoint can be
   `freshen_pr A N pr` — a freshened hand-off target, **not** an agent of `N`.
   This is precisely the case we are in.

3. **`map crw2' Lk2` (kept links):** endpoints are `rewire_endpoint A Ar N c d r2 _`
   applied to endpoints of links of `N`. By `rewire_at_bound` (line 426), a kept
   endpoint at a **hand-off** boundary position is redirected to `freshen_pr A N pr`
   (again not an agent of `N`); at a **wire** position it is kept unchanged; otherwise
   it is an agent of `N`. So even the kept block can carry freshened endpoints.

Hence the blanket lemma

```coq
forall l, In l (nt_links sc_N2) -> forall e, link_end l e -> has_agent A N (fst e)
```

is **false** and must not be attempted.

### The specific link carrying `e`

In this branch the link `l0` of `sc_N2` joining `p` and `e` is the **materialized wire
link of the connection `c0`** that contains `f` (and `f'`):

- `f` is r2-wire-bound (`Hwb2`) with partner `f'` (`Hwpf`), so `f`, `f'` are the two
  bound ports of a wire connection `c0 ∈ ru_conn r2`.
- `r2res f = Some p`: the ho-walk from `f` takes one step to `far_endpoint A N f = Some p`
  and stops, because `p` is not a bound port of `r2` (`Hpc`, `Hpd` ⇒ `p` is not at `c`/`d`).
  (Same derivation as in `sc_far_endpoint`, lines 15943–15960.)
- `r2res f' = Some e` (`Hresf'`), and in the hand-off disjunct `e = freshen_pr A N pr`.
- Therefore `wire_link A Ar N c d r2 c0 = Some (mk_link p e)`, so `mk_link p e ∈ wl2 ⊆ nt_links sc_N2`.

This is exactly the argument carried out in `sc_far_endpoint` (lines 16107–16142:
`Hwlc0 : wire_link A Ar N c d r2 c0 = Some (mk_link p t)`, `Hwl : In (mk_link p t) wl2`,
`HltN2 : In (mk_link p t) (nt_links sc_N2)`), with `t = e` here.

So the link that makes `e` the far endpoint of `p` in `sc_N2` is `mk_link p e ∈ wl2`,
and **its endpoint `e` is a freshened hand-off target, not a port of `N`**. The premise
"all links of `sc_N2` connect ports of `N`" fails for this very link. The intended
argument is unsound.

### Consequence for the admit

`ey = fst e = fst (freshen_pr A N pr) = fresh_id A N (fst pr)`. By `fresh_id_notin_N`
(used inside `freshen_pr_not_agent_of_N`, line 1773) this id is not an agent of `N`, so
`has_agent A N ey` is **false** in the context. The admit asks for a false statement; it
cannot be discharged by any chain of the existing lemmas. `Hnoagent` (already proved
just above) is in fact the *true* direction.

---

## 3. The real obstruction: the branch goal is false, the context is consistent

The goal of the hand-off branch is `comb_resolve sc_bb2 f' = Some e`. Two facts collide:

**(a) `comb_resolve` never yields a freshened port.** Lemma `comb_resolve_result_in_N`
(line 17312):

```coq
Local Lemma comb_resolve_result_in_N (n : nat) (q : port_ref)
      (Hq : has_agent A N (fst q)) :
  forall x, comb_resolve n q = Some x -> has_agent A N (fst x).
```

With `Hf'_agent : has_agent A N (fst f')` (derived as in the lemma's own proof,
lines 17344–17359: `f'` is the r2 wire-partner of `f`, hence a `c`/`d` boundary port,
hence an agent of `N` via `Hap_cd`), this gives
`comb_resolve sc_bb2 f' = Some e -> has_agent A N ey`, which contradicts `Hnoagent`.
So the branch goal is **false**.

**(b) The context is consistent.** Nothing in the context forbids the configuration:
`f` (wire-bound, partner `f'`) linked to `p` in `N`; `f'` linked in `N` to a chain of
bound ports ending at `f_h`, a bound port whose connection `c'` is a hand-off with port
`pr`. The raw splice then materializes `c0` as the link `mk_link p (freshen_pr A N pr)`
— a perfectly well-formed splice (`sc_wf2`). So `False` is **not** derivable from the
context alone; the branch cannot be closed by `exfalso` either.

The current skeleton tries to close the branch by proving `Hagent : has_agent A N ey`
(false) and contradicting `Hnoagent`. That is circular *and* unsound: `Hagent` is not a
consequence of the context. Note also the structural trap: inside
`assert (Hagent : ...). { ... }` the outer goal `comb_resolve sc_bb2 f' = Some e` is
**not** available as a hypothesis, so `comb_resolve_result_in_N` cannot be applied to
the goal directly; and `exfalso` before using the goal destroys it. There is no
tactic-level escape within the current skeleton.

### What the combined walk actually does here

`comb_walk`/`comb_next` (lines 11989, 17535) stop at a port `bl` whose far endpoint is
**not** wire-bound by either rule; `comb_resolve n q = Some e` means the walk ends at
`bl` with `far_endpoint A N bl = Some e` (lemma `comb_walk_reaches_last`, line 12014).
In the hand-off case the walk from `f'` ends at the last wire-chain port `bl` whose far
endpoint is `f_h` — the **bound** port of the hand-off connection `c'`. Since `f_h` is
not wire-bound (its connection is a hand-off, `wire_partner_of = None`), the walk stops
there and

```
comb_resolve sc_bb2 f' = Some f_h        (not Some e!)
```

where `f_h` is a port of `N`. The freshened target `e = freshen_pr A N pr` is produced
only by the *hand-off-aware* resolver (`resolve_wire_endpoint_ho`), which `comb_resolve`
deliberately is not.

### The defective witness

Line 20394 commits to `exists e` (i.e. `t' = e`) for the outer goal

```
exists t', comb_resolve (n + sc_bb2) p = Some t' /\ t = rw2'e t'.
```

In the hand-off case the combined walk from `p` (one jump `p -> f -> f'`, then the r2
chain) ends at `bl` with far endpoint `f_h`, so the correct witness is `t' = f_h`, and
the second conjunct reads `e = rw2'e f_h`. Since `f_h`'s connection is the hand-off
`c'` with port `pr`, `rewire_at_bound` (line 426) gives
`rw2'e f_h = freshen_pr A N pr = e` — the conjunct holds **by design**. The witness `e`
is simply wrong in this branch; that is the root defect.

---

## 4. Recommended fix (restructure, do not patch the admit)

Replace the `exists e` + `Hcomb_f'` skeleton in the `[e] not r1-bound` branch by a
case split on `resolve_ho_split` **before** choosing the witness:

```coq
pose proof (resolve_ho_split A Ar N c d r2 sc_bb2 f' e Hresf') as Hsplit.
destruct Hsplit as [Hplain|Hfresh].
```

**Plain case** (`Hplain : resolve_wire_endpoint A Ar N c d r2 sc_bb2 f' = Some e`):
keep the current proof — `exists e`, `Hcomb_f'` via `comb_resolve_sim_r2 sc_bb2 f' e
Hplain Hnb1e`, then `comb_resolve_ext` and the final `unfold comb_resolve. cbn. ...`
block (lines 20428–20436) unchanged.

**Hand-off case** (`Hfresh : is_fresh_handoff_target A Ar N r2 e`):
1. Extract the walk data:
   ```coq
   pose proof (resolve_ho_gives_t_chain A Ar N c d r2 Hc2 sc_bb2 f' e Hresf') as Hdata.
   ```
   (`resolve_ho_gives_t_chain`, line 6632) yields
   `exists tl bterm, t_chain ... f' (f' :: tl) /\ t_last (f' :: tl) = Some bterm /\
   (far_endpoint A N bterm = Some e /\ is_bound_port ... e = false)
    \/ (exists f i c p, far_endpoint A N bterm = Some f
          /\ is_bound_port ... f = true
          /\ wire_partner_of A Ar c d r2 f = None
          /\ bound_pos_of ... f = Some i
          /\ conn_of_bound A (ru_conn r2) i = Some c
          /\ In c (ru_conn r2)
          /\ handoff_port A c = Some p
          /\ e = freshen_pr A N p)`.
   In this branch the second disjunct holds; call its witness `f_h` (the bound port of
   the hand-off connection).
2. Witness `t' := f_h`. Prove:
   - `comb_resolve (S n' + sc_bb2) p = Some f_h`:
     one combined step `p -> f -> f'` (as in lines 20430–20436), then the r2 chain
     `f' ~> bterm` via `comb_resolve_r2chain_step`-style reasoning (line 17396) or
     `t_chain_terminating_resolves_ho` (line 9139) + the `comb_walk_reaches_last`
     characterization; the terminal far endpoint is `f_h`, which is not wire-bound by
     r1 (`sc_bound_r2_not_r1wb`, line 17372) nor by r2 (`wire_partner_of = None`).
   - `e = rw2'e f_h`: `f_h` is a `c`/`d` boundary port whose connection is the hand-off
     with port `pr`, so `rewire_endpoint A Ar N c d r2 f_h = freshen_pr A N pr = e`
     (unfold `rewire_endpoint`/`rewire_at_bound`; use `Hhop`/`Heq`).
3. Delete the `Hagent` admit and the `exfalso`/`Hnoagent` block entirely.

Supporting lemmas already in the file (exact names/signatures):
- `comb_resolve_result_in_N` (17312) — `comb_resolve` results are ports of `N` (use to
  sanity-check the plain case; not needed for the hand-off witness).
- `resolve_ho_gives_t_chain` (6632) — extracts `bterm` and the hand-off data.
- `t_chain_terminating_resolves_ho` (9139) — a terminating `t_chain` resolves to the
  terminal's far endpoint.
- `comb_resolve_r2chain_step` (17396), `comb_resolve_ext` (17249),
  `comb_resolve_sim_r2` (17206), `comb_walk_reaches_last` (12014) — combined-walk
  stepping/budget lemmas.
- `sc_bound_r2_not_r1wb` (17372) — an r2-boundary port is not r1-wire-bound.
- `rewire_endpoint_not_bound` (17262) — `rewire_endpoint` fixes non-boundary ports.
- `freshen_pr_not_agent_of_N` (1773), `freshen_pr_not_bound` (3673) — freshened ports
  are neither agents nor boundary ports of `N`.
- `sc_far_endpoint` (15913) — `far_endpoint A sc_N2 p = r2_jump f` in this branch
  (already used at line 19898).
- `sc_links_N2` (13887), `sc_p_not_in_cfl2` (14951) — link-block facts if the
  `l0 ∈ wl2` argument is ever needed.

---

## 5. Pitfalls

1. **Do not attempt the blanket lemma** `forall l, In l (nt_links sc_N2) -> forall e,
   link_end l e -> has_agent A N (fst e)`. It is false: `cfl2` endpoints are fresh ids,
   `wl2` endpoints can be freshened hand-off targets, and `map crw2' Lk2` endpoints can
   be freshened via `rewire_at_bound`. Any proof attempt will bottom out in
   `fresh_id_notin_N` contradictions.
2. **The admit's goal is false.** `ey = fresh_id A N (fst pr)`; `has_agent A N ey`
   contradicts `fresh_id_notin_N`. No tactic sequence proves it. If a worker "succeeds"
   by `admit`-ing deeper or by `exfalso` from an unrelated contradiction, the resulting
   proof is unsound or the branch was mis-scoped.
3. **`assert` hides the outer goal.** Inside `assert (Hagent : ...). { ... }` the goal
   `comb_resolve sc_bb2 f' = Some e` is not a hypothesis; `comb_resolve_result_in_N`
   cannot consume it. And `exfalso` before consuming the goal discards it. The current
   skeleton has no valid completion — this is a structural defect, not a missing lemma.
4. **`comb_resolve` vs `resolve_wire_endpoint_ho`.** The combined walk stops at the
   hand-off's **bound** port `f_h` (result `Some f_h`); only the ho-resolver returns the
   freshened target. Confusing the two is the source of the original comment's error.
   `wire_endpoint_ho_wf` (4788) proves the ho-endpoint is an agent of the *splice*
   (`has_agent A sc_N2 (fst e)`), **not** of `N` — it cannot supply `has_agent A N _`.
5. **Budget bookkeeping.** `sc_bb2 = aa + ab` is the exact `max_steps` of `wire_link`
   and of `r2res`; the outer budget is `n + sc_bb2` with `n = S n' >= 1`, so the extra
   `p -> f -> f'` step fits. When reworking the hand-off case, keep
   `t_chain_terminating_len_bound`-style length evidence (cf. line 19992) so
   `comb_resolve_ext`/`comb_resolve_r2chain_step` apply.
6. **`f'`-agent premise.** `comb_resolve_result_in_N` needs `has_agent A N (fst f')`;
   derive it from `Hwpf` + `wire_partner_preserves_wire_bound` +
   `wire_bound_implies_bound` + `Hap_cd` (pattern at lines 17344–17359), not by
   assumption.
7. **Dedup in `wl2`.** `wire_links` applies `remove_dup_links`; to recover the
   connection `c0` from a link use `In_remove_dup_links` (316) + `in_flat_map`, as in
   `sc_far_endpoint` lines 16124–16132.

## 6. Bottom line for the executing agent

- The admit **cannot** be filled in place. Report the subtask as Blocked with this
  report, or (preferred) execute the restructure of §4: split on `resolve_ho_split`
  before `exists`, witness `t' = f_h` in the hand-off case via
  `resolve_ho_gives_t_chain` + `rewire_at_bound`, and delete the `Hagent`/`exfalso`
  block.
- If the restructure is out of scope for the subtask, the minimal honest alternative is
  to replace `{ admit. }` with a `Fail`-marked comment and escalate: the lemma
  `sc_wl_char` as currently sketched is not provable with witness `e` in the hand-off
  case.
