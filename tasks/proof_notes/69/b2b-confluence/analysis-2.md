# Global Analysis — b2b-confluence: id-s machinery re-audit (lens: Statement audit)

## Stuck goal
- **Context.** Phase-3 re-analysis of two consecutive UNSOUND invariants found in the
  B.2b confluence work, both attributed to the fresh-id scheme. The "stuck goal" is the
  confluence theorem in `src/INet/MakeMath.v` (stated over the `NetSig` interface), whose
  multi-step argument leaned on invariants the concrete model (`ListNet`) cannot satisfy.
- **Invariant 1 — `splice_preserves_killing`** (`ListNet.v:313`, currently `Admitted`):
  "killing is stable under a disjoint splice" — if no active pair of `N` touches `(a,b)`
  and `(c,d)` fires, then splicing `(c,d)` leaves `(a,b)` absent. **FALSE**: a pure-wire
  rule splice materializes a new main–main link between RETAINED agents, creating an active
  pair absent from the source net.
- **Invariant 2 — `splice_ids_dead`** (`NetSig.v:228`, axiom; consumed at
  `MakeMath.v:622` in `par_move_disjoint_from_spliced`): "fired ids stay dead forever" —
  after splicing `(a,b)`, no net reached from the result has an agent with id `a` or `b`.
  **FALSE**: `fresh_id A N x = max_agent_id A N + 1 + x` keys off the CURRENT net's max,
  which is NOT monotone under splices.
- **Approaches tried** (per `tasks/detailed_plan.md` §1138–1333): (1) the weak "no active
  pair touches `(a',b')`" invariant — false (wire materialization); (2) the stronger "no
  agent has id `a'`/`b'`" invariant via `splice_ids_dead` — false (non-monotone max);
  (3) "local disjointness via `pair_disjoint`" — false (`par_move_disjoint_from_spliced`
  itself is false, third counterexample). The plan has converged on a corrected fix: make
  the `par_move` mark a set of redexes of the SOURCE net (an `Hmarks` constraint) and drop
  `splice_ids_dead`/`has_agent`/`splice_reachable`.

## Statement correctness
**Verdict: the id-s machinery (the `fresh_id` scheme) is CORRECT as-is for its designed
purpose. The two invariants are incorrect because they ask the scheme to support a GLOBAL
property it was never designed to provide.**

The scheme `fresh_id A N x = max_agent_id A N + 1 + x` (`Freshen.v:35`) is a LOCAL
freshness device: it guarantees the freshened ids are disjoint from the SOURCE net's agent
set AT SPLICE TIME. Nothing in its definition or its proved facts promises monotonicity of
the max or permanence of dead ids.

**EXACT invariants the scheme SUPPORTS (all axiom-free; `Print Assumptions` → "Closed under
the global context" for `fresh_id_notin_N`/`fresh_id_gt_max`, re-confirmed this session):**
1. `fresh_id_gt_max` (`Freshen.v:55`): `max_agent_id A N < fresh_id A N a`.
2. `fresh_id_notin_N` (`Freshen.v:62`): `fresh_id A N a` is not an agent of `N`.
3. `fresh_id_above_all` (`Commutation.v:73`): `has_agent A N y -> fresh_id A N x > y` — a
   fresh id is above EVERY agent of the source net.
4. `fresh_id_inj` / `freshen_pr_inj` (`Freshen.v:74,81`): the shift is injective (fresh ids
   are pairwise distinct).
5. Downstream Qed consequences relying only on the above: `raw_splice_wf` (well-formedness
   preserved), `raw_splice_pres_agent` (agent set is a permutation, `SpliceProps.v:1247`),
   `raw_splice_pres_label` (`SpliceProps.v:1202`), `raw_splice_pres_pair` (a DISJOINT active
   pair survives, `SpliceProps.v:987`), and `splice_kills_pair` (the fired pair is removed
   from the IMMEDIATE result, `ListNet.v:225`).

**EXACT invariants the scheme does NOT support (both independently re-confirmed by
`Compute` probes this session, `coqtop -Q _build/default/src LamaGraph`):**
1. **Monotonicity of `max_agent_id` under splice — FALSE.** `N0 = {0,1,2,3}` (max 3);
   `N1 = raw_splice N0 2 3 r_empty` → `nt_agents N1 = [0,1]`, `max_agent_id N1 = 1`. The
   max DROPPED 3→1 because the fired pair contained the max agent `3` and the empty RHS
   minted no fresh ids.
2. **Permanence of dead ids — FALSE.** Continuing: `N2 = raw_splice N1 0 1 s_one` (RHS one
   agent id 0) → `fresh_id N1 0 = 1 + 1 + 0 = 2`, `nt_agents N2 = [2]`. The id `2` (fired in
   step 1, an agent of the ORIGINAL `N0`) is RE-MINTED as a fresh agent of `N2`.
3. **Stronger form (active-pair re-mint) — FALSE.** `N = {0,1,2,3}` with active pairs
   `(2,3)` and `(0,1)`; `M = raw_splice N 2 3 r23` → `{0,1}` (max 1);
   `K = raw_splice M 0 1 s01` (RHS two agents `0,1` linked `(0,0)-(1,0)`) →
   `nt_agents K = [(2,0),(3,1)]`, `nt_links K = [(2,0),(3,0)]`. So `(2,3)` is an ACTIVE
   PAIR of `K`, and id `2` (fired in step 1) reappears inside an active pair. This is exactly
   the collision that falsifies `par_move_disjoint_from_spliced`.

**Why the scheme is nonetheless correct:** the local invariants (1–5) are precisely what
`raw_splice` needs to be a well-formed, agent-preserving, pair-preserving rewrite. The
one-step commutation `step_commuting` (`Commutation.v:11181`) is built on a `comm_map`/
`shift` (`Commutation.v:51,66`) that explicitly branches on `Nat.min M M1`, so the core
commutation is robust to the max dropping. The defect is not in the id machinery; it is in
the MULTI-STEP invariants the confluence proof layered on top of it.

## Settings consistency
The concrete mechanics are CONSISTENT with the fresh-id scheme; the inconsistencies live in
the COMMENTS/ASSUMPTIONS that justify the two invariants, and in the `par_move` inductive:
- `NetSig.v:223` (comment on `splice_ids_dead`) asserts "the max agent id only grows under
  further splices" — the false monotonicity assumption, directly contradicted by the probe
  (max 3→1).
- `MakeMath.v:601` repeats the same false claim in the comment on
  `par_move_disjoint_from_spliced`.
- `ListNet.v:310-312` (comment on `splice_preserves_killing`) assumes "the splice adds only
  fresh agents" — ignoring that wire materialization (`wire_links`, `Splice.v:327`) can
  create a main–main link between RETAINED agents.
- **Deeper inconsistency — the `par_move` inductive** (`MakeMath.v:555`): `par_move_cons`
  fires the head pair as an active pair of the SOURCE net `N` (`Hap : M.is_active_pair N a
  b`) but recurses on the tail from the INTERMEDIATE splice (`Htail : par_move S' (M.splice
  N a b r) P`), so the tail pairs are active pairs of intermediate nets, not of `N`. This
  admits marks with re-mint collisions (third counterexample). The comment
  (`MakeMath.v:549-551`) claims "`S'` remains a valid mark in the spliced net" by
  `splice_pres_pair`, but that only preserves pairs already active in `N`; it does not
  prevent a later pair from re-minting a deleted id.
- **No mismatch in the agent-set bookkeeping:** `raw_splice_pres_agent` (permutation),
  `raw_splice_pres_label`, `raw_splice_pres_pair`, and `splice_kills_pair` are all Qed and
  mutually consistent with the fresh-id scheme. `net_iso_inv_map`'s "outside" value
  (`max_agent_id A N1 + 1`, `NetIso.v:294`) is evaluated at a FIXED `N1`, so the non-monotone
  max does not affect it.

## Global design gaps
**The alternative (a global monotonically-increasing counter / high-water mark threaded
through the net) would make `splice_ids_dead` TRUE, but it is the wrong fix and very
expensive:**
- **It does not simplify the confluence proof.** The corrected fix (source-net mark +
  `splice_kills_pair`) needs NO dead-id invariant at all. And even with a global counter,
  the two reduction orders in `step_commuting` would still mint DIFFERENT fresh ids
  (order-dependent counter increments), so the `comm_map`/`net_iso` is still required. The
  counter solves a problem the corrected fix already avoids.
- **Cost is very high.** `fresh_id`/`max_agent_id` have **513 references** across the INet
  stack (Commutation.v: 346, Rewrite.v: 74, Splice.v: 34, Freshen.v: 23, SpliceProps.v: 15,
  NetIso.v: 14, ListNet.v: 5, NetSig.v: 2). A global counter is a REPRESENTATION change
  (the `Net` record must carry the counter; `raw_splice` must increment it;
  `max_agent_id`/`net_iso_inv_map`'s `max_agent_id + 1` "outside" value must be re-derived),
  forcing a re-proof of essentially all of Freshen/NetIso/Splice/SpliceProps/Commutation/
  Rewrite/ListNet — thousands of lines, including the 11k-line Commutation commutation proof.
- **It changes the model's semantics** (the counter becomes observable state), undesirable
  for a formal spec whose `.v` sources ARE the specification.

**Other gaps found (separate from the id machinery, for completeness):**
- **Second independent soundness blocker:** `step_commuting` (`Commutation.v:11181`) is a
  `Definition` built on `sc_wl_block` (`Commutation.v:11125`), which is **Admitted**
  (`Commutation.v:11127`; "the live gap of #59 S4", `Commutation.v:11082`). The interface
  axiom `M.step_commuting` (`NetSig.v:255`) is discharged by this concrete Definition
  (`ListNet.v:204,218`), so the one-step commutation — the core of confluence — is currently
  admitted modulo the wire-link permutation. This is independent of the id machinery but must
  be discharged (S4) for confluence to be sound.
- Other `Admitted`s (proof debt, not soundness defects): `orientation_symmetric_swap`
  (`ListNet.v:540`, the swapped-orientation bridge), `resolve_ho_Some_has_agent`
  (`Rewrite.v:2054`), and a `ni_links` permutation lemma (`Rewrite.v:2633`).
- The `par_move` inductive lacks the source-net-mark constraint (`Hmarks`); closing this is
  the single design change that makes `par_move_disjoint_from_spliced` true via
  `splice_kills_pair` and lets `splice_ids_dead`/`has_agent`/`splice_reachable`/
  `is_active_pair_has_agents` be dropped from `NetSig`.

## Recommendation
Top-3 recommended next steps:
1. **KEEP the `fresh_id` scheme as-is.** It is correct for its local purpose (axiom-free
   `fresh_id_notin_N`/`fresh_id_gt_max`/`fresh_id_above_all`), the concrete mechanics
   (`raw_splice_wf`/`raw_splice_pres_agent`/`raw_splice_pres_pair`/`splice_kills_pair`) are
   all Qed and consistent with it, and the one-step `comm_map` already handles the
   non-monotone max. Do NOT switch to a global counter (513 references; representation
   change; does not simplify confluence).
2. **Prove confluence WITHOUT any dead-id invariant**, per the plan's corrected fix:
   strengthen `par_move_cons` with the source-net-mark constraint
   `Hmarks : forall (c d : M.id), In (c,d) S' -> M.is_active_pair N c d`; re-prove
   `par_move_disjoint_from_spliced` by applying `M.splice_kills_pair` to each mark pair
   (every pair is a redex of the source net, hence disjoint from the fired pair); re-verify
   the four call sites (`MakeMath.v:674,794,910,964`) + `par_move_iso_transport` /
   `par_move_step_slide` / `par_move_merge` / `step_star_to_par_move` against the
   strengthened inductive.
3. **Remove the false machinery from the interface and track the remaining blocker:** drop
   `splice_ids_dead`, `has_agent`, `splice_reachable`, `is_active_pair_has_agents` from
   `NetSig.v` (and their `ListNet.v` discharges), and delete the `Admitted`
   `splice_preserves_killing` (`ListNet.v:313`) — it is false and unrecoverable. Separately,
   `sc_wl_block` (S4) must be discharged for `step_commuting` to be fully proved; until then
   confluence remains admitted at the one-step-commutation level regardless of the id
   machinery.
