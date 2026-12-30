# Detailed plan — #130 ChannelSig generics

Base: `dev` @ `72ab2b7` (#129 merged). Branch: `feature/130-channelsig`.
No statement changes (wrappers preserve statements). Verify each generic
via rocq-mcp before applying. Gates per subtask: `dune build` +
`dune build @doc` green; final `rocqchk` in S3. No `Admitted`/`Admit`/
`Abort`. Pinned laws untouched.

## S1 — Generic `pq_no_done_before` in `ChannelSig.v` (~55 lines)

`InfraAlloc.pa_pq_no_done_before_impl_initial_aux` (:941, 64 lines) and
`InfraFree.pf_pq_no_done_before_impl_initial_aux` (:942, 64 lines) are
byte-identical modulo `Ctrl.PA`/`Ctrl.PF` and one hypothesis: PA takes
`(Hstep : Ctrl.PA.Rq.step rq = rq)` and finishes non-`Done` branches with
`exact Hstep`; PF's `MakeFreeRequester.step` is definitionally the
identity (`ComputeUnitProto.v:903`), so PF finishes with `reflexivity`.

- Parameterise over `RQ SNAP LIVE`, `PQ`, `pstep`, `step`, taking as
  hypotheses: the `HPQ_S` let-form unfolding (`PA_PQ_S` `InfraAlloc.v:444`
  / `PF_PQ_S` `InfraFree.v:884`, both `reflexivity`), the base case
  `PQ … 0 = ((Request, rq, snap), live)`, `Hpstep_aux : forall st live,
  fst (fst st) <> Done -> snd (fst (fst (pstep st live))) = step
  (snd (fst st))`, the `is_done_at` iff, and `Hstep : step rq = rq`.
  Each channel proves the two small side conditions (~6 lines each) and
  applies the generic; PF passes `eq_refl` for `Hstep`.
- **Risk — PoC first:** the generic proof must reproduce the `HPQ_S`
  rewrite + `let_pair_eq` handling without a `change` on a concrete
  fixpoint. Verify **PF (simpler) end-to-end** before migrating PA. If it
  cannot close the `let` dance, fall back to a `ChannelSig` Ltac — do not
  keep two 65-line bodies. Both lemma statements preserved verbatim by
  wrappers. `InfraAlloc.v:65` / `InfraFree.v:39` already import
  `ChannelSig` — no layering issue.
- One commit per file: ChannelSig.v (generic), InfraFree.v (PF wrapper),
  InfraAlloc.v (PA wrapper).

## S2 — `PhaseWindows` functor in `ChannelSig.v` (~40 lines)

`is_done_at`/`is_handshake_at` definitions + 3 conversion lemmas
(`is_done_at_of_phase`, `is_handshake_at_of_phase`,
`phase_of_done_of_is_done_at`) are EXACT ×3 in `ComputeUnitProto.v`:
Get `:1013-1029` + `:1093-1111`, Alloc `:1260-1276` + `:1362-1380`,
Free `:1790-1806` + `:1829-1847`. ProtoSave has none (states `pprogress`
directly in `phase_of` form). All four states have the
`ChannelPhase * Rq.t * Snap` triple shape.

- Add functor `PhaseWindows` parameterised by `PQ` only (`phase_of` is
  the first projection). Migrate via `Include (PhaseWindows … PQ)` inside
  each `Proto*` — **`Include`, not an alias `Definition`**, so downstream
  `unfold Ctrl.PA.is_done_at` sites in `InfraAlloc.v` (~30) keep
  unfolding to the match. ProtoSave may adopt it too (gains the windows
  without changing `pprogress`) — do so only if the `Include` is
  drop-in; otherwise leave ProtoSave and report.
- **Do not** unify with `ChannelSigDefs.is_done_at` (`ChannelSig.v:355`,
  `phase_of (sig_state …) = Done`) — definitionally different encoding;
  unifying would be a statement/definition change at ~30 sites.
  `ComputeUnitProto` already imports `ChannelSig`; no new dependency.
- One commit per file: ChannelSig.v (functor), ComputeUnitProto.v
  (migration).

## S3 — Review, quality gate, merge (parent)

- Whole-diff review of `git diff 72ab2b7...HEAD`: both generic lemmas /
  functor present, wrappers preserve statements verbatim, no two 65-line
  bodies remain, `Include` used (not aliases), `ChannelSigDefs.is_done_at`
  untouched, no `Admitted`/`Admit`/`Abort`, pinned laws untouched.
  Iterate to zero findings.
- Quality gate: `dune build`, `rocqchk` (background), `dune build @doc`.
- Fast-forward merge `feature/130-channelsig` into `dev`. Do not push
  unless asked. Last commit carries `Closes #130`.
