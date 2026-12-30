# Detailed plan — #129 stay-family generics

Base: `dev` @ `9e95c90` (#128 merged). Branch: `feature/129-stay`.
No statement changes. Verify each generic/Ltac via rocq-mcp before
applying. Gates per subtask: `dune build` + `dune build @doc` green;
final `rocqchk` in S4. No `Admitted`/`Admit`/`Abort`. Pinned laws untouched.

## S1 — `prepare_stay_generic` in `InfraStayProg.v` (~110 lines)

Three manual inductions share one skeleton (`induction k`, `Nat.eq_dec`,
window narrowing, IH destruct, `cu_drive_prepare_parts`, `Hpair_S` via
`Loader.joint_traj_S`, `Hdone_false`, `Hstep_eq` via
`IB.step_prepare_eval`):
- `prepare_stay_when_notdone` (:256, 60 lines)
- `prepare_rhs_none_traj` (:316, 76 lines)
- `prepare_rhs_some_stay` (:392, 99 lines)

The siblings `reduce_stay_when_notdone` (:723) and
`apply_stay_when_notdone` (:907) already use `Util.stay_scheme`; the
prepare lemmas do not.

- Add a local generic in `InfraStayProg.v`, parameterised by the rhs input
  `inp`, taking `Heq_rhs` and `Hdone_false` as hypotheses (the
  `stay_scheme` pattern), concluding ctl + proto + pair + proc +
  rhs-iter. Instances become ~20–25 lines of side conditions each.
  Prefer the local generic over generalizing `Util.stay_scheme` (two
  existing instances to re-verify).
- **Risk crux — PoC first:** `Hdone_false` is derived differently per
  case (`Rhs.out_step_none` on `Heq_rhs` for `None`; `Hrhs_none` at `S k`
  plus loader-out stability for `Some`). Verify the generic closes the
  `S k` case from the stated hypotheses in a rocq-mcp PoC **before**
  deleting any manual proof. If it does not fit, report BLOCKED for the
  `Some` instance with evidence rather than forcing it.
- Statements preserved; call sites (`:559`, `:653`, `:705`) untouched.
  One commit per file (all in InfraStayProg.v — one commit is fine if
  the PoC succeeds for all three; split generic vs instances if cleaner).

## S2 — `free_stay_generic` in `InfraProgress.v` (~55 lines)

`free1_stay_when_pending` (:992, 64 lines) and
`free2_stay_when_pending` (:1056, 67 lines) are both `Util.stay_scheme`
instances, identical except `CtlFree1`↔`CtlFree2`,
`pf_is_pending2`↔`pf_is_freed`, `ctl_free1_done`↔`ctl_free2_done`,
`IB.step_free1_eval`↔`IB.step_free2_eval`.

- Add a local generic parameterised by `(phase : ctl_phase)`, done
  predicate, window predicate, `step_*_eval` lemma, and
  `joint_wiring_free*` lemma (all as hypotheses). Instances become ~10
  lines of argument passing. No statement changes. One commit.

## S3 — `stay_drive_proto` / `stay_wire` Ltacs in `Tactics.v` (~60–80 lines)

`Hdrive_proto` (×4 trajectory instances: `InfraGet:296-308`,
`InfraProgress:1006-1019, 1070-1083`, `InfraStayProg:1153-1166`) and
`Hwire` (×5) are identical modulo traj/wiring names.

- Generalize the rocq-mcp-verified `stay_drive_proto` (verified at the
  `get` site: `stay_drive_proto Ctrl.cu_drive get_traj_S` closes
  `InfraGet.get_stay_when_notloaded`'s `Hdrive_proto`) from the hardcoded
  `get_traj` in the `match goal` pattern to a `traj` `constr` argument;
  re-verify (the `eqn:E` name must be re-bound via a second `match goal`;
  a bare `rewrite E` fails at Ltac-definition time). Add `stay_wire`
  analogously. `Hdone_false` stays manual (genuinely content-bearing;
  `get` needs an extra `destruct (pg_aux …)` + `discriminate`). The
  PLNone instances (`reduce`/`apply`) do not fit this shape.
- Apply to all 4 `Hdrive_proto` and 5 `Hwire` sites. One commit per
  file (Tactics.v + each swept file).
- PoC the `traj`-parameterized `stay_drive_proto` in rocq-mcp first.

## S4 — Review, quality gate, merge (parent)

- Whole-diff review of `git diff 9e95c90...HEAD`: no statement changes,
  all three prepare lemmas + both free lemmas generic, all
  `Hdrive_proto`/`Hwire` sites swept (or documented non-fits), no
  `Admitted`/`Admit`/`Abort`, pinned laws untouched. Iterate to zero
  findings.
- Quality gate: `dune build`, `rocqchk` (background), `dune build @doc`.
- Fast-forward merge `feature/129-stay` into `dev`. Do not push unless
  asked. Last commit carries `Closes #129`.
