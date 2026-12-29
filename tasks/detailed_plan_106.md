# Detailed plan — issue #106: Self-contained rocqdoc for Arch

## Decision record

- [USER GUIDANCE] (verbatim, issue #106): "Arch only (Recommended)",
  "Option 1. But create task issue to create diagram generator.",
  "Bram MUST be preserved for the future. If removed, restore it. Othe
  (Channel, Control, Memory) must be removed. So, clean respective
  comments up.", "List + file follow-on issues (Recommended)".
- Scope: `src/Arch/*.v` (58 files) only. INet/λ decisions in
  `docs/design.md` get a follow-on; `design.md` is deleted only when
  they land.
- `docs/cu-signatures.md`: deleted (diagram-generator follow-on is
  issue #107).
- `explicit-datapath-machine.md` + `refactor-notes/`: audit first (S0);
  delete only after every item is applied/superseded or recorded as a
  follow-on issue.
- `Channel.v`, `Memory.v`, `Control.v`: removed (verified unimported;
  chain `Control → Memory → Bram`, `Channel` standalone). `Bram.v`:
  PRESERVED for the future; comments cleaned only. `src/dune`
  auto-discovers `.v` files — no manifest edit.
- CTL/CTL* frozen. Process docs stay: `principles-*`, `developer.md`,
  `rocq-cheatsheet.md`, `ltac2.md`, `AGENTS.md`, skills, `tasks/`.
- No statement changes anywhere. Comment-only diffs in S1–S4 (file
  deletions only in S4). Proving not involved; gate is `dune build` +
  `dune build @doc` per subtask.

## Grounded inventory (verified 2026-12-29, read-only)

- Direct doc-path refs in Arch: 9 lines in 8 files (`Bram.v:13,17`,
  `Channel.v:13`, `ClockDomain.v:17`, `ComputeUnitContext.v:19` →
  `tasks/clash_analysis/SUMMARY.md`, `Memory.v:14`, `RhsShape.v:11`,
  `Rtl.v:10`, `Tactics.v:30` → `docs/rocq-cheatsheet.md`).
- `issue #N` / `task #N` lines: 151, worst `ComputeUnitProto.v` (23),
  `Core.v` (17), `InfraBridge.v` (8), `InfraSave`/`InfraAlloc` (7 each).
- `docs/design.md`: 28 standing decisions (lines 91–444) + layout
  (31–91) + open questions (444+). Arch subset: BRAM/clock-domain
  (#12), channel D2/D-list/D-chan/D-cycle/D-rx/D-defer (#38),
  Mem-backed storage (#66), component-law-first / processor-drives-Mem
  / swappable decodes (#65), agent-size placeholder, shared label
  type (#92), one clocked memory machine (#103), latency exhibited +
  LTL automation (#104/#105).

### S0: Decision audit (read-only; ledger + unapplied list)

**Code:** no `.v` changes. Three read-only workers (one per source):
`docs/design.md`, `docs/explicit-datapath-machine.md`, `refactor-notes/`.
Each verdict per decision: *applied / superseded / stale / unapplied-but-intended*,
with evidence (grep/`rocq_query` against live `.v`). Reports to
`tasks/proof_notes/106/S0/audit-{design,datapath,refactor-notes}.md`.
**Tests:** none (read-only audit).
**Docs:** parent synthesizes the ledger into this plan's `## Design Notes`;
unapplied-but-intended items are listed on issue #106 and filed as
follow-on task issues.

**Spec:**
- A decision counts as *applied* only if the construct it describes
  exists in current `src/Arch` (name it). *Superseded* requires naming
  the superseding decision/code. *Stale* = describes a state that no
  longer exists and whose intent is already discharged elsewhere.
  *Unapplied-but-intended* = the proposal was explicitly deferred /
  left for scheduling and nothing superseded it.
- The parent reviews the three reports, resolves conflicts, writes the
  ledger, posts it on #106, files follow-on issues, commits the plan
  update + audit reports.

### S1: Comment refactor — foundations

**Code:** `src/Arch/Rtl.v`, `ClockDomain.v`, `Util.v`, `Protocol.v`,
`ChannelSig.v`, `Ltl.v`, `LtlTac.v`, `Ctl.v`, `CtlTac.v`, `CtlStar.v`,
`CtlStarTac.v`, `Tactics.v`, `TacticsSelfTest.v`, `LtlTacSelfTest.v`,
`CtlTacSelfTest.v`, `CtlStarTacSelfTest.v` — comments only.
**Tests:** comment-only diff (changed lines inside `(* … *)` only);
`dune build` + `dune build @doc` green; zero `Admitted`/`Admit`/`Abort`.
**Docs:** rocqdoc comments restated inline from the S0 ledger / current
code; provenance (`issue #N`, `(Snn)`, doc-path cites) dropped or
replaced by rationale.

**Spec:**
- Worktree-isolated worker; parent integrates. Restate load-bearing
  rationale inline; drop pure provenance. Do not touch `Ctl*` semantics
  or any statement.

### S2: Comment refactor — parts

**Code:** `src/Arch/Allocator.v`, `Mem.v`, `MemContents.v`, `RhsShape.v`,
`Reducer.v`, `ActivePairsStorage.v`, `ActivePairsLoader.v`,
`ReductionResultProcessor.v`, `Agent.v`, `AgentSizeSig.v` — comments only.
**Tests:** as S1.
**Docs:** as S1 (ledger decisions: #12 BRAM/clock, #65, #66, #103, #104).

### S3: Comment refactor — composition

**Code:** `src/Arch/Core.v`, `Infra.v`, `InfraCore.v`, `InfraEntry.v`,
`InfraGet.v`, `InfraSave.v`, `InfraFree.v`, `InfraAlloc.v`,
`InfraBridge.v`, `InfraProgress.v`, `InfraStayProg.v`, `InfraStepPres.v`,
`ComputeUnit.v`, `ComputeUnitContext.v`, `ComputeUnitImpl.v`,
`ComputeUnitProto.v`, `MakeComputeUnit.v`, `CUAlloc.v`, `CUApply.v`,
`CUFree1.v`, `CUFree2.v`, `CUGet.v`, `CUGlobal.v`, `CUHelpers.v`,
`CUIdle.v`, `CUPrepare.v`, `CUReduce.v`, `CUSave.v` — comments only.
**Tests:** as S1.
**Docs:** as S1 (ledger decisions: #92 shared label type, #103, #104/#105).

### S4: Legacy disposition

**Code:** delete `src/Arch/Channel.v`, `src/Arch/Memory.v`,
`src/Arch/Control.v`. `src/Arch/Bram.v`: comments only (de-reference
`docs/design.md`, restate BRAM/clock-domain rationale inline from the
ledger; preserve the file and all statements).
**Tests:** `dune build` + `dune build @doc` green (no importers to break);
`grep -rn "Require.*\(Channel\|Memory\|Control\)\b" src/ --include='*.v'`
empty (excluding `ChannelSig`).
**Docs:** Bram header self-contained.

**Spec:**
- Verify no importers again immediately before deleting (the two
  `ChannelSig` grep hits are a different module).
- Note in the commit that this partially resolves #101 (dead wrappers
  remain #101's).

### S5: md removal + final gates

**Code:** delete `docs/cu-signatures.md`; remove Arch decisions from
`docs/design.md` (keep INet/λ decisions + layout header until the
follow-on lands); delete `docs/explicit-datapath-machine.md` and
`refactor-notes/` **only if** S0 verdicts allow (every item applied /
superseded / recorded as follow-on issue).
**Tests:** `dune build` exit 0; `rocqchk` over the dune build tree;
`dune build @doc` exit 0; zero `Admitted`/`Admit`/`Abort`.
**Docs:** grep gate — zero `docs/`, `issue #`, `task #`, `(S\d+)` in
`src/Arch` comments except an explicit allowlist recorded in the
commit; #107 (diagram generator) already filed.
**Spec:**
- Whole-repo code review of `dev...HEAD` first; last commit carries
  `Closes #106`; merge feature branch to `dev`; do not push.

## Design Notes (discovered during implementation)

### Decision audit (S0 — to be filled by parent synthesis)

(Pending S0 workers.)
