# Code review — issue #106: self-contained rocqdoc for Arch

- Branch: `feature/106-self-contained-rocqdoc`, HEAD `1b09445`, base `dev` (`17a8890`)
- Reviewed: `git diff dev...HEAD` (S0 plan/audit, S1 foundations, S2 parts, S3
  composition, S4 deletions, S5 md removal + `docs/design.md` Arch pruning)
- Mode: read-only review (no files edited, no commit). This report is the only
  file written.
- Verdict: **not zero findings — 2 blocking, 4 minor.** Do not merge until the
  two blocking findings are fixed (comment-only fixes, one follow-up commit
  suffices for findings 1, 4, 5; finding 2 is a `docs/design.md` edit).

## Findings

### 1. BLOCKING — `src/Arch/Agent.v`: stale references to the deleted `Memory` module

`Agent.v:31,36,54-56,65` still cite `[LamaGraph.Arch.Memory]`, claim
`[Agent]` sits "below [Memory]", and claim the agent-size definitions
`[agent_bits]`, `[agent_words]`, `[agent_payload]`, `[agent_pf]` and the
pack/unpack round-trip lemmas "remain in `[LamaGraph.Arch.Memory]`".
`Memory.v` was deleted in S4 (`af5d6a2`); those definitions exist nowhere in
HEAD (`grep -rn agent_bits\|agent_words\|agent_payload\|agent_pf src/Arch/`
hits only these comments). A fully-qualified `LamaGraph.*` scan of all
`src/Arch/*.v` comments found these two `Memory` references as the only
dangling module reference in the tree. This is exactly the self-contained
rocqdoc defect #106 exists to remove, and it was introduced by ordering:
S2 cleaned `Agent.v` before S4 deleted `Memory.v`, and S4 cleaned only
`Bram.v`.

Fix (comment-only): rewrite the layering paragraph at `Agent.v:30-36` —
`[Agent]` depends only on `INet.Net` and Stdlib; the reducer / loader /
processor depend on it. Delete the "remain in `[LamaGraph.Arch.Memory]`"
sentence at `Agent.v:53-56` and drop the now-nonexistent `[agent_bits]` /
`[agent_words]` / `[agent_payload]` / `[agent_pf]` names from `Agent.v:61-65`
(the caller-supplied `k` note can keep the prose without naming them).

### 2. BLOCKING — `docs/design.md`: target-layout tree lists modules deleted in S4

`docs/design.md:72,74-76` still list `Channel.v`, `Memory.v`, `Control.v`,
and `Datapath.v` as if present, and `:77` lists `src/Correctness.v` (which
never existed as a file; the theorem is `ComputeUnitSig.one_step_soundness`).
The plan deferred a full layout rewrite to the follow-on, but S4's deletion
makes these entries actively false, not merely stale — the S5 Arch pruning
left the one remaining Arch-bearing section pointing at deleted files.

Fix: replace the `Arch/` subtree at `docs/design.md:69-77` with live entry
points (regenerate from `ls src/Arch/*.v` — 55 files: `ClockDomain`, `Rtl`,
`ChannelSig`, `Mem`/`MemContents`, `ComputeUnit`/`ComputeUnitProto`/`Core`,
the part Sigs, `Bram`, the `Ctl*`/`Ltl*` layers, …) and delete the
`Correctness.v` line. Minimum acceptable fix if the full rewrite stays with
the follow-on: delete lines 72, 74, 75, 76, 77 outright.

### 3. MINOR — `docs/design.md`: "Open questions" are already answered in code

`docs/design.md:217-225` still poses memory granularity (per-agent cells vs.
packed) and deterministic-vs-fairness scheduling as open questions. The S0
audit (`tasks/proof_notes/106/S0/audit-design.md`, Table 3) verified both are
answered in code: packed (`Agent.v` `pack_pf_main`/`pack_pf_aux`) and
deterministic (`step : t -> t`, e.g. `ComputeUnitProto.v` `cu_step`).

Fix: delete the section, or replace it with a resolved note citing the packed
encoding in `Agent.v` and the deterministic controller step. These are Arch
questions, not INet/λ, so the S5 pruning should have handled them.

### 4. MINOR — `src/Arch/RhsShape.v`: one non-comment change (blank line removed)

The nesting-aware comment strip (see Verification) is byte-identical for 50
of 51 modified `.v` files. The sole exception is `RhsShape.v`: the blank
line between the header `*)` and `Require Import Stdlib.Lists.List.` was
removed (whitespace-normalized stripped code is identical). No statement or
proof is affected, but the plan required comment-only diffs.

Fix: restore the blank line after `*)` in `RhsShape.v` (HEAD line 32).

### 5. MINOR — `src/Arch/Mem.v:107`: ambiguous `[Memory]` reference

"not about the concrete `[Memory]` RTL layout" reads as a reference to the
deleted `LamaGraph.Arch.Memory` module (it was that module in `dev`). The
generic phrasing "no `[Memory]` bundle" in `ActivePairsStorage.v:70` is
acceptable as a concept, not a module path.

Fix: reword `Mem.v:107` to "not about any concrete RTL layout".

### 6. MINOR (deferred, out of diff) — untouched process docs/skills link to deleted files

S5 deleted `docs/explicit-datapath-machine.md`, `refactor-notes/`,
`Channel.v`, `Memory.v`, `Control.v`; untouched docs still link to them:
`docs/principles-project.md:40,112`,
`docs/principles-arch.md:11,156`,
`docs/rocq-cheatsheet.md:169` (the `Memory.v`/`Control.v` record-update
pattern), `.opencode/skills/proving/SKILL.md:124-128`
(`LamaGraph.Arch.Datapath.data_cycles` examples). The plan kept process docs
out of #106's scope, so this is a follow-on, not a blocker for the `.v`
self-containment goal.

Fix: in a follow-on (or in the fix commit if the parent expands scope),
replace the `explicit-datapath-machine.md` links with inline rationale or
drop them, generalize the cheatsheet pattern example, and switch the proving
skill examples to a live constant.

## Verification summary (checklist)

- **Comment-only integrity (mechanical).** Stripped nesting-aware,
  string-aware `(* … *)` from the `dev` and HEAD versions of all 51 modified
  `src/Arch/*.v` files: 50 are byte-identical after stripping; `RhsShape.v`
  is identical after whitespace normalization (finding 4). No added line is a
  `Require`/`Definition`/`Lemma`/`Theorem`/`Parameter`/`Axiom`/`Proof`/`Qed`.
  S4 is deletions-only except `Bram.v` (16 insertions / 11 deletions, all in
  comments; `Bram.v` preserved: 1444 → 1449 lines, 30 top-level declarations
  in both versions, `storage_single_port`/`storage_dual_port`/
  `storage_domain`/`domain_crossing`/`preservation`/`conflict_resolution`
  intact). S5 is deletions-only (`docs/design.md`: 0 insertions, 227
  deletions; 21 md files deleted).
- **Deletions safe.** Deleted in S4: `Channel.v` (1304), `Memory.v` (6166),
  `Control.v` (462), `Datapath.v.disabled` (3369). In HEAD no
  `Require Import` of `Channel`/`Memory`/`Control`/`Datapath` remains
  (excluding `ChannelSig`); in `dev` the only importers were `Control.v` →
  `Memory` and the unbuilt `.disabled` file. `Bram.v` preserved as required.
- **No admits / scope.** Zero `Admitted`/`Admit`/`Abort` added and zero
  present in HEAD `src/`; zero `REFAC-DISABLED`. No changes outside
  `src/Arch/`, `docs/`, `refactor-notes/`, `tasks/` (no `INet`/`Basics`/
  `LambdaCalculus` changes).
- **Grep gate (clean).** Zero `docs/`, `issue #`, `task #`, `(S\d+)` in
  `src/Arch/*.v` comments. (Design-principle codes `A*`/`P*`/`D*` and
  `DECIDE-11` in `Bram.v` are retained principle identifiers, outside the
  gate, as in `dev`.)
- **CTL/CTL\* preserved.** `Ctl.v`, `CtlStar.v`, `CtlTac.v`, `CtlStarTac.v`
  and both SelfTests are comment-only (stripped-identical). Production
  imports of the CTL family occur only inside the CTL family and its
  SelfTests, as in `dev`.
- **Decision transfers spot-checked** (removed `docs/design.md` bullets →
  inline in `.v`): BRAM (a)–(h) in `Bram.v:26-85` and frequency/phase in
  `ClockDomain.v` header; #103 single clocked two-port `Mem.MemorySig`,
  `MemCfg` = only `D` (`Mem.v:141`), `read_cap`/`write_cap` (`Mem.v:252-277`),
  decode separate in `MemContents.v`, one `cu_mem` (`ComputeUnitProto.v:2178`);
  #104 persistent `cycle_bound_step_mono`/`init_cycle_bound`/
  `cycle_bound_reachable_le` in `Allocator.v:377-421`,
  `ActivePairsStorage.v:385-434`, `RhsShape.v:151-174`, seeded init-pinned
  caps in `ActivePairsLoader.v:258-280`, `Reducer.v:435-459`,
  `ReductionResultProcessor.v:504-516`, `parts_reachable`/`global_cycle_bound`
  in `Core.v:243,407`; #92 shared context in `ComputeUnitContext.v:13-27`;
  #65/#66 backed active-pairs storage, second allocator/memory instances,
  processor driving `Mem.MemorySig`, swappable `DecodeSig`. Channel decisions
  are moot (`Channel.v` deleted; `ChannelSig` is the live request/response
  handshake). Two absences are pre-existing, not #106 losses: `PfDecode` /
  `encode_faithful` (zero hits in `dev` too; filed as follow-on F4) and the
  still-monolithic `Core.mem_represents` (flagged in the S0 audit).
- **Remaining `docs/design.md`.** Standing decisions at `docs/design.md:100-215`
  are INet/λ + toolchain only, except the layout tree and open questions
  (findings 2 and 3). No other removed Arch decision bullet remains.
- **Build not run.** This was a read-only diff review; stripped-code identity
  means no statement/proof could have changed, but `dune build` + `rocqchk`
  + `dune build @doc` remain required by the quality gate before merge.

## Result

6 findings: 2 blocking (findings 1–2), 4 minor (findings 3–6). Fix 1, 4, 5
in one comment-only follow-up commit and 2 in the same or a separate
`docs/design.md` commit; defer 6 to a follow-on unless scope is expanded.
