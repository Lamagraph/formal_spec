# Arch/* review — synthesis (2026-12-29)

Branch `dev`, HEAD `086f1de`. Four read-only agents: design, comments,
duplication, simplification. Per-agent logs in this directory.
No project files were modified by the review.

## Verdict

**No correctness or structural breakage.** Import DAG is acyclic with no
INet→Arch edges; pinned laws (`ComputeUnitSig`, `Core` `rep_inv`/
`well_configured`/`global_cycle_bound`) are single-sourced; CTL/CTL* are
frozen (no production imports); the one-clocked-`MemorySig` / latency-as-
instance-`Parameter` model is clean; `dune build @doc` is warning-clean.
All findings are maintenance debt, mostly already recorded in headers.
Every exact duplicate found compiles identically — no divergent copies.

Raw counts: design 0 blocking / 7 minor / 7 info; comments 1 blocking /
8 minor / 4 info; duplication 0 / 8 / 2 (~430 lines safe savings);
simplification 9 info (5 replacements + 1 rejection verified live).

## Deduped findings, grouped by disposition

### A. Cheap hygiene — one comment/import-only commit (~1 hour)

1. **`CU*` headers missing** (design #9 = comments #6, *blocking*): 10
   per-phase files start directly with `Require Import`; `CUSave.v` has
   zero comments anywhere. Add 5–10-line headers (phase, entry/exit,
   `unit_progress_Ctl*` discharged, `Inf`/`CUHelpers` reuse), mirroring
   `Infra*.v`.
2. **Provenance leftovers with letter suffixes** (comments #7): `S29b/c`,
   `S29a`, `S5d`, `S5a` in `Infra.v:19,432`, `Core.v:1187`,
   `MakeComputeUnit.v:252,490`, `InfraGet.v:98`, `InfraEntry.v:141`,
   `InfraStayProg.v:195`; undefined shorthands `H2`–`H11`, `G1/G3/G5`,
   `R1`, `DECIDE-L5`, `DECIDE-11`. Drop IDs, keep the factual sentence.
3. **Stale counts** (comments #8): `Infra.v:14,205` credits `MakeInfraCore`
   with "C8 iteration helpers" — they live in `Util`; `InfraCore.v:263`
   banner is empty. `MakeComputeUnit.v:27,33` "nine lemmas" vs 12 aliases
   (`:172-201`); `:490` "10th per-phase lemma" (there are nine phases).
4. **Layering paragraphs understate imports** (comments #9): `Mem.v:100`,
   `Allocator.v:72` omit `Rtl`/`Ltl`/`LtlTac`; `Core.v:18` omits
   `INet.*`/`Rtl`/`Ltl`; `Protocol.v:49` while importing only `Util`.
5. **Dead imports** (comments #10, design #2/#8): `InfraStayProg.v:88`
   imports `InfraGet` but never uses it; `CUGlobal.v` uses
   `ChannelSig.CheckReady` (`:646,910,914,950`) without importing
   `ChannelSig` (compiles via transitive loading).
6. **Misc comment fixes**: `Infra.v:35` misdescribes the re-export form
   (`Lemma … Proof. exact (I*. …). Qed.`, not `Definition :=`);
   `ComputeUnitProto.v:43` bare unused `Require LamaGraph.Arch.Ltl.`;
   `LtlTac.v:45,62` D4 and D9 both titled "Cascade order" (renumber/
   retitle + note global numbering gaps); `Tactics*` 2-space header style
   outlier; `ActivePairsLoader.v` header lacks a `Layering` paragraph;
   "Coq" → "Rocq" in `LtlTacSelfTest.v:14`, `CtlTacSelfTest.v:23`,
   `Tactics.v:175,177`.

### B. Design decisions to make (judgement, not mechanical)

7. **Dead protocol layer** (design #7): `Protocol.MakeProtocol` never
   instantiated; `ChannelResponder` duplicates `ResponderSig` (minus
   `resp_valid`/`correct`); `Protocol.phase` is constructor-identical to
   `ChannelSig.ChannelPhase` (claimed "the single phase type"). Decide:
   delete `MakeProtocol`/`ResponderSig`/`phase` (keep `RequesterSig`), or
   record `MakeProtocol` as a reference construction. Do not leave both
   responder Sigs looking live.
8. **`ComputeUnitImpl` orphan** (design #1): nothing imports it; its
   header's "instantiating is the acceptance test" overstates — only the
   `ComputeUnitSig` declaration type-checks. Clarify header or add a
   self-test instantiation.
9. **Decision-code canonical home** (comments #2): `A1`–`A13` defined
   only in `docs/principles-arch.md`; `A1` has two different glosses
   (combinational purity in `Rtl.v:19-39` vs Mealy shape elsewhere);
   `P10`, `F`, `D-list` are gloss-only. Add a short "Decision codes" note
   in `Rtl.v` (A*) / first use (P10, F) so rocqdoc is self-contained.

### C. Proof factoring — safe deletions, ~430 lines

10. `InfraStepPres` alloc1/alloc2 preservation pairs are exact
    duplicates — keep one, retarget 4 `CUAlloc.v` call sites (~120).
11. `ComputeUnitProto` four `Proto*` channels re-define the same
    handshake machine (`pstep`/`PQ`/8 laws) — one `MakeHandshake`
    functor in `ChannelSig.v` (~110; higher risk, consumers use
    `Proto*.PQ` unqualified).
12. `cu_drive_preserves_ctl` / `step_ctl` re-proved (`_IB`/`_IG` copies,
    `InfraStayProg`) because sub-functors only get `CoreSig` — promote
    both to `CoreSig` `Parameter`s (~40).
13. `ChannelSig` `Module Type` and `MakeChannelSig` are verbatim copies
    (~35–45; verify whether type-level proofs are inherited first, else
    `Parameter`-ify the type).
14. `CUHelpers.step_apply_eval` re-proves `InfraBridge.v:836` — add the
    missing `Infra.v` re-export (pattern of `:531/544`) (~17).
15. `prepare_proto_stay`/`apply_proto_stay` byte-identical 17-line
    inductions — one generic lemma in `CUHelpers.v` (~15).
16. `cycle_bound_reachable_le` proved 3× (Allocator/ActivePairsStorage/
    RhsShape) — generic `Util` lemma (~8–10; note: the `cycle_bound_*`
    trio itself is `Parameter` interface, not duplication).
17. `progress_*_sig`: 13 `LeadsTo` foldings with the same 4-line proof —
    generic `LtlTac` lemma / `ltl_progress` Ltac (~25).
18. `Core` `cu_step_*`/`hrel_*` trios + `step_*_eval` — Ltac
    (`cu_step_eval`/`cu_step_carry`) in `Tactics.v`, not lemmas (~25–30).
19. Delete 6 dead `wc_reestablish` definitions (12 defined, 6 used);
    live copies are scoping-forced (~24).

### D. Verified golf — ready to apply (tested via rocq-mcp)

20. `CUGlobal.v:194-217` `link_idle_get`: 4-line + 15-line manual
    destruct chains → 2 nested destructs (verified; `CUIdle.v:515` same
    pattern, unverified).
21. `ComputeUnitProto.v:436-469` / `:560-593` `corr_get_res` /
    `corr_save_res`: drop `set`/`change` ceremony, one `all:` sentence
    closes both branches (~15 lines each; verified).
22. `InfraAlloc.v:344-368` `pa_progress_mono`: targeted
    `cbn [Ctrl.PA.pstep …]` + `destruct sizes` replaces
    `cbn; repeat (rewrite let_pair_eq); cbn` (verified on 3 branches;
    403 `let_pair_eq` occurrences tree-wide).
23. `InfraProgress.v:1165-1181` `free1_progress` `H0` assert: 17 lines →
    `assert (H0 : P 0 = false) by (unfold P; cbn; reflexivity)` (verified).
24. `InfraAlloc.v:1213-1233` `traj_alloc_shape`: unify the two bridge
    asserts into one `forall m` assert (~6 lines; verified).
25. **Verified rejection**: do not try `repeat split` on
    `InfraBridge.v:2674-2684` `alloc_traj_grants_inv` base case — the
    sequential `split` form is load-bearing (tested, fails).

### E. Needs a dedicated pass (unverified, largest savings)

26. `alloc1_endpoint_alloc_state` (`InfraBridge.v:272-479`, 190 lines)
    appears to be the `i:=0, bases_rev:=nil` instance of
    `alloc_suffix_endpoint_alloc_state` (`:489-693`, 187 lines) — 24 diff
    lines over 190. Corollary proof ~10 lines (~180 saved). Instance
    shape diff-verified; the application itself was **not** run.
27. `CUFree1`/`CUFree2` are whole-file twins (90 lines each, differ by
    one `well_configured` destruct nesting level) — generic
    `unit_progress_free_suffix` in `CUHelpers.v` (~70 saved; refactor,
    not deletion).
28. `wc_reestablish` consolidation into `Tactics.v` is layering-blocked
    (`Tactics` cannot name `Inf.Core.well_configured`) — needs a
    parameterised `constr` version, verified in-context first.

### F. Recorded debts / verified no-action

- No concrete instance of any part Sig; `Bram` orphan standalone model
  (design #10 = follow-on F1/#108). Terminal `cu_status` constructors
  never produced (design #11 = F2/#109).
- `ReducerSig.step` seeded-state exception (design #4) and pure+machine
  hybrid in `AllocatorSig`/`ActivePairsStorageSig` (design #5) are
  intentional and documented.
- `Infra.v` 57/61 re-export wrappers, `stay_scheme`/`wiring_generic`/
  `JointTrajBridge` factoring, `sig_state_iter` per-signature laws —
  already single-sourced (duplication report, parallel-by-design).
- `Core.v` (max proof 43 lines), `ComputeUnitProto.v` (31),
  `MakeComputeUnit.v` (32) are not length outliers despite file size;
  the 500+-line proofs are case-analysis structures, not single-tactic
  collapses. `auto`/`eauto`/`intuition` essentially unused tree-wide.

## Suggested disposition

- **Task 1 (comment/import hygiene, A)** — comment-only, one commit.
- **Task 2 (verified golf, D)** — 5 proof-body edits, each re-verified
  with `dune build` after applying (proofs already tested interactively).
- **Task 3 (proof factoring, C)** — one subtask per cluster, largest
  first; #12/#13 need a `CoreSig`/`ChannelSig` semantics check first.
- **Task 4 (dedicated passes, E)** — start with #26 (largest saving,
  likely a half-day); #27/#28 only if the factoring task leaves budget.
- **Decisions B7–B9** — settle before Task 1 touches `Protocol.v`
  headers; B7 deletion, if chosen, folds into Task 3.
