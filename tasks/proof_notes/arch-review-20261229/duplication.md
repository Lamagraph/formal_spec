# Arch tree — PROOF DUPLICATION review (review agent C)

Branch: `dev`, HEAD `086f1de` (working tree had unrelated dirty/untracked files
outside `src/Arch/`; `src/Arch/` itself untouched during this review).
Scope: `src/Arch/*.v` (43,120 lines), proof-heavy focus as briefed.
Lens: DUPLICATION only. READ-ONLY review — no project files edited.

Method: `grep -n` inventories of `Lemma`/`Theorem` names and statement shapes,
~40-line read windows around hits, `rocq_toc` for large files, `rocq_query`
where names differ but types may coincide. Whole files were not read.

Classification: **EXACT** (same statement modulo name/namespace),
**NEAR** (differ by one parameter / instance / phase-specific hypothesis),
**PARALLEL-BY-DESIGN** (per-part functor instantiation, per-phase CU lemma —
one-line justification, not a finding). Only EXACT/NEAR are findings.

Precedent cited: `Util.stay_scheme` factoring (see `src/Arch/Util.v`).

## Findings

### 1. ComputeUnitProto: four `Proto*` channels re-define the same handshake machine — EXACT modulo channel parameter (minor, largest structural duplication)

Occurrences (one per `ProtoGet`/`ProtoAlloc`/`ProtoSave`/`ProtoFree`):
`state`/`phase_of`/`pstep`/`PQ` at 1010–1060, 1283–1333, 1557–1608,
1785–1835; `handshake` + `HPQ_S`/`HPQ_0`/`Hhandshake_*` at
1103–1156, 1375–1424, 1631–1680, 1877–1926; `PQ_step` at
1205, 1480, 1714, 1983.

Evidence: the `pstep` match (CheckReady/Request/Wait/Done, `ready`,
`resp_in`, `Rp.out`) and the `PQ` fixpoint are textually identical
except for the requester/responder/snapshot names; the eight
handshake lemmas have identical statements modulo `p_get/alloc/save/free.R`
and byte-identical proof bodies after whitespace normalisation
(e.g. `Hhandshake_phase`: `intros … [H|H]; subst st; simpl; auto.` ×4).
The `Module … : ChannelWidth` quartet at 128/136/144/152
(`width_pos`, `size_pos`: `unfold …; lia`) is the same pattern at
trivial scale. The `progress`/`correct`/`pcorrect` quartets
(256/330/407/532, 297/364/487/614, 1061/1352/1609/1855) are NEAR:
same skeleton, but the underlying part lemmas genuinely differ, so
they are not counted beyond this finding.

Root cause: `ChannelHandshake` (`ChannelSig.v:620–674`) already
declares all eight lemmas as `Parameter`s, but no generic functor
proves them from a shared `pstep`/`PQ` definition — each `Proto*`
re-defines the machine and re-proves the laws.

Proposed factoring: one `MakeHandshake` functor in `ChannelSig.v`
parameterised by `(p, Req, Resp)` defining `state`/`phase_of`/`pstep`/
`PQ`/`handshake` and proving the eight laws once; each `Proto*`
instantiates it and keeps only its channel-specific `pcorrect`/
`pprogress`. Estimated savings: ~110 lines (4×~45 lines of definitions
+ 4×~25 lines of handshake lemmas → ~70-line generic + 4×~10-line
instantiations). Higher risk than the other findings (consumers use
`Proto*.PQ`/`pstep` unqualified in several places); do behind a build.

### 2. `cycle_bound_reachable_le`: same 9-line induction proved 3 times — NEAR (minor)

Occurrences:

- `src/Arch/Allocator.v:419` (10-line proof: `induction Hr; … apply cycle_bound_step_mono / IHHr`)
- `src/Arch/ActivePairsStorage.v:428` (5-line proof: `Nat.le_trans … (cycle_bound_step_mono …) (IH …)`)
- `src/Arch/RhsShape.v:170` (4-line proof: same `Nat.le_trans` shape, single input)

Common core: induction on the `reachable` derivation; base case
`cycle_bound_init`, step case `Nat.le_trans` through
`cycle_bound_step_mono`. The only differences are the input arity
(2 ports vs 1 port) and the RhsShape cap being stated only for `None`.

Correction to the brief's framing: `cycle_bound_step_mono` and
`init_cycle_bound`/`cycle_bound_init` are **not** proved per part —
they are `Parameter`s of each signature (e.g. `Allocator.v:386,395,400`;
`ActivePairsStorage.v:390,399,406`; `RhsShape.v:156,161,162`), i.e.
intentional interface surface, not duplication. Only
`cycle_bound_reachable_le` is re-proved. `Mem.v`, `ActivePairsLoader.v`,
`ReductionResultProcessor.v` and `Reducer.v` declare the same
`Parameter` trio but do **not** prove a `reachable_le` (seeded-init
caps instead) — no finding there.

Proposed factoring: a generic `reachable_le` in `Util.v` over an
abstract `reachable` predicate + `step_mono`/`init` hypotheses (the
induction needs the reachable inductive, so a `Module Type`-style
abstraction or explicit `Inductive` parameter is required — a plain
lemma over a `step` function does not suffice). Estimated savings:
~8–10 lines net (3 × ~7 proof lines → 1 generic ~12-line proof +
3 × ~2-line applications); small, hence minor. Worth doing only as
part of a signature-unification pass.

### 3. `prepare_proto_stay` / `apply_proto_stay`: byte-identical 17-line induction — EXACT modulo phase (minor)

Occurrences:

- `src/Arch/CUPrepare.v:62` — `CtlPrepare`, `Inf.step_prepare_eval`,
  `ctl_prepare_done`
- `src/Arch/CUHelpers.v:979` — `CtlApply`, local `step_apply_eval`
  (defined `CUHelpers.v:958`), `ctl_apply_done`

Evidence: statements differ only in `CtlPrepare`↔`CtlApply`; proof
bodies are identical line-for-line apart from those three identifiers
(`induction k … assert (Hproto_k …) … rewrite (iter_step …) …
rewrite (…step_*_eval …) … destruct (…ctl_*_done …) eqn:Ed …`).
This is the CU-layer analogue of the already-factored
`Util.stay_scheme` (see § Parallel-by-design) — these two predate /
bypass it because they need a `step_*_eval` rewrite, not the
`stay_scheme` drive equations.

Proposed factoring: one generic lemma in `CUHelpers.v` (which already
holds `apply_proto_stay` and `step_apply_eval`) parameterised by the
phase, its `done` predicate and its `step_*_eval` lemma; `CUPrepare.v:62`
becomes a 1-line application. Estimated savings: ~15 lines.

### 4. `ChannelSig`: the `ChannelSig` type and `MakeChannelSig` are verbatim copies — EXACT (minor)

Occurrences: `Module Type ChannelSig` `ChannelSig.v:332–409` vs
`Module MakeChannelSig` `ChannelSig.v:422–500` — same four
`Definition`s (`sig_state`, `is_done_at`, `is_handshake_at`,
`cycle_bound`) and same four lemmas (`cycle_bound_gt_resp` 368/459,
`sig_state_0` 377/468, `sig_state_step` 382/473, `progress_sig`
397/488) with identical proofs. Same pattern one layer down:
`ChannelResponder`'s `sig_state_iter`/`progress_sig`
(157, 167) vs `ResponderSigState` (222, 232) — the latter is
explicitly documented as "the **single** generic home" (200–211) and
is `Include`d by all four responders (`ComputeUnitProto.v:278, 363,
431, 554`), yet the type still carries its own proved copy.

Contrast: part signatures (`Allocator.v`, `Mem.v`, …) prove derived
lemmas inside the `Module Type` and have **no** `Make*` functor, so
that pattern is single-sourced there; `ChannelSig` is unique in
having both a proved type and a functor, with `MakeChannelSig` the
sole implementor (4 instantiations, `ComputeUnitProto.v:1247, 1522,
1750, 2025`). Whether Rocq retains `Module Type` proofs for
implementors was not settled by this review — verify before deleting.

Proposed factoring: either (a) delete the `MakeChannelSig` copies
if type-level proofs are inherited, or (b) `Parameter`-ify the
`ChannelSig` type's four lemmas (the `CoreSig` pattern, `Core.v:1087+`)
and keep the single proofs in `MakeChannelSig`. Estimated savings:
~35–45 lines. Keep `ChannelResponder`'s copy only if (b) shows type
proofs are load-bearing for responders.

### 5. `progress_*_sig`: 13 `LeadsTo` foldings with the same 4-line proof — EXACT modulo names (info)

Occurrences: `Allocator.v:521, 537`; `ActivePairsStorage.v:485, 501`;
`Mem.v:385, 399`; `RhsShape.v:212`; `Reducer.v:512`;
`ReductionResultProcessor.v:570`; `ActivePairsLoader.v:605`
(`progress_joint_sig`); `ChannelSig.v:167, 232` (plus the 397/488
pair in finding 4).

Evidence: every proof is `intros …; ltl_leadsto; destruct Hphi as
[Hk0 _]; subst k; destruct (<progress law>) as [n [Hn Hout]];
exists n; split; [lia|]; rewrite sig_state_iter; exact Hout.`
(5 lines; the joint variants add `simpl in Hn, Hout`).
`sig_state_iter` itself is likewise a 1-line `unfold …; apply
sig_iter` in every part signature — that one is a per-signature law
and is not a finding, but it is what makes the `progress_*_sig`
proofs uniform.

Proposed factoring: one generic lemma in `LtlTac.v`
(`leads_to_of_progress`: given a `sig_state_iter`-style equation and
an `exists n, n <= bound /\ P (iter step n s)` law, produce the
`LeadsTo` form), applied at each site; or a `ltl_progress` Ltac next
to `ltl_leadsto` (`LtlTac.v:293`) that runs the same destruct/exists
skeleton. Estimated savings: ~25 lines (13 × ~4-line proofs → 1
generic ~12-line lemma + 13 × ~2-line applications). Info severity:
the proofs are already short and each lives in its own signature
context; do only with an `LtlTac` cleanup pass.

### 6. `cu_drive`/`cu_step` boilerplate: three `cu_step_*` trios, five `hrel_*`, ten `step_*_eval` — NEAR (minor)

Occurrences (`Core.v`): `cu_step_stor`/`cu_step_alloc`/`cu_step_rhs`
(1357, 1369, 1381 — byte-identical `unfold …; destruct … eqn:Hph;
repeat (match goal … destruct c …); simpl; reflexivity`, differing
only in projection); `cu_step_load_stay`/`cu_step_red_stay`/
`cu_step_proc_stay` (1410, 1437, 1464 — same, plus `destruct
(ctl_*_done …) eqn:Hd; try discriminate Hdone`); `cu_step_load_seed`/
`cu_step_red_seed`/`cu_step_proc_seed` (1426, 1453, 1480 — same
`intro …; unfold …; rewrite Hph; rewrite Hdone; cbn; reflexivity`);
`hrel_stor`/`hrel_alloc`/`hrel_red` (1498, 1516, 1560 — same final
`destruct … eqn:Hph; destruct … eqn:Hpr; simpl; unfold …; rewrite
Hph, Hpr; …` block, `hrel_load_prepare`/`hrel_proc_apply` at
1540, 1582 are pair/stay variants). `step_*_eval`: real proofs in
`Core.v` (1767, 1793, 1818, 1843, 1870) and `InfraBridge.v` (180,
786, 811, 836 — `step_idle/prepare/reduce/apply_eval`) and
`CUHelpers.v:959` (`step_apply_eval`), all the same 8-line
`intro Hph; unfold step, …; unfold Ctrl.cu_step; cbv zeta; rewrite
Hph; cbn; reflexivity`. Template-identical phase lemmas in
`InfraBridge.v`: `free1/free2_next_phase` (5721, 5745) and
`free1/free2_stay_phase` (5733, 5757). Intra-lemma duplicate:
`InfraStepPres.v:779–785` and `788–794` (`step_preserves_rhs_in_get`)
prove the same `Hrs` assert twice, once per `ctl_get_done` branch.

Proposed factoring: Ltac, not lemmas — a `cu_step_eval` / `cu_step_carry`
Ltac in `Tactics.v` (the projections/phase/done predicates differ,
so no single lemma statement covers the trios). Estimated savings:
~25–30 lines of proof bodies. Severity minor: the tactics are short
and the statements (the real content) are distinct.

### 7. `InfraStepPres`: `alloc1`/`alloc2` preservation pairs are exact duplicates — EXACT (minor, largest single saving)

Occurrences: `step_preserves_red_proc_stor_in_alloc1` 404 (51 lines)
vs `step_preserves_red_proc_stor_in_alloc2` 263 (59 lines), and
`…_alloc1_stay` 456 (72 lines) vs `…_alloc2_stay` 323 (80 lines) —
statements identical modulo the `alloc1`/`alloc2` name (both:
`Ctrl.cu_ctl s = CtlAlloc -> Ctrl.cu_proc (step s) = … /\ Ctrl.cu_stor
(step s) = …`, stay versions adding the `ctl_alloc_done = false`
hypothesis and the `cu_red` conjunct). Proof bodies are the same
`cu_drive_preserves_ctl` + per-proto `destruct … eqn:Hpr` + `cbn`
development, differing only in the `PLAlloc` let-pair handling
(`set`/`change`/`destruct Hpair` vs direct `cbn`).

Consumers: `CUAlloc.v:1096, 1129` use the `alloc2` pair,
`CUAlloc.v:1229, 1262` use the `alloc1` pair — the distinction is
in the callers' (first vs second agent) context, not in the lemma.

Proposed factoring: keep one pair (whichever proof shape generalises
— both compile against the identical statement), retarget the four
`CUAlloc.v` call sites, delete the other pair. Estimated savings:
~120 lines. This is the largest safe deletion in the tree.

### 8. `cu_drive_preserves_ctl` / `step_ctl` re-proofs forced by functor layering — NEAR (minor)

Occurrences: `cu_drive_preserves_ctl` in `InfraStepPres.v:149` and
byte-identical copies `…_IB` 564 / `…_IG` 577 (modulo `IB.`/`IG.`
prefix; `IB.t`/`IG.t` are aliases for the same `Core.t`); `step_ctl`
in `InfraCore.v:111` (31 lines) vs `InfraStayProg.v:163` (31 lines,
byte-identical modulo `IB.`). The headers admit the cause:
sub-functors receive only the `Core.CoreSig` parameter and do not
import `InfraCore` (only `Infra.v:64` does), so they cannot call the
originals. The `InfraStepPres.v:37–40` header says the same for the
`_IB`/`_IG` copies.

Proposed factoring: promote both lemmas to `Parameter`s in
`CoreSig` (`Core.v:1065+`, the `rep_inv_wf`/`wiring_*` precedent at
1094–1116) and prove them once in `MakeCore`/`InfraCore`; the
`InfraStayProg` and `InfraStepPres` copies become 1-line
`exact (Core.step_ctl s)` / `exact (Core.cu_drive_preserves_ctl s)`.
Estimated savings: ~40 lines. Without the `CoreSig` promotion the
re-proofs are layering-forced, not sloppiness — do not delete them
in isolation.

### 9. `CUHelpers.step_apply_eval` re-proves what `Infra.v` already re-exports for its siblings — NEAR (minor)

Occurrences: `InfraBridge.v:836` (`step_apply_eval`, real 8-line
proof) vs `CUHelpers.v:959` (`Inf.step_apply_eval`, same statement
modulo `Inf.` prefix, same proof). `Infra.v` re-exports
`step_prepare_eval` (531) and `step_reduce_eval` (544) as
`exact (IB.…)` but has **no** `step_apply_eval` re-export, so
`CUHelpers` (which takes `Inf : InfraSig`) re-proved it instead of
calling it.

Proposed factoring: add the missing `Infra.v` re-export (pattern of
531/544) and delete `CUHelpers.v:959–977`. Estimated savings:
~17 lines. Same class as finding 8, but fixable without a `CoreSig`
change.

### 10. `CUFree1`/`CUFree2` are whole-file twins; `wc_reestablish` defined 12 times, unused in 6 — NEAR / dead code (info)

Occurrences: `CUFree1.v` (90 lines) vs `CUFree2.v` (90 lines):
after normalising `Free1↔Free2`, `free1↔free2`, `CtlFree1↔CtlFree2`
the files differ only in two blank lines, the tail comment, and the
`well_configured` destruct pattern depth. Their single lemmas
(`unit_progress_CtlFree1` 62 / `unit_progress_CtlFree2` 64) differ
only in `H.free1_suffix`/`free1_tight_le_global` vs
`H.free2_suffix`/`free2_tight_le_global` (`CUHelpers.v:837, 851,
871, 1171`). `wc_reestablish` (4-line `Tactic Notation`) is defined
in 12 files: `CUAlloc.v:59, CUApply.v:55, CUFree1.v:55, CUFree2.v:57,
CUGet.v:58, CUGlobal.v:116, CUHelpers.v:55, CUIdle.v:57,
CUPrepare.v:56, CUReduce.v:55, CUSave.v:56, MakeComputeUnit.v:220`
(11 identical, `MakeComputeUnit` adds one `unfold`) — but it is
*used* in only 6 (`CUApply, CUGet, CUGlobal, CUIdle, CUReduce,
MakeComputeUnit`); the other 6 definitions are dead.

Proposed factoring: (a) delete the 6 dead `wc_reestablish`
definitions (~24 lines); the live ones are scoping-forced (the
tactic binds the functor parameter `Inf`) — consolidating them into
`CUHelpers` as `H.wc_reestablish` needs a build test and is not
counted. (b) A generic `unit_progress_free_suffix` in `CUHelpers.v`
taking the suffix/tight lemmas as arguments would collapse the two
90-line files to two ~10-line instantiations (~70 lines saved),
but only if the differing `well_configured` destruct depth is
parameterised — the two `Hwc'` patterns differ by one nesting level,
so this is a refactor, not a deletion. Estimated savings: ~24 lines
safe, ~70 lines with the refactor.

## Parallel-by-design (not findings)

- `Infra.v` re-export shim: 57 of 61 lemmas are 1–3-line
  `exact (IA./IC./IG./IF./IB./ISP./IP./IE./IPS.<same name> …)`
  wrappers over the `MakeInfra*` sub-functors instantiated at
  `Infra.v:98–137` (e.g. `step_ctl` 207→`IC.step_ctl`, `get_progress`
  239→`IG.get_progress`). Statements duplicate the source by design
  (flat API surface for `MakeComputeUnit`); no proof is duplicated.
  Same pattern, smaller scale: `InfraBridge.v:158` (`rep_inv_wf` →
  `Core.rep_inv_wf`), `InfraGet.v:238` / `InfraBridge.v:170`
  (`get_traj_S` → `GetJoint.Htraj_S` / `reflexivity`), and the
  `step_*_eval` wrappers in `InfraSave.v:127,147,167,188`,
  `InfraGet.v:154`, `InfraBridge.v:202,220,254,739,760` → `Core.*`.
- `Util.stay_scheme` (`Util.v:558`) already factors the phase-stay
  family: 6 instantiations (`InfraGet.v:339`, `InfraProgress.v:1045,1111`,
  `InfraStayProg.v:808,1003,1226`). Remaining `*_stay` lemmas
  are not duplicates of it: `InfraBridge.v` `idle_stay`/`get_stay`/
  `prepare_stay`/`reduce_stay`/`alloc_stay`/`apply_stay`/`free_stay`
  (860–5398, 9–108 lines each) rebuild the phase-specific
  `rep_inv_phase` witness (different existentials per phase);
  `free1_stay`/`free2_stay` (5344, 5349) are 1-line aliases of
  `free_stay`. The `InfraStayProg`/`InfraProgress` `*_stay_when_*`
  lemmas are `stay_scheme` applications with phase-specific drive
  equations; `alloc2_stay_when_waiting2` (1238) is a 1-line alias of
  `alloc1_stay_when_waiting1`.
- Already single-sourced generic schemes (checked, no finding):
  `Core.wiring_generic`/`wiring_generic_bounded` (1612, 1639) and
  `joint_wiring_generic` (1900, 5 instantiations); `Util.traj_snd_mono`
  (714, used at `InfraAlloc.v:682`, `InfraFree.v:880`, `CUAlloc.v:1296`);
  `ChannelSig.JointTrajBridge` (571) with per-channel
  `Htraj_S`/`Htraj_0`/`HPQ_S`/`HPQ_0` being 1-line `reflexivity`
  signature obligations (`InfraGet.v:126,143`, `InfraFree.v:125,142`,
  `InfraAlloc.v:280,297`); `ChannelHandshake` Parameters (620–674).
- Per-channel analogues with genuinely different auxiliary state:
  `InfraAlloc.pa_phase_checkready_after_done` (659) /
  `pa_aux_advances_impl_done` (943) vs the `pf_*` analogues in
  `InfraProgress.v:173, 196, 233` — `Allocating` vs `FreePending`
  aux types and different progress predicates; a shared home would
  need an abstracted requester-step/consume interface, not a copy.
- Per-phase dispatch layers: `MakeComputeUnit.unit_progress` (588)
  vs `ComputeUnitImpl.unit_progress` (113) — different hypotheses
  (`rep_inv` vs explicit `rhs_map_total`/`prepare` premises) and
  different per-phase lemma sets; `CUGlobal`'s nine `at_*` links are
  phase-specific `well_configured` carriers. The `unit_progress_Ctl*`
  lemmas themselves share only the `H.first_idle_completed` tail,
  already factored in `CUHelpers`.
- Import headers: ~25 files repeat the same ~30-line `Require Import`
  preamble. Mechanical (each file's functor needs the full part-sig
  set) and out of proof-duplication scope; a shared prelude module
  would be a style change, not a proof factoring.
- `sig_state_iter` / `progress_sig` in the part signatures
  (`Allocator.v:511`, `ActivePairsStorage.v:475`, `Mem.v:375`,
  `Reducer.v:489`, `RhsShape.v:201`, `ActivePairsLoader.v:348`,
  `ReductionResultProcessor.v:561`): each is a 1-line
  `unfold sig_state. apply sig_iter.` over that part's own `sig_state`
  definition — a per-signature law, not a shared proof. (See finding
  5 for the ChannelSig copies, which *are* internal duplicates.)

## Coverage table

| Area | Files / lines inspected | Method | Result |
|---|---|---|---|
| CU phase modules | `CUAlloc.v` (1930), `CUGet.v`, `CUIdle.v`, `CUPrepare.v`, `CUReduce.v`, `CUApply.v`, `CUFree1.v`, `CUFree2.v`, `CUSave.v` | Name inventory (841 lemmas tree-wide), 4-line tactic-gram scan, targeted reads | Findings 3, 10; phase lemmas otherwise phase-specific |
| CU helpers / global | `CUHelpers.v` (1288), `CUGlobal.v` (1231) | Name inventory, `rocq_toc` spot checks, reads | Findings 3, 9, 10; `at_*` links not duplicated |
| Infra functors | `Infra.v` (896), `InfraCore.v`, `InfraGet.v`, `InfraFree.v`, `InfraAlloc.v`, `InfraSave.v`, `InfraStayProg.v` (1333), `InfraProgress.v` (2201), `InfraEntry.v`, `InfraStepPres.v` (798) | Name inventory, proof-body exact-match scan, reads | Findings 7, 8, 10; `Infra.v` = re-export shim (parallel-by-design) |
| `InfraBridge.v` (6540) | Outline only (`rocq_toc`), ~40-line windows at every duplicate-name hit | `rocq_toc` + grep windows (no whole-file read) | Findings 1 (via `CUHelpers`), 6, 9; `*_stay`/`free*_stay` aliases checked |
| Core / proto | `Core.v` (2376), `ComputeUnitProto.v` (2896), `ComputeUnit.v`, `ComputeUnitImpl.v`, `MakeComputeUnit.v` (686) | `rocq_toc`, name inventory, reads | Findings 1, 6; dispatch layers parallel-by-design |
| Part signatures | `Allocator.v` (917), `ActivePairsStorage.v` (760), `ActivePairsLoader.v` (641), `Reducer.v` (567), `ReductionResultProcessor.v` (709), `RhsShape.v` (247), `Mem.v` (613) | Name inventory, reads of `cycle_bound`/`sig_state`/`progress_*_sig` blocks | Findings 2, 5; `cycle_bound_*` `Parameter`s are interface, not duplication |
| Channel / protocol | `ChannelSig.v` (848), `Protocol.v` (503), `LtlTac.v`, `Util.v`, `Tactics.v` | Reads of `ChannelSig` 133–500, `Protocol` structure | Findings 4, 5; `ResponderSigState`/`JointTrajBridge` already factored |
| Remaining | `Bram.v`, `Agent.v`, `ClockDomain.v`, `Ctl*.v`, `Ltl.v`, `Rtl.v`, `MemContents.v`, `ComputeUnitContext.v`, `AgentSizeSig.v` | Name inventory + duplicate-name scan (no proof-body hits) | No findings; self-test files (`*SelfTest.v`) have parallel `t_auto_*` smoke tests by design |

Totals: **10 findings — 0 blocking, 8 minor, 2 info.** Estimated
savings ≈ **430 lines** safe (≈1% of the 43,120-line tree), plus
~46 more if the `CUFree1`/`CUFree2` refactor in finding 10 is done.
Largest items: finding 7 (~120 lines), finding 1 (~110 lines),
finding 8 (~40 lines), finding 4 (~40 lines). No proof in scope was
found to be duplicated *and* divergent in statement — every exact
duplicate compiles identically, so all findings are maintenance
risk, not correctness risk.
