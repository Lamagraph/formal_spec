# Code review — issue #117 (feature/117-comment-hygiene, HEAD 86a821c, base dev 086f1de)

Read-only review of `git diff dev...HEAD` (S0 archive, S1 CU* headers,
S2 provenance/counts/Layering/imports, S3 misc/decision codes) against the
`code-review` checklist, focused on the areas named for this task.

## Verification summary (all passing)

- **Comment-only integrity.** A nesting-aware, string-aware `(* … *)`
  stripper was run on the `dev` and HEAD versions of every touched `.v`
  file (40 files), then compared after dropping blank lines. 37 files are
  identical after stripping. The only three code differences are exactly
  the permitted ones:
  - `src/Arch/CUGlobal.v`: `Require Import ChannelSig.` added.
  - `src/Arch/InfraStayProg.v`: `Require Import InfraGet.` removed.
  - `src/Arch/ComputeUnitProto.v`: bare `Require LamaGraph.Arch.Ltl.` removed.
  `src/Arch/Tactics.v` and `src/Arch/TacticsSelfTest.v` header
  re-indentation is comment-only under the same check. The `InfraCore.v`
  change is removal of an empty banner comment above `End MakeInfraCore`
  (whitespace-only after stripping).
- **No statement/proof changes; no `Admitted`/`Admit`/`Abort` added.**
  Follows from the strip check above (code tokens identical apart from the
  three imports); a grep of added diff lines finds no such tactic in any
  `.v` file (the only hit is the word `Admitted` quoted in the archived
  review log, `tasks/proof_notes/arch-review-20261229/comments.md`).
- **CU* headers (S1).** All ten functors exist with the named
  `Make<Phase>` names (`MakeAlloc`, `MakeApply`, `MakeFree1`,
  `MakeFree2`, `MakeGet`, `MakeHelpers`, `MakeIdle`, `MakePrepare`,
  `MakeReduce`, `MakeSave`), every named `unit_progress_Ctl*` /
  `*_suffix` / `*_tight` / helper lemma exists, and the entry/exit
  conditions match the main lemma in each file (e.g. `CUGet`'s
  `n + 1 <= global_cycle_bound`, `CUAlloc`/`CUPrepare`'s main lemma at
  `global_cycle_bound`). Reuse aliases check out: `CUAlloc` uses
  `R.reduce_suffix_tight`, `CUGet` uses `Inf.get_progress` and
  `P.unit_progress_CtlPrepare_tight`, `CUIdle` uses `G.unit_progress_CtlGet`,
  `CUSave` uses `Inf.save_progress` + `H.first_idle_completed`, etc.
- **Decision codes.** `Rtl.v:41-63` defines A1–A8 consistently with
  `docs/principles-arch.md` and with the code (`unfold` at `Rtl.v:165`,
  `fsm_at`/`mealy_at`/`moore_at`, `Actor`/`sig_gated`). The Mealy-shape
  glosses in `Mem.v`, `Allocator.v`, and `ActivePairsStorage.v` now cite
  A1 "as defined in `Rtl`". P10's full gloss is retained once in
  `Reducer.v:78-83`, with bare `(P10)` at the other `Reducer.v` sites; the
  `F` joint-port heading/gloss now appears in both `Allocator.v:52` and
  `ActivePairsStorage.v:113`, each with its own pinned order
  (alloc-then-free / get-then-save). The `*Tac` headers correctly note
  that D1/D5/D8 gaps are global numbering, and `LtlTac`'s D4 was retitled
  (only D9 remains titled "Cascade order").
- **No lost content on provenance removals.** Every dropped ID
  (`S29a`/`S29b`/`S29c`, `S5a`, `S5d`, `H2`–`H11`, `G1`/`G3`/`G5`,
  `R1`, `DECIDE-L5`, `DECIDE-11`, `G5 fix`) keeps the factual sentence;
  no `S29*`/`S5*` provenance remains in `src/Arch/*.v`.
- **Stale counts.** `MakeComputeUnit.v:27,33` "nine phases (12 lemmas
  incl. tight/suffix variants)" is correct: 9 phases listed, 12
  `unit_progress_Ctl*` definitions at `MakeComputeUnit.v:174-203`
  (including `*_tight` ×2 and `*_suffix` ×1). `Infra.v` no longer credits
  `MakeInfraCore` with C8 iteration helpers; `iter_S`/`iter_comm`/
  `iter_add` live in `Util.v:478,486,494`, as `InfraCore.v:24-25` says.
- **Import edits are safe.** `InfraStayProg.v` has no `InfraGet`,
  `MakeInfraGet`, or `IG.` reference in either `dev` or HEAD outside the
  removed import/header claim. `ComputeUnitProto.v` has no `Ltl`/`Ltl.`
  reference in either version outside the removed bare `Require`.
  `CUGlobal.v` uses `ChannelSig.CheckReady` at HEAD lines 647, 911, 915,
  951, so the added `Require Import ChannelSig.` is needed and explicit.
  Targeted verification: `dune build src/Arch/CUGlobal.vo
  src/Arch/InfraStayProg.vo src/Arch/ComputeUnitProto.vo` succeeds
  (only pre-existing warnings, e.g. deprecated `app_length`).
- **Archive (S0).** All five files in
  `tasks/proof_notes/arch-review-20261229/` are byte-identical
  (md5 + `diff -q`) to `/tmp/opencode/arch-review-20261229/` originals
  (spot-checked all five, not just one).
- **Scope.** Each subtask commit touches only its plan's file list
  (S1: exactly the 10 CU* files; S2: 15 files; S3: 19 files).

## Findings

### 1. Minor — `ChannelSig.v` Layering paragraph omits two imports

- Location: `src/Arch/ChannelSig.v:34-35` (new in S3).
- Problem: the paragraph says the module sits "above [ClockDomain],
  [Rtl], [Ltl], [Protocol], and the role Sigs", but the Require block at
  lines 38-46 also imports `LamaGraph.Arch.Util` (line 42) and
  `LamaGraph.Arch.LtlTac` (line 45). The same omission S2/S3 fixed in
  `Allocator.v`/`Mem.v` remains here.
- Fix: add `[Util]` and `[LtlTac]` to the sentence, e.g. "above
  [ClockDomain], [Util], [Rtl], [Ltl], [LtlTac], [Protocol], and the
  role Sigs".

### 2. Minor — `Allocator.v` Layering Stdlib list omits `Lia`

- Location: `src/Arch/Allocator.v:76`.
- Problem: "in addition to Rocq Stdlib ([PeanoNat], [Lists])" omits
  `Stdlib.micromega.Lia`, imported at line 135. The parenthetical reads
  as exhaustive, as in the neighbouring `Mem.v` paragraph.
- Fix: change to "in addition to Rocq Stdlib ([PeanoNat], [Lia],
  [Lists])".

### 3. Minor — `Mem.v` Layering Stdlib list omits `Lia`

- Location: `src/Arch/Mem.v:105`.
- Problem: same as finding 2 — "in addition to Rocq Stdlib
  ([PeanoNat], [Lists])" omits `Stdlib.micromega.Lia`, imported at
  line 128.
- Fix: change to "in addition to Rocq Stdlib ([PeanoNat], [Lia],
  [Lists])".

### 4. Minor — `Core.v` Layering paragraph under-enumerates its imports

- Location: `src/Arch/Core.v:18-21` (edited in S2 to add `INet.*` and
  the temporal layer).
- Problem: the paragraph mentions only "the part Sigs",
  `ComputeUnitProto`, the `LamaGraph.INet` modules, and `[Rtl]`, `[Ltl]`.
  The Require block at lines 34-61 also imports `LamaGraph.Basics`,
  `ClockDomain`, `Util`, `Agent`, `MemContents`, `Protocol`,
  `ChannelSig`, and `ComputeUnit` directly. A reader using the paragraph
  as the import inventory (as the other Layering paragraphs are written)
  would miss these.
- Fix: append the remaining direct imports, e.g. "and [LamaGraph.Basics],
  [ClockDomain], [Util], [Agent], [MemContents], [Protocol],
  [ChannelSig], and [ComputeUnit]", or reword to "including …" to make
  the list non-exhaustive.

### 5. Minor — `ComputeUnitImpl.v` header names phantom binders `[mem]` and `[Bridge]`

- Location: `src/Arch/ComputeUnitImpl.v:50-53` (retained verbatim by the
  S3 rewording).
- Problem: there is no binder named `mem` or `Bridge` in
  `MakeComputeUnitImpl` (lines 82-98: `mem_cfg`, `MemClk`, …) or in
  `MakeComputeUnit` (line 115). The sentence "The extra binders
  [mem_cfg] / [mem] are required by [ComputeUnitSig] but unused by the
  composition …; [Bridge], [agent_tag] and [align] are required by
  [MakeComputeUnit] but not by the signature" is therefore false as
  written (only the `agent_tag`/`align` part is true: they are parameters
  of `MakeComputeUnit` but not of the `ComputeUnitSig` result type).
- Fix: replace the sentence with, e.g.: "[agent_tag] and [align] are
  required by [MakeComputeUnit] but not by [ComputeUnitSig]; [mem_cfg]
  and [MemClk] are signature parameters passed through to the
  composition."

## Result

No blocking findings. Five minor findings (all comment-only Layering /
header inaccuracies, fixable without touching any statement or proof).
