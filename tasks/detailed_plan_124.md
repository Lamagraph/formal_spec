# Detailed plan — issue #124: Round 2 dedicated passes

Source: Arch review round 2, `duplication.md` finding 1,
`simplification.md` N7/N10/N11 (HEAD `106d66b` after #121–#123).
**No statement changes** — internal definitions/lemmas only; pinned
laws untouched. Each candidate must be verified via rocq-mcp before
applying. `dune build` + `dune build @doc` green per subtask;
`rocqchk` at end. Last commit carries `Closes #124`.

## S1: ComputeUnitProto pstep/PQ aliasing to the handshake_* core (~100, high risk) [PARTIAL: PG+PS done (2542354); PA/PF blocked - downstream syntactic dependence]

File: `src/Arch/ComputeUnitProto.v`, `src/Arch/ChannelSig.v` (only).

ProtoGet/ProtoAlloc/ProtoSave/ProtoFree spell out
state/phase_of/pstep/PQ/is_done_at/is_handshake_at 4× (textually
identical modulo Stor↔Alloc, p_get↔p_alloc↔…, live_stor↔live_alloc).
Generic core exists: `ChannelSig.handshake_pstep`,
`handshake_phase_of` (handshake_PQ was deleted in #122 — re-add if
the aliasing adopts it).

Proposed: alias pstep/PQ/phase_of to the handshake_* core (concrete
operations keep type inference picking concrete request types);
define is_done_at/is_handshake_at via phase_of; re-add generic
handshake_HPQ_S/handshake_HPQ_0/handshake_PQ_step and transport
HPQ_*/PQ_step by exact.

**Proof-of-concept first:** one channel end-to-end via rocq-mcp —
alias one module's pstep/PQ/phase_of, re-check every downstream
`unfold`/`simpl` reduction site and the pprogress/HPQ/PQ_step proofs
for that channel. **If aliasing breaks reduction or conversion
(two PQ fixpoints are not convertible — documented), STOP and report
Blocked with evidence**; the current per-channel definitions are
correct and this subtask is abandoned (no partial aliasing). Only if
the PoC channel closes cleanly, migrate the other three channels one
at a time.

## S2: unit_progress_CtlAlloc as a corollary (~15-18 lines) [done] (db354fd)

File: `src/Arch/CUAlloc.v` only.

`unit_progress_CtlAlloc` (~:1860-1934 after #123 shifts): the
Hworst_cap/Hpf_cap/Heq_chain/lia bound block appears verbatim twice;
Hparts peel twice (covered by peel_last in #123-S4 — re-check
whether the peel already landed there). (a) Hoist the bound block
above `destruct Hdisj` (only uses Hparts and s) — mechanical, ~18
lines. (b) The whole lemma may be a corollary of
`unit_progress_CtlAlloc_suffix` (~:1800): init_alloc_proto s =
(CheckReady, Allocating (0, sizes, nil), cu_alloc s) gives exactly
the suffix instance prefix := nil, rem := alloc_sizes s,
bases_rev := nil for the Hleft branch; the Hright branch already has
the suffix shape. If the application type-checks, the lemma is ~15
lines. **Not verified** — pa_aux/fst (fst …) side conditions checked
by inspection only. Verify via rocq_start/rocq_check before
committing; if (b) does not typecheck, do (a) only and report.

## S3: CUIdle.loader_out_sticky_through_step (~40 lines, plausible-unverified) [done] (f66603d)

File: `src/Arch/CUIdle.v` only.

`loader_out_sticky_through_step` (~:231-372). First half (H1):
9 phases, each `destruct <done-flag>; [repeat…; cbn; reflexivity |
reflexivity]`; second half: 6 phases (Alloc…Save) each repeating the
same 5-bullet `destruct (cu_proto st)` block. Proposed: first half
with `;`-chaining (`destruct phase eqn:Hph; cbn; destruct flag; all:
repeat (rewrite let_pair_eq); cbn; reflexivity.` — repeat is a no-op
on not-done branches); second half:
`destruct (cu_ctl st) eqn:Hctl; [Idle | exfalso | Prepare | all: carry]`
with inner `destruct (cu_proto st); cbn; all: repeat (rewrite
let_pair_eq); cbn; reflexivity.` Verify via rocq-mcp before applying;
if `;`-chaining does not close a branch, fall back to the per-branch
form and report.

## Review + quality gate

Whole-repo code review of `git diff dev...HEAD`: no statement
changes; S1 aliasing (if landed) reduces through the extra layer at
every site; no `Admitted`/`Admit`/`Abort`. Quality gate: `dune
build`, `dune build @doc`, `rocqchk`. Merge fast-forward to `dev`;
do not push unless asked.

S1b (PA/PF retry): BLOCKED — PA needs >=10 downstream repairs + dozens of `cbn [PA.pstep]` delta-list sites in InfraBridge.v (delta-list cbn does not unfold through the alias; repair = add handshake_pstep to delta lists + PQ-destruct-copy fixes). Reverted cleanly. PG+PS partial stands.
