# 02 — Known Issues to Incorporate

The user explicitly named #28 and #30, and the two-layer gap is the master
structural issue. This file consolidates every known defect in the current
implementation that the redesign must absorb (not carry forward).

## GI-1 — The two-layer gap (MASTER ISSUE)
Source: `docs/explicit-datapath-machine.md` §1.
- **Layer 1 (per-cycle primitives, proved but DEAD w.r.t. the machine):**
  `Bram.v` (PortOp/step_mem/read_data/mem_at, dual-port, multi-domain),
  `Channel.v` (tx/rx FSMs, tx_signals/rx_reconstruct, transfer_correct),
  `ClockDomain.v` (time embedding).
- **Layer 2 (the logical machine, `reduce_step`):** a single total function
  composing five INSTANTANEOUS phases over the logical `Memory` bundle.
  Reads/writes memory with ZERO latency. The `Channel` param is used ONLY for
  the scalar count `step_cycles = Σ transfer_cycles ch size_i`.
- **Consequences:**
  - No reducer↔channel↔memory datapath.
  - "Cycle-accurate/precise" currently means only "the step's cycle count = sum
    of protocol costs" — there is NO per-cycle machine trajectory.
  - B5's per-cycle properties (Progress, Status stability, No-in-flight-at-
    success) are NOT stateable in their intended form.
  - The channel + BRAM per-cycle layers are dead weight (proved but unused).
  - P3 hit: the header's "multi-cycle step state machine" is a misnomer — one
    `reduce_step` call jumps over all cycles.
- **Root cause (evidence chain, §1.3):** #19 asked for the explicit datapath;
  the detailed plan for #19 silently dropped it (demoted the channel to a
  cycle-cost function); the implementation followed the plan; no decision record
  existed (violates P2). Likely motivation: proof tractability.

## GI-2 — #28: scattered / duplicated nat-bit-list helpers
Source: issue #28 (open, backlog).
- ~30 generic nat/bit/list helpers buried as `Local` lemmas in `Memory.v` and
  `Datapath.v` (invisible to other modules by construction).
- Several are outright DUPLICATES of Stdlib lemmas — including one whose in-code
  comment WRONGLY claims Stdlib ships no such lemma (`xorb_false_r`).
- **Group A (move to a shared `src/Arch/Util.v`):** `no_carry`, `div2_lt`,
  `div2_add_double`, `testbit_lt`, `testbit_add_pow`, `testbit_add_pow_low`,
  `add_mul_lt`, `mod_mod_pow2`, `div_mod_shift`, `NoDup_app_disjoint`,
  `range_lt` + `range_lt_length`/`range_lt_bound`/`range_lt_nodup`/`range_lt_In`,
  `inb_nat` + `inb_nat_In`, `list_elemb` + `list_elemb_pair`,
  `list_remove` + `list_remove_In` + `list_remove_self_later`.
- **Group B (delete in favor of verified Stdlib):** `div_mul_le`
  (→`Nat.Div0.mul_div_le`), `pow2_pos` (DUPLICATED in Datapath+Memory →
  `Nat.pow_lower_bound`), `pow2_neq_0` (→`Nat.pow_nonzero`), `mod_lt`
  (→`Nat.mod_upper_bound`), `mul_lt_mono`/`mul_lt_cancel` (→`Nat.mul_lt_mono_pos_l`),
  `div_lt_mul` (→`Nat.Div0.div_lt_upper_bound`), `mod_split` (→`Nat.Div0.mod_mul_r`),
  `mod_pow_add`/`mod_pow_add2` (→`Nat.mod_add`+`Nat.mod_small`), `xorb_false_r`
  (→Stdlib `Bool.xorb_false_r`), `even_2_1pn`/`even_2_1pnl`/`odd_double_false`
  (→`Nat.even_mul`+`Nat.even_2`), `mod2_testbit` (→`Nat.bit0_mod`),
  `In_decomp_app`/`In_app`/`In_app2` (→`in_app_or`/`in_or_app`/`in_app_iff`),
  `list_remove_In` (→`filter_In`).
- **Group C (keep local, domain-specific):** `kw_lt_size`, `min_identity`,
  `rx_reconstruct_inv`, `pack_form`/`pack_form2`/`testbit0_of_pack`,
  `agent_bits_pos`, `map_list_remove_sum`, the interval-lemma family
  (`overlap_sym`/`ranges_disjoint_app(_split)`/`ranges_disjoint_In`/`ranges_sum_app`).
- **Optional follow-up:** the interval trio `overlap`/`ranges_disjoint`/
  `ranges_sum` is generic (pure nat half-open intervals) and public in Memory;
  the tiling arguments of #20/#21 will likely need it.
- **Target:** new `src/Arch/Util.v` (`LamaGraph.Arch.Util`), bottom of the Arch
  layer, Stdlib-only; consumers `Require Import Util.`.

## GI-3 — #30: asymmetric port-field encoding (main-port dead weight)
Source: issue #30 (open, backlog).
- In the current S2 agent encoding, EVERY port field — including the agent's
  MAIN port (port 0) — stores the full quadruple `(pf_flag, pf_type, pf_addr,
  pf_port)` = `ep_b = 1 + n + l + p` bits.
- The main-port `pf_addr`/`pf_port` are DEAD WEIGHT for the rewrite dataflow:
  - The splice (`raw_splice`/B3 phase-4 rewiring) only reads the AUX-port fields
    of the two LHS agents (boundary ports `1..Ar`); a main port is never a
    boundary port, and the main–main link is REMOVED, not rewired.
  - For an active pair, both agents' addresses already live in the `ap_cell`
    (`ap_va1`, `ap_va2`) on the active-pairs stack.
- The ONLY consumer of a main-port `pf_addr` is TYPE RECOVERY: `agent_type M a`
  scans all port fields for a connected field with `pf_addr = a` to recover the
  type of the agent at `a`; the reducer's phase 2 (`rd_load_agents`) depends on it.
- **Cost:** at `l = 64`, `n = 8`, `p = 4`, `ep_b = 77` bits and the address alone
  is 83% of it. Dropping `pf_addr`+`pf_port` from the main port saves `l + p = 68`
  bits per agent — the main-port field collapses 77 → 9 bits (−88%). Shrinks the
  IN region by `N·(l+p)` bits, cuts `agent_words`, cuts traffic.
- **Proposal (asymmetric port fields):**
  | field | main port (j=0) | aux port (j≥1) |
  |---|---|---|
  | pf_flag | ✔ | ✔ |
  | pf_type | ✔ | ✔ |
  | pf_addr | ✘ dropped | ✔ |
  | pf_port | ✘ dropped | ✔ |
  | width | `1 + n` | `1 + n + l + p` |
  - `ep_b_main P := 1 + ep_n P`; `ep_b_aux P := 1 + ep_n P + ep_l P + ep_p P`
    (old `ep_b` = `ep_b_aux`).
  - `agent_bits P k r := k + ep_b_main P + r * ep_b_aux P`.
  - Keep `pf_type` on the main port for the RESIDUAL case: `A.main` wired to
    `B`'s aux port (so `(A,B)` is not an active pair) with `B` referenced only
    through that main-port field.
- **New proof obligation — two-case type recovery:**
  1. Address-keyed scan over AUX fields only (common case).
  2. Fallback for the residual case: resolve via the active-pair partner /
     `ap_hint` when it is a redex endpoint, else via the `pf_type` retained in
     the referencing main-port field.
- **Downstream:** B3 phase-2 type recovery (the only consumer that changes);
  B4 encoder/decoder + the (placeholder) phase-4 splicing adopt the asymmetric
  widths. `pack_pf`/`unpack_pf` split into main/aux variants; `valid_pf`,
  `agent_bits`, `agent_words`, `agent_payload`, `agent_pf`, `in_wf` updated.

## GI-4 — read_data reset-value quirk (recorded in #38 S3)
- The current `read_data` initializes with `m0 0` (contents of address 0 of the
  initial memory) at cycle 0, NOT `m0 (po_raddr (ops 0))`. #38 S3 preserved this
  exactly (for equivalence, D3). Whether the reset should be the uniform sample
  `m0 (po_raddr (ops 0))` is flagged as "an open question for the machine task."
  → The redesign must DECIDE the reset semantics cleanly (a clean design would
  make the reset value a parameter or the uniform sample, not an accident).

## GI-5 — status physical encoding deferred to B4
- `Control.v` defines the LOGICAL status (`status P`: st_in_progress/st_failed/
  st_succeeded) and `err_code` (OOM_IN/OOM_AP/OOM_WIRES/OOM_TYPES). The PHYSICAL
  encoding of the logical status into the status-region words is DEFERRED to the
  converter (B4). → In a per-cycle machine the status must be a REGISTER (A9);
  the encoding/decoding must be pinned down (and it interacts with the machine's
  quiescence/success detection).

## GI-6 — "multi-cycle step state machine" misnomer (P3)
- The `Datapath.v` header calls `reduce_step` a "multi-cycle step state machine"
  but there is no per-cycle state; one call jumps over all cycles. This is a P3
  defect (a model's claims must match its structure). The redesign either makes
  the claim true (real per-cycle state) or renames it.

## GI-7 — open questions in docs/design.md
- Memory model granularity (per-agent cells vs. packed representation).
- Whether scheduling is specified deterministically or up to a fairness condition.
  → Both must be resolved by the redesign (they are "to be resolved in the first
  architecture task, not assumed here").

## GI-8 — Smells surfaced by the per-file analyses (consolidated)

Cross-cutting defects found in the deep file analyses (full detail in
`01-current-state.md`). Grouped by theme.

### Dead / orphan code
- **GI-8a (Schedule.v is an ORPHAN):** nothing imports `Schedule.v` or uses any
  of its public symbols (verified by repo-wide grep). It is the legacy scalar
  timing annotation the A11 redesign supersedes. Can be removed/reworked freely.
- **GI-8b (Memory.v dead public API):** `valid_payload`, `pf_flag_off`/
  `pf_type_off`/`pf_addr_off` (3 of 4 offsets), `valid_ap_cell`,
  `valid_type_entry`, `ref_type` (+`ref_type_sound`) are all defined but never
  used (verified by grep). `agent_payload` not used outside Memory.v.
- **GI-8c (Channel.v low-value lemmas):** `chan_dir_cases` (trivial destruct),
  `transfer_cycles_sane` (definition restated, `reflexivity`), `tx_start`/
  `tx_stop`/`tx_data_quiet` (subsumed by conformance; prose-only).
- **GI-8d (Datapath.v vestigial deps):** `Bram`/`mem_update` never driven (only
  unfolded in one proof); `INet.Net` imported but no symbol referenced.

### Inert / prose-only structure
- **GI-8e (Channel.v `ch_dir` is INERT):** `dir_one_way`/`dir_two_way` declared
  and described as "arbitrated by a direction control line," but NO
  computational logic references it. Half-duplex arbitration is PROSE-ONLY.
  Either model the arbitration or drop the field.
- **GI-8f (Memory.v stale header + duplicate banner):** module header omits the
  wires-normalization, type-recovery, and AP-OOM sections; the banner
  `Agent-level write primitives` appears at BOTH lines 1680 and 2147 (the first
  does not contain the write primitives).

### Over-strong / vacuous hypotheses (M2)
- **GI-8g (Channel.v TX conformance):** `tx_out_exp_st`/`tx_fsm_conformance`
  carry `ch_width ch > 0` and `v < 2^size` that are UNUSED in the TX-side proof.
- **GI-8h (Bram.v):** `no_conflict_at` forbids ANY other actor writing N (even
  with the same value) — its own docstring concedes it's "slightly stronger
  than the minimal 'no higher-priority actor'". `write_effect`'s second
  hypothesis also over-strong.
- **GI-8i (Memory.v):** `ap_capacity_sane` premise `ap_depth L >= 1` is
  unnecessary (equality is definitional). `wires_write_pres_wf` freshness
  hypotheses stronger than needed for the free-slot branch.
- **GI-8j (Schedule.v):** `phase_local_cycles_nonneg` is vacuous (`>= 0` for a
  nat); `step_schedule_monotone` hardcodes the 5 phases as a 4-way conjunction.

### Dead / over-specialized parameters (M2)
- **GI-8k (Datapath.v):** `step_transfer_sizes`/`step_transfer_cycle_list`/
  `step_cycles` carry `(t1 t2 : nat)` NEVER USED; `rd_update_stack (A)(cfg)`
  and `new_active_pairs (A)(cfg)` have UNUSED `A`/`cfg`.
- **GI-8l (Memory.v):** `alloc_search M k r free` takes whole `M` but uses only
  `in_word_width L`; `agent_write`/`pf_rewrite` take `r` but don't use it in
  their bodies.

### Duplication
- **GI-8m (Datapath.v field-preservation matrix):** the "operation X threads
  field Y through unchanged" fact is re-proven for every (operation × region)
  pair (section 13 + types section). A single general locality fact would
  collapse most of it.
- **GI-8n (Datapath.v 4× case split):** four near-identical
  `reduce_step_pres_*` proofs each redo the ENTIRE five-phase `destruct`
  (~15-case split ×4).
- **GI-8o (Memory.v wires↔types mirrors):** `alloc_wires`/`alloc_types`,
  `dealloc_wires`/`dealloc_types`, `wires_wf`/`types_wf`, `wires_full`/
  `types_full`, and four `*_pres_wf` lemmas are copy-paste.
- **GI-8p (Bram.v):** `storage_domain` is a strict corollary of
  `domain_crossing` (near-verbatim ~30-line proof copy); `storage_tdp` is a
  zero-content alias; `no_write_stability_global` clones `no_write_stability`.
- **GI-8q (Schedule.v):** `phase_transfers` and `step_transfer_sizes` (Datapath)
  enumerate the same transfers two ways; `step_schedule_at` repeats a sub-proof
  nearly verbatim 4×.

### Semantic warts / A-gaps
- **GI-8r (Bram.v `read_data_at` A9 inconsistency):** the multi-domain read path
  has NO latency register — it returns the pre-register sample, one cycle ahead
  of `read_data`'s registered output. Different timing conventions.
- **GI-8s (Bram.v A12 gap):** conflict resolution is implemented by `apply_ops`
  (later entry overrides) but NO theorem characterizes the observable outcome
  of a conflict (all storage theorems EXCLUDE conflicts via preconditions).
- **GI-8t (Datapath.v A10 absent):** `reduce_step_total` is a no-op totality
  (any total Definition is trivially total) — a placeholder for a real
  termination/progress statement. No quiescence/progress/termination predicate
  over a trajectory exists.
- **GI-8u (Memory.v A9 implicit contract):** the reserved status prefix
  (`status_words` words) content is "defined by the control logic" but NOT
  modelled — an implicit cross-module contract.

### #28 consolidation (Util.v candidates, cross-file)
- **GI-8v:** generic nat/bit/list facts scattered as `Local` (or public) across
  Memory.v (~30), Datapath.v (~5), Schedule.v (10), Channel.v (~6). Several
  duplicate Stdlib (`pow2_pos`×2, `eqb_false_ne`≈`eqb_false_neq`, `range_lt`≈
  `Nat.range`, `inb_nat`≈`list_elemb`, `rep_pf`≈`repeat`, `mod_lt`,
  `mul_lt_mono`/`mul_lt_cancel`, `even_2_1pn`/`even_2_1pnl`, `In_decomp_app`/
  `In_app2`, `xorb_false_r`). Full inventory in `01-current-state.md` §5/§4/§1/§2.

## GI-9 — reduction/allocation coupling in `rd_write_result` (structural)

Source: the modular-decomposition rethink (2026-12-02); detail in
`06-modular-decomposition.md` §1.

- `rd_write_result` (Datapath.v:496) fuses two independent concerns in one
  function:
  - **(a) the reduction** — the pure splice (remove `a`,`b`; insert the RHS;
    rewire the boundary links);
  - **(b) the allocation** — assign concrete BRAM addresses to the new agents,
    free the old ones.
- **Consequence:** the allocation strategy (first-fit today) cannot be swapped
  without touching the splice logic, and vice versa. The two concerns have
  different axes of variation (the splice algorithm vs. the slot-assignment
  policy) and should be independently replaceable.
- **Fix (the modular decomposition):** split them into two independent modules —
  the **reducer core** (emits the abstract `SpliceDesc`, the *what*) and the
  **allocator** (consumes it, mints concrete addresses, the *where*). The
  `SpliceDesc` is the membrane. This also makes the refinement theorem
  implementation-independent (04 §6). See 04/06 and DECIDE-12…16.
