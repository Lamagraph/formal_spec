# 01 — Current-State Analysis (per file)

Accumulated from the deep file analyses. Each section: public API, the
logical-vs-per-cycle split, local helpers, and design smells. This is the
evidence base for the redesign.

---

## 1. `src/Arch/Schedule.v` (885 ln) — SCALAR TIMING ANNOTATION, **DEAD/ORPHAN**

**Bottom line:** a scalar, post-hoc timing annotation. It assigns each of the 5
reducer phases a single global *start-cycle number* (`step_phase -> nat`) and a
total cycle count, and certifies a monotone tick embedding (`ClockDomain`). It
does **NOT** build a per-cycle trajectory. **It is an orphan: nothing in the
codebase imports it or uses any of its public symbols** (verified by repo-wide
grep). Added in `647037f feat(19-S6)` but never wired into `reduce_step` or the
correctness layer. It is the legacy scalar approach the A11 redesign supersedes.

**Public API:**
- `Inductive step_phase := ph_load_pair | ph_load_agents | ph_apply_rule | ph_write_result | ph_update_stack.`
- `phase_transfers … (ph : step_phase) : list nat` — per-phase list of transfer *sizes* (bits). apply_rule = `nil`.
- `phase_local_cycles … (ph) : nat` — `list_sum (map (transfer_cycles ch) (phase_transfers … ph))`.
- `step_schedule … : step_phase -> nat` — cumulative sum of preceding phases' local cycles (load_pair → 0).
- `Fixpoint transfer_start (l : list nat) (i : nat) : nat` — **public** generic prefix-sum (exposed under a domain name; a Util.v candidate).
- `phase_first_transfer_index … (ph) : nat` — phase → index of its first transfer (hardcoded magic constants 0,1,3,3+nra+nw).
- `step_dom_ticks … (i : nat) : nat` — transfer index → global cycle, WITH a **non-physical tail-padding term** `(i - min i (length l))` (a fiction inserted solely to satisfy `ClockDomain.cd_mono`).
- `step_dom … : ClockDomain` — `mkClockDomain step_dom_ticks step_dom_mono`.
- Lemmas: `phase_local_cycles_nonneg` (VACUOUS: `… >= 0` for a nat), `step_schedule_monotone` (4-way conjunction of adjacent inequalities), `step_schedule_total` (conservation: `step_schedule … ph_update_stack + phase_local_cycles … ph_update_stack = step_cycles …`), `step_schedule_at` (~330-line bridge, 5-case, heavy duplication).

**Timing model:** fully DETERMINISTIC (no choices/fairness/policy). Per-transfer
cost = `transfer_cycles ch size = 2 + data_cycles size (ch_width ch)` (≥ 2).
`step_cycles` (Datapath) is the total; `step_schedule` partitions it across the
5 phases; `step_schedule_total` is the conservation law. The clock domain is
over the TRANSFER timeline (not the 5 phases) because the transfer-free
apply-rule phase would otherwise collide with write-result at the same global
cycle (violating strict monotonicity).

**Logical vs per-cycle:** SCALAR / post-hoc. Outputs are numbers, not
trajectories. `step_dom` is a `ClockDomain` used only as a monotone-embedding
CERTIFICATE, not to gate a real waveform. `step_schedule_total` is exactly the
"assumed count" style A11 rejects.

**Local helpers (13):** 10 are GENERIC list/nat facts → Util.v candidates:
`Forall_map_pos`, `list_sum_firstn_le`, `transfer_start_sum`, `firstn_nil`,
`transfer_start_le_sum`, `transfer_start_const`, `transfer_start_step`,
`nth_pos`, `transfer_start_strict`, `list_sum_map_app`. Domain-specific (3):
`step_dom_mono`, `step_transfer_sizes_partition`, `step_dom_ticks_prefix`.

**Smells:**
- **S1 (primary, A11):** the whole module is a scalar annotation, not a trajectory.
- **S2 (A11):** `step_dom_ticks` has a non-physical tail-padding term — the
  abstraction bent to fit monotonicity, not monotonicity emerging from a real
  per-cycle unfolding.
- **S3 (A7/A8):** `step_dom` is a `ClockDomain` used only as a certificate, not
  to gate a waveform (`Rtl.sig_gated`); the link to the real clock-domain
  machinery is nominal, not structural.
- **S4 (A7/A8):** no waveform interface at all; not a per-cycle component.
- **S5 (M2):** `phase_local_cycles_nonneg` is vacuous (`>= 0` for a nat).
- **S6 (M2):** `step_schedule_monotone` hardcodes the 5 phases as a 4-way
  conjunction rather than a general "non-decreasing in phase order" statement.
- **S7:** `step_schedule_at` is ~330 lines, 5-case, with a sub-proof repeated
  nearly verbatim 4× — the phase-view/transfer-view definitions are entangled.
- **S8 (biggest):** **ORPHAN — no external dependents.** Can be reworked or
  removed without breaking the build.
- **S9/S10:** `transfer_start` and `step_dom_ticks` are public but used only
  internally (make Local or promote to Util.v).
- **S11:** `phase_transfers` (here) and `step_transfer_sizes` (Datapath)
  enumerate the same transfers two ways; `step_transfer_sizes_partition` exists
  only to keep them in sync (duplication).
- **S13:** `phase_first_transfer_index` hardcodes magic constants (fragile).

**Redesign implication:** `Schedule.v` is the scalar layer the A11 redesign
replaces. It is DEAD, so it can be removed/reworked freely. Its 10 generic
list/nat lemmas + the `transfer_start` prefix-sum are ready to lift into a
shared `Util.v`. The per-cycle substrate it should be expressed *through*
already exists (`Rtl.sig`/`fsm_at`/`sig_gated`, `Bram.mem_at`, `Channel`
conformance trajectories).

---

## 2. `src/Arch/Channel.v` (1486 ln) — CLEAN Mealy FSMs, READY TO COMPOSE

**Bottom line:** the channel is a well-structured waveform transformer. Both
connectors are real `Rtl.Mealy` machines with proved (single-transfer)
conformance to the closed-form protocol. A1/A7/A8/A13 are satisfied. But it is
NOT yet composed into a machine, and conformance is single-transfer only.

**Public API (no `Local` defs at all):**
- `Inductive chan_dir := dir_one_way | dir_two_way.`
- `Record Channel := mkChannel { ch_dir : chan_dir; ch_width : nat }.` (ch_nctrl dropped ✓)
- `data_cycles size width := (size + width - 1) / width` (ceil).
- `transfer_cycles ch size := 2 + data_cycles size (ch_width ch)`.
- `Record Signals := mkSignals { sig_data : nat; sig_start : bool; sig_stop : bool }.`
- Closed-form protocol: `tx_signals ch size v k : Signals` (start@0, chunk@S k' for k'<dc, stop@dc+1, idle after); chunk formula = `(v / 2^(k'*w)) mod 2^(min w (size - k'*w))`. `rx_reconstruct_rec w size v k` (accumulator); `rx_reconstruct ch size v := rx_reconstruct_rec w size v dc`.
- `Inductive tx_state := txs_idle | txs_start | txs_data | txs_stop.` ; `Inductive rx_state := rx_idle | rx_data | rx_done.`
- Chunk algebra (public): `div_mul_le`, `kw_lt_size`, `pow2_pos`, `no_carry`, `min_identity`, `mod_split`, `rx_reconstruct_inv`.
- Protocol lemmas: `data_cycles_sane`, `tx_start`, `tx_stop`, `tx_data_quiet`, `transfer_correct` (`ch_width>0 -> v<2^size -> rx_reconstruct ch size v = v`), `transfer_cycles_sane`, `chan_dir_cases`.
- FSMs: `Record TxState := mkTxState { txs_phase; txs_size; txs_v; txs_k }`; `Record RxState := mkRxState { rxs_phase; rxs_acc; rxs_k }`; `tx_next`/`tx_out`/`tx_fsm : Mealy TxState (option (nat*nat)) Signals`; `rx_next`/`rx_out`/`rx_fsm : Mealy RxState Signals (option nat)`.
- Conformance: per-phase output lemmas (`tx_out_start/data/stop/idle`, `rx_out_emit/done`); request waveforms `tx_req size v t0 : sig (option (nat*nat))`, `rx_in ch size v t0 : sig Signals`; trajectory lemmas `tx_traj`, `rx_traj`; headline `tx_fsm_conformance` (`snd (mealy_at (tx_fsm ch) (tx_req size v t0) (t0+j)) = tx_signals ch size v j`) and `rx_fsm_conformance` (`snd (mealy_at (rx_fsm ch) (rx_in ch size v t0) (t0+dc+1)) = Some v`).

**FSM logic (pure, time-free — A1 ✓):**
- TX autonomous: request accepted only in `txs_idle`; runs start→data→stop→idle. `dc=0` skips idle→stop; `dc=1` skips start→stop.
- RX signal-driven: idle→data on start; data→done on stop (holds acc); done is absorbing, re-instantiates on new start. Value emitted exactly at the stop cycle (Mealy — D-rx).

**Conformance:** single-request waveforms only. `tx_fsm_conformance` equates the TX output waveform pointwise with `tx_signals`; `rx_fsm_conformance` equates the RX emitted value with `rx_reconstruct` (via `transfer_correct`).

**Smells / gaps:**
- **C1 (M2):** `tx_out_exp_st`/`tx_fsm_conformance` carry `ch_width ch > 0` and
  `v < 2^size` that are **UNUSED** in the TX-side proof (pure algebraic
  chunk-match). Over-strong hypotheses. Drop them from the TX side (keep only
  where RX reconstruction needs them).
- **C2 (#28):** generic nat facts duplicated across modules — `pow2_pos` (here
  + `Local` in Memory.v), `eqb_false_ne` (duplicates `eqb_false_neq` in
  INet/Rewrite.v), plus `div_mul_le`/`no_carry`/`mod_split`/`add_eqb_l`
  home-brewed. Consolidate into `Util.v`.
- **C3 (dead/low-value public lemmas):** `chan_dir_cases` (trivial destruct),
  `transfer_cycles_sane` (definition restated, `reflexivity`), `tx_start`/
  `tx_stop`/`tx_data_quiet` (subsumed by conformance; prose-only). Candidates
  for removal/demotion.
- **C4 (INERT field):** `ch_dir` is declared and described as "arbitrated by a
  direction control line," but **NO computational logic references it** (not
  tx/rx next/out, not tx_signals/rx_reconstruct, not data/transfer_cycles).
  Half-duplex arbitration is PROSE-ONLY; the field is vestigial. Either model
  the arbitration or drop the field (+ `chan_dir` + `chan_dir_cases`).
- **C5 (stream gap):** conformance is for ISOLATED single transfers only (one
  request at `t0`, idle elsewhere). No conformance for back-to-back /
  overlapping transfers or an arbitrary request stream. Needed to compose the
  channel into a machine that performs many transfers.
- **C6 (no composed machine):** `tx_fsm` and `rx_fsm` are separate Mealy
  machines; there is NO explicit composition (no `channel_machine` / `rx_fsm ∘
  tx_fsm` wiring the TX `Signals` output to the RX input). End-to-end
  correctness is only implicit (`rx_in` is *defined as* `tx_signals`). The
  channel is READY to be composed but the composition is not yet defined.
- **C7:** proof-only utilities `add_eqb_l`, `eqb_false_ne` exposed publicly
  (belong in `Util.v`).

**Readiness for a per-cycle machine:** both connectors are `sig`-interface
Mealy machines with proved single-transfer conformance. To compose into a
machine: (a) define the TX→RX composition; (b) extend conformance to arbitrary
request streams (back-to-back transfers); (c) decide the fate of the inert
`ch_dir` field; (d) consolidate the generic nat facts into `Util.v`.

**Dependents:** `Datapath.v` (uses `Channel`/`transfer_cycles`/`data_cycles`/
`ch_width` for the scalar `step_cycles` only — NOT the FSMs); `Schedule.v`
(same, scalar only). The FSM machinery + conformance are SELF-CONTAINED in
`Channel.v` — no other module consumes them yet.

---

## 3. `src/Arch/Bram.v` (1304 ln) — CLEAN CORE, TWO LATENCY/SEMANTIC WARTS

**Bottom line:** the BRAM core is clean and A2/A3-compliant: `mem_at` is the
ONE `Rtl.unfold` over `apply_ops`; `read_data` is a `reg_init`-based waveform
(A9); list-based port unification (single/dual/multi-domain all on the same
core); `Rtl.Actor` for the multi-domain lift. Zero `Local` items. But there are
two semantic warts and an A12 gap.

**Public API (28 items, all public, no `Local`):**
- `mem D := nat -> D` (total function); `mem_update D m a v`.
- `Record PortOp D := mkPortOp { po_raddr : nat; po_we : bool; po_waddr : nat; po_wdata : D }.`
- `step_mem D m op` (one port, one cycle); `apply_ops D m ops` (list fold, **later entries override earlier** = the priority/conflict rule).
- `mem_at D m0 ops : sig (mem D) := unfold m0 (fun m ops' => apply_ops D m ops') ops` — **THE one unfolding** (A3 ✓).
- `read_data D m0 ops p : sig (option D)` — `reg_init <reset> sample`, `sample k = Some (mem_at … k (po_raddr op))` for the `p`-th op; **reset = `Some (m0 0)`** (contents of address 0 — the preserved quirk).
- Single-port: `step_mem_no_write_N`, `apply_ops_no_write_N`, `apply_ops_single_write_N`, `write_effect`, `no_write_stability`, `storage_single_port` (specialized to `op k :: nil`, port 0).
- Dual-port (list corollaries, `ops k = opsA k :: opsB k :: nil`): `storage_dual_port` (A-writes→B-reads, port 1), `storage_tdp` (byte-identical alias), `storage_sdp` (port B read-only).
- Multi-domain (`Rtl.Actor (PortOp D)`): `actor_writes_N`, `no_actor_writes_N`, `no_conflict_at`, `ops_at` (flat_map over `actor_at`), `mem_at_global` (= `mem_at` over `ops_at`), `read_data_at` (actor-indexed), `write_effect_global`, `ops_at_no_write_N`, `no_write_stability_global`, `storage_domain`, `domain_crossing`, `preservation`.

**Read latency:** `read_data` is an explicit `reg_init` (A9 ✓): `read_data … 0 = reset`; `read_data … (S k) = sample k = Some (mem_at … k (po_raddr op))` (read issued at `k` valid at `k+1`, read-during-write = read-old).

**Smells / gaps:**
- **B1 (A9, most significant):** `read_data_at` (multi-domain) has **NO
  register** — at global step `g` it returns `Some (mem_at_global … g
  (po_raddr op))` for the op issued *at* `g` (the pre-register *sample*), one
  cycle AHEAD of `read_data`'s registered output. The two read-data waveforms
  have **DIFFERENT timing conventions** (registered vs unregistered). Latent
  (the theorems are insensitive to the one-cycle shift), but A9 is only
  half-satisfied: the multi-domain read path has no explicit latency register.
  → Resolve: make `read_data_at` `reg_init`-based (shift theorems by one
  global step) OR state clearly that it exposes the sample.
- **B2 (A12 gap):** conflict resolution is IMPLEMENTED by `apply_ops` (later
  entry overrides) and documented, but **no theorem characterizes the
  observable outcome of a conflict**. All storage theorems EXCLUDE conflicts
  via preconditions. A small `conflict_resolution` lemma (e.g. "if B writes
  `w'≠v` to N at K and A writes `v` to N at K, then `mem_at (K+1) N = w'`")
  would close the A12 "conflict resolution" item.
- **B3 (M2, over-strong):** `no_conflict_at` forbids ANY other actor writing N
  (even with the same value) — its own docstring concedes it's "slightly
  stronger than the minimal 'no higher-priority actor'". `write_effect`'s
  second hypothesis is also slightly over-strong (earlier entries that write N
  differently are overridden anyway; only later entries matter).
- **B4 (M2/duplication):** `storage_domain` is a STRICT COROLLARY of
  `domain_crossing` (instantiate `b := a`); it carries a ~30-line near-verbatim
  copy of `domain_crossing`'s proof. Should be a 5-line corollary (or dropped).
- **B5 (M2/duplication):** `storage_tdp` is a zero-content alias (byte-identical
  statement, `exact storage_dual_port`).
- **B6 (M2/completeness):** dual-port is ONE-DIRECTIONAL (only A-writes→B-reads
  stated; the symmetric B-writes→A-reads is not, though it's a trivial
  corollary of the list core).
- **B7 (proof duplication):** `no_write_stability_global` is a structural clone
  of `no_write_stability`; `write_effect_global`/`ops_at_no_write_N` share an
  `in_flat_map`+`actor_at` destructuring block. A generalized stability lemma
  could unify them.
- **B8 (A12, semantic wart):** the reset-value quirk — cycle-0 read data is
  `Some (m0 0)` (contents of address 0) INDEPENDENT of the port's actual read
  address. A read of address 5 at cycle 0 yields the contents of address 0.
  Preserved for rewrite-equivalence (D3) but flagged as an open question. →
  Resolve (uniform sample `m0 (po_raddr op)`, or `None` at cycle 0) and record.
- **B9 (positive):** no dead code; every definition/lemma is used.

**Dependents:** `Memory.v` (uses `Bram.mem` **AND** `Bram.mem_update` —
correction: not only `mem`), `Control.v` (`mem_update`), `Datapath.v`
(`mem_update`). Dependency: `ClockDomain` ← `Rtl` ← `Bram` ← `{Memory,
Control, Datapath}`.

---

## 4. `src/Arch/Datapath.v` (3308 ln) — BIG-STEP LOGICAL REDUCER (the heart)

**Bottom line:** the ENTIRE module is a big-step *logical* machine. Every
definition is an instantaneous total function over the `Memory` bundle; there
is **ZERO** per-cycle / waveform / PortOp / FSM machinery. The only "cycle"
notion is the scalar closed-form count `step_cycles : nat`. The "multi-cycle
step state machine" framing in the header is a **misnomer (P3)** — the central
thing the redesign must replace.

**Public API:**
- `Record TypeCodec A := mkTypeCodec { tc_enc : A -> nat; tc_dec : nat -> A }.`
- `Record ReducerCfg A := mkReducerCfg { rc_sys : System A; rc_codec : TypeCodec A; rc_k : nat -> nat; rc_data : A -> nat }.` (rule table + codec + per-label payload width/value).
- Phase helpers: `rd_load_pair M := ap_pop M`; `rd_load_agents M c : option (nat*nat)` (two `agent_type` reads); `rd_apply_rule A cfg t1 t2 : option (Rule A)` (rule-table lookup, NO memory access).
- `rd_write_result … : option (Memory P L)` — the splice: `dealloc_in a1` → `dealloc_in a2` → `alloc_write_rhs` (alloc+write each RHS agent) → `mint_rhs_wires` (alloc+write each RHS wire). All instantaneous total fns over the bundle; OOM = `None`.
- `Fixpoint rd_update_stack … (new_pairs : list (ap_cell P)) : option (Memory P L)` — iterated `ap_push`.
- `agent_dims`, `main_port_of`, `main_main_link`, `new_active_pairs` (scan memory for mutual main-port links).
- Cycle accounting: `ap_cell_bits`, `wire_entry_bits`, `agent_dims_default`, `rhs_agent_sizes`, `step_transfer_sizes` (flat list of bit sizes), `step_transfer_cycle_list`, `step_cycles = list_sum (map (transfer_cycles ch) …)`.
- `Definition reduce_step {P}{L}(A)(cfg)(ch)(M)(st) : Memory P L * status P * nat` — the big-step reducer composing the five phases.
- Lemmas: `rd_load_pair_sound/_oom`, `rd_load_agents_sound`, `rd_apply_rule_sound`, `rd_write_result_{oom_in,oom_wires,pres_in_wf,pres_wires_wf,carries_wires,mints_rhs_wires}`, `rd_update_stack_{oom,sound}`, `new_active_pairs_sound`, `reduce_step_{pres_in_wf,pres_wires_wf,pres_ap_sane,oom_status,no_reduction,pres_types_wf,total,invariants}`.

**The FIVE PHASES — how each reads/writes memory (CRITICAL):**
- **(1) load pair** = `ap_pop M` — direct array read of top word + height decrement. Instantaneous, no PortOp.
- **(2) load agents** = two `agent_type M a` calls = `agent_type_search` (list scan of packed port fields) ∪ `type_table_lookup` (scan of types table). Pure list/table scans.
- **(3) apply rule** = `sys_rules (rc_sys cfg) (tc_dec … t1) (tc_dec … t2)` — NO memory access at all (pure rule-table lookup).
- **(4) write result** = `dealloc_in`×2 → `alloc_write_rhs` (per RHS agent: `alloc_in` first-fit + `agent_write` via `bits_set`) → `mint_rhs_wires` (per RHS wire: `alloc_wires` + `wires_write` via `mem_update`). All instantaneous; OOM = `None`.
- **(5) update stack** = iterated `ap_push` (direct array write + height increment).

**How `Channel` is used:** ONLY for the scalar `step_cycles` count. `ch` appears exactly ONCE in `reduce_step` (the success branch). The channel's FSMs/signals/reconstruction are NEVER invoked. The "channel" is a pure cycle-cost oracle, not a driven link.

**Status handling:** extracts `n` from `st_in_progress _ n0` (else 0). Outcomes: no-reduction → `(M or M1, st, 0)`; OOM → `(M1 or M2, st_failed P code n, 0)` (code = OOM_IN/OOM_WIRES/OOM_AP, determined by re-running the splice's alloc steps; splice is ATOMIC on failure — post-pop/pre-splice memory retained); success → `(M3, st_in_progress P (n+1), step_cycles …)`. Documented precondition: only called when `st = st_in_progress n`.

**Logical vs per-cycle:** 100% category (a) — instantaneous total functions. **NO** waveform, trajectory, PortOp, fsm_at, Mealy, or ClockDomain anywhere. A2/A3/A7/A8/A9/A10/A11 are all unmet-by-absence.

**Local helpers (59):** mostly DOMAIN-specific (the field-preservation matrix). Generic/Util.v candidates: `list_sum_pos_head`, `list_sum_map_pos_head`, `list_sum_map_pos` (pure list/nat positivity), `triple_cyc_zero`/`triple_first_eq` (tuple projection). `rep_pf` (line 433) is literally `Stdlib.Lists.repeat` (dead reimplementation).

**Smells:**
- **D1 (P3, headline):** "multi-cycle step state machine" is a MISNOMER — no
  state register, no transition, no trajectory, no clock. The "multi-cycle"
  content is entirely the scalar `step_cycles`.
- **D2 (M2, dead params):** `step_transfer_sizes`/`step_transfer_cycle_list`/
  `step_cycles` carry `(t1 t2 : nat)` that are NEVER USED (sizes come from
  `agent_dims_default M (ap_va1 c)`). `rd_update_stack (A)(cfg)` — `A`,`cfg`
  UNUSED. `new_active_pairs (A)(cfg)` — `A`,`cfg` UNUSED.
- **D3 (duplication, structural):** the field-preservation matrix (section 13,
  lines 2096–2428 + types section 2929–3167) re-proves "operation X threads
  field Y through unchanged" for every (operation × region) pair. A single
  general locality fact would collapse most of it.
- **D4 (duplication):** four near-identical `reduce_step_pres_*` proofs each
  redo the ENTIRE five-phase `destruct` of `reduce_step` (~15-case split ×4).
  `reduce_step_invariants` just calls all four.
- **D5 (duplication):** `fresh_end_aux`/`fresh_end` and `fresh_end_excl_aux`/
  `fresh_end_excl` are near-duplicates (the `_excl` adds one guard).
- **D6 (vestigial dep):** header claims a `Bram`/`mem_update` dependency, but
  `mem_update` is never DRIVEN — only UNFOLDED in one proof (lines 967–968).
  Near-vestigial import.
- **D7 (minor):** `reduce_step_total` is a no-op totality (any total Definition
  is trivially total) — a placeholder for a real termination/progress statement
  (A10). `INet.Net` imported but no symbol referenced (vestigial).
- **D8 (positive):** A1 satisfied at the logical level (all phases pure total
  fns); the `Hstip : st = st_in_progress P n0` precondition is correctly
  encoded as a hypothesis in `reduce_step_oom_status`/`no_reduction`.

**Dependents:** `Schedule.v` ONLY (consumes the cycle-accounting API, NOT
`reduce_step` itself). No other `.v` imports Datapath. Layer: `Rtl` ←
`Bram`/`Channel` ← `Memory`/`Control` ← `Datapath` ← `Schedule`.

---

## 5. `src/Arch/Memory.v` (6351 ln) — 100% LOGICAL STATE LAYER (largest file)

**Bottom line:** the RTL memory layout + bit encoding + allocators. **Every
definition is an instantaneous total function over the `Memory` bundle** — no
per-cycle state, no PortOp, no read latency. The per-cycle layer is `Bram.v`
(imported only for `mem`/`mem_update`). The redesign is a *LIFT* of Memory's
managers into Bram's PortOp/waveform world, NOT a rewrite of the bit/encoding
core.

**Public API (119 items: 68 defs/records/fixpoints + 51 lemmas):**
- Bit stream: `mem_bit`, `bits_get`, `set_stream_bit`, `bits_set` (inverse of `bits_get`, `bits_set_get`).
- Agent encoding: `Record EncParams := mkEncParams { ep_n; ep_p; ep_l }`; `ep_b P := 1 + ep_n + ep_l + ep_p`; `Record port_field P := mkPortField { pf_flag : bool; pf_type : nat; pf_addr : nat; pf_port : nat }`; `valid_pf`; offsets `pf_flag_off=0`, `pf_type_off=1`, `pf_addr_off=1+n`, `pf_port_off=1+n+l`; `pack_pf`/`unpack_pf` (mutual inverses); `agent_bits P k r := k + (r+1)*ep_b`; `agent_words P W k r := ceil(agent_bits/W)`; `agent_payload`, `agent_pf`, `ref_type`.
- Layout: `Record Layout := mkLayout { in_depth; in_word_width; status_words; ap_depth; wires_depth; types_depth }`; `in_area_len L := in_depth - status_words`; `Record ap_cell P := mkApCell { ap_va1; ap_va2; ap_hint }`; `Record wire_entry P := mkWireEntry { we_a; we_b }`; `Record type_entry P := mkTypeEntry { te_addr; te_type }`.
- **The bundle:** `Record Memory (P)(L) := mkMemory { mem_in : mem nat; mem_ap : mem (ap_cell P); mem_wires : mem (wire_entry P); mem_types : mem (type_entry P); in_alloc : list (nat*nat*nat); in_free : list (nat*nat); wires_free : list nat; types_free : list nat; ap_height : nat }.`
- Writers: `agent_write M s k r pl pfs` (payload + port fields into `mem_in` only); `pf_rewrite M s k r j pf` (one port field in place).
- IN allocator: `in_alloc_ranges`, `in_range`, `overlap`, `ranges_disjoint`, `ranges_sum`, `in_wf` (in-range ∧ disjoint ∧ coverage), `in_full`, `list_elemb`/`list_remove`, `alloc_search`, `alloc_in` (first-fit), `dealloc_in` (no coalescing), `oom_in_iff_full`.
- Wires/types allocators: `inb_nat`, `wires_wf`/`wires_full`/`alloc_wires`/`dealloc_wires`, `types_wf`/`types_full`/`alloc_types`/`dealloc_types`.
- Type recovery: `type_slot_check`, `type_table_scan`, `type_table_lookup`, `in_port_fields`, `agent_type_search`, `agent_type` (= port-field scan ∪ type-table lookup).
- AP OOM unit: `ap_full`, `oom_ap`, `ap_height_sane` (push/pop deferred to Control).
- Wires normalization: `wires_region_entries`/`_ends`, `wires_region_wf`, `wires_write`, `wires_region_wf_matches_math`.
- `fresh_memory` (initial state).

**THE FOUR REGIONS (all instantaneous total fns):**
1. **IN region** `mem_in : mem nat` — word-aligned stream of `W`-bit words; words `0..status_words-1` = reserved status prefix (NOT modelled here); words `status_words..in_depth-1` = agent area. Managers: `alloc_in` (first-fit over `in_free`), `dealloc_in` (no coalescing), `agent_write`, `pf_rewrite`. Invariant `in_wf`.
2. **Active-pairs** `mem_ap : mem (ap_cell P)` — LIFO stack over words `1..ap_depth-1` (word 0 = reserved head); capacity `ap_capacity = ap_depth - 1`; height = separate field `ap_height`. NO push/pop here (deferred to Control). Only `oom_ap`/`ap_full`/`ap_height_sane`.
3. **Wires** `mem_wires : mem (wire_entry P)` — fixed-size `wires_depth` slots, free-slot list `wires_free`. `alloc_wires`/`dealloc_wires`/`wires_write`. Invariants `wires_wf`/`wires_region_wf`.
4. **Types** `mem_types : mem (type_entry P)` — fixed-size `types_depth` slots, free-slot list `types_free`. `alloc_types`/`dealloc_types`/`type_table_lookup`. Invariant `types_wf`.

**PORT ENCODING — CRITICAL for #30:** the encoding is **COMPLETELY UNIFORM/SYMMETRIC** across all `r+1` ports. `agent_pf m W P k a j` uses the IDENTICAL formula `bits_get m W (a*W + k + j*ep_b P) (ep_b P)` for EVERY `j` including `j=0`. **The main port (port 0) currently stores the FULL quadruple `(pf_flag, pf_type, pf_addr, pf_port)`** — same `ep_b = 1+n+l+p`-bit layout as every aux port. NOTHING special-cases port 0. #30's asymmetry does NOT exist yet; introducing it requires per-index-dependent widths/layouts in `agent_pf`/`agent_write`/`write_pfs_from`/`agent_bits`/`agent_words`.

**Local helpers (85):** ~30 GENERIC (Util.v candidates), ~12 of them STDLIB-DUP (`pow2_pos`, `pow2_neq_0`, `pow2_ge_1`, `mod_lt`, `mul_lt_mono`, `mul_lt_cancel`, `even_2_1pn`, `even_2_1pnl`, `In_decomp_app`, `In_app2`, `range_lt`≈`Nat.range`, `inb_nat`≈`list_elemb`). ~55 DOMAIN-specific.

**Smells:**
- **M1 (P3, VIOLATED):** duplicate section banner `Agent-level write
  primitives` at lines 1680 AND 2147 (the first does NOT contain the write
  primitives — it holds local write-fold helpers + sizing lemmas). Stale module
  header (omits wires-normalization, type-recovery, AP-OOM sections).
- **M2 (dead public API, verified by grep):** `valid_payload` (never used),
  `pf_flag_off`/`pf_type_off`/`pf_addr_off` (3 of 4 offsets dead),
  `valid_ap_cell` (never used), `valid_type_entry` (never used), `ref_type`
  (used only by its own `ref_type_sound`; the real path uses
  `agent_type_search`). `agent_payload` not used outside Memory.v.
  `in_port_fields`/`agent_type_search`/`type_table_lookup`/`type_table_scan`/
  `type_slot_check` public but only used internally by `agent_type` (could be
  Local).
- **M3 (over-parameterization):** `alloc_search M k r free` takes whole `M`
  but uses only `in_word_width L` (redundant `M`). `agent_write`/`pf_rewrite`
  take `r` but DON'T use it in their bodies (only in the lemmas).
- **M4 (M2, vacuous):** `ap_capacity_sane` (`ap_depth L >= 1 -> ap_capacity L =
  ap_depth L - 1`) — the equality holds DEFINITIONALLY with no hypothesis; the
  premise is unnecessary.
- **M5 (duplication):** wires ↔ types allocators are near-verbatim mirrors
  (`alloc_wires`/`alloc_types`, `dealloc_wires`/`dealloc_types`, `wires_wf`/
  `types_wf`, `wires_full`/`types_full`, four `*_pres_wf` lemmas copy-paste).
  Could be generalized over a region descriptor.
- **M6 (duplication):** `range_lt` reimplements Stdlib `Nat.range`; `inb_nat`
  reimplements Stdlib `list_elemb`.
- **M7 (boilerplate):** every manager rebuilds the 9-field `Memory` via
  `mkMemory`, copying every untouched field.
- **M8 (code-style):** mis-indented `Local` lemmas at lines 563, 596, 609.
- **M9 (structural, for per-cycle):** the AP stack is a raw `mem (ap_cell P)` +
  separate `ap_height`, LIFO discipline enforced only by an invariant (no
  structural guarantee). The `Memory` bundle mixes four memories with five
  allocator-state fields; each manager rewrites the whole bundle.
- **M10 (positive):** A1 PASS (pure/time-free — correct for a state layer);
  A12 largely satisfied (bit semantics + allocator invariants stated & proved);
  `oom_in_iff_full` is notably general (no `in_wf`, no word-width positivity).

**Dependents:** `Control.v`, `Schedule.v`, `Datapath.v` — Memory is a HUB for
all three concrete Arch modules. Any per-cycle redesign ripples into all three.
