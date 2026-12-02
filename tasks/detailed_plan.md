# Detailed Plan — Phase 0 (#44): Prerequisites (cleanup + encoding)

Task #44 (part of hub #13, the Arch→Rtl migration). Prerequisite hygiene +
encoding subtasks for the explicit per-cycle machine: they reduce the surface
the machine must refine and fix the semantic warts. None builds the machine.

Feature branch: `feature/44-phase0-prerequisites` (from `dev` at `cb5b4db`).

**Subsumes:** this task closes two pre-existing open issues via their subtask
commits — **S0.1 closes #28** (Util.v), **S0.3 closes #30** (asymmetric
encoding). The task's own issue (#44) is closed by the last subtask (S0.5).

**Commit convention:** `<type>(44-S<n>): <subject>`. S0.1's commit additionally
carries a standalone `Closes #28` line; S0.3's carries `Closes #30`; S0.5's
(last) carries `Closes #44`.

## Design reference (self-contained)

Authoritative facts for this task, stated in full so the plan (and the `.v`
rocqdoc it drives) is self-contained. Per the project's documentation standard,
the `.v` rocqdoc comments restate these facts directly and do **not** point to
any external document.

- **Layering (docs/design.md).** `Basics` (leaf) → `INet` (abstract) → `Arch`
  (concrete) → `Correctness`. `INet` never depends on `Arch`. Within `Arch`:
  `Rtl` ← `Bram`/`Channel` ← `Memory`/`Control` ← `Datapath` ← `Schedule`.
  `Util.v` sits at the **bottom** of `Arch` (above `Basics`, below everything
  else in `Arch`) and is **Stdlib-only** (it may `Require Import` Rocq Stdlib
  but no project module).
- **The `Memory` bundle** (`Memory.v`): `Record Memory (P)(L) := mkMemory
  { mem_in : mem nat; mem_ap : mem (ap_cell P); mem_wires : mem (wire_entry P);
  mem_types : mem (type_entry P); in_alloc : list (nat*nat*nat); in_free : list
  (nat*nat); wires_free : list nat; types_free : list nat; ap_height : nat }.`
  Four BRAM regions (IN / active-pairs / wires / types) + five allocator-state
  fields. All managers are instantaneous total functions over the bundle.
- **The agent port-field encoding** (`Memory.v`, the target of S0.3): currently
  **uniform/symmetric** across all `r+1` ports. `ep_b P := 1 + ep_n P + ep_l P
  + ep_p P`; `agent_pf m W P k a j := bits_get m W (a*W + k + j*ep_b P) (ep_b
  P)` for **every** `j` including `j=0`. `pack_pf`/`unpack_pf` are mutual
  inverses over the full quadruple `(pf_flag, pf_type, pf_addr, pf_port)`.
  Offsets: `pf_flag_off=0`, `pf_type_off=1`, `pf_addr_off=1+n`,
  `pf_port_off=1+n+l`. `agent_bits P k r := k + (r+1)*ep_b`; `agent_words P W
  k r := ceil(agent_bits / W)`.
- **Type recovery** (`Memory.v`): `agent_type M a` recovers the type of the
  agent at address `a` by `agent_type_search` (a scan of all port fields for a
  connected field with `pf_addr = a`) ∪ `type_table_lookup` (scan of the types
  table). This is the ONLY consumer of a main-port `pf_addr` (the reason #30
  must preserve type recovery).
- **The BRAM core** (`Bram.v`): `mem_at D m0 ops := unfold m0 (apply_ops …)
  ops` (the one unfolding). `read_data D m0 ops p` is a `reg_init`-based
  waveform: `read_data … 0 = Some (m0 0)` (**the reset quirk** — contents of
  address 0, independent of the read address), `read_data … (S k) = Some
  (mem_at … k (po_raddr op))` (read issued at `k` valid at `k+1`, read-old).
  `apply_ops` folds a list of port ops with **later entries overriding earlier**
  (the conflict/priority rule). `read_data_at` (multi-domain, actor-indexed)
  currently has **no** latency register — it returns the pre-register sample,
  one cycle ahead of `read_data`.
- **Guardrails (docs/principles-arch.md).** A1 (combinational cores pure and
  time-free), A9 (latency is an explicit register, not hidden), A12 (conflict
  resolution characterized), M1 (an encoding ships with its equivalence), M2
  (no dead / vacuous / over-strong code). A hit on a smell is a blocking
  finding.

## Ordering and dependencies

Execution order (strictly sequential, one fresh subagent each):
**S0.1 → S0.2 → S0.3 → S0.4 → S0.5.**
- S0.2 depends on S0.1 (the `Schedule.v` generic helpers move to `Util.v`
  before `Schedule.v` is removed).
- S0.3 depends on S0.1 (uses the shared helpers).
- S0.4, S0.5 are independent (touch only `Bram.v`).
- S0.3 is the **highest-risk** subtask (it changes the encoding the whole
  machine relies on); it is placed after the cleanup so it works on a reduced
  surface.

---

### S0.1: Extract `src/Arch/Util.v` (#28) [done] (23d0a9f)

**Code:** New file `src/Arch/Util.v` (module `LamaGraph.Arch.Util`,
Stdlib-only). Move **Group A** generic nat/bit/list helpers into it (public).
Delete **Group B** (Stdlib duplicates) from their home modules, replacing uses
with the Stdlib lemma. Keep **Group C** local (domain-specific). Edit
`Memory.v`, `Datapath.v`, `Schedule.v`, `Channel.v` to `Require Import
LamaGraph.Arch.Util.` and drop the moved/deleted helpers.

- **Group A (move to `Util.v`):** `no_carry`, `div2_lt`, `div2_add_double`,
  `testbit_lt`, `testbit_add_pow`, `testbit_add_pow_low`, `add_mul_lt`,
  `mod_mod_pow2`, `div_mod_shift`, `NoDup_app_disjoint`, `range_lt` (+
  `range_lt_length`/`range_lt_bound`/`range_lt_nodup`/`range_lt_In`), `inb_nat`
  (+ `inb_nat_In`), `list_elemb` (+ `list_elemb_pair`), `list_remove` (+
  `list_remove_In` + `list_remove_self_later`). (Locate each by name across the
  four modules; some are `Local`, some public.)
- **Group B (delete, use Stdlib):** `div_mul_le`→`Nat.Div0.mul_div_le`,
  `pow2_pos`→`Nat.pow_lower_bound` (duplicated in Datapath+Memory),
  `pow2_neq_0`→`Nat.pow_nonzero`, `mod_lt`→`Nat.mod_upper_bound`,
  `mul_lt_mono`/`mul_lt_cancel`→`Nat.mul_lt_mono_pos_l`,
  `div_lt_mul`→`Nat.Div0.div_lt_upper_bound`, `mod_split`→`Nat.Div0.mod_mul_r`,
  `mod_pow_add`/`mod_pow_add2`→`Nat.mod_add`+`Nat.mod_small`,
  `xorb_false_r`→`Bool.xorb_false_r`, `even_2_1pn`/`even_2_1pnl`/
  `odd_double_false`→`Nat.even_mul`+`Nat.even_2`, `mod2_testbit`→`Nat.bit0_mod`,
  `In_decomp_app`/`In_app`/`In_app2`→`in_app_or`/`in_or_app`/`in_app_iff`,
  `list_remove_In`→`filter_In`, `rep_pf`→`Lists.repeat` (Datapath, a dead
  reimplementation).
- **Group C (keep local):** `kw_lt_size`, `min_identity`, `rx_reconstruct_inv`,
  `pack_form`/`pack_form2`/`testbit0_of_pack`, `agent_bits_pos`,
  `map_list_remove_sum`, the interval-lemma family (`overlap_sym`/
  `ranges_disjoint_app(_split)`/`ranges_disjoint_In`/`ranges_sum_app`).

**Tests:** none — pure refactoring (the moved lemmas must still check; the
Stdlib replacements must type-check at every use site).

**Docs:** rocqdoc header on `Util.v` stating its purpose (shared generic
nat/bit/list facts for the `Arch` layer, Stdlib-only, bottom of the layer) and
the move/delete/keep policy (Group A/B/C). Update any module header that
mentioned the now-moved helpers.

**Spec:**
- `Util.v` is Stdlib-only: it may `Require Import` Rocq Stdlib (`Nat`, `Lists`,
  `Bool`, `Peano`, …) but **no** project module (`LamaGraph.*`).
- Each Group A lemma moves **verbatim** (statement + proof) into `Util.v`, made
  public. Its home module drops the local copy and uses the `Util` version.
- Each Group B lemma is **deleted**; every use site is rewritten to the named
  Stdlib lemma. If a use site needs a small adapter (e.g. argument reordering),
  add a one-line `Util` wrapper rather than re-proving.
- Group C stays where it is (local, domain-specific).
- The `Schedule.v` generic helpers (`Forall_map_pos`, `list_sum_firstn_le`,
  `transfer_start_sum`, `firstn_nil`, `transfer_start_le_sum`,
  `transfer_start_const`, `transfer_start_step`, `nth_pos`,
  `transfer_start_strict`, `list_sum_map_app`) and the `transfer_start`
  prefix-sum are Group A: move them to `Util.v` (S0.2 will then remove
  `Schedule.v`).
- After the change, **no duplicate generic fact** remains: a repo-wide grep for
  each moved/deleted name finds it in exactly one place (`Util.v`) or nowhere.
- `dune build` green. Theories-mode dune auto-discovers `Util.v`; the
  `Require Import LamaGraph.Arch.Util.` in the four consumers establishes the
  compile order.

---

### S0.2: Remove dead code [done] (aa21a48)

**Code:**
- **Delete `src/Arch/Schedule.v`** (orphan — nothing imports it; its generic
  helpers moved to `Util.v` in S0.1). Remove it from the build (theories-mode
  dune picks up deletion automatically).
- **`Memory.v` dead public API:** delete `valid_payload`, `pf_flag_off`,
  `pf_type_off`, `pf_addr_off` (3 of 4 offsets; keep `pf_port_off` if used —
  verify by grep), `valid_ap_cell`, `valid_type_entry`, `ref_type` +
  `ref_type_sound`. (If S0.3 will redefine offsets, coordinate: delete only
  what is dead *and* not re-introduced by S0.3 — see the S0.3 note.)
- **`Channel.v` low-value lemmas:** delete `chan_dir_cases`,
  `transfer_cycles_sane`, `tx_start`, `tx_stop`, `tx_data_quiet`.
- **`Datapath.v` vestigial deps:** drop the `Bram`/`mem_update` import if
  `mem_update` is no longer referenced after S0.1 (verify by grep; it was only
  unfolded in one proof); drop the `INet.Net` import if no symbol is
  referenced.

**Tests:** none — pure deletion (build must stay green; no dangling references).

**Docs:** update module headers that referenced the removed items; `rocqdoc`
must render (no broken intra-doc links).

**Spec:**
- Before deleting each item, **verify by repo-wide grep** that it has zero
  remaining references (the analysis in the task is the starting point, but the
  code is the source of truth — re-verify on the current tree).
- Deleting `Schedule.v`: confirm nothing `Require`/`Import`s it (grep for
  `Schedule` across `src/`). Its `step_phase`/`step_schedule`/`step_dom` etc.
  are all orphan.
- Do **not** remove the inert `ch_dir` field here (that is S1.2 / DECIDE-1, a
  Phase 1 decision) — only the low-value *lemmas* listed above.
- `dune build` green; `rocqdoc` renders.

---

### S0.3: #30 asymmetric port-field encoding [done] (f014e47)

**Code:** In `Memory.v`, make the IN-region agent encoding **asymmetric**:
- `ep_b_main P := 1 + ep_n P` (main port, j=0: `pf_flag` + `pf_type` only).
- `ep_b_aux P := 1 + ep_n P + ep_l P + ep_p P` (aux ports, j≥1: full quadruple;
  = the old `ep_b`).
- `agent_bits P k r := k + ep_b_main P + r * ep_b_aux P` (was `k + (r+1)*ep_b`).
- `agent_words P W k r := ceil(agent_bits P k r / W)` (follows).
- `agent_pf m W P k a j`: **per-index-dependent** — for `j=0` read `ep_b_main`
  bits at offset `a*W + k`; for `j≥1` read `ep_b_aux` bits at offset `a*W + k
  + ep_b_main P + (j-1)*ep_b_aux P`.
- `agent_write` / `write_pfs_from`: write main port as `(pf_flag, pf_type)`,
  aux ports as the full quadruple.
- `pack_pf`/`unpack_pf` → **main/aux variants**: `pack_pf_main`/`unpack_pf_main`
  (over `(pf_flag, pf_type)`, width `1+n`) and `pack_pf_aux`/`unpack_pf_aux`
  (over the quadruple, width `1+n+l+p`).
- `valid_pf` → main/aux variants (main: `pf_type < 2^n`; aux: the existing
  quadruple bounds).
- `in_wf`: update the bit-budget/coverage arithmetic for the asymmetric widths.
- **Two-case type recovery** (the new proof obligation, DECIDE-7): rewrite
  `agent_type_search` / `agent_type` so type recovery is:
  1. **Common case:** address-keyed scan over **AUX fields only** (a main port
     no longer carries `pf_addr`, so only aux fields can reference an address).
  2. **Residual case:** a main port wired to another agent's aux port (so the
     pair is not an active pair) with the target referenced only through that
     main-port field — resolve via the active-pair partner / `ap_hint` when it
     is a redex endpoint, else via the `pf_type` **retained** in the referencing
     main-port field.

**Tests:**
- Round-trip: `unpack_pf_main (pack_pf_main …) = …` and `unpack_pf_aux
  (pack_pf_aux …) = …` (both directions, both variants).
- **Sizing lemma:** the IN region shrinks by `N·(l+p)` bits vs. the old
  symmetric encoding (relate `agent_bits` new vs. old for `r` aux ports).
- **Equivalence (M1):** on the dataflow the encoding serves (the rewrite reads
  aux-port fields of the two LHS agents; type recovery), the asymmetric
  encoding is equivalent to the old symmetric one — i.e. `agent_type` (new) =
  `agent_type` (old) on well-formed memories, and the aux-port fields read by
  the splice are unchanged.
- The two-case type-recovery lemma (common + residual).

**Docs:** rocqdoc on the encoding section stating the asymmetric layout (the
main/aux width table), WHY the main-port `pf_addr`/`pf_port` are dropped (dead
weight for the rewrite dataflow; addresses live in the `ap_cell`), and the
two-case type-recovery rationale. Update the `Memory.v` module header (it is
stale — GI-8f).

**Spec:**
- The main port (j=0) stores **only** `(pf_flag, pf_type)`; the aux ports (j≥1)
  store the full `(pf_flag, pf_type, pf_addr, pf_port)`.
- `pf_type` is **retained** on the main port (needed for the residual type-
  recovery case).
- The splice dataflow is unaffected: `raw_splice`/phase-4 rewiring reads only
  AUX-port fields of the LHS agents (a main port is never a boundary port; the
  main–main link is removed, not rewired).
- `agent_type` must remain correct (this is the load-bearing equivalence — the
  reducer's phase-2 `rd_load_agents` depends on it).
- Coordinate with S0.2: if S0.2 deleted `pf_flag_off`/`pf_type_off`/
  `pf_addr_off`, this subtask re-introduces the per-index offsets it needs
  (main vs. aux). The offsets become per-index-dependent, not four global
  constants.
- `dune build` green; the round-trip, sizing, equivalence, and two-case
  type-recovery lemmas all check. **This is the highest-risk subtask** — prove
  the equivalence (M1) carefully; the residual case is the tricky part.

---

### S0.4: Resolve the BRAM read-data reset + `read_data_at` A9 inconsistency

**Code:** In `Bram.v`:
- **Reset quirk (DECIDE-11, GI-4/B8):** change `read_data`'s cycle-0 reset from
  `Some (m0 0)` to the **uniform sample** `Some (m0 (po_raddr (ops 0)))` (the
  contents of the port's actual read address at the initial memory). (Alternative
  `None` at cycle 0 is acceptable if it simplifies the theorems — pick one and
  record the decision in the rocqdoc.)
- **`read_data_at` A9 (GI-8r/B1):** make the multi-domain `read_data_at`
  `reg_init`-based (an explicit latency register), consistent with `read_data`.
  This shifts the multi-domain read-data theorems by **one global step** —
  update `storage_domain`, `domain_crossing`, `preservation`, and any
  `read_data_at`-referencing lemma to the registered timing.

**Tests:**
- The single-port storage theorems still hold under the new reset
  (`storage_single_port`, `write_effect`, `no_write_stability`, …).
- The multi-domain theorems hold under the registered `read_data_at` (shifted
  by one global step).
- The single-port equivalence (D3, the rewrite-equivalence that originally
  preserved the quirk) is re-checked — if D3 depended on the `m0 0` reset,
  update it to the uniform sample and re-prove.

**Docs:** rocqdoc on `read_data`/`read_data_at` stating the reset semantics
(uniform sample, and WHY — a clean design makes the reset the actual read
address, not an accident) and the registered timing of `read_data_at` (A9:
latency is an explicit register). Record the DECIDE-11 choice.

**Spec:**
- `read_data … 0 = Some (m0 (po_raddr (ops 0)))` (uniform sample); `read_data
  … (S k) = Some (mem_at … k (po_raddr op))` (unchanged).
- `read_data_at` gains a `reg_init`-based latency register so its timing
  convention matches `read_data` (registered, not the pre-register sample).
- All storage theorems re-proved under the new conventions; no `Admitted`.
- `dune build` green.

---

### S0.5: Add the `conflict_resolution` lemma (A12)

**Code:** In `Bram.v`, add a `conflict_resolution` lemma characterizing the
observable outcome of a same-cycle same-address write conflict under
`apply_ops`'s "later entry overrides earlier" rule.

**Tests:** the lemma checks (build green).

**Docs:** rocqdoc on the lemma stating the priority rule (later-in-list wins)
and that this is the A12 "conflict resolution" characterization (the storage
theorems exclude conflicts via preconditions; this lemma states what happens
when they are not excluded).

**Spec:**
- Statement shape (adapt to the actual `apply_ops`/`mem_at` signatures): if a
  list of port ops contains two writes to the same address `N` at the same
  cycle — an earlier op writing `v` and a later op writing `w'` with `w' ≠ v` —
  then the memory at the next cycle has `mem (N) = w'` (the later write wins).
- More generally: the observable value at `N` after the cycle is the value
  written by the **last** op in the list that writes `N` (or the prior value if
  none writes `N`).
- This closes the A12 gap (GI-8s/B2): conflict resolution is implemented by
  `apply_ops` but was previously only documented, not characterized by a
  theorem.
- `dune build` green. **This is the last subtask** — its commit carries
  `Closes #44`.
