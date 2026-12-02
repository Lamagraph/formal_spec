# 00 — Context & Task Framing

## Task (verbatim, user)
> https://github.com/Lamagraph/formal_spec/issues/38 complete . Design step-by-step
> migration of existing arch code to created basic primitives. Deep refactoring
> needed. List all design details that should be discussed, clarified or
> redesigned. Do not use current implementation as a rails. Do not try to migrate
> current implementation on new basics. We need new clean strong design. Note that
> current implementation may contains issues. Eg. #28 or #30. Incorporate these
> into your analysis. Log all into temporary files to prevent missing. Do not
> modify code. Your goal is to develop strong design and step-by-step migration.

## Interpretation
- #38 (Hub B) is COMPLETE: `Channel.v`/`Bram.v`/`Datapath.v` restructured on the
  `Rtl` primitives (S1–S5 done, commits d184970/60c829c/9da0fb4/b4ffd66/dada777).
- The user now wants the NEXT design step: a **clean, strong** migration of the
  whole `Arch` layer onto the `Rtl` primitives — a **deep refactoring**, NOT a
  mechanical port of the current `reduce_step` onto the primitives.
- Deliverables: (1) a strong clean target design; (2) a step-by-step migration
  plan; (3) a full list of design details to discuss/clarify/redesign; (4)
  incorporate #28 + #30 + other known issues; (5) log everything to temp files;
  (6) DO NOT modify code.

## The central structural problem (from docs/explicit-datapath-machine.md)
The `Arch` layer is **two disconnected layers** joined only by a scalar cycle-count:
- **Layer 1 — per-cycle primitives (proved, but DEAD w.r.t. the machine):**
  `Bram.v` (PortOp/step_mem/read_data/mem_at, dual-port, multi-domain),
  `Channel.v` (tx/rx FSMs, tx_signals/rx_reconstruct, transfer_correct),
  `ClockDomain.v` (time embedding).
- **Layer 2 — the logical machine (`reduce_step`):** a single total function
  composing five INSTANTANEOUS phases over the logical `Memory` bundle. Reads/writes
  memory with ZERO latency. The `Channel` param is used ONLY for the scalar count
  `step_cycles = Σ transfer_cycles ch size_i`.
- **Gap:** no reducer↔channel↔memory datapath; "cycle-accurate/precise" currently
  means only "the step's cycle count = sum of protocol costs" — there is NO
  per-cycle machine trajectory. B5's per-cycle properties (Progress, Status
  stability, No-in-flight-at-success) are NOT stateable in their intended form.

## The Rtl primitives (Hub A, #33 — the "basic primitives" to migrate onto)
`src/Arch/Rtl.v` (464 ln), bottom of the Arch layer, depends only on ClockDomain:
- **Waveform algebra:** `sig A := nat -> A`, `sig_const`, `sig_map`, `sig_zip`,
  `sig_fst`, `sig_snd` (+ laws).
- **Sequential core:** `unfold a0 next s k` (THE one sequential primitive, A2/A3);
  `reg_init a0 s` (1-cycle delay = unfold with next=_ x=>x); `reg_en a0 en s`
  (gated register). Laws: unfold_0/unfold_step/unfold_fixed_point/reg_init_spec/
  reg_init_map/reg_init_const/reg_en_0/reg_en_spec.
- **FSM primitives:** `Fsm St I` (fsm_init, fsm_next), `fsm_at f i` (= unfold);
  `Mealy St I O` (mealy_fsm, mealy_out : St->I->O), `mealy_at m i : sig (St*O)`;
  `Moore St I O` (moore_obs : St->O), `moore_at`. Laws: fsm_at_0/fsm_at_step/
  mealy_at_state/mealy_at_out/moore_at_state/moore_at_out.
- **Clock-domain placement:** `Actor A` (ac_domain : ClockDomain, ac_sig : nat->A),
  `actor_at a g : option A`, `sig_gated dom dflt s`. Laws: actor_at_some/none,
  sig_gated_tick/off.

## Known issues to incorporate
- **#28 (open, backlog):** ~30 generic nat/bit/list helpers buried as `Local`
  lemmas in Memory.v/Datapath.v; several duplicate Stdlib lemmas (one with a WRONG
  in-code comment claiming Stdlib has no such lemma). Wants a shared
  `src/Arch/Util.v` (bottom of Arch, Stdlib-only). Groups: A (move to Util),
  B (delete in favor of Stdlib), C (keep local, domain-specific).
- **#30 (open, backlog):** asymmetric port-field encoding — main port (port 0)
  currently stores the full quadruple (pf_flag,pf_type,pf_addr,pf_port) = ep_b bits;
  the main-port addr/port are DEAD WEIGHT for the rewrite dataflow (splice only
  reads aux-port fields; active-pair addrs live in ap_cell). Only consumer of
  main-port pf_addr is type recovery (agent_type). Proposal: main port =
  (pf_flag,pf_type) [1+n bits], aux port = (pf_flag,pf_type,pf_addr,pf_port)
  [1+n+l+p bits]. At l=64,n=8,p=4: main field 77→9 bits (−88%). New proof
  obligation: two-case type recovery (address-keyed scan over aux fields +
  fallback via main-port pf_type / active-pair partner).
- **Two-layer gap** (above) — the master issue this redesign must close.

## Design guardrails (the bar the new design must meet)
- **principles-arch.md (A1–A13):** A1 combinational pure/time-free; A2 sequential
  only via explicit register unfolding; A3 pure core + thin generic lifting; A4
  clock domains first-class params; A5 domain = precise embedding; A6 CDC explicit/
  isolated; A7 component = waveform→waveform; A8 interfaces are waveforms; A9 all
  state incl latency explicit; A10 quiescence/progress/termination = state
  predicates; A11 cycle-accuracy = proved trajectory property; A12 memory semantics
  stated+proved; A13 protocols as signal waveforms, proved correct.
- **principles-project.md (P1–P3):** P1 concrete refines abstract, proved; P2 every
  decision recorded before impl; P3 a model's claims must match its structure
  (naming a big-step fn a "state machine" is a DEFECT).
- **principles-math.md (M1–M2):** M1 encoding ships with equivalence to reference;
  M2 statements as general as the task requires.

## Target layout (docs/design.md)
```
src/
├── Basics.v            # leaf
├── INet/               # abstract semantics (Agent, Net, Rewrite)
├── Arch/
│   ├── ClockDomain.v   # clock-domain time abstraction
│   ├── Rtl.v           # generic RTL primitives (bottom of Arch)
│   ├── Channel.v       # channel abstraction: dir, width, tx/rx FSMs, protocol
│   ├── Bram.v          # BRAM on Rtl: list-based port unification, storage, CDC
│   ├── Memory.v        # net/agent storage (built on Bram)
│   ├── Control.v       # control state and transitions
│   ├── Datapath.v      # the reducer (rule application)
│   └── Schedule.v      # scheduling of redex firing
└── Correctness.v       # Arch execution ≡ INet rewriting
```
Layering: Basics (leaf) → INet → Arch → Correctness. INet never depends on Arch.
Within Arch: Rtl is the bottom; Bram/Channel sit on Rtl; Memory on Bram; etc.

## Open questions (docs/design.md)
- Memory model granularity (per-agent cells vs. packed representation).
- Whether scheduling is specified deterministically or up to a fairness condition.

## File inventory (wc -l)
- src/Basics.v: 23
- src/Arch/ClockDomain.v: 287
- src/Arch/Control.v: 462
- src/Arch/Rtl.v: 464
- src/Arch/Schedule.v: 885
- src/Arch/Bram.v: 1304
- src/Arch/Channel.v: 1486
- src/Arch/Datapath.v: 3308
- src/Arch/Memory.v: 6351
- src/INet/Agent.v: 135, Net.v: 5163, Rewrite.v: 8900
