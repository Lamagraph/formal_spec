# Design

The **what** and **why** of the specification. This page holds design decisions
and the non-trivial constraints that cannot be reconstructed from the `.v`
sources. It is the north star that the `add-theory` skill and the planning
phase align to.

## What we are specifying

A formal specification of an **interaction-nets-based co-processor
(accelerator) architecture**. It has two top-level parts, and the
relationship between them:

1. **The math** — the implementation-detail-free foundations the
   specification and its proofs are built on: any abstract,
   hardware-independent material the development needs. Today its core is the
   formal interaction-net model (agents, rewrite rules, nets, redexes, the
   rewriting relation) — the abstract semantics the hardware must realize —
   but it is not limited to that.
2. **The RTL-like model** — a cycle-accurate and cycle-precise model of the
   concrete co-processor: memory organization, control, datapath, and
   scheduling. These quality properties are proved in the spec, not assumed
   (see the corresponding principle in `AGENTS.md`). This is the
   "implementation" we prove correct.

The central correctness goal is an **equivalence**: executing the RTL-like
model on a net yields the same observable result as applying the abstract
interaction-net rewrite relation. Everything in this repo exists to state and
prove that (and the lemmas that make it tractable).

## Target module layout

This is the intended shape of `src/`. It is a target, not a mandate — the
planning phase decides the exact decomposition per task. Keep the dependency
direction acyclic and pointing downward:

```
src/
├── Basics.v            # shared imports, notations, foundational lemmas (leaf)
├── INet/               # the interaction-net model (abstract semantics)
│   ├── Agent.v         #   interaction systems: arities and rule tables (Rule, System)
│   ├── Net.v           #   the net data model (nets, well-formedness, interfaces, active pairs)
│   ├── NetIso.v        #   the net isomorphism (equality up to renaming)
│   ├── Freshen.v       #   fresh-id minting (fresh_id, freshen_pr, port_ref_eqb)
│   ├── Boundary.v      #   connection/boundary lookup (splice core, stage 1)
│   ├── WireResolve.v   #   wire-endpoint resolution + link dedup (splice core, stage 2)
│   ├── Rewire.v        #   endpoint rewiring (splice core, stage 3)
│   ├── RawSplice.v     #   the raw_splice construction (splice core, stage 4)
│   ├── SpliceLookup.v  #   lookup/label/main-port/rewire-characterization facts
│   ├── RewireValid.v   #   connection-lookup + hand-off-port-uniqueness + rewire-validity
│   ├── RewireInj.v     #   distinct-links / rewire-injectivity facts
│   ├── WireResolveProps.v # wire-component facts + reverse-resolution-chain lemmas
│   ├── WireSeparation.v   # wire-link endpoint-separation + counting helpers
│   ├── ResolveWalk.v      # the t_chain resolution-walk machinery
│   ├── HalfSwap.v        #   the orientation-symmetry / half-swap invariance lemmas
│   ├── Splice.v          #   facade re-exporting the split splice modules
│   ├── SpliceWf.v        #   the well_formed preservation for raw_splice
│   ├── SpliceProps.v     #   the splice preservation laws (links, pairs, labels)
│   ├── Step.v          #   the step relation, its closure, and normal forms
│   ├── Commutation.v   #   the commutation isomorphism witnesses (disjoint pairs)
│   ├── Rewrite.v       #   the raw-splice isomorphism (WIP model-fix, #59 S4)
│   ├── NetSig.v        #   the representation-independent net interface (module type)
│   ├── MakeMath.v      #   the representation-independent math core (functor over NetSig)
│   └── ListNet.v       #   the concrete list instance of NetSig (discharges the laws)
├── LambdaCalculus/     # the (a, d, e) interaction system for the untyped λ-calculus
│   ├── Huet/           #   vendored: Huet's untyped λ-calculus (de Bruijn, confluence + unique NF)
│   ├── Agents.v        #   the (a, d, e) agents + 6 interaction rules, a System of the INet model
│   └── LambdaCalculus.v  #   layer entry point / documentation anchor
├── Arch/               # the co-processor architecture (concrete)
│   ├── ClockDomain.v   #   clock-domain time abstraction (several domains, explicit interleaving)
│   ├── Rtl.v           #   generic RTL primitives: waveforms, the one unfolding, registers, FSMs, clock-domain placement
│   ├── Channel.v       #   the channel abstraction: direction, data width, connectors, tx/rx FSMs, transfer protocol
│   ├── Bram.v          #   BRAM on the Rtl primitives: list-based port unification, storage, domain-crossing correctness
│   ├── Memory.v        #   net/agent storage (built on Bram)
│   ├── Control.v       #   control state and transitions
│   └── Datapath.v      #   the reducer (rule application)
└── Correctness.v       # Arch execution ≡ INet rewriting (the main theorem)
```

Rules of thumb:

- **`Basics` is a leaf.** It must not depend on `INet` or `Arch`.
- **`INet` must not depend on `Arch`.** The model is independent of the
  hardware; correctness is proved *about* the model, not by it.
- **One concern per module.** One module, one function — principle P5 in
  [`principles-project.md`](principles-project.md); split a module when it
  grows past a single responsibility.
- **Names are the API.** A module's exported constants/lemmas are its public
  interface; name them for reuse, not for the local proof that motivated them.

## Standing design decisions

Record decisions here as they are made, so they survive the session that made
them. Format: a short title, the decision, and the *why*. Standing design
guardrails — the rules new designs must satisfy, checked at planning, per
subtask, and at review — live in the design-principles family:
`docs/principles-project.md`, `docs/principles-arch.md`,
`docs/principles-math.md`.

- **Rocq 9.3, dune build.** The prover is Rocq (the Coq project was renamed;
  on opam `coq` is a compatibility metapackage over `rocq-core`/
  `rocq-stdlib`), and the build is dune with the Rocq build language
  (`(using rocq …)` in `dune-project`, `rocq.theory` stanzas per directory).
  dune 3.24+ removed the old Coq build language, so a Coq 8.20.1 + dune
  combination is no longer viable; dune also provides native docs
  (`dune build @doc`), `.expected`-file testing, and IDE project files.
  Sources use `From Stdlib` (`From Coq` is deprecated since Rocq 9.0), and
  theory stanzas declare `(theories Stdlib)` because dune adds Corelib
  implicitly but not Stdlib.
- **Proofs are the tests.** We do not maintain a separate unit-test suite for
  theorems; a checked proof is the verification. QuickChick and extraction
  tests are used for *definitions* where random/empirical checking adds value
  (see `docs/developer.md`).

- **INet encoding (task #9).** The interaction-net model is encoded as
  `Net A = { nt_agents : list (nat * A); nt_links : list (port_ref * port_ref) }`
  — agents and links as *separate* data (faithful to the graph definition; no
  symmetry invariant), with `port_ref = nat * nat` (agent id, port number; port
  `0` = main, `1..n` = aux for arity `n`). A `well_formed A Ar N` predicate
  enforces unique agent ids, links referencing in-range ports of existing
  agents, port-injectivity, and distinct link ends. The model is
  **wire-free**: there is no standalone wire object; the connections a
  rewrite introduces among the RHS's agents are expressed through the
  rule's RHS interface (`ru_iface`). Nets are compared **up to
  renaming** via an explicit isomorphism `net_iso` (a label- and link-preserving
  bijection on agents); `step` is defined modulo `net_iso` and every theorem is
  stated modulo it, so the hard commutation lemma is an *isomorphism to
  exhibit* (no canonicalization function). The label type `A : Type`, the arity
  function `Ar : A -> nat`, and the rule table are parameters: every theorem is
  `forall (A : Type) (S : System A), …`. As of #69 the math layer (trichotomy +
  confluence) is **representation-independent**: proved over the `NetSig`
  interface (`MakeMath.v`) and instantiated by the concrete list instance
  (`ListNet.v`) — see the "Representation-independent math layer" decision below.
- **Library survey (task #9).** Per "adopt, don't reinvent", no existing
  Rocq/Coq interaction-net formalization was found, so the model is built on
  **Stdlib only** (no new opam dependencies): `ReflTransCl` (`→*`),
  `Relations.Relation_Definitions`, `Classes.RelationalClasses` (`net_iso`),
  `Lists.Permutation` (commutation), `Perm.Perm` (iso witnesses), and
  `Arith`/`micromega` (port-index arithmetic). Heavy candidates (category-theory
  libraries for adhesive categories, and the CoLoR libraries for interaction
  nets) were surveyed and rejected: none models nets *up to renaming* with an
  explicit isomorphism, and adopting one would drag in a dependency for a small,
  self-contained model. Adhesive-category semantics and CoLoR are cited as
  related work, not dependencies.
- **Strong confluence + unique NFs (task #9).** The key structural fact is that
  any two active pairs in a well-formed net are **disjoint** (an active pair
  joins two agents by their *main* ports, and each agent has exactly one main
  port). Hence reducing one pair preserves every other active pair, and two
  reductions at disjoint pairs commute (up to renaming). This yields the
  one-step diamond, then confluence, then unique normal forms, for
  **general rules** (RHS may contain active pairs). The swapped-orientation
  subcase (firing `(a,b)` vs `(b,a)` of a same-label rule) is joinable under the
  `orientation_symmetric` condition (the two splices are isomorphic) — strictly
  weaker than `distinct_lhs`, and satisfied by the λ-calculus (its `δ⊗δ` rule's
  RHS is symmetric under swapping the two interface halves).
- **Representation-independent math layer (tasks #69, #91).** The INet math is
  split into a representation-independent core and a concrete instance.
  `NetSig.v` is a module type carrying the structural predicates, the operations
  (`splice`, `step`), and the LAWS. As of #91 (Refined Option B), the interface
  carries an **abstract splice-block decomposition** (`Block`, `splice_decomp`,
  `splice_combine`, `splice_is_decomp`, `carries`, `splice_block_iso`,
  `commutation_blocks_correspond`) plus basic iso-preservation axioms
  (`splice_iso_compat`, `net_iso_pres_active_pair`, `net_iso_pres_fires`,
  `is_active_pair_has_agents`). The former high-level axioms `step_commuting`
  and `step_iso_compat_l` are **DERIVED** in `MakeMath` from these basic facts;
  `splice_pres_fires` remains a basic locality axiom. `MakeMath.v` is the math
  FUNCTOR over a `NetSig` instance: it proves the trichotomy, the derived
  `step_commuting` / `step_iso_compat_l`, and the three confluence theorems
  (one-step diamond, confluence, unique normal forms) using ONLY the `M` laws —
  it never references lists, `Nat.eqb`, or any concrete encoding. `ListNet.v`
  is the concrete LIST instance of `NetSig`: it assembles the split concrete
  modules (Net, Agent, NetIso, Freshen, Splice, SpliceProps, Commutation, Step)
  and discharges each law by `exact`-ing the concrete lemma (the block
  decomposition is wired with `Block := list (nat * P.A) * list (port_ref *
  port_ref)`; `splice_block_iso` is proved; `commutation_blocks_correspond` is
  admitted pending the discharge of `sc_wl_block` in S14/S15). *Why:* the math
  theorems are proved once, over the interface, and any future representation
  reuses them by instantiating `MakeMath` — the proof content is decoupled from
  the encoding. **The three confluence theorems are now PROVED** (B.2b): the
  one-step diamond, confluence, and unique normal forms hold over the interface,
  with the swapped-orientation subcase discharged by `orientation_symmetric_swap`
  (splicing a symmetric-LHS rule at `(a,b)` is isomorphic to splicing at
  `(b,a)`), proved concretely in `ListNet.v` via the σ-invariance of the splice
  machinery. *Option C (end goal):* expose the full splice mechanics (the rewire
  operation + the commutation renaming) and *construct* the isomorphism
  explicitly in `MakeMath`. Option B is the stepping stone. *Functor shape:*
  `ListNet` is a functor over a parameter module `NetParam` (packaging
  `A : Type` + `S : System A`), because Coq modules cannot be parameterized by
  values (`Module ListNet (A : Type) (S : System A)` is ill-formed) and cannot
  live in a Section.
- **Normalizable ⇒ SN is an open conjecture (task #9).** That normalizable
  nets are strongly normalizable is *not* proved. It is
  false for the general model (the λ/Ω loop needs duplication, a same-label
  LHS), and under the `pair_free_rhs` restriction it is believed true but
  unproved: an executable model found no counterexample in 30,000 randomized
  iterations, and the only diverging constructions are "pump"-like self-
  sustaining cycles that are immortal (hence not normalizable). The proof is
  stuck on a global argument (infinite sequence ⇒ pump; normalizable ⇒ no pump)
  that a net-local well-founded measure cannot supply. Recorded as a conjecture;
  not part of the delivered result.
- **Untyped-first λ-calculus layer (task #67).** The lambda / interaction-net
  round trip is developed **untyped first**. The layer's foundation is the
  vendored Huet untyped lambda calculus (`src/LambdaCalculus/Huet/`, from
  `rocq-archive/lambda`): a self-contained development of the syntax,
  reduction, and meta-theory (confluence / Church–Rosser, hence unique normal
  forms) in **de Bruijn indices**. On top of it, `src/LambdaCalculus/Agents.v`
  instantiates the abstract INet model with the **(a, d, e)** agent system
  (constructor / duplicator / eraser) and its six interaction rules, packaged
  as a `System lam_agent` whose validity (`lam_system_valid`) is proved. *Why
  untyped first:* the untyped calculus is the minimal setting in which the
  (a, d, e) interaction system is complete and confluent, and it is what the
  interaction-net encoding targets. The **typed** tier (simple types, subject
  reduction) is **deferred** pending a mathcomp-based development: the typed
  meta-theory leans on algebraic structure that mathcomp supplies more
  ergonomically than the current Stdlib-only stack.
- **BRAM + clock-domain model (task #12).** The first RTL-like (concrete) layer
  is a dual-port BRAM (`src/Arch/Bram.v`) over a pure clock-domain time
  abstraction (`src/Arch/ClockDomain.v`). Decisions and why: (a) memory is a
  total function `nat -> D` (word type `D`; `depth : nat` bounds the meaningful
  address range) — totality keeps the proofs simple; (b) **1-cycle read
  latency** with read-during-write = read-old (the read data valid at cycle
  `k+1` is the memory value at the read cycle `k`); (c) **separate** read
  (`raddr`) and write (`waddr`) addresses per port — more general than a
  single-address FPGA port and avoids read-during-write ambiguity; (d) a
  same-cycle same-address write conflict is resolved by a documented
  **priority** (the later-applied write wins) and **excluded from the proven
  domain by a no-conflict precondition** (the conflict is undefined in
  hardware); (e) a `ClockDomain` is a strictly-increasing embedding of a
  domain's local cycles into the global timeline (frequency = tick density,
  phase = offset), and the shared memory evolves over the **explicit
  interleaving** of all domains' ticks; the storage and cross-port properties
  are proved **uniformly for all clock domains** (any relative
  frequencies/phases) — the domain-crossing/preservation result. **Stdlib
  only** (no fitting BRAM/hardware library exists in the Rocq/Coq ecosystem).
- **Drop the channel's parameterized control lines (D2, task #38).** The
  channel's parameterized control lines (`ctrl_lines`/`ctrl_start`/`ctrl_stop`
  and the `ch_nctrl` field) were dead B2 extensibility: nothing read
  `ctrl_lines`, and `Signals` uses fixed start/stop lines. Dropped — `Channel`
  is now `(ch_dir, ch_width)`. *Why:* a parameter that no consumer reads is
  speculative generality that complicates every signature without buying
  anything; the control lines will reappear, if at all, as part of higher-level
  primitives. User guidance, verbatim: *"I guess you can drop ctrl_lines and
  ch_nctrl for now. It will be parts of more higher-level primitives."*
- **List-based BRAM port unification (D-list, task #38).** The per-cycle BRAM
  input is `list (PortOp D)`, with **list order = priority** (later entries
  override earlier — the rule `apply_ops` already implements). Single-port =
  `op :: nil`, dual-port = `opA :: opB :: nil`, multi-domain = `ops_at`. The
  parallel single/dual development is deleted; the single/dual/TDP/SDP storage
  theorems are corollaries of the one list-based core. *Why:* one core instead
  of three parallel developments (single, dual, multi-domain) — the
  single-source-of-truth principle, and it removes the A3 smell of three
  inlined sequential unfoldings.
- **`Channel.v` extraction (D-chan, task #38).** The channel abstraction
  (direction, data width, connectors, tx/rx machines, transfer protocol) is
  extracted from `Datapath.v` into `src/Arch/Channel.v`; `Datapath.v` is now
  reducer-only. *Why:* one concern per module — the channel is a standalone
  datapath element, and keeping it out of `Datapath.v` leaves the reducer as
  the module's single responsibility.
- **Cycle alignment (D-cycle, task #38).** The request cycle *is* the start
  cycle: the Mealy output at the accepting (idle, `Some (size, v)`) transition
  is the start signal. The state at tick `t` reflects the inputs up to `t-1`
  (post-update, per `fsm_at`); a Mealy output at tick `t` may depend on the
  input at `t`. *Why:* fixing the alignment once makes the FSM conformance
  proofs (the FSM's output equals the closed-form protocol) tractable and
  removes an off-by-one ambiguity between the request and the start.
- **The receiver is a Mealy instance (D-rx, task #38).** The reconstructed
  value is emitted exactly at the stop cycle (the output depends on the current
  input = the stop signal). `rx_done` is absorbing (value held); the machine
  re-instantiates the receiver for the next transfer (components are waveform
  transformers). *Why:* the value is only determined once the stop arrives, so
  the output must depend on the current input — a Mealy machine, not a Moore
  one. This matches the approved conformance ("emits `Some v` at stop").
- **Half-duplex direction control deferred (D-defer, task #38).** Half-duplex
  direction control for two-way channels is deferred to the machine task; this
  hub delivers one-way tx/rx only. *Why:* the direction-control arbitration is
  a machine-level concern; deferring it keeps this hub's scope to the channel
  abstraction and its FSMs without speculating on the arbitration policy.
- **Mem-backed active-pairs storage + the two extra components (task #66).**
  The compute unit is a pure composition of abstract modules, and it carries
  **two allocator instances** (the agents allocator + the active-pairs
  allocator) and **two memory instances** (the agents memory + the
  active-pairs memory). The active-pairs storage is **backed by** the two
  active-pairs components — a second `AllocatorSig` (the active-pairs
  allocator, e.g. a stack allocator) + a second `MemSig` (the active-pairs
  memory, e.g. register-based) — and has **no state of its own**: its state is
  the combined state of the backing components, and its `stored` window is
  derived from them (the pairs decoded from the memory at the allocator's live
  addresses). The storage's former fixed capacity (`cap : CapCfg`) is
  **removed**: capacity is the allocator's region size, and OOM is the
  allocator's region-full condition. *Why:* the active pairs need a different
  allocation policy and a different memory technology than the agents (a stack
  allocator fits active pairs but not general agent memory; register-based
  storage fits active pairs, DDR fits agents), so the storage must be backed by
  its own allocator + memory instances rather than sharing the agents' — the
  missing components were added to the top-level compute unit design. User
  guidance (2026-12-07, verbatim): *"So, we just need more components in
  top-level compute unit design."*
- **Component-law-first representation (task #65, S6).** Representation-related
  properties (how the concrete state relates to the abstract net) are expressed
  as **laws of the respective components**, not as a monolithic
  `concrete_net` / `mem_represents` decoder in the compute unit. The net-level
  soundness **composes** the component laws (the `corr_*` correspondence laws,
  the reducer's local-refinement laws, the processor's write laws). Only where a
  concrete-implementation fact is genuinely required and not derivable
  abstractly is it **pinned as a compute-unit law** (a `ComputeUnitSig`
  `Parameter` each implementation must prove) — a developer guardrail, never the
  main path. *Why:* keeps the spec abstract (guardrails, not an implementation
  proposal), reuses the component contracts, and confines concreteness to the
  minimal set of facts that cannot be proved abstractly. User guidance
  (2026-12-16, verbatim): *"Can we wxpress representation-related properties via
  laws of respective components? E.g. reducer core step perform exactly
  reduction rule application and so on. This way we monolithic representation
  properties. It we strongly needed concrete implementation to prove some
  high-level property, let pin this property as a law for compute unit: each
  implementation must prove it. It is a good guardrail for developers. But it
  must not be a main way. If we can prove something in abstract way, we must do
  it."*
- **Processor drives the clocked Mem (task #65, S6).** The reduction-result
  processor's writes go through the **clocked `MemSig`** (`cu_mem`, driven in
  `CtlApply` via the `MakeWriteResponder` adapter), not the pure writer seam
  `Wr` carried inside `cu_proc`. *Why:* all memory operations go through the
  `Mem` signature (read/write), and `Mem.ryw` (read-your-writes) then applies to
  the processor's writes across the transaction trajectory. This changes the
  processor component contract (it presents writes to a `Mem` rather than
  driving an internal `Wr`). User decision (2026-12-16): re-wire the processor
  to the clocked `Mem`.
- **Guardrails reference swappable decodes, never concrete encodings (task #65,
  S6).** A compute-unit guardrail `Parameter` (a law each implementation must
  prove) must be stated as a **round-trip over swappable decode `Parameter`s**,
  never in terms of concrete encoding `Definition`s. Concretely, the
  encoding-faithfulness guardrail (`encode_faithful`) has two conjuncts, both of
  the shape "the word the processor emits, read back by the reader's decode,
  gives the right content": the **node** conjunct round-trips over the reader's
  whole-agent decode (`MemoryReaderSig.decode`, a `Parameter`; now
  `DecodeSig.decode`, #103), and the **rewire**
  conjunct round-trips over a **new port-field decode `Parameter`**
  (`PfDecode.decode : D -> option (port_field P)`, added to the reader seam,
  mirroring `decode`). *Why:* the concrete bit-layout (`pack_pf_main` /
  `pack_pf_aux`, `Definition`s in `Agent.v`) is an implementation detail that may
  change; a guardrail that names it would have to be re-stated on every
  re-encoding. Stating the guardrail over the swappable decode keeps the
  *statement* stable under re-encoding (only the implementation re-proves it),
  and asks for exactly the property soundness needs — written words decode to the
  reduced net's contents — without pinning *how* the bits are laid out. User
  guidance (2026-12-16, verbatim): *"We must not pin concrete encoding-decoding.
  It may be changed. But we can request particular properties that are necessary
  to prove declared compute unit properties."*
- **Agent size is a placeholder (size 1) for now; real size via `AgentSizeSig`
  (task #65, follow-up #70).** The number of memory cells to allocate for an agent
  (`alloc_size`) and to free (`free_target`) is currently a **placeholder** that
  returns `1` whenever the loader has produced output. In the real hardware the size
  depends on the agent. The real size is to be supplied by a new abstract component
  `AgentSizeSig` (a pure tag → size oracle) that the compute unit queries before
  allocating; the input is the agent's **type tag**, and the tag alone must determine
  the size. Tracked in #70. *Why (placeholder now):* the size-1 placeholder is
  *sound* for the S5d-4 guardrail proofs — a well-configured `CtlAlloc2` is only
  reachable from a well-configured `CtlAlloc1`, whose `well_configured` case forces
  `alloc_size = 1` — so the current proofs are valid under it, and parameterizing the
  real size end-to-end (alloc + free, the `ComputeUnitSig` signature,
  `well_configured`, and the progress/bound lemmas) is a substantial, self-contained
  design change that deserves its own deliberate subtask rather than a side-effect of
  unblocking S5d-4. User guidance (2026-12-17, verbatim): *"agent description is just
  type tag. It muat be anuogh to compute size of agent. Well, let option B for now.
  Create separated linked issue on AgentSizeSig and move forward with placeholder."*
- **Shared label type via a context module (Option C, task #92).** The compute
  unit's components (loader, reducer, processor, rhs-shape) all operate over the
  same label type `A` and the same encoding `P`. Rather than each component
  carrying its own `A`/`P` projection and the composition relying on the caller
  to keep them consistent ("share by proof"), a single `ComputeUnitContext`
  module carries `A` and `P` once, and each component's params module is
  parameterized by it. The composition instantiates the context once and passes
  it to every component, so `A`/`P` are shared **by construction** (the same
  term), not by proof. *Why:* CLaSH-idiomatic composition (the CLaSH analysis,
  `tasks/clash_analysis/SUMMARY.md`): "one type `A`; both components are
  polymorphic in it; the composition instantiates both with the same `A`." This
  is the foundation for the highly-modular, transparent architecture (task #92)
  and makes the RhsShape `A` wiring (task #76, A7b) share `A` by construction.
- **One clocked memory machine, all parts port-driven (task #103).** Every
  memory access goes through the single clocked two-port machine
  `Mem.MemorySig` (read/write ports, `cycle_bound` latency laws, `sig_state`
  waveforms): the loader drives the read port, the processor the write port,
  and the active-pairs storage drives both internally from its own state.
  Decode is a separate swappable `DecodeSig`, never part of memory. There is
  no pure contents view (`MemView`/`MemorySig`/`MemSig` deleted, `MemCfg`
  keeps only `D`); latency caps are instance `Parameter`s
  (`read_cap`/`write_cap`) of the memory signature, and the composition
  carries one `cu_mem` state stepped in `CtlPrepare`/`CtlApply` with a
  phase-exclusivity invariant. *Why:* a single transparent contents view
  behind one clock/sig-aware port-driven interface is the guardrail shape
  component developers build against; pure-view seams duplicated the
  clocked contract and hid latency from the composition.
- **Latency as an exhibited signature property (task #104).** Each
  component signature exhibits latency itself — a `cycle_bound` function,
  a `progress` law, and uniform `init_cycle_bound` caps as instance
  `Parameter`s with cap laws — rather than taking design parameters for
  it. The template depends on how the part is entered. **Persistent
  parts** (the allocator, the active-pairs storage, and the RHS shape)
  use a total `cycle_bound_step_mono` (monotone over all port inputs)
  plus an init cap, lifted to every reachable state by
  `cycle_bound_reachable_le`; `well_configured` therefore carries the
  `parts_reachable` conjunct, and `Core.global_cycle_bound` is built
  from the caps. **Seeded parts** (loader, reducer, processor) instead
  use init pinning: their entry states are re-seeded to `init` form
  (`Loader.init` / `Reducer.init` / `Processor.init`), so their caps
  apply at entry without a reachability premise. **Memory** is the
  two-port analogue: `Mem.MemorySig` uses `read_cap` / `write_cap`
  with the folded `progress_read_sig` / `progress_write_sig` laws.
  **ChannelResponder** is the role-only waveform layer: it carries
  only the port, the `progress` law and the derived
  `sig_state` / `progress_sig` trio (single-sourced in
  `ResponderSigState`), with no validity contract — snapshot-aware
  validity stays in `ChannelBody`. Configuration modules do not
  merely carry geometry: they carry the bounds and positivity facts
  the composition discharges against (e.g. `ChannelWidth.size_pos`,
  `Mem` caps), so a signature change that drops a bound is a design
  change, not a parameter tidy-up. *Why:* a bound the composition can
  discharge from the signature is a guardrail; a bound hidden in an
  implementation is not.
- **LTL is the automation layer for folded progress laws (task #104); CTL
  and CTL\* are preserved frozen.** Every derived `progress_sig` /
  `progress_*_sig` law in the part and channel signatures is stated as a
  `LeadsTo` over the held-input `sig_state` waveform and proved with
  `LtlTac.ltl_leadsto`, leaving only the underlying `progress*` /
  `pprogress` application (and, where the witness is on the `iter`
  trajectory, the `sig_state_iter` rewrite) as the residual — the tactic
  emits the unfold/intros skeleton that was previously hand-written in
  every part. The composite `CUGlobal` assembly (`link_*` /
  `unit_progress_sig`) was automated the same way in task #105 (its
  per-link `well_configured` peeling and bound arithmetic remain
  content). Most phase stay lemmas (`reduce`/`apply`/`alloc1`; `alloc2`
  is an alias) are instances of `Util.stay_scheme`, which already
  factors the induction — and the remaining hand-rolled `prepare` stay
  lemma is content-dominated; `LtlTac` fits `LeadsTo`-shaped goals, not
  scheme instantiations. The CTL/CTL\* layers
  (`Ctl`, `CtlTac`, `CtlStar`, `CtlStarTac`) are kept in the build, with
  no production imports, for a future design that introduces genuine
  nondeterminism; on the current deterministic `step : t -> t` model
  their path quantifiers collapse to the single trace and add nothing
  over LTL. *Why:* one temporal-logic layer that actually fires keeps
  the folded laws uniform across parts; a second, unused layer invites
  drift, while deleting it would lose the only path-quantified
  infrastructure if branching is ever needed.

## Open questions

- Memory model granularity (per-agent cells vs. packed representation).
- Whether scheduling is specified deterministically or up to a fairness
  condition.

The agent/rule encoding question is resolved by task #9 (see "INet encoding"
above). The remaining questions concern the architecture layer and are to be
resolved in the first architecture task, not assumed here.
