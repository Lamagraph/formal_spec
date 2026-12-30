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
│   ├── Rtl.v           #   generic RTL primitives: waveforms, the one unfolding, registers, FSMs, clock-domain placement
│   ├── ClockDomain.v   #   clock-domain time abstraction (several domains, explicit interleaving)
│   ├── Util.v          #   shared helpers
│   ├── Protocol.v      #   request/response protocol types
│   ├── ChannelSig.v    #   channel interface signature (one-way request/response handshake)
│   ├── Ltl.v           #   linear temporal logic (LeadsTo and friends)
│   ├── LtlTac.v        #   LTL proof automation
│   ├── Ctl.v           #   CTL (frozen, self-contained layer)
│   ├── CtlTac.v        #   CTL proof automation
│   ├── CtlStar.v       #   CTL* (frozen, self-contained layer)
│   ├── CtlStarTac.v    #   CTL* proof automation
│   ├── Tactics.v       #   shared proof tactics
│   ├── Agent.v         #   agent encoding types and the prepared-agent type
│   ├── AgentSizeSig.v  #   agent-size signature
│   ├── Mem.v           #   clocked two-port memory signature (MemorySig)
│   ├── MemContents.v   #   memory layout and decode (separate from the memory machine)
│   ├── Bram.v          #   BRAM on the Rtl primitives: list-based port unification, storage, domain-crossing correctness
│   ├── Allocator.v     #   allocator part signature
│   ├── RhsShape.v      #   right-hand-side shape signature
│   ├── Reducer.v       #   reducer part signature (rule application)
│   ├── ActivePairsStorage.v  #   active-pairs storage part signature
│   ├── ActivePairsLoader.v   #   active-pairs loader part signature
│   ├── ReductionResultProcessor.v  #   reduction-result processor part signature
│   ├── ComputeUnitContext.v  #   shared context for the compute-unit parts
│   ├── ComputeUnitProto.v    #   compute-unit controller protocol and step definition
│   ├── Core.v          #   compute-unit core invariants and the global cycle bound
│   ├── ComputeUnit.v   #   compute-unit signature (ComputeUnitSig)
│   ├── MakeComputeUnit.v     #   composition of the parts into a compute unit
│   ├── ComputeUnitImpl.v     #   implementation instance of ComputeUnitSig
│   ├── Infra.v         #   infrastructure entry point
│   ├── Infra*.v        #   infrastructure lemmas for the composition (core, entry, get, save, free, alloc, bridge, progress, stay, step preservation)
│   └── CU*.v           #   per-phase composition lemmas (alloc, apply, free, get, global, helpers, idle, prepare, reduce, save)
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

## Open questions

Both former architecture questions are resolved in the code:

- **Memory model granularity:** packed — agents are encoded as packed port
  fields (`Agent.v`, `pack_pf_main`/`pack_pf_aux`), not per-agent cells.
- **Scheduling:** deterministic — the controller step is a function
  (`cu_step` in `ComputeUnitProto.v`), not specified up to a fairness
  condition.

The agent/rule encoding question is resolved by task #9 (see "INet encoding"
above).
