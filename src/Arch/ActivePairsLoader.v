(**
 * ActivePairsLoader — the abstract active-pairs loader interface (signature only).
 *
 * This module defines the **abstract active-pairs loader** — the interface
 * that turns a bare address pair (from the active-pairs storage) into an
 * **oriented, ready-to-reduce** pair of prepared agents (for the reducer). It
 * is an **abstract module type** ([LoaderSig]): **one interface, swappable
 * internals**. Different implementations (a two-phase load, a pipelined load,
 * a speculative load) plug in without changing the machine that consumes the
 * interface. **The load strategy, the phase layout, and the concrete
 * handshake are implementation details** — they are how an implementation
 * discharges the contract, not part of it.
 *
 * **The role: the out-of-reducer preparer.** The loader is the preparer
 * anticipated by DECIDE-R4 ([LamaGraph.Arch.Reducer]): it takes a bare address
 * pair and loads the two agents through the memory contents view
 * ([MemorySig], #100), returning them **in input order** — [pa1] is the
 * agent at [a1] and [pa2] the agent at [a2]. Orientation by agent type
 * (DECIDE-L1/L4) was never stated as a law and has been removed
 * with the orientation-parameter bundle (#100): no contract in this file orients pairs,
 * and the reducer absorbs symmetry. Dataflow: the active-pairs storage
 * ([LamaGraph.Arch.ActivePairsStorage], #50) hands the loader a bare
 * [(nat * nat)]; the memory view hands it decoded agents; the loader
 * hands the reducer the loaded [(PreparedAgent * PreparedAgent)].
 *
 * **DECIDE-L1 — the loader is the preparer.** The loader discharges
 * DECIDE-R4's "out-of-reducer preparer": load the two agents at the
 * given addresses, in input order. (No orientation criterion is
 * stated anywhere: see the note in the role paragraph above.)
 *
 * **DECIDE-L2 — single pure operation.** The pure core is the **single pure
 * operation** [prepare : Mem.t -> (nat * nat) -> Mem.t * option (PreparedAgent
 * * PreparedAgent)] — it owns **no state of its own** (unlike the storage's
 * buffer); it **threads the reader's state** ([Mem.t]) in and out. No I/O in
 * the core (A1: pure and time-free).
 *
 * **DECIDE-L3 — the memory view is an external module.** The memory is
 * abstracted by the module type [MemorySig] ([MemContents]) and passed as
 * a **module-type parameter** [Mem] of [LoaderSig]. The view carries the
 * **read contract**: the **opaque state** [t], the **memory window**
 * [mem], the **swappable decode** function [decode], the **pure read**
 * operation [read], and the two laws ([read_correct],
 * [read_mem_stable]). The memory's **machine** (the per-cycle
 * trajectory) is a separate concern, owned by the clocked memory
 * machine ([Mem]) and by the loader machine itself.
 *
 * **DECIDE-L4 (removed, #100) — orientation by agent type.** The former
 * orientation order [le] was a parameter of the deleted
 * orientation-parameter bundle that **no law ever used**; the contract
 * pinned input order only. It has been deleted: if orientation is ever
 * required, it must be added as a new law, not reintroduced as a
 * dead parameter.
 *
 * **DECIDE-L5 — Moore machine with a result window.** The machine is
 * **Moore** (like [ReducerSig]): the address pair and the initial reader
 * state are **baked in at [init]**; [step] takes **no per-cycle input**.
 * [PrepareRes] ([PPair] / [PFail]) distinguishes "**handled**" (a response
 * value) from "**not handled yet**" ([None] in the [out] window) — mirroring
 * the storage's [GetRes] / [SaveRes]. The [progress] law is stated in terms
 * of the [out] window.
 *
 * **Layering.** [ActivePairsLoader] sits in the **[Arch] layer**, above
 * [Agent] (for [PreparedAgent] and [EncParams]) and [ComputeUnitContext]
 * (for the shared label type [A] and encoding [P]), and beside [Reducer] /
 * [Allocator] / [ActivePairsStorage]. It [Require Import]s [ClockDomain]
 * (for [ClockCfg]), [Util] (for [iter]), [Agent] (for [PreparedAgent] and
 * [EncParams]), and [ComputeUnitContext] (for the shared context). It is
 * **region-agnostic** (no [Layout], no [Memory] bundle) — it reasons about
 * bare addresses and decoded agents.
 *
 * **The contract (two laws).** Every implementation of [LoaderSig] must
 * prove the two laws:
 * * [prepare_failure] — the loader fails iff a load fails.
 * * [prepare_correct] — the output is exactly the two loaded agents, in
 *   input order: [pa1] is the agent at [a1] and [pa2] the agent at [a2]
 *   (no fabrication, no loss).
 *
 * **The progress law.** The machine carries one progress law ([progress]):
 * from any state where the in-flight pair is not yet handled ([out = None]),
 * the pair is **handled** (a response produced, [out <> None]) within
 * [cycle_bound] cycles. It is **per-pair**, **uniformly bounded**, and
 * **local** (over the loader's own [state], no net/memory/global state in the
 * contract — mirrors DECIDE-R7).
 *
 * **The correspondence law (P1).** One correspondence law ([corr_prepare]):
 * from the initial state, there is a cycle within [cycle_bound] at which the
 * machine has **handled** the in-flight pair, and at that cycle the [out]
 * window equals the pure core [prepare]'s result (as a [PrepareRes]) and the
 * [rd_state] window equals [prepare]'s final reader state (**propositional
 * equality**). This is the machine↔core refinement (P1): the machine is a
 * clocked version of the pure core.
 *
 * **The in-flight window (A10).** The [in_flight] window is the A10
 * quiescence predicate: a predicate on the state indicating "a pair is in
 * flight" (the in-flight pair has not yet been handled, i.e. [out s = None]).
 * It enables the protocol's readiness-check (the requester checks the
 * responder is not in flight before presenting a new pair) and the pipelined
 * extension. The [in_flight_consistent] law states its relation to the [out]
 * window: [in_flight s = true <-> out s = None].
 *
 * **What is NOT the loader's job.** No address selection (which pair to load
 * is the storage's job, #50), no reduction (the oriented pair is handed to
 * the reducer, #46/#47), no memory management (the reader decodes the agents;
 * the loader never reads/writes the memory regions), and no orientation
 * policy beyond [le] (the order is the parameter, not a hardcoded choice).
 *
 * **Deferred scope (out of this module).** The **memory machine**
 * ([MemorySig] carries the read contract — [mem], [decode],
 * [read_correct], [read_mem_stable]; the clocked memory machine
 * lives in [Mem]); the **storage/reducer handshake** (the per-cycle protocol
 * that feeds the loader's [init] and consumes its [out]); and **concrete
 * implementations** (a two-phase load, a pipelined load, ...) — including the
 * **concrete machine** (the per-cycle [step] + the discharge of the
 * [progress] law). The signature's satisfiability is established when an
 * implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import ClockDomain.
Require Import Util.
Require Import Rtl.
Require Import Ltl.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.Mem.
Require Import MemContents.

Open Scope nat_scope.

(**************************************************************************)
(** ** The loader response *)

(** [PrepareRes A P] is the **loader response** of the machine:
    * [PPair pa1 pa2] — handled: the loaded pair [(pa1, pa2)] was
      produced, in input order ([pa1] at [a1], [pa2] at [a2]);
    * [PFail] — handled: a load failed (an address did not decode to an
      agent).
    It distinguishes "**handled**" (a [PrepareRes] value) from "**not handled
    yet**" ([None] in the [out] window). (DECIDE-L5, mirrors the storage's
    [GetRes] / [SaveRes].) *)
Inductive PrepareRes (A : Type) (P : EncParams) :=
  | PPair : PreparedAgent A P -> PreparedAgent A P -> PrepareRes A P
  | PFail : PrepareRes A P.

(**************************************************************************)
(** ** The active-pairs loader interface *)

(** [LoaderSig clk ctx mem_cfg Mem] is the **abstract active-pairs loader** for
    the clock domain [clk.dom], the shared context [ctx] (the label type
    [ctx.A], the encoding [ctx.P]), the memory configuration [mem_cfg],
    and the memory contents view [Mem]: one interface, swappable
    internals. An implementation provides the **pure core** — the single pure
    operation [prepare] and proofs of the three contract laws — and the
    **machine** (DECIDE-L5): the opaque state [state], the operations [init]
    / [step], the windows [out] / [rd_state] / [cycle_bound], and the proof of
    the [progress] law. The concrete load strategy is an implementation detail
    — it is how an implementation discharges the contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
      reg_init, fsm_at). It is unused in the signature body — it pins the
      clock domain on the interface (every inhabitant is clock-parametrized),
      mirroring [ReducerSig] / [AllocatorSig] / [ActivePairsStorageSig].
    * [ctx : ComputeUnitContext] is the **shared compute-unit context**
      (Option C, task #92): the label type [ctx.A] and the encoding [ctx.P]
      shared by construction with the other components.
    * [mem_cfg : MemCfg] is the **memory configuration** (the word type
      [mem_cfg.D]).
    * [Mem : MemorySig clk ctx mem_cfg] is the **memory contents view**
      the loader drives (DECIDE-L3): the loader threads the memory state
      [Mem.t] through [prepare] and the machine.
    * The **pure core is kept** (A1: [prepare] stays pure and time-free); the
      **machine is added** (the per-cycle trajectory, A1/A2). The machine
      state is **local** (the loading phase + in-flight data — the address
      pair, the reader state, the loaded agents), **not** global — the loader
      never sees the net/memory/stack.
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (types, operations, and the law statements) are all
      [Parameter]s — an implementing module supplies the definitions and the
      proofs. *)
Module Type LoaderSig (clk : ClockCfg) (ctx : ComputeUnitContext)
    (mem_cfg : MemCfg) (Mem : MemorySig clk ctx mem_cfg).

  (** [prepare s (a1, a2)] is the **load**: it reads the two agents
      at addresses [a1] and [a2] through the reader (threading the reader
      state [s] in and out) and returns them **in input order**:
      * [(s', Some (pa1, pa2))] — success: both addresses decoded, with
        [pa1] the agent loaded at [a1] and [pa2] the agent loaded at [a2];
      * [(_, None)] — failure: at least one address did not decode to an
        agent.
      The load strategy (two-phase, pipelined, ...) is an implementation
      detail; the contract is the two laws below. *)
  Parameter prepare : Mem.t -> (nat * nat)
                   -> Mem.t * option (PreparedAgent ctx.A ctx.P * PreparedAgent ctx.A ctx.P).

  (**************************************************************************)
  (** ** The contract — the two laws *)

  (** **Law 1 — prepare_failure.** [prepare s (a1, a2)] fails ([None])
      **iff** one of the two loads fails: the first load [Mem.read s a1]
      fails, or the second load (at the state the first load left) fails.
      The loader fabricates no failure and hides none. *)
  Parameter prepare_failure : forall (s : Mem.t) (a1 a2 : nat),
    snd (prepare s (a1, a2)) = None
    <-> snd (Mem.read s a1) = None
       \/ snd (Mem.read (fst (Mem.read s a1)) a2) = None.

  (** **Law 2 — prepare_correct.** If [prepare s (a1, a2)] succeeds with
      [(pa1, pa2)], then the output is **exactly** the two loaded agents, in
      input order: [pa1] is the agent loaded at [a1] and [pa2] the one
      loaded at [a2]. No fabrication, no loss. *)
  Parameter prepare_correct : forall (s : Mem.t) (a1 a2 : nat)
        (pa1 pa2 : PreparedAgent ctx.A ctx.P),
    snd (prepare s (a1, a2)) = Some (pa1, pa2) ->
      snd (Mem.read s a1) = Some pa1 /\
        snd (Mem.read (fst (Mem.read s a1)) a2) = Some pa2.

  (**************************************************************************)
  (** ** The machine — the *how* — added (DECIDE-L5) *)

  (** [state] is the loader's **opaque machine state**. It is **local**: it
      carries the loading phase + in-flight data (the address pair, the
      reader state, the loaded agents), **not** the net/memory/stack. Its
      layout is an implementation detail; the only windows into it are [out]
      / [rd_state] / [cycle_bound]. (Mirrors the [ReducerSig] opaque-state
      pattern.) *)
  Parameter state : Type.

  (** [init (a1, a2) rs] creates the **initial state** from the address pair
      [(a1, a2)] and the initial reader state [rs]. The pair and the reader
      state are **baked into** the state, so [step] needs no per-cycle input
      (Moore, DECIDE-L5). *)
  Parameter init : (nat * nat) -> Mem.t -> state.

  (** [step s] advances the machine by **one cycle**: the next state after
      [s]. It is the per-cycle transition (A2: state changes only by an
      explicit step; there is no implicit "the step takes N cycles"). The
      transition internally drives the reader (threads [Mem.t]) as the load
      progresses. *)
  Parameter step : state -> state.

  (** [out s] is the **loader response** in the state [s]: [Some r] (where
      [r] is [PPair pa1 pa2] / [PFail]) when the in-flight pair is
      **handled**, [None] otherwise. [PrepareRes] distinguishes "**handled**"
      (a response value) from "**not handled yet**" ([None]). (DECIDE-L5,
      mirrors the storage's [GetRes].) *)
  Parameter out : state -> option (PrepareRes ctx.A ctx.P).

  (** [fetched_pair s] is the address pair fetched at [init] (65-T7: retained
      so [free_target] can free the first LHS agent at Free time). *)
  Parameter fetched_pair : state -> nat * nat.

  (** **fetched_pair_init.** A freshly seeded loader retains its pair (65-T7). *)
  Parameter fetched_pair_init : forall (p : nat * nat) (rs : Mem.t), fetched_pair (init p rs) = p.

  (** **fetched_pair_step.** The retained pair is stable under [step] (65-T7). *)
  Parameter fetched_pair_step : forall (s : state), fetched_pair (step s) = fetched_pair s.

  (** [rd_state s] is the **reader state** threaded through the loader's
      machine state [s]: the final reader state the load has reached. It is
      the window that lets the composition read back the reader state the loader
      threaded (the correspondence law tying it to the pure core [prepare]'s
      final reader state is added in S5). *)
  Parameter rd_state : state -> Mem.t.

  (** **init_rd_state.** A freshly seeded loader still holds the seed reader
      state [rs] (consumer: 65-S1 [mem_represents_rd] transfer across the
      [Get -> Prepare] seed). *)
  Parameter init_rd_state : forall (p : nat * nat) (rs : Mem.t),
    rd_state (init p rs) = rs.

  (** [cycle_bound s] is the **uniform bound** on the number of cycles to
      handle the in-flight pair ([out <> None]), computable from the state
      [s]. *)
  Parameter cycle_bound : state -> nat.

  (** **init_out_none.** A freshly seeded loader has handled nothing yet
      (consumer: 65-T3 entry [well_configured], 65-S1/S2). *)
  Parameter init_out_none : forall (p : nat * nat) (rs : Mem.t),
    out (init p rs) = None.

  (** **init_out_ppair.** The first non-[None] output on the [step]
      trajectory from [init] is a [PPair] (consumer: 65-T3 seeded-loader
      entry, 65-S1/S2 [Hppair] transfer). *)
  Parameter init_out_ppair : forall (p : nat * nat) (rs : Mem.t) (k : nat)
      (r : PrepareRes ctx.A ctx.P),
    out (iter step k (init p rs)) = Some r ->
    exists pa1 pa2, r = PPair ctx.A ctx.P pa1 pa2.

  (** **init_cycle_bound.** Uniform cap on [cycle_bound] at seeded
      initial states (consumer: 65-T3 [global_cycle_bound] caps, 65-S1/S2). *)
  Parameter init_cycle_bound : nat.

  Parameter cycle_bound_init : forall (p : nat * nat) (rs : Mem.t),
    cycle_bound (init p rs) <= init_cycle_bound.

  (**************************************************************************)
  (** ** The progress law (DECIDE-L5) *)

  (** **progress.** From any state [s] where the in-flight pair is **not yet
      handled** ([out s = None]), the pair is **handled** — a response is
      produced ([out <> None], either [PPair] or [PFail]) — within
      [cycle_bound s] cycles. It is **per-pair** (the loader's responsibility
      is one active pair) and **uniformly bounded** (the bound is computable
      from the state). A [Parameter] every implementation must prove (A10:
      progress is a predicate on the state). *)
  Parameter progress : forall (s : state),
    out s = None -> exists n, n <= cycle_bound s /\ out (iter step n s) <> None.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress law (issue #92, S23) *)

  (** [sig_state s] is the **state waveform** of the loader from start
      state [s]: the [Rtl.sig] trajectory of the input-independent [step]
      driven by the constant [tt] input (a named instance of [unfold],
      A2/A3). *)
  Definition sig_state (s : state) : Rtl.sig state :=
    unfold s (fun st _ => step st) (sig_const tt).

  (** The waveform is the [iter] trajectory. *)
  Lemma sig_state_iter : forall (s : state) (k : nat),
    sig_state s k = iter step k s.
  Proof. intros s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of [progress]: from an
      unhandled start state [s], a response is produced within
      [cycle_bound s] on the [sig_state] waveform, stated as a [LeadsTo]
      so the [Ltl]/[LtlTac] layer fires on it. Derived from [progress]
      via [sig_state_iter]. *)
  Lemma progress_sig : forall (s : state), out s = None ->
    LeadsTo (cycle_bound s)
      (fun k => k = 0 /\ out s = None)
      (fun k => out (sig_state s k) <> None).
  Proof.
    intros s Hout. unfold LeadsTo. intros k [Hk0 _]. subst k.
    destruct (progress s Hout) as [n [Hn Hdone]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hdone.
  Qed.

  (**************************************************************************)
  (** ** The correspondence law (P1) *)

  (** **corr_prepare.** From the initial state [init (a1, a2) rs], there is a
      cycle [k] within [cycle_bound (init (a1, a2) rs)] at which the machine has
      **handled** the in-flight pair ([out <> None]), and at [k] the [out]
      window equals the pure core [prepare rs (a1, a2)]'s result (as a
      [PrepareRes]) and the [rd_state] window equals [prepare]'s final reader
      state (**propositional equality**). *)
  Parameter corr_prepare : forall (a1 a2 : nat) (rs : Mem.t),
    exists k, k <= cycle_bound (init (a1, a2) rs) /\
      match prepare rs (a1, a2) with
      | (rs', Some (pa1, pa2)) =>
          out (iter step k (init (a1, a2) rs)) = Some (PPair ctx.A ctx.P pa1 pa2) /\
          rd_state (iter step k (init (a1, a2) rs)) = rs'
      | (rs', None) =>
          out (iter step k (init (a1, a2) rs)) = Some (PFail ctx.A ctx.P) /\
          rd_state (iter step k (init (a1, a2) rs)) = rs'
      end.

  (** **corr_prepare_done.** At any iterate whose [out] is a [PPair], the
      pure core [prepare] produced exactly that pair and that [rd_state]
      (done-iterate analogue of [corr_prepare]; consumer: 65-S1b). *)
  Parameter corr_prepare_done : forall (a1 a2 : nat) (rs : Mem.t) (k : nat)
        (pa1 pa2 : PreparedAgent ctx.A ctx.P),
    out (iter step k (init (a1, a2) rs)) = Some (PPair ctx.A ctx.P pa1 pa2) ->
    exists rs', prepare rs (a1, a2) = (rs', Some (pa1, pa2)) /\
      rd_state (iter step k (init (a1, a2) rs)) = rs'.

  (**************************************************************************)
  (** ** The in-flight window (A10) *)

  (** [in_flight s] is [true] iff a pair is **in flight** in the state [s] (the
      in-flight pair has not yet been handled, i.e. [out s = None]). It is the
      A10 quiescence predicate: the protocol's readiness-check consults it
      before presenting a new pair. *)
  Parameter in_flight : state -> bool.

  (** **in_flight_consistent.** The [in_flight] window is **consistent** with
      the [out] window: [in_flight s = true <-> out s = None] (a pair is in
      flight iff not yet handled). *)
  Parameter in_flight_consistent : forall (s : state),
    in_flight s = true <-> out s = None.

  (** **out_sticky.** The [out] window is **sticky**: once a response has been
      produced, it remains available in all subsequent states ([out s <> None
      -> out (step s) <> None]). Equivalently (by [in_flight_consistent]), the
      [in_flight] window, once cleared, stays cleared. This is the form the
      Prepare-phase progress argument uses: the controller's
      [CtlPrepare -> CtlAlloc] transition is gated on [out (Loader.step
      (cu_load st))], so the first step at which [out] becomes populated is
      the step at which the transition fires, and it cannot fire earlier. *)
  Parameter out_sticky : forall (s : state),
    out s <> None -> out (step s) <> None.

  (** **out_stable.** The [out] window is **value-stable** once handled: a
      produced response is the same response in all subsequent states.
      Stronger than [out_sticky] ([<> None]); required by the A7b wiring
      (issue #76), which feeds the [RhsShape] part the LHS label pair read
      from [out] on every [CtlPrepare] cycle — the input must not change
      while [Rhs] runs its progress iteration. *)
  Parameter out_stable : forall (s : state),
    out s <> None -> out (step s) = out s.

  (** **rd_state_mem_stable.** A loader step never changes the reader's
      memory view (consumer: 65-S1/S2 stay/advance lemmas, 65-S5 packaging). *)
  Parameter rd_state_mem_stable : forall (s : state) (b : nat),
    Mem.mem (rd_state (step s)) b = Mem.mem (rd_state s) b.

End LoaderSig.
