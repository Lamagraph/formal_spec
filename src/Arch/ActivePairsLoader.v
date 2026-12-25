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
 * pair, loads the two agents through the memory reader, and **orients the
 * pair by agent type** — resolving the open "orientation criterion" ⚑ point
 * of the reducer (the reducer explicitly excludes orientation from its job;
 * the criterion is **by agent type**, DECIDE-L1). Dataflow: the active-pairs
 * storage ([LamaGraph.Arch.ActivePairsStorage], #50) hands the loader a bare
 * [(nat * nat)]; the memory reader hands it decoded agents; the loader hands
 * the reducer an oriented [(PreparedAgent * PreparedAgent)].
 *
 * **DECIDE-L1 — the loader is the preparer.** The loader discharges
 * DECIDE-R4's "out-of-reducer preparer" and resolves the ⚑ orientation-
 * criterion point: orientation is **by agent type**.
 *
 * **DECIDE-L2 — single pure operation.** The pure core is the **single pure
 * operation** [prepare : rd.t -> (nat * nat) -> rd.t * option (PreparedAgent
 * * PreparedAgent)] — it owns **no state of its own** (unlike the storage's
 * buffer); it **threads the reader's state** ([rd.t]) in and out. No I/O in
 * the core (A1: pure and time-free).
 *
 * **DECIDE-L3 — the reader is an external module.** The memory reader is a
 * **sibling component** (like [ActivePairsStorageSig]), abstracted by the
 * module type [MemoryReaderSig] and passed as a **module-type parameter**
 * [rd] of [LoaderSig]. The seam carries the **read contract**: the reader's
 * **opaque state** [t], the **memory window** [mem], the **swappable decode**
 * function [decode], the **pure read** operation [read], and the two laws
 * ([read_correct], [read_mem_stable]). The reader's **machine** (the
 * per-cycle trajectory) is a separate deferred task. This keeps the loader
 * decoupled from the not-yet-specified reader — [MemoryReaderSig] is the
 * seam.
 *
 * **DECIDE-L4 — orientation by agent type, parameterized order.** The
 * orientation order [le : A -> A -> bool] is a **module-type parameter** of
 * [LoaderParams] (explicit and swappable, not hardcoded). It is a
 * **reflexive** order (a preorder): [le a a = true], so that **same-type
 * pairs are orientable in either order** — there is **no tie-break** (the
 * order among equal types is irrelevant to the reducer, which absorbs
 * symmetry). The output satisfies [le (pa_label pa1) (pa_label pa2) = true].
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
 * **The contract (three laws).** Every implementation of [LoaderSig] must
 * prove the three laws:
 * * [prepare_failure] — the loader fails iff a load fails.
 * * [prepare_correct] — the output is exactly the two loaded agents, in some
 *   order (no fabrication, no loss).
 * * [prepare_oriented] — the output is oriented by agent type
 *   ([le (pa_label pa1) (pa_label pa2) = true]).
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
 * **Deferred scope (out of this module).** The **memory reader's machine**
 * ([MemoryReaderSig] carries the read contract — [mem], [decode],
 * [read_correct], [read_mem_stable]; the reader's per-cycle machine is a
 * separate task); the **storage/reducer handshake** (the per-cycle protocol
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

Open Scope nat_scope.

(**************************************************************************)
(** ** The loader configuration *)

(** [LoaderParams ctx] packages the two **local** parameters of the loader
    interface: the orientation order [le] (on the context's label type
    [ctx.A]) and the **memory-form word type** [D] (the word type the
    reader's [mem] window exposes and [decode] consumes — mirroring
    [ProcessorParams.D] / [MemCfg.D]). The label type [A] and the encoding
    [P] come from the **shared compute-unit context** [ctx]
    ([ComputeUnitContext], Option C, task #92) — shared by construction with
    the other components, not carried here. It is a **module type** (rather
    than a record) because [LoaderSig] is parameterized by it, and Rocq
    module-type parameters must be module types (a module type cannot be
    parameterized directly by terms such as [le : ctx.A -> ctx.A -> bool]).
    A concrete configuration is a module providing the two parameters, e.g.
    [Module MyCfg : LoaderParams MyCtx. Definition le := .... Definition D
    := .... End MyCfg.].
    * [le] is a **reflexive** order (a preorder): [le a a = true], so that
      **same-type pairs are orientable in either order** — there is **no
      tie-break** (DECIDE-L4: the order among equal types is irrelevant to
      the reducer, which absorbs symmetry).
    * [D] is a **swappable parameter** (implementation-detail-free): the
      reader's contract is stated over [D] without fixing the encoding. *)
Module Type LoaderParams (ctx : ComputeUnitContext).
  (** The orientation order on the context's label type [ctx.A] (reflexive;
      DECIDE-L4). *)
  Parameter le : ctx.A -> ctx.A -> bool.

  (** The **memory-form word type**: the word type the reader's [mem] window
      exposes and [decode] consumes (mirrors [ProcessorParams.D] /
      [MemCfg.D]; a swappable parameter — the encoding is an implementation
      detail). *)
  Parameter D : Type.
End LoaderParams.

(**************************************************************************)
(** ** The memory reader seam *)

(** [MemoryReaderSig clk cfg] is the **read contract** the memory reader must
    meet for the loader to consume it (DECIDE-L3): the reader's **opaque
    state** [t], the **memory window** [mem], the **swappable decode**
    function [decode], the **pure read** operation [read], and the two laws
    ([read_correct], [read_mem_stable]). The reader is a **sibling component**
    (like [ActivePairsStorageSig]); its **machine** (the per-cycle
    trajectory) is a separate deferred task — this module type is the
    **seam** the loader is parameterized by, keeping the loader decoupled
    from the not-yet-specified reader. The label type [ctx.A] and the
    encoding [ctx.P] come from the **shared compute-unit context** [ctx]
    (Option C, task #92); [cfg] contributes the word type [cfg.D].
    * [mem s a] is the **word stored at address [a]** in the state [s] — the
      window into the opaque state [t] (the single source of truth for the
      contents).
    * [decode w] is the **decode function**: the agent decoded from the word
      [w], or [None] if [w] does not decode to an agent (a **swappable
      parameter** — the encoding is an implementation detail).
    * [read s a] **reads** the agent at address [a] from the reader state
      [s], returning the updated state together with the result:
      * [(s', Some pa)] — success: the word at [a] decoded to [pa];
      * [(_, None)] — failure: the word at [a] did not decode to an agent. *)
Module Type MemoryReaderSig (clk : ClockCfg) (ctx : ComputeUnitContext)
    (cfg : LoaderParams ctx).
  (** [t] is the reader's **opaque state** (the memory contents plus any
      in-flight read metadata the implementation owns). *)
  Parameter t : Type.

  (** [mem s a] is the **word stored at address [a]** in the state [s]. It is
      the window into the opaque state [t] (the single source of truth for the
      contents). *)
  Parameter mem : t -> nat -> cfg.D.

  (** [decode w] is the **decode function**: the agent decoded from the word
      [w], or [None] if [w] does not decode to an agent. It is a **swappable
      parameter** (the encoding is an implementation detail; the contract is
      encoding-agnostic). *)
  Parameter decode : cfg.D -> option (PreparedAgent ctx.A ctx.P).

  (** [read s a] **reads** the agent at address [a] from the reader state [s],
      returning the updated state together with the result:
      * [(s', Some pa)] — success: the word at [a] decoded to [pa];
      * [(_, None)] — failure: the word at [a] did not decode to an agent. *)
  Parameter read : t -> nat -> t * option (PreparedAgent ctx.A ctx.P).

  (**************************************************************************)
  (** ** The clocked port (the per-cycle trajectory) *)

  (** [step s r] advances the reader by **one cycle**: the next state after
      consuming the read-port request [r] ([None] = no request this cycle).
      It is the per-cycle transition of the **clocked** reader (the held-request
      handshake: a request is held on the port across its latency cycles until
      it completes). *)
  Parameter step : t -> option nat -> t.

  (** [read_out s r] is the **read response** this cycle: [Some w] (the word)
      when the in-flight read **completes**, [None] otherwise. The word is
      decoded to an agent by [decode] (the driver applies [decode]; the port
      itself returns the raw word, so [progress] is dischargeable from the
      backing memory's read-progress law). *)
  Parameter read_out : t -> option nat -> option cfg.D.

  (** [in_flight s] is [true] iff a read request is **in flight** in the state
      [s] (presented on the port and not yet completed). It is the quiescence
      predicate: the driver consults it before presenting a new request. *)
  Parameter in_flight : t -> bool.

  (** [cycle_bound s r] is the **uniform bound** on the number of cycles to
      complete the in-flight read request [r], computable from the state [s]
      and the port input. *)
  Parameter cycle_bound : t -> option nat -> nat.

  (** **progress.** From any state [s] with a **read request** [Some a]
      presented on the port, the read **completes** ([read_out <> None]) within
      [cycle_bound s (Some a)] cycles. The request is **held** on the port
      across the [n] cycles (the held-request handshake). *)
  Parameter progress : forall (s : t) (a : nat),
    exists n, n <= cycle_bound s (Some a) /\
      read_out (iter (fun s' => step s' (Some a)) n s) (Some a) <> None.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress law (issue #92, S23) *)

  (** [sig_state a s] is the **state waveform** of the reader from start
      state [s] with the request [Some a] **held** on the port: the
      [Rtl.sig] trajectory of the input-specialized step driven by the
      constant [tt] input (a named instance of [unfold], A2/A3). *)
  Definition sig_state (a : nat) (s : t) : Rtl.sig t :=
    unfold s (fun st _ => step st (Some a)) (sig_const tt).

  (** The waveform is the held-request [iter] trajectory. *)
  Lemma sig_state_iter : forall (a : nat) (s : t) (k : nat),
    sig_state a s k = iter (fun s' => step s' (Some a)) k s.
  Proof. intros a s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of [progress]: from cycle 0,
      the held request completes within [cycle_bound s (Some a)] on the
      [sig_state] waveform, stated as a [LeadsTo] so the [Ltl]/[LtlTac]
      layer fires on it. Derived from [progress] via [sig_state_iter]. *)
  Lemma progress_sig : forall (s : t) (a : nat),
    LeadsTo (cycle_bound s (Some a))
      (fun k => k = 0)
      (fun k => read_out (sig_state a s k) (Some a) <> None).
  Proof.
    intros s a. unfold LeadsTo. intros k Hk0. subst k.
    destruct (progress s a) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (**************************************************************************)
  (** ** The contract — the two laws *)

  (** **read_correct.** [read s a] returns [Some pa] **iff** the word at [a]
      decodes to [pa]: [decode (mem s a) = Some pa]. On failure, [decode (mem
      s a) = None]. The reader fabricates no agent and hides none. *)
  Parameter read_correct : forall (s : t) (a : nat),
    (match read s a with
     | (_, Some pa) => decode (mem s a) = Some pa
     | (_, None)    => decode (mem s a) = None
     end).

  (** **read_mem_stable.** A **read** changes **no** address: the memory
      contents are unchanged by a read (the reader is a pure read; it never
      writes). *)
  Parameter read_mem_stable : forall (s s' : t) (a : nat),
    fst (read s a) = s' -> forall b, mem s' b = mem s b.
End MemoryReaderSig.

(**************************************************************************)
(** ** The loader response *)

(** [PrepareRes A P] is the **loader response** of the machine:
    * [PPair pa1 pa2] — handled: the **oriented** pair [(pa1, pa2)] was
      produced (oriented by agent type,
      [le (pa_label pa1) (pa_label pa2) = true]);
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

(** [LoaderSig clk ctx cfg rd] is the **abstract active-pairs loader** for
    the clock domain [clk.dom], the shared context [ctx] (the label type
    [ctx.A], the encoding [ctx.P]), the configuration [cfg] (the orientation
    order [cfg.le]), and the memory reader [rd]: one interface, swappable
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
    * [cfg : LoaderParams ctx] packages the orientation order (DECIDE-L4)
      and the memory-form word type [cfg.D].
    * [rd : MemoryReaderSig clk ctx cfg] is the **memory reader** the loader
      drives (DECIDE-L3): the loader threads the reader's state [rd.t]
      through [prepare] and the machine.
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
    (cfg : LoaderParams ctx) (rd : MemoryReaderSig clk ctx cfg).

  (** [prepare s (a1, a2)] is the **load + orient**: it reads the two agents
      at addresses [a1] and [a2] through the reader (threading the reader
      state [s] in and out) and returns them **oriented by agent type**:
      * [(s', Some (pa1, pa2))] — success: both addresses decoded, and the
        pair is oriented so that
        [cfg.le (pa_label pa1) (pa_label pa2) = true];
      * [(_, None)] — failure: at least one address did not decode to an
        agent.
      The load strategy (two-phase, pipelined, ...) is an implementation
      detail; the contract is the three laws below. *)
  Parameter prepare : rd.t -> (nat * nat)
                   -> rd.t * option (PreparedAgent ctx.A ctx.P * PreparedAgent ctx.A ctx.P).

  (**************************************************************************)
  (** ** The contract — the three laws *)

  (** **Law 1 — prepare_failure.** [prepare s (a1, a2)] fails ([None])
      **iff** one of the two loads fails: the first load [rd.read s a1]
      fails, or the second load (at the state the first load left) fails.
      The loader fabricates no failure and hides none. *)
  Parameter prepare_failure : forall (s : rd.t) (a1 a2 : nat),
    snd (prepare s (a1, a2)) = None
    <-> snd (rd.read s a1) = None
       \/ snd (rd.read (fst (rd.read s a1)) a2) = None.

  (** **Law 2 — prepare_correct.** If [prepare s (a1, a2)] succeeds with
      [(pa1, pa2)], then the output is **exactly** the two loaded agents, in
      some order: [pa1] is the agent loaded at [a1] and [pa2] the one loaded
      at [a2], or [pa1] the one loaded at [a2] and [pa2] the one loaded at
      [a1]. No fabrication, no loss. *)
  Parameter prepare_correct : forall (s : rd.t) (a1 a2 : nat)
        (pa1 pa2 : PreparedAgent ctx.A ctx.P),
    snd (prepare s (a1, a2)) = Some (pa1, pa2) ->
      (snd (rd.read s a1) = Some pa1 /\
         snd (rd.read (fst (rd.read s a1)) a2) = Some pa2)
      \/ (snd (rd.read s a1) = Some pa2 /\
         snd (rd.read (fst (rd.read s a1)) a2) = Some pa1).

  (** **Law 3 — prepare_oriented.** If [prepare s (a1, a2)] succeeds with
      [(pa1, pa2)], then the output is **oriented by agent type**:
      [cfg.le (pa_label pa1) (pa_label pa2) = true]. Because [cfg.le] is
      reflexive
      (DECIDE-L4), **same-type pairs are orientable in either order** — there
      is no tie-break; the order among equal types is irrelevant to the
      reducer, which absorbs symmetry. *)
  Parameter prepare_oriented : forall (s : rd.t) (a1 a2 : nat)
        (pa1 pa2 : PreparedAgent ctx.A ctx.P),
    snd (prepare s (a1, a2)) = Some (pa1, pa2)
    -> cfg.le (pa_label pa1) (pa_label pa2) = true.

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
  Parameter init : (nat * nat) -> rd.t -> state.

  (** [step s] advances the machine by **one cycle**: the next state after
      [s]. It is the per-cycle transition (A2: state changes only by an
      explicit step; there is no implicit "the step takes N cycles"). The
      transition internally drives the reader (threads [rd.t]) as the load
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
  Parameter fetched_pair_init : forall (p : nat * nat) (rs : rd.t), fetched_pair (init p rs) = p.

  (** **fetched_pair_step.** The retained pair is stable under [step] (65-T7). *)
  Parameter fetched_pair_step : forall (s : state), fetched_pair (step s) = fetched_pair s.

  (** [rd_state s] is the **reader state** threaded through the loader's
      machine state [s]: the final reader state the load has reached. It is
      the window that lets the composition read back the reader state the loader
      threaded (the correspondence law tying it to the pure core [prepare]'s
      final reader state is added in S5). *)
  Parameter rd_state : state -> rd.t.

  (** **init_rd_state.** A freshly seeded loader still holds the seed reader
      state [rs] (consumer: 65-S1 [mem_represents_rd] transfer across the
      [Get -> Prepare] seed). *)
  Parameter init_rd_state : forall (p : nat * nat) (rs : rd.t),
    rd_state (init p rs) = rs.

  (** [cycle_bound s] is the **uniform bound** on the number of cycles to
      handle the in-flight pair ([out <> None]), computable from the state
      [s]. *)
  Parameter cycle_bound : state -> nat.

  (** **init_out_none.** A freshly seeded loader has handled nothing yet
      (consumer: 65-T3 entry [well_configured], 65-S1/S2). *)
  Parameter init_out_none : forall (p : nat * nat) (rs : rd.t),
    out (init p rs) = None.

  (** **init_out_ppair.** The first non-[None] output on the [step]
      trajectory from [init] is a [PPair] (consumer: 65-T3 seeded-loader
      entry, 65-S1/S2 [Hppair] transfer). *)
  Parameter init_out_ppair : forall (p : nat * nat) (rs : rd.t) (k : nat)
      (r : PrepareRes ctx.A ctx.P),
    out (iter step k (init p rs)) = Some r ->
    exists pa1 pa2, r = PPair ctx.A ctx.P pa1 pa2.

  (** **init_cycle_bound.** Uniform cap on [cycle_bound] at seeded
      initial states (consumer: 65-T3 [global_cycle_bound] caps, 65-S1/S2). *)
  Parameter init_cycle_bound : nat.

  Parameter cycle_bound_init : forall (p : nat * nat) (rs : rd.t),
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
  Parameter corr_prepare : forall (a1 a2 : nat) (rs : rd.t),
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
  Parameter corr_prepare_done : forall (a1 a2 : nat) (rs : rd.t) (k : nat)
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
    rd.mem (rd_state (step s)) b = rd.mem (rd_state s) b.

End LoaderSig.
