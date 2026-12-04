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
 * [rd] of [LoaderSig]. The loader consumes only the **minimal contract** the
 * reader must meet ([t], [read]); the reader's own full spec (laws, machine)
 * is a separate deferred task. This keeps the loader decoupled from the
 * not-yet-specified reader — [MemoryReaderSig] is the seam.
 *
 * **DECIDE-L4 — orientation by agent type, parameterized order.** The
 * orientation order [le : A -> A -> bool] is a **module-type parameter** of
 * [LoaderParams] (explicit and swappable, not hardcoded). It is a
 * **reflexive** order (a preorder): [le a a = true], so that **same-type
 * pairs are orientable in either order** — there is **no tie-break** (the
 * order among equal types is irrelevant to the reducer, which absorbs
 * symmetry). The output satisfies [le (pa_label pa1) (pa_label pa2) = true].
 *
 * **Layering.** [ActivePairsLoader] sits in the **[Arch] layer**, above
 * [Agent] (for [PreparedAgent]) and [Memory] (for [EncParams]), and beside
 * [Reducer] / [Allocator] / [ActivePairsStorage]. It [Require Import]s
 * [ClockDomain] (for [ClockCfg]), [Memory] (for [EncParams]), and [Agent]
 * (for [PreparedAgent]). It is **region-agnostic** (no [Layout], no [Memory]
 * bundle) — it reasons about bare addresses and decoded agents.
 *
 * **The contract (three laws).** Every implementation of [LoaderSig] must
 * prove the three laws:
 * * [prepare_failure] — the loader fails iff a load fails.
 * * [prepare_correct] — the output is exactly the two loaded agents, in some
 *   order (no fabrication, no loss).
 * * [prepare_oriented] — the output is oriented by agent type
 *   ([le (pa_label pa1) (pa_label pa2) = true]).
 *
 * **What is NOT the loader's job.** No address selection (which pair to load
 * is the storage's job, #50), no reduction (the oriented pair is handed to
 * the reducer, #46/#47), no memory management (the reader decodes the agents;
 * the loader never reads/writes the memory regions), and no orientation
 * policy beyond [le] (the order is the parameter, not a hardcoded choice).
 *
 * **Deferred scope (out of this module).** The **memory reader's full spec**
 * ([MemoryReaderSig] is the minimal seam; the reader's laws and machine are
 * a separate task); the **storage/reducer handshake** (the per-cycle protocol
 * that feeds the loader's [init] and consumes its [out]); and **concrete
 * implementations** (a two-phase load, a pipelined load, ...) — including the
 * **concrete machine** (the per-cycle [step] + the discharge of the
 * [progress] law). The signature's satisfiability is established when an
 * implementation is built.
 *)

Require Import ClockDomain.
Require Import Memory.
Require Import Agent.

(**************************************************************************)
(** ** The loader configuration *)

(** [LoaderParams] packages the three parameters of the loader interface:
    the label type [A], the encoding [P], and the orientation order [le]. It
    is a **module type** (rather than a record) because [LoaderSig] is
    parameterized by it, and Rocq module-type parameters must be module types
    (a module type cannot be parameterized directly by terms such as
    [A : Type]). A concrete configuration is a module providing the three
    parameters, e.g. [Module MyCfg : LoaderParams. Definition A := nat.
    Definition P := .... Definition le := Nat.leb. End MyCfg.].
    * [le] is a **reflexive** order (a preorder): [le a a = true], so that
      **same-type pairs are orientable in either order** — there is **no
      tie-break** (DECIDE-L4: the order among equal types is irrelevant to
      the reducer, which absorbs symmetry). *)
Module Type LoaderParams.
  (** The label type. *)
  Parameter A : Type.

  (** The encoding. *)
  Parameter P : EncParams.

  (** The orientation order on the label type (reflexive; DECIDE-L4). *)
  Parameter le : A -> A -> bool.
End LoaderParams.

(**************************************************************************)
(** ** The memory reader seam *)

(** [MemoryReaderSig cfg] is the **minimal contract** the memory reader must
    meet for the loader to consume it (DECIDE-L3): the reader's **opaque
    state** [t] and the **pure read** operation [read]. The reader is a
    **sibling component** (like [ActivePairsStorageSig]); its own full spec
    (laws, machine) is a separate deferred task — this module type is the
    **seam** the loader is parameterized by, keeping the loader decoupled
    from the not-yet-specified reader.
    * [read s a] **reads** the agent at address [a] from the reader state
      [s], returning the updated state together with the result:
      * [(s', Some pa)] — success: the agent at [a] decoded to [pa];
      * [(_, None)] — failure: the address [a] did not decode to an agent. *)
Module Type MemoryReaderSig (cfg : LoaderParams).
  Parameter t : Type.
  Parameter read : t -> nat -> t * option (PreparedAgent cfg.A cfg.P).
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

(** [LoaderSig clk cfg rd] is the **abstract active-pairs loader** for the
    clock domain [clk.dom], the configuration [cfg] (the label type [cfg.A],
    the encoding [cfg.P], the orientation order [cfg.le]), and the memory
    reader [rd]: one interface, swappable internals. An implementation
    provides the **pure core** — the single pure operation [prepare] and
    proofs of the three contract laws. The concrete load strategy is an
    implementation detail — it is how an implementation discharges the
    contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
      reg_init, fsm_at). It is unused in the signature body — it pins the
      clock domain on the interface (every inhabitant is clock-parametrized),
      mirroring [ReducerSig] / [AllocatorSig] / [ActivePairsStorageSig].
    * [cfg : LoaderParams] packages the label type, the encoding, and the
      orientation order (DECIDE-L4).
    * [rd : MemoryReaderSig cfg] is the **memory reader** the loader drives
      (DECIDE-L3): the loader threads the reader's state [rd.t] through
      [prepare] and the machine.
    * The **pure core is kept** (A1: [prepare] stays pure and time-free).
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (types, operations, and the law statements) are all
      [Parameter]s — an implementing module supplies the definitions and the
      proofs. *)
Module Type LoaderSig (clk : ClockCfg) (cfg : LoaderParams) (rd : MemoryReaderSig cfg).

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
                   -> rd.t * option (PreparedAgent cfg.A cfg.P * PreparedAgent cfg.A cfg.P).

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
        (pa1 pa2 : PreparedAgent cfg.A cfg.P),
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
        (pa1 pa2 : PreparedAgent cfg.A cfg.P),
    snd (prepare s (a1, a2)) = Some (pa1, pa2)
    -> cfg.le (pa_label pa1) (pa_label pa2) = true.

End LoaderSig.
