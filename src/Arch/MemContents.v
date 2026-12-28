(**
 * MemContents — the CU's single memory contents view.
 *
 * This module defines [MemorySig], the **pure contents view** of the
 * co-processor's main memory: the opaque state [t], the single window
 * [mem] into it, and the swappable [decode] from a stored word to a
 * prepared agent, together with the derived pure [read] operation.
 * It is the one memory the loader reads through and the processor
 * writes through — by construction, there is no second view and no
 * bridge between two views (issue #100).
 *
 * [MemorySig] is a **pure view only** (A1: combinational, time-free):
 * it has no clocked port — no [step], response window, [in_flight], or
 * [progress] law. The per-cycle trajectory is a separate concern,
 * owned by the machines that thread [t] ([LoaderSig],
 * [ReductionResultProcessorSig]); cycle-accuracy of a concrete
 * hardware memory lives in the clocked machine in [Mem], which extends the same
 * [MemView] contents window with the two-port Mealy machine.
 * [clk : ClockCfg] is a module-type parameter (A4): it is unused in
 * the signature body and pins the clock domain on the interface,
 * mirroring the clocked memory machine / [ReducerSig] / [AllocatorSig].
 *
 * The [t] / [mem] / [init] declarations come from [MemView] (the
 * single source of truth for the contents window); this module adds
 * only the agent [decode] and the derived [read]. The two laws
 * ([read_correct], [read_mem_stable]) are derived inside this module
 * type from the definition of [read], not assumed.
 *)

Require Import ClockDomain.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.Mem.

Open Scope nat_scope.

(**************************************************************************)
(** ** The memory contents view *)

(** [MemorySig clk ctx cfg] is the **pure contents view** of one
    memory for the clock domain [clk.dom], the shared context [ctx]
    (the label type [ctx.A], the encoding [ctx.P]), and the
    configuration [cfg] (the word type [cfg.D]): one interface,
    swappable internals. An implementation provides the opaque state
    [t], the window [mem], the initial state [init] (via [MemView]),
    and the swappable [decode] function; [read] and its two laws are
    derived here.
    * [mem s a] is the **word stored at address [a]** in the state [s]
      — the window into the opaque state [t] (the single source of
      truth for the contents).
    * [decode w] is the **decode function**: the agent decoded from the
      word [w], or [None] if [w] does not decode to an agent (a
      **swappable parameter** — the encoding is an implementation
      detail; the contract is encoding-agnostic).
    * [read s a] **reads** the agent at address [a] from the memory
      state [s], returning the unchanged state together with the
      result: [(s, Some pa)] on success, [(s, None)] if the word at
      [a] did not decode to an agent. It is **derived** from [mem] and
      [decode]: a pure read changes no state. *)
Module Type MemorySig (clk : ClockCfg) (ctx : ComputeUnitContext)
    (cfg : MemCfg).
  Include (MemView cfg).

  (** [decode w] is the **decode function**: the agent decoded from the
      word [w], or [None] if [w] does not decode to an agent. It is a
      **swappable parameter** (the encoding is an implementation
      detail). *)
  Parameter decode : cfg.D -> option (PreparedAgent ctx.A ctx.P).

  (** [read s a] **reads** the agent at address [a] from the memory
      state [s], returning the unchanged state together with the
      result: [(s, Some pa)] on success, [(s, None)] on failure.
      Derived from [mem] and [decode]: a pure read changes no state. *)
  Definition read (s : t) (a : nat) : t * option (PreparedAgent ctx.A ctx.P)
    := (s, decode (mem s a)).

  (**************************************************************************)
  (** ** The contract — the two laws (derived from [read]) *)

  (** **read_correct.** [read s a] returns [Some pa] **iff** the word
      at [a] decodes to [pa]: [decode (mem s a) = Some pa]. On
      failure, [decode (mem s a) = None]. The view fabricates no agent
      and hides none. Derived from the definition of [read]. *)
  Lemma read_correct : forall (s : t) (a : nat),
    (match read s a with
     | (_, Some pa) => decode (mem s a) = Some pa
     | (_, None)    => decode (mem s a) = None
     end).
  Proof.
    intros s a. unfold read.
    destruct (decode (mem s a)); reflexivity.
  Qed.

  (** **read_mem_stable.** A **read** changes **no** address: the
      memory contents are unchanged by a read (the view is a pure
      read; it never writes). Derived from the definition of [read],
      which returns the state unchanged. *)
  Lemma read_mem_stable : forall (s s' : t) (a : nat),
    fst (read s a) = s' -> forall b, mem s' b = mem s b.
  Proof.
    intros s s' a H b. unfold read in H. cbn in H. subst s'.
    reflexivity.
  Qed.
End MemorySig.

(**************************************************************************)
(** ** The decode parameter *)

(** [DecodeSig ctx cfg] is the **decode** parameter: the agent decoded
    from a memory word of type [cfg.D], or [None] if the word does not
    decode to an agent. It is a **swappable parameter** (the encoding is
    an implementation detail), separated from the clocked memory
    signature ([Mem.MemorySig], task #103) because memory stores and
    returns **words** and never decodes them. It has no [clk] binder
    (decode is pure, combinational) and no laws: it is a bare parameter
    the loader takes as a module binder (module binders cannot take
    term functions directly). The pure [MemorySig] above bundles the
    same [decode] with the contents view; task #103 S6 deletes it. *)
Module Type DecodeSig (ctx : ComputeUnitContext) (cfg : MemCfg).
  Parameter decode : cfg.D -> option (PreparedAgent ctx.A ctx.P).
End DecodeSig.
