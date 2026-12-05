(**
 * ReductionResultProcessor — the abstract reduction-result processor
 * interface (signature only).
 *
 * This module defines the **abstract reduction-result processor** — the
 * interface that **applies the reduction delta to the co-processor's global
 * state**: one interface, swappable internals. The machine is a functor over
 * [ReductionResultProcessorSig], and different implementations plug in without
 * changing the machine. **The concrete write strategy, the encoding, and the
 * boundary detection are implementation details** — they are how an
 * implementation discharges the contract, not part of it.
 *
 * **The processor's role — the delta-applier + encoding boundary + boundary
 * detector (DECIDE-P1).** The processor is the **"apply the delta to global
 * state"** piece that [Reducer] explicitly excludes from its own contract
 * (DECIDE-R7). It sits at the end of the dataflow:
 * [ActivePairsStorage -> Loader -> Reducer -> [Processor] -> memory writes +
 * save-requests -> ActivePairsStorage]. Its single responsibility: consume the
 * reduction delta and apply it to the co-processor's global state — (a) write
 * the new agents to memory, (b) write the new wires to memory, (c) perform the
 * rewiring (which *is* writing port fields), and (d) detect the
 * newly-created active pairs on the boundary and emit save-requests to the
 * active-pairs storage.
 *
 * **Locality (DECIDE-P1).** The processor is *local* (DECIDE-R7): it never
 * sees the net as a whole — only the delta + the two seams it drives (the
 * writer, the storage). The global [raw_splice]-based soundness stays a
 * **composition-layer** law, not the processor's.
 *
 * **The two seams (DECIDE-P2).**
 * * **Writer** = a **pure "write addr+data as-is"** seam
 *   ([MemoryWriterSig]): opaque [t] + a window [mem] + [write : t -> nat ->
 *   cfg.D -> t]. **No structural encoding or conversion** in the writer.
 *   [cfg.D] is the memory-form (asymmetric) write-data; the processor hands it
 *   already-re-encoded data. The seam mirrors [MemoryReaderSig] on the read
 *   side (a pure, synchronous operation); a concrete [MemoryWriterSig]
 *   instance is a future task — it can be built on the clocked [MemSig] or a
 *   simpler register file.
 * * **Storage** = **thread [st.t]** and reuse
 *   [ActivePairsStorageSig.save_pair] per detected pair. No new storage seam
 *   type; the OOM response stays visible to the processor.
 *
 * **The input (DECIDE-P3).** [ApplyDesc] carries **symmetric** agents; the
 * processor is the **only** component that sees agents in symmetric form. The
 * reducer emits symmetric; the processor re-encodes symmetric→asymmetric
 * before writing.
 *
 * **Boundary detection (DECIDE-P4).** **Exact** main-port→main-port detection
 * on the *symmetric* form ([new_boundary_pairs d]): a newly-created active
 * pair is one whose main port (port 0) of an agent in the result targets the
 * main port of another agent; both addresses are available for storage. The
 * global "exactly the concrete [new_active_pairs]" equivalence is a
 * composition-layer law, not the processor's.
 *
 * **The machine (DECIDE-P5).** **Moore** machine ([init d wr st] / [step] /
 * [done] / [cycle_bound] / [progress]); **seven relational laws** stated in
 * terms of the seams' behavior.
 *
 * **Layering.** [ReductionResultProcessor] sits in the **Arch** layer, at the
 * same level as [Allocator] / [Reducer] / [ActivePairsStorage]. It
 * [Require Import]s [ClockDomain] (for [ClockCfg]), [Util] (for [iter]),
 * [Memory] (for [EncParams] / [port_field]), [Agent] (for [PreparedAgent]),
 * [LamaGraph.INet.Net] (for [port_ref]), and [ActivePairsStorage] (for
 * [ActivePairsStorageSig] / [save_pair] / [CapCfg] / [SaveRes]). Dependency
 * direction stays acyclic: Arch→Arch / Arch→INet.
 *
 * **What is NOT the processor's job.**
 * * **No splice computation.** Computing the splice is the reducer's job.
 * * **No allocation.** Managing which addresses are free/live is the
 *   allocator's job.
 * * **No orientation.** Orienting the active pair is the loader's job.
 * * **No global soundness.** The global [raw_splice]-based soundness is a
 *   composition-layer law.
 * * **No concrete writer/storage.** The concrete writer and storage
 *   implementations are separate tasks.
 *
 * **Deferred scope (out of this module).** Concrete implementations —
 * including the **concrete Moore machine** (the per-cycle [step] + the
 * discharge of the [progress] law); the **concrete encoding** (the
 * symmetric→asymmetric re-encoding via [pack_pf_main] / [pack_pf_aux]); and
 * the **instantiation** of [cfg.D] to a concrete word type. The signature's
 * satisfiability is established when an implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import ClockDomain.
Require Import Util.
Require Import Memory.
Require Import Agent.
Require Import LamaGraph.INet.Net.
Require Import ActivePairsStorage.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** Processor configuration *)

(** [ProcessorParams] packages the term parameters of the processor: the
    **label type** [A], the **encoding** [P], and the **memory-form
    write-data** [D] (the asymmetric word type the writer accepts).
    * It is a **module type** (rather than a record) because
      [ReductionResultProcessorSig] is parameterized by it, and Rocq
      module-type parameters must be module types. *)
Module Type ProcessorParams.
  (** The **label type** (the agent label). *)
  Parameter A : Type.

  (** The **encoding** (the port-field encoding parameters). *)
  Parameter P : EncParams.

  (** The **memory-form (asymmetric) write-data**: the word type the writer
      accepts. The processor hands the writer already-re-encoded data
      (DECIDE-P2). *)
  Parameter D : Type.
End ProcessorParams.

(**************************************************************************)
(** ** The writer seam *)

(** [MemoryWriterSig cfg] is the **pure "write addr+data as-is"** seam
    (DECIDE-P2): opaque [t] + a window [mem] + [write]. **No structural
    encoding or conversion** in the writer — it writes the data as-is.
    * [mem s a] is the **word stored at address [a]** in the state [s]. It is
      the window into the opaque state [t] (used by the contract laws to
      observe the written state).
    * [write s a d] **writes** the word [d] to address [a], returning the
      updated state.
    * The seam mirrors [MemoryReaderSig] on the read side (a pure,
      synchronous operation); a concrete [MemoryWriterSig] instance is a
      future task — it can be built on the clocked [MemSig] or a simpler
      register file. The processor depends only on the pure seam. *)
Module Type MemoryWriterSig (cfg : ProcessorParams).
  Parameter t : Type.
  Parameter mem : t -> nat -> cfg.D.
  Parameter write : t -> nat -> cfg.D -> t.
End MemoryWriterSig.

(**************************************************************************)
(** ** The input — the concretized delta *)

(** [ApplyDesc A P] is the **concretized delta** (the processor's input,
    DECIDE-P3):
    * [ad_nodes] — the new agents: (concrete id, **symmetric** agent);
    * [ad_wires] — the new wires: (wire-slot, (end1, end2));
    * [ad_rewire] — the rewiring: (old endpoint, new endpoint).
    The agents are in **symmetric** form (the main port carries its target);
    the processor is the **only** component that sees agents in symmetric
    form. The processor re-encodes symmetric→asymmetric before writing. *)
Record ApplyDesc (A : Type) (P : EncParams) := mkApplyDesc {
  ad_nodes  : list (nat * PreparedAgent A P);
  ad_wires  : list (nat * (nat * nat));
  ad_rewire : list (port_ref * port_ref)
}.
Arguments ad_nodes {A P} _.
Arguments ad_wires {A P} _.
Arguments ad_rewire {A P} _.

(**************************************************************************)
(** ** The processor response *)

(** [ApplyRes] is the **processor response**:
    * [AApplied] — all writes + rewiring done, all new pairs saved (or OOM'd);
    * [AOom] — a save-request hit storage OOM (the writes are still applied;
      the pair is dropped, matching the concrete OOM behavior).
    It distinguishes "**applied**" (an [ApplyRes] value) from the **error**
    case (OOM on save). (Mirrors the storage's [SaveRes] / [GetRes].) *)
Inductive ApplyRes := AApplied | AOom.
