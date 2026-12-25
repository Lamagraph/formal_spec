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
 * the new agents to memory, (b) perform the rewiring (which *is* writing port
 * fields, and unifies the old→new rewires with the RHS wire connections, P10),
 * and (c) detect the newly-created active pairs on the boundary and emit
 * save-requests to the active-pairs storage.
 *
 * **Locality (DECIDE-P1).** The processor is *local* (DECIDE-R7): it never
 * sees the net as a whole — only the delta + the two seams it drives (the
 * writer, the storage). The global [raw_splice]-based soundness stays a
 * **composition-layer** law, not the processor's.
 *
 * **The two seams (DECIDE-P2).**
 * * **Writer** = a **pure "write addr+data as-is"** seam
 *   ([MemoryWriterSig]): opaque [t] + a window [mem] + [write : t -> nat ->
 *   cfg.D -> t], carrying the **write contract** ([write_correct],
 *   [write_local]). **No structural encoding or conversion** in the writer.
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
 * [done] / [wr_state] / [st_state] / [res] / [cycle_bound] / [progress]);
 * **six relational laws** stated in terms of the seams' behavior, plus the
 * **correspondence law** ([corr_apply], P1): from the initial state, the
 * delta is fully applied within [cycle_bound] cycles, and at that cycle the
 * [wr_state] / [st_state] / [res] windows equal the pure core [apply]'s three
 * results (**propositional equality**) — the machine↔core refinement.
 *
 * **Layering.** [ReductionResultProcessor] sits in the **Arch** layer, at the
 * same level as [Allocator] / [Reducer] / [ActivePairsStorage]. It
 * [Require Import]s [ClockDomain] (for [ClockCfg]), [Util] (for [iter]),
 * [Agent] (for [PreparedAgent] and [EncParams] / [port_field]),
 * [ComputeUnitContext] (for the shared label type [A] and encoding [P]),
 * [LamaGraph.INet.Net] (for [port_ref]), [Allocator] (for [RegionCfg] /
 * [AllocatorSig]), [Mem] (for [MemCfg] / [MemSig]), and [ActivePairsStorage]
 * (for [ActivePairsStorageSig] / [save_pair] / [SaveRes]). Dependency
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
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import ClockDomain.
Require Import Util.
Require Import Rtl.
Require Import Ltl.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.INet.Net.
Require Import Allocator.
Require Import Mem.
Require Import ActivePairsStorage.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** Processor configuration *)

(** [ProcessorParams ctx] packages the **local** parameter of the processor
    interface: the **memory-form write-data** [D] (the asymmetric word type
    the writer accepts). The label type [A] and the encoding [P] come from
    the **shared compute-unit context** [ctx] ([ComputeUnitContext], Option C,
    task #92) — shared by construction with the other components, not carried
    here. It is a **module type** (rather than a record) because
    [ReductionResultProcessorSig] is parameterized by it, and Rocq
    module-type parameters must be module types. A concrete configuration is
    a module providing the parameter, e.g. [Module MyCfg : ProcessorParams
    MyCtx. Definition D := .... End MyCfg.]. *)
Module Type ProcessorParams (ctx : ComputeUnitContext).
  (** The **memory-form (asymmetric) write-data**: the word type the writer
      accepts. The processor hands the writer already-re-encoded data
      (DECIDE-P2). *)
  Parameter D : Type.
End ProcessorParams.

(**************************************************************************)
(** ** The writer seam *)

(** [MemoryWriterSig clk ctx cfg] is the **pure "write addr+data as-is"** seam
    (DECIDE-P2): opaque [t] + a window [mem] + [write], carrying the
    **write contract** (the two laws [write_correct], [write_local]).
    **No structural encoding or conversion** in the writer — it writes the
    data as-is. The label type [ctx.A] and the encoding [ctx.P] come from the
    **shared compute-unit context** [ctx] (Option C, task #92); [cfg]
    contributes the word type [cfg.D].
    * [mem s a] is the **word stored at address [a]** in the state [s]. It is
      the window into the opaque state [t] (used by the contract laws to
      observe the written state).
    * [write s a d] **writes** the word [d] to address [a], returning the
      updated state.
    * The seam mirrors [MemoryReaderSig] on the read side (a pure,
      synchronous operation); a concrete [MemoryWriterSig] instance is a
      future task — it can be built on the clocked [MemSig] or a simpler
      register file. The processor depends only on the pure seam. *)
Module Type MemoryWriterSig (clk : ClockCfg) (ctx : ComputeUnitContext)
    (cfg : ProcessorParams ctx).
  Parameter t : Type.
  Parameter mem : t -> nat -> cfg.D.
  Parameter write : t -> nat -> cfg.D -> t.
  (** [decode w] is the decode function for writer words (65-S1b). *)
  Parameter decode : cfg.D -> option (PreparedAgent ctx.A ctx.P).

  (**************************************************************************)
  (** ** The clocked port (the per-cycle trajectory) *)

  (** [step s r] advances the writer by **one cycle**: the next state after
      consuming the write-port request [r] ([None] = no request this cycle).
      It is the per-cycle transition of the **clocked** writer (the held-request
      handshake: a request is held on the port across its latency cycles until
      it completes). *)
  Parameter step : t -> option (nat * cfg.D) -> t.

  (** [write_out s r] is the **write acknowledgement** this cycle: [true] when
      the in-flight write **completes**, [false] otherwise. A write requires no
      response value, only an ack. *)
  Parameter write_out : t -> option (nat * cfg.D) -> bool.

  (** [in_flight s] is [true] iff a write request is **in flight** in the state
      [s] (presented on the port and not yet completed). It is the quiescence
      predicate: the driver consults it before presenting a new request. *)
  Parameter in_flight : t -> bool.

  (** [cycle_bound s r] is the **uniform bound** on the number of cycles to
      complete the in-flight write request [r], computable from the state [s]
      and the port input. *)
  Parameter cycle_bound : t -> option (nat * cfg.D) -> nat.

  (** **progress.** From any state [s] with a **write request** [Some (a, d)]
      presented on the port, the write **completes** ([write_out = true]) within
      [cycle_bound s (Some (a, d))] cycles. The request is **held** on the port
      across the [n] cycles (the held-request handshake). *)
  Parameter progress : forall (s : t) (a : nat) (d : cfg.D),
    exists n, n <= cycle_bound s (Some (a, d)) /\
      write_out (iter (fun s' => step s' (Some (a, d))) n s) (Some (a, d)) = true.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress law (issue #92, S24) *)

  (** [sig_state (a, d) s] is the **state waveform** of the writer from
      start state [s] with the request [Some (a, d)] **held** on the port:
      the [Rtl.sig] trajectory of the input-specialized step driven by the
      constant [tt] input (a named instance of [unfold], A2/A3). *)
  Definition sig_state (a : nat) (d : cfg.D) (s : t) : Rtl.sig t :=
    unfold s (fun st _ => step st (Some (a, d))) (sig_const tt).

  (** The waveform is the held-request [iter] trajectory. *)
  Lemma sig_state_iter : forall (a : nat) (d : cfg.D) (s : t) (k : nat),
    sig_state a d s k = iter (fun s' => step s' (Some (a, d))) k s.
  Proof. intros a d s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of [progress]: from cycle 0,
      the held write completes within [cycle_bound s (Some (a, d))] on the
      [sig_state] waveform, stated as a [LeadsTo] so the [Ltl]/[LtlTac]
      layer fires on it. Derived from [progress] via [sig_state_iter]. *)
  Lemma progress_sig : forall (s : t) (a : nat) (d : cfg.D),
    LeadsTo (cycle_bound s (Some (a, d)))
      (fun k => k = 0)
      (fun k => write_out (sig_state a d s k) (Some (a, d)) = true).
  Proof.
    intros s a d. unfold LeadsTo. intros k Hk0. subst k.
    destruct (progress s a d) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (**************************************************************************)
  (** ** The contract — the two laws *)

  (** **write_correct.** [write s a d] sets the address [a] to [d]: [mem (write
      s a d) a = d]. *)
  Parameter write_correct : forall (s : t) (a : nat) (d : cfg.D),
    mem (write s a d) a = d.

  (** **write_local.** A write to [a] changes **no other** address [b <> a]:
      [b] holds the same word after the write as before. *)
  Parameter write_local : forall (s : t) (a : nat) (d : cfg.D),
    forall b, b <> a -> mem (write s a d) b = mem s b.
End MemoryWriterSig.

(**************************************************************************)
(** ** The input — the concretized delta *)

(** [ApplyDesc A P] is the **concretized delta** (the processor's input,
    DECIDE-P3):
    * [ad_nodes] — the new agents: (concrete id, **symmetric** agent);
    * [ad_rewire] — the rewiring: (old endpoint, new endpoint), **plus** the
      RHS wire connections (pairs of new endpoint, new endpoint) — the wires
      are **unified with the rewiring** (P10: a RHS wire is a direct
      port-to-port connection in the interface, not an independent addressed
      entity).
    The agents are in **symmetric** form (the main port carries its target);
    the processor is the **only** component that sees agents in symmetric
    form. The processor re-encodes symmetric→asymmetric before writing. *)
Record ApplyDesc (A : Type) (P : EncParams) := mkApplyDesc {
  ad_nodes  : list (nat * PreparedAgent A P);
  ad_rewire : list (port_ref * port_ref)
}.
Arguments ad_nodes {A P} _.
Arguments ad_rewire {A P} _.
Arguments mkApplyDesc {A P} _ _.

(**************************************************************************)
(** ** The processor response *)

(** [ApplyRes] is the **processor response**:
    * [AApplied] — all writes + rewiring done, all new pairs saved (or OOM'd);
    * [AOom] — a save-request hit storage OOM (the writes are still applied;
      the pair is dropped, matching the concrete OOM behavior).
    It distinguishes "**applied**" (an [ApplyRes] value) from the **error**
    case (OOM on save). (Mirrors the storage's [SaveRes] / [GetRes].) *)
Inductive ApplyRes := AApplied | AOom.

(**************************************************************************)
(** ** The processor interface *)

(** [ReductionResultProcessorSig clk ctx cfg wr ap_alloc_cfg ap_alloc
    ap_mem_cfg ap_mem st] is the **abstract reduction-result processor** for
    the clock domain [clk.dom], the shared compute-unit context [ctx] (the
    label type [ctx.A], the encoding [ctx.P]), the configuration [cfg] (the
    write-data [cfg.D]), the writer [wr], and the active-pairs storage [st]
    (backed by the active-pairs allocator [ap_alloc] / region [ap_alloc_cfg]
    and the active-pairs memory [ap_mem] / configuration [ap_mem_cfg]): one
    interface, swappable internals. An implementation provides the **pure
    helpers** (the encoding + the boundary detector), the **pure core**
    ([apply]) and proofs of the six contract laws, and the **machine**
    (DECIDE-P5): the opaque state [state], the operations [init] / [step],
    the windows [done] / [wr_state] / [st_state] / [res] / [cycle_bound], and
    the proof of the [progress] law. The concrete write strategy, the
    encoding, and the boundary detection are implementation details — they
    are how an implementation discharges the contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]. It is unused in the
      signature body — it pins the clock domain on the interface, mirroring
      [ReducerSig] / [AllocatorSig] / [ActivePairsStorageSig].
    * [ctx : ComputeUnitContext] is the **shared compute-unit context**
      (Option C, task #92): the label type [ctx.A] and the encoding [ctx.P]
      are shared by construction with the other components of the compute
      unit — the composition instantiates the context once and passes it to
      every component.
    * [cfg : ProcessorParams ctx] packages the write-data (DECIDE-P2/P3); the
      label type and the encoding come from [ctx].
    * [wr : MemoryWriterSig clk ctx cfg] is the **writer** the processor drives
      (DECIDE-P2): the processor threads the writer's state [wr.t] through
      [apply] and the machine.
    * [ap_alloc_cfg : RegionCfg] / [ap_alloc : AllocatorSig clk ap_alloc_cfg]
      and [ap_mem_cfg : MemCfg] / [ap_mem : MemSig clk ap_mem_cfg] are the
      **backing components** of the active-pairs storage (the active-pairs
      allocator + memory). They are declared so the reworked storage sig
      [st] can be named (the storage's state is the combined state of the
      backing components).
    * [st : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem]
      is the **storage** the processor drives (DECIDE-P2): the processor
      threads the storage's state [st.t] (= [ap_alloc.t * ap_mem.t]) through
      [apply] and the machine, calling [save_pair] per detected pair.
    * The **pure core is kept** (A1: [apply] stays pure and time-free); the
      **machine is added** (the per-cycle trajectory, A1/A2). The machine
      state is **local** (the processing phase + in-flight data — the delta,
      the writer state, the storage state, the pending writes/saves), **not**
      global — the processor never sees the net/memory/stack.
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (types, operations, and the law statements) are all
      [Parameter]s — an implementing module supplies the definitions and the
      proofs. *)
Module Type ReductionResultProcessorSig (clk : ClockCfg) (ctx : ComputeUnitContext)
    (cfg : ProcessorParams ctx) (wr : MemoryWriterSig clk ctx cfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (st : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem).

  (**************************************************************************)
  (** ** Pure helpers (time-free, A1) *)

  (** [enc_nodes nodes] is the **node encoding** (the encoding boundary,
      DECIDE-P3): the list of (address, word) pairs for the new agents — the
      faithful symmetric→asymmetric re-encoding of each agent (via
      [pack_pf_main] / [pack_pf_aux] for the port fields, plus the payload).
      The **exact** word layout is an implementation detail; the contract
      constrains the **addresses** (Law 2) and the **faithfulness** is
      discharged by the implementation. *)
  Parameter enc_nodes : list (nat * PreparedAgent ctx.A ctx.P) -> list (nat * cfg.D).

  (** [enc_rewire rewires] is the **rewire encoding**: the list of (address,
      word) pairs for the rewiring (the new endpoint written at the old
      endpoint's location — "rewiring is writing"). The rewiring unifies the
      old→new rewires and the RHS wire connections (P10), so a single encoding
      covers both. *)
  Parameter enc_rewire : list (port_ref * port_ref) -> list (nat * cfg.D).

  (** [encode d] is the **whole encoding**: the concatenation of the node and
      rewire encodings (Law 1 pins this). *)
  Parameter encode : ApplyDesc ctx.A ctx.P -> list (nat * cfg.D).

  (** [new_boundary_pairs d] is the **boundary detector** (DECIDE-P4): the
      newly-created active pairs — main-port→main-port links among the result
      agents (detected on the *symmetric* form, where the main port carries
      its target), deduped, excluding pairs already present in the storage.
      Both addresses of each pair are available for storage. *)
  Parameter new_boundary_pairs : ApplyDesc ctx.A ctx.P -> list (nat * nat).

  (**************************************************************************)
  (** ** Pure core (A1) *)

  (** [apply wr0 st0 d] is the **pure core**: it applies the delta [d] to the
      writer state [wr0] and the storage state [st0], returning the final
      writer state, the final storage state, and the response. It is a single
      pure, time-free operation (A1: no state, no clock). The per-cycle
      trajectory is the **machine** below, not the core. *)
  Parameter apply : wr.t -> st.t -> ApplyDesc ctx.A ctx.P -> wr.t * st.t * ApplyRes.

  (**************************************************************************)
  (** ** The contract — the six laws *)

  (** **Law 1 — encode_correct.** [encode d] is the **concatenation** of the
      node and rewire encodings. This pins [encode] as the union of the two
      per-kind encodings (no fabrication, no loss at the concatenation level).
      (The wire encoding is gone — P10: the wires are unified with the
      rewiring, so [enc_rewire] covers them.) *)
  Parameter encode_correct : forall (d : ApplyDesc ctx.A ctx.P),
    encode d = enc_nodes (ad_nodes d) ++ enc_rewire (ad_rewire d).

  (** **Law 2 — nodes_written.** Every (address, word) pair in the node
      encoding is at the address of a node in the delta: the node writes are
      placed at the nodes' concrete ids (the **addresses** are correct; the
      **words** — the faithful re-encoding — are discharged by the
      implementation). *)
  Parameter nodes_written : forall (nodes : list (nat * PreparedAgent ctx.A ctx.P))
        (a : nat) (w : cfg.D),
    In (a, w) (enc_nodes nodes)
    -> exists id : nat, exists pa : PreparedAgent ctx.A ctx.P, In (id, pa) nodes /\ a = id.

  (** **Law 3 — rewire_applied.** Every (address, word) pair in the rewire
      encoding is at the address of an old endpoint of a rewire in the delta:
      the rewire writes are placed at the old endpoints' locations
      ("rewiring is writing"). (The rewiring unifies the old→new rewires and
      the RHS wire connections, P10.) *)
  Parameter rewire_applied : forall (rewires : list (port_ref * port_ref))
        (a : nat) (w : cfg.D),
    In (a, w) (enc_rewire rewires)
    -> exists old : port_ref, exists new : port_ref, In (old, new) rewires /\ a = fst old.

  (** **Law 4 — boundary_pairs_saved.** The processor saves **exactly** the
      newly-created boundary pairs, observed through the storage's [stored]
      window (a multiset, up to [Permutation]):
      * **No fabrication (always):** [stored st'] is a permutation of
        [stored st0 ++ l] for some [l] drawn entirely from
        [new_boundary_pairs d] — nothing outside the new boundary pairs is
        ever added to the storage.
      * **No loss (on success):** if [res = AApplied] (every save succeeded),
        then [stored st'] is a permutation of
        [stored st0 ++ new_boundary_pairs d] — every new boundary pair is
        stored, none dropped.
      (On [AOom], some saves were dropped — the [l] in the no-fabrication
      clause is then a proper sub-multiset of [new_boundary_pairs d].) *)
  Parameter boundary_pairs_saved : forall (wr0 : wr.t) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (wr' : wr.t) (st' : st.t) (res : ApplyRes),
    apply wr0 st0 d = (wr', st', res)
    -> (exists (l : list (nat * nat)),
          Permutation (st.stored st') (st.stored st0 ++ l)
          /\ Forall (fun p => In p (new_boundary_pairs d)) l)
       /\ (res = AApplied ->
             Permutation (st.stored st') (st.stored st0 ++ new_boundary_pairs d)).

  (** **Law 5 — no_fabrication.** Every word in the final writer state is
      either **unchanged** from the initial state (no write to that address)
      or is a word from [encode d] (a write to that address): the final
      memory is **fully explained** by the initial memory + the encoded
      writes — no address holds a word that came from nowhere. (The
      complementary "no loss" direction — every write in [encode d] lands,
      modulo a later write to the same address overwriting it — needs
      last-occurrence semantics over the opaque [write] and is pinned by the
      implementation, not the signature.) *)
  Parameter no_fabrication : forall (wr0 : wr.t) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (wr' : wr.t) (st' : st.t) (res : ApplyRes),
    apply wr0 st0 d = (wr', st', res)
    -> forall a, wr.mem wr' a = wr.mem wr0 a
                 \/ In (a, wr.mem wr' a) (encode d).

  (** **Law 6 — oom_only_on_save.** The OOM is **only** from a save: if the
      response is [AOom], then the storage **ended full** — the backing
      allocator's region is **full** ([ap_alloc.region_full (fst st')] — no
      free cell in the region, where [st'] is the final storage state and
      [fst st'] its allocator component). (The memory writes are unaffected by
      the OOM — they always land.) Derivation: an OOM means some save hit a
      full storage (the storage's [save_oom_full], now the region-full
      condition); a failed save is a no-op ([save_oom_unchanged]); the
      processor only saves (never gets), so once full the storage stays full —
      hence the final storage's allocator is full. Conversely, with no boundary
      pairs to save, the response is [AApplied]. The region-full condition is
      named once in [AllocatorSig.region_full]. *)
  Parameter oom_only_on_save : forall (wr0 : wr.t) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (wr' : wr.t) (st' : st.t) (res : ApplyRes),
    apply wr0 st0 d = (wr', st', res)
    -> (res = AOom -> ap_alloc.region_full (fst st'))
       /\ (new_boundary_pairs d = nil -> res = AApplied).

  (**************************************************************************)
  (** ** Decode laws (65-S1b) *)

  (** **apply_decode_nodes.** In the final state of [apply], every node
      [d] writes decodes to its [pa] (final-state law; consumer: 65-S1b). *)
  Parameter apply_decode_nodes : forall (wr0 : wr.t) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (wr' : wr.t) (st' : st.t) (res : ApplyRes),
    apply wr0 st0 d = (wr', st', res)
    -> forall (a : nat) (pa : PreparedAgent ctx.A ctx.P),
         In (a, pa) (ad_nodes d) -> wr.decode (wr.mem wr' a) = Some pa.

  (** **apply_decode_rewire.** A rewire entry whose old endpoint decoded
      before [apply] still decodes after, with the same label and with the
      rewired aux target at port [snd old] (consumer: 65-S1b). *)
  Parameter apply_decode_rewire : forall (wr0 : wr.t) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (wr' : wr.t) (st' : st.t) (res : ApplyRes),
    apply wr0 st0 d = (wr', st', res)
    -> forall (old new : port_ref),
         In (old, new) (ad_rewire d) ->
         forall (pa1 : PreparedAgent ctx.A ctx.P),
           wr.decode (wr.mem wr0 (fst old)) = Some pa1 ->
           exists (pa2 : PreparedAgent ctx.A ctx.P) (pf : port_field ctx.P),
             wr.decode (wr.mem wr' (fst old)) = Some pa2 /\
             pa_label pa2 = pa_label pa1 /\
             nth_error (pa_ports pa2) (snd old) = Some pf /\
             aux_target pf = Some new.

  (** **encode_empty.** The empty delta encodes to no writes (65-S1b). *)
  Parameter encode_empty : encode (mkApplyDesc nil nil) = nil.

  (**************************************************************************)
  (** ** The machine — the *how* — Moore (DECIDE-P5) *)

  (** [state] is the processor's **opaque machine state**. It is **local**: it
      carries the processing phase + in-flight data (the delta, the writer
      state, the storage state, the pending writes/saves), **not** the
      net/memory/stack. Its layout is an implementation detail; the only
      windows into it are [done] / [wr_state] / [st_state] / [res] /
      [cycle_bound]. (Mirrors the [ReducerSig] / [LoaderSig] opaque-state
      pattern.) *)
  Parameter state : Type.

  (** [init d wr0 st0] creates the **initial state** from the delta [d], the
      initial writer state [wr0], and the initial storage state [st0]. The
      delta and the initial states are **baked into** the state, so [step]
      needs no per-cycle input (Moore, DECIDE-P5). *)
  Parameter init : ApplyDesc ctx.A ctx.P -> wr.t -> st.t -> state.

  (** [step s] advances the machine by **one cycle**: the next state after
      [s]. It is the per-cycle transition (A2: state changes only by an
      explicit step; there is no implicit "the step takes N cycles"). The
      per-cycle trajectory is how the processor **sequentially** issues the
      writes and save-requests (one or a few per cycle). *)
  Parameter step : state -> state.

  (** [done s] is [true] when the delta has been **fully applied** (all
      writes + rewiring done, all new pairs saved or OOM'd). *)
  Parameter done : state -> bool.

  (** [wr_state s] is the **writer state** threaded through the processor's
      machine state [s]: the final writer state the apply has reached. It is
      the window that lets the composition read back the writer state the
      processor threaded (the correspondence law tying it to the pure core
      [apply]'s final writer state is added in S5). *)
  Parameter wr_state : state -> wr.t.

  (** [st_state s] is the **storage state** threaded through the processor's
      machine state [s]: the final storage state the apply has reached. It is
      the window that lets the composition read back the storage state the
      processor threaded (the correspondence law tying it to the pure core
      [apply]'s final storage state is added in S5). *)
  Parameter st_state : state -> st.t.

  (** [res s] is the **processor response** in the state [s]: [Some r] (where
      [r] is [AApplied] / [AOom]) when the delta has been **fully applied**,
      [None] otherwise (still in flight). It is the window that ties the
      machine's output to the pure core [apply]'s response (the correspondence
      law is added in S5). *)
  Parameter res : state -> option ApplyRes.

  (** [cycle_bound s] is the **uniform bound** on the number of cycles to
      [done] from [s]. The bound is a function of the state (the size of the
      delta), not a fixed parameter. *)
  Parameter cycle_bound : state -> nat.

  (** **init_done_false.** A freshly seeded processor is not done yet
      (consumer: 65-T3 entry [well_configured], 65-S1/S2). *)
  Parameter init_done_false : forall (d : ApplyDesc ctx.A ctx.P) (wr0 : wr.t) (st0 : st.t),
    done (init d wr0 st0) = false.

  (** **init_wr_state.** A freshly seeded processor threads the initial
      writer state (consumer: 65-T3 entry [well_configured], 65-S1/S2). *)
  Parameter init_wr_state : forall (d : ApplyDesc ctx.A ctx.P) (wr0 : wr.t) (st0 : st.t),
    wr_state (init d wr0 st0) = wr0.

  (** **init_st_state.** A freshly seeded processor threads the initial
      storage state (consumer: 65-T3 entry [well_configured], 65-S1/S2). *)
  Parameter init_st_state : forall (d : ApplyDesc ctx.A ctx.P) (wr0 : wr.t) (st0 : st.t),
    st_state (init d wr0 st0) = st0.

  (** **init_cycle_bound.** Uniform cap on [cycle_bound] at seeded
      initial states (consumer: 65-T3 [global_cycle_bound] caps, 65-S1/S2). *)
  Parameter init_cycle_bound : nat.

  Parameter cycle_bound_init : forall (d : ApplyDesc ctx.A ctx.P) (wr0 : wr.t) (st0 : st.t),
    cycle_bound (init d wr0 st0) <= init_cycle_bound.

  (** [progress] is the **progress law** (A10): from any non-done state [s],
      the delta is fully applied within [cycle_bound s] cycles. It is
      **per-delta** and **uniformly bounded**, and **local** — over the
      processor's own [state], no net/global state in the contract. *)
  Parameter progress : forall (s : state),
    done s = false -> exists n : nat, n <= cycle_bound s /\ done (iter step n s) = true.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress law (issue #92, S24) *)

  (** [sig_state s] is the **state waveform** of the processor from start
      state [s]: the [Rtl.sig] trajectory of the input-independent [step]
      driven by the constant [tt] input (a named instance of [unfold],
      A2/A3). *)
  Definition sig_state (s : state) : Rtl.sig state :=
    unfold s (fun st _ => step st) (sig_const tt).

  (** The waveform is the [iter] trajectory. *)
  Lemma sig_state_iter : forall (s : state) (k : nat),
    sig_state s k = iter step k s.
  Proof. intros s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of [progress]: from a non-done
      start state [s], [done] holds within [cycle_bound s] on the
      [sig_state] waveform, stated as a [LeadsTo] so the [Ltl]/[LtlTac]
      layer fires on it. Derived from [progress] via [sig_state_iter]. *)
  Lemma progress_sig : forall (s : state), done s = false ->
    LeadsTo (cycle_bound s)
      (fun k => k = 0 /\ done s = false)
      (fun k => done (sig_state s k) = true).
  Proof.
    intros s Hdone. unfold LeadsTo. intros k [Hk0 _]. subst k.
    destruct (progress s Hdone) as [n [Hn Hdone2]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hdone2.
  Qed.

  (** [done_sticky]: once [done] is [true], it stays [true] under [step]
      (completion is latched: a fully-applied delta stays applied). This
      makes the [done] predicate on the [step] trajectory monotone, which the
      composition's per-phase progress argument (the [CtlApply -> CtlFree1]
      transition bound) needs. (Mirrors [LoaderSig.out_sticky].) *)
  Parameter done_sticky : forall (s : state),
    done s = true -> done (step s) = true.

  (**************************************************************************)
  (** ** The correspondence law (P1) *)

  (** **corr_apply.** From the initial state [init d wr0 st0], there is a cycle
      [k] within [cycle_bound (init d wr0 st0)] at which the machine has
      **fully applied** the delta ([done = true]), and at [k] the [wr_state] /
      [st_state] / [res] windows equal the pure core [apply wr0 st0 d]'s three
      results (**propositional equality**). *)
  Parameter corr_apply : forall (d : ApplyDesc ctx.A ctx.P) (wr0 : wr.t) (st0 : st.t),
    exists k, k <= cycle_bound (init d wr0 st0) /\
      match apply wr0 st0 d with
      | (wr', st', ares) =>
          done (iter step k (init d wr0 st0)) = true /\
          wr_state (iter step k (init d wr0 st0)) = wr' /\
          st_state (iter step k (init d wr0 st0)) = st' /\
          res (iter step k (init d wr0 st0)) = Some ares
      end.

  (** **corr_apply_done.** At any [done] iterate from [init d wr0 st0], the
      [wr_state]/[st_state]/[res] windows equal the pure core
      [apply wr0 st0 d] (consumer: 65-S1/S2 stay/advance lemmas, 65-S5
      packaging). *)
  Parameter corr_apply_done : forall (d : ApplyDesc ctx.A ctx.P) (wr0 : wr.t) (st0 : st.t) (k : nat),
    done (iter step k (init d wr0 st0)) = true ->
    match apply wr0 st0 d with
    | (wr', st', ares) =>
        wr_state (iter step k (init d wr0 st0)) = wr' /\
        st_state (iter step k (init d wr0 st0)) = st' /\
        res (iter step k (init d wr0 st0)) = Some ares
    end.

  (** **step_wr_state_local.** One step from an [init d wr0 st0] iterate
      changes [wr_state] only at addresses in [encode d] (consumer: 65-S1/S2
      stay/advance lemmas, 65-S5 packaging). *)
  (** **step_wr_state_local.** One step from an [init d wr0 st0] iterate
      changes [wr_state] only at addresses in [encode d] (consumer: 65-S1/S2
      stay/advance lemmas, 65-S5 packaging). *)
  Parameter step_wr_state_local : forall (d : ApplyDesc ctx.A ctx.P) (wr0 : wr.t) (st0 : st.t) (k : nat) (b : nat),
    ~ In b (map fst (encode d)) ->
    wr.mem (wr_state (step (iter step k (init d wr0 st0)))) b =
    wr.mem (wr_state (iter step k (init d wr0 st0))) b.

  (** **step_decode_rewire_label.** One machine step preserves the decode
      label at a rewire old endpoint (consumer: 65-S2 [apply_stay];
      placed here, next to [step_wr_state_local], since [step]/[init]/
      [wr_state] are only declared in the machine section above). *)
  Parameter step_decode_rewire_label : forall (d : ApplyDesc ctx.A ctx.P)
      (wr0 : wr.t) (st0 : st.t) (k : nat) (old new : port_ref),
    In (old, new) (ad_rewire d) ->
    forall pa, wr.decode (wr.mem (wr_state (iter step k (init d wr0 st0))) (fst old)) = Some pa ->
    exists pa', wr.decode (wr.mem (wr_state (step (iter step k (init d wr0 st0)))) (fst old)) = Some pa' /\
                pa_label pa' = pa_label pa.

End ReductionResultProcessorSig.
