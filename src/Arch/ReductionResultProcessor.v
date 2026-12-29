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
 * **The memory view (DECIDE-P2).** The processor writes through the
 * clocked two-port memory machine ([Mem.MemorySig], #103): the machine
 * consumes pre-step write acknowledgements and drives the write port
 * jointly with the memory through [joint_step] / [joint_traj]; the pure
 * core [apply] is stated over a contents function, and the machine laws
 * ([corr_apply_done], [step_wr_state_local], and the decode laws) pin
 * the resulting contents. Decode is the separate swappable [DecodeSig].
 * No separate writer seam exists; a concrete [Mem.MemorySig] instance
 * is a future task. * **Storage** = **thread [st.t]** and reuse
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
 * **The machine (DECIDE-P5).** **Moore** machine ([init d st0] / [step] /
 * [done] / [wr_req] / [st_state] / [res] / [cycle_bound] / [progress]);
 * **six relational laws** stated in terms of the seams' behavior, plus the
 * **correspondence law** ([corr_apply], P1): from the initial state, the
 * delta is fully applied within [cycle_bound] cycles, and at that cycle the
 * memory contents / [st_state] / [res] windows equal the pure core [apply]'s three
 * results (**propositional equality**) — the machine↔core refinement.
 *
 * **Layering.** [ReductionResultProcessor] sits in the **Arch** layer, at the
 * same level as [Allocator] / [Reducer] / [ActivePairsStorage]. It
 * [Require Import]s [ClockDomain] (for [ClockCfg]), [Util] (for [iter]),
 * [Agent] (for [PreparedAgent] and [EncParams] / [port_field]),
 * [ComputeUnitContext] (for the shared label type [A] and encoding [P]),
 * [LamaGraph.INet.Net] (for [port_ref]), [Allocator] (for [RegionCfg] /
 * [AllocatorSig]), [Mem] (for [MemCfg] / [MemorySig]), and [ActivePairsStorage]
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
 * the **instantiation** of [mem_cfg.D] to a concrete word type. The signature's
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
Require Import LtlTac.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.INet.Net.
Require Import Allocator.
Require Import Mem.
Require Import MemContents.
Require Import ActivePairsStorage.

Open Scope nat_scope.
Open Scope list_scope.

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
    ap_mem_cfg ApMem st] is the **abstract reduction-result processor** for
    the clock domain [clk.dom], the shared compute-unit context [ctx] (the
    label type [ctx.A], the encoding [ctx.P]), the configuration [cfg] (the
    write-data [mem_cfg.D]), the writer [wr], and the active-pairs storage [st]
    (backed by the active-pairs allocator [ap_alloc] / region [ap_alloc_cfg]
    and the active-pairs memory [ApMem] / configuration [ap_mem_cfg]): one
    interface, swappable internals. An implementation provides the **pure
    helpers** (the encoding + the boundary detector), the **pure core**
    ([apply]) and proofs of the six contract laws, and the **machine**
    (DECIDE-P5): the opaque state [state], the operations [init] / [step],
    the windows [done] / [wr_req] / [st_state] / [res] / [cycle_bound], and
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
    * [mem_cfg : MemCfg] is the **memory configuration** (the word type
      [mem_cfg.D], the memory-form write-data); the label type and the
      encoding come from [ctx].
    * [MemClk : Mem.MemorySig clk mem_cfg] is the **clocked memory** the
      processor drives (DECIDE-P2, port-driven #103 S3): the processor
      presents write requests through the Moore window [wr_req] and the
      memory steps jointly with it via [joint_step]. The pure core
      [apply] works over the memory **contents function**
      ([nat -> mem_cfg.D]); only [MemClk.mem] pointwise is pinned by
      the memory laws.
    * [ap_alloc_cfg : RegionCfg] / [ap_alloc : AllocatorSig clk ap_alloc_cfg]
      and [ap_mem_cfg : MemCfg] / [ApMem : Mem.MemorySig clk ap_mem_cfg] are the
      **backing components** of the active-pairs storage (the active-pairs
      allocator + memory). They are declared so the reworked storage sig
      [st] can be named (the storage's state is the combined state of the
      backing components).
    * [st : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ApMem]
      is the **storage** the processor drives (DECIDE-P2): the processor
      threads the storage's state [st.t] (= [ap_alloc.t * ApMem.t]) through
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
    (mem_cfg : MemCfg) (MemClk : Mem.MemorySig clk mem_cfg)
    (Dec : DecodeSig ctx mem_cfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ApMem : Mem.MemorySig clk ap_mem_cfg)
    (st : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ApMem).

  (**************************************************************************)
  (** ** Pure helpers (time-free, A1) *)

  (** [enc_nodes nodes] is the **node encoding** (the encoding boundary,
      DECIDE-P3): the list of (address, word) pairs for the new agents — the
      faithful symmetric→asymmetric re-encoding of each agent (via
      [pack_pf_main] / [pack_pf_aux] for the port fields, plus the payload).
      The **exact** word layout is an implementation detail; the contract
      constrains the **addresses** (Law 2) and the **faithfulness** is
      discharged by the implementation. *)
  Parameter enc_nodes : list (nat * PreparedAgent ctx.A ctx.P) -> list (nat * mem_cfg.D).

  (** [enc_rewire rewires] is the **rewire encoding**: the list of (address,
      word) pairs for the rewiring (the new endpoint written at the old
      endpoint's location — "rewiring is writing"). The rewiring unifies the
      old→new rewires and the RHS wire connections (P10), so a single encoding
      covers both. *)
  Parameter enc_rewire : list (port_ref * port_ref) -> list (nat * mem_cfg.D).

  (** [encode d] is the **whole encoding**: the concatenation of the node and
      rewire encodings (Law 1 pins this). *)
  Parameter encode : ApplyDesc ctx.A ctx.P -> list (nat * mem_cfg.D).

  (** [new_boundary_pairs d] is the **boundary detector** (DECIDE-P4): the
      newly-created active pairs — main-port→main-port links among the result
      agents (detected on the *symmetric* form, where the main port carries
      its target), deduped, excluding pairs already present in the storage.
      Both addresses of each pair are available for storage. *)
  Parameter new_boundary_pairs : ApplyDesc ctx.A ctx.P -> list (nat * nat).

  (**************************************************************************)
  (** ** Pure core (A1) *)

  (** [apply c0 st0 d] is the **pure core**: it applies the delta [d] to the
      memory contents function [c0] and the storage state [st0], returning
      the final contents function, the final storage state, and the
      response. It is a single pure, time-free operation (A1: no state, no
      clock). The per-cycle trajectory is the **machine** below, not the
      core. *)
  Parameter apply : (nat -> mem_cfg.D) -> st.t -> ApplyDesc ctx.A ctx.P -> (nat -> mem_cfg.D) * st.t * ApplyRes.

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
        (a : nat) (w : mem_cfg.D),
    In (a, w) (enc_nodes nodes)
    -> exists id : nat, exists pa : PreparedAgent ctx.A ctx.P, In (id, pa) nodes /\ a = id.

  (** **Law 3 — rewire_applied.** Every (address, word) pair in the rewire
      encoding is at the address of an old endpoint of a rewire in the delta:
      the rewire writes are placed at the old endpoints' locations
      ("rewiring is writing"). (The rewiring unifies the old→new rewires and
      the RHS wire connections, P10.) *)
  Parameter rewire_applied : forall (rewires : list (port_ref * port_ref))
        (a : nat) (w : mem_cfg.D),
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
  Parameter boundary_pairs_saved : forall (c0 : nat -> mem_cfg.D) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (c' : nat -> mem_cfg.D) (st' : st.t) (res : ApplyRes),
    apply c0 st0 d = (c', st', res)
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
  Parameter no_fabrication : forall (c0 : nat -> mem_cfg.D) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (c' : nat -> mem_cfg.D) (st' : st.t) (res : ApplyRes),
    apply c0 st0 d = (c', st', res)
    -> forall a, c' a = c0 a
                 \/ In (a, c' a) (encode d).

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
  Parameter oom_only_on_save : forall (c0 : nat -> mem_cfg.D) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (c' : nat -> mem_cfg.D) (st' : st.t) (res : ApplyRes),
    apply c0 st0 d = (c', st', res)
    -> (res = AOom -> ap_alloc.region_full (fst st'))
       /\ (new_boundary_pairs d = nil -> res = AApplied).

  (**************************************************************************)
  (** ** Decode laws (65-S1b) *)

  (** **apply_decode_nodes.** In the final state of [apply], every node
      [d] writes decodes to its [pa] (final-state law; consumer: 65-S1b). *)
  Parameter apply_decode_nodes : forall (c0 : nat -> mem_cfg.D) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (c' : nat -> mem_cfg.D) (st' : st.t) (res : ApplyRes),
    apply c0 st0 d = (c', st', res)
    -> forall (a : nat) (pa : PreparedAgent ctx.A ctx.P),
         In (a, pa) (ad_nodes d) -> Dec.decode (c' a) = Some pa.

  (** **apply_decode_rewire.** A rewire entry whose old endpoint decoded
      before [apply] still decodes after, with the same label and with the
      rewired aux target at port [snd old] (consumer: 65-S1b). *)
  Parameter apply_decode_rewire : forall (c0 : nat -> mem_cfg.D) (st0 : st.t)
        (d : ApplyDesc ctx.A ctx.P) (c' : nat -> mem_cfg.D) (st' : st.t) (res : ApplyRes),
    apply c0 st0 d = (c', st', res)
    -> forall (old new : port_ref),
         In (old, new) (ad_rewire d) ->
         forall (pa1 : PreparedAgent ctx.A ctx.P),
           Dec.decode (c0 (fst old)) = Some pa1 ->
           exists (pa2 : PreparedAgent ctx.A ctx.P) (pf : port_field ctx.P),
             Dec.decode (c' (fst old)) = Some pa2 /\
             pa_label pa2 = pa_label pa1 /\
             nth_error (pa_ports pa2) (snd old) = Some pf /\
             aux_target pf = Some new.

  (** **encode_empty.** The empty delta encodes to no writes (65-S1b). *)
  Parameter encode_empty : encode (mkApplyDesc nil nil) = nil.

  (**************************************************************************)
  (** ** The machine — the *how* — Moore (DECIDE-P5), port-driven (#103 S3) *)

  (** [state] is the processor's **opaque machine state**. It is **local**: it
      carries the processing phase + in-flight data (the delta, the storage
      state, the pending writes/saves), **not** the net/memory/stack — the
      memory state is carried by the composition ([cu_mem]) and stepped
      jointly with the processor via [joint_step]. Its layout is an
      implementation detail; the only windows into it are [done] /
      [wr_req] / [st_state] / [res] / [cycle_bound]. *)
  Parameter state : Type.

  (** [init d st0] creates the **initial state** from the delta [d] and the
      initial storage state [st0]. The delta and the initial storage state
      are **baked into** the state; the memory state is threaded separately
      by the composition, so [step] needs no per-cycle input beyond the
      memory's pre-step ack (Moore, DECIDE-P5). *)
  Parameter init : ApplyDesc ctx.A ctx.P -> st.t -> state.

  (** [step s ack] advances the machine by **one cycle**, consuming the
      memory's **pre-step ack** [ack] ([MemClk.write_out] evaluated on the
      current memory state with [wr_req s] held). The per-cycle trajectory
      is how the processor **sequentially** issues the writes and
      save-requests (one or a few per cycle). *)
  Parameter step : state -> bool -> state.

  (** [done s] is [true] when the delta has been **fully applied** (all
      writes + rewiring done, all new pairs saved or OOM'd). *)
  Parameter done : state -> bool.

  (** [wr_req s] is the **write request** presented by state [s] on the
      memory's write port: [Some (a, w)] while the write of [w] to [a] is
      to be held, [None] when no write is pending. It is a Moore window:
      the request is read from the current state before stepping. *)
  Parameter wr_req : state -> option (nat * mem_cfg.D).

  (** [st_state s] is the **storage state** threaded through the processor's
      machine state [s]: the storage state the apply has reached. It is the
      window that lets the composition read back the storage state the
      processor threaded. *)
  Parameter st_state : state -> st.t.

  (** [res s] is the **processor response** in the state [s]: [Some r] (where
      [r] is [AApplied] / [AOom]) when the delta has been **fully applied**,
      [None] otherwise (still in flight). It is the window that ties the
      machine's output to the pure core [apply]'s response. *)
  Parameter res : state -> option ApplyRes.

  (**************************************************************************)
  (** ** The joint processor/memory drive *)

  (** [joint_step (s, ms)] advances the processor [s] and the clocked
      memory [ms] by **one cycle**: the processor consumes the memory's
      pre-step ack for its current request, and the memory steps with the
      read port idle and the processor's [wr_req] held on the write port.
      The ack is evaluated on the **pre-step** memory state — the same
      state whose [wr_req] is held — so the pair is a well-defined
      simultaneous update. *)
  Definition joint_step (p : state * MemClk.t) : state * MemClk.t :=
    match p with
    | (s, ms) => (step s (MemClk.write_out ms None (wr_req s)),
                  MemClk.step ms None (wr_req s))
    end.

  (** [joint_traj k s ms] is the [k]-fold [joint_step] trajectory from the
      processor state [s] and memory state [ms]. *)
  Definition joint_traj (k : nat) (s : state) (ms : MemClk.t) : state * MemClk.t :=
    iter joint_step k (s, ms).

  Lemma joint_traj_0 : forall (s : state) (ms : MemClk.t),
    joint_traj 0 s ms = (s, ms).
  Proof. intros s ms. reflexivity. Qed.

  Lemma joint_traj_S : forall (k : nat) (s : state) (ms : MemClk.t),
    joint_traj (S k) s ms = joint_step (joint_traj k s ms).
  Proof. intros k s ms. unfold joint_traj. apply iter_step. Qed.

  (**************************************************************************)
  (** ** The [wr_req] laws *)

  (** **wr_req_encode.** A write requested along the joint trajectory from
      [init d st0] is a write of [encode d]: no request outside the delta's
      encoding is ever presented. *)
  Parameter wr_req_encode : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t)
      (ms0 : MemClk.t) (k : nat) (aw : nat * mem_cfg.D),
    wr_req (fst (joint_traj k (init d st0) ms0)) = Some aw -> In aw (encode d).

  (** **wr_req_stable_waiting.** With no ack ([false]) the request is
      stable: a request that has not completed is re-presented unchanged. *)
  Parameter wr_req_stable_waiting : forall (s : state),
    wr_req (step s false) = wr_req s.

  (** **wr_req_none_when_done.** Once [done], no write is pending. *)
  Parameter wr_req_none_when_done : forall (s : state),
    done s = true -> wr_req s = None.

  (** **wr_req_none_stable.** An absent request stays absent under a
      no-ack step (derived from [wr_req_stable_waiting]). *)
  Lemma wr_req_none_stable : forall (s : state),
    wr_req s = None -> wr_req (step s false) = None.
  Proof. intros s H. rewrite wr_req_stable_waiting. exact H. Qed.

  (**************************************************************************)
  (** ** The [done] / [res] laws *)

  (** **done_res_consistent.** [done] and [res] agree: a done state has a
      response, a non-done state has none. *)
  Parameter done_res_consistent : forall (s : state),
    (done s = true -> exists ares, res s = Some ares)
    /\ (done s = false -> res s = None).

  (** **res_stable.** Once done, the response is latched under every ack. *)
  Parameter res_stable : forall (s : state) (ack : bool),
    done s = true -> res (step s ack) = res s.

  (** **done_sticky.** Once [done] is [true], it stays [true] under [step]
      for every ack (completion is latched: a fully-applied delta stays
      applied). This makes the [done] predicate on the joint trajectory
      monotone, which the composition's per-phase progress argument needs. *)
  Parameter done_sticky : forall (s : state) (ack : bool),
    done s = true -> done (step s ack) = true.

  (**************************************************************************)
  (** ** Initial-state laws *)

  (** **init_done_false.** A freshly seeded processor is not done yet. *)
  Parameter init_done_false : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t),
    done (init d st0) = false.

  (** **init_st_state.** A freshly seeded processor threads the initial
      storage state. *)
  Parameter init_st_state : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t),
    st_state (init d st0) = st0.

  (**************************************************************************)
  (** ** The cycle bound *)

  (** [cycle_bound s ack] is the **uniform bound** on the number of cycles
      to [done] from [s] when the ack [ack] is held. The bound is a
      function of the state (the size of the delta), not a fixed parameter. *)
  Parameter cycle_bound : state -> bool -> nat.

  (** [cycle_bound_step_mono]: [cycle_bound] is **monotone non-increasing**
      under one step (any ack): stepping does not increase the bound
      evaluated with any ack. *)
  Parameter cycle_bound_step_mono : forall (s : state) (ack1 ack2 : bool),
    cycle_bound (step s ack1) ack2 <= cycle_bound s ack2.

  (** **init_cycle_bound.** Uniform cap on [cycle_bound] at seeded initial
      states (for the held-ack evaluation). *)
  Parameter init_cycle_bound : nat.

  Parameter cycle_bound_init : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t),
    cycle_bound (init d st0) true <= init_cycle_bound.

  (**************************************************************************)
  (** ** The progress laws *)

  (** **progress.** From any non-done state [s], holding the ack [true]
      reaches [done] within [cycle_bound s true] cycles (the processor-side
      bound, ignoring memory latency). *)
  Parameter progress : forall (s : state),
    done s = false -> exists n, n <= cycle_bound s true /\ done (iter (fun s' => step s' true) n s) = true.

  (** [write_bound ms0 d] is the **memory-latency allowance** for the
      delta [d] from memory state [ms0]: the fold-max of
      [MemClk.cycle_bound ms0 None (Some aw)] over [encode d] — the slowest
      single encoded write, with the read port idle. *)
  Definition write_bound (ms0 : MemClk.t) (d : ApplyDesc ctx.A ctx.P) : nat :=
    fold_right (fun aw acc => Nat.max (MemClk.cycle_bound ms0 None (Some aw)) acc) 0 (encode d).

  (** **progress_joint.** From any cycle [k] of the joint trajectory from
      [init d st0] / [ms0], [done] is reached within
      [S (cycle_bound (fst (joint_traj k ...)) true) * S (write_bound ms0 d)]
      further cycles: each processor step is allowed one memory-latency
      window, and the [S] factors cover the strict progress step. The
      bound is stated from an arbitrary [k] so the composition can restart
      the argument mid-phase. *)
  Parameter progress_joint : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t)
      (ms0 : MemClk.t) (k : nat),
    exists n, n <= S (cycle_bound (fst (joint_traj k (init d st0) ms0)) true) * S (write_bound ms0 d)
              /\ done (fst (joint_traj (k + n) (init d st0) ms0)) = true.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress law *)

  (** [sig_state s ms] is the **joint state waveform** from processor state
      [s] and memory state [ms]: the [Rtl.sig] trajectory of [joint_step]
      driven by the constant [tt] input (a named instance of [unfold],
      A2/A3). *)
  Definition sig_state (s : state) (ms : MemClk.t) : Rtl.sig (state * MemClk.t) :=
    unfold (s, ms) (fun st _ => joint_step st) (sig_const tt).

  (** The waveform is the [joint_traj] trajectory. *)
  Lemma sig_state_iter : forall (s : state) (ms : MemClk.t) (k : nat),
    sig_state s ms k = joint_traj k s ms.
  Proof. intros s ms k. unfold sig_state, joint_traj. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of [progress_joint]: from the
      seeded joint state, [done] holds within the joint bound on the
      [sig_state] waveform, stated as a [LeadsTo] so the [Ltl]/[LtlTac]
      layer fires on it. Derived from [progress_joint] via
      [sig_state_iter]. *)
  Lemma progress_sig : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t) (ms0 : MemClk.t),
    LeadsTo (S (cycle_bound (init d st0) true) * S (write_bound ms0 d))
      (fun k => k = 0 /\ done (init d st0) = false)
      (fun k => done (fst (sig_state (init d st0) ms0 k)) = true).
  Proof.
    intros d st0 ms0. ltl_leadsto. destruct Hphi as [Hk0 _]. subst k.
    destruct (progress_joint d st0 ms0 0) as [n [Hn Hdone]].
    simpl in Hn. simpl in Hdone.
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hdone.
  Qed.

  (**************************************************************************)
  (** ** The correspondence law (P1) *)

  (** **corr_apply_done.** At any [done] joint iterate from
      [init d st0] / [ms0], the memory contents pointwise, [st_state] and
      [res] equal the pure core [apply]'s three results for the initial
      contents function [fun a => MemClk.mem ms0 a]. *)
  Parameter corr_apply_done : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t)
      (ms0 : MemClk.t) (k : nat),
    done (fst (joint_traj k (init d st0) ms0)) = true ->
    match apply (fun a => MemClk.mem ms0 a) st0 d with
    | (c', st', ares) =>
        (forall a, MemClk.mem (snd (joint_traj k (init d st0) ms0)) a = c' a) /\
        st_state (fst (joint_traj k (init d st0) ms0)) = st' /\
        res (fst (joint_traj k (init d st0) ms0)) = Some ares
    end.

  (** **corr_apply.** From the initial joint state there is a cycle [k]
      within the joint bound at which the machine has **fully applied**
      the delta ([done = true]), and at [k] the memory contents
      pointwise, [st_state] and [res] equal the pure core [apply]'s
      three results. Derived from [progress_joint] and
      [corr_apply_done]. *)
  Lemma corr_apply : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t) (ms0 : MemClk.t),
    exists k, k <= S (cycle_bound (init d st0) true) * S (write_bound ms0 d) /\
      match apply (fun a => MemClk.mem ms0 a) st0 d with
      | (c', st', ares) =>
          done (fst (joint_traj k (init d st0) ms0)) = true /\
          (forall a, MemClk.mem (snd (joint_traj k (init d st0) ms0)) a = c' a) /\
          st_state (fst (joint_traj k (init d st0) ms0)) = st' /\
          res (fst (joint_traj k (init d st0) ms0)) = Some ares
      end.
  Proof.
    intros d st0 ms0.
    destruct (progress_joint d st0 ms0 0) as [n [Hn Hdone]].
    simpl in Hn. simpl in Hdone.
    exists n. split; [lia|].
    destruct (apply (fun a => MemClk.mem ms0 a) st0 d) as [[c' st'] ares] eqn:E.
    simpl.
    pose proof (corr_apply_done d st0 ms0 n) as Hcd.
    rewrite E in Hcd. simpl in Hcd.
    simpl in Hdone.
    destruct (Hcd Hdone) as [Hmem [Hst Hres]].
    split; [exact Hdone|]. split; [exact Hmem|]. split; assumption.
  Qed.

  (** **step_wr_state_local.** One joint step from a [joint_traj] iterate
      changes the memory contents only at addresses in [encode d]
      (derived from the memory laws and [wr_req_encode]). *)
  Lemma step_wr_state_local : forall (d : ApplyDesc ctx.A ctx.P) (st0 : st.t)
      (ms0 : MemClk.t) (k : nat) (b : nat),
    ~ In b (map fst (encode d)) ->
    MemClk.mem (snd (joint_step (joint_traj k (init d st0) ms0))) b =
    MemClk.mem (snd (joint_traj k (init d st0) ms0)) b.
  Proof.
    intros d st0 ms0 k b Hnin.
    destruct (joint_traj k (init d st0) ms0) as [s ms] eqn:Etraj.
    unfold joint_step. simpl.
    destruct (wr_req s) as [[a w] |] eqn:Er.
    - assert (Hba : b <> a).
      { intro Hb. apply Hnin. subst b.
        assert (Hin : In (a, w) (encode d)).
        { apply (wr_req_encode d st0 ms0 k (a, w)).
          rewrite Etraj. simpl. exact Er. }
        exact (in_map _ _ (a, w) Hin). }
      destruct (MemClk.write_out ms None (Some (a, w))) eqn:Eack.
      + apply (MemClk.write_local ms a w None Eack b Hba).
      + apply (MemClk.no_write_no_change ms None (Some (a, w)) Eack b).
    - pose proof (MemClk.no_write_req_no_completion ms None) as Hfalse.
      apply (MemClk.no_write_no_change ms None None Hfalse b).
  Qed.

  (** **step_decode_rewire_label.** One joint step preserves the decode
      label at a rewire old endpoint. *)
  Parameter step_decode_rewire_label : forall (d : ApplyDesc ctx.A ctx.P)
      (st0 : st.t) (ms0 : MemClk.t) (k : nat) (old new : port_ref),
    In (old, new) (ad_rewire d) ->
    forall pa, Dec.decode (MemClk.mem (snd (joint_traj k (init d st0) ms0)) (fst old)) = Some pa ->
    exists pa', Dec.decode (MemClk.mem (snd (joint_step (joint_traj k (init d st0) ms0))) (fst old)) = Some pa' /\
                pa_label pa' = pa_label pa.

  (** **joint_wr_req_none_write_quiescent.** Along a joint trajectory
      starting from a write-quiescent memory state, once the
      processor presents no write request ([wr_req = None]) the
      memory is write-quiescent: the request can only become [None]
      on a step whose ack is given (otherwise
      [wr_req_stable_waiting] keeps it), which clears the window by
      [MemClk.in_flight_write_clear_on_ack], and subsequent
      idle-write steps preserve it by
      [MemClk.idle_write_preserves_quiescence]. *)
  Lemma joint_wr_req_none_write_quiescent : forall (d : ApplyDesc ctx.A ctx.P)
      (st0 : st.t) (ms0 : MemClk.t) (k : nat),
    MemClk.in_flight_write ms0 = false ->
    wr_req (fst (joint_traj k (init d st0) ms0)) = None ->
    MemClk.in_flight_write (snd (joint_traj k (init d st0) ms0)) = false.
  Proof.
    intros d st0 ms0 k. induction k; intros Hq Hreq.
    - simpl. exact Hq.
    - rewrite joint_traj_S in Hreq |- *.
      destruct (joint_traj k (init d st0) ms0) as [s ms] eqn:Etraj.
      simpl in Hreq |- *.
      destruct (wr_req s) as [aw |] eqn:Er.
      + destruct (MemClk.write_out ms None (Some aw)) eqn:Eack.
        * apply (MemClk.in_flight_write_clear_on_ack ms None (Some aw) Eack).
        * exfalso.
          pose proof (wr_req_stable_waiting s) as Hstable.
          rewrite Hstable in Hreq. rewrite Er in Hreq. discriminate.
      + pose proof (IHk Hq) as IH. simpl in IH.
        apply (MemClk.idle_write_preserves_quiescence ms None (IH Er)).
  Qed.

  (** **joint_read_quiescent.** The joint drive holds the read port
      idle, so read-quiescence of the entry memory state propagates
      along every [joint_traj] iterate. *)
  Lemma joint_read_quiescent : forall (d : ApplyDesc ctx.A ctx.P)
      (st0 : st.t) (ms0 : MemClk.t) (k : nat),
    MemClk.in_flight_read ms0 = false ->
    MemClk.in_flight_read (snd (joint_traj k (init d st0) ms0)) = false.
  Proof.
    intros d st0 ms0 k Hrd. induction k as [| k IH].
    - rewrite joint_traj_0. cbn. exact Hrd.
    - rewrite joint_traj_S.
      destruct (joint_traj k (init d st0) ms0) as [s0 ms'] eqn:Etraj.
      unfold joint_step. simpl.
      apply (MemClk.idle_read_preserves_quiescence ms' (wr_req s0)).
      simpl in IH. exact IH.
  Qed.

End ReductionResultProcessorSig.
