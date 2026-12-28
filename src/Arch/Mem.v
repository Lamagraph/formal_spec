(**
 * Mem — the abstract memory reader/writer interface (signature only).
 *
 * This module defines the **abstract memory** — the interface that provides
 * **word-level storage** over virtual addresses: a **reader** (returns a word
 * by address) and a **writer** (accepts an address and a word and writes it),
 * each with an **independent fixed latency** (a read completes in
 * [cfg.read_lat] cycles, a write in [cfg.write_lat] cycles; DDR-like). It is
 * an **abstract module type** ([MemSig]): **one interface, swappable
 * internals**. The machine is a functor over [MemSig], and different
 * implementations (a synchronous RAM, a multi-bank pipelined memory, a DDR
 * controller) plug in without changing the machine. **The bank layout, the
 * pipeline, and the concrete handshake are implementation details** — they
 * are how an implementation discharges the contract, not part of it.
 *
 * **The machine — the *how* — is a two-port clocked machine over [t]
 * (DECIDE-M7).** The machine's state is [t] — the memory contents plus any
 * in-flight request metadata the implementation **owns** — so there is **no
 * separate machine state** beyond the initial contents [init]. The two
 * request ports are the per-cycle **inputs** (Mealy, A1: a pure
 * [state, input -> next-state, output]): the **read port** (input
 * [option nat] = a requested address, [None] = no request; output
 * [option cfg.D] = the returned word) and the **write port** (input
 * [option (nat * cfg.D)] = a [(address, word)], [None] = no request; output
 * [bool] = an ack). The **response asymmetry** (a read **returns a word**, a
 * write requires **no response value**, only an ack) is carried by the two
 * output windows ([read_out] / [write_out]).
 *
 * **The held-request handshake (DECIDE-M7).** Each port holds **one**
 * in-flight request across its latency cycles: the request is presented on
 * the port and **held** until it completes. The [progress] laws are stated
 * under this handshake (the request is held on the port across the [n]
 * cycles; the implementation guarantees it completes within the bound).
 *
 * **Read-at-complete; read-old on same-cycle conflict (DECIDE-M8).** A
 * completed read returns the contents **at its completion cycle** — the
 * start-of-cycle contents [mem s a] — so it sees every write that completed
 * **before** it, and **not** a write that completes in the **same** cycle
 * (read-old). This is what makes [ryw] hold: the read returns the value the
 * memory holds when the read completes.
 *
 * **The contract (six laws).** Every implementation of [MemSig] must prove
 * the six contract laws declared in the module type:
 * * [read_out_correct] — a completed read of [a] returns [mem s a] (the
 *   start-of-cycle contents; read-old).
 * * [write_out_correct] — a completed write of [d] to [a] sets
 *   [mem (step …) a = d].
 * * [write_local] — a completed write to [a] changes no other address.
 * * [no_write_no_change] — no write completes ⇒ the contents are unchanged.
 * * [no_write_req_no_completion] — a write completes only if a write request
 *   is held on the port ([win = None ⇒ write_out = false]).
 * * [no_read_req_no_response] — a read responds only if a read request is
 *   held on the port ([rin = None ⇒ read_out = None]).
 *
 * Together the six laws **characterize the contents evolution**: the contents
 * change **only** at the address of a **completed** write, and **only** to
 * the written value. (The two handshake laws close the gap that a
 * completion/response could occur with no request held.)
 *
 * **The progress laws (two).** [progress_read] (a read request completes
 * within [cfg.read_lat] cycles) and [progress_write] (a write request
 * completes within [cfg.write_lat] cycles). They are **per-request** and
 * **uniformly bounded** (the bound is the configured latency, a parameter of
 * [cfg], not a state-computed [cycle_bound] — DECIDE-M3), and **local** —
 * over the memory's own [t] + ports, no net/global state in the contract.
 *
 * **The RYW law (the core invariant, DECIDE-M9).** [ryw] is the
 * **read-your-writes** invariant, stated in the **full case**: if a write of
 * [d] to [a] completes, then an **arbitrary** trajectory follows (no step of
 * it completes a write to [a] — unrelated reads and writes to **other**
 * addresses are freely allowed), then a read of [a] completes, the read
 * returns exactly [d]. It is a [Parameter] every implementation must prove.
 * The derivation (documented on [ryw]) decomposes as: [write_out_correct]
 * (the write sets [mem s1 a = d]) → trajectory stability ([mem s2 a = mem
 * s1 a], by [write_local] + [no_write_no_change] + the handshake laws) →
 * [read_out_correct] (the read returns [mem s2 a]).
 *
 * **The in-flight windows (A10).** The in-flight windows are the A10
 * quiescence predicates, **per port**: [in_flight_read] indicates "a read
 * request is in flight on the read port" and [in_flight_write] indicates "a
 * write request is in flight on the write port." They enable the protocol's
 * readiness-check (the requester checks the responder's **driven** port is not
 * in flight before sending) and the pipelined extension. The per-port
 * [in_flight_read_consistent] / [in_flight_write_consistent] laws state each
 * window's relation to the handshake: the initial state is quiescent,
 * presenting a request on the port from quiescence sets the window, and
 * handling the in-flight request (the response appearing) clears it. The
 * whole-module quiescence (for A10) is the **disjunction** of the per-port
 * predicates.
 *
 * **All virtual addresses are valid (DECIDE-M6).** The interface imposes
 * **no** address-validity check: any provided virtual address can be read
 * and written. (Reading an address without a prior write gives **no**
 * guarantee on the data — there is **no** default value; DECIDE-M5.)
 *
 * **Layering.** [Mem] sits in the **Arch** layer, at the same level as
 * [Allocator] / [Reducer] / [ActivePairsStorage]. It [Require Import]s
 * [ClockDomain] (for [ClockCfg]) and [Util] (for [iter]) in addition to
 * Rocq Stdlib ([PeanoNat], [Lists]) — this is Arch→Arch, a valid downward
 * dependency. It is **region-agnostic** and **encoding-agnostic**: it reasons
 * about bare virtual addresses and words of the generic type [cfg.D], not
 * about the concrete [Memory] RTL layout.
 *
 * **What is NOT the memory's job.**
 * * **No address validity.** All addresses are valid (DECIDE-M6); the memory
 *   never rejects an address.
 * * **No decoding.** The memory stores and returns **words** of type
 *   [cfg.D]; it does not decode them into agents or any higher-level
 *   structure. (The loader's [MemorySig] contents view decodes; that is a
 *   different, higher-level abstraction.)
 * * **No allocation.** Managing which addresses are free/live is the
 *   allocator's job (#45/#49).
 *
 * **Deferred scope (out of this module).** Concrete implementations (a
 * synchronous RAM, a multi-bank pipelined memory, a DDR controller) —
 * including the **concrete two-port machine** (the per-cycle [step] + the
 * discharge of the two [progress] laws and [ryw]); the instantiation of
 * [cfg.D] to a concrete word type; and the integration with the loader's
 * [MemorySig] contents view. The signature's satisfiability is established when
 * an implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import ClockDomain.
Require Import Util.
Require Import Rtl.
Require Import Ltl.

Open Scope nat_scope.

(**************************************************************************)
(** ** Memory configuration *)

(** [MemCfg] is the configuration of one memory: the **word type** [D] and
    the two **independent latencies** — [read_lat] (the number of cycles a
    read takes) and [write_lat] (the number of cycles a write takes).
    * The word type [D] is **generic** (DECIDE-M2): the memory stores words
      of whatever type the client chooses; the interface is agnostic to the
      word's structure.
    * The latencies are **parameters** (DECIDE-M3), not a state-computed
      [cycle_bound]: a memory's latency is a fixed property of the hardware
      (DDR-like), not a function of the current state.
    * It is a **module type** (rather than a record) because [MemSig] is
      parameterized by it, and Rocq module-type parameters must be module
      types. A concrete configuration is a module providing the three
      parameters, e.g. [Module MyCfg : MemCfg. Definition D := nat.
      Definition read_lat := 3. Definition write_lat := 2. End MyCfg.]. *)
Module Type MemCfg.
  (** The **word type**: the type of the data stored at each address.
      Generic (DECIDE-M2). *)
  Parameter D : Type.

  (** The **read latency**: the number of cycles a read request takes to
      complete (DECIDE-M3). *)
  Parameter read_lat : nat.

  (** The **write latency**: the number of cycles a write request takes to
      complete (DECIDE-M3). Independent of [read_lat] (DDR-like). *)
  Parameter write_lat : nat.
End MemCfg.

(**************************************************************************)
(** ** The contents view *)

(** [MemView cfg] is the **contents-only window** into a memory: the
    opaque state [t], the single window [mem] into its contents, and
    the initial state [init] — and nothing else. It takes only the
    configuration [cfg] (the word type [cfg.D]); it has **no clock**
    and **no ports**: no [step], no [read_out] / [write_out], and no
    laws. It is the **single source of truth** for the contents view:
    every signature that needs only the contents takes a [MemView],
    and the clocked machine ([MemSig]) extends it by [Include] rather
    than restating these declarations. *)

Module Type MemView (cfg : MemCfg).

  (** [t] is the memory's **opaque state** — the contents plus any in-flight
      request metadata the implementation owns. Its layout is an
      implementation detail; the only window into the contents is [mem]. *)
  Parameter t : Type.

  (** [mem s a] is the **word stored at address [a]** in the state [s]. It
      is the *only* window into the opaque state [t] (DECIDE-M4: the window
      is the contents, the single source of truth). [init] carries **no**
      content guarantee (DECIDE-M5: no default value) — reading an address
      without a prior write gives no guarantee on the data. *)
  Parameter mem : t -> nat -> cfg.D.

  (** [init] is the initial state. It carries **no** content guarantee
      (DECIDE-M5): the contents of [init] are unspecified, and reading an
      address without a prior write gives no guarantee on the data. *)
  Parameter init : t.

End MemView.

(**************************************************************************)
(** ** The memory interface *)

(** [MemSig clk cfg] is the **abstract memory** for the clock domain
    [clk.dom] and the configuration [cfg] (the word type [cfg.D], the read
    latency [cfg.read_lat], the write latency [cfg.write_lat]): one
    interface, swappable internals. An implementation provides an opaque
    state [t], the single window [mem] into it, the initial state [init],
    the **machine** (DECIDE-M7): the per-cycle transition [step] and the
    port windows [read_out] / [write_out], and proofs of the six contract
    laws, the two [progress] laws, and the [ryw] law. The bank layout, the
    pipeline, and the concrete handshake are implementation details — they
    are how an implementation discharges the contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives
      (unfold, reg_init, fsm_at). It is unused in the signature body — it
      pins the clock domain on the interface (every inhabitant is
      clock-parametrized), mirroring [ReducerSig] / [AllocatorSig].
    * The machine's state is [t] (DECIDE-M7: no separate machine state — the
      memory already owns [t] as its state). The two request ports are the
      per-cycle **inputs** (Mealy, A1: a pure [state, input -> next-state,
      output]). The read-port input is [option nat] (a requested address;
      [None] = no request this cycle); the write-port input is
      [option (nat * cfg.D)] (a [(address, word)]; [None] = no request this
      cycle).
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (types, operations, and the law statements) are all
      [Parameter]s — an implementing module supplies the definitions and the
      proofs. *)
Module Type MemSig (clk : ClockCfg) (cfg : MemCfg).

  Include (MemView cfg).

  (**************************************************************************)
  (** ** The machine — the *how* — a two-port Mealy machine (DECIDE-M7) *)

  (** [step s rin win] advances the machine by **one cycle**: the next state
      after consuming the read-port input [rin] and the write-port input
      [win]. It is the per-cycle transition (A2: state changes only by an
      explicit step; there is no implicit "the step takes N cycles"). The
      read-port input is [option nat] (a requested address; [None] = no
      request); the write-port input is [option (nat * cfg.D)] (a
      [(address, word)]; [None] = no request). Under the **held-request
      handshake** (DECIDE-M7), a request is held on its port across its
      latency cycles until it completes. *)
  Parameter step : t -> option nat -> option (nat * cfg.D) -> t.

  (** [read_out s rin win] is the **read-port response** this cycle: [Some
      w] (the returned word) when the in-flight read **completes**, [None]
      otherwise. A completed read returns the contents at its completion
      cycle — the start-of-cycle contents [mem s a] (read-at-complete,
      read-old on same-cycle conflict; DECIDE-M8). *)
  Parameter read_out : t -> option nat -> option (nat * cfg.D) -> option cfg.D.

  (** [write_out s rin win] is the **write-port acknowledgement** this
      cycle: [true] when the in-flight write **completes**. A write requires
      **no response value**, only an ack. *)
  Parameter write_out : t -> option nat -> option (nat * cfg.D) -> bool.

  (**************************************************************************)
  (** ** The contract — the six laws *)

  (** **Law 1 — read returns the contents.** If a read of [a] **completes**
      this cycle (returning [d]), then [d = mem s a] — the **start-of-cycle**
      contents of [a]. The law holds for **any** write-port input [win]: a
      read sees the contents at its completion cycle, **not** a write that
      completes in the same cycle (read-old; DECIDE-M8). *)
  Parameter read_out_correct : forall (s : t) (a : nat) (win : option (nat * cfg.D)) (d : cfg.D),
    read_out s (Some a) win = Some d -> d = mem s a.

  (** **Law 2 — write sets the address.** If a write of [d] to [a]
      **completes** this cycle, then the address [a] holds [d] in the state
      *after* the step. The law holds for **any** read-port input [rin]. *)
  Parameter write_out_correct : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    write_out s rin (Some (a, d)) = true ->
    mem (step s rin (Some (a, d))) a = d.

  (** **Law 3 — write is local.** If a write of [d] to [a] **completes**
      this cycle, then **no other** address [b <> a] changes: [b] holds the
      same word in the state after the step as before. The law holds for
      **any** read-port input [rin]. *)
  Parameter write_local : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    write_out s rin (Some (a, d)) = true ->
    forall b, b <> a -> mem (step s rin (Some (a, d))) b = mem s b.

  (** **Law 4 — no write, no change.** If **no** write completes this cycle
      ([write_out s rin win = false]), then the contents are **unchanged**:
      every address holds the same word in the state after the step as
      before. Together with [write_out_correct] and [write_local], this
      characterizes the contents evolution: the contents change **only** at
      the address of a **completed** write, and **only** to the written
      value. *)
  Parameter no_write_no_change : forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
    write_out s rin win = false ->
    forall a, mem (step s rin win) a = mem s a.

  (** **Law 5 — no write request, no completion.** A write completes
      **only** if a write request is held on the port: with no write request
      ([win = None]), no write completes ([write_out s rin None = false]).
      This closes the gap that a write could "complete" with no request held
      (which [write_out_correct] / [write_local] would not constrain), and
      is what keeps the contents frozen when the write port is idle. *)
  Parameter no_write_req_no_completion : forall (s : t) (rin : option nat),
    write_out s rin None = false.

  (** **Law 6 — no read request, no response.** A read responds **only** if
      a read request is held on the port: with no read request
      ([rin = None]), no read responds ([read_out s None win = None]). This
      pins the handshake: each port responds only to a held request. *)
  Parameter no_read_req_no_response : forall (s : t) (win : option (nat * cfg.D)),
    read_out s None win = None.

  (**************************************************************************)
  (** ** The progress laws *)

  (** **progress_read.** From any state [s] with a **read request** [a]
      presented on the read port (held, with the write port held at [win]),
      the request **completes** — a word is returned ([read_out <> None]) —
      within [cfg.read_lat] cycles. It is **per-request** and **uniformly
      bounded** (the bound is the configured read latency, DECIDE-M3). The
      request is **held** on the port across the [n] cycles (the held-request
      handshake, DECIDE-M7). A [Parameter] every implementation must prove
      (A10: progress is a predicate on the state + ports). *)
  Parameter progress_read : forall (s : t) (a : nat) (win : option (nat * cfg.D)),
    exists n, n <= cfg.read_lat /\
      read_out (iter (fun s' => step s' (Some a) win) n s) (Some a) win <> None.

  (** **progress_write.** From any state [s] with a **write request**
      [(a, d)] presented on the write port (held, with the read port held at
      [rin]), the request **completes** — acked ([write_out = true]) —
      within [cfg.write_lat] cycles. It is **per-request** and **uniformly
      bounded** (the bound is the configured write latency, DECIDE-M3). The
      request is **held** on the port across the [n] cycles (the held-request
      handshake, DECIDE-M7). A [Parameter] every implementation must prove
      (A10). *)
  Parameter progress_write : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    exists n, n <= cfg.write_lat /\
      write_out (iter (fun s' => step s' rin (Some (a, d))) n s) rin (Some (a, d)) = true.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress laws (issue #92, S27) *)

  (** [sig_state rin win s] is the **state waveform** of the memory from
      start state [s] with the port inputs [rin] / [win] **held**: the
      [Rtl.sig] trajectory of the input-specialized step driven by the
      constant [tt] input (a named instance of [unfold], A2/A3). *)
  Definition sig_state (rin : option nat) (win : option (nat * cfg.D))
      (s : t) : Rtl.sig t :=
    unfold s (fun st _ => step st rin win) (sig_const tt).

  (** The waveform is the held-input [iter] trajectory. *)
  Lemma sig_state_iter : forall (rin : option nat) (win : option (nat * cfg.D))
      (s : t) (k : nat),
    sig_state rin win s k = iter (fun s' => step s' rin win) k s.
  Proof. intros rin win s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_read_sig.** The **folded** form of [progress_read]:
      from cycle 0 with a read request presented, a word is returned
      within [cfg.read_lat] on the [sig_state] waveform, stated as a
      [LeadsTo] so the [Ltl]/[LtlTac] layer fires on it. Derived from
      [progress_read] via [sig_state_iter]. *)
  Lemma progress_read_sig : forall (s : t) (a : nat) (win : option (nat * cfg.D)),
    LeadsTo cfg.read_lat
      (fun k => k = 0)
      (fun k => read_out (sig_state (Some a) win s k) (Some a) win <> None).
  Proof.
    intros s a win. unfold LeadsTo. intros k Hk0. subst k.
    destruct (progress_read s a win) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (** **progress_write_sig.** The **folded** form of [progress_write]:
      from cycle 0 with a write request presented, the ack appears
      within [cfg.write_lat] on the [sig_state] waveform. Derived from
      [progress_write] via [sig_state_iter]. *)
  Lemma progress_write_sig : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    LeadsTo cfg.write_lat
      (fun k => k = 0)
      (fun k => write_out (sig_state rin (Some (a, d)) s k) rin (Some (a, d)) = true).
  Proof.
    intros s a d rin. unfold LeadsTo. intros k Hk0. subst k.
    destruct (progress_write s a d rin) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (**************************************************************************)
  (** ** The RYW law — the core invariant (DECIDE-M9) *)

  (** **ryw (read-your-writes, full case).** The core invariant: **you read
      exactly what you wrote.** Stated in the **full case** — the middle
      phase is an **arbitrary** trajectory, not a clean two-phase form:
      * **Phase 1 (write):** from [s], a write of [d] to [a] is held on the
        write port (read port idle) and **completes**, reaching [s1].
      * **Middle:** [s2] is reachable from [s1] by a trajectory (a list of
        states, head [s1], last [s2]) in which **no step completes a write to
        [a]**. Unrelated reads (any address) and writes to **other**
        addresses are freely allowed.
      * **Phase 2 (read):** from [s2], a read of [a] is held on the read
        port (write port idle) and **completes**, returning [d1].
      Then [d1 = d].
      * **Derivation.** The law decomposes into three facts, each a
        consequence of the contract:
        1. [write_out_correct] — the completed write sets [mem s1 a = d].
        2. **Trajectory stability** — [mem s2 a = mem s1 a]: no step of the
           middle trajectory completes a write to [a], so [mem … a] is
           invariant along it (a step that completes a write to [b <> a]
           changes only [b], by [write_local]; a step that completes no
           write changes nothing, by [no_write_no_change]; a step with no
           write request completes no write, by
           [no_write_req_no_completion]).
        3. [read_out_correct] — the completed read returns [mem s2 a] (the
           read port is held at [a], the write port idle, so the read sees
           [mem s2 a]).
        Chaining: [d1 = mem s2 a = mem s1 a = d].
      * **Encoding of the middle phase.** The trajectory is a [list t] of
        states; "every consecutive pair ([si], [si']) is a valid step that
        completes no write to [a]" is stated with
        [Forall2 … (firstn (length traj - 1) traj) (tl traj)] — pairing
        "all states but the last" with "all states but the first" yields
        exactly the consecutive pairs — and the head/last are pinned to
        [s1]/[s2] by the two [match] guards. Each step's port inputs are
        **existentially** quantified (the trajectory records states, not
        inputs): the actual transition from [si] to [si'] is witnessed by
        some ([rin], [win]) that completes no write to [a]. *)
  Parameter ryw : forall (s s1 s2 : t) (a : nat) (d d1 : cfg.D),
    (* Phase 1 — a write of [d] to [a] completes from [s] (write port held at
       [Some (a, d)], read port idle), reaching [s1]. *)
    (exists n,
       s1 = iter (fun s' => step s' None (Some (a, d))) (S n) s /\
       write_out (iter (fun s' => step s' None (Some (a, d))) n s)
                 None (Some (a, d)) = true) ->
    (* Middle — [s2] reachable from [s1] by a trajectory (head [s1], last
       [s2]) in which NO step completes a write to [a]. Unrelated reads and
       writes to other addresses are freely allowed. *)
    (exists (traj : list t),
       (match traj with h :: _ => h = s1 | nil => False end) /\
       (match rev traj with h :: _ => h = s2 | nil => False end) /\
       Forall2 (fun si si' =>
                 exists (rin : option nat) (win : option (nat * cfg.D)),
                   si' = step si rin win /\
                   forall (d2 : cfg.D), win = Some (a, d2) ->
                     write_out si rin win = false)
               (firstn (length traj - 1) traj) (tl traj)) ->
    (* Phase 2 — a read of [a] completes from [s2] (read port held at
       [Some a], write port idle), returning [d1]. Then [d1 = d]. *)
    (exists m,
       read_out (iter (fun s' => step s' (Some a) None) m s2)
                (Some a) None = Some d1) ->
    d1 = d.

  (**************************************************************************)
  (** ** The in-flight windows (A10) *)

  (** [in_flight_read s] is [true] iff a **read request** is **in flight** in
      the state [s] (presented on the read port and not yet completed). It is
      the A10 quiescence predicate for the **read port**: the protocol's
      readiness-check consults it before presenting a new request on that port. *)
  Parameter in_flight_read : t -> bool.

  (** **in_flight_read_consistent.** The [in_flight_read] window is
      **consistent** with the read-port handshake: the initial state is
      quiescent ([in_flight_read init = false]); from a quiescent state,
      presenting a read request sets [in_flight_read] to [true]; and from an
      in-flight state, when the in-flight read is handled (a word is returned),
      [in_flight_read] returns to [false]. The clearing is keyed on the
      **response** (the in-flight request being handled), not on the port going
      idle: the held-request handshake holds the request on the port across the
      in-flight cycles, so the response appears while the request is still
      held. *)
  Parameter in_flight_read_consistent :
      in_flight_read init = false
      /\ forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
           (in_flight_read s = false -> rin <> None ->
             in_flight_read (step s rin win) = true)
           /\ (in_flight_read s = true ->
              read_out s rin win <> None ->
                in_flight_read (step s rin win) = false).

  (** [in_flight_write s] is [true] iff a **write request** is **in flight** in
      the state [s] (presented on the write port and not yet completed). It is
      the A10 quiescence predicate for the **write port**: the protocol's
      readiness-check consults it before presenting a new request on that port. *)
  Parameter in_flight_write : t -> bool.

  (** **in_flight_write_consistent.** The [in_flight_write] window is
      **consistent** with the write-port handshake: the initial state is
      quiescent ([in_flight_write init = false]); from a quiescent state,
      presenting a write request sets [in_flight_write] to [true]; and from an
      in-flight state, when the in-flight write is handled (a write is acked),
      [in_flight_write] returns to [false]. The clearing is keyed on the
      **response** (the in-flight request being handled), not on the port going
      idle: the held-request handshake holds the request on the port across the
      in-flight cycles, so the response appears while the request is still
      held. *)
  Parameter in_flight_write_consistent :
      in_flight_write init = false
      /\ forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
           (in_flight_write s = false -> win <> None ->
             in_flight_write (step s rin win) = true)
           /\ (in_flight_write s = true ->
              write_out s rin win = true ->
                in_flight_write (step s rin win) = false).

  (** **stable_read.** On a **held-request** trajectory (the read request
      [rin] and the write request [win] held on the ports across [n] then [m]
      cycles, [n <= m]), the read response, **once it appears**, is
      **stable** — the same word at every later cycle: if the response is
      [Some d] at cycle [n], it is [Some d] at cycle [m]. Combined with
      [read_out_correct] (which pins the response to the memory contents at
      the **completion** cycle), this ensures the response is correct at
      **every** cycle where it appears, not just the completion cycle. Needed
      by the [ResponderSig] adapter's [correct] obligation (task #57). *)
  Parameter stable_read : forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
    forall (n m : nat), n <= m ->
    match read_out (iter (fun s' => step s' rin win) n s) rin win with
    | Some d => read_out (iter (fun s' => step s' rin win) m s) rin win = Some d
    | None => True
    end.

  (** **stable_write.** On a **held-request** trajectory (the read request
      [rin] and the write request [win] held on the ports across [n] then [m]
      cycles, [n <= m]), the write ack, **once it is given**, is **stable** —
      [true] at every later cycle: if the write is acked ([write_out = true])
      at cycle [n], it is acked at cycle [m]. (The [false] case is vacuous:
      an un-acked write may or may not be acked later.) Combined with
      [write_out_correct] (which pins the ack at the **completion** cycle),
      this ensures the ack is correct at **every** cycle where it is given,
      not just the completion cycle. Needed by the [ResponderSig] adapter's
      [correct] obligation (task #57). *)
  Parameter stable_write : forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
    forall (n m : nat), n <= m ->
    match write_out (iter (fun s' => step s' rin win) n s) rin win with
    | true => write_out (iter (fun s' => step s' rin win) m s) rin win = true
    | false => True
    end.

End MemSig.

(**************************************************************************)
(** ** The clocked memory signature *)

(** [MemorySig clk cfg] is the **abstract memory** for the clock domain
    [clk.dom] and the configuration [cfg] (the word type [cfg.D] only): one
    interface, swappable internals. It is the single memory abstraction of
    the project: word-level read-write persistent storage over virtual
    addresses, as a two-port clocked machine. An implementation provides an
    opaque state [t], the single window [mem] into it, the initial state
    [init], the machine ([step], [read_out] / [write_out]), a latency law
    ([cycle_bound] + [progress_read] / [progress_write]), and proofs of the
    six contents laws, the [ryw] law, and the in-flight window laws. Latency
    is a signature law, not a configuration constant: each implementation
    proves its own bound (a synchronous RAM: 1; a pipelined or DRAM-like
    memory: larger and state-dependent). The bank layout, the pipeline, and
    the concrete handshake are implementation details.
    * [clk : ClockCfg] is a **module-type parameter** (A4): it pins the
      clock domain on the interface and is unused in the signature body,
      mirroring [AllocatorSig] / [MemSig].
    * Memory stores and returns **words**; it never decodes them. Decoding
      is the loader's [DecodeSig] parameter.
    * [MemSig] above is the legacy fixed-latency signature, retained until
      task #103 S6 deletes it; this signature supersedes it. *)
Module Type MemorySig (clk : ClockCfg) (cfg : MemCfg).

  (** [t] is the memory's **opaque state** — the contents plus any in-flight
      request metadata the implementation owns. Its layout is an
      implementation detail; the only window into the contents is [mem]. *)
  Parameter t : Type.

  (** [mem s a] is the **word stored at address [a]** in the state [s]. It
      is the *only* window into the opaque state [t] (DECIDE-M4: the window
      is the contents, the single source of truth). [init] carries **no**
      content guarantee (DECIDE-M5: no default value) — reading an address
      without a prior write gives no guarantee on the data. *)
  Parameter mem : t -> nat -> cfg.D.

  (** [init] is the initial state. It carries **no** content guarantee
      (DECIDE-M5): the contents of [init] are unspecified, and reading an
      address without a prior write gives no guarantee on the data. *)
  Parameter init : t.

  (**************************************************************************)
  (** ** The machine — the *how* — a two-port Mealy machine (DECIDE-M7) *)

  (** [step s rin win] advances the machine by **one cycle**: the next state
      after consuming the read-port input [rin] and the write-port input
      [win]. It is the per-cycle transition (A2: state changes only by an
      explicit step; there is no implicit "the step takes N cycles"). The
      read-port input is [option nat] (a requested address; [None] = no
      request); the write-port input is [option (nat * cfg.D)] (a
      [(address, word)]; [None] = no request). Under the **held-request
      handshake** (DECIDE-M7), a request is held on its port across its
      latency cycles until it completes. *)
  Parameter step : t -> option nat -> option (nat * cfg.D) -> t.

  (** [read_out s rin win] is the **read-port response** this cycle: [Some
      w] (the returned word) when the in-flight read **completes**, [None]
      otherwise. A completed read returns the contents at its completion
      cycle — the start-of-cycle contents [mem s a] (read-at-complete,
      read-old on same-cycle conflict; DECIDE-M8). *)
  Parameter read_out : t -> option nat -> option (nat * cfg.D) -> option cfg.D.

  (** [write_out s rin win] is the **write-port acknowledgement** this
      cycle: [true] when the in-flight write **completes**. A write requires
      **no response value**, only an ack. *)
  Parameter write_out : t -> option nat -> option (nat * cfg.D) -> bool.

  (** [cycle_bound s rin win] is the **latency bound** for a request held on
      the ports in state [s]: the number of cycles within which a held request
      completes. It is a function of the state and both port inputs (the
      AllocatorSig shape), so an implementation may have state-dependent or
      address-dependent latencies (a synchronous RAM proves the constant 1;
      a pipelined or DRAM-like memory proves a larger, state-dependent
      bound). Latency is a **law**, not a configuration constant: the
      [progress_read] / [progress_write] laws state completion within this
      bound. *)
  Parameter cycle_bound : t -> option nat -> option (nat * cfg.D) -> nat.

  (** [cycle_bound_step_mono]: [cycle_bound] is **monotone non-increasing**
      under one memory step (any port inputs): stepping does not increase the
      bound evaluated with any port inputs. By iteration, [cycle_bound] is
      non-increasing along any driven trajectory, so a composite bound may use
      the [cycle_bound] at a phase-entry state as a proxy for later states.
      This is a genuine restriction on state-dependent bounds (e.g. a write
      closing an open DRAM row could make the next read slower); it holds for
      remaining-latency counters and fixed-per-request-type bounds. *)
  Parameter cycle_bound_step_mono : forall (s : t) (rin1 : option nat)
      (win1 : option (nat * cfg.D)) (rin2 : option nat) (win2 : option (nat * cfg.D)),
    cycle_bound (step s rin1 win1) rin2 win2 <= cycle_bound s rin2 win2.

  (** [cycle_bound_write_le]: a write-only request (read port idle) is
      bounded by the configured write latency [cfg.write_lat]. This caps
      exactly the input shape folded by [write_lat_bound] in
      [ReductionResultProcessorSig]; reads are not capped here. *)
  Parameter cycle_bound_write_le : forall (s : t) (aw : nat * cfg.D),
    cycle_bound s None (Some aw) <= cfg.write_lat.

  (** [cycle_bound_read_le]: a read-only request (write port idle) is
      bounded by the configured read latency [cfg.read_lat]. This caps
      exactly the input shape folded by [read_lat_bound] in
      [LoaderSig]; writes are capped by [cycle_bound_write_le]. *)
  Parameter cycle_bound_read_le : forall (s : t) (a : nat),
    cycle_bound s (Some a) None <= cfg.read_lat.

  (**************************************************************************)
  (** ** The contract — the six laws *)

  (** **Law 1 — read returns the contents.** If a read of [a] **completes**
      this cycle (returning [d]), then [d = mem s a] — the **start-of-cycle**
      contents of [a]. The law holds for **any** write-port input [win]: a
      read sees the contents at its completion cycle, **not** a write that
      completes in the same cycle (read-old; DECIDE-M8). *)
  Parameter read_out_correct : forall (s : t) (a : nat) (win : option (nat * cfg.D)) (d : cfg.D),
    read_out s (Some a) win = Some d -> d = mem s a.

  (** **Law 2 — write sets the address.** If a write of [d] to [a]
      **completes** this cycle, then the address [a] holds [d] in the state
      *after* the step. The law holds for **any** read-port input [rin]. *)
  Parameter write_out_correct : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    write_out s rin (Some (a, d)) = true ->
    mem (step s rin (Some (a, d))) a = d.

  (** **Law 3 — write is local.** If a write of [d] to [a] **completes**
      this cycle, then **no other** address [b <> a] changes: [b] holds the
      same word in the state after the step as before. The law holds for
      **any** read-port input [rin]. *)
  Parameter write_local : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    write_out s rin (Some (a, d)) = true ->
    forall b, b <> a -> mem (step s rin (Some (a, d))) b = mem s b.

  (** **Law 4 — no write, no change.** If **no** write completes this cycle
      ([write_out s rin win = false]), then the contents are **unchanged**:
      every address holds the same word in the state after the step as
      before. Together with [write_out_correct] and [write_local], this
      characterizes the contents evolution: the contents change **only** at
      the address of a **completed** write, and **only** to the written
      value. *)
  Parameter no_write_no_change : forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
    write_out s rin win = false ->
    forall a, mem (step s rin win) a = mem s a.

  (** **Law 5 — no write request, no completion.** A write completes
      **only** if a write request is held on the port: with no write request
      ([win = None]), no write completes ([write_out s rin None = false]).
      This closes the gap that a write could "complete" with no request held
      (which [write_out_correct] / [write_local] would not constrain), and
      is what keeps the contents frozen when the write port is idle. *)
  Parameter no_write_req_no_completion : forall (s : t) (rin : option nat),
    write_out s rin None = false.

  (** **Law 6 — no read request, no response.** A read responds **only** if
      a read request is held on the port: with no read request
      ([rin = None]), no read responds ([read_out s None win = None]). This
      pins the handshake: each port responds only to a held request. *)
  Parameter no_read_req_no_response : forall (s : t) (win : option (nat * cfg.D)),
    read_out s None win = None.

  (**************************************************************************)
  (** ** The progress laws *)

  (** **progress_read.** From any state [s] with a **read request** [a]
      presented on the read port (held, with the write port held at [win]),
      the request **completes** — a word is returned ([read_out <> None]) —
      within [cycle_bound s (Some a) win] cycles (the bound is the
      implementation's [cycle_bound] at the entry state, not a fixed
      configuration constant). It is **per-request** and **local** to the
      memory. The
      request is **held** on the port across the [n] cycles (the held-request
      handshake, DECIDE-M7). A [Parameter] every implementation must prove
      (A10: progress is a predicate on the state + ports). *)
  Parameter progress_read : forall (s : t) (a : nat) (win : option (nat * cfg.D)),
    exists n, n <= cycle_bound s (Some a) win /\
      read_out (iter (fun s' => step s' (Some a) win) n s) (Some a) win <> None.

  (** **progress_write.** From any state [s] with a **write request**
      [(a, d)] presented on the write port (held, with the read port held at
      [rin]), the request **completes** — acked ([write_out = true]) —
      within [cycle_bound s rin (Some (a, d))] cycles (the bound is the
      implementation's [cycle_bound] at the entry state, not a fixed
      configuration constant). It is **per-request** and **local** to the
      memory. The
      request is **held** on the port across the [n] cycles (the held-request
      handshake, DECIDE-M7). A [Parameter] every implementation must prove
      (A10). *)
  Parameter progress_write : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    exists n, n <= cycle_bound s rin (Some (a, d)) /\
      write_out (iter (fun s' => step s' rin (Some (a, d))) n s) rin (Some (a, d)) = true.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress laws (issue #92, S27) *)

  (** [sig_state rin win s] is the **state waveform** of the memory from
      start state [s] with the port inputs [rin] / [win] **held**: the
      [Rtl.sig] trajectory of the input-specialized step driven by the
      constant [tt] input (a named instance of [unfold], A2/A3). *)
  Definition sig_state (rin : option nat) (win : option (nat * cfg.D))
      (s : t) : Rtl.sig t :=
    unfold s (fun st _ => step st rin win) (sig_const tt).

  (** The waveform is the held-input [iter] trajectory. *)
  Lemma sig_state_iter : forall (rin : option nat) (win : option (nat * cfg.D))
      (s : t) (k : nat),
    sig_state rin win s k = iter (fun s' => step s' rin win) k s.
  Proof. intros rin win s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_read_sig.** The **folded** form of [progress_read]:
      from cycle 0 with a read request presented, a word is returned
      within [cycle_bound s (Some a) win] on the [sig_state] waveform, stated as a
      [LeadsTo] so the [Ltl]/[LtlTac] layer fires on it. Derived from
      [progress_read] via [sig_state_iter]. *)
  Lemma progress_read_sig : forall (s : t) (a : nat) (win : option (nat * cfg.D)),
    LeadsTo (cycle_bound s (Some a) win)
      (fun k => k = 0)
      (fun k => read_out (sig_state (Some a) win s k) (Some a) win <> None).
  Proof.
    intros s a win. unfold LeadsTo. intros k Hk0. subst k.
    destruct (progress_read s a win) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (** **progress_write_sig.** The **folded** form of [progress_write]:
      from cycle 0 with a write request presented, the ack appears
      within [cycle_bound s rin (Some (a, d))] on the [sig_state] waveform. Derived from
      [progress_write] via [sig_state_iter]. *)
  Lemma progress_write_sig : forall (s : t) (a : nat) (d : cfg.D) (rin : option nat),
    LeadsTo (cycle_bound s rin (Some (a, d)))
      (fun k => k = 0)
      (fun k => write_out (sig_state rin (Some (a, d)) s k) rin (Some (a, d)) = true).
  Proof.
    intros s a d rin. unfold LeadsTo. intros k Hk0. subst k.
    destruct (progress_write s a d rin) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (**************************************************************************)
  (** ** The RYW law — the core invariant (DECIDE-M9) *)

  (** **ryw (read-your-writes, full case).** The core invariant: **you read
      exactly what you wrote.** Stated in the **full case** — the middle
      phase is an **arbitrary** trajectory, not a clean two-phase form:
      * **Phase 1 (write):** from [s], a write of [d] to [a] is held on the
        write port (read port idle) and **completes**, reaching [s1].
      * **Middle:** [s2] is reachable from [s1] by a trajectory (a list of
        states, head [s1], last [s2]) in which **no step completes a write to
        [a]**. Unrelated reads (any address) and writes to **other**
        addresses are freely allowed.
      * **Phase 2 (read):** from [s2], a read of [a] is held on the read
        port (write port idle) and **completes**, returning [d1].
      Then [d1 = d].
      * **Derivation.** The law decomposes into three facts, each a
        consequence of the contract:
        1. [write_out_correct] — the completed write sets [mem s1 a = d].
        2. **Trajectory stability** — [mem s2 a = mem s1 a]: no step of the
           middle trajectory completes a write to [a], so [mem … a] is
           invariant along it (a step that completes a write to [b <> a]
           changes only [b], by [write_local]; a step that completes no
           write changes nothing, by [no_write_no_change]; a step with no
           write request completes no write, by
           [no_write_req_no_completion]).
        3. [read_out_correct] — the completed read returns [mem s2 a] (the
           read port is held at [a], the write port idle, so the read sees
           [mem s2 a]).
        Chaining: [d1 = mem s2 a = mem s1 a = d].
      * **Encoding of the middle phase.** The trajectory is a [list t] of
        states; "every consecutive pair ([si], [si']) is a valid step that
        completes no write to [a]" is stated with
        [Forall2 … (firstn (length traj - 1) traj) (tl traj)] — pairing
        "all states but the last" with "all states but the first" yields
        exactly the consecutive pairs — and the head/last are pinned to
        [s1]/[s2] by the two [match] guards. Each step's port inputs are
        **existentially** quantified (the trajectory records states, not
        inputs): the actual transition from [si] to [si'] is witnessed by
        some ([rin], [win]) that completes no write to [a]. *)
  Parameter ryw : forall (s s1 s2 : t) (a : nat) (d d1 : cfg.D),
    (* Phase 1 — a write of [d] to [a] completes from [s] (write port held at
       [Some (a, d)], read port idle), reaching [s1]. *)
    (exists n,
       s1 = iter (fun s' => step s' None (Some (a, d))) (S n) s /\
       write_out (iter (fun s' => step s' None (Some (a, d))) n s)
                 None (Some (a, d)) = true) ->
    (* Middle — [s2] reachable from [s1] by a trajectory (head [s1], last
       [s2]) in which NO step completes a write to [a]. Unrelated reads and
       writes to other addresses are freely allowed. *)
    (exists (traj : list t),
       (match traj with h :: _ => h = s1 | nil => False end) /\
       (match rev traj with h :: _ => h = s2 | nil => False end) /\
       Forall2 (fun si si' =>
                 exists (rin : option nat) (win : option (nat * cfg.D)),
                   si' = step si rin win /\
                   forall (d2 : cfg.D), win = Some (a, d2) ->
                     write_out si rin win = false)
               (firstn (length traj - 1) traj) (tl traj)) ->
    (* Phase 2 — a read of [a] completes from [s2] (read port held at
       [Some a], write port idle), returning [d1]. Then [d1 = d]. *)
    (exists m,
       read_out (iter (fun s' => step s' (Some a) None) m s2)
                (Some a) None = Some d1) ->
    d1 = d.

  (**************************************************************************)
  (** ** The in-flight windows (A10) *)

  (** [in_flight_read s] is [true] iff a **read request** is **in flight** in
      the state [s] (presented on the read port and not yet completed). It is
      the A10 quiescence predicate for the **read port**: the protocol's
      readiness-check consults it before presenting a new request on that port. *)
  Parameter in_flight_read : t -> bool.

  (** **in_flight_read_consistent.** The [in_flight_read] window is
      **consistent** with the read-port handshake: the initial state is
      quiescent ([in_flight_read init = false]); from a quiescent state,
      presenting a read request sets [in_flight_read] to [true]; and from an
      in-flight state, when the in-flight read is handled (a word is returned),
      [in_flight_read] returns to [false]. The clearing is keyed on the
      **response** (the in-flight request being handled), not on the port going
      idle: the held-request handshake holds the request on the port across the
      in-flight cycles, so the response appears while the request is still
      held. *)
  Parameter in_flight_read_consistent :
      in_flight_read init = false
      /\ forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
           (in_flight_read s = false -> rin <> None ->
             in_flight_read (step s rin win) = true)
           /\ (in_flight_read s = true ->
              read_out s rin win <> None ->
                in_flight_read (step s rin win) = false).

  (** **in_flight_read_clear_on_response.** A response on the read port
      clears the read in-flight window in the next state, regardless of
      whether the window was open in the current state: the
      unconditional form of the clearing conjunct of
      [in_flight_read_consistent] (which requires
      [in_flight_read s = true]), closing the zero-latency gap in which
      a response may appear from a quiescent state. *)
  Parameter in_flight_read_clear_on_response : forall (s : t)
      (rin : option nat) (win : option (nat * cfg.D)),
    read_out s rin win <> None -> in_flight_read (step s rin win) = false.

  (** **in_flight_read_held.** While a read request is in flight and no word
      has been returned yet, the window stays open across the step (other port
      idle). This is the gap between [in_flight_read_consistent]'s opening and
      clearing conjuncts: window open, response absent => window stays open. *)
  Parameter in_flight_read_held : forall (s : t) (a : nat),
    in_flight_read s = true -> read_out s (Some a) None = None ->
    in_flight_read (step s (Some a) None) = true.

  (** **idle_read_preserves_quiescence.** A step with the **read port idle**
      ([rin = None]) preserves read-quiescence for any write-port input: a
      well-behaved memory does not set the read in-flight window when no read
      request is presented. The port-idle complement of
      [in_flight_read_consistent]. *)
  Parameter idle_read_preserves_quiescence : forall (s : t) (win : option (nat * cfg.D)),
    in_flight_read s = false -> in_flight_read (step s None win) = false.

  (** [in_flight_write s] is [true] iff a **write request** is **in flight** in
      the state [s] (presented on the write port and not yet completed). It is
      the A10 quiescence predicate for the **write port**: the protocol's
      readiness-check consults it before presenting a new request on that port. *)
  Parameter in_flight_write : t -> bool.

  (** **in_flight_write_consistent.** The [in_flight_write] window is
      **consistent** with the write-port handshake: the initial state is
      quiescent ([in_flight_write init = false]); from a quiescent state,
      presenting a write request sets [in_flight_write] to [true]; and from an
      in-flight state, when the in-flight write is handled (a write is acked),
      [in_flight_write] returns to [false]. The clearing is keyed on the
      **response** (the in-flight request being handled), not on the port going
      idle: the held-request handshake holds the request on the port across the
      in-flight cycles, so the response appears while the request is still
      held. *)
  Parameter in_flight_write_consistent :
      in_flight_write init = false
      /\ forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
           (in_flight_write s = false -> win <> None ->
             in_flight_write (step s rin win) = true)
           /\ (in_flight_write s = true ->
              write_out s rin win = true ->
                in_flight_write (step s rin win) = false).

  (** **in_flight_write_clear_on_ack.** An ack on the write port clears
      the write in-flight window in the next state, regardless of
      whether the window was open in the current state: the
      unconditional form of the clearing conjunct of
      [in_flight_write_consistent] (which requires
      [in_flight_write s = true]), closing the zero-latency gap in which
      an ack may appear from a quiescent state. *)
  Parameter in_flight_write_clear_on_ack : forall (s : t)
      (rin : option nat) (win : option (nat * cfg.D)),
    write_out s rin win = true -> in_flight_write (step s rin win) = false.

  (** **in_flight_write_held.** While a write request is in flight and no ack
      has been given yet, the window stays open across the step (other port
      idle). The gap between [in_flight_write_consistent]'s opening and
      clearing conjuncts: window open, ack absent => window stays open. *)
  Parameter in_flight_write_held : forall (s : t) (a : nat) (d : cfg.D),
    in_flight_write s = true -> write_out s None (Some (a, d)) = false ->
    in_flight_write (step s None (Some (a, d))) = true.

  (** **idle_write_preserves_quiescence.** A step with the **write port idle**
      ([win = None]) preserves write-quiescence for any read-port input: a
      well-behaved memory does not set the write in-flight window when no
      write request is presented. The port-idle complement of
      [in_flight_write_consistent]. *)
  Parameter idle_write_preserves_quiescence : forall (s : t) (rin : option nat),
    in_flight_write s = false -> in_flight_write (step s rin None) = false.

  (** **stable_read.** On a **held-request** trajectory (the read request
      [rin] and the write request [win] held on the ports across [n] then [m]
      cycles, [n <= m]), the read response, **once it appears**, is
      **stable** — the same word at every later cycle: if the response is
      [Some d] at cycle [n], it is [Some d] at cycle [m]. Combined with
      [read_out_correct] (which pins the response to the memory contents at
      the **completion** cycle), this ensures the response is correct at
      **every** cycle where it appears, not just the completion cycle. Needed
      by the [ResponderSig] adapter's [correct] obligation (task #57). *)
  Parameter stable_read : forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
    forall (n m : nat), n <= m ->
    match read_out (iter (fun s' => step s' rin win) n s) rin win with
    | Some d => read_out (iter (fun s' => step s' rin win) m s) rin win = Some d
    | None => True
    end.

  (** **stable_write.** On a **held-request** trajectory (the read request
      [rin] and the write request [win] held on the ports across [n] then [m]
      cycles, [n <= m]), the write ack, **once it is given**, is **stable** —
      [true] at every later cycle: if the write is acked ([write_out = true])
      at cycle [n], it is acked at cycle [m]. (The [false] case is vacuous:
      an un-acked write may or may not be acked later.) Combined with
      [write_out_correct] (which pins the ack at the **completion** cycle),
      this ensures the ack is correct at **every** cycle where it is given,
      not just the completion cycle. Needed by the [ResponderSig] adapter's
      [correct] obligation (task #57). *)
  Parameter stable_write : forall (s : t) (rin : option nat) (win : option (nat * cfg.D)),
    forall (n m : nat), n <= m ->
    match write_out (iter (fun s' => step s' rin win) n s) rin win with
    | true => write_out (iter (fun s' => step s' rin win) m s) rin win = true
    | false => True
    end.
End MemorySig.
