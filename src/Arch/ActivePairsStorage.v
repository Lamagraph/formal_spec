(**
 * ActivePairsStorage — the abstract active-pairs storage interface (signature only).
 *
 * This module defines the **abstract active-pairs storage** — the interface
 * that holds the active pairs (pairs of addresses) the machine has discovered
 * and not yet reduced. It is an **abstract module type**
 * ([ActivePairsStorageSig]): **one interface, swappable internals**. The
 * storage is **backed by** an [AllocatorSig] (the active-pairs allocator) and
 * a clocked [Mem.MemorySig] (the active-pairs memory): it has **no state of its own** — its
 * state [t] is the **combined state** of the backing components
 * ([Alloc.t * ApMem.t]), and the [stored] window is **derived** from them (the
 * pairs decoded from the memory at the allocator's live addresses). The
 * get/save protocol is a **wrapper** over the backing components: its behavior
 * ([get_pair] / [save_pair] / the machine) is a [Parameter] constrained by the
 * laws, so different wrappers (a LIFO stack, a FIFO queue, ...) plug in
 * without changing the machine that consumes the interface. **Ordering policy
 * and the wrapper's driving of the backing components are implementation
 * details** — they are how an implementation discharges the contract, not part
 * of it.
 *
 * **DECIDE-AP1 — order-agnostic bag.** The contract is stated **up to
 * [Permutation]**: [get_pair] may return *any* stored pair, and the laws speak
 * of the **multiset** of stored pairs, not their order. Order is a **policy
 * detail**, not part of the contract. The top-level correctness is
 * order-independent (strong confluence / unique normal forms), so pinning an
 * order in the contract would commit to a policy the correctness proof does
 * not need. This is the honest common denominator every storage implementation
 * can discharge (the same philosophy as the allocator's contiguous-run
 * [adequate]).
 *
 * **DECIDE-AP2 — the window is the multiset of stored pairs.** The only window
 * into the state [t] is [stored : t -> list (nat * nat)] — the list of stored
 * pairs (a multiset; order is a policy detail, so the laws use [Permutation]).
 * It **subsumes the count** ([length (stored s)]) and is what makes "no loss /
 * no duplication" stateable. A count-only window would be too weak. [stored]
 * is **derived** (a [Definition], not a [Parameter]): it decodes the pairs
 * from the backing memory at the allocator's **live** (non-free) addresses,
 * over the allocator's region — so the window is a pure function of the
 * backing components' state (the storage owns no state of its own). This
 * mirrors the allocator's [is_free] (the only window into its opaque state).
 *
 * **DECIDE-AP3 — capacity is the allocator's region size.** The storage's
 * capacity is **not** a separate parameter: it is **subsumed** by the backing
 * allocator's region size ([alloc_cfg.rc_hi - alloc_cfg.rc_lo]). Each live
 * address contributes at most one pair, so the number of stored pairs is
 * bounded by the number of cells in the region. The OOM condition is the
 * allocator's **region-full** condition (no free cell in the region). This
 * removes the former [CapCfg] module-type parameter (D3): the capacity is a
 * property of the backing allocator, not of the storage.
 *
 * **DECIDE-AP4 — two-port Mealy machine.** The machine is a **Mealy**
 * transition (A1: pure [state, input -> next-state, output]) over the
 * opaque state [t] — the state the storage **already owns** (P4 locality);
 * there is **no separate machine state**. The two request ports are the
 * per-cycle **inputs**: the **get port** (input [option unit], output
 * [option GetRes]) and the **save port** (input [option (nat * nat)],
 * output [option SaveRes]). The two ports are **independent** and may be
 * requested in the same cycle (mirrors [AllocatorSig]'s alloc/free ports).
 * [GetRes] / [SaveRes] distinguish "**handled**" (a response value) from
 * "**not handled yet**" ([None]).
 *
 * **Layering.** [ActivePairsStorage] sits in the **[Arch] layer**, **above**
 * [Allocator] / [Mem] / [Util] (it depends on them for the backing components
 * and the clock/time abstractions). It is **not Stdlib-only**: it
 * [Require Import]s [ClockDomain] (for [ClockCfg]), [Util] (for [iter]),
 * [Allocator] (for [RegionCfg] / [AllocatorSig] / [range_cells] /
 * [region_full]), and [Mem] (for [MemCfg] / [MemorySig]) in addition to Rocq
 * Stdlib. This is Arch→Arch, a valid downward dependency. It is **region-agnostic** and **encoding-agnostic**
 * — the element is a bare pair of addresses [(nat * nat)], with no [EncParams],
 * no [Layout], no [Memory] bundle; the backing components' word type
 * ([ap_mem_cfg.D]) is decoded by the swappable [decode_pair] parameter.
 *
 * **Relationship to the concrete stack.** The existing **concrete**
 * active-pairs stack ([ap_push]/[ap_pop] in [LamaGraph.Arch.Control], over the
 * [Memory] bundle) is a *specific implementation* of the active-pairs region.
 * This module is a **fresh abstract interface** for the same role —
 * deliberately **not** tied to the [Memory] bundle, the reserved head cell,
 * the LIFO order, or the 3-field [ap_cell] record.
 *
 * **The contract (eight laws).** Every implementation of
 * [ActivePairsStorageSig] must prove the eight laws:
 * * [init_empty] — [stored init = nil] (starts empty).
 * * [capacity] — [length (stored s) <= alloc_cfg.rc_hi - alloc_cfg.rc_lo]
 *   (never overflows the region).
 * * [save_ok_adds] — a successful save adds the pair (multiset).
 * * [save_oom_full] — OOM iff the allocator is **full** (no free cell in the
 *   region).
 * * [save_oom_unchanged] — a failed save is a no-op.
 * * [get_some_removes] — a successful get removes a stored pair (multiset).
 * * [get_none_empty] — get returns [None] iff the storage is empty.
 * * [get_none_unchanged] — a failed get leaves the storage empty.
 *
 * **The progress laws.** The machine carries two progress laws, one per
 * port ([progress_get] / [progress_save]): from any state with a request
 * presented on the port, the request is **handled** (a response produced)
 * within [cycle_bound] cycles. They are **per-request**, **uniformly
 * bounded**, and **local** (over the storage's own [t] + ports, no
 * net/memory/global state in the contract — mirrors DECIDE-R7). The
 * request is **held** on the port across the [n] cycles (the
 * held-request handshake).
 *
 * **The correspondence laws (P1).** Two correspondence laws, one per port
 * ([corr_get] / [corr_save]): from any state with a request presented on the
 * port (the other port idle), there is a cycle within [cycle_bound] at which
 * the machine has **handled** the request, and at that cycle the machine's
 * response equals the pure core's result and the machine's state is
 * [stor_eq]-related to the pure core's result state. This is the
 * machine↔core refinement (P1): the machine is a clocked version of the pure
 * core. The joint case (both ports active) is covered by the joint-port laws
 * (F) below.
 *
 * **The joint-port laws (F).** The joint case (both ports active in the same
 * cycle) is **specified** (not forbidden): [progress_joint] states that both
 * requests are handled within the same [cycle_bound s gr sr] the per-port laws
 * use, and [corr_joint] states that at the handling point both responses match
 * the pure core and the state equals the pure core's result of applying both
 * operations in the pinned order **get-then-save** ([save_pair (fst (get_pair
 * s)) a1 a2]).
 *
 * **The in-flight windows (A10).** The in-flight windows are the A10
 * quiescence predicates, **per port**: [in_flight_get] indicates "a get
 * request is in flight on the get port" and [in_flight_save] indicates "a save
 * request is in flight on the save port." They enable the protocol's
 * readiness-check (the requester checks the responder's **driven** port is not
 * in flight before sending) and the pipelined extension. The per-port
 * [in_flight_get_consistent] / [in_flight_save_consistent] laws state each
 * window's relation to the handshake: the initial state is quiescent,
 * presenting a request on the port from quiescence sets the window, and
 * handling the in-flight request (the response appearing) clears it. The
 * whole-module quiescence (for A10) is the **disjunction** of the per-port
 * predicates.
 *
 * **What is NOT the storage's job.** No ordering policy (DECIDE-AP1), no
 * address validity (whether the addresses are live agents is the caller's
 * concern), no I/O (it never reads/writes the agent/wire memory regions), and
 * no reduction (holding pairs is not reducing them — that is the reducer's
 * job).
 *
 * **Deferred scope (out of this module).** Concrete implementations (a LIFO
 * stack, a FIFO queue, a bitmap-backed pool) — including the **concrete
 * two-port machine** (the per-cycle [step] + the discharge of the two
 * [progress] laws); the relation to the existing concrete stack; and the
 * capacity sizing. The signature's satisfiability is established when an
 * implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import ClockDomain.
Require Import Util.
Require Import Rtl.
Require Import Ltl.
Require Import LtlTac.
Require Import Allocator.
Require Import Mem.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** The request/response result types *)

(** [SaveRes] is the result of a [save_pair] request:
    * [SaveOk] — success: the pair was stored;
    * [SaveOom] — out of memory: the storage was full, the pair was not stored. *)
Inductive SaveRes := SaveOk | SaveOom.

(** [GetRes] is the **get-port response** of the machine:
    * [GPair a1 a2] — handled: the pair [(a1, a2)] was returned;
    * [GEmpty] — handled: the storage was empty (no pair to return).
    It distinguishes "**handled**" (a [GetRes] value) from "**not handled
    yet**" ([None] in the [get_out] window). *)
Inductive GetRes := GPair : nat -> nat -> GetRes | GEmpty : GetRes.

(**************************************************************************)
(** ** The active-pairs storage interface *)

(** [ActivePairsStorageSig clk alloc_cfg Alloc ap_mem_cfg ApMem] is the **abstract
    active-pairs storage** for the clock domain [clk.dom], **backed by** the
    active-pairs allocator [Alloc] (region [alloc_cfg]) and the active-pairs
    memory [ApMem] (configuration [ap_mem_cfg]): one interface, swappable internals.
    The storage has **no state of its own**: its state [t] is the **combined
    state** of the backing components ([Alloc.t * ApMem.t]), and the [stored]
    window is **derived** from them. An implementation provides the swappable
    [decode_pair], the wrapper operations [get_pair] / [save_pair], and proofs
    of the eight contract laws below. Ordering policy and the wrapper's driving
    of the backing components are implementation details — they are how an
    implementation discharges the contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant is
      clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
      reg_init, fsm_at). It is unused in the signature body — it pins the clock
      domain on the interface (every inhabitant is clock-parametrized),
      mirroring [ReducerSig] / [AllocatorSig].
    * [alloc_cfg : RegionCfg] / [Alloc : AllocatorSig clk alloc_cfg] are the
      **backing allocator** (the active-pairs allocator, e.g. a stack
      allocator): it owns the allocation metadata (which addresses are live)
      and its region [alloc_cfg.rc_lo .. alloc_cfg.rc_hi] is the storage's
      capacity (DECIDE-AP3).
    * [ap_mem_cfg : MemCfg] / [ApMem : Mem.MemorySig clk ap_mem_cfg] are the **backing memory**
      (the active-pairs memory, e.g. register-based): it holds the words
      ([ap_mem_cfg.D]) at the live addresses.
    * The **pure core is kept** (A1: [get_pair] / [save_pair] stay pure and
      time-free); the **machine is added** (the per-cycle trajectory, A1/A2).
      The machine state is [t] (the combined state of the backing components,
      P4) — **not** a separate machine state, and **not** global.
    * [t] / [stored] / [init] are [Definition]s (the storage's state and window
      are **fixed** by the backing components — the storage owns no state of its
      own); [decode_pair] / [get_pair] / [save_pair] and the machine are
      [Parameter]s (the wrapper's behavior is up to the implementer,
      constrained by the laws). In Rocq 9 a module type's abstract declarations
      (types, operations, and the law statements) are [Parameter]s — an
      implementing module supplies the definitions and the proofs. *)
Module Type ActivePairsStorageSig (clk : ClockCfg)
    (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
    (ap_mem_cfg : MemCfg) (ApMem : Mem.MemorySig clk ap_mem_cfg).

  (** [t] is the storage's **state** — the **combined state** of the backing
      components: the allocator state ([Alloc.t]) paired with the memory state
      ([ApMem.t]). The storage owns **no state of its own** (D1): its state *is*
      the backing components' state. (DECIDE-AP2.) *)
  Definition t : Type := Alloc.t * ApMem.t.

  (** [decode_pair w] is the **swappable decode** of a memory word [w] into a
      pair of addresses: [Some (a1, a2)] if [w] encodes the pair [(a1, a2)],
      [None] otherwise. The encoding is an **implementation detail** (D4) — the
      backing memory stores words of type [ap_mem_cfg.D], and this parameter is
      how the storage recovers the pair from a word. It mirrors the reader's
      [decode] (the encoding boundary is swappable, not fixed). *)
  Parameter decode_pair : ap_mem_cfg.D -> option (nat * nat).

  (** [stored s] is the **list of the pairs stored** in the state [s] — a
      **multiset** (order is a policy detail, so the laws reason about it up to
      [Permutation]). It is the *only* window into the state [t]: every law of
      the contract, and every client of the storage, reasons about the state
      through it. It **subsumes the count** ([length (stored s)]). It is
      **derived** (a [Definition], not a [Parameter]): the pairs decoded from
      the backing memory at the allocator's **live** (non-free) addresses, over
      the allocator's region [range_cells alloc_cfg.rc_lo alloc_cfg.rc_hi] —
      each live address contributes at most one pair. (DECIDE-AP2.) *)
  Definition stored (s : t) : list (nat * nat) :=
    flat_map (fun a =>
      match decode_pair (ApMem.mem (snd s) a) with
      | Some p => p :: nil
      | None => nil
      end)
      (filter (fun a => negb (Alloc.is_free (fst s) a))
              (range_cells alloc_cfg.rc_lo alloc_cfg.rc_hi)).

  (** [init] is the **initial state**: the backing components in their [init]
      states ([Alloc.init] has every cell free, so no live addresses, so the
      storage is **empty** — [stored init = nil], see [init_empty]). *)
  Definition init : t := (Alloc.init, ApMem.init).

  (** [stor_eq s1 s2] is the **state equality** for the correspondence laws:
      the allocator components agree and the memory contents agree pointwise.
      It replaces propositional equality on [t], which is unattainable for
      the machine: a step may advance the memory's in-flight metadata while
      leaving [ApMem.mem] unchanged. *)
  Definition stor_eq (s1 s2 : t) : Prop :=
    fst s1 = fst s2 /\ forall a, ApMem.mem (snd s1) a = ApMem.mem (snd s2) a.

  (** [stored_stor_eq]: [stor_eq]-related states have the same [stored] window.
      Derived from the definition of [stored] via [stor_eq]. *)
  Lemma stored_stor_eq : forall (s1 s2 : t),
    stor_eq s1 s2 -> stored s1 = stored s2.
  Proof.
    intros [a1 m1] [a2 m2] [Hfst Hmem].
    simpl in *. subst a1.
    unfold stored. simpl.
    apply flat_map_ext.
    intro a. rewrite Hmem. reflexivity.
  Qed.

  (** [get_pair s] **destructively reads** one stored pair from the state [s]:
      it returns the updated state together with the result:
      * [(s', Some (a1, a2))] — success: the pair [(a1, a2)] was stored in [s]
        and is now removed from [s'];
      * [(_, None)] — the storage was empty: no pair to return.
      Which stored pair is returned is a **policy detail** (DECIDE-AP1) — the
      contract only requires that it was stored and is removed. *)
  Parameter get_pair : t -> t * option (nat * nat).

  (** [save_pair s a1 a2] **stores** the pair [(a1, a2)] in the state [s],
      returning the updated state together with the result:
      * [(s', SaveOk)] — success: the pair is now stored in [s'];
      * [(_, SaveOom)] — out of memory: the storage was full, the pair was not
        stored (and [s] is unchanged, see [save_oom_unchanged]). *)
  Parameter save_pair : t -> nat -> nat -> t * SaveRes.

  (**************************************************************************)
  (** ** The contract — the eight laws *)

  (** **Law 1 — init_empty.** The initial state is empty: [stored init = nil]. *)
  Parameter init_empty : stored init = nil.

  (** **Law 2 — capacity (counting invariant).** For every state [s], the
      number of stored pairs is at most the **region size**: [length (stored s)
      <= alloc_cfg.rc_hi - alloc_cfg.rc_lo]. Each live address contributes at
      most one pair, and there are at most [alloc_cfg.rc_hi - alloc_cfg.rc_lo]
      cells in the region, so the storage never overflows the region.
      (DECIDE-AP3: the capacity is the allocator's region size.) *)
  Parameter capacity : forall (s : t),
    length (stored s) <= alloc_cfg.rc_hi - alloc_cfg.rc_lo.

  (** **Law 3 — save_ok_adds.** If [save_pair s a1 a2] succeeds, then the pair
      [(a1, a2)] is **added** to the stored multiset: [stored s'] is a
      permutation of [stored s ++ (a1, a2) :: nil] (everything previously stored is
      preserved, up to order). *)
  Parameter save_ok_adds : forall (s s' : t) (a1 a2 : nat),
    save_pair s a1 a2 = (s', SaveOk) ->
      Permutation (stored s') (stored s ++ (a1, a2) :: nil).

  (** **Law 4 — save_oom_full.** [save_pair s a1 a2] returns [SaveOom] **iff**
      the backing allocator's region is **full** ([Alloc.region_full (fst s)] —
      no free cell in the region). This is the OOM detection: a save fails
      exactly when there is no room in the region. (DECIDE-AP3: the OOM
      condition is the allocator's region-full condition, named once in
      [AllocatorSig.region_full].) *)
  Parameter save_oom_full : forall (s : t) (a1 a2 : nat),
    snd (save_pair s a1 a2) = SaveOom <-> Alloc.region_full (fst s).

  (** **Law 5 — save_oom_unchanged.** A **failed** save is a **no-op**: if
      [save_pair s a1 a2] returns [SaveOom], the state is unchanged
      ([s' = s]). A failed save neither loses nor adds pairs. *)
  Parameter save_oom_unchanged : forall (s s' : t) (a1 a2 : nat),
    save_pair s a1 a2 = (s', SaveOom) -> s' = s.

  (** **Law 6 — get_some_removes.** If [get_pair s] returns a pair [(a1, a2)],
      then that pair was **stored** in [s] and is now **removed**: [stored s'
      ++ (a1, a2) :: nil] is a permutation of [stored s] (everything else is
      preserved, up to order). *)
  Parameter get_some_removes : forall (s s' : t) (a1 a2 : nat),
    get_pair s = (s', Some (a1, a2)) ->
      Permutation (stored s' ++ (a1, a2) :: nil) (stored s).

  (** **Law 7 — get_none_empty.** [get_pair s] returns [None] **iff** the
      storage is **empty** ([stored s = nil]). This is the empty detection: a
      get fails exactly when there is no pair to return. *)
  Parameter get_none_empty : forall (s : t),
    snd (get_pair s) = None <-> stored s = nil.

  (** **Law 8 — get_none_unchanged.** A **failed** get is a **no-op**: if
      [get_pair s] returns [None], the state is unchanged ([s' = s]). A failed
      get neither loses nor adds pairs. *)
  Parameter get_none_unchanged : forall (s s' : t),
    get_pair s = (s', None) -> s' = s.

  (**************************************************************************)
  (** ** The machine — the *how* — added (DECIDE-AP4) *)

  (** The machine's **state is [t]** (DECIDE-AP4: no separate machine state —
      the storage already owns [t] as its state, P4). The two request ports are
      the per-cycle **inputs** (DECIDE-AP4); the transition is **Mealy** (A1: a
      pure [state, input -> next-state, output]). The get-port input is
      [option unit] (a get request; [None] = no request this cycle); the
      save-port input is [option (nat * nat)] (a pair to save; [None] = no
      request this cycle). The two ports are **independent** and may be
      requested in the same cycle (mirrors [AllocatorSig]'s alloc/free ports). *)

  (** [step s gr sr] advances the machine by **one cycle**: the next state after
      consuming the get-port input [gr] and the save-port input [sr]. It is the
      per-cycle transition (A2: state changes only by an explicit step; there is
      no implicit "the step takes N cycles"). *)
  Parameter step : t -> option unit -> option (nat * nat) -> t.

  (** [get_out s gr sr] is the **get-port response** this cycle: [Some r] (where
      [r] is [GPair a1 a2] / [GEmpty]) when the in-flight get is **handled**,
      [None] otherwise. (DECIDE-AP4: a get **requires a response**.) *)
  Parameter get_out : t -> option unit -> option (nat * nat) -> option GetRes.

  (** [save_out s gr sr] is the **save-port response** this cycle: [Some r]
      (where [r] is [SaveOk] / [SaveOom]) when the in-flight save is
      **handled**, [None] otherwise. (DECIDE-AP4: a save **requires a
      response**.) *)
  Parameter save_out : t -> option unit -> option (nat * nat) -> option SaveRes.

  (** [cycle_bound s gr sr] is the **uniform bound** on the number of cycles to
      handle the in-flight request(s), computable from the state [s] and the
      port inputs. *)
  Parameter cycle_bound : t -> option unit -> option (nat * nat) -> nat.

  (** [cycle_bound_step_mono] is the **monotone non-increasing** property of
      [cycle_bound] under one storage step (Allocator form, total over both
      port inputs): stepping (with any port inputs) does not increase the
      [cycle_bound] (evaluated with any port inputs). By iteration,
      [cycle_bound] is non-increasing along any driven trajectory. *)
  Parameter cycle_bound_step_mono : forall (s : t) (gr1 : option unit)
      (sr1 : option (nat * nat)) (gr2 : option unit) (sr2 : option (nat * nat)),
    cycle_bound (step s gr1 sr1) gr2 sr2 <= cycle_bound s gr2 sr2.

  (** [init_cycle_bound] is the **global cap** on [cycle_bound] at
      the initial state: every reachable state is bounded by it via
      [cycle_bound_step_mono] (see [cycle_bound_reachable_le]). It is
      a [Parameter] every implementation must supply, justified by
      [cycle_bound_init]. *)
  Parameter init_cycle_bound : nat.

  (** [cycle_bound_init] bounds [cycle_bound] at the initial state
      [init] — the [Definition] [(Alloc.init, ApMem.init)] — by
      [init_cycle_bound], **total over both port inputs**: the cap
      holds for arbitrary [gr] and [sr], whichever requests are
      presented in the first cycle. *)
  Parameter cycle_bound_init : forall (gr : option unit)
      (sr : option (nat * nat)),
    cycle_bound init gr sr <= init_cycle_bound.

  (** [reachable s] holds when [s] is obtained from [init] by
      iterating [step] with arbitrary port inputs per cycle: the
      initial state is reachable, and a step from a reachable state
      (with any port inputs) is reachable. This is the trajectory
      predicate on which the global cap [cycle_bound_reachable_le]
      is stated. *)
  Inductive reachable : t -> Prop :=
  | reachable_init : reachable init
  | reachable_step : forall (s : t) (gr : option unit)
        (sr : option (nat * nat)),
      reachable s -> reachable (step s gr sr).

  (** [cycle_bound_reachable_le]: from any **reachable** state, the
      [cycle_bound] is at most the global cap [init_cycle_bound],
      for arbitrary port inputs. Derived by induction on the
      [reachable] derivation: the base case is [cycle_bound_init],
      and the step case is transitivity through
      [cycle_bound_step_mono]. *)
  Lemma cycle_bound_reachable_le : forall (s : t),
    reachable s -> forall (gr : option unit) (sr : option (nat * nat)),
      cycle_bound s gr sr <= init_cycle_bound.
  Proof.
    intros s Hr. induction Hr as [| s gr1 sr1 Hr IH]; intros gr sr.
    - exact (cycle_bound_init gr sr).
    - exact (Nat.le_trans _ _ _ (cycle_bound_step_mono s gr1 sr1 gr sr) (IH gr sr)).
  Qed.

  (**************************************************************************)
  (** ** The progress laws (DECIDE-AP4) *)

  (** **progress_get.** From any state [s] with a **get request** presented on
      the get port ([gr <> None]), the request is **handled** — a response is
      produced ([get_out <> None]) — within [cycle_bound s gr sr] cycles. It is
      **per-request** and **uniformly bounded** (the bound is computable from
      the state and the ports). The request is **held** on the port across the
      [n] cycles (the held-request handshake); the implementation guarantees it
      is handled (and not double-processed) within the bound. A [Parameter]
      every implementation must prove (A10: progress is a predicate on the state
      + ports). *)
  Parameter progress_get : forall (s : t) (gr : option unit) (sr : option (nat * nat)),
    gr <> None -> exists n, n <= cycle_bound s gr sr /\
      get_out (iter (fun s' => step s' gr sr) n s) gr sr <> None.

  (** **progress_save.** From any state [s] with a **save request** presented on
      the save port ([sr <> None]), the request is **handled** — a response is
      produced ([save_out <> None]) — within [cycle_bound s gr sr] cycles. It is
      **per-request** and **uniformly bounded**. The request is **held** on the
      port across the [n] cycles (the held-request handshake). A [Parameter]
      every implementation must prove (A10). *)
  Parameter progress_save : forall (s : t) (gr : option unit) (sr : option (nat * nat)),
    sr <> None -> exists n, n <= cycle_bound s gr sr /\
      save_out (iter (fun s' => step s' gr sr) n s) gr sr <> None.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress laws (issue #92, S26) *)

  (** [sig_state gr sr s] is the **state waveform** of the storage from
      start state [s] with the port inputs [gr] / [sr] **held**: the
      [Rtl.sig] trajectory of the input-specialized step driven by the
      constant [tt] input (a named instance of [unfold], A2/A3). *)
  Definition sig_state (gr : option unit) (sr : option (nat * nat))
      (s : t) : Rtl.sig t :=
    unfold s (fun st _ => step st gr sr) (sig_const tt).

  (** The waveform is the held-input [iter] trajectory. *)
  Lemma sig_state_iter : forall (gr : option unit) (sr : option (nat * nat))
      (s : t) (k : nat),
    sig_state gr sr s k = iter (fun s' => step s' gr sr) k s.
  Proof. intros gr sr s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_get_sig.** The **folded** form of [progress_get]:
      from cycle 0 with a get request presented, a response appears
      within [cycle_bound s gr sr] on the [sig_state] waveform, stated
      as a [LeadsTo] so the [Ltl]/[LtlTac] layer fires on it. Derived
      from [progress_get] via [sig_state_iter]. *)
  Lemma progress_get_sig : forall (s : t) (gr : option unit)
      (sr : option (nat * nat)),
    gr <> None ->
    LeadsTo (cycle_bound s gr sr)
      (fun k => k = 0 /\ gr <> None)
      (fun k => get_out (sig_state gr sr s k) gr sr <> None).
  Proof.
    intros s gr sr Hgr. ltl_leadsto. destruct Hphi as [Hk0 _]. subst k.
    destruct (progress_get s gr sr Hgr) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (** **progress_save_sig.** The **folded** form of [progress_save]:
      from cycle 0 with a save request presented, a response appears
      within [cycle_bound s gr sr] on the [sig_state] waveform.
      Derived from [progress_save] via [sig_state_iter]. *)
  Lemma progress_save_sig : forall (s : t) (gr : option unit)
      (sr : option (nat * nat)),
    sr <> None ->
    LeadsTo (cycle_bound s gr sr)
      (fun k => k = 0 /\ sr <> None)
      (fun k => save_out (sig_state gr sr s k) gr sr <> None).
  Proof.
    intros s gr sr Hsr. ltl_leadsto. destruct Hphi as [Hk0 _]. subst k.
    destruct (progress_save s gr sr Hsr) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (**************************************************************************)
  (** ** The correspondence laws (P1) *)

  (** **corr_get.** From any state [s] with a **get request** presented on the
      get port (the save port idle), there is a cycle [k] within [cycle_bound s
      (Some tt) None] at which the machine has **handled** the request, and at
      [k] the response equals the pure core [get_pair s]'s result and the
      machine's state is [stor_eq]-related to [get_pair s]'s result state. *)
  Parameter corr_get : forall (s : t),
    exists k, k <= cycle_bound s (Some tt) None /\
      match get_pair s with
      | (s', Some (a1, a2)) =>
          get_out (iter (fun s' => step s' (Some tt) None) k s) (Some tt) None = Some (GPair a1 a2) /\
          stor_eq (iter (fun s' => step s' (Some tt) None) k s) s'
      | (s', None) =>
          get_out (iter (fun s' => step s' (Some tt) None) k s) (Some tt) None = Some GEmpty /\
          stor_eq (iter (fun s' => step s' (Some tt) None) k s) s'
      end.

  (** **corr_save.** From any state [s] with a **save request** [(a1, a2)]
      presented on the save port (the get port idle), there is a cycle [k]
      within [cycle_bound s None (Some (a1, a2))] at which the machine has
      **handled** the request, and at [k] the response equals the pure core
      [save_pair s a1 a2]'s result and the machine's state is [stor_eq]-related
      to [save_pair s a1 a2]'s result state. *)
  Parameter corr_save : forall (s : t) (a1 a2 : nat),
    exists k, k <= cycle_bound s None (Some (a1, a2)) /\
      match save_pair s a1 a2 with
      | (s', SaveOk) =>
          save_out (iter (fun s' => step s' None (Some (a1, a2))) k s) None (Some (a1, a2)) = Some SaveOk /\
          stor_eq (iter (fun s' => step s' None (Some (a1, a2))) k s) s'
      | (s', SaveOom) =>
          save_out (iter (fun s' => step s' None (Some (a1, a2))) k s) None (Some (a1, a2)) = Some SaveOom /\
          stor_eq (iter (fun s' => step s' None (Some (a1, a2))) k s) s'
      end.

  (**************************************************************************)
  (** ** The in-flight windows (A10) *)

  (** [in_flight_get s] is [true] iff a **get request** is **in flight** in the
      state [s] (presented on the get port and not yet handled). It is the A10
      quiescence predicate for the **get port**: the protocol's readiness-check
      consults it before presenting a new request on that port. *)
  Parameter in_flight_get : t -> bool.

  (** **in_flight_get_consistent.** The [in_flight_get] window is **consistent**
      with the get-port handshake: the initial state is quiescent
      ([in_flight_get init = false]); from a quiescent state, presenting a get
      request sets [in_flight_get] to [true]; and from an in-flight state, when
      the in-flight get is handled (a response is produced), [in_flight_get]
      returns to [false]. The clearing is keyed on the **response** (the
      in-flight request being handled), not on the port going idle: the
      held-request handshake holds the request on the port across the in-flight
      cycles, so the response appears while the request is still held. *)
  Parameter in_flight_get_consistent :
      in_flight_get init = false
      /\ forall (s : t) (gr : option unit) (sr : option (nat * nat)),
           (in_flight_get s = false -> gr <> None ->
             in_flight_get (step s gr sr) = true)
           /\ (in_flight_get s = true ->
              get_out s gr sr <> None ->
                in_flight_get (step s gr sr) = false).

  (** [in_flight_save s] is [true] iff a **save request** is **in flight** in
      the state [s] (presented on the save port and not yet handled). It is the
      A10 quiescence predicate for the **save port**: the protocol's
      readiness-check consults it before presenting a new request on that port. *)
  Parameter in_flight_save : t -> bool.

  (** **in_flight_save_consistent.** The [in_flight_save] window is
      **consistent** with the save-port handshake: the initial state is
      quiescent ([in_flight_save init = false]); from a quiescent state,
      presenting a save request sets [in_flight_save] to [true]; and from an
      in-flight state, when the in-flight save is handled (a response is
      produced), [in_flight_save] returns to [false]. The clearing is keyed on
      the **response** (the in-flight request being handled), not on the port
      going idle: the held-request handshake holds the request on the port
      across the in-flight cycles, so the response appears while the request is
      still held. *)
  Parameter in_flight_save_consistent :
      in_flight_save init = false
      /\ forall (s : t) (gr : option unit) (sr : option (nat * nat)),
           (in_flight_save s = false -> sr <> None ->
             in_flight_save (step s gr sr) = true)
           /\ (in_flight_save s = true ->
              save_out s gr sr <> None ->
                in_flight_save (step s gr sr) = false).

   (**************************************************************************)
   (** ** The idle-cycle laws (quiescent no-op) ***)

   (** **idle_noop.** An **idle cycle** from a **quiescent** state is a
       **no-op**: if no get or save request is in flight ([in_flight_get s =
       false] and [in_flight_save s = false]) and both ports are idle ([gr =
       None], [sr = None]), then the machine's state is unchanged ([step s None
       None = s]). With both ports idle and no in-flight request there is no
       operation to perform, so the cycle-accurate machine holds its state.
       This is the strong form of the idle-cycle law; [idle_preserves_stored]
       is its weakening to the stored-pair content. *)
   Parameter idle_noop : forall (s : t),
     in_flight_get s = false -> in_flight_save s = false -> step s None None = s.

   (** **idle_preserves_stored.** An **idle cycle** from a **quiescent** state
       **preserves the stored pairs**: if no get or save request is in flight
       and both ports are idle, then the stored multiset is unchanged ([stored
       (step s None None) = stored s]). A quiescent idle cycle neither creates
       nor destroys active pairs (the "no-out-of-thin-air" principle: pairs
       enter only via the initial state or a save, and leave only via a get).
       This is the weakening of [idle_noop] to the stored-pair content, and is
       the form the Get-phase progress argument uses: it pins the get response
       via [corr_get] to the post-idle state, whose stored content equals the
       snapshot's, so [has_reducible_pair] guarantees a [GPair]. *)
   Parameter idle_preserves_stored : forall (s : t),
     in_flight_get s = false -> in_flight_save s = false ->
       stored (step s None None) = stored s.

  (**************************************************************************)
  (** ** The joint-port laws (F) *)

  (** **progress_joint** is derived after [stable_get] / [stable_save] below,
      from [progress_get] + [progress_save] + stability. *)

  (** **corr_joint.** From any state [s] with **both** a get request and a
      save request [(a1, a2)] presented (both ports active), there is a cycle
      [k] within [cycle_bound s (Some tt) (Some (a1, a2))] at which **both**
      requests are handled, and at [k] the get response equals the pure core
      [get_pair s]'s result, the save response equals the pure core
      [save_pair (fst (get_pair s)) a1 a2]'s result, and the machine's state
      is [stor_eq]-related to the pure core's result of applying **both**
      operations in the pinned order **get-then-save**. *)
  Parameter corr_joint : forall (s : t) (a1 a2 : nat),
    exists k, k <= cycle_bound s (Some tt) (Some (a1, a2)) /\
      match get_pair s with
      | (s1, Some (g1, g2)) =>
          match save_pair s1 a1 a2 with
          | (s2, r_save) =>
              get_out (iter (fun s' => step s' (Some tt) (Some (a1, a2))) k s) (Some tt) (Some (a1, a2)) = Some (GPair g1 g2) /\
              save_out (iter (fun s' => step s' (Some tt) (Some (a1, a2))) k s) (Some tt) (Some (a1, a2)) = Some r_save /\
              stor_eq (iter (fun s' => step s' (Some tt) (Some (a1, a2))) k s) s2
          end
      | (s1, None) =>
          match save_pair s1 a1 a2 with
          | (s2, r_save) =>
              get_out (iter (fun s' => step s' (Some tt) (Some (a1, a2))) k s) (Some tt) (Some (a1, a2)) = Some GEmpty /\
              save_out (iter (fun s' => step s' (Some tt) (Some (a1, a2))) k s) (Some tt) (Some (a1, a2)) = Some r_save /\
              stor_eq (iter (fun s' => step s' (Some tt) (Some (a1, a2))) k s) s2
          end
      end.

  (** **stable_get.** On a **held-request** trajectory (the get request [gr]
      and the save request [sr] held on the ports across [n] then [m] cycles,
      [n <= m]), the get response, **once it appears**, is **stable** — the
      same value at every later cycle: if the response is [Some r] at cycle
      [n], it is [Some r] at cycle [m]. Combined with [corr_get] (which pins
      the response to the pure core [get_pair s]'s result at the **handling**
      cycle), this ensures the response is correct at **every** cycle where it
      appears, not just the handling cycle. Needed by the [ResponderSig]
      adapter's [correct] obligation (task #57). *)
  Parameter stable_get : forall (s : t) (gr : option unit) (sr : option (nat * nat)),
    forall (n m : nat), n <= m ->
    match get_out (iter (fun s' => step s' gr sr) n s) gr sr with
    | Some r => get_out (iter (fun s' => step s' gr sr) m s) gr sr = Some r
    | None => True
    end.

  (** **step_get_stored_sub.** A get step never adds pairs: any pair stored
      after [step s (Some tt) None] was already stored in [s]. Used for the
      [get_traj] stored-subset induction in [get_entry]. *)
  Parameter step_get_stored_sub : forall (s : t) (p : nat * nat),
    In p (stored (step s (Some tt) None)) -> In p (stored s).

  (** **step_none_stored_sub.** An idle get step never adds pairs: any pair
      stored after [step s None None] was already stored in [s]. The
      [None]-step successor is the step the get protocol takes on
      [CheckReady] and on leaving [Done], so this pairs with
      [step_get_stored_sub] for the [get_traj] stored-subset induction in
      [get_entry]. *)
  Parameter step_none_stored_sub : forall (s : t) (p : nat * nat),
    In p (stored (step s None None)) -> In p (stored s).

  (** **stable_save.** On a **held-request** trajectory (the get request [gr]
      and the save request [sr] held on the ports across [n] then [m] cycles,
      [n <= m]), the save response, **once it appears**, is **stable** — the
      same value at every later cycle: if the response is [Some r] at cycle
      [n], it is [Some r] at cycle [m]. Combined with [corr_save] (which pins
      the response to the pure core [save_pair s a1 a2]'s result at the
      **handling** cycle), this ensures the response is correct at **every**
      cycle where it appears, not just the handling cycle. Needed by the
      [ResponderSig] adapter's [correct] obligation (task #57). *)
  Parameter stable_save : forall (s : t) (gr : option unit) (sr : option (nat * nat)),
    forall (n m : nat), n <= m ->
    match save_out (iter (fun s' => step s' gr sr) n s) gr sr with
    | Some r => save_out (iter (fun s' => step s' gr sr) m s) gr sr = Some r
    | None => True
    end.

  (** **progress_joint.** From any state [s] with **both** a get request [gr]
      and a save request [sr] presented (both ports active), **both** requests
      are **handled** within [cycle_bound s gr sr] cycles: there is an
      [n <= cycle_bound s gr sr] at which the get response is produced **and**
      the save response is produced. Derived from [progress_get] +
      [progress_save] + [stable_get] / [stable_save]: take [n] as the maximum
      of the two handling cycles; stability carries each response forward
      to [n]. *)
  Lemma progress_joint : forall (s : t) (gr : option unit) (sr : option (nat * nat)),
    gr <> None -> sr <> None ->
      exists n, n <= cycle_bound s gr sr /\
        get_out (iter (fun s' => step s' gr sr) n s) gr sr <> None /\
        save_out (iter (fun s' => step s' gr sr) n s) gr sr <> None.
  Proof.
    intros s gr sr Hgr Hsr.
    destruct (progress_get s gr sr Hgr) as [n1 [Hn1 Hout1]].
    destruct (progress_save s gr sr Hsr) as [n2 [Hn2 Hout2]].
    exists (Nat.max n1 n2). split; [lia|].
    assert (Hg : get_out (iter (fun s' => step s' gr sr) (Nat.max n1 n2) s) gr sr <> None).
    { destruct (get_out (iter (fun s' => step s' gr sr) n1 s) gr sr) as [r |] eqn:Eg; [| congruence].
      pose proof (stable_get s gr sr n1 (Nat.max n1 n2) (Nat.le_max_l n1 n2)) as Hs.
      rewrite Eg in Hs. simpl in Hs. rewrite Hs. discriminate. }
    assert (Hs_ : save_out (iter (fun s' => step s' gr sr) (Nat.max n1 n2) s) gr sr <> None).
    { destruct (save_out (iter (fun s' => step s' gr sr) n2 s) gr sr) as [r |] eqn:Es; [| congruence].
      pose proof (stable_save s gr sr n2 (Nat.max n1 n2) (Nat.le_max_r n1 n2)) as Hs.
      rewrite Es in Hs. simpl in Hs. rewrite Hs. discriminate. }
    split; assumption.
  Qed.

  (** **get_out_removes.** A [GPair a1 a2] response at [s] (get port held,
      save port idle) has already removed the pair: the idle successor
      [step s None None] — the step the get protocol takes on leaving
      [Done], whose [resp_in] is [None] — stores neither [(a1, a2)] nor its
      swapped orientation [(a2, a1)], and is quiescent on both
      ports. The swapped orientation is excluded as well, since a
      stored pair is an unordered pair of addresses: either orientation
      of the fetched pair must be gone for the canonical exclusion
      [~ In (canon_pair p) (map canon_pair (stored _))] to follow.
      The quiescence conjunct lets subsequent idle steps be no-ops
      ([idle_noop]), so the exclusion persists to the protocol
      endpoint. This is the machine-level removal law that
      [corr_get] + [get_some_removes] do not give: those pin only
      the pure core's result state at one handling cycle, not the
      machine state after the response-producing [Done] step. *)
  Parameter get_out_removes : forall (s : t) (a1 a2 : nat),
    get_out s (Some tt) None = Some (GPair a1 a2) ->
    ~ In (a1, a2) (stored (step s None None)) /\
    ~ In (a2, a1) (stored (step s None None)) /\
    in_flight_get (step s None None) = false /\
    in_flight_save (step s None None) = false.

End ActivePairsStorageSig.
