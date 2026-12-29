(**
 * Allocator — the abstract allocator interface (signature only).
 *
 * This module defines the **abstract allocator** — the interface that
 * manages *free cells* over a virtual address range. It is an **abstract
 * module type** ([AllocatorSig]): **one interface, swappable internals**.
 * The machine is a functor over [AllocatorSig], and different
 * implementations (a bitmap-based first-fit for wires, a best-fit pool for
 * IN) plug in without changing the machine. **Policy, coalescing, and state
 * layout are implementation details** — they are how an implementation
 * discharges the contract, not part of it.
 *
 * **The machine — the *how* — is a two-port clocked machine over [t].**
 * The pure core is kept; the machine is added (the same direction as
 * the reducer's clocked machine). The machine's state
 * is [t] — the allocation metadata the allocator **already owns**, so there is **no separate machine state** and no
 * [init]-into-state. The two request ports are the per-cycle **inputs**
 * (Mealy: the A1 pure, time-free form [(state, input) -> (next-state,
 * output)], as defined in [Rtl]): the **alloc
 * port** (input [option nat] = a requested size, [None] = no request; output
 * [option AllocRes] = a response) and the **free port** (input
 * [option (nat * nat)] = a [(base, size)], [None] = no request; output
 * [bool] = an ack). The **response asymmetry** (an allocation **requires a
 * response**, a free requires **no response value**, only an ack) is carried
 * by the two output windows ([alloc_out] / [free_out]).
 *
 * **The local progress laws.** Two progress laws, one per port
 * ([progress_alloc] / [progress_free]): from any state with a request
 * presented on the port, the request is **handled** (a response produced /
 * acked) within [cycle_bound] cycles. They are **per-request** and
 * **uniformly bounded** (the bound is computable from the state and the
 * ports), and **local** — over the allocator's own [t] + ports, **no**
 * net/memory/global state in the contract (the same locality as the
 * reducer's local refinement). Because the
 * state is [t] (not a state carrying the in-flight request), the laws are
 * predicates on ([t], ports), not pure state predicates as in the reducer —
 * the direct consequence of "no machine state" + "two-port", exactly what
 * A1's pure, time-free Mealy form prescribes. The laws assume the **held-request handshake**: the
 * request is held on the port across the [n] cycles; the implementation
 * guarantees it is handled (and not double-processed) within the bound.
 *
 * **The correspondence laws.** Two correspondence laws, one per port
 * ([corr_alloc] / [corr_free]): from any state with a request presented on
 * the port (the other port idle), there is a cycle within [cycle_bound] at
 * which the machine has **handled** the request, and at that cycle the
 * machine's response equals the pure core's result and the machine's state
 * equals the pure core's result state (**propositional equality**). This is
 * the machine↔core refinement: the machine is a clocked version of the
 * pure core. The joint case (both ports active) is covered by the joint-port
 * laws below.
 *
 * **The joint-port laws (F).** The joint case (both ports active in the same
 * cycle) is **specified** (not forbidden): [progress_joint] states that both
 * requests are handled within the same [cycle_bound s ar fr] the per-port laws
 * use, and [corr_joint] states that at the handling point both responses match
 * the pure core and the state equals the pure core's result of applying both
 * operations in the pinned order **alloc-then-free** ([free (fst (alloc s n))
 * b m]).
 *
 * **The in-flight windows.** The in-flight windows are quiescence
 * predicates, **per port**: [in_flight_alloc] indicates "an
 * allocation request is in flight on the alloc port" and [in_flight_free]
 * indicates "a free request is in flight on the free port." They enable the
 * protocol's readiness-check (the requester checks the responder's **driven**
 * port is not in flight before sending) and the pipelined extension. The
 * per-port [in_flight_alloc_consistent] / [in_flight_free_consistent] laws
 * state each window's relation to the handshake: the initial state is
 * quiescent, presenting a request on the port from quiescence sets the
 * window, and handling the in-flight request (the response appearing) clears
 * it. The whole-module quiescence is the **disjunction** of the
 * per-port predicates.
 *
 * **Layering.** [Allocator] sits at the **bottom** of the [Arch] layer, at
 * the same level as [Util]. It is **not Stdlib-only**:
 * it [Require Import]s [ClockDomain] (for [ClockCfg]), [Util] (for
 * [iter]), and the temporal layer ([Rtl], [Ltl], [LtlTac]) in addition to Rocq Stdlib ([PeanoNat], [Lia], [Lists]) — this is
 * Arch→Arch, a valid downward dependency. It is **region-agnostic**:
 * the region is a *parameter* of the allocator interface
 * ([RegionCfg]), not a separate module, so one block-allocator interface
 * serves every block-allocated region (IN, wires, types).
 *
 * **The contract (six laws).** Every implementation of [AllocatorSig] must
 * prove the six laws declared in the module type:
 * * [alloc_from_free] — [alloc n = AOk b] implies the cells [b <= i < b + n]
 *   were free before the allocation.
 * * [alloc_now_live] — [alloc n = AOk b] implies the cells [b <= i < b + n]
 *   are live after the allocation.
 * * [free_restores] — if the cells [b <= i < b + n] are live, [free b n]
 *   makes them free again.
 * * [no_overlap] — two successive successful allocations never return
 *   overlapping ranges. (A consequence of [alloc_from_free] +
 *   [alloc_now_live]; declared separately to make the contract explicit and
 *   to give implementations a direct target.)
 * * [conserve] — the number of free cells plus the number of live cells
 *   always equals the region size [rc_hi - rc_lo] (the counting invariant).
 * * [adequate] — if a contiguous run of [n] free cells exists within the
 *   region, [alloc n] succeeds (does not return [AOom]).
 *
 * **Why [adequate] is contiguous-run, not total-available.** [adequate] is
 * stated as *contiguous-run*, deliberately **not** "total free >= n". A
 * non-compacting block allocator can OOM with total free >= n
 * (fragmentation: two runs of 3, ask for 4). Contiguous-run is the honest
 * common denominator that every block-allocator implementation (first-fit,
 * best-fit, pool) can discharge.
 *
 * **Why [AOk] carries only the base.** [alloc n] is all-or-nothing and
 * cell-fine, so the size on success *is* [n]. Echoing a length would be
 * redundant and would require an extra exact-size law; dropping it keeps the
 * contract minimal. [free b n] takes the same [n].
 *
 * **What is NOT the allocator's job.**
 * * **No-spurious-OOM is a correctness-layer property, not the
 *   allocator's.** The allocator's entire contract is *"hand out a
 *   contiguous run of n if one exists."* Whether the math model's abstract
 *   "room" implies the RTL has a contiguous run is a **top-level
 *   correctness theorem** — it must relate the math model's room to the
 *   RTL's largest free run *through the encoder's layout*. Keeping it out is
 *   what lets the allocator stay standalone and region-agnostic.
 * * **No I/O.** The allocator manages free cells only; it never reads or
 *   writes memory contents. In-place rewiring of net links is not its job.
 *
 * **Deferred scope (out of this module).** Concrete implementations
 * (bitmap first-fit for wires, best-fit pool for IN) — including the
 * **concrete two-port machine** (the per-cycle [step] + the discharge of the
 * two [progress] laws); the region instantiations (IN / wires / types);
 * the active-pairs storage (a separate component backed by its own
 * allocator region and memory instance, not part of this signature);
 * and the top-level property reformulation to the
 * largest-contiguous-run framing. No instance exists yet, so the
 * signature's satisfiability is unestablished until a region-specific
 * implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import ClockDomain.
Require Import Util.
Require Import Rtl.
Require Import Ltl.
Require Import LtlTac.

Open Scope nat_scope.

(**************************************************************************)
(** ** Region configuration and allocation result *)

(** [RegionCfg] is the configuration of one block-allocated **region**: the
    virtual address range it spans — the cells [i] with [rc_lo <= i < rc_hi].
    * The region is a *parameter* of the allocator interface,
      not a separate module: one [AllocatorSig] serves every block-allocated
      region.
    * It is a **module type** (rather than a record) because [AllocatorSig]
      is parameterized by it, and Rocq module-type parameters must be module
      types. A concrete region configuration is a module providing the two
      parameters, e.g. [Module MyCfg : RegionCfg. Definition rc_lo := 0.
      Definition rc_hi := 1024. End MyCfg.]. *)
Module Type RegionCfg.
  (** The lowest cell index of the region (inclusive). *)
  Parameter rc_lo : nat.

  (** The highest cell index of the region (exclusive): the region is the
      cells [i] with [rc_lo <= i < rc_hi]. *)
  Parameter rc_hi : nat.
End RegionCfg.

(** [AllocRes] is the result of an allocation request:
    * [AOk base] — success: the allocated block starts at [base]. The size is
      the requested [n] (allocation is all-or-nothing and cell-fine), so no
      length is echoed.
    * [AOom] — out of memory: no suitable block was found. *)
Inductive AllocRes := AOk : nat -> AllocRes | AOom : AllocRes.

(** [range_cells lo hi] is the list of the cell indices in the half-open
    range [lo .. hi - 1] (the cells [i] with [lo <= i < hi]), in ascending
    order; it is empty when [lo >= hi]. It is the counting domain of the
    [conserve] law: the free/live cell counts are summed over it. *)
Fixpoint range_cells (lo hi : nat) : list nat :=
  match hi with
  | O => nil
  | S h' => if Nat.leb lo h' then range_cells lo h' ++ h' :: nil else nil
  end.

(**************************************************************************)
(** ** The allocator interface *)

(** [AllocatorSig clk cfg] is the **abstract allocator** for the clock domain
    [clk.dom] and the region configured by [cfg]: one interface, swappable
    internals. An implementation provides an opaque state [t], the single
    window [is_free] into it, the operations [init] / [alloc] / [free], proofs
    of the six contract laws below, and the **machine**: the
    per-cycle transition [step], the port windows [alloc_out] / [free_out] /
    [cycle_bound], and the proofs of the two [progress] laws. Policy,
    coalescing, and state layout are implementation details — they are how an
    implementation discharges the contract, not part of it.
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
      reg_init, fsm_at). It is unused in the signature body — it pins the
      clock domain on the interface (every inhabitant is clock-parametrized),
      mirroring [ReducerSig].
    * The **pure core is kept** (A1: [alloc] / [free] stay pure and time-free);
      the **machine is added** (the per-cycle trajectory, A1/A2). The machine
      state is [t] (the allocation metadata the allocator already owns, P4) —
      **not** a separate machine state, and **not** global.
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (types, operations, and the law statements) are all
      [Parameter]s — an implementing module supplies the definitions and the
      proofs. *)
Module Type AllocatorSig (clk : ClockCfg) (cfg : RegionCfg).

  (** [t] is the allocator's **opaque state** — the allocation metadata
      (a bitmap, a pool, a free-list, ...). Its layout is an implementation
      detail; the only window into it is [is_free]. The
      allocator owns its allocation metadata; the data regions themselves
      are shared and are not part of this state.) *)
  Parameter t : Type.

  (** [is_free s i] is [true] iff the cell [i] is **free** in the state
      [s]. It is the *only* window into the opaque state [t]: every law of
      the contract, and every client of the allocator, reasons about the
      state through it. *)
  Parameter is_free : t -> nat -> bool.

  (** [init] is the initial state: **every cell of the region is free**
      (the cells [i] with [cfg.rc_lo <= i < cfg.rc_hi]). *)
  Parameter init : t.

  (** [alloc s n] requests a block of [n] contiguous cells from the state
      [s]. It returns the updated state together with the result:
      * [(s', AOk b)] — success: the block [b <= i < b + n] is now live in
        [s'] (the size on success is the requested [n]; no length is
        echoed);
      * [(_, AOom)] — out of memory: no suitable block was found.
      Allocation is **all-or-nothing**: it either hands out exactly [n]
      contiguous cells or it does not allocate at all. *)
  Parameter alloc : t -> nat -> t * AllocRes.

  (** [free s b n] releases the block [b <= i < b + n] in the state [s],
      returning the updated state. It is the inverse of [alloc] for the
      released range (see [free_restores]). *)
  Parameter free : t -> nat -> nat -> t.

  (**************************************************************************)
  (** ** The contract — the six laws *)

  (** **Law 1 — alloc only from free cells.** If [alloc s n] succeeds with
      base [b], then every cell of the allocated range [b <= i < b + n] was
      **free** in the state [s] *before* the allocation (and the range lies
      within the region). *)
  Parameter alloc_from_free : forall (s : t) (n : nat) (b : nat),
    snd (alloc s n) = AOk b ->
    forall i, cfg.rc_lo <= i -> i < b + n -> b <= i -> is_free s i = true.

  (** **alloc_rc_lo**: a successful allocation returns a base
      inside the region: [cfg.rc_lo <= b] and [b + n <= cfg.rc_hi].
      Without this law the per-grant facts below [rc_lo] are not
      provable; with it, granted bases are always at or above [rc_lo],
      so [alloc_from_free] / [alloc_now_live] apply to every cell of a
      granted range. *)
  Parameter alloc_rc_lo : forall (s : t) (n : nat) (b : nat),
    snd (alloc s n) = AOk b -> cfg.rc_lo <= b /\ b + n <= cfg.rc_hi.

  (** **Law 2 — alloc makes the range live.** If [alloc s n] succeeds with
      base [b], then every cell of the allocated range [b <= i < b + n] is
      **live** (not free) in the state *after* the allocation. Together
      with [alloc_from_free], this is what makes [no_overlap] hold. *)
  Parameter alloc_now_live : forall (s : t) (n : nat) (b : nat),
    snd (alloc s n) = AOk b ->
    forall i, b <= i -> i < b + n -> is_free (fst (alloc s n)) i = false.

  (** **Law 3 — free restores the range.** If every cell of the range
      [b <= i < b + n] is **live** in the state [s], then [free s b n] makes
      every cell of that range **free** again. *)
  Parameter free_restores : forall (s : t) (b n : nat),
    (forall i, b <= i -> i < b + n -> is_free s i = false) ->
    forall i, b <= i -> i < b + n -> is_free (free s b n) i = true.

  (** **free_makes_free**: [free s b n] makes every cell of the
      range [b <= i < b + n] **free**, unconditionally. The unconditional
      companion of [free_restores] (whose liveness premise fails when the
      range is already partly free, e.g. a second free of the same range):
      the [CtlFree1]/[CtlFree2] exclusion argument frees a cell that may
      already have been freed by the first free. *)
  Parameter free_makes_free : forall (s : t) (b n i : nat),
    b <= i -> i < b + n -> is_free (free s b n) i = true.

  (** **alloc_preserves_live**: allocation leaves already-live cells
      live (liveness bridge for [alloc_live]). *)
  Parameter alloc_preserves_live : forall (s : t) (n : nat) (i : nat),
    is_free s i = false -> is_free (fst (alloc s n)) i = false.

  (** **free_preserves_outside**: freeing a block leaves cells
      outside the block unchanged (liveness bridge for [alloc_live]). *)
  Parameter free_preserves_outside : forall (s : t) (b n i : nat),
    i < b \/ b + n <= i -> is_free (free s b n) i = is_free s i.

  (** **Law 4 — no overlap.** Two **successive** successful allocations
      never return overlapping ranges: if [alloc s n1] returns base [b1]
      and the following [alloc s1 n2] returns base [b2], then the ranges
      [b1 <= i < b1 + n1] and [b2 <= i < b2 + n2] are disjoint. This is a
      *consequence* of [alloc_from_free] + [alloc_now_live] (the second
      allocation cannot return a cell the first one made live); it is
      declared separately to make the contract explicit and to give
      implementations a direct target. *)
  Parameter no_overlap : forall (s : t) (n1 n2 : nat),
    match alloc s n1 with
    | (s1, AOk b1) =>
      match alloc s1 n2 with
      | (_, AOk b2) =>
        ~ ((b1 <= b2 /\ b2 < b1 + n1) \/ (b2 <= b1 /\ b1 < b2 + n2))
      | _ => True
      end
    | _ => True
    end.

  (** **Law 5 — conserve (counting invariant).** For every state [s], the
      number of **free** cells of the region plus the number of **live**
      cells of the region equals the region size [cfg.rc_hi - cfg.rc_lo].
      The counts are taken over [range_cells cfg.rc_lo cfg.rc_hi]. This
      invariant holds for *any* [is_free] (each cell is either free or
      live); it names the invariant and guards against implementations that
      extend the range. *)
  Parameter conserve : forall (s : t),
    list_sum (map (fun i => if is_free s i then 1 else 0)
                 (range_cells cfg.rc_lo cfg.rc_hi)) +
    list_sum (map (fun i => if is_free s i then 0 else 1)
                 (range_cells cfg.rc_lo cfg.rc_hi)) =
    cfg.rc_hi - cfg.rc_lo.

  (** **Law 6 — adequate (contiguous-run).** If there **exists** a base [b]
      such that the range [b <= i < b + n] lies within the region
      ([cfg.rc_lo <= b] and [b + n <= cfg.rc_hi]) and every cell of it is
      **free** in the state [s], then [alloc s n] **succeeds** (does not
      return [AOom]). Stated as *contiguous-run*, deliberately **not**
      "total free >= n": a non-compacting block allocator can OOM with
      total free >= n (fragmentation: two runs of 3, ask for 4), and
      contiguous-run is the honest common denominator every block-allocator
      implementation can discharge. *)
  Parameter adequate : forall (s : t) (n : nat),
    (exists b, cfg.rc_lo <= b /\ b + n <= cfg.rc_hi /\
               forall i, b <= i -> i < b + n -> is_free s i = true) ->
    snd (alloc s n) <> AOom.

  (**************************************************************************)
  (** ** The machine — the *how* — added *)

  (** The machine's **state is [t]** (no separate machine state —
      the allocator already owns [t] as its state). The two request ports
      are the per-cycle **inputs**; the transition is **Mealy**
      (the A1 pure, time-free form [(state, input) -> (next-state,
      output)], as defined in [Rtl]). The alloc-port input
      is [option nat] (a requested size; [None] = no request this cycle); the
      free-port input is [option (nat * nat)] (a [(base, size)]; [None] = no
      request this cycle). *)

  (** [step s ar fr] advances the machine by **one cycle**: the next metadata
      after consuming the alloc-port input [ar] and the free-port input [fr].
      It is the per-cycle transition (A2: state changes only by an explicit
      step; there is no implicit "the step takes N cycles"). *)
  Parameter step : t -> option nat -> option (nat * nat) -> t.

  (** [alloc_out s ar fr] is the **alloc-port response** this cycle: [Some r]
      (where [r] is [AOk base] / [AOom]) when the in-flight allocation is
      **handled**, [None] otherwise. (An allocation **requires a
      response**.) *)
  Parameter alloc_out : t -> option nat -> option (nat * nat) -> option AllocRes.

  (** [free_out s ar fr] is the **free-port acknowledgement** this cycle:
      [true] when the in-flight free is **handled**. (A free
      requires **no response value**, only an ack.) *)
  Parameter free_out : t -> option nat -> option (nat * nat) -> bool.

  (** [cycle_bound s ar fr] is the **uniform bound** on the number of cycles to
      handle the in-flight request(s), computable from the state [s] and the
      port inputs. *)
  Parameter cycle_bound : t -> option nat -> option (nat * nat) -> nat.

  (** [cycle_bound_step_mono] is the **monotone non-increasing** property of
      [cycle_bound] under one allocator step: stepping the allocator (with any
      port inputs) does not increase the [cycle_bound] (evaluated with any port
      inputs). By iteration, [cycle_bound] is non-increasing along any driven
      trajectory. This lets the composite [global_cycle_bound] bound the
      [cycle_bound] at a protocol phase's entry state (a few overhead steps
      after the pure-core handling state) by the [cycle_bound] at the pure-core
      handling state, so the pure-core result states serve as proxies for the
      phase entry states. *)
  Parameter cycle_bound_step_mono : forall (s : t) (ar1 : option nat)
      (fr1 : option (nat * nat)) (ar2 : option nat) (fr2 : option (nat * nat)),
    cycle_bound (step s ar1 fr1) ar2 fr2 <= cycle_bound s ar2 fr2.

  (** [init_cycle_bound] is a **uniform cap** on [cycle_bound] at the
      initial state [init]: whatever the port inputs, the bound from
      [init] never exceeds this constant. Together with
      [cycle_bound_step_mono], it caps [cycle_bound] at every
      [reachable] state (see [cycle_bound_reachable_le]). *)
  Parameter init_cycle_bound : nat.

  (** [cycle_bound_init] states the cap: for **all** port inputs
      [ar] and [fr] (both ports, total), [cycle_bound init ar fr]
      is at most [init_cycle_bound]. *)
  Parameter cycle_bound_init : forall (ar : option nat)
      (fr : option (nat * nat)),
    cycle_bound init ar fr <= init_cycle_bound.

  (** [reachable s] means [s] can be obtained from [init] by a finite
      (possibly empty) sequence of [step]s with arbitrary port inputs:
      [init] itself is reachable, and one [step] from a reachable state
      is reachable. *)
  Inductive reachable : t -> Prop :=
  | reachable_init : reachable init
  | reachable_step : forall (s : t) (ar : option nat)
      (fr : option (nat * nat)),
      reachable s -> reachable (step s ar fr).

  (** [cycle_bound_reachable_le] is the **reachable-state cap**:
      [cycle_bound] at every [reachable] state is at most
      [init_cycle_bound] (for all port inputs). By induction on the
      [reachable] derivation: the base case is [cycle_bound_init],
      and each [step] preserves the cap by [cycle_bound_step_mono]. *)
  Lemma cycle_bound_reachable_le : forall (s : t), reachable s ->
    forall (ar : option nat) (fr : option (nat * nat)),
      cycle_bound s ar fr <= init_cycle_bound.
  Proof.
    intros s Hr ar fr.
    exact (reachable_le
      (fun P Hinit Hstep s0 Hr0 =>
         reachable_ind P Hinit
           (fun s1 ar1 fr1 Hr1 IH1 => Hstep s1 (ar1, fr1) Hr1 IH1) s0 Hr0)
      (fun inp => cycle_bound_init (fst inp) (snd inp))
      (fun s0 inp1 inp2 => cycle_bound_step_mono s0 (fst inp1) (snd inp1) (fst inp2) (snd inp2))
      s Hr (ar, fr)).
  Qed.

  (** [cycle_bound_free_uniform] is the **free-request uniformity** of
      [cycle_bound]: the bound on handling a free request does not depend on
      the specific (base, size) target, only on the state. This lets the
      composite [global_cycle_bound] use a fixed placeholder target for the
      free protocol even though the actual target (derived from the reducer's
      result) is only determined once the reducer phase has run. *)
  Parameter cycle_bound_free_uniform : forall (s : t) (t1 t2 : nat * nat),
    cycle_bound s None (Some t1) = cycle_bound s None (Some t2).

  (** [cycle_bound_alloc_uniform]: the alloc-request bound does not grow with
      the requested size: the bound for [Some n] is at most the bound for the
      placeholder [Some 0]. The analogue of [cycle_bound_free_uniform] for
      the alloc port: it lets the composite [global_cycle_bound] use a
      **size-independent worst-case** alloc term (the per-agent list is only
      known once [RhsShape] emits it, i.e. after [CtlPrepare]) while the
      per-agent loop itself uses the exact [cycle_bound s (Some n)]. *)
  Parameter cycle_bound_alloc_uniform : forall (s : t) (n : nat),
    cycle_bound s (Some n) None <= cycle_bound s (Some 0) None.

  (** [cycle_bound_free_mono] is the **free-operation monotonicity** of
      [cycle_bound]: performing a pure-core [free] operation does not increase
      the [cycle_bound] for a subsequent free request (evaluated with any free
      request). Combined with [cycle_bound_step_mono] (which covers the
      protocol-overhead steps after the free) and [cycle_bound_free_uniform]
      (which removes the target dependence), this lets the composite
      [global_cycle_bound] bound the [cycle_bound] at the free2 phase's entry
      state (after the free1 operation) by the [cycle_bound] at the alloc2
      result state. *)
  Parameter cycle_bound_free_mono : forall (s : t) (b sz : nat) (t : nat * nat),
    cycle_bound (free s b sz) None (Some t) <= cycle_bound s None (Some t).

  (** [cycle_bound_alloc_free_mono] is the **alloc-operation monotonicity** of
      the free [cycle_bound]: performing a pure-core [alloc] operation does not
      decrease the [cycle_bound] for a subsequent free request (evaluated with
      any free request). Intuitively, allocating more memory cannot make a
      subsequent free cheaper. Combined with [cycle_bound_step_mono] and
      [cycle_bound_free_mono], this lets the composite [global_cycle_bound]
      bound the free [cycle_bound] at an intermediate phase entry (e.g. the
      free2 entry, after the free1 operation) by the [cycle_bound] at a later
      pure-core proxy state (two allocations further along). *)
  Parameter cycle_bound_alloc_free_mono : forall (s : t) (n : nat) (t : nat * nat),
    cycle_bound s None (Some t) <= cycle_bound (fst (alloc s n)) None (Some t).

  (**************************************************************************)
  (** ** The progress laws *)

  (** **progress_alloc.** From any state [s] with an **allocation request**
      presented on the alloc port ([ar <> None]), the request is **handled** —
      a response is produced ([alloc_out <> None]) — within [cycle_bound s ar
      fr] cycles. It is **per-request** and **uniformly bounded** (the bound is
      computable from the state and the ports). The request is **held** on the
      port across the [n] cycles (the held-request handshake); the
      implementation guarantees it is handled (and not double-processed) within
      the bound. A [Parameter] every implementation must prove (A10: progress
      is a predicate on the state + ports). *)
  Parameter progress_alloc : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
    ar <> None -> exists n, n <= cycle_bound s ar fr /\
      alloc_out (iter (fun s' => step s' ar fr) n s) ar fr <> None.

  (** **progress_free.** From any state [s] with a **free request** presented
      on the free port ([fr <> None]), the request is **handled** — acked
      ([free_out = true]) — within [cycle_bound s ar fr] cycles. It is
      **per-request** and **uniformly bounded**. The request is **held** on the
      port across the [n] cycles (the held-request handshake). A [Parameter]
      every implementation must prove (A10). *)
  Parameter progress_free : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
    fr <> None -> exists n, n <= cycle_bound s ar fr /\
      free_out (iter (fun s' => step s' ar fr) n s) ar fr = true.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress laws *)

  (** [sig_state ar fr s] is the **state waveform** of the allocator from
      start state [s] with the port inputs [ar] / [fr] **held**: the
      [Rtl.sig] trajectory of the input-specialized step driven by the
      constant [tt] input (a named instance of [unfold], A2/A3). *)
  Definition sig_state (ar : option nat) (fr : option (nat * nat))
      (s : t) : Rtl.sig t :=
    unfold s (fun st _ => step st ar fr) (sig_const tt).

  (** The waveform is the held-input [iter] trajectory. *)
  Lemma sig_state_iter : forall (ar : option nat) (fr : option (nat * nat))
      (s : t) (k : nat),
    sig_state ar fr s k = iter (fun s' => step s' ar fr) k s.
  Proof. intros ar fr s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_alloc_sig.** The **folded** form of [progress_alloc]:
      from cycle 0 with an alloc request presented, a response appears
      within [cycle_bound s ar fr] on the [sig_state] waveform, stated as
      a [LeadsTo] so the [Ltl]/[LtlTac] layer fires on it. Derived from
      [progress_alloc] via [sig_state_iter]. *)
  Lemma progress_alloc_sig : forall (s : t) (ar : option nat)
      (fr : option (nat * nat)),
    ar <> None ->
    LeadsTo (cycle_bound s ar fr)
      (fun k => k = 0 /\ ar <> None)
      (fun k => alloc_out (sig_state ar fr s k) ar fr <> None).
  Proof.
    intros s ar fr Har. ltl_leadsto. destruct Hphi as [Hk0 _]. subst k.
    destruct (progress_alloc s ar fr Har) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (** **progress_free_sig.** The **folded** form of [progress_free]:
      from cycle 0 with a free request presented, the ack appears within
      [cycle_bound s ar fr] on the [sig_state] waveform. Derived from
      [progress_free] via [sig_state_iter]. *)
  Lemma progress_free_sig : forall (s : t) (ar : option nat)
      (fr : option (nat * nat)),
    fr <> None ->
    LeadsTo (cycle_bound s ar fr)
      (fun k => k = 0 /\ fr <> None)
      (fun k => free_out (sig_state ar fr s k) ar fr = true).
  Proof.
    intros s ar fr Hfr. ltl_leadsto. destruct Hphi as [Hk0 _]. subst k.
    destruct (progress_free s ar fr Hfr) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.

  (**************************************************************************)
  (** ** The correspondence laws (P1) *)

  (** **corr_alloc.** From any state [s] with an **allocation request** [n]
      presented on the alloc port (the free port idle), there is a cycle [k]
      within [cycle_bound s (Some n) None] at which the machine has **handled**
      the request, and at [k] the response equals the pure core [alloc s n]'s
      result and the machine's state equals [alloc s n]'s result state
      (**propositional equality**). This is the machine↔core refinement: the
      machine is a clocked version of the pure core. *)
  Parameter corr_alloc : forall (s : t) (n : nat),
    exists k, k <= cycle_bound s (Some n) None /\
      exists r : AllocRes,
        alloc_out (iter (fun s' => step s' (Some n) None) k s) (Some n) None = Some r /\
        r = snd (alloc s n) /\
        iter (fun s' => step s' (Some n) None) k s = fst (alloc s n).

  (** **corr_free.** From any state [s] with a **free request** [(b, n)]
      presented on the free port (the alloc port idle), there is a cycle [k]
      within [cycle_bound s None (Some (b, n))] at which the machine has
      **acked** the request, and at [k] the machine's state equals the pure
      core [free s b n]'s result state (**propositional equality**). (A free
      requires no response value, only an ack.) *)
  Parameter corr_free : forall (s : t) (b n : nat),
    exists k, k <= cycle_bound s None (Some (b, n)) /\
      free_out (iter (fun s' => step s' None (Some (b, n))) k s) None (Some (b, n)) = true /\
      iter (fun s' => step s' None (Some (b, n))) k s = free s b n.

  (**************************************************************************)
  (** ** The in-flight windows (A10) *)

  (** [in_flight_alloc s] is [true] iff an **allocation request** is **in
      flight** in the state [s] (presented on the alloc port and not yet
      handled). It is the A10 quiescence predicate for the **alloc port**: the
      protocol's readiness-check consults it before presenting a new request on
      that port. *)
  Parameter in_flight_alloc : t -> bool.

  (** **in_flight_alloc_consistent.** The [in_flight_alloc] window is
      **consistent** with the alloc-port handshake: the initial state is
      quiescent ([in_flight_alloc init = false]); from a quiescent state,
      presenting an allocation request sets [in_flight_alloc] to [true]; and
      from an in-flight state, when the in-flight allocation is handled (a
      response is produced), [in_flight_alloc] returns to [false]. The clearing
      is keyed on the **response** (the in-flight request being handled), not on
      the port going idle: the held-request handshake holds the request on the
      port across the in-flight cycles, so the response appears while the
      request is still held. *)
  Parameter in_flight_alloc_consistent :
      in_flight_alloc init = false
      /\ forall (s : t) (ar : option nat) (fr : option (nat * nat)),
           (in_flight_alloc s = false -> ar <> None ->
             in_flight_alloc (step s ar fr) = true)
           /\ (in_flight_alloc s = true ->
              alloc_out s ar fr <> None ->
                in_flight_alloc (step s ar fr) = false).

  (** **in_flight_alloc_held.** On a **held-request** step (the alloc request
      [n] held on the alloc port, the free port idle), the alloc in-flight
      window, **once opened**, stays open **until the response is produced**:
      if [in_flight_alloc s = true] and the response is not yet observable at
      [s] ([alloc_out s (Some n) None = None]), then
      [in_flight_alloc (step s (Some n) None) = true]. This is the
      "window stays open" companion to [in_flight_alloc_consistent] (which
      covers the opening, 2nd conjunct, and the clearing, 3rd conjunct):
      together the three laws fully characterize the in-flight window on a
      held-request trajectory — it opens on the first request, stays open
      while the response is not yet produced, and clears one step after the
      response is produced. Needed by the composite [unit_progress] proof: the
      alloc in-flight window is opened at the first request step and must stay
      open through the handling cycle, so that the state one step after the
      handling cycle is quiescent and the final [Done] None-step collapses via
      [idle_preserves_alloc_state]. *)
  Parameter in_flight_alloc_held :
    forall (s : t) (n : nat),
      in_flight_alloc s = true ->
      alloc_out s (Some n) None = None ->
        in_flight_alloc (step s (Some n) None) = true.

  (** [in_flight_free s] is [true] iff a **free request** is **in flight** in
      the state [s] (presented on the free port and not yet handled). It is the
      A10 quiescence predicate for the **free port**: the protocol's
      readiness-check consults it before presenting a new request on that port. *)
  Parameter in_flight_free : t -> bool.

  (** **in_flight_free_consistent.** The [in_flight_free] window is
      **consistent** with the free-port handshake: the initial state is
      quiescent ([in_flight_free init = false]); from a quiescent state,
      presenting a free request sets [in_flight_free] to [true]; and from an
      in-flight state, when the in-flight free is handled (an ack is given),
      [in_flight_free] returns to [false]. The clearing is keyed on the
      **response** (the in-flight request being handled), not on the port going
      idle: the held-request handshake holds the request on the port across the
      in-flight cycles, so the response appears while the request is still
      held. *)
  Parameter in_flight_free_consistent :
      in_flight_free init = false
      /\ forall (s : t) (ar : option nat) (fr : option (nat * nat)),
           (in_flight_free s = false -> fr <> None ->
             in_flight_free (step s ar fr) = true)
           /\ (in_flight_free s = true ->
              free_out s ar fr = true ->
                in_flight_free (step s ar fr) = false).

  (** **in_flight_free_held.** On a **held-request** step (the free request
      [t] held on the free port, the alloc port idle), the free in-flight
      window, **once opened**, stays open **until the ack is given**: if
      [in_flight_free s = true] and the ack is not yet observable at [s]
      ([free_out s None (Some t) = false]), then
      [in_flight_free (step s None (Some t)) = true]. This is the free-port
      companion to [in_flight_alloc_held]: together with
      [in_flight_free_consistent] (which covers the opening, 2nd conjunct, and
      the clearing, 3rd conjunct) the three laws fully characterize the
      free in-flight window on a held-request trajectory — it opens on the
      first request, stays open while the ack is not yet given, and clears on
      the step the ack is given. Needed by the composite [unit_progress]
      proof: the free in-flight window is opened at the first request step and
      must stay open through the handling cycle, so that the state one step
      after the handling cycle (the [Done] None-step into the next phase) is
      quiescent for the [well_configured] carry-through. *)
  Parameter in_flight_free_held :
    forall (s : t) (t : nat * nat),
      in_flight_free s = true ->
      free_out s None (Some t) = false ->
        in_flight_free (step s None (Some t)) = true.

  (** **idle_free_preserves_quiescence.** A step with the **free port idle**
      ([fr = None]) **preserves free-quiescence**: if [in_flight_free s =
      false] before the step, then [in_flight_free (step s ar None) = false]
      after it, for any alloc-port input [ar]. Intuitively: a well-behaved
      allocator does not set the free in-flight window when no free request is
      presented. This is the port-idle complement of [in_flight_free_consistent]
      (which covers the port-active case, [fr <> None]). Needed by the
      composite [unit_progress] proof: the free port is idle throughout the
      alloc phases, so [in_flight_free] must stay [false] across those steps
      for the [well_configured] carry-through. *)
  Parameter idle_free_preserves_quiescence :
    forall (s : t) (ar : option nat),
      in_flight_free s = false -> in_flight_free (step s ar None) = false.

  (** **idle_alloc_preserves_quiescence.** A step with the **alloc port idle**
      ([ar = None]) **preserves alloc-quiescence**: if [in_flight_alloc s =
      false] before the step, then [in_flight_alloc (step s None fr) = false]
      after it, for any free-port input [fr]. Intuitively: a well-behaved
      allocator does not set the alloc in-flight window when no alloc request
      is presented. This is the port-idle complement of
      [in_flight_alloc_consistent] (which covers the port-active case, [ar <>
      None]). Needed by the composite [unit_progress] proof: the alloc port is
      idle throughout the free phases, so [in_flight_alloc] must stay [false]
      across those steps for the [well_configured] carry-through. *)
  Parameter idle_alloc_preserves_quiescence :
    forall (s : t) (fr : option (nat * nat)),
      in_flight_alloc s = false -> in_flight_alloc (step s None fr) = false.

  (** **idle_preserves_alloc.** An **idle cycle** from a **quiescent** state
      **preserves the pure-core alloc result**: if no alloc or free request
      is in flight and both ports are idle, then [snd (alloc (step s None
      None) n) = snd (alloc s n)]. This is the allocator's analogue of the
      storage's [idle_preserves_stored] and is the form the Alloc-phase
      progress argument uses: it pins the alloc response via [corr_alloc] to
      the post-idle state, whose alloc result equals the snapshot's, so the
      OOM guard in [well_configured] (stated at the snapshot) transfers to
      the post-CheckReady state where the protocol response is pinned. *)
  Parameter idle_preserves_alloc : forall (s : t) (n : nat),
    in_flight_alloc s = false -> in_flight_free s = false ->
      snd (alloc (step s None None) n) = snd (alloc s n).

  (** **idle_preserves_alloc_state.** A **None-step** from a **quiescent**
      state **preserves the state** (stronger than [idle_preserves_alloc],
      which preserves only the alloc result). Intuitively: if no request is
      in flight on either port and both ports are idle, the allocator does
      nothing — the state is unchanged. This is the state-tracking form the
      composite [unit_progress] proof uses: the [CheckReady] phase performs a
      None-step on the allocator to check quiescence, and for the composite
      machine's allocator to track the pure core's allocator, this None-step
      must be the identity on a quiescent state. It implies
      [idle_preserves_alloc] (apply [snd (alloc _ n)] to both sides). *)
  Parameter idle_preserves_alloc_state : forall (s : t),
    in_flight_alloc s = false -> in_flight_free s = false ->
      step s None None = s.

  (** **alloc_result_quiescent.** The **pure-core result state** of an
      allocation is **quiescent**: after [alloc s n] completes, no request is
      in flight on either port ([in_flight_alloc] and [in_flight_free] are both
      [false] in [fst (alloc s n)]). This pins [corr_alloc]'s handling cycle to
      a **quiescent** cycle (one step after the response first becomes
      observable), which the composite endpoint proofs rely on to distinguish
      the handling cycle from the first-observable cycle. *)
  Parameter alloc_result_quiescent : forall (s : t) (n : nat),
    in_flight_alloc (fst (alloc s n)) = false /\
    in_flight_free (fst (alloc s n)) = false.

  (** **quiescent_no_response.** A **quiescent** allocator (no request in
      flight on either port) does not produce an alloc response to a newly
      presented request: [alloc_out s (Some n) None = None] at the quiescent
      state [s]. Intuitively, a response is only produced for a request that is
      already in flight, and a quiescent state has no request in flight — the
      request takes at least one cycle to be handled. This pins the first
      observable cycle of a held-request trajectory to be at least 1 (the
      response is not observable at the quiescent entry), which the composite
      endpoint proofs rely on. *)
  Parameter quiescent_no_response : forall (s : t) (n : nat),
    in_flight_alloc s = false -> in_flight_free s = false ->
      alloc_out s (Some n) None = None.

  (** **quiescent_no_free_response.** The free-port companion to
      [quiescent_no_response]: a **quiescent** allocator (no request in flight
      on either port) does not produce a free ack to a newly presented free
      request: [free_out s None (Some t) = false] at the quiescent state [s].
      Intuitively, an ack is only produced for a free request that is already
      in flight, and a quiescent state has no request in flight — the request
      takes at least one cycle to be handled. This rules out the
      **immediate-handling** case (a free acked on the very first request
      step), which the composite [unit_progress] carry-through relies on: the
      free in-flight window opens on the first request step and clears one
      step after the ack, so the [Done] None-step into the next phase is
      quiescent. *)
  Parameter quiescent_no_free_response : forall (s : t) (t : nat * nat),
    in_flight_alloc s = false -> in_flight_free s = false ->
      free_out s None (Some t) = false.

  (**************************************************************************)
  (** ** The joint-port laws (F) *)

  (** **progress_joint.** From any state [s] with **both** an allocation
      request [ar] and a free request [fr] presented (both ports active),
      **both** requests are **handled** within [cycle_bound s ar fr] cycles:
      there is an [n <= cycle_bound s ar fr] at which the alloc response is
      produced **and** the free is acked. (Derivable from [progress_alloc] +
      [progress_free]; stated explicitly for the joint contract.) *)
  Parameter progress_joint : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
    ar <> None -> fr <> None ->
      exists n, n <= cycle_bound s ar fr /\
        alloc_out (iter (fun s' => step s' ar fr) n s) ar fr <> None /\
        free_out (iter (fun s' => step s' ar fr) n s) ar fr = true.

  (** **corr_joint.** From any state [s] with **both** an allocation request
      [n] and a free request [(b, m)] presented (both ports active), there is
      a cycle [k] within [cycle_bound s (Some n) (Some (b, m))] at which
      **both** requests are handled, and at [k] the alloc response equals the
      pure core [alloc s n]'s result, the free is acked, and the machine's
      state equals the pure core's result of applying **both** operations in
      the pinned order **alloc-then-free** ([free (fst (alloc s n)) b m])
      (**propositional equality**). *)
  Parameter corr_joint : forall (s : t) (n : nat) (b m : nat),
    exists k, k <= cycle_bound s (Some n) (Some (b, m)) /\
      match alloc s n with
      | (s1, r_alloc) =>
          alloc_out (iter (fun s' => step s' (Some n) (Some (b, m))) k s) (Some n) (Some (b, m)) = Some r_alloc /\
          free_out (iter (fun s' => step s' (Some n) (Some (b, m))) k s) (Some n) (Some (b, m)) = true /\
          iter (fun s' => step s' (Some n) (Some (b, m))) k s = free s1 b m
      end.

  (** **stable_alloc.** On a **held-request** trajectory (the alloc request
      [ar] and the free request [fr] held on the ports across [n] then [m]
      cycles, [n <= m]), the alloc response, **once it appears**, is
      **stable** — the same value at every later cycle: if the response is
      [Some r] at cycle [n], it is [Some r] at cycle [m]. Combined with
      [corr_alloc] (which pins the response to the pure core [alloc s n]'s
      result at the **handling** cycle), this ensures the response is correct
      at **every** cycle where it appears, not just the handling cycle.
      Needed by the [ResponderSig] adapter's [correct] obligation. *)
  Parameter stable_alloc : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
    forall (n m : nat), n <= m ->
    match alloc_out (iter (fun s' => step s' ar fr) n s) ar fr with
    | Some r => alloc_out (iter (fun s' => step s' ar fr) m s) ar fr = Some r
    | None => True
    end.

  (** **alloc_state_stable_after_handling.** On a **held-request** trajectory
      (the alloc request [n] held on the alloc port, the free port idle, across
      [k] then [m] cycles, [S k <= m]), the allocator **state**, **once the
      response is produced**, is **stable** — the same state at every later
      cycle: if the response is [Some _] at cycle [k], the state at cycle [m]
      equals the state at cycle [S k], the **quiescent post-handling** state.
      The stabilization starts one step *after* [k], not at [k]: the in-flight
      window is still open at [k] (it stays open through the handling cycle,
      per [in_flight_alloc_held]) and clears on the step [k -> S k] (per the
      3rd conjunct of [in_flight_alloc_consistent]), so [s k] and [s (S k)]
      differ exactly in the in-flight flag and the state is stable from [S k]
      onward. This is the state-tracking companion to [stable_alloc] (which
      stabilizes the response). Combined with [corr_alloc] (which pins the
      state to [fst (alloc s n)] at the **handling** cycle), this ensures the
      state is correct at **every** cycle from the post-handling cycle
      onward. Needed by the composite [unit_progress] proof: the CtlAlloc
      entry state is at a **later** cycle than the post-handling cycle, and
      the proof needs the state at the entry to equal the pure-core result
      state [fst (alloc s n)]. *)
  Parameter alloc_state_stable_after_handling :
    forall (s : t) (n : nat),
    forall (k m : nat), S k <= m ->
    match alloc_out (iter (fun s' => step s' (Some n) None) k s) (Some n) None with
    | Some _ => iter (fun s' => step s' (Some n) None) m s =
                iter (fun s' => step s' (Some n) None) (S k) s
    | None => True
    end.

  (** **free_state_stable_after_handling.** The free-port analogue of
      [alloc_state_stable_after_handling]: on a **held-request** trajectory
      (the free request [(b, n)] held on the free port, the alloc port idle),
      the allocator **state**, once the free is acked, is stable — if the ack
      ([free_out = true]) is given at cycle [k], the state at every later
      cycle [m] with [S k <= m] equals the state at [S k], the quiescent
      post-handling state. Combined with [corr_free] (which pins the acked
      state to the pure-core [free s b n] at the handling cycle), this
      ensures [is_free] of a freed cell stays [true] from the post-handling
      cycle onward. Needed by the no-op exclusion: the fired agent's
      cell, freed in [CtlFree1]/[CtlFree2], must still be free at the
      [CtlIdle] endpoint to contradict [alloc_live] for the original net. *)
  Parameter free_state_stable_after_handling :
    forall (s : t) (b n : nat),
    forall (k m : nat), S k <= m ->
    match free_out (iter (fun s' => step s' None (Some (b, n))) k s) None (Some (b, n)) with
    | true => iter (fun s' => step s' None (Some (b, n))) m s =
              iter (fun s' => step s' None (Some (b, n))) (S k) s
    | false => True
    end.

  (** **stable_free.** On a **held-request** trajectory (the alloc request
      [ar] and the free request [fr] held on the ports across [n] then [m]
      cycles, [n <= m]), the free ack, **once it is given**, is **stable** —
      [true] at every later cycle: if the free is acked ([free_out = true])
      at cycle [n], it is acked at cycle [m]. (The [false] case is vacuous:
      an un-acked free may or may not be acked later.) Combined with
      [corr_free] (which pins the ack at the **handling** cycle), this ensures
      the ack is correct at **every** cycle where it is given, not just the
      handling cycle. Needed by the [ResponderSig] adapter's [correct]
      obligation. *)
  Parameter stable_free : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
    forall (n m : nat), n <= m ->
    match free_out (iter (fun s' => step s' ar fr) n s) ar fr with
    | true => free_out (iter (fun s' => step s' ar fr) m s) ar fr = true
    | false => True
    end.

  (** [region_full s] is [True] iff the region is **full** in the state [s] —
      there is **no free cell** in the region ([forall i, cfg.rc_lo <= i ->
      i < cfg.rc_hi -> is_free s i = false]). This is the OOM condition for a
      region-backed store: a save/alloc fails exactly when the region is full.
      It is the **single source of truth** for the "region is full" predicate,
      shared by the active-pairs storage's [save_oom_full] law and the
      reduction-result processor's [oom_only_on_save] law. It is a
      [Definition] (not a [Parameter]): it is a fixed derivation from the
      [is_free] window, so every implementation inherits it. *)
  Definition region_full (s : t) : Prop :=
    forall i, cfg.rc_lo <= i -> i < cfg.rc_hi -> is_free s i = false.

  (** **is_free_step_inflight.** One step from a held-request iterate
      changes [is_free] only inside the presented block(s): the alloc
      block is the pure-core [alloc s n] result block (no cell may change
      on [AOom]), and the free block is the presented [(b, m)] (consumers:
      the stay/advance lemmas and the packaging of the controller proof). *)
  Parameter is_free_step_inflight :
    forall (s : t) (ar : option nat) (fr : option (nat * nat)) (k : nat) (i : nat),
      (match ar with
       | Some n => match alloc s n with
                   | (_, AOk b) => ~ (b <= i /\ i < b + n)
                   | _ => True
                   end
       | None => True
       end) ->
      (match fr with
       | Some (b, m) => ~ (b <= i /\ i < b + m)
       | None => True
       end) ->
      is_free (step (iter (fun s' => step s' ar fr) k s) ar fr) i =
      is_free (iter (fun s' => step s' ar fr) k s) i.

End AllocatorSig.
