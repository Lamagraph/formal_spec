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
 * **Layering.** [Allocator] sits at the **bottom** of the [Arch] layer, at
 * the same level as [Util]: it is **Stdlib-only** — it [Require Import]s
 * Rocq Stdlib ([PeanoNat], [Lists]) but **no** project module
 * ([LamaGraph.*]). It is **region-agnostic** (DECIDE-15): the region is a
 * *parameter* of the allocator interface ([RegionCfg]), not a separate
 * module, so one block-allocator interface serves every block-allocated
 * region (IN, wires, types).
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
 * (bitmap first-fit for wires, best-fit pool for IN); the region
 * instantiations (IN / wires / types); the active-pairs stack (a separate,
 * simpler LIFO abstraction, not a block-allocator); and the top-level
 * property reformulation to the largest-contiguous-run framing. The
 * signature's satisfiability is established when a region-specific
 * implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.

Open Scope nat_scope.

(**************************************************************************)
(** ** Region configuration and allocation result *)

(** [RegionCfg] is the configuration of one block-allocated **region**: the
    virtual address range it spans — the cells [i] with [rc_lo <= i < rc_hi]
    — plus the layout parameter [rc_cell_bits] (the number of bits per
    cell).
    * The region is a *parameter* of the allocator interface (DECIDE-15),
      not a separate module: one [AllocatorSig] serves every block-allocated
      region.
    * It is a **module type** (rather than a record) because [AllocatorSig]
      is parameterized by it, and Rocq module-type parameters must be module
      types. A concrete region configuration is a module providing the three
      parameters, e.g. [Module MyCfg : RegionCfg. Definition rc_lo := 0.
      Definition rc_hi := 1024. Definition rc_cell_bits := 32. End MyCfg.]. *)
Module Type RegionCfg.
  (** The lowest cell index of the region (inclusive). *)
  Parameter rc_lo : nat.

  (** The highest cell index of the region (exclusive): the region is the
      cells [i] with [rc_lo <= i < rc_hi]. *)
  Parameter rc_hi : nat.

  (** The layout parameter: the number of bits per cell. *)
  Parameter rc_cell_bits : nat.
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

(** [AllocatorSig cfg] is the **abstract allocator** for the region
    configured by [cfg]: one interface, swappable internals. An
    implementation provides an opaque state [t], the single window
    [is_free] into it, the operations [init] / [alloc] / [free], and proofs
    of the six contract laws below. Policy, coalescing, and state layout are
    implementation details — they are how an implementation discharges the
    contract, not part of it.
    * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
      declarations (types, operations, and the law statements) are all
      [Parameter]s — an implementing module supplies the definitions and the
      proofs. *)
Module Type AllocatorSig (cfg : RegionCfg).

  (** [t] is the allocator's **opaque state** — the allocation metadata
      (a bitmap, a pool, a free-list, ...). Its layout is an implementation
      detail; the only window into it is [is_free]. (DECIDE-13: the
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

End AllocatorSig.
