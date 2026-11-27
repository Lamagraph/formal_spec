(**
 * Bram — the dual-port BRAM: the core memory abstraction.
 *
 * This is the **first RTL-like (concrete) module** of the specification. It
 * models a dual-port BRAM (block RAM) — the storage element of the
 * co-processor — as a cycle-accurate and cycle-precise model: every definition
 * below is indexed by a cycle counter, and the cycle-accuracy and
 * cycle-precision of the model are *proved* in the later subtasks that build
 * on it, not assumed.
 *
 * This module sits in the [Arch] layer of the {@ docs/design.md} layout: it
 * depends on the top-level [LamaGraph] theory and Stdlib, and **never on
 * [INet]** (the dependency direction is acyclic and points downward). It is
 * the first concrete building block for the [Arch/Memory.v] (net/agent
 * storage) reserved in {@ docs/design.md}.
 *
 * **Design decisions** (recorded here because the rendered code is the
 * specification):
 * * **(a) Memory representation.** Memory contents are a *total* function
 *   [nat -> D] (see [mem]), conceptually an array of [depth] cells. The
 *   meaningful address range is [0..depth-1]; totality (rather than a partial
 *   function or a bounded array) keeps the proofs simple — out-of-range
 *   addresses simply denote some cell, and the theorems only ever reason about
 *   in-range addresses.
 * * **(b) 1-cycle read latency, read-during-write = read-old.** A read issued
 *   at cycle [k] returns the memory value at the *start* of cycle [k] — i.e.
 *   the value *before* cycle [k]'s write is applied (see [read_data]). The
 *   read data is therefore valid one cycle later, at [k+1].
 * * **(c) Separate read and write addresses per port.** Each port carries its
 *   own read address [po_raddr] and write address [po_waddr] (see [PortOp]);
 *   a port may read one cell and write another in the same cycle.
 * * **(d) Priority rule for multiple writes.** When several writes are applied
 *   in one step, they are folded in list order and **later entries override
 *   earlier ones** (see [apply_ops]). This is the conflict-resolution rule for
 *   the dual-port case (a same-cycle same-address conflict is otherwise
 *   undefined in hardware, so the theorems exclude it via a no-conflict
 *   precondition).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.

(* [Stdlib.Lists.List] transitively opens [nat_scope] (via [PeanoNat]). We
   reopen [nat_scope] explicitly so that the scope handling is self-documenting
   and consistent with the INet modules: the infix [+] denotes [Nat.add]
   throughout this module. *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Memory contents *)

(** [mem D] is the contents of a memory of word type [D]: a total function
    from an address ([nat]) to a word ([D]). Conceptually this is an array of
    [depth] cells, where [depth : nat] is the size of the memory and the
    meaningful address range is [0..depth-1]. The representation is a *total*
    function rather than a bounded array: out-of-range addresses simply denote
    some cell, and the theorems only ever reason about in-range addresses.
    Totality keeps the proofs simple (no partiality or bounds bookkeeping in
    the core abstraction). *)
Definition mem (D : Type) : Type := nat -> D.

(** [mem_update D m a v] is the memory obtained from [m] by storing the word
    [v] at address [a]: the cell at [a] now holds [v], and every other cell is
    unchanged. This is the single-cell write primitive that [step_mem] and
    [apply_ops] build on. *)
Definition mem_update (D : Type) (m : mem D) (a : nat) (v : D) : mem D :=
  fun a' => if Nat.eqb a' a then v else m a'.

(**************************************************************************)
(** ** Port operations *)

(** [PortOp D] is one port's inputs for one cycle of a BRAM of word type [D]:
    * [po_raddr] — the read address (the cell to read this cycle);
    * [po_we] — the write enable ([true] performs the write, [false] does not);
    * [po_waddr] — the write address (the cell to write, when enabled);
    * [po_wdata] — the write data (the word to store, when enabled).

    The read and write addresses are **separate** (design decision (c)): a
    port may read one cell and write another in the same cycle. *)
Record PortOp (D : Type) := mkPortOp {
  po_raddr : nat;
  po_we    : bool;
  po_waddr : nat;
  po_wdata : D
}.

(* [D] is recoverable from a [PortOp] (through [po_wdata]), so make it implicit
   in the projections and the constructor: [po_raddr op], [po_we op],
   [po_waddr op], [po_wdata op], and [mkPortOp raddr we waddr wdata] read
   naturally. *)
Arguments po_raddr {D} _.
Arguments po_we {D} _.
Arguments po_waddr {D} _.
Arguments po_wdata {D} _.
Arguments mkPortOp {D} _ _ _ _.

(**************************************************************************)
(** ** Stepping and folding *)

(** [step_mem D m op] is the memory obtained from [m] after applying one
    port's operation [op] for one cycle: if [op]'s write is enabled
    ([po_we op = true]), the word [po_wdata op] is stored at [po_waddr op];
    otherwise the memory is unchanged (a disabled write is a no-op). This is
    the single-cycle state transition for one port. *)
Definition step_mem (D : Type) (m : mem D) (op : PortOp D) : mem D :=
  if po_we op then mem_update D m (po_waddr op) (po_wdata op) else m.

(** [apply_ops D m ops] folds a list of port operations [ops] over the memory
    [m], applying each in turn (left to right). **Later entries override
    earlier ones**: when two operations in the list write to the same address,
    the one appearing later in the list determines the final contents of that
    cell. This is the **priority rule** (design decision (d)) used to resolve
    conflicts when several writes are applied in one step. *)
Fixpoint apply_ops (D : Type) (m : mem D) (ops : list (PortOp D)) : mem D :=
  match ops with
  | nil => m
  | op :: rest => apply_ops D (step_mem D m op) rest
  end.

(**************************************************************************)
(** ** Time-indexed evolution and reads *)

(** [mem_at D m0 ops k] is the contents of the memory at the **start of cycle
    [k]**, starting from the initial contents [m0] and driven by the operation
    stream [ops] (a function from a cycle to that cycle's port operation). It
    is defined by stepping [k] times: [mem_at D m0 ops 0 = m0], and
    [mem_at D m0 ops (S k') = step_mem D (mem_at D m0 ops k') (ops k')] — the
    contents at the start of cycle [k'+1] are the contents at the start of
    cycle [k'] after applying cycle [k']'s operation. *)
Fixpoint mem_at (D : Type) (m0 : mem D) (ops : nat -> PortOp D) (k : nat) : mem D :=
  match k with
  | 0 => m0
  | S k' => step_mem D (mem_at D m0 ops k') (ops k')
  end.

(** [read_data D m0 ops k] is the **read data valid at cycle [k]**, driven by
    the operation stream [ops] from initial contents [m0].

    **1-cycle latency (design decision (b)):** the read data valid at cycle
    [k+1] is the memory value at the *read cycle* [k] — specifically, the
    contents of the cell addressed by [po_raddr (ops k)] at the **start** of
    cycle [k], i.e. *before* cycle [k]'s write is applied. This is the
    **read-during-write = read-old** behaviour: a read issued in the same cycle
    as a write to the same address returns the old value, not the newly written
    one. Formally, [read_data D m0 ops 0 = m0 0] and
    [read_data D m0 ops (S k') = mem_at D m0 ops k' (po_raddr (ops k'))]. *)
Definition read_data (D : Type) (m0 : mem D) (ops : nat -> PortOp D) (k : nat) : D :=
  match k with
  | 0 => m0 0
  | S k' => mem_at D m0 ops k' (po_raddr (ops k'))
  end.
