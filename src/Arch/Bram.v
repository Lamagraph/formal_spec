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
Require Import Stdlib.micromega.Lia.

(* [Stdlib.Lists.List] transitively opens [nat_scope] (via [PeanoNat]), and
   [Stdlib.micromega.Lia] opens [Z_scope]. We reopen [nat_scope] explicitly,
   *after* the imports, so that the scope handling is self-documenting and
   consistent with the INet modules: the infix [+] denotes [Nat.add] throughout
   this module (later-opened scopes win, so the final [Open Scope nat_scope]
   keeps [+] as natural-number addition despite [Z_scope] being open). The
   [lia] tactic is used for the small linear-arithmetic obligations in the
   storage proofs below. *)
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

(**************************************************************************)
(** ** The single-port storage property *)

(** This section proves that the BRAM is a *storage*: a value written to an
    address is observable by a later read of that address, provided the cell is
    not overwritten in between. The result is stated for a single port (one
    operation stream [ops]); the dual-port and clock-domain results in the
    later subtasks lift it.

    The proof is built from three lemmas, in increasing strength:
    * [step_mem_no_write_N] — one step that does not write [N] leaves [N]
      unchanged;
    * [write_effect] — a write of [v] to [N] at cycle [K] sets [N] to [v] at
      cycle [K+1];
    * [no_write_stability] — if no write to [N] occurs in the cycles
      [a..b-1], the contents of [N] are unchanged from cycle [a] to cycle [b].

    [storage_single_port] then composes [write_effect] (the write lands at
    [K+1]) with [no_write_stability] (the value persists from [K+1] to [K'])
    and the 1-cycle-latency unfolding of [read_data] (the read at [K'+1] sees
    the memory at the start of [K']). *)

(** A step that does not write to [N] leaves the contents of [N] unchanged.

    Contract: if the operation [op] either has its write disabled
    ([po_we op = false]) or writes to a different address ([po_waddr op <> N]),
    then applying [op] to the memory [m] does not change the word at [N]:
    [step_mem D m op N = m N]. This is the single-step building block for
    [no_write_stability]. *)
Lemma step_mem_no_write_N (D : Type) (m : mem D) (op : PortOp D) (N : nat) :
  ~(po_we op = true /\ po_waddr op = N) -> step_mem D m op N = m N.
Proof.
  intro H.
  unfold step_mem.
  destruct (po_we op) eqn:Hwe.
  - (* Write enabled ([Hwe : po_we op = true]): [H] rules out
       [po_waddr op = N], so the update does not touch [N]. *)
    (* Derive [N <> po_waddr op] before [simpl] rewrites [H]. *)
    assert (Hne : N <> po_waddr op).
    { intros Heq.
      apply H.
      split.
      + eauto.
      + symmetry.
        assumption. }
    simpl.
    unfold mem_update.
    simpl.
    destruct (Nat.eqb N (po_waddr op)) eqn:Hb.
    + (* [Nat.eqb N (po_waddr op) = true] contradicts [Hne]. *)
      exfalso.
      apply Hne.
      apply Nat.eqb_eq in Hb.
      assumption.
    + (* [Nat.eqb N (po_waddr op) = false]: the update is a no-op at [N]. *)
      reflexivity.
  - (* Write disabled ([Hwe : po_we op = false]): the step is a no-op. *)
    simpl.
    reflexivity.
Qed.

(** A write of [v] to [N] at cycle [K] sets the contents at [N] to [v] at
    cycle [K+1].

    Contract: if cycle [K]'s operation writes [v] to [N]
    ([po_we (ops K) = true], [po_waddr (ops K) = N], [po_wdata (ops K) = v]),
    then the memory at the start of the *next* cycle [K+1] holds [v] at [N]:
    [mem_at D m0 ops (K + 1) N = v]. This is the "write lands" half of the
    storage property; it holds regardless of what the other cycles do, because
    [K+1] is the first cycle after the write. *)
Lemma write_effect (D : Type) (m0 : mem D) (ops : nat -> PortOp D) (K N : nat) (v : D) :
  po_we (ops K) = true -> po_waddr (ops K) = N -> po_wdata (ops K) = v ->
  mem_at D m0 ops (K + 1) N = v.
Proof.
  intros Hwe Hwa Hwd.
  (* [K + 1] is [S K]; unfold [mem_at] at the successor. *)
  rewrite Nat.add_comm.
  simpl.
  unfold step_mem.
  rewrite Hwe, Hwa, Hwd.
  unfold mem_update.
  simpl.
  (* [Nat.eqb N N] does not reduce when [N] is a variable (the fixpoint cannot
     recurse on it), so establish [Nat.eqb N N = true] by [Nat.eqb_eq] and
     rewrite: the update then yields [v]. *)
  assert (Heq : Nat.eqb N N = true) by now (apply (proj2 (Nat.eqb_eq N N)); reflexivity).
  rewrite Heq.
  simpl.
  reflexivity.
Qed.

(** If no write to [N] occurs in the cycles [a..b-1], the contents of [N] are
    unchanged from cycle [a] to cycle [b].

    Contract: given [a <= b] and that no operation in the cycles [a], [a+1],
    …, [b-1] writes to [N], the word at [N] at the start of cycle [b] equals
    the word at [N] at the start of cycle [a]:
    [mem_at D m0 ops b N = mem_at D m0 ops a N]. This is the "value persists"
    half of the storage property. It is proved by induction on [b] (with [a]
    fixed), stepping with [step_mem_no_write_N] at each cycle. *)
Lemma no_write_stability (D : Type) (m0 : mem D) (ops : nat -> PortOp D) (a b : nat) (N : nat) :
  a <= b -> (forall k, a <= k -> k < b -> ~(po_we (ops k) = true /\ po_waddr (ops k) = N)) ->
  mem_at D m0 ops b N = mem_at D m0 ops a N.
Proof.
  intros Hab Hnw.
  revert Hab Hnw.
  induction b as [|b' IHb].
  { (* [b = 0]: from [a <= 0] we get [a = 0], so both sides are [m0 N]. *)
    intros Hab Hnw.
    destruct a as [|a'].
    { reflexivity. }
    { (* [a = S a'] with [S a' <= 0] is impossible. *)
      exfalso.
      inversion Hab. }
  }
  { (* [b = S b']: step from [b'] to [S b'] using the no-write-at-[b'] fact. *)
    intros Hab Hnw.
    destruct a as [|a'].
    { (* [a = 0]: show [mem_at (S b') N = mem_at 0 N]. *)
      (* No write at [b'] (since [0 <= b' < S b']). *)
      assert (Hnb : ~(po_we (ops b') = true /\ po_waddr (ops b') = N)) by (apply (Hnw b'); lia).
      (* Reduce only the LHS [mem_at (S b') N] to its step form. *)
      change (step_mem D (mem_at D m0 ops b') (ops b') N = mem_at D m0 ops 0 N).
      rewrite (step_mem_no_write_N _ _ _ _ Hnb).
      (* Now [mem_at b' N = mem_at 0 N], by the induction hypothesis. *)
      apply IHb.
      { lia. }
      { intros k Hk0 Hkb.
        apply (Hnw k).
        { assumption. }
        { lia. } }
    }
    { (* [a = S a']: show [mem_at (S b') N = mem_at (S a') N]. *)
      (* From [S a' <= S b'] we get [a' <= b']. *)
      assert (Ha'b' : a' <= b') by lia.
      destruct (Nat.eqb b' a') eqn:Hb.
      { (* [Hb : Nat.eqb b' a' = true], so [b' = a']: then
           [a = S a' = S b' = b], so the goal is trivial. *)
        apply Nat.eqb_eq in Hb.
        subst b'.
        reflexivity. }
      { (* [Hb : Nat.eqb b' a' = false], so [b' <> a']; with [a' <= b']
           this gives [S a' <= b']. *)
        assert (Hne : b' <> a').
        { intros Heq.
          assert (Ht : Nat.eqb b' a' = true) by (apply (proj2 (Nat.eqb_eq b' a')); assumption).
          rewrite Ht in Hb.
          discriminate Hb. }
        assert (Hsab' : S a' <= b') by lia.
        (* No write at [b'] (since [S a' <= b' < S b']). *)
        assert (Hnb : ~(po_we (ops b') = true /\ po_waddr (ops b') = N)).
        { apply (Hnw b').
          { assumption. }
          { lia. } }
        (* Reduce only the LHS [mem_at (S b') N] to its step form. *)
        change (step_mem D (mem_at D m0 ops b') (ops b') N = mem_at D m0 ops (S a') N).
        rewrite (step_mem_no_write_N _ _ _ _ Hnb).
        (* Now [mem_at b' N = mem_at (S a') N], by the induction hypothesis. *)
        apply IHb.
        { assumption. }
        { intros k Hka Hkb.
          apply (Hnw k).
          { assumption. }
          { lia. } } }
      }
  }
Qed.

(** The single-port storage property.

    Contract: a value written to [N] at cycle [K] is returned by a read of [N]
    at any later cycle [K'], provided no write to [N] occurs in between.
    Formally, if [K < K'], cycle [K] writes [v] to [N]
    ([po_we (ops K) = true], [po_waddr (ops K) = N], [po_wdata (ops K) = v]),
    the read at cycle [K'] addresses [N] ([po_raddr (ops K') = N]), and no
    operation in the cycles [K+1..K'-1] writes to [N], then the read data valid
    at cycle [K'+1] is [v]: [read_data D m0 ops (K' + 1) = v].

    This is the core "storage" guarantee of the BRAM: *"a value written in
    cycle [K] to address [N] can be read any time after [K] while not
    overwritten."* The read at [K'+1] observes the memory at the start of
    [K'] (1-cycle latency); the value written at [K] is present at [K+1]
    ([write_effect]) and persists unchanged from [K+1] to [K']
    ([no_write_stability]). *)
Theorem storage_single_port (D : Type) (m0 : mem D) (ops : nat -> PortOp D) (K K' : nat) (N : nat) (v : D) :
  K < K' -> po_we (ops K) = true -> po_waddr (ops K) = N -> po_wdata (ops K) = v ->
  po_raddr (ops K') = N -> (forall k, K < k -> k < K' -> ~(po_we (ops k) = true /\ po_waddr (ops k) = N)) ->
  read_data D m0 ops (K' + 1) = v.
Proof.
  intros HKK' Hwe Hwa Hwd Hraddr Hnw.
  (* [read_data ... (K' + 1)] = [read_data ... (S K')] =
     [mem_at ... K' (po_raddr (ops K'))] = [mem_at ... K' N]. *)
  rewrite Nat.add_comm.
  simpl.
  rewrite Hraddr.
  (* [mem_at ... K' N = mem_at ... (K + 1) N] by [no_write_stability] with
     [a = K + 1], [b = K']. *)
  assert (HK1K' : K + 1 <= K') by lia.
  (* Re-range the no-write hypothesis from [K < k < K'] to [K + 1 <= k < K']. *)
  assert (Hnw' : forall k, K + 1 <= k -> k < K' -> ~(po_we (ops k) = true /\ po_waddr (ops k) = N)).
  { intros k Hk HkK'.
    apply Hnw.
    - lia.
    - assumption. }
  rewrite (no_write_stability D m0 ops (K + 1) K' N HK1K' Hnw').
  (* [mem_at ... (K + 1) N = v] by [write_effect]. *)
  rewrite (write_effect D m0 ops K N v Hwe Hwa Hwd).
  reflexivity.
Qed.

(**************************************************************************)
(** ** Dual-port configurations *)

(** This section lifts the single-port storage property to the **dual-port**
    BRAM: two operation streams [opsA] and [opsB] drive two ports that share
    one memory. The core result is [storage_dual_port] — **cross-port
    visibility**: a value written by port A is observed by a later read on port
    B, provided the cell is not overwritten in between and there is no
    same-cycle same-address conflict at the write.

    **Conflict resolution (design decision (d), dual-port case).** In one
    cycle, port A's write is applied first, then port B's ([dual_step]); on a
    same-address conflict **port B wins** (its write is applied last and
    overrides A's). A same-cycle same-address conflict is *undefined* in
    hardware, so the theorems exclude it via a no-conflict precondition rather
    than relying on the priority rule to resolve it.

    **Configurations.** Two standard dual-port configurations are named:
    * **TDP (true dual-port)** — both ports read and write; this is exactly the
      general [storage_dual_port] ([storage_tdp]).
    * **SDP (simple dual-port)** — port B is read-only; the B-write hypotheses
      drop out and the storage property still holds ([storage_sdp]). *)

(** [dual_step D m opA opB] is the memory obtained from [m] after applying one
    cycle of **both** ports: port A's operation [opA] is applied first, then
    port B's operation [opB]. On a same-address conflict (both ports write the
    same cell in the same cycle), **port B wins** (its write is applied last
    and overrides A's). This is the dual-port conflict-resolution rule (design
    decision (d)); a same-cycle same-address conflict is otherwise undefined in
    hardware, so the theorems exclude it via a no-conflict precondition. *)
Definition dual_step (D : Type) (m : mem D) (opA opB : PortOp D) : mem D :=
  step_mem D (step_mem D m opA) opB.

(** [dual_mem_at D m0 opsA opsB k] is the contents of the shared memory at the
    **start of cycle [k]**, starting from [m0] and driven by the two port
    operation streams [opsA] and [opsB]. It is defined by stepping [k] times
    with [dual_step]: [dual_mem_at D m0 opsA opsB 0 = m0], and
    [dual_mem_at D m0 opsA opsB (S k') = dual_step D (dual_mem_at D m0 opsA opsB k')
    (opsA k') (opsB k')]. *)
Fixpoint dual_mem_at (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (k : nat) : mem D :=
  match k with
  | 0 => m0
  | S k' => dual_step D (dual_mem_at D m0 opsA opsB k') (opsA k') (opsB k')
  end.

(** [dual_read_A D m0 opsA opsB k] is the **read data valid at cycle [k]** for
    **port A**, driven by the two operation streams from initial contents [m0].
    1-cycle latency (design decision (b)): the read data valid at cycle [k+1]
    is the memory value at the *read cycle* [k] — the contents of the cell
    addressed by [po_raddr (opsA k)] at the **start** of cycle [k], i.e.
    *before* cycle [k]'s writes are applied. Formally,
    [dual_read_A D m0 opsA opsB 0 = m0 0] and
    [dual_read_A D m0 opsA opsB (S k') = dual_mem_at D m0 opsA opsB k' (po_raddr (opsA k'))]. *)
Definition dual_read_A (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (k : nat) : D :=
  match k with
  | 0 => m0 0
  | S k' => dual_mem_at D m0 opsA opsB k' (po_raddr (opsA k'))
  end.

(** [dual_read_B D m0 opsA opsB k] is the **read data valid at cycle [k]** for
    **port B**, driven by the two operation streams from initial contents [m0].
    1-cycle latency (design decision (b)): the read data valid at cycle [k+1]
    is the memory value at the *read cycle* [k] — the contents of the cell
    addressed by [po_raddr (opsB k)] at the **start** of cycle [k], i.e.
    *before* cycle [k]'s writes are applied. Formally,
    [dual_read_B D m0 opsA opsB 0 = m0 0] and
    [dual_read_B D m0 opsA opsB (S k') = dual_mem_at D m0 opsA opsB k' (po_raddr (opsB k'))]. *)
Definition dual_read_B (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (k : nat) : D :=
  match k with
  | 0 => m0 0
  | S k' => dual_mem_at D m0 opsA opsB k' (po_raddr (opsB k'))
  end.

(** A dual-port step in which **neither** port writes to [N] leaves the
    contents of [N] unchanged.

    Contract: if port A's operation [opA] does not write [N]
    ([~(po_we opA = true /\ po_waddr opA = N)]) and port B's operation [opB]
    does not write [N] ([~(po_we opB = true /\ po_waddr opB = N)]), then
    applying both operations to the memory [m] does not change the word at
    [N]: [dual_step D m opA opB N = m N]. This is the dual-port single-step
    building block for [dual_no_write_stability]. *)
Lemma dual_step_no_write_N (D : Type) (m : mem D) (opA opB : PortOp D) (N : nat) :
  ~(po_we opA = true /\ po_waddr opA = N) ->
  ~(po_we opB = true /\ po_waddr opB = N) ->
  dual_step D m opA opB N = m N.
Proof.
  intros HA HB.
  unfold dual_step.
  rewrite (step_mem_no_write_N D _ opB N HB).
  rewrite (step_mem_no_write_N D _ opA N HA).
  reflexivity.
Qed.

(** A write of [v] to [N] by **port A** at cycle [K] sets the contents at [N]
    to [v] at cycle [K+1], provided port B does not also write [N] at [K].

    Contract: if cycle [K]'s port-A operation writes [v] to [N]
    ([po_we (opsA K) = true], [po_waddr (opsA K) = N], [po_wdata (opsA K) = v])
    and port B does not write [N] at [K]
    ([~(po_we (opsB K) = true /\ po_waddr (opsB K) = N)]), then the shared
    memory at the start of the *next* cycle [K+1] holds [v] at [N]:
    [dual_mem_at D m0 opsA opsB (K + 1) N = v]. This is the dual-port
    "write lands" half of the storage property; the no-conflict premise ensures
    that port B's step (applied after A's, with B winning on conflict) does not
    overwrite [N]. *)
Lemma dual_write_effect (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (K N : nat) (v : D) :
  po_we (opsA K) = true -> po_waddr (opsA K) = N -> po_wdata (opsA K) = v ->
  ~(po_we (opsB K) = true /\ po_waddr (opsB K) = N) ->
  dual_mem_at D m0 opsA opsB (K + 1) N = v.
Proof.
  intros Hwe Hwa Hwd Hnc.
  rewrite Nat.add_comm.
  simpl.
  unfold dual_step.
  (* Port A's write: [step_mem D m0' (opsA K)] = [mem_update D m0' N v] where
     [m0' = dual_mem_at D m0 opsA opsB K]. *)
  assert (Hav : step_mem D (dual_mem_at D m0 opsA opsB K) (opsA K) = mem_update D (dual_mem_at D m0 opsA opsB K) N v).
  { unfold step_mem.
    rewrite Hwe, Hwa, Hwd.
    reflexivity. }
  rewrite Hav.
  (* Port B's step does not touch [N] (no-conflict premise). *)
  rewrite (step_mem_no_write_N D _ (opsB K) N Hnc).
  (* [(mem_update D m0' N v) N = v]. *)
  unfold mem_update.
  simpl.
  assert (Heq : Nat.eqb N N = true) by now (apply (proj2 (Nat.eqb_eq N N)); reflexivity).
  rewrite Heq.
  simpl.
  reflexivity.
Qed.

(** If **neither** port writes to [N] in the cycles [a..b-1], the contents of
    [N] are unchanged from cycle [a] to cycle [b].

    Contract: given [a <= b] and that no operation of either port in the cycles
    [a], [a+1], …, [b-1] writes to [N], the word at [N] at the start of cycle
    [b] equals the word at [N] at the start of cycle [a]:
    [dual_mem_at D m0 opsA opsB b N = dual_mem_at D m0 opsA opsB a N]. This is
    the dual-port "value persists" half of the storage property, proved by
    induction on [b] (with [a] fixed), stepping with [dual_step_no_write_N] at
    each cycle. *)
Lemma dual_no_write_stability (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (a b : nat) (N : nat) :
  a <= b ->
  (forall k, a <= k -> k < b -> ~(po_we (opsA k) = true /\ po_waddr (opsA k) = N) /\ ~(po_we (opsB k) = true /\ po_waddr (opsB k) = N)) ->
  dual_mem_at D m0 opsA opsB b N = dual_mem_at D m0 opsA opsB a N.
Proof.
  intros Hab Hnw.
  revert Hab Hnw.
  induction b as [|b' IHb].
  { (* [b = 0]: from [a <= 0] we get [a = 0], so both sides are [m0 N]. *)
    intros Hab Hnw.
    destruct a as [|a'].
    { reflexivity. }
    { (* [a = S a'] with [S a' <= 0] is impossible. *)
      exfalso.
      inversion Hab. }
  }
  { (* [b = S b']: step from [b'] to [S b'] using the no-write-at-[b'] fact. *)
    intros Hab Hnw.
    destruct a as [|a'].
    { (* [a = 0]: show [dual_mem_at (S b') N = dual_mem_at 0 N]. *)
      (* Neither port writes [N] at [b'] (since [0 <= b' < S b']). *)
      assert (Hnb : ~(po_we (opsA b') = true /\ po_waddr (opsA b') = N) /\ ~(po_we (opsB b') = true /\ po_waddr (opsB b') = N)) by (apply (Hnw b'); lia).
      (* Reduce only the LHS [dual_mem_at (S b') N] to its step form. *)
      change (dual_step D (dual_mem_at D m0 opsA opsB b') (opsA b') (opsB b') N = dual_mem_at D m0 opsA opsB 0 N).
      rewrite (dual_step_no_write_N D _ _ _ _ (proj1 Hnb) (proj2 Hnb)).
      (* Now [dual_mem_at b' N = dual_mem_at 0 N], by the induction hypothesis. *)
      apply IHb.
      { lia. }
      { intros k Hk0 Hkb.
        apply (Hnw k).
        { assumption. }
        { lia. } }
    }
    { (* [a = S a']: show [dual_mem_at (S b') N = dual_mem_at (S a') N]. *)
      (* From [S a' <= S b'] we get [a' <= b']. *)
      assert (Ha'b' : a' <= b') by lia.
      destruct (Nat.eqb b' a') eqn:Hb.
      { (* [Hb : Nat.eqb b' a' = true], so [b' = a']: then
           [a = S a' = S b' = b], so the goal is trivial. *)
        apply Nat.eqb_eq in Hb.
        subst b'.
        reflexivity. }
      { (* [Hb : Nat.eqb b' a' = false], so [b' <> a']; with [a' <= b']
           this gives [S a' <= b']. *)
        assert (Hne : b' <> a').
        { intros Heq.
          assert (Ht : Nat.eqb b' a' = true) by (apply (proj2 (Nat.eqb_eq b' a')); assumption).
          rewrite Ht in Hb.
          discriminate Hb. }
        assert (Hsab' : S a' <= b') by lia.
        (* Neither port writes [N] at [b'] (since [S a' <= b' < S b']). *)
        assert (Hnb : ~(po_we (opsA b') = true /\ po_waddr (opsA b') = N) /\ ~(po_we (opsB b') = true /\ po_waddr (opsB b') = N)).
        { apply (Hnw b').
          { assumption. }
          { lia. } }
        (* Reduce only the LHS [dual_mem_at (S b') N] to its step form. *)
        change (dual_step D (dual_mem_at D m0 opsA opsB b') (opsA b') (opsB b') N = dual_mem_at D m0 opsA opsB (S a') N).
        rewrite (dual_step_no_write_N D _ _ _ _ (proj1 Hnb) (proj2 Hnb)).
        (* Now [dual_mem_at b' N = dual_mem_at (S a') N], by the induction hypothesis. *)
        apply IHb.
        { assumption. }
        { intros k Hka Hkb.
          apply (Hnw k).
          { assumption. }
          { lia. } } }
      }
  }
Qed.

(** The **dual-port storage property** (cross-port visibility).

    Contract: a value written to [N] by **port A** at cycle [K] is returned by
    a read of [N] on **port B** at any later cycle [K'], provided no port
    overwrites [N] in between and there is no same-cycle same-address conflict
    at [K]. Formally, if [K < K'], cycle [K]'s port-A operation writes [v] to
    [N] ([po_we (opsA K) = true], [po_waddr (opsA K) = N],
    [po_wdata (opsA K) = v]), the read at cycle [K'] on port B addresses [N]
    ([po_raddr (opsB K') = N]), no operation of either port in the cycles
    [K+1..K'-1] writes to [N], and port B does not also write [N] at [K]
    (no same-cycle conflict), then the read data valid at cycle [K'+1] on port
    B is [v]: [dual_read_B D m0 opsA opsB (K' + 1) = v].

    This is the cross-port "storage" guarantee of the dual-port BRAM: *"a
    value written by one port in cycle [K] to address [N] can be read by the
    other port any time after [K] while not overwritten."* The read at [K'+1]
    observes the memory at the start of [K'] (1-cycle latency); the value
    written at [K] is present at [K+1] ([dual_write_effect]) and persists
    unchanged from [K+1] to [K'] ([dual_no_write_stability]). *)
Theorem storage_dual_port (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (K K' : nat) (N : nat) (v : D) :
  K < K' -> po_we (opsA K) = true -> po_waddr (opsA K) = N -> po_wdata (opsA K) = v ->
  po_raddr (opsB K') = N ->
  (forall k, K < k -> k < K' -> ~(po_we (opsA k) = true /\ po_waddr (opsA k) = N) /\ ~(po_we (opsB k) = true /\ po_waddr (opsB k) = N)) ->
  ~(po_we (opsB K) = true /\ po_waddr (opsB K) = N) ->
  dual_read_B D m0 opsA opsB (K' + 1) = v.
Proof.
  intros HKK' Hwe Hwa Hwd Hraddr Hnw Hnc.
  (* [dual_read_B ... (K' + 1)] = [dual_read_B ... (S K')] =
     [dual_mem_at ... K' (po_raddr (opsB K'))] = [dual_mem_at ... K' N]. *)
  rewrite Nat.add_comm.
  simpl.
  rewrite Hraddr.
  (* [dual_mem_at ... K' N = dual_mem_at ... (K + 1) N] by
     [dual_no_write_stability] with [a = K + 1], [b = K']. *)
  assert (HK1K' : K + 1 <= K') by lia.
  (* Re-range the no-write hypothesis from [K < k < K'] to [K + 1 <= k < K']. *)
  assert (Hnw' : forall k, K + 1 <= k -> k < K' -> ~(po_we (opsA k) = true /\ po_waddr (opsA k) = N) /\ ~(po_we (opsB k) = true /\ po_waddr (opsB k) = N)).
  { intros k Hk HkK'.
    apply Hnw.
    - lia.
    - assumption. }
  rewrite (dual_no_write_stability D m0 opsA opsB (K + 1) K' N HK1K' Hnw').
  (* [dual_mem_at ... (K + 1) N = v] by [dual_write_effect]. *)
  rewrite (dual_write_effect D m0 opsA opsB K N v Hwe Hwa Hwd Hnc).
  reflexivity.
Qed.

(** The **TDP (true dual-port)** storage property: both ports read and write.
    This is exactly the general [storage_dual_port] — the TDP configuration is
    the most general dual-port case, so the theorem is a direct alias of it. *)
Theorem storage_tdp (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (K K' : nat) (N : nat) (v : D) :
  K < K' -> po_we (opsA K) = true -> po_waddr (opsA K) = N -> po_wdata (opsA K) = v ->
  po_raddr (opsB K') = N ->
  (forall k, K < k -> k < K' -> ~(po_we (opsA k) = true /\ po_waddr (opsA k) = N) /\ ~(po_we (opsB k) = true /\ po_waddr (opsB k) = N)) ->
  ~(po_we (opsB K) = true /\ po_waddr (opsB K) = N) ->
  dual_read_B D m0 opsA opsB (K' + 1) = v.
Proof.
  exact (storage_dual_port D m0 opsA opsB K K' N v).
Qed.

(** The **SDP (simple dual-port)** storage property: port B is **read-only**
    ([Hro : forall k, po_we (opsB k) = false]). Because the read-only port
    cannot write (and hence cannot corrupt) the memory, the B-write hypotheses
    of [storage_dual_port] drop out: the no-write-by-B conjuncts and the
    no-same-cycle-conflict premise become trivial under [Hro]. The storage
    property still holds — a value written by port A is observed by a later
    read on the read-only port B. *)
Theorem storage_sdp (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (Hro : forall k, po_we (opsB k) = false) (K K' : nat) (N : nat) (v : D) :
  K < K' -> po_we (opsA K) = true -> po_waddr (opsA K) = N -> po_wdata (opsA K) = v ->
  po_raddr (opsB K') = N ->
  (forall k, K < k -> k < K' -> ~(po_we (opsA k) = true /\ po_waddr (opsA k) = N)) ->
  dual_read_B D m0 opsA opsB (K' + 1) = v.
Proof.
  intros HKK' Hwe Hwa Hwd Hraddr Hnw.
  apply (storage_dual_port D m0 opsA opsB K K' N v HKK' Hwe Hwa Hwd Hraddr).
  { (* No write to [N] by either port in (K, K'): A by [Hnw], B by read-only. *)
    intros k Hk HkK'.
    split.
    - exact (Hnw k Hk HkK').
    - intros [Hbwe _].
      rewrite (Hro k) in Hbwe.
      discriminate Hbwe. }
  { (* No same-cycle conflict at [K]: B is read-only. *)
    intros [Hbwe _].
    rewrite (Hro K) in Hbwe.
    discriminate Hbwe. }
Qed.
