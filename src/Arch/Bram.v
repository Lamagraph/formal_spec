(**
 * Bram — the BRAM on the Rtl primitives: the core memory abstraction.
 *
 * This is a **concrete (RTL-like) module** of the specification. It
 * models a BRAM (block RAM) — the storage element of the co-processor — as a
 * cycle-accurate and cycle-precise model: every definition below is indexed by
 * a cycle counter, and the cycle-accuracy and cycle-precision of the model are
 * *proved* by the storage theorems below ([storage_single_port],
 * [storage_dual_port], [storage_domain], [domain_crossing], [preservation]),
 * not assumed. The per-cycle input is a *list* of port operations (list order
 * = priority), so the single-port, dual-port, and multi-domain configurations
 * are all stated on the same list-based core (design decision (e)).
 *
 * This module sits in the [Arch] layer: it depends only on Stdlib,
 * [ClockDomain], and [Rtl], and **never on [INet]** (the dependency direction
 * is acyclic and points downward). It is a standalone core memory
 * abstraction: the per-cycle input is a *list* of [PortOp D] values, with
 * list order as the priority (later entries override earlier ones), so one
 * list-based core covers single-port, dual-port, and multi-domain use. Each
 * clock domain is a strictly-increasing embedding [cd_ticks] of its local
 * cycles into one shared global timeline, and actors placed on that timeline
 * are interleaved explicitly by [ops_at] at each global step.
 *
 * **Layering.** [Bram] sits in the [Arch] layer, above [ClockDomain] and
 * [Rtl] only.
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
 *   undefined in hardware). The storage theorems exclude a same-cycle
 *   same-address conflict via a no-conflict precondition; [conflict_resolution]
 *   characterizes what happens when the conflict is *not* excluded — the last
 *   writer in the list wins (the A12 conflict-resolution characterization).
 * * **(e) List-based port unification (D-list).** The per-cycle input to the
 *   core is a *list* of port operations, [list (PortOp D)], whose **order is
 *   the priority** (later entries override earlier ones — the rule [apply_ops]
 *   implements, decision (d)). A single port is the one-element list
 *   [op k :: nil]; the multi-domain section folds its actors' ops into a list
 *   via [ops_at]. The memory waveform [mem_at] and the read-data waveform
 *   [read_data] are therefore stated once, at the list level, and the
 *   single-port results are the [op k :: nil] / port-0 specialisation. The
 *   dual-port section is a **corollary** of the same list-based core: its
 *   per-cycle input is the two-element list [opsA k :: opsB k :: nil] (port A
 *   first, then port B — the priority order), so the dual-port storage
 *   property is [storage_dual_port] over that list, with no parallel
 *   dual-port development.
 * * **(f) One sequential unfolding (A3).** [mem_at] is the *one* sequential
 *   primitive [Rtl.unfold] applied to the combinational core [apply_ops]:
 *   [mem_at D m0 ops = unfold m0 (fun m ops' => apply_ops D m ops') ops].
 *   There is no separate per-cycle fixpoint for the memory: the waveform is
 *   the unfolding of the per-cycle fold.
 * * **(g) Read latency as an explicit register (A9).** The 1-cycle read
 *   latency of [read_data] (decision (b)) is not implicit in a [match k] but
 *   an explicit [Rtl.reg_init]: the read data valid at cycle [S k] is the
 *   memory value sampled at the read cycle [k], and the value at cycle [0] is
 *   the register's reset value.
 * * **(h) Uniform-sample reset.** The reset value of [read_data]
 *   at cycle [0] is the *uniform sample* [sample 0] — the contents of the
 *   port's **actual read address** at the initial memory, i.e.
 *   [Some (m0 (po_raddr op))] for the port's cycle-0 op [op] (else [None]).
 *   This makes the reset consistent with the registered timing: the cycle-0
 *   value is exactly what the [S k] clause would give at [k = 0]. A clean
 *   design makes the reset the actual read address, not an accident (the
 *   former [m0 0] "contents of address 0" quirk is removed).
 *
 * The final section lifts the single-domain model to **several independent
 * clock domains** (see [ClockDomain]): an [Actor] — the generic
 * [Rtl.Actor] instantiated to [PortOp D] — pairs a port's operation stream
 * with the clock domain it runs on; [ops_at] interleaves the actors' ops at
 * each global step (via [Rtl.actor_at]), and [mem_at_global] (= [mem_at] over
 * [ops_at]) evolves the memory along the *global* timeline. [domain_crossing]
 * / [preservation] prove that a value written in one domain is observed by a
 * read in another domain whenever the global order and the no-overwrite
 * conditions hold.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.micromega.Lia.
Require Import ClockDomain.
Require Import Rtl.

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

(** [last_write_N D ops N] is the value written to address [N] by the **last**
    operation in [ops] that performs an enabled write to [N]
    ([po_we = true] and [po_waddr = N]), or [None] if no operation in [ops]
    writes to [N]. It scans [ops] and lets **later entries override earlier
    ones**, mirroring the fold order of [apply_ops]: the last writer in the
    list determines the value. This is the "last writer wins" reading of the
    priority rule (design decision (d)) that [conflict_resolution] states. *)
Fixpoint last_write_N (D : Type) (ops : list (PortOp D)) (N : nat) : option D :=
  match ops with
  | nil => None
  | op :: rest =>
      match last_write_N D rest N with
      | Some v => Some v
      | None =>
          if po_we op then
            if Nat.eqb N (po_waddr op) then Some (po_wdata op) else None
          else None
      end
  end.

(** [conflict_resolution] characterizes the observable outcome of a
    same-cycle same-address write conflict under [apply_ops]'s "later entry
    overrides earlier" rule (design decision (d)) — the **A12 conflict-
    resolution characterization** for the BRAM.

    Contract: the value at address [N] after applying the cycle's list of port
    operations [ops] to the memory [m] — i.e. the memory at the *next* cycle,
    [apply_ops D m ops N] — is the value written by the **last** operation in
    [ops] that writes to [N] ([last_write_N D ops N = Some v] yields [v]), or
    the prior value [m N] if no operation writes to [N]
    ([last_write_N D ops N = None]). In particular, when two operations in
    [ops] write to [N] — an earlier one writing [v] and a later one writing
    [w'] — the **later write wins**: the result is [w'] (the last writer's
    value), regardless of [v].

    This is the A12 "conflict resolution" characterization: the storage
    theorems ([storage_single_port], [storage_dual_port], [storage_domain],
    [domain_crossing], [preservation]) *exclude* same-cycle same-address
    conflicts via a no-conflict precondition; this lemma states what happens
    when they are *not* excluded — the conflict is resolved deterministically
    by list-order priority (later-in-list wins). *)
Lemma conflict_resolution (D : Type) (m : mem D) (ops : list (PortOp D)) (N : nat) :
  apply_ops D m ops N = match last_write_N D ops N with
                        | Some v => v
                        | None => m N
                        end.
Proof.
  revert m.
  induction ops as [| op rest IH].
  { (* [ops = nil]: the fold is the identity, and there is no writer. *)
    intros m.
    simpl.
    reflexivity. }
  { (* [ops = op :: rest]. The [eqn:Hlw] below rewrites the induction
       hypothesis as well (its right-hand side contains [last_write_N D rest
       N]): in the [Some v] branch the IH becomes [forall m, apply_ops D m
       rest N = v] (a later writer in [rest] wins, regardless of [op]); in the
       [None] branch it becomes [forall m, apply_ops D m rest N = m N] (no
       later writer, so the result depends on [op]). *)
    intros m.
    simpl.
    destruct (last_write_N D rest N) as [v |] eqn:Hlw.
    { (* [last_write_N D rest N = Some v]: a later writer exists in [rest]; it
         wins, so the result is [v] regardless of [op]. The (rewritten) IH
         applied to the stepped memory gives exactly the goal. *)
      rewrite (IH (step_mem D m op)).
      reflexivity. }
    { (* [last_write_N D rest N = None]: no later writer in [rest]; the result
         depends on whether [op] writes [N]. The (rewritten) IH applied to the
         stepped memory reduces the goal to [step_mem D m op N = …]. *)
      rewrite (IH (step_mem D m op)).
      destruct (po_we op) as [ | ] eqn:Hwe.
      { (* Write enabled ([Hwe : po_we op = true]): split on whether [op]
           writes [N]. *)
        destruct (Nat.eqb N (po_waddr op)) as [ | ] eqn:Hb.
        { (* [N =? po_waddr op = true]: [op] writes [N]; the result is
             [po_wdata op]. *)
          unfold step_mem.
          simpl.
          rewrite Hwe.
          simpl.
          unfold mem_update.
          simpl.
          rewrite Hb.
          simpl.
          reflexivity. }
        { (* [N =? po_waddr op = false]: [op] writes a different address; [N]
             is untouched, so the result is [m N]. *)
          unfold step_mem.
          simpl.
          rewrite Hwe.
          simpl.
          unfold mem_update.
          simpl.
          rewrite Hb.
          simpl.
          reflexivity. } }
      { (* Write disabled ([Hwe : po_we op = false]): [op] is a no-op; the
           result is [m N]. *)
        unfold step_mem.
        simpl.
        rewrite Hwe.
        simpl.
        reflexivity. }
    }
  }
Qed.

(**************************************************************************)
(** ** Time-indexed evolution and reads *)

(** [mem_at D m0 ops] is the **memory waveform**: the contents of the memory
    over the global timeline, starting from the initial contents [m0] and
    driven by the per-cycle operation lists [ops] (a function from a cycle to
    that cycle's list of port operations, in **priority order** — later entries
    override earlier ones, the rule [apply_ops] already implements). It is the
    **one sequential unfolding** (A3) of the combinational core [apply_ops]:
    [mem_at D m0 ops = unfold m0 (fun m ops' => apply_ops D m ops') ops]. It
    satisfies [mem_at D m0 ops 0 = m0] and
    [mem_at D m0 ops (S k) = apply_ops D (mem_at D m0 ops k) (ops k)] (by
    [Rtl.unfold_0] / [Rtl.unfold_step]). A single port is the one-element list
    [op k :: nil]. *)
Definition mem_at (D : Type) (m0 : mem D) (ops : nat -> list (PortOp D)) : sig (mem D) :=
  unfold m0 (fun m ops' => apply_ops D m ops') ops.            (* THE one unfolding *)

(** [read_data D m0 ops p] is the **read-data waveform for port [p]**: the
    option-typed read data over the global timeline, driven by the per-cycle
    operation lists [ops] from initial contents [m0]. The port index [p]
    addresses a position in the priority-ordered op list: at cycle [k], port
    [p] reads the cell addressed by the [p]-th op of [ops k]
    ([List.nth_error (ops k) p]; [None] if the list is shorter than [p + 1]).

    **1-cycle latency as an explicit register (A9, design decision (b)):** the
    read latency is a [Rtl.reg_init]. The read data valid at cycle [S k] is the
    memory value at the *read cycle* [k] — the contents of the read cell at the
    **start** of cycle [k], i.e. *before* cycle [k]'s writes are applied
    (read-during-write = read-old); the read data at cycle [0] is the reset
    value. Concretely, at cycle [S k] the value is [Some (mem_at D m0 ops k
    (po_raddr op))] for the [p]-th op [op] of [ops k] (else [None]).

    **Uniform-sample reset:** the reset value at cycle [0] is the
    *uniform sample* [sample 0] — the contents of the port's **actual read
    address** at the initial memory [m0], i.e. [Some (m0 (po_raddr op))] for
    the [p]-th op [op] of [ops 0] (else [None]). This makes the reset
    consistent with the registered timing: the cycle-0 value is exactly what
    the [S k] clause would give at [k = 0] (a read issued at cycle [0] is
    valid at cycle [1], and the register's reset is the value sampled at cycle
    [0]). A clean design makes the reset the actual read address, not an
    accident — the former [m0 0] "contents of address 0" quirk is removed. *)
Definition read_data (D : Type) (m0 : mem D) (ops : nat -> list (PortOp D)) (p : nat) : sig (option D) :=
  let sample k := match List.nth_error (ops k) p with
                  | Some op => Some (mem_at D m0 ops k (po_raddr op))
                  | None => None
                  end in
  reg_init (sample 0) sample.                               (* reset = uniform sample at cycle 0; latency = explicit register, A9 *)

(**************************************************************************)
(** ** The single-port storage property *)

(** This section proves that the BRAM is a *storage*: a value written to an
    address is observable by a later read of that address, provided the cell is
    not overwritten in between. The result is stated at the **list level** —
    the per-cycle input is a list of port operations [ops k] (list order =
    priority, the rule [apply_ops] implements), and a single port is the
    one-element list [op k :: nil] — with the dual-port and clock-domain
    results in the following sections lifting it.

    The proof is built from three lemmas, in increasing strength:
    * [step_mem_no_write_N] — one step that does not write [N] leaves [N]
      unchanged (unchanged from the single-op form);
    * [write_effect] — if the cycle-[K] list writes [v] to [N] (and every op
      that writes [N] writes [v]), the memory at [K+1] holds [v] at [N];
    * [no_write_stability] — if no op in any cycle [a..b-1] writes [N], the
      contents of [N] are unchanged from cycle [a] to cycle [b].

    [storage_single_port] then composes [write_effect] (the write lands at
    [K+1]) with [no_write_stability] (the value persists from [K+1] to [K'])
    and the 1-cycle-latency register of [read_data] (the read at [K'+1] sees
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

(** A fold of operations **none of which** write to [N] leaves the contents
    of [N] unchanged.

    Contract: if no operation in [ops] writes to [N]
    ([forall op, In op ops -> ~(po_we op = true /\ po_waddr op = N)]), then
    folding [ops] over the memory [m] does not change the word at [N]:
    [apply_ops D m ops N = m N]. This is the multi-operation single-step
    building block for [no_write_stability] (single-port) and
    [no_write_stability_global] (multi-domain): a fold over a no-write list
    leaves [N] unchanged. *)
Lemma apply_ops_no_write_N (D : Type) (m : mem D) (ops : list (PortOp D)) (N : nat) :
  (forall op, In op ops -> ~(po_we op = true /\ po_waddr op = N)) ->
  apply_ops D m ops N = m N.
Proof.
  intros H.
  revert m H.
  induction ops as [|op rest IH].
  { (* [ops = nil]: the fold is the identity. *)
    intros m H.
    reflexivity. }
  { (* [ops = op :: rest]: the head step leaves [N] unchanged, and the tail
       fold does too (the strengthened IH is parametric in the initial
       memory, so it applies to the *stepped* memory). *)
    intros m H.
    simpl.
    assert (Hop : ~(po_we op = true /\ po_waddr op = N)).
    { apply (H op).
      left.
      reflexivity. }
    assert (Hrest : forall op', In op' rest -> ~(po_we op' = true /\ po_waddr op' = N)).
    { intros op' Hin.
      apply (H op').
      right.
      assumption. }
    rewrite (IH (step_mem D m op) Hrest).
    exact (step_mem_no_write_N D m op N Hop). }
Qed.

(** A fold in which the operations that write to [N] **all write the same
    word** [v] (and at least one does) sets the contents of [N] to [v].

    Contract: if some operation in [ops] writes [v] to [N]
    ([exists op, In op ops /\ po_we op = true /\ po_waddr op = N /\
    po_wdata op = v]) and every operation in [ops] that writes to [N] writes
    [v] ([forall op, In op ops -> po_we op = true -> po_waddr op = N ->
    po_wdata op = v]), then the fold sets [N] to [v]:
    [apply_ops D m ops N = v]. This is the multi-operation "write lands"
    building block for [write_effect] (single-port) and [write_effect_global]
    (multi-domain): a fold in which all writes to [N] are of [v] sets [N] to
    [v]. *)
Lemma apply_ops_single_write_N (D : Type) (m : mem D) (ops : list (PortOp D)) (N : nat) (v : D) :
  (exists op, In op ops /\ po_we op = true /\ po_waddr op = N /\ po_wdata op = v) ->
  (forall op, In op ops -> po_we op = true -> po_waddr op = N -> po_wdata op = v) ->
  apply_ops D m ops N = v.
Proof.
  intros H Hsame.
  revert m H Hsame.
  induction ops as [|op rest IH].
  { (* [ops = nil]: no operation writes [N], contradicting [H]. *)
    intros m H Hsame.
    destruct H as [op' [Hin _]].
    simpl in Hin.
    exfalso.
    exact Hin. }
  { (* [ops = op :: rest]. *)
    intros m H Hsame.
    simpl.
    destruct (po_we op) eqn:Hwe.
    { (* Write enabled. *)
      destruct (Nat.eqb (po_waddr op) N) eqn:Hb.
      { (* [op] writes to [N]. *)
        destruct (classic (exists op', In op' rest /\ po_we op' = true /\ po_waddr op' = N /\ po_wdata op' = v)) as [Hsome | Hnone].
        { (* [rest] has a write to [N] (all such writes are of [v], by
             [Hsame]): the strengthened IH applies to the stepped memory. *)
          destruct Hsome as [op' [Hin' [Hwe' [Hwa' Hwd']]]].
          apply IH.
          { exists op'.
            split.
            - assumption.
            - split.
              + assumption.
              + split.
                * assumption.
                * assumption. }
          { intros op'' Hin''.
            apply (Hsame op'').
            right.
            assumption. } }
        { (* [rest] has no write to [N]: the fold leaves [N] as the stepped
             memory's [N], which is [v] (since [op] writes [v] to [N]). *)
          assert (Hnw : forall op', In op' rest -> ~(po_we op' = true /\ po_waddr op' = N)).
          { intros op' Hin'.
            intros [Hwe' Hwa'].
            exfalso.
            apply Hnone.
            exists op'.
            split.
            - assumption.
            - split.
              + assumption.
              + split.
                * assumption.
                * exact (Hsame op' (in_cons op op' rest Hin') Hwe' Hwa'). }
          rewrite (apply_ops_no_write_N D _ rest N Hnw).
          (* Goal: [(step_mem D m op) N = v]; [op] writes [v] to [N]. *)
          assert (Hwa : po_waddr op = N) by now (apply (proj1 (Nat.eqb_eq _ _)); assumption).
          assert (Hwd : po_wdata op = v).
          { apply (Hsame op).
            - left.
              reflexivity.
            - assumption.
            - assumption. }
          unfold step_mem.
          rewrite Hwe.
          unfold mem_update.
          simpl.
          assert (Heq : Nat.eqb N (po_waddr op) = true) by now (apply (proj2 (Nat.eqb_eq _ _)); symmetry; assumption).
          rewrite Heq.
          simpl.
          rewrite Hwd.
          reflexivity. }
      }
      { (* [op]'s write is enabled but to a different address: the write to
           [N] (from [H]) is in [rest]. *)
        destruct H as [op' [Hin' [Hwe' [Hwa' Hwd']]]].
        simpl in Hin'.
        destruct Hin' as [Heq | Hin'].
        { (* [op' = op]: but [op] does not write to [N]. *)
          exfalso.
          subst op'.
          assert (Ht : Nat.eqb (po_waddr op) N = true) by now (apply (proj2 (Nat.eqb_eq _ _)); assumption).
          rewrite Ht in Hb.
          discriminate Hb. }
        { apply IH.
          { exists op'.
            split.
            - assumption.
            - split.
              + assumption.
              + split.
                * assumption.
                * assumption. }
          { intros op'' Hin''.
            apply (Hsame op'').
            right.
            assumption. } }
      }
    }
    { (* Write disabled: [op] cannot be the write to [N]; it is in [rest]. *)
      destruct H as [op' [Hin' [Hwe' [Hwa' Hwd']]]].
      simpl in Hin'.
      destruct Hin' as [Heq | Hin'].
      { exfalso.
        subst op'.
        rewrite Hwe in Hwe'.
        discriminate Hwe'. }
      { apply IH.
        { exists op'.
          split.
          - assumption.
          - split.
            + assumption.
            + split.
              * assumption.
              * assumption. }
        { intros op'' Hin''.
          apply (Hsame op'').
          right.
          assumption. } }
    }
  }
Qed.

(** A write of [v] to [N] at cycle [K] sets the contents at [N] to [v] at
    cycle [K+1].

    Contract: if some op in the cycle-[K] list [ops K] writes [v] to [N]
    ([exists op, In op (ops K) /\ po_we op = true /\ po_waddr op = N /\
    po_wdata op = v]) and every op in [ops K] that writes [N] writes [v]
    ([forall op, In op (ops K) -> po_we op = true -> po_waddr op = N ->
    po_wdata op = v]), then the memory at the start of the *next* cycle [K+1]
    holds [v] at [N]: [mem_at D m0 ops (K + 1) N = v]. This is the "write
    lands" half of the storage property; it composes [apply_ops_single_write_N]
    (the fold of [ops K] sets [N] to [v]) with one [Rtl.unfold_step] (the
    memory at [K+1] is the fold of [ops K] over the memory at [K]). It holds
    regardless of what the other cycles do, because [K+1] is the first cycle
    after the write. *)
Lemma write_effect (D : Type) (m0 : mem D) (ops : nat -> list (PortOp D)) (K N : nat) (v : D) :
  (exists op, In op (ops K) /\ po_we op = true /\ po_waddr op = N /\ po_wdata op = v) ->
  (forall op, In op (ops K) -> po_we op = true -> po_waddr op = N -> po_wdata op = v) ->
  mem_at D m0 ops (K + 1) N = v.
Proof.
  intros H Hsame.
  (* [K + 1] is [S K]; [mem_at ... (S K)] is the [Rtl.unfold_step] form: the
     fold of [ops K] over the memory at [K]. *)
  rewrite Nat.add_comm.
  change (apply_ops D (mem_at D m0 ops K) (ops K) N = v).
  apply (apply_ops_single_write_N D _ (ops K) N v).
  { assumption. }
  { assumption. }
Qed.

(** If no op in any cycle [a..b-1] writes to [N], the contents of [N] are
    unchanged from cycle [a] to cycle [b].

    Contract: given [a <= b] and that no op in the cycle lists [ops a],
    [ops (a+1)], …, [ops (b-1)] writes to [N]
    ([forall k, a <= k -> k < b -> forall op, In op (ops k) ->
    ~(po_we op = true /\ po_waddr op = N)]), the word at [N] at the start of
    cycle [b] equals the word at [N] at the start of cycle [a]:
    [mem_at D m0 ops b N = mem_at D m0 ops a N]. This is the "value persists"
    half of the storage property. It is proved by induction on [b] (with [a]
    fixed), stepping with [apply_ops_no_write_N] (the fold of a no-write list
    leaves [N] unchanged) at each cycle. *)
Lemma no_write_stability (D : Type) (m0 : mem D) (ops : nat -> list (PortOp D)) (a b : nat) (N : nat) :
  a <= b -> (forall k, a <= k -> k < b -> forall op, In op (ops k) -> ~(po_we op = true /\ po_waddr op = N)) ->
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
      (* No op writes [N] at [b'] (since [0 <= b' < S b']). *)
      assert (Hnb : forall op, In op (ops b') -> ~(po_we op = true /\ po_waddr op = N)).
      { intros op Hin.
        apply (Hnw b').
        { lia. }
        { lia. }
        { assumption. } }
      (* Reduce only the LHS [mem_at (S b') N] to its step form. *)
      change (apply_ops D (mem_at D m0 ops b') (ops b') N = mem_at D m0 ops 0 N).
      rewrite (apply_ops_no_write_N D _ (ops b') N Hnb).
      (* Now [mem_at b' N = mem_at 0 N], by the induction hypothesis. *)
      apply IHb.
      { lia. }
      { intros k Hk0 Hkb op Hin.
        apply (Hnw k).
        { assumption. }
        { lia. }
        { assumption. } }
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
        (* No op writes [N] at [b'] (since [S a' <= b' < S b']). *)
        assert (Hnb : forall op, In op (ops b') -> ~(po_we op = true /\ po_waddr op = N)).
        { intros op Hin.
          apply (Hnw b').
          { assumption. }
          { lia. }
          { assumption. } }
        (* Reduce only the LHS [mem_at (S b') N] to its step form. *)
        change (apply_ops D (mem_at D m0 ops b') (ops b') N = mem_at D m0 ops (S a') N).
        rewrite (apply_ops_no_write_N D _ (ops b') N Hnb).
        (* Now [mem_at b' N = mem_at (S a') N], by the induction hypothesis. *)
        apply IHb.
        { assumption. }
        { intros k Hka Hkb op Hin.
          apply (Hnw k).
          { assumption. }
          { lia. }
          { assumption. } } }
      }
  }
Qed.

(** The single-port storage property (list level, port [p = 0]).

    Contract: a value written to [N] at cycle [K] is returned by a read of [N]
    at any later cycle [K'], provided no write to [N] occurs in between.
    Formally, if [K < K'], cycle [K]'s op writes [v] to [N]
    ([po_we (op K) = true], [po_waddr (op K) = N], [po_wdata (op K) = v]),
    the read at cycle [K'] addresses [N] ([po_raddr (op K') = N]), and no op in
    the cycles [K+1..K'-1] writes to [N], then the read data for port [0]
    (the single port [op k :: nil]) valid at cycle [K'+1] is [Some v]:
    [read_data D m0 (fun k => op k :: nil) 0 (K' + 1) = Some v].

    This is the core "storage" guarantee of the BRAM: *"a value written in
    cycle [K] to address [N] can be read any time after [K] while not
    overwritten."* The read at [K'+1] observes the memory at the start of
    [K'] (1-cycle latency, the [Rtl.reg_init] of [read_data]); the value
    written at [K] is present at [K+1] ([write_effect]) and persists unchanged
    from [K+1] to [K'] ([no_write_stability]). *)
Theorem storage_single_port (D : Type) (m0 : mem D) (op : nat -> PortOp D) (K K' : nat) (N : nat) (v : D) :
  K < K' -> po_we (op K) = true -> po_waddr (op K) = N -> po_wdata (op K) = v ->
  po_raddr (op K') = N -> (forall k, K < k -> k < K' -> ~(po_we (op k) = true /\ po_waddr (op k) = N)) ->
  read_data D m0 (fun k => op k :: nil) 0 (K' + 1) = Some v.
Proof.
  intros HKK' Hwe Hwa Hwd Hraddr Hnw.
  (* [read_data ... (K' + 1)] = [read_data ... (S K')]; the [Rtl.reg_init]
     gives the memory value at the read cycle [K'] (1-cycle latency). *)
  rewrite Nat.add_comm.
  change (Some (mem_at D m0 (fun k => op k :: nil) K' (po_raddr (op K'))) = Some v).
  rewrite Hraddr.
  (* [mem_at ... K' N = mem_at ... (K + 1) N] by [no_write_stability] with
     [a = K + 1], [b = K']. *)
  assert (HK1K' : K + 1 <= K') by lia.
  (* Re-range the no-write hypothesis from [K < k < K'] to [K + 1 <= k < K'],
     and lift it to the list level (the only op in the cycle-[k] list is
     [op k]). *)
  assert (Hnw' : forall k, K + 1 <= k -> k < K' -> forall op', In op' (op k :: nil) -> ~(po_we op' = true /\ po_waddr op' = N)).
  { intros k Hk HkK' op' Hin.
    destruct Hin as [Heq | Hnil].
    { subst op'.
      apply Hnw.
      - lia.
      - assumption. }
    { exfalso.
      exact Hnil. } }
  rewrite (no_write_stability D m0 (fun k => op k :: nil) (K + 1) K' N HK1K' Hnw').
  (* [mem_at ... (K + 1) N = v] by [write_effect]. *)
  assert (Hsome : exists op', In op' (op K :: nil) /\ po_we op' = true /\ po_waddr op' = N /\ po_wdata op' = v).
  { exists (op K).
    split.
    - left.
      reflexivity.
    - split.
      + assumption.
      + split.
        * assumption.
        * assumption. }
  assert (Hsame : forall op', In op' (op K :: nil) -> po_we op' = true -> po_waddr op' = N -> po_wdata op' = v).
  { intros op' Hin _ _.
    destruct Hin as [Heq | Hnil].
    { subst op'.
      exact Hwd. }
    { exfalso.
      exact Hnil. } }
  rewrite (write_effect D m0 (fun k => op k :: nil) K N v Hsome Hsame).
  reflexivity.
Qed.

(**************************************************************************)
(** ** Dual-port configurations (list-based corollaries) *)

(** This section lifts the single-port storage property to the **dual-port**
    BRAM: two operation streams [opsA] and [opsB] drive two ports that share
    one memory. The dual-port is **subsumed by the list-based core** (design
    decision (e)): the per-cycle input is the two-element list
    [opsA k :: opsB k :: nil], whose order is the priority (port A first, then
    port B — on a same-address conflict **port B wins**, its write is applied
    last and overrides A's, the rule [apply_ops] implements). Port A's read is
    [read_data … 0] and port B's read is [read_data … 1] (the port index
    addresses a position in the priority-ordered op list). The core result is
    [storage_dual_port] — **cross-port visibility**: a value written by port A
    is observed by a later read on port B, provided the cell is not overwritten
    in between and there is no same-cycle same-address conflict at the write.

    **Configurations.** Two standard dual-port configurations are named:
    * **TDP (true dual-port)** — both ports read and write; this is exactly the
      general [storage_dual_port] ([storage_tdp]).
    * **SDP (simple dual-port)** — port B is read-only; the B-write hypotheses
      drop out and the storage property still holds ([storage_sdp]). *)

(** The **dual-port storage property** (cross-port visibility), restated on the
    list-based core.

    Contract: a value written to [N] by **port A** at cycle [K] is returned by
    a read of [N] on **port B** at any later cycle [K'], provided no port
    overwrites [N] in between and there is no same-cycle same-address conflict
    at [K]. Formally, if [K < K'], cycle [K]'s port-A operation writes [v] to
    [N] ([po_we (opsA K) = true], [po_waddr (opsA K) = N],
    [po_wdata (opsA K) = v]), the read at cycle [K'] on port B addresses [N]
    ([po_raddr (opsB K') = N]), no operation of either port in the cycles
    [K+1..K'-1] writes to [N], and port B does not also write [N] at [K]
    (no same-cycle conflict), then the read data for port [1] (port B) of the
    two-element list [opsA k :: opsB k :: nil] valid at cycle [K'+1] is
    [Some v]:
    [read_data D m0 (fun k => opsA k :: opsB k :: nil) 1 (K' + 1) = Some v].

    This is the cross-port "storage" guarantee of the dual-port BRAM: *"a
    value written by one port in cycle [K] to address [N] can be read by the
    other port any time after [K] while not overwritten."* It is a corollary of
    the list-based core: the read at [K'+1] observes the memory at the start of
    [K'] (1-cycle latency, the [Rtl.reg_init] of [read_data]); the value written
    at [K] is present at [K+1] ([write_effect]) and persists unchanged from
    [K+1] to [K'] ([no_write_stability]). *)
Theorem storage_dual_port (D : Type) (m0 : mem D) (opsA opsB : nat -> PortOp D) (K K' : nat) (N : nat) (v : D) :
  K < K' -> po_we (opsA K) = true -> po_waddr (opsA K) = N -> po_wdata (opsA K) = v ->
  po_raddr (opsB K') = N ->
  (forall k, K < k -> k < K' -> ~(po_we (opsA k) = true /\ po_waddr (opsA k) = N) /\ ~(po_we (opsB k) = true /\ po_waddr (opsB k) = N)) ->
  ~(po_we (opsB K) = true /\ po_waddr (opsB K) = N) ->
  read_data D m0 (fun k => opsA k :: opsB k :: nil) 1 (K' + 1) = Some v.
Proof.
  intros HKK' Hwe Hwa Hwd Hraddr Hnw Hnc.
  (* [read_data ... (K' + 1)] = [read_data ... (S K')]; the [Rtl.reg_init]
     gives the memory value at the read cycle [K'] (1-cycle latency). Port [1]
     is the second op of the list, [opsB K']. *)
  rewrite Nat.add_comm.
  change (Some (mem_at D m0 (fun k => opsA k :: opsB k :: nil) K' (po_raddr (opsB K'))) = Some v).
  rewrite Hraddr.
  (* [mem_at ... K' N = mem_at ... (K + 1) N] by [no_write_stability] with
     [a = K + 1], [b = K']. *)
  assert (HK1K' : K + 1 <= K') by lia.
  (* Re-range the no-write hypothesis from [K < k < K'] to [K + 1 <= k < K'],
     and lift it to the list level (the cycle-[k] list is
      [opsA k :: opsB k :: nil]). *)
  assert (Hnw' : forall k, K + 1 <= k -> k < K' -> forall op', In op' (opsA k :: opsB k :: nil) -> ~(po_we op' = true /\ po_waddr op' = N)).
  { intros k Hk HkK' op' Hin.
    destruct Hin as [HeqA | HinB].
    { subst op'.
      assert (Hklt : K < k) by lia.
      exact (proj1 (Hnw k Hklt HkK')). }
    { destruct HinB as [HeqB | Hnil].
      { subst op'.
        assert (Hklt : K < k) by lia.
        exact (proj2 (Hnw k Hklt HkK')). }
      { exfalso.
        exact Hnil. } } }
  rewrite (no_write_stability D m0 (fun k => opsA k :: opsB k :: nil) (K + 1) K' N HK1K' Hnw').
  (* [mem_at ... (K + 1) N = v] by [write_effect]: port A's write to [N] at
     [K] is the only write to [N] in the cycle-[K] list (port B does not write
     [N] at [K], by the no-conflict premise). *)
  assert (Hsome : exists op', In op' (opsA K :: opsB K :: nil) /\ po_we op' = true /\ po_waddr op' = N /\ po_wdata op' = v).
  { exists (opsA K).
    split.
    - left.
      reflexivity.
    - split.
      + assumption.
      + split.
        * assumption.
        * assumption. }
  assert (Hsame : forall op', In op' (opsA K :: opsB K :: nil) -> po_we op' = true -> po_waddr op' = N -> po_wdata op' = v).
  { intros op' Hin Hwe' Hwa'.
    destruct Hin as [HeqA | HinB].
    { subst op'.
      exact Hwd. }
    { destruct HinB as [HeqB | Hnil].
      { subst op'.
        exfalso.
        apply Hnc.
        split.
        + assumption.
        + assumption. }
      { exfalso.
        exact Hnil. } } }
  rewrite (write_effect D m0 (fun k => opsA k :: opsB k :: nil) K N v Hsome Hsame).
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
  read_data D m0 (fun k => opsA k :: opsB k :: nil) 1 (K' + 1) = Some v.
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
  read_data D m0 (fun k => opsA k :: opsB k :: nil) 1 (K' + 1) = Some v.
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

(**************************************************************************)
(** ** Clock domains and domain crossing *)

(** This section lifts the BRAM to **several clock domains** — the headline
    result of this module. Each port is an [Actor] — the generic
    [LamaGraph.Arch.Rtl.Actor] instantiated to [PortOp D] (reused, not a local
    record): a port assigned to a [ClockDomain] (see
    [LamaGraph.Arch.ClockDomain]), with its operation stream [ac_sig] indexed
    by the domain's *local* cycles. The shared memory evolves over the
    **global timeline** by the **explicit interleaving** of all domains' ticks:
    at each global step [g], every actor whose domain ticks at [g] contributes
    the operation of its local cycle at [g] ([ops_at], via [Rtl.actor_at]), and
    the memory steps by applying those operations in list order
    ([mem_at_global] = [mem_at] over [ops_at]). List order is the priority
    order (later = higher, as in [apply_ops]).

    The **preservation result** ([preservation]) states that *each port may be
    configured with its own clock domain and all correctness properties are
    preserved*: a value written by an actor in one domain at its local cycle
    [KA] (global step [cd_ticks DA KA]) is correctly observed by an actor in
    another domain at its local cycle [KB] (global step [cd_ticks DB KB]),
    provided the global order is respected, no actor overwrites the cell in
    between (in global time), and there is no same-global-step conflict at the
    write. Because [DA] and [DB] are **arbitrary** [ClockDomain]s (free
    parameters of the theorem), the result holds for **any** relative
    frequencies and phases of the two domains.

    The proof is built from two lemmas, in increasing strength:
    * [write_effect_global] — a write by an actor at its local cycle [KA]
      (global step [cd_ticks (ac_domain a) KA]) lands at the *next global
      step*, given the no-conflict premise;
    * [no_write_stability_global] — if no actor writes [N] in the global steps
      [a..b-1], the contents of [N] are unchanged from global step [a] to
      global step [b].

    [storage_domain] composes them for a read in the *writer's own domain*
    (the storage property in the actor's own clock domain), and
    [domain_crossing] composes them for a read in a *different domain*
    (cross-domain visibility); [preservation] states [domain_crossing] for the
    two-actor configuration with the two domains explicit. *)

(** [Actor] is the generic [LamaGraph.Arch.Rtl.Actor] (imported from [Rtl]),
    instantiated to [PortOp D]: a BRAM port assigned to a clock domain, with
    [ac_domain] the [ClockDomain] the port is driven by and [ac_sig] the port's
    operation stream, indexed by the domain's *local* cycles (local cycle [k]
    occurs at global step [cd_ticks (ac_domain a) k]). An actor is thus a port
    "placed on the global timeline" by its clock domain: its local cycle [k]
    acts at global step [cd_ticks (ac_domain a) k] (see [ops_at]). The former
    local [Bram.Actor] record (field [ac_op]) is dropped in favour of the
    generic [Rtl.Actor] (field [ac_sig]); [Rtl] exports [Actor]/[mkActor]/
    [ac_domain]/[ac_sig], which now resolve to the [Rtl] definitions. *)

(** [actor_writes_N D a g N] holds when actor [a] writes to address [N] at
    global step [g]: [a]'s domain ticks at [g] (at local cycle [k], i.e.
    [cd_local_at (ac_domain a) g = Some k]) and [a]'s operation at [k] is an
    enabled write to [N]. This is the per-actor, per-global-step notion of
    "writes [N]" that the no-overwrite and no-conflict preconditions below are
    built from. *)
Definition actor_writes_N (D : Type) (a : Actor (PortOp D)) (g : nat) (N : nat) : Prop :=
  exists k, cd_local_at (ac_domain a) g = Some k /\ po_we (ac_sig a k) = true /\ po_waddr (ac_sig a k) = N.

(** [no_actor_writes_N D actors g N] holds when **no** actor in [actors]
    writes to [N] at global step [g]. This is the per-global-step form of the
    "not overwritten in between" precondition, lifted from the single-port
    [no_write_stability] to the multi-domain setting. *)
Definition no_actor_writes_N (D : Type) (actors : list (Actor (PortOp D))) (g : nat) (N : nat) : Prop :=
  forall b, In b actors -> ~actor_writes_N D b g N.

(** [no_conflict_at D actors a g N] holds when **no other** actor writes to
    [N] at global step [g] — i.e. no actor [b <> a] in [actors] writes [N] at
    [g]. This is the multi-domain form of the no-same-cycle-conflict
    precondition: it excludes a same-global-step same-address conflict at
    [a]'s write. It is a *sufficient* (slightly stronger than the minimal
    "no higher-priority actor") precondition; the model's priority is list
    order in [ops_at]/[apply_ops] (later = higher priority). *)
Definition no_conflict_at (D : Type) (actors : list (Actor (PortOp D))) (a : Actor (PortOp D)) (g : nat) (N : nat) : Prop :=
  forall b, In b actors -> b <> a -> ~actor_writes_N D b g N.

(** [ops_at D actors g] is the list of port operations applied at global step
    [g]: for each actor in [actors] (in list order = priority order), the
    actor contributes its operation at global step [g] — [Rtl.actor_at a g],
    i.e. [Some (ac_sig a k)] if its domain ticks at [g] (at local cycle [k],
    [cd_local_at (ac_domain a) g = Some k]) — and contributes nothing
    otherwise. This is the **explicit interleaving** of all domains' ticks at
    global step [g], expressed via [Rtl.actor_at] (reused, not redefined). *)
Definition ops_at (D : Type) (actors : list (Actor (PortOp D))) (g : nat) : list (PortOp D) :=
  flat_map (fun a => match actor_at a g with
                     | Some op => op :: nil
                     | None => nil
                     end) actors.

(** [mem_at_global D m0 actors g] is the contents of the shared memory at
    global step [g], starting from the initial contents [m0] and driven by the
    actors [actors]. It is **definitionally thin** over the list-based core:
    [mem_at_global D m0 actors g = mem_at D m0 (fun g => ops_at D actors g) g]
    — the memory waveform [mem_at] (the one [Rtl.unfold] over [apply_ops])
    driven by the per-global-step operation lists [ops_at]. It satisfies
    [mem_at_global D m0 actors 0 = m0] and
    [mem_at_global D m0 actors (S g') = apply_ops D (mem_at_global D m0 actors g')
    (ops_at D actors g')] — the memory evolves over the global timeline by the
    explicit interleaving of all domains' ticks. *)
Definition mem_at_global (D : Type) (m0 : mem D) (actors : list (Actor (PortOp D))) (g : nat) : mem D :=
  mem_at D m0 (fun g => ops_at D actors g) g.

(** [read_data_at D m0 actors a] is the **read-data waveform for actor [a]**:
    the option-typed read data over the global timeline, driven by the actors
    from initial contents [m0]. At global step [g], if [a]'s domain ticks at
    [g] (at local cycle [k], so [Rtl.actor_at a g = Some op] for
    [op = ac_sig a k]), the read data is the memory value at the read address
    [po_raddr op]; otherwise ([a]'s domain does not tick at [g]) there is no
    read, and the result is [None].

    **1-cycle latency as an explicit register (A9, design decision (b)):** the
    read latency is a [Rtl.reg_init], consistent with [read_data]. The read
    data valid at global step [S g] is the memory value at the *read step* [g]
    — the contents of the read cell at the **start** of global step [g], i.e.
    *before* [g]'s writes are applied (read-during-write = read-old); the read
    data at global step [0] is the reset value (the uniform sample [sample 0],
    as in [read_data]). Concretely, at global step [S g] the value is
    [Some (mem_at_global D m0 actors g (po_raddr op))] for [op = ac_sig a k]
    (else [None]).

    It is expressed via [mem_at_global] + [Rtl.actor_at] (not as a fixed-index
    [read_data] instance: an actor's position in the op list shifts when
    earlier actors' domains do not tick at [g]). *)
Definition read_data_at (D : Type) (m0 : mem D) (actors : list (Actor (PortOp D))) (a : Actor (PortOp D)) : sig (option D) :=
  let sample g := match actor_at a g with
                  | Some op => Some (mem_at_global D m0 actors g (po_raddr op))
                  | None => None
                  end in
  reg_init (sample 0) sample.                               (* reset = uniform sample at step 0; latency = explicit register, A9 *)

(** A write of [v] to [N] by actor [a] at its local cycle [KA] (global step
    [cd_ticks (ac_domain a) KA]) sets the contents at [N] to [v] at the
    **next global step**, provided no other actor writes [N] at that global
    step.

    Contract: if [a] is one of the [actors], [a]'s operation at local cycle
    [KA] writes [v] to [N] ([po_we (ac_sig a KA) = true],
    [po_waddr (ac_sig a KA) = N], [po_wdata (ac_sig a KA) = v]), and no *other*
    actor writes [N] at global step [cd_ticks (ac_domain a) KA]
    ([no_conflict_at D actors a (cd_ticks (ac_domain a) KA) N]), then the
    shared memory at global step [cd_ticks (ac_domain a) KA + 1] holds [v] at
    [N]: [mem_at_global D m0 actors (cd_ticks (ac_domain a) KA + 1) N = v].
    This is the multi-domain "write lands" half of the storage property; the
    no-conflict premise ensures that no other op applied at the same global
    step overwrites [N] (list-order priority in [apply_ops] would otherwise
    make the result depend on the actor order). *)
Lemma write_effect_global (D : Type) (m0 : mem D) (actors : list (Actor (PortOp D))) (a : Actor (PortOp D)) (KA : nat) (N : nat) (v : D) :
  In a actors -> po_we (ac_sig a KA) = true -> po_waddr (ac_sig a KA) = N -> po_wdata (ac_sig a KA) = v ->
  no_conflict_at D actors a (cd_ticks (ac_domain a) KA) N ->
  mem_at_global D m0 actors (cd_ticks (ac_domain a) KA + 1) N = v.
Proof.
  intros Hin Hwe Hwa Hwd Hnc.
  set (g := cd_ticks (ac_domain a) KA).
  rewrite Nat.add_comm.
  simpl.
  (* Goal: [apply_ops D (mem_at_global D m0 actors g) (ops_at D actors g) N = v]. *)
  (* [a] ticks at [g]: [cd_local_at (ac_domain a) g = Some KA]. *)
  assert (Hloc : cd_local_at (ac_domain a) g = Some KA) by now (apply (proj2 (cd_local_at_spec (ac_domain a) g KA)); reflexivity).
  (* [ops_at D actors g] contains [a]'s operation at [KA] (via [actor_at]). *)
  assert (Hmem : In (ac_sig a KA) (ops_at D actors g)).
  { unfold ops_at.
    apply (proj2 (in_flat_map _ _ _)).
    exists a.
    split.
    - assumption.
    - unfold actor_at.
      rewrite Hloc.
      simpl.
      left.
      reflexivity. }
  (* Every op in [ops_at D actors g] that writes [N] writes [v]: if it is
     [a]'s op, the local cycle at [g] is unique, so it is [ac_sig a KA];
     otherwise it contradicts the no-conflict premise [Hnc]. *)
  assert (Hsame : forall op, In op (ops_at D actors g) -> po_we op = true -> po_waddr op = N -> po_wdata op = v).
  { unfold ops_at.
    intros op Hinp Hwe' Hwa'.
    apply (proj1 (in_flat_map _ _ _)) in Hinp.
    destruct Hinp as [a' [Hina' Hinop]].
    destruct (actor_at a' g) as [opx |] eqn:Haa.
    { (* [a'] ticks at [g]: [actor_at a' g = Some opx]. *)
      simpl in Hinop.
      destruct Hinop as [Hop | Hnil].
      { (* [op = opx]. *)
        subst op.
        (* Extract the local cycle [k] from [Haa : actor_at a' g = Some opx]. *)
        unfold actor_at in Haa.
        destruct (cd_local_at (ac_domain a') g) as [k |] eqn:Htick.
        { (* [cd_local_at (ac_domain a') g = Some k]: [Haa : Some (ac_sig a' k) = Some opx]. *)
          injection Haa as Hop'.
          subst opx.
          destruct (classic (a' = a)) as [Heq | Hne].
          { (* [a' = a]: the local cycle at [g] is unique, so [k = KA] and
               [op = ac_sig a KA]. *)
            subst a'.
            rewrite Htick in Hloc.
            injection Hloc as Hk.
            subst k.
            exact Hwd. }
          { (* [a' <> a]: [a'] writes [N] at [g], contradicting [Hnc]. *)
            exfalso.
            apply (Hnc a' Hina' Hne).
            exists k.
            split.
            - exact Htick.
            - split.
              + assumption.
              + assumption. } }
        { (* [cd_local_at (ac_domain a') g = None]: [Haa : None = Some opx]. *)
          discriminate Haa. }
      }
      { exfalso.
        exact Hnil. }
    }
    { (* [a'] does not tick at [g]: [In op nil] is [False]. *)
      simpl in Hinop.
      exfalso.
      exact Hinop. }
  }
  (* [apply_ops_single_write_N]: the write to [N] at [g] is [a]'s, and all
     writes to [N] at [g] are of [v]. *)
  apply (apply_ops_single_write_N D _ (ops_at D actors g) N v).
  { exists (ac_sig a KA).
    split.
    - assumption.
    - split.
      + assumption.
      + split.
        * assumption.
        * assumption. }
  { assumption. }
Qed.

(** If no actor writes to [N] at global step [g], then no operation in
    [ops_at D actors g] writes to [N].

    Contract: [no_actor_writes_N D actors g N] implies
    [forall op, In op (ops_at D actors g) -> ~(po_we op = true /\ po_waddr op = N)].
    This bridges the actor-level no-write precondition to the operation-level
    form that [apply_ops_no_write_N] consumes: every operation contributed at
    [g] is some actor's operation at its local cycle [g], and an enabled write
    to [N] among them would be an [actor_writes_N] of that actor. *)
Lemma ops_at_no_write_N (D : Type) (actors : list (Actor (PortOp D))) (g : nat) (N : nat) :
  no_actor_writes_N D actors g N ->
  forall op, In op (ops_at D actors g) -> ~(po_we op = true /\ po_waddr op = N).
Proof.
  intros Hna op Hin Hw.
  unfold ops_at in Hin.
  apply (proj1 (in_flat_map _ _ _)) in Hin.
  destruct Hin as [a' [Hina' Hinop]].
  destruct (actor_at a' g) as [opx |] eqn:Haa.
  { (* [a'] ticks at [g]: [actor_at a' g = Some opx]. *)
    simpl in Hinop.
    destruct Hinop as [Hop | Hnil].
    { (* [op = opx]. *)
      subst op.
      (* Extract the local cycle [k] from [Haa : actor_at a' g = Some opx]. *)
      unfold actor_at in Haa.
      destruct (cd_local_at (ac_domain a') g) as [k |] eqn:Htick.
      { (* [cd_local_at (ac_domain a') g = Some k]: [a'] writes [N] at [g],
           contradicting [Hna]. *)
        injection Haa as Hop'.
        subst opx.
        exfalso.
        apply (Hna a' Hina').
        exists k.
        split.
        - exact Htick.
        - exact Hw. }
      { (* [cd_local_at (ac_domain a') g = None]: [Haa : None = Some opx]. *)
        discriminate Haa. }
    }
    { exfalso.
      exact Hnil. }
  }
  { (* [a'] does not tick at [g]: [In op nil] is [False]. *)
    simpl in Hinop.
    exfalso.
    exact Hinop. }
Qed.

(** If **no actor** writes to [N] in the global steps [a..b-1], the contents
    of [N] are unchanged from global step [a] to global step [b].

    Contract: given [a <= b] and that no actor in [actors] writes to [N] in
    the global steps [a], [a+1], …, [b-1]
    ([forall g, a <= g -> g < b -> no_actor_writes_N D actors g N]), the word
    at [N] at global step [b] equals the word at [N] at global step [a]:
    [mem_at_global D m0 actors b N = mem_at_global D m0 actors a N]. This is
    the multi-domain "value persists" half of the storage property, proved by
    induction on [b] (with [a] fixed), stepping with [apply_ops_no_write_N]
    over [ops_at] at each global step (bridged by [ops_at_no_write_N]). *)
Lemma no_write_stability_global (D : Type) (m0 : mem D) (actors : list (Actor (PortOp D))) (a b : nat) (N : nat) :
  a <= b -> (forall g, a <= g -> g < b -> no_actor_writes_N D actors g N) ->
  mem_at_global D m0 actors b N = mem_at_global D m0 actors a N.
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
    { (* [a = 0]: show [mem_at_global (S b') N = mem_at_global 0 N]. *)
      (* No actor writes [N] at [b'] (since [0 <= b' < S b']). *)
      assert (Hnb : no_actor_writes_N D actors b' N) by (apply (Hnw b'); lia).
      (* Reduce only the LHS [mem_at_global (S b') N] to its step form. *)
      change (apply_ops D (mem_at_global D m0 actors b') (ops_at D actors b') N = mem_at_global D m0 actors 0 N).
      rewrite (apply_ops_no_write_N D _ (ops_at D actors b') N (ops_at_no_write_N D actors b' N Hnb)).
      (* Now [mem_at_global b' N = mem_at_global 0 N], by the induction
         hypothesis. *)
      apply IHb.
      { lia. }
      { intros g Hg0 Hgb.
        apply (Hnw g).
        { assumption. }
        { lia. } }
    }
    { (* [a = S a']: show [mem_at_global (S b') N = mem_at_global (S a') N]. *)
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
        (* No actor writes [N] at [b'] (since [S a' <= b' < S b']). *)
        assert (Hnb : no_actor_writes_N D actors b' N) by (apply (Hnw b'); lia).
        (* Reduce only the LHS [mem_at_global (S b') N] to its step form. *)
        change (apply_ops D (mem_at_global D m0 actors b') (ops_at D actors b') N = mem_at_global D m0 actors (S a') N).
        rewrite (apply_ops_no_write_N D _ (ops_at D actors b') N (ops_at_no_write_N D actors b' N Hnb)).
        (* Now [mem_at_global b' N = mem_at_global (S a') N], by the
           induction hypothesis. *)
        apply IHb.
        { assumption. }
        { intros g Hga Hgb.
          apply (Hnw g).
          { assumption. }
          { lia. } } }
      }
  }
Qed.

(** The storage property **in the actor's own clock domain**.

    Contract: a value written to [N] by actor [a] at its local cycle [KA] is
    returned by a read of [N] by the *same actor* at any later local cycle
    [KB], provided no actor overwrites [N] in between (in global time) and
    there is no same-global-step conflict at the write. Formally, if
    [KA < KB], [a]'s operation at local cycle [KA] writes [v] to [N]
    ([po_we (ac_sig a KA) = true], [po_waddr (ac_sig a KA) = N],
    [po_wdata (ac_sig a KA) = v]), the read at local cycle [KB] addresses [N]
    ([po_raddr (ac_sig a KB) = N]), no actor writes [N] in the global steps
    strictly between [cd_ticks (ac_domain a) KA] and
    [cd_ticks (ac_domain a) KB], and no other actor writes [N] at global step
    [cd_ticks (ac_domain a) KA], then the read data for [a] at global step
    [cd_ticks (ac_domain a) KB + 1] is [v]:
    [read_data_at D m0 actors a (cd_ticks (ac_domain a) KB + 1) = Some v].

    This is the storage guarantee lifted to the actor's own clock domain: the
    read issued at local cycle [KB] (global step [cd_ticks (ac_domain a) KB])
    is valid one global step later, at [cd_ticks (ac_domain a) KB + 1]
    (1-cycle latency, the [Rtl.reg_init] of [read_data_at]); it observes the
    memory at global step [cd_ticks (ac_domain a) KB]. The value written at
    local cycle [KA] is present at the next global step
    ([write_effect_global]) and persists unchanged up to
    [cd_ticks (ac_domain a) KB] ([no_write_stability_global]). *)
Theorem storage_domain (D : Type) (m0 : mem D) (actors : list (Actor (PortOp D))) (a : Actor (PortOp D)) (KA KB : nat) (N : nat) (v : D) :
  In a actors -> KA < KB -> po_we (ac_sig a KA) = true -> po_waddr (ac_sig a KA) = N -> po_wdata (ac_sig a KA) = v ->
  po_raddr (ac_sig a KB) = N ->
  (forall g, cd_ticks (ac_domain a) KA < g -> g < cd_ticks (ac_domain a) KB -> no_actor_writes_N D actors g N) ->
  no_conflict_at D actors a (cd_ticks (ac_domain a) KA) N ->
  read_data_at D m0 actors a (cd_ticks (ac_domain a) KB + 1) = Some v.
Proof.
  intros Hin HKAKB Hwe Hwa Hwd Hraddr Hnw Hnc.
  set (gA := cd_ticks (ac_domain a) KA).
  set (gB := cd_ticks (ac_domain a) KB).
  (* [gA < gB] by strict monotonicity of the embedding. *)
  assert (HgAgB : gA < gB) by now (apply (cd_mono (ac_domain a) KA KB); assumption).
  (* [read_data_at ... (gB + 1)] = [read_data_at ... (S gB)] = [sample gB] =
     [Some (mem_at_global ... gB N)]: [a] ticks at [gB] (at local cycle [KB]),
     and the read addresses [N]. [Nat.add_comm] turns [gB + 1] into [1 + gB]
     (= [S gB]), so the [reg_init] of [read_data_at] reduces to the sample at
     [gB] (1-cycle latency); [actor_at] is unfolded so the [cd_local_at]
     rewrite can fire. *)
  rewrite Nat.add_comm.
  change (match actor_at a gB with
          | Some op => Some (mem_at_global D m0 actors gB (po_raddr op))
          | None => None
          end = Some v).
  unfold actor_at.
  assert (HlocB : cd_local_at (ac_domain a) gB = Some KB) by now (apply (proj2 (cd_local_at_spec (ac_domain a) gB KB)); reflexivity).
  rewrite HlocB.
  simpl.
  rewrite Hraddr.
  (* [mem_at_global ... gB N = mem_at_global ... (gA + 1) N] by
     [no_write_stability_global] (re-ranged no-write hypothesis). *)
  assert (HgA1gB : gA + 1 <= gB) by lia.
  assert (Hnw' : forall g, gA + 1 <= g -> g < gB -> no_actor_writes_N D actors g N).
  { intros g Hg HgB.
    apply Hnw.
    - lia.
    - assumption. }
  rewrite (no_write_stability_global D m0 actors (gA + 1) gB N HgA1gB Hnw').
  (* [mem_at_global ... (gA + 1) N = v] by [write_effect_global]. *)
  change (Some (mem_at_global D m0 actors (cd_ticks (ac_domain a) KA + 1) N) = Some v).
  rewrite (write_effect_global D m0 actors a KA N v Hin Hwe Hwa Hwd Hnc).
  reflexivity.
Qed.

(** **Domain-crossing correctness**: a value written by an actor in one clock
    domain is observed by an actor in a *different* domain.

    Contract: a value written to [N] by actor [a] at its local cycle [KA]
    (global step [cd_ticks (ac_domain a) KA]) is returned by a read of [N]
    by actor [b] at its local cycle [KB] (global step
    [cd_ticks (ac_domain b) KB]), provided the global order is respected
    ([cd_ticks (ac_domain a) KA < cd_ticks (ac_domain b) KB]), no actor
    overwrites [N] in between (in global time), and there is no
    same-global-step conflict at the write. Formally, if [a] and [b] are among
    the [actors], [a]'s operation at local cycle [KA] writes [v] to [N]
    ([po_we (ac_sig a KA) = true], [po_waddr (ac_sig a KA) = N],
    [po_wdata (ac_sig a KA) = v]), [b]'s read at local cycle [KB] addresses [N]
    ([po_raddr (ac_sig b KB) = N]), no actor writes [N] in the global steps
    strictly between [cd_ticks (ac_domain a) KA] and
    [cd_ticks (ac_domain b) KB], and no other actor writes [N] at global step
    [cd_ticks (ac_domain a) KA], then the read data for [b] at global step
    [cd_ticks (ac_domain b) KB + 1] is [v]:
    [read_data_at D m0 actors b (cd_ticks (ac_domain b) KB + 1) = Some v].

    This is the cross-domain "storage" guarantee of the multi-domain BRAM:
    *"a value written by an actor in one clock domain can be read by an actor
    in another domain any time after the write (in global time) while not
    overwritten."* The read issued at [b]'s local cycle [KB] (global step
    [cd_ticks (ac_domain b) KB]) is valid one global step later, at
    [cd_ticks (ac_domain b) KB + 1] (1-cycle latency, the [Rtl.reg_init] of
    [read_data_at]); it observes the memory at global step
    [cd_ticks (ac_domain b) KB]. The value written by [a] is present at the
    next global step after the write ([write_effect_global]) and persists
    unchanged up to [cd_ticks (ac_domain b) KB]
    ([no_write_stability_global]). The domains of [a] and [b] need not be
    related — the only requirement is the global order of the two steps. *)
Theorem domain_crossing (D : Type) (m0 : mem D) (actors : list (Actor (PortOp D))) (a b : Actor (PortOp D)) (KA KB : nat) (N : nat) (v : D) :
  In a actors -> In b actors -> cd_ticks (ac_domain a) KA < cd_ticks (ac_domain b) KB ->
  po_we (ac_sig a KA) = true -> po_waddr (ac_sig a KA) = N -> po_wdata (ac_sig a KA) = v ->
  po_raddr (ac_sig b KB) = N ->
  (forall g, cd_ticks (ac_domain a) KA < g -> g < cd_ticks (ac_domain b) KB -> no_actor_writes_N D actors g N) ->
  no_conflict_at D actors a (cd_ticks (ac_domain a) KA) N ->
  read_data_at D m0 actors b (cd_ticks (ac_domain b) KB + 1) = Some v.
Proof.
  intros HinHa HinHb HgAgB Hwe Hwa Hwd Hraddr Hnw Hnc.
  set (gA := cd_ticks (ac_domain a) KA).
  set (gB := cd_ticks (ac_domain b) KB).
  (* [read_data_at ... (gB + 1)] = [read_data_at ... (S gB)] = [sample gB] =
     [Some (mem_at_global ... gB N)]: [b] ticks at [gB] (at local cycle [KB]),
     and the read addresses [N]. [Nat.add_comm] turns [gB + 1] into [1 + gB]
     (= [S gB]), so the [reg_init] of [read_data_at] reduces to the sample at
     [gB] (1-cycle latency); [actor_at] is unfolded so the [cd_local_at]
     rewrite can fire. *)
  rewrite Nat.add_comm.
  change (match actor_at b gB with
          | Some op => Some (mem_at_global D m0 actors gB (po_raddr op))
          | None => None
          end = Some v).
  unfold actor_at.
  assert (HlocB : cd_local_at (ac_domain b) gB = Some KB) by now (apply (proj2 (cd_local_at_spec (ac_domain b) gB KB)); reflexivity).
  rewrite HlocB.
  simpl.
  rewrite Hraddr.
  (* [mem_at_global ... gB N = mem_at_global ... (gA + 1) N] by
     [no_write_stability_global] (re-ranged no-write hypothesis). *)
  assert (HgA1gB : gA + 1 <= gB) by lia.
  assert (Hnw' : forall g, gA + 1 <= g -> g < gB -> no_actor_writes_N D actors g N).
  { intros g Hg HgB.
    apply Hnw.
    - lia.
    - assumption. }
  rewrite (no_write_stability_global D m0 actors (gA + 1) gB N HgA1gB Hnw').
  (* [mem_at_global ... (gA + 1) N = v] by [write_effect_global] (writer
     [a]). *)
  change (Some (mem_at_global D m0 actors (cd_ticks (ac_domain a) KA + 1) N) = Some v).
  rewrite (write_effect_global D m0 actors a KA N v HinHa Hwe Hwa Hwd Hnc).
  reflexivity.
Qed.

(** The **preservation result** (headline): *each port may be configured with
    its own clock domain and all correctness properties are preserved.*

    Contract: let actor A be port [opA] on clock domain [DA] and actor B be
    port [opB] on clock domain [DB] (the two-actor configuration
    [mkActor DA opA :: mkActor DB opB :: nil]). If the global order is
    respected ([cd_ticks DA KA < cd_ticks DB KB]), A's operation at local
    cycle [KA] writes [v] to [N] ([po_we (opA KA) = true],
    [po_waddr (opA KA) = N], [po_wdata (opA KA) = v]), B's read at local cycle
    [KB] addresses [N] ([po_raddr (opB KB) = N]), no actor overwrites [N] in
    the global steps strictly between [cd_ticks DA KA] and [cd_ticks DB KB],
    and no other actor writes [N] at global step [cd_ticks DA KA], then the
    read data for B at global step [cd_ticks DB KB + 1] is [v]:
    [read_data_at D m0 (mkActor DA opA :: mkActor DB opB :: nil)
    (mkActor DB opB) (cd_ticks DB KB + 1) = Some v].

    This is [domain_crossing] instantiated to the two-actor configuration with
    the two clock domains **explicit**. Crucially, [DA] and [DB] are
    **arbitrary** [ClockDomain]s (free parameters of the theorem): the result
    holds for **any** relative frequencies and phases of the two domains —
    this is the "independent clock domains preserve all correctness
    properties" claim. *)
Theorem preservation (D : Type) (m0 : mem D) (DA DB : ClockDomain) (opA opB : nat -> PortOp D) (KA KB : nat) (N : nat) (v : D) :
  cd_ticks DA KA < cd_ticks DB KB -> po_we (opA KA) = true -> po_waddr (opA KA) = N -> po_wdata (opA KA) = v ->
  po_raddr (opB KB) = N ->
  (forall g, cd_ticks DA KA < g -> g < cd_ticks DB KB -> no_actor_writes_N D (mkActor DA opA :: mkActor DB opB :: nil) g N) ->
  no_conflict_at D (mkActor DA opA :: mkActor DB opB :: nil) (mkActor DA opA) (cd_ticks DA KA) N ->
  read_data_at D m0 (mkActor DA opA :: mkActor DB opB :: nil) (mkActor DB opB) (cd_ticks DB KB + 1) = Some v.
Proof.
  set (actors := mkActor DA opA :: mkActor DB opB :: nil).
  intros HgAgB Hwe Hwa Hwd Hraddr Hnw Hnc.
  apply (domain_crossing D m0 actors (mkActor DA opA) (mkActor DB opB) KA KB N v).
  { (* [mkActor DA opA] is the head of [actors]. *)
    now (unfold actors; left; reflexivity). }
  { (* [mkActor DB opB] is the second element of [actors]. *)
    now (unfold actors; right; left; reflexivity). }
  { assumption. }
  { assumption. }
  { assumption. }
  { assumption. }
  { assumption. }
  { assumption. }
  { assumption. }
Qed.
