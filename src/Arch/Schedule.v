(**
 * Schedule — the cycle timing of the reducer step.
 *
 * This is the **cycle timing** module of the [Arch] layer. It maps the
 * reducer step's **local phases** to the **global** cycle timeline. A step
 * (one rule application) proceeds through five local phases (load pair, load
 * agents, apply rule, write result, update stack); each phase performs a
 * (possibly empty) set of transfers, and each transfer takes a number of
 * cycles ([transfer_cycles], B2). The **local cycles** of a phase are the sum
 * of the cycle costs of that phase's transfers, and the **global start cycle**
 * of a phase is the cumulative sum of the preceding phases' local cycles.
 *
 * This module **reuses** [LamaGraph.Arch.ClockDomain] to embed the local
 * transfer cycles into the global timeline: the step's transfers form a
 * strictly-increasing clock domain ([step_dom]), because every transfer takes
 * at least two cycles. The phase-to-global-cycle map ([step_schedule]) is tied
 * to that clock domain by [step_schedule_at] (a phase's global start cycle is
 * the clock domain's tick at the phase's first transfer).
 *
 * **Design decision** (recorded here because the rendered code is the
 * specification): the clock domain is over the **transfer timeline**, not the
 * five phases. The apply-rule phase performs **no** memory transfer (a pure
 * rule-table lookup), so its local cycles are always [0]; a clock domain over
 * the five phases would therefore have two phases (apply rule and write result)
 * starting at the same global cycle, violating the strict monotonicity that
 * [ClockDomain] requires. Indexing the transfers instead (each of which takes
 * [>= 2] cycles) gives a strictly-increasing embedding, and the phases are
 * recovered from it via [phase_first_transfer_index] (the index of a phase's
 * first transfer; the transfer-free apply-rule phase shares the write-result
 * phase's first-transfer index).
 *
 * This module sits in the [Arch] layer and depends on [ClockDomain] (the
 * clock-domain abstraction) and [Datapath] (the phase/transfer definitions and
 * the cycle accounting); it never depends on [INet] except for the [Rule] /
 * [Net] shapes that name the RHS agents and wires.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Arith.Compare_dec.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import ClockDomain.
Require Import Channel.
Require Import Datapath.
Require Import Memory.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Net.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** The step phases *)

(** [step_phase] is the **local phase** of the reducer step. The five phases,
    in order, are:
    * [ph_load_pair] — pop the top active-pair record off the stack;
    * [ph_load_agents] — recover the (encoded) types of the two agents;
    * [ph_apply_rule] — decode the types and look up the rule (no transfer);
    * [ph_write_result] — write the rule's RHS agents and mint its wires;
    * [ph_update_stack] — push the new active pairs onto the stack. *)
Inductive step_phase : Type :=
  | ph_load_pair
  | ph_load_agents
  | ph_apply_rule
  | ph_write_result
  | ph_update_stack.

(**************************************************************************)
(** ** Phase transfers and local cycles *)

(** [phase_transfers cfg M c t1 t2 r ph] is the list of the **sizes** (in bits)
    of the transfers that the phase [ph] performs, in transfer order:
    * [ph_load_pair] — [ap_cell_bits P] (the popped record);
    * [ph_load_agents] — the two agent sizes ([agent_bits P k1 r1],
      [agent_bits P k2 r2]);
    * [ph_apply_rule] — [] (no transfer — a pure rule-table lookup);
    * [ph_write_result] — the RHS agent sizes ([rhs_agent_sizes P cfg r])
      followed by one [wire_entry_bits P] per RHS wire;
    * [ph_update_stack] — one [ap_cell_bits P] per new active pair.

    The five phases' transfer lists concatenate, in phase order, to exactly
    [step_transfer_sizes] (see [step_transfer_sizes_partition]). *)
Definition phase_transfers {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) (ph : step_phase) : list nat :=
  let d1 := agent_dims_default M (ap_va1 c) in
  let d2 := agent_dims_default M (ap_va2 c) in
  match ph with
  | ph_load_pair    => ap_cell_bits P :: nil
  | ph_load_agents  => agent_bits P (fst d1) (snd d1)
                       :: agent_bits P (fst d2) (snd d2)
                       :: nil
  | ph_apply_rule   => nil
  | ph_write_result => rhs_agent_sizes P cfg r
                       ++ repeat (wire_entry_bits P) (length (nt_wires (ru_rhs r)))
  | ph_update_stack => repeat (ap_cell_bits P) (length (new_active_pairs A cfg M))
  end.

(** [phase_local_cycles cfg ch M c t1 t2 r ph] is the **local cycles** of the
    phase [ph]: the sum of the cycle costs ([transfer_cycles ch]) of that
    phase's transfers ([phase_transfers]). The apply-rule phase has no
    transfers, so its local cycles are [0]. *)
Definition phase_local_cycles {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) (ph : step_phase) : nat :=
  list_sum (map (transfer_cycles ch) (phase_transfers A cfg M c t1 t2 r ph)).

(**************************************************************************)
(** ** The step schedule (phase to global start cycle) *)

(** [step_schedule cfg ch M c t1 t2 r] maps each phase to its **global start
    cycle**: the cumulative sum of the **preceding** phases' local cycles
    ([phase_local_cycles]). Concretely:
    * [ph_load_pair] — [0] (no preceding phase);
    * [ph_load_agents] — the load-pair local cycles;
    * [ph_apply_rule] — load-pair + load-agents local cycles;
    * [ph_write_result] — load-pair + load-agents + apply-rule local cycles
      (the apply-rule local cycles are [0]);
    * [ph_update_stack] — the sum of all four preceding phases' local cycles.

    Because each phase's local cycles are non-negative, the global start cycles
    are non-decreasing in phase order (see [step_schedule_monotone]), and the
    last phase's start plus its local cycles account for every cycle of the
    step (see [step_schedule_total]). The map is tied to the clock domain
    [step_dom] by [step_schedule_at]. *)
Definition step_schedule {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) : step_phase -> nat :=
  let lc := phase_local_cycles A cfg ch M c t1 t2 r in
  fun ph =>
    match ph with
    | ph_load_pair    => 0
    | ph_load_agents  => lc ph_load_pair
    | ph_apply_rule   => lc ph_load_pair + lc ph_load_agents
    | ph_write_result => lc ph_load_pair + lc ph_load_agents + lc ph_apply_rule
    | ph_update_stack => lc ph_load_pair + lc ph_load_agents + lc ph_apply_rule + lc ph_write_result
    end.

(**************************************************************************)
(** ** The transfer-timeline clock domain *)

(* [transfer_start l i] is the **prefix sum** of the cycle list [l] up to
   (but not including) index [i]: the total cycles of the first [i] transfers.
   It is [0] for [i = 0] and for an empty list, and [h + transfer_start t i']
   for [h :: t] at [S i']. For [i >= length l] it is the total [list_sum l]. *)
Fixpoint transfer_start (l : list nat) (i : nat) : nat :=
  match l with
  | nil => 0
  | h :: t => match i with
             | 0 => 0
             | S i' => h + transfer_start t i'
             end
  end.

(** [phase_first_transfer_index cfg M c t1 t2 r ph] is the index (in the full
    transfer list [step_transfer_sizes]) of the **first transfer** of the phase
    [ph]:
    * [ph_load_pair] — [0];
    * [ph_load_agents] — [1];
    * [ph_apply_rule] — [3] (no transfer of its own; it shares the write-result
      phase's first-transfer index, since it contributes [0] local cycles);
    * [ph_write_result] — [3] (the first RHS agent);
    * [ph_update_stack] — [3 + (#RHS agents) + (#RHS wires)] (the first new
      pair).

    This is the bridge between the phase view and the transfer-timeline clock
    domain: a phase's global start cycle is the clock domain's tick at this
    index (see [step_schedule_at]). *)
Definition phase_first_transfer_index {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) (ph : step_phase) : nat :=
  let nra := length (nt_agents (ru_rhs r)) in
  let nw := length (nt_wires (ru_rhs r)) in
  match ph with
  | ph_load_pair    => 0
  | ph_load_agents  => 1
  | ph_apply_rule   => 3
  | ph_write_result => 3
  | ph_update_stack => 3 + nra + nw
  end.

(* [step_dom_ticks cfg ch M c t1 t2 r i] is the global cycle at which the
   [i]-th transfer of the step begins: the prefix sum [transfer_start] of the
   cycle list up to [i], plus a tail padding [(i - min i (length l))] that is
   [0] for [i <= length l] and grows by one per step beyond it. The padding
   makes the tick function strictly increasing for **all** [i] (the raw prefix
   sum is constant for [i >= length l]), which is what [ClockDomain.cd_mono]
   requires. For the indices that [phase_first_transfer_index] produces (all
   [<= length l]) the padding is [0], so the tick is exactly the prefix sum. *)
Definition step_dom_ticks {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) (i : nat) : nat :=
  let l := step_transfer_cycle_list A cfg ch M c t1 t2 r in
  transfer_start l i + (i - min i (length l)).

(* ------------------------------------------------------------------ *)
(* Prefix-sum and list helpers (used by the clock-domain and schedule proofs) *)

(* [Forall_map_pos]: if every [f x] is positive, then every element of
   [map f l] is positive. *)
Local Lemma Forall_map_pos {A} (f : A -> nat) (l : list A) (Hf : forall x, f x > 0) :
  Forall (fun x => x > 0) (map f l).
Proof.
  induction l as [|x l IHL]; simpl.
  - constructor.
  - constructor. apply Hf. apply IHL.
Qed.

(* [list_sum_firstn_le]: the sum of a prefix is at most the sum of the whole
   list. *)
Local Lemma list_sum_firstn_le (l : list nat) (i : nat) :
  list_sum (firstn i l) <= list_sum l.
Proof.
  generalize dependent l.
  induction i as [|i IHi]; intro l; simpl.
  - lia.
  - destruct l as [|h t]; simpl.
    + lia.
    + cbn.
      assert (Hih : list_sum (firstn i t) <= list_sum t).
      { apply IHi. }
      lia.
Qed.

(* [transfer_start_sum]: the prefix sum up to [i] is the sum of the first [i]
   elements. *)
Local Lemma transfer_start_sum (l : list nat) (i : nat) :
  transfer_start l i = list_sum (firstn i l).
Proof.
  generalize dependent l.
  induction i as [|i IHi]; intro l; simpl.
  - destruct l as [|h t]; simpl.
    + reflexivity.
    + reflexivity.
  - destruct l as [|h t]; simpl.
    + reflexivity.
    + rewrite (IHi t).
      cbn.
      reflexivity.
Qed.

(* [firstn_nil]: any prefix of the empty list is empty. *)
Local Lemma firstn_nil {A} (n : nat) : firstn n (nil : list A) = nil.
Proof.
  induction n; simpl.
  - reflexivity.
  - reflexivity.
Qed.

(* [transfer_start_le_sum]: the prefix sum is at most the total sum. *)
Local Lemma transfer_start_le_sum (l : list nat) (i : nat) :
  transfer_start l i <= list_sum l.
Proof.
  rewrite transfer_start_sum.
  apply list_sum_firstn_le.
Qed.

(* [transfer_start_const]: past the end of the list, the prefix sum is the
   total. *)
Local Lemma transfer_start_const (l : list nat) (i : nat) :
  length l <= i -> transfer_start l i = list_sum l.
Proof.
  intro Hli.
  rewrite transfer_start_sum.
  assert (Hf : firstn i l = l).
  { apply firstn_all2. assumption. }
  rewrite Hf.
  reflexivity.
Qed.

(* [transfer_start_step]: stepping one index forward (within the list) adds the
   element at that position. Proved by induction on the list, avoiding the
   prefix-splitting machinery. *)
Local Lemma transfer_start_step (l : list nat) (i : nat) :
  i < length l -> transfer_start l (S i) = transfer_start l i + nth i l 0.
Proof.
  generalize dependent i.
  induction l as [|h t IHL]; intro i; simpl.
  - intro Hil. lia.
  - intro Hil.
    destruct i as [|i].
    + (* i = 0: transfer_start (h::t) 1 = h + transfer_start t 0 = h, and
         transfer_start (h::t) 0 + nth 0 (h::t) 0 = 0 + h = h. *)
      cbn.
      assert (Ht0 : transfer_start t 0 = 0).
      { cbn. destruct t. reflexivity. reflexivity. }
      rewrite Ht0.
      lia.
    + (* i = S i *)
      cbn.
      assert (Hil' : i < length t).
      { lia. }
      rewrite (IHL i Hil').
      lia.
Qed.

(* [nth_pos]: the [i]-th element of [l] is positive (when [i < length l] and
   all elements are positive). *)
Local Lemma nth_pos (l : list nat) (i : nat) (Hpos : Forall (fun x => x > 0) l) (Hil : i < length l) :
  nth i l 0 > 0.
Proof.
  rewrite (@Forall_nth nat (fun x => x > 0) l) in Hpos.
  apply Hpos.
  assumption.
Qed.

(* [transfer_start_strict]: within the list, the prefix sum is strictly
   increasing when all elements are positive. *)
Local Lemma transfer_start_strict (l : list nat) (i i' : nat)
    (Hpos : Forall (fun x => x > 0) l) (Hii' : i < i') (Hi'n : i' <= length l) :
  transfer_start l i < transfer_start l i'.
Proof.
  induction i' as [|i' IHi']; simpl.
  - lia.
  - assert (Hi'n' : i' < length l).
    { lia. }
    assert (Hstep : transfer_start l (S i') = transfer_start l i' + nth i' l 0).
    { apply transfer_start_step. assumption. }
    rewrite Hstep.
    assert (Hnpos : nth i' l 0 > 0).
    { apply nth_pos. assumption. assumption. }
    destruct (Nat.eq_dec i i') as [Heq | Hne].
    + (* i = i' *)
      subst i.
      lia.
    + (* i <> i'; with i <= i' this gives i < i' *)
      assert (Hlt : i < i').
      { lia. }
      assert (H1 : transfer_start l i < transfer_start l i').
      {
        apply IHi'.
        - assumption.
        - lia.
      }
      lia.
Qed.

(* [step_dom_mono]: the tick function [step_dom_ticks] is strictly increasing.
    Within the transfer range ([i < length l]) the strictness comes from every
    transfer taking [>= 2] cycles; at and beyond the end of the list the tail
    padding grows by one per step. *)
Local Lemma step_dom_mono {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A)
    (i i' : nat) (Hii' : i < i') :
  step_dom_ticks A cfg ch M c t1 t2 r i < step_dom_ticks A cfg ch M c t1 t2 r i'.
Proof.
  set (l := step_transfer_cycle_list A cfg ch M c t1 t2 r).
  set (n := length l).
  (* Every transfer takes [2 + data_cycles ... >= 2] cycles, so the cycle list
     is pointwise positive. *)
  assert (Hpos : Forall (fun x => x > 0) l).
  { unfold l.
    apply Forall_map_pos.
    intros x. unfold transfer_cycles, data_cycles. lia. }
  (* Rewrite each tick to the clean form [transfer_start l i + (i - min i n)];
     doing [unfold step_dom_ticks. cbn.] directly over-reduces the goal into a
     large match on [i] (it delta-reduces [transfer_start] / [map] / [min]). *)
  assert (Htick : forall j, step_dom_ticks A cfg ch M c t1 t2 r j =
                            transfer_start l j + (j - min j n)).
  {
    intro j.
    unfold step_dom_ticks, l, n.
    cbn.
    reflexivity.
  }
  rewrite (Htick i), (Htick i').
  (* Goal: transfer_start l i + (i - min i n) < transfer_start l i' + (i' - min i' n) *)
  (* [simpl] is avoided throughout: it delta-reduces [transfer_start l i] into a
     large match on [i] (since [l] is a reducible local definition), which breaks
     later unification. Instead the [min]/[-] noise is cleaned with [lia]. *)
  destruct (le_lt_dec i' n) as [Hi'n | Hnot].
  - (* i' <= n: both indices are within the list, so the padding is 0 and the
       strictness is the strict increase of the prefix sum. *)
    assert (Hin : i < n). { lia. }
    assert (Hmin_i : min i n = i). { apply min_l. lia. }
    assert (Hmin_i' : min i' n = i'). { apply min_l. exact Hi'n. }
    rewrite Hmin_i, Hmin_i'.
    (* Goal: transfer_start l i + (i - i) < transfer_start l i' + (i' - i') *)
    assert (Hsub : i - i = 0). { lia. }
    assert (Hsub' : i' - i' = 0). { lia. }
    rewrite Hsub, Hsub'.
    (* Goal: transfer_start l i + 0 < transfer_start l i' + 0. Prove the clean
       inequality and let [lia] absorb the convertible [+ 0]. *)
    assert (Hstrict : transfer_start l i < transfer_start l i').
    {
      apply transfer_start_strict.
      - assumption.
      - assumption.
      - assumption.
    }
    lia.
  - (* i' > n: the [i']-th tick is [list_sum l + (i' - n)]. *)
    assert (Hmin_i' : min i' n = n). { apply min_r. lia. }
    assert (Hconst_i' : transfer_start l i' = list_sum l).
    { apply transfer_start_const. lia. }
    rewrite Hconst_i', Hmin_i'.
    (* Goal: transfer_start l i + (i - min i n) < list_sum l + (i' - n) *)
    destruct (le_lt_dec i n) as [Hin_n | Hnot_i].
    + (* i <= n: the [i]-th tick is [transfer_start l i] (padding 0), which is
         at most [list_sum l] < [list_sum l + (i' - n)]. *)
      assert (Hmin_i : min i n = i). { apply min_l. assumption. }
      rewrite Hmin_i.
      assert (Hsub : i - i = 0). { lia. }
      rewrite Hsub.
      (* Goal: transfer_start l i + 0 < list_sum l + (i' - n) *)
      assert (Hle : transfer_start l i <= list_sum l).
      { apply transfer_start_le_sum. }
      lia.
    + (* i > n: both ticks are [list_sum l + (index - n)], and [i - n < i' - n]. *)
      assert (Hmin_i : min i n = n). { apply min_r. lia. }
      assert (Hconst_i : transfer_start l i = list_sum l).
      { apply transfer_start_const. lia. }
      rewrite Hconst_i, Hmin_i.
      (* Goal: list_sum l + (i - n) < list_sum l + (i' - n) *)
      assert (Hsub : i - n < i' - n).
      { lia. }
      lia.
Qed.

(** [step_dom cfg ch M c t1 t2 r] is the **clock domain** of the step's
    transfers: a strictly-increasing embedding of the transfer index into the
    global timeline, where the [i]-th transfer begins at global cycle
    [step_dom_ticks ... i] (the prefix sum of the preceding transfers' cycle
    costs). See the module header for why the domain is over the transfers
    (not the five phases). *)
Definition step_dom {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) : ClockDomain :=
  mkClockDomain (step_dom_ticks A cfg ch M c t1 t2 r) (step_dom_mono A cfg ch M c t1 t2 r).

(**************************************************************************)
(** ** Phase-to-global-cycle lemmas *)

(** [phase_local_cycles_nonneg]: each phase's local cycles are non-negative
    (a sum of cycle costs, each a [nat]). *)
Lemma phase_local_cycles_nonneg {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) (ph : step_phase) :
  phase_local_cycles A cfg ch M c t1 t2 r ph >= 0.
Proof.
  apply Nat.le_0_l.
Qed.

(** [step_schedule_monotone]: the global start cycles are non-decreasing in
    phase order (each phase's local cycles are non-negative, so the cumulative
    sum never decreases). *)
Lemma step_schedule_monotone {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) :
  step_schedule A cfg ch M c t1 t2 r ph_load_pair
    <= step_schedule A cfg ch M c t1 t2 r ph_load_agents
  /\ step_schedule A cfg ch M c t1 t2 r ph_load_agents
    <= step_schedule A cfg ch M c t1 t2 r ph_apply_rule
  /\ step_schedule A cfg ch M c t1 t2 r ph_apply_rule
    <= step_schedule A cfg ch M c t1 t2 r ph_write_result
  /\ step_schedule A cfg ch M c t1 t2 r ph_write_result
    <= step_schedule A cfg ch M c t1 t2 r ph_update_stack.
Proof.
  set (lc := phase_local_cycles A cfg ch M c t1 t2 r).
  unfold step_schedule.
  cbn.
  repeat split.
  - lia.
  - lia.
  - lia.
  - lia.
Qed.

(* [list_sum_map_app]: the sum of [map f] over a concatenation splits over the
   concatenation. *)
Local Lemma list_sum_map_app {A} (f : A -> nat) (l1 l2 : list A) :
  list_sum (map f (l1 ++ l2)) = list_sum (map f l1) + list_sum (map f l2).
Proof.
  rewrite map_app, list_sum_app.
  reflexivity.
Qed.

(* [step_transfer_sizes_partition]: the full transfer-size list is the
   concatenation, in phase order, of the five phases' transfer lists. *)
Local Lemma step_transfer_sizes_partition {P : EncParams} {L : Layout} (A : Type)
    (cfg : ReducerCfg A) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) :
  step_transfer_sizes A cfg M c t1 t2 r
    = phase_transfers A cfg M c t1 t2 r ph_load_pair
      ++ phase_transfers A cfg M c t1 t2 r ph_load_agents
      ++ phase_transfers A cfg M c t1 t2 r ph_apply_rule
      ++ phase_transfers A cfg M c t1 t2 r ph_write_result
      ++ phase_transfers A cfg M c t1 t2 r ph_update_stack.
Proof.
  unfold step_transfer_sizes, phase_transfers.
  cbn.
  (* The two sides differ only in the associativity of [++] in the tail. *)
  rewrite app_assoc.
  reflexivity.
Qed.

(** [step_schedule_total]: the last phase's global start cycle plus its local
    cycles equals the step's total cycle count ([step_cycles]) — the schedule
    accounts for every cycle of the step. *)
Lemma step_schedule_total {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) :
  step_schedule A cfg ch M c t1 t2 r ph_update_stack
    + phase_local_cycles A cfg ch M c t1 t2 r ph_update_stack
  = step_cycles A cfg ch M c t1 t2 r.
Proof.
  set (tc := transfer_cycles ch).
  set (lc := phase_local_cycles A cfg ch M c t1 t2 r).
  (* LHS: [step_schedule ... ph_update_stack] is the sum of the four preceding
     phases' local cycles. Proven in a small goal where [cbn] over-reduction is
     harmless. *)
  assert (Hsched : step_schedule A cfg ch M c t1 t2 r ph_update_stack
                   = lc ph_load_pair + lc ph_load_agents + lc ph_apply_rule + lc ph_write_result).
  { unfold step_schedule, lc. cbn. reflexivity. }
  rewrite Hsched.
  (* RHS: [step_cycles] is the sum of the cycle costs over the full transfer
     list, split over the phase concatenation. *)
  assert (Hcycles : step_cycles A cfg ch M c t1 t2 r
                   = list_sum (map tc (step_transfer_sizes A cfg M c t1 t2 r))).
  { unfold step_cycles, step_transfer_cycle_list, tc. reflexivity. }
  rewrite Hcycles.
  rewrite step_transfer_sizes_partition.
  repeat rewrite list_sum_map_app.
  (* Expand each [lc ph] to [list_sum (map tc (phase_transfers ... ph))]; [tc]
     stays an atom, so no [data_cycles] (division) enters the main goal, and
     both sides now share the same summands. *)
  assert (Hlc_def : forall ph, lc ph = list_sum (map tc (phase_transfers A cfg M c t1 t2 r ph))).
  { intro ph. unfold lc, phase_local_cycles, tc. reflexivity. }
  rewrite (Hlc_def ph_load_pair), (Hlc_def ph_load_agents), (Hlc_def ph_apply_rule),
          (Hlc_def ph_write_result), (Hlc_def ph_update_stack).
  lia.
Qed.

(* [step_dom_ticks_prefix]: for an index [i] within the transfer list
   ([i <= length l]), the tick is exactly the prefix sum of the first [i]
   transfers' cycle costs — the tail padding vanishes. Written at the
   [list_sum (map tc ...)] level so that [tc] (and hence [data_cycles], which
   involves division) stays an atom. *)
Local Lemma step_dom_ticks_prefix {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) (i : nat)
    (Hi : i <= length (step_transfer_cycle_list A cfg ch M c t1 t2 r)) :
  step_dom_ticks A cfg ch M c t1 t2 r i
    = list_sum (map (transfer_cycles ch) (firstn i (step_transfer_sizes A cfg M c t1 t2 r))).
Proof.
  set (l := step_transfer_cycle_list A cfg ch M c t1 t2 r).
  set (sizes := step_transfer_sizes A cfg M c t1 t2 r).
  set (tc := transfer_cycles ch).
  assert (Htick : step_dom_ticks A cfg ch M c t1 t2 r i = transfer_start l i + (i - min i (length l))).
  { unfold step_dom_ticks, l. cbn. reflexivity. }
  rewrite Htick.
  assert (Hmin : min i (length l) = i). { apply min_l. assumption. }
  rewrite Hmin.
  assert (Hsub : i - i = 0). { lia. }
  rewrite Hsub.
  rewrite transfer_start_sum.
  assert (Hl : l = map tc sizes). { unfold l, sizes, tc. reflexivity. }
  rewrite Hl.
  rewrite firstn_map.
  lia.
Qed.

(** [step_schedule_at]: a phase's global start cycle ([step_schedule]) is the
    clock domain's tick ([cd_ticks step_dom]) at the phase's first-transfer
    index ([phase_first_transfer_index]) — the connection between the phase
    view and the transfer-timeline clock domain. *)
Lemma step_schedule_at {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) (ph : step_phase) :
  step_schedule A cfg ch M c t1 t2 r ph
    = cd_ticks (step_dom A cfg ch M c t1 t2 r) (phase_first_transfer_index A cfg M c t1 t2 r ph).
Proof.
  set (pt := phase_transfers A cfg M c t1 t2 r).
  set (tc := transfer_cycles ch).
  set (lc := phase_local_cycles A cfg ch M c t1 t2 r).
  set (l := step_transfer_cycle_list A cfg ch M c t1 t2 r).
  set (sizes := step_transfer_sizes A cfg M c t1 t2 r).
  set (nra := length (nt_agents (ru_rhs r))).
  set (nw := length (nt_wires (ru_rhs r))).
  set (nnew := length (new_active_pairs A cfg M)).
  (* Length of each phase's transfer list (stated with [phase_transfers] directly
     so that [rewrite] matches the terms produced by [step_transfer_sizes_partition]). *)
  assert (Hlen_lp : length (phase_transfers A cfg M c t1 t2 r ph_load_pair) = 1).
  { cbn. reflexivity. }
  assert (Hlen_la : length (phase_transfers A cfg M c t1 t2 r ph_load_agents) = 2).
  { cbn. reflexivity. }
  assert (Hlen_ar : length (phase_transfers A cfg M c t1 t2 r ph_apply_rule) = 0).
  { cbn. reflexivity. }
  assert (Hlen_wr : length (phase_transfers A cfg M c t1 t2 r ph_write_result) = nra + nw).
  { change (length (rhs_agent_sizes P cfg r
                    ++ repeat (wire_entry_bits P) (length (nt_wires (ru_rhs r))))
             = nra + nw).
    rewrite length_app.
    assert (H1 : length (rhs_agent_sizes P cfg r) = nra).
    { unfold rhs_agent_sizes. rewrite length_map. reflexivity. }
    rewrite H1.
    assert (H2 : length (repeat (wire_entry_bits P) (length (nt_wires (ru_rhs r)))) = nw).
    { rewrite repeat_length. reflexivity. }
    rewrite H2.
    reflexivity. }
  assert (Hlen_us : length (phase_transfers A cfg M c t1 t2 r ph_update_stack) = nnew).
  { cbn. rewrite repeat_length. reflexivity. }
  (* The full transfer list is the phase concatenation; its length bounds every
     phase's first-transfer index, so the tick's tail padding vanishes. *)
  assert (Hlen_sizes : length sizes = 3 + nra + nw + nnew).
  { change (length (step_transfer_sizes A cfg M c t1 t2 r) = 3 + nra + nw + nnew).
    rewrite step_transfer_sizes_partition.
    rewrite !length_app.
    rewrite Hlen_lp, Hlen_la, Hlen_ar, Hlen_wr, Hlen_us.
    lia. }
  assert (Hlen_l : length l = 3 + nra + nw + nnew).
  { change (length (map tc sizes) = 3 + nra + nw + nnew).
    rewrite length_map.
    exact Hlen_sizes. }
  (* cd_ticks (step_dom ...) i = step_dom_ticks ... i. *)
  unfold cd_ticks, step_dom.
  simpl.
  destruct ph.
  - (* ph_load_pair: LHS = 0; RHS = tick at index 0 = 0. *)
    assert (Hpfti : phase_first_transfer_index A cfg M c t1 t2 r ph_load_pair = 0).
    { cbn. reflexivity. }
    rewrite Hpfti.
    assert (Hlhs : step_schedule A cfg ch M c t1 t2 r ph_load_pair = 0).
    { unfold step_schedule. cbn. reflexivity. }
    rewrite Hlhs.
    assert (Hrhs : step_dom_ticks A cfg ch M c t1 t2 r 0 = 0).
    { apply step_dom_ticks_prefix. lia. }
    rewrite Hrhs.
    reflexivity.
  - (* ph_load_agents: LHS = lc lp; RHS = tick at index 1. *)
    assert (Hpfti : phase_first_transfer_index A cfg M c t1 t2 r ph_load_agents = 1).
    { cbn. reflexivity. }
    rewrite Hpfti.
    assert (Hlhs : step_schedule A cfg ch M c t1 t2 r ph_load_agents = lc ph_load_pair).
    { unfold step_schedule. cbn. reflexivity. }
    rewrite Hlhs.
    assert (Hrhs : step_dom_ticks A cfg ch M c t1 t2 r 1
               = list_sum (map tc (firstn 1 sizes))).
    { apply step_dom_ticks_prefix. change (1 <= length l). rewrite Hlen_l. lia. }
    rewrite Hrhs.
    (* [firstn 1 sizes] is exactly the load-pair phase's single transfer: peel
       the phase concatenation from the back with [firstn_app] until only the
       load-pair list remains. *)
    assert (Hfirstn : firstn 1 sizes
               = phase_transfers A cfg M c t1 t2 r ph_load_pair).
    { change (firstn 1 (step_transfer_sizes A cfg M c t1 t2 r)
              = phase_transfers A cfg M c t1 t2 r ph_load_pair).
      rewrite step_transfer_sizes_partition.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      (* The peeling leaves nested differences of the individual phase
         lengths; discharge them longest-first so no rewrite cascades into a
         shorter one. *)
      assert (H4 : 1 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
             - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule)
             - length (phase_transfers A cfg M c t1 t2 r ph_write_result) = 0).
      { rewrite Hlen_lp, Hlen_la, Hlen_ar, Hlen_wr. lia. }
      rewrite H4.
      assert (H3 : 1 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
             - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule) = 0).
      { rewrite Hlen_lp, Hlen_la, Hlen_ar. lia. }
      rewrite H3.
      assert (H2 : 1 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents) = 0).
      { rewrite Hlen_lp, Hlen_la. lia. }
      rewrite H2.
      assert (H1 : firstn 1 (phase_transfers A cfg M c t1 t2 r ph_load_pair)
                 = phase_transfers A cfg M c t1 t2 r ph_load_pair).
      { apply firstn_all2. rewrite Hlen_lp. lia. }
      rewrite H1.
      rewrite firstn_0.
      rewrite firstn_0.
      rewrite firstn_0.
      rewrite firstn_0.
      repeat rewrite app_nil_r.
      reflexivity. }
    rewrite Hfirstn.
    (* [lc ph_load_pair] unfolds to the same [list_sum (map tc ...)]. *)
    reflexivity.
  - (* ph_apply_rule: LHS = lc lp + lc la; RHS = tick at index 3 (the
         apply-rule phase has no transfers of its own). *)
    assert (Hpfti : phase_first_transfer_index A cfg M c t1 t2 r ph_apply_rule = 3).
    { cbn. reflexivity. }
    rewrite Hpfti.
    assert (Hlhs : step_schedule A cfg ch M c t1 t2 r ph_apply_rule
               = lc ph_load_pair + lc ph_load_agents).
    { unfold step_schedule. cbn. reflexivity. }
    rewrite Hlhs.
    assert (Hrhs : step_dom_ticks A cfg ch M c t1 t2 r 3
               = list_sum (map tc (firstn 3 sizes))).
    { apply step_dom_ticks_prefix. change (3 <= length l). rewrite Hlen_l. lia. }
    rewrite Hrhs.
    (* [firstn 3 sizes] is the load-pair and load-agents transfers. *)
    assert (Hfirstn : firstn 3 sizes
               = phase_transfers A cfg M c t1 t2 r ph_load_pair
                 ++ phase_transfers A cfg M c t1 t2 r ph_load_agents).
    { change (firstn 3 (step_transfer_sizes A cfg M c t1 t2 r)
              = phase_transfers A cfg M c t1 t2 r ph_load_pair
                ++ phase_transfers A cfg M c t1 t2 r ph_load_agents).
      rewrite step_transfer_sizes_partition.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      (* Nested differences of the individual phase lengths; longest-first. *)
      assert (H4 : 3 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
             - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule)
             - length (phase_transfers A cfg M c t1 t2 r ph_write_result) = 0).
      { rewrite Hlen_lp, Hlen_la, Hlen_ar, Hlen_wr. lia. }
      rewrite H4.
      assert (H3 : 3 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
             - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule) = 0).
      { rewrite Hlen_lp, Hlen_la, Hlen_ar. lia. }
      rewrite H3.
      assert (H2 : firstn (3 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair))
                 (phase_transfers A cfg M c t1 t2 r ph_load_agents)
                 = phase_transfers A cfg M c t1 t2 r ph_load_agents).
      { apply firstn_all2. rewrite Hlen_lp. lia. }
      rewrite H2.
      assert (H1 : firstn 3 (phase_transfers A cfg M c t1 t2 r ph_load_pair)
                 = phase_transfers A cfg M c t1 t2 r ph_load_pair).
      { apply firstn_all2. rewrite Hlen_lp. lia. }
      rewrite H1.
      rewrite firstn_0.
      rewrite firstn_0.
      rewrite firstn_0.
      repeat rewrite app_nil_r.
      reflexivity. }
    rewrite Hfirstn.
    assert (Heq : lc ph_load_pair + lc ph_load_agents
             = list_sum (map tc (phase_transfers A cfg M c t1 t2 r ph_load_pair
                            ++ phase_transfers A cfg M c t1 t2 r ph_load_agents))).
    { unfold lc, phase_local_cycles.
      rewrite list_sum_map_app.
      reflexivity. }
    rewrite Heq.
    reflexivity.
  - (* ph_write_result: LHS = lc lp + lc la + lc ar; RHS = tick at index 3
         (shares the apply-rule phase's index; lc ar = 0). *)
    assert (Hpfti : phase_first_transfer_index A cfg M c t1 t2 r ph_write_result = 3).
    { cbn. reflexivity. }
    rewrite Hpfti.
    assert (Hlhs : step_schedule A cfg ch M c t1 t2 r ph_write_result
               = lc ph_load_pair + lc ph_load_agents + lc ph_apply_rule).
    { unfold step_schedule. cbn. reflexivity. }
    rewrite Hlhs.
    assert (Hrhs : step_dom_ticks A cfg ch M c t1 t2 r 3
               = list_sum (map tc (firstn 3 sizes))).
    { apply step_dom_ticks_prefix. change (3 <= length l). rewrite Hlen_l. lia. }
    rewrite Hrhs.
    assert (Hfirstn : firstn 3 sizes
               = phase_transfers A cfg M c t1 t2 r ph_load_pair
                 ++ phase_transfers A cfg M c t1 t2 r ph_load_agents).
    { change (firstn 3 (step_transfer_sizes A cfg M c t1 t2 r)
              = phase_transfers A cfg M c t1 t2 r ph_load_pair
                ++ phase_transfers A cfg M c t1 t2 r ph_load_agents).
      rewrite step_transfer_sizes_partition.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      (* Nested differences of the individual phase lengths; longest-first. *)
      assert (H4 : 3 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
             - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule)
             - length (phase_transfers A cfg M c t1 t2 r ph_write_result) = 0).
      { rewrite Hlen_lp, Hlen_la, Hlen_ar, Hlen_wr. lia. }
      rewrite H4.
      assert (H3 : 3 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
             - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule) = 0).
      { rewrite Hlen_lp, Hlen_la, Hlen_ar. lia. }
      rewrite H3.
      assert (H2 : firstn (3 - length (phase_transfers A cfg M c t1 t2 r ph_load_pair))
                 (phase_transfers A cfg M c t1 t2 r ph_load_agents)
                 = phase_transfers A cfg M c t1 t2 r ph_load_agents).
      { apply firstn_all2. rewrite Hlen_lp. lia. }
      rewrite H2.
      assert (H1 : firstn 3 (phase_transfers A cfg M c t1 t2 r ph_load_pair)
                 = phase_transfers A cfg M c t1 t2 r ph_load_pair).
      { apply firstn_all2. rewrite Hlen_lp. lia. }
      rewrite H1.
      rewrite firstn_0.
      rewrite firstn_0.
      rewrite firstn_0.
      repeat rewrite app_nil_r.
      reflexivity. }
    rewrite Hfirstn.
    (* The apply-rule phase has no transfers, so its local cycles are 0. *)
    assert (Har0 : lc ph_apply_rule = 0).
    { unfold lc, phase_local_cycles.
      assert (Hnil : phase_transfers A cfg M c t1 t2 r ph_apply_rule = nil).
      { cbn. reflexivity. }
      rewrite Hnil.
      cbn. reflexivity. }
    rewrite Har0.
    assert (Heq : lc ph_load_pair + lc ph_load_agents
             = list_sum (map tc (phase_transfers A cfg M c t1 t2 r ph_load_pair
                            ++ phase_transfers A cfg M c t1 t2 r ph_load_agents))).
    { unfold lc, phase_local_cycles.
      rewrite list_sum_map_app.
      reflexivity. }
    rewrite Heq.
    lia.
  - (* ph_update_stack: LHS = lc lp + lc la + lc ar + lc wr; RHS = tick at
         index 3 + nra + nw. *)
    assert (Hpfti : phase_first_transfer_index A cfg M c t1 t2 r ph_update_stack
               = 3 + nra + nw).
    { cbn. reflexivity. }
    rewrite Hpfti.
    assert (Hlhs : step_schedule A cfg ch M c t1 t2 r ph_update_stack
               = lc ph_load_pair + lc ph_load_agents + lc ph_apply_rule + lc ph_write_result).
    { unfold step_schedule. cbn. reflexivity. }
    rewrite Hlhs.
    assert (Hrhs : step_dom_ticks A cfg ch M c t1 t2 r (3 + nra + nw)
               = list_sum (map tc (firstn (3 + nra + nw) sizes))).
    { apply step_dom_ticks_prefix. change (3 + nra + nw <= length l). rewrite Hlen_l. lia. }
    rewrite Hrhs.
    (* [firstn (3 + nra + nw) sizes] is the concatenation of the first four
       phases' transfers. *)
    assert (Hfirstn : firstn (3 + nra + nw) sizes
               = phase_transfers A cfg M c t1 t2 r ph_load_pair
                 ++ phase_transfers A cfg M c t1 t2 r ph_load_agents
                 ++ phase_transfers A cfg M c t1 t2 r ph_apply_rule
                 ++ phase_transfers A cfg M c t1 t2 r ph_write_result).
    { change (firstn (3 + nra + nw) (step_transfer_sizes A cfg M c t1 t2 r)
              = phase_transfers A cfg M c t1 t2 r ph_load_pair
                ++ phase_transfers A cfg M c t1 t2 r ph_load_agents
                ++ phase_transfers A cfg M c t1 t2 r ph_apply_rule
                ++ phase_transfers A cfg M c t1 t2 r ph_write_result).
      rewrite step_transfer_sizes_partition.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      rewrite firstn_app.
      (* Nested differences of the individual phase lengths; longest-first. *)
      assert (H5 : 3 + nra + nw
             - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
             - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
             - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule)
             - length (phase_transfers A cfg M c t1 t2 r ph_write_result) = 0).
      { rewrite Hlen_lp, Hlen_la, Hlen_ar, Hlen_wr. lia. }
      rewrite H5.
      assert (H4 : firstn (3 + nra + nw
                      - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
                      - length (phase_transfers A cfg M c t1 t2 r ph_load_agents)
                      - length (phase_transfers A cfg M c t1 t2 r ph_apply_rule))
                 (phase_transfers A cfg M c t1 t2 r ph_write_result)
                 = phase_transfers A cfg M c t1 t2 r ph_write_result).
      { apply firstn_all2.
        rewrite Hlen_lp, Hlen_la, Hlen_ar, Hlen_wr.
        lia. }
      rewrite H4.
      assert (H3 : firstn (3 + nra + nw
                      - length (phase_transfers A cfg M c t1 t2 r ph_load_pair)
                      - length (phase_transfers A cfg M c t1 t2 r ph_load_agents))
                 (phase_transfers A cfg M c t1 t2 r ph_apply_rule) = nil).
      { apply firstn_nil. }
      rewrite H3.
      assert (H2 : firstn (3 + nra + nw
                      - length (phase_transfers A cfg M c t1 t2 r ph_load_pair))
                 (phase_transfers A cfg M c t1 t2 r ph_load_agents)
                 = phase_transfers A cfg M c t1 t2 r ph_load_agents).
      { apply firstn_all2.
        rewrite Hlen_lp.
        lia. }
      rewrite H2.
      assert (H1 : firstn (3 + nra + nw) (phase_transfers A cfg M c t1 t2 r ph_load_pair)
                 = phase_transfers A cfg M c t1 t2 r ph_load_pair).
      { apply firstn_all2. rewrite Hlen_lp. lia. }
      rewrite H1.
      rewrite firstn_0.
      repeat rewrite app_nil_r.
      reflexivity. }
    rewrite Hfirstn.
    assert (Heq : lc ph_load_pair + lc ph_load_agents + lc ph_apply_rule + lc ph_write_result
             = list_sum (map tc (phase_transfers A cfg M c t1 t2 r ph_load_pair
                            ++ phase_transfers A cfg M c t1 t2 r ph_load_agents
                            ++ phase_transfers A cfg M c t1 t2 r ph_apply_rule
                            ++ phase_transfers A cfg M c t1 t2 r ph_write_result))).
    { unfold lc, phase_local_cycles.
      rewrite list_sum_map_app.
      rewrite list_sum_map_app.
      rewrite list_sum_map_app.
      (* The [++] split is right-associated; re-associate to match the LHS. *)
      repeat rewrite <- Nat.add_assoc.
      reflexivity. }
    rewrite Heq.
    reflexivity.
Qed.
