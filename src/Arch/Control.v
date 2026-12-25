(**
 * Control — the control layer of the co-processor.
 *
 * This is the **control layer** module of the [Arch] layer: it models the
 * co-processor's control logic — the active-pairs stack (push/pop at the head,
 * with a reserved head cell) and the status region (the co-processor's result
 * state). It builds on [LamaGraph.Arch.Memory] (the memory layout) and
 * [LamaGraph.Arch.Bram] (the BRAM abstraction), and **never on [INet]** (the
 * dependency direction is acyclic and points downward).
 *
 * **This module contributes the active-pairs stack behavior** — the [ap_push]
 * and [ap_pop] operations on the active-pairs region, together with their
 * soundness, OOM, and height-invariant-preservation properties — **and the
 * status region** — the [status] and [err_code] definitions, together with
 * their pairwise-distinctness properties.
 *
 * **Design decisions** (recorded here because the rendered code is the
 * specification):
 * * **(a) Active-pairs stack over words [1, ap_depth).** The active-pairs
 *   region is a **LIFO stack** over the words [1 .. ap_depth L - 1]. Word 0 is
 *   a **reserved head cell** that is **excluded** from the stack (it is not a
 *   stack slot). The stack's **capacity** is the number of usable words,
 *   [ap_capacity L = ap_depth L - 1] (see [LamaGraph.Arch.Memory.ap_capacity]).
 *   The current **stack height** is the field [ap_height M] of the
 *   [LamaGraph.Arch.Memory.Memory] bundle (the number of records currently on
 *   the stack).
 * * **(b) Push and pop.** [ap_push M c] writes the active-pair record [c] to
 *   the next free word [ap_height M + 1] and increments the height; it returns
 *   [None] (the OOM_AP signal) when the stack is full (detected by
 *   [LamaGraph.Arch.Memory.oom_ap]). [ap_pop M] reads the top word
 *   [ap_height M] and decrements the height; it returns [None] when the stack
 *   is empty. Neither operation writes to the reserved head word 0.
 * * **(c) Height invariant.** The height invariant
 *   [LamaGraph.Arch.Memory.ap_height_sane M] ([ap_height M <= ap_capacity L])
 *   is preserved by both [ap_push] and [ap_pop].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.micromega.Lia.
Require Import Bram.
Require Import Memory.

(* [Stdlib.Arith.PeanoNat] opens [nat_scope], and [Stdlib.micromega.Lia] opens
   [Z_scope]. We reopen [nat_scope] explicitly, *after* the imports, so that the
   scope handling is self-documenting and consistent with the sibling [Arch]
   modules: the infix operators denote natural-number operations throughout
   this module (later-opened scopes win, so the final [Open Scope nat_scope]
   keeps them as natural-number operations despite [Z_scope] being open). The
   [lia] tactic discharges the small linear-arithmetic obligations in the
   proofs below. *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Active-pairs stack *)

(** This section implements the **active-pairs stack** behavior: the
    [ap_push] and [ap_pop] operations on the active-pairs region, together
    with their soundness, OOM, and height-invariant-preservation properties.

    **The active-pairs region.** The active-pairs region is a **LIFO stack**
    of active-pair records ([LamaGraph.Arch.Memory.ap_cell]) over the words
    [1 .. ap_depth L - 1]. Word 0 is a **reserved head cell** that is
    **excluded** from the stack (it is not a stack slot). The stack's
    **capacity** is the number of usable words, [ap_capacity L = ap_depth L -
    1] (see [LamaGraph.Arch.Memory.ap_capacity]). The current **stack height**
    is the field [ap_height M] of the [LamaGraph.Arch.Memory.Memory] bundle
    (the number of records currently on the stack).

    **Push** ([ap_push]). [ap_push M c] writes the active-pair record [c] to
    the next free word [ap_height M + 1] and increments the height to
    [ap_height M + 1]. It returns [None] (the OOM_AP signal) when the stack is
    full (detected by [LamaGraph.Arch.Memory.oom_ap], which is [true] exactly
    when [ap_height M = ap_capacity L]).

    **Pop** ([ap_pop]). [ap_pop M] reads the top word [ap_height M] (the
    active-pair record at the current height) and decrements the height to
    [ap_height M - 1]. It returns [None] when the stack is empty
    ([ap_height M = 0]). Pop does **not** write to the active-pairs region —
    it only reads the top word and updates the height.

    **Height invariant** ([ap_height_sane]). The height invariant
    [LamaGraph.Arch.Memory.ap_height_sane M] ([ap_height M <= ap_capacity L])
    is preserved by both [ap_push] and [ap_pop].

    **Reserved head cell.** Neither [ap_push] nor [ap_pop] writes to the
    reserved head word 0: [ap_push] writes to word [ap_height M + 1 >= 1], and
    [ap_pop] does not write to the region at all. *)

(** [ap_push M c] **pushes** the active-pair record [c] onto the active-pairs
    stack of [M]: it writes [c] to the next free word [ap_height M + 1] and
    increments the height to [ap_height M + 1]. It returns [None] (the OOM_AP
    signal) when the stack is full (i.e. when
    [LamaGraph.Arch.Memory.oom_ap M = true], equivalently
    [LamaGraph.Arch.Memory.ap_full M]). On success it returns [Some M'] where
    [M'] is [M] with [c] stored at word [ap_height M + 1] and the height
    incremented. *)
Definition ap_push {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) : option (Memory P L) :=
  if oom_ap M then None
  else Some (mkMemory (mem_in M) (mem_update (ap_cell P) (mem_ap M) (ap_height M + 1) c) (mem_wires M) (mem_types M)
                     (in_alloc M) (in_free M) (wires_free M) (types_free M) (ap_height M + 1)).

(** [ap_pop M] **pops** the top active-pair record off the active-pairs stack
    of [M]: it reads the top word [ap_height M] (the record at the current
    height) and decrements the height to [ap_height M - 1]. It returns [None]
    when the stack is empty ([ap_height M = 0]). On success it returns
    [Some (c, M')] where [c] is the popped record and [M'] is [M] with the
    height decremented. Pop does **not** write to the active-pairs region —
    it only reads the top word and updates the height. *)
Definition ap_pop {P : EncParams} {L : Layout} (M : Memory P L) : option (ap_cell P * Memory P L) :=
  if Nat.eqb (ap_height M) 0 then None
  else Some ((mem_ap M) (ap_height M), mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M)
                     (in_alloc M) (in_free M) (wires_free M) (types_free M) (ap_height M - 1)).

(**************************************************************************)
(** ** Properties of the active-pairs stack *)

(** [ap_push_oom]: [ap_push M c] returns [None] **iff** the stack is full
    ([LamaGraph.Arch.Memory.ap_full M] — the height reaches the capacity).
    This is the OOM_AP property: push halts exactly when the stack is full. *)
Lemma ap_push_oom {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) :
  ap_push M c = None <-> ap_full M.
Proof.
  split.
  - (* Forward: [ap_push M c = None] implies the stack is full. *)
    intros Hnone.
    unfold ap_push in Hnone.
    destruct (oom_ap M) eqn:Hoom.
    { (* [oom_ap M = true]: [ap_push M c = None]; the stack is full. *)
      simpl in Hnone.
      apply (proj1 (oom_ap_iff_full M)) in Hoom.
      exact Hoom. }
    { (* [oom_ap M = false]: [ap_push M c = Some _], contradicting [None]. *)
      simpl in Hnone.
      discriminate Hnone. }
  - (* Backward: the stack is full implies [ap_push M c = None]. *)
    intros Hfull.
    unfold ap_push.
    destruct (oom_ap M) eqn:Hoom.
    { (* [oom_ap M = true]: [ap_push M c = None]. *)
      simpl.
      reflexivity. }
    { (* [oom_ap M = false]: [ap_full M] implies [oom_ap M = true],
         contradicting [Hoom]. *)
      apply (proj2 (oom_ap_iff_full M)) in Hfull.
      rewrite Hfull in Hoom.
      discriminate Hoom. }
Qed.

(** [ap_push_sound]: if [ap_push M c = Some M'], then the pushed record [c]
    is at the new top word [ap_height M + 1], the height is incremented to
    [ap_height M + 1], and **only** that word changed (every other word is
    unchanged). This is the soundness property of push. *)
Lemma ap_push_sound {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_push M c = Some M' ->
  ap_height M' = ap_height M + 1
  /\ (mem_ap M') (ap_height M + 1) = c
  /\ forall w, w <> ap_height M + 1 -> (mem_ap M') w = (mem_ap M) w.
Proof.
  intro Hsome.
  unfold ap_push in Hsome.
  destruct (oom_ap M) eqn:Hoom.
  { (* [oom_ap M = true]: [ap_push M c = None], contradicting [Some M']. *)
    simpl in Hsome.
    discriminate Hsome. }
  { (* [oom_ap M = false]: [ap_push M c = Some (mkMemory ...)]. *)
    simpl in Hsome.
    inversion Hsome.
    subst M'.
    split.
    { (* [ap_height M' = ap_height M + 1]. *)
      reflexivity. }
    { split.
      { (* [(mem_ap M') (ap_height M + 1) = c]. [unfold mem_update] is
           needed because [simpl] alone does not delta-reduce [mem_update]
           (its body is a lambda with an [if]), so the [Nat.eqb] test would
           never appear in the goal for [rewrite]. *)
        unfold mem_update.
        simpl.
        assert (Heq : Nat.eqb (ap_height M + 1) (ap_height M + 1) = true).
        { apply (proj2 (Nat.eqb_eq _ _)).
          reflexivity. }
        rewrite Heq.
        reflexivity. }
      { (* [forall w, w <> ap_height M + 1 -> (mem_ap M') w = (mem_ap M) w]. *)
        intros w Hw.
        unfold mem_update.
        simpl.
        destruct (Nat.eqb w (ap_height M + 1)) eqn:Hb.
        { (* [Nat.eqb w (ap_height M + 1) = true]: [w = ap_height M + 1],
             contradicting [Hw]. *)
          exfalso.
          apply Hw.
          apply (proj1 (Nat.eqb_eq _ _)) in Hb.
          assumption. }
        { (* [Nat.eqb w (ap_height M + 1) = false]: the update is a no-op at
             [w]. *)
          reflexivity. } } } }
Qed.

(** [ap_pop_sound]: if [ap_pop M = Some (c, M')], then the stack was
    non-empty ([ap_height M > 0]), the height is decremented to
    [ap_height M - 1], and the popped record [c] is the old top word
    [(mem_ap M) (ap_height M)]. This is the soundness property of pop. *)
Lemma ap_pop_sound {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_pop M = Some (c, M') ->
  ap_height M > 0 /\ ap_height M' = ap_height M - 1 /\ c = (mem_ap M) (ap_height M).
Proof.
  intro Hsome.
  unfold ap_pop in Hsome.
  destruct (Nat.eqb (ap_height M) 0) eqn:Hh0.
  { (* [Nat.eqb (ap_height M) 0 = true]: [ap_height M = 0], [ap_pop M = None]. *)
    simpl in Hsome.
    discriminate Hsome. }
  { (* [Nat.eqb (ap_height M) 0 = false]: [ap_height M > 0]. [injection]
       on [Some (a, b) = Some (c, M')] yields [Hpair : a = c] and rewrites
       [Hsome] to [b = M']; [subst M'] then discharges the record equality. *)
    simpl in Hsome.
    injection Hsome as Hpair.
    subst M'.
    split.
    { (* [ap_height M > 0]: from [Hh0] ([Nat.eqb (ap_height M) 0 = false]),
         the height is nonzero. *)
      assert (Hne : ap_height M <> 0).
      { intro Heq0.
        rewrite Heq0 in Hh0.
        simpl in Hh0.
        discriminate Hh0. }
      lia. }
    { split.
      { (* [ap_height M' = ap_height M - 1]. *)
        reflexivity. }
      { (* [c = (mem_ap M) (ap_height M)]: [Hpair] gives the converse. *)
        exact (eq_sym Hpair). } } }
Qed.

(** [ap_push_pop_cancel]: pushing then popping restores the height and returns
    the pushed record (LIFO). If the stack is sane, [ap_push M c = Some M1],
    and [ap_pop M1 = Some (c', M2)], then [c' = c] and [ap_height M2 =
    ap_height M]. *)
Lemma ap_push_pop_cancel {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P)
    (M1 M2 : Memory P L) (c' : ap_cell P) :
  ap_height_sane M -> ap_push M c = Some M1 -> ap_pop M1 = Some (c', M2) ->
  c' = c /\ ap_height M2 = ap_height M.
Proof.
  intros Hsane Hpush Hpop.
  pose proof (ap_push_sound M c M1 Hpush) as Hps.
  destruct Hps as [Hh1 [Hcell _]].
  pose proof (ap_pop_sound M1 c' M2 Hpop) as Hps2.
  destruct Hps2 as [_ [Hh2 Hc']].
  split.
  { (* [c' = c]: [c' = (mem_ap M1) (ap_height M1) = (mem_ap M1) (ap_height M +
        1) = c]. *)
    rewrite Hc'.
    rewrite Hh1.
    exact Hcell. }
  { (* [ap_height M2 = ap_height M]: [ap_height M2 = ap_height M1 - 1 =
        (ap_height M + 1) - 1 = ap_height M]. *)
    rewrite Hh2.
    rewrite Hh1.
    lia. }
Qed.

(** [ap_push_pres_sane]: a successful push preserves the height invariant. If
    the stack is sane and [ap_push M c = Some M'], then [M'] is sane
    ([ap_height M' <= ap_capacity L]). The push increments the height by one,
    and the success of the push (the stack was not full) ensures the new height
    stays within the capacity. *)
Lemma ap_push_pres_sane {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_height_sane M -> ap_push M c = Some M' -> ap_height_sane M'.
Proof.
  intros Hsane Hpush.
  unfold ap_height_sane in Hsane.
  pose proof (ap_push_sound M c M' Hpush) as Hps.
  destruct Hps as [Hh _].
  unfold ap_height_sane.
  rewrite Hh.
  (* Goal: [ap_height M + 1 <= ap_capacity L]. From [Hsane]
     ([ap_height M <= ap_capacity L]) and the fact that the push succeeded
     (the stack was not full, so [ap_height M <> ap_capacity L]). *)
  assert (Hne : ap_height M <> ap_capacity L).
  { intro Heqcap.
    unfold ap_push in Hpush.
    destruct (oom_ap M) eqn:Hoom.
    { (* [oom_ap M = true]: [ap_push M c = None], contradicting [Some M']. *)
      discriminate Hpush. }
    { (* [oom_ap M = false]: with [ap_height M = ap_capacity L], the OOM
         test would be [true], contradicting [Hoom]. *)
      unfold oom_ap in Hoom.
      assert (Htrue : Nat.eqb (ap_height M) (ap_capacity L) = true).
      { apply (proj2 (Nat.eqb_eq (ap_height M) (ap_capacity L))).
        exact Heqcap. }
      rewrite Htrue in Hoom.
      discriminate Hoom. } }
  lia.
Qed.

(** [ap_pop_pres_sane]: a successful pop preserves the height invariant. If the
    stack is sane and [ap_pop M = Some (c, M')], then [M'] is sane
    ([ap_height M' <= ap_capacity L]). The pop decrements the height by one, so
    the new height is at most the old height, which was within the capacity. *)
Lemma ap_pop_pres_sane {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_height_sane M -> ap_pop M = Some (c, M') -> ap_height_sane M'.
Proof.
  intros Hsane Hpop.
  unfold ap_height_sane in Hsane.
  pose proof (ap_pop_sound M c M' Hpop) as Hps.
  destruct Hps as [_ [Hh _]].
  unfold ap_height_sane.
  rewrite Hh.
  (* Goal: [ap_height M - 1 <= ap_capacity L]. Since [ap_height M - 1 <=
     ap_height M] and [ap_height M <= ap_capacity L]. *)
  lia.
Qed.

(** [ap_push_head_reserved]: a successful push does not write to the reserved
    head word 0. If [ap_push M c = Some M'], then the reserved head word is
    unchanged: [(mem_ap M') 0 = (mem_ap M) 0]. This holds because [ap_push]
    writes to word [ap_height M + 1 >= 1], never to word 0. (Pop does not write
    to the region at all, so the reserved head word is trivially unchanged by
    pop as well.) *)
Lemma ap_push_head_reserved {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_push M c = Some M' -> (mem_ap M') 0 = (mem_ap M) 0.
Proof.
  intro Hsome.
  pose proof (ap_push_sound M c M' Hsome) as Hps.
  destruct Hps as [_ [ _ Hrest ]].
  (* [Hrest : forall w, w <> ap_height M + 1 -> (mem_ap M') w = (mem_ap M) w].
     Apply it at [w = 0]; [0 <> ap_height M + 1] since [ap_height M + 1 >= 1]. *)
  apply (Hrest 0).
  lia.
Qed.

(**************************************************************************)
(** ** Status region *)

(** This section defines the **status region** — the co-processor's result
    state — as a **logical** value: the [status] inductive (three states) and
    the [err_code] inductive (four error codes, one per memory region).

    **Where the status lives.** The status is stored in the **status region**,
    the reserved word prefix [0 .. status_words-1] of the IN region (the
    [status_words L] field of [LamaGraph.Arch.Memory.Layout]; the agent area is
    the remaining word range [status_words L .. in_depth L - 1]). This reserved
    prefix is part of the memory layout (B1); the status region is where the
    control logic records the co-processor's result.

    **Logical status, physical encoding deferred.** This subtask defines the
    *logical* status ([status P]) and the four error codes ([err_code]). The
    *physical encoding* of the logical status into the status-region words
    (and its decoding) is **deferred to the converter (B4)**, which owns the
    word-level encoding. This subtask establishes the logical status and the
    fact that it lives in the status region.

    **The three states** ([status P]). The status is parameterized by the
    encoding parameters [P : EncParams] (which determine the bit widths of the
    root-node address and the wires-list start); the three states are:
    * [st_in_progress P n] — the reduction is **in progress**; [n] is the
      reduction count (the number of reductions performed so far).
    * [st_failed P e n] — the reduction **failed** with error code [e]; [n] is
      the reduction count at failure.
    * [st_succeeded P root wires_start iso_start] — the reduction
      **succeeded**; [root] is the root-node address, [wires_start] is the
      wires-list start ([Some s] if wires exist, [None] if no wires), and
      [iso_start] is the isolated-nodes start (a handle to the isolated-nodes
      area, which reuses the types region — see below).

    **The four error codes** ([err_code]). One per memory region, naming the
    region that ran out of space:
    * [OOM_IN] — the IN region (the agent area) is full;
    * [OOM_AP] — the active-pairs stack is full;
    * [OOM_WIRES] — the wires region is full;
    * [OOM_TYPES] — the types region is full.

    **The isolated-nodes area reuses the types region.** The [st_succeeded]
    state's [iso_start] is a handle to the **isolated-nodes area**, which
    **reuses the isolated-agent-types region** (the types region, B1): that
    region already holds the final net's isolated agents' (address, type)
    entries, so it doubles as the isolated-nodes area. The final net may
    contain several isolated nodes, none reachable from the root via port
    fields, so the decoder needs this handle to enumerate them. The decoder
    enumerates the isolated nodes by **scanning the allocated type slots**
    (those slots not in [LamaGraph.Arch.Memory.types_free]); no reorganization
    of the types region is needed (the [LamaGraph.Arch.Memory.Memory] bundle
    already carries [types_free]). *)

(** [err_code] is the **error code** of a failed reduction: one constructor
    per memory region, naming the region that ran out of space.
    * [OOM_IN] — the IN region (the agent area) is full;
    * [OOM_AP] — the active-pairs stack is full;
    * [OOM_WIRES] — the wires region is full;
    * [OOM_TYPES] — the types region is full. *)
Inductive err_code : Type :=
    | OOM_IN
    | OOM_AP
    | OOM_WIRES
    | OOM_TYPES.

(** [status P] is the **logical status** of the co-processor's reduction,
    parameterized by the encoding parameters [P : EncParams] (which determine
    the bit widths of the root-node address and the wires-list start). It has
    three states:
    * [st_in_progress P n] — the reduction is in progress; [n] is the
      reduction count;
    * [st_failed P e n] — the reduction failed with error code [e]; [n] is the
      reduction count at failure;
    * [st_succeeded P root wires_start iso_start] — the reduction succeeded;
      [root] is the root-node address, [wires_start] is the wires-list start
      ([Some s] if wires exist, [None] if no wires), and [iso_start] is the
      isolated-nodes start (a handle to the isolated-nodes area, which reuses
      the types region).

    The constructors carry the encoding-parameter [P] as an **explicit**
    argument (inductive parameters are explicit in the constructors in this
    toolchain).

    The status is stored in the **status region** (the reserved word prefix
    [0 .. status_words-1] of the IN region, reserved by B1). The *physical
    encoding* of this logical status into the status-region words (and its
    decoding) is **deferred to the converter (B4)**. *)
Inductive status (P : EncParams) : Type :=
    | st_in_progress : nat -> status P
    | st_failed : err_code -> nat -> status P
    | st_succeeded : nat -> option nat -> nat -> status P.

(**************************************************************************)
(** ** Properties of the status region *)

(** [err_code_distinct]: the four error codes are **pairwise distinct** — no
    two of [OOM_IN], [OOM_AP], [OOM_WIRES], [OOM_TYPES] are equal. This is the
    injectivity of the [err_code] constructors: a failed reduction's error code
    names exactly one region. *)
Lemma err_code_distinct :
  OOM_IN <> OOM_AP /\ OOM_IN <> OOM_WIRES /\ OOM_IN <> OOM_TYPES
  /\ OOM_AP <> OOM_WIRES /\ OOM_AP <> OOM_TYPES /\ OOM_WIRES <> OOM_TYPES.
Proof.
  repeat split.
  - intros H. discriminate H.
  - intros H. discriminate H.
  - intros H. discriminate H.
  - intros H. discriminate H.
  - intros H. discriminate H.
  - intros H. discriminate H.
Qed.

(** [status_states_distinct]: the three status states are **pairwise
    distinct** — an [st_in_progress] status is never equal to an [st_failed]
    or [st_succeeded] status, and an [st_failed] status is never equal to an
    [st_succeeded] status. This is the injectivity of the [status]
    constructors: the three states of the co-processor's result are mutually
    exclusive. *)
Lemma status_states_distinct {P : EncParams} :
    (forall n e n', st_in_progress P n <> st_failed P e n')
    /\ (forall n root ws iso, st_in_progress P n <> st_succeeded P root ws iso)
    /\ (forall e n root ws iso, st_failed P e n <> st_succeeded P root ws iso).
Proof.
  split.
  - intros n e n' H. discriminate H.
  - split.
    + intros n root ws iso H. discriminate H.
    + intros e n root ws iso H. discriminate H.
Qed.
