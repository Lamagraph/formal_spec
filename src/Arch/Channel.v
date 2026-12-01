(**
 * Channel — the channel abstraction: the communication link between two
 * components.
 *
 * This is the **channel abstraction** module of the [Arch] layer. It models
 * the communication link between two components: a channel has a
 * **direction** (one-way, or two-way *half-duplex* — one direction at a time,
 * arbitrated by a direction control line), a **data width** (bits per cycle),
 * **connectors** (a transmitter and a receiver state machine at each end), and
 * the **transfer protocol** (assert start → drive data over
 * [ceil(size / width)] cycles → assert stop).
 *
 * This module sits in the [Arch] layer of the {@ docs/design.md} layout: it
 * depends on **Stdlib** and [Rtl] (never on [Bram], [Memory], or [INet]):
 * the channel is a standalone datapath element. The [Rtl] dependency is used
 * to express the transmitter and receiver as [Rtl.Mealy] machines and to
 * prove their cycle-accurate conformance to the transfer protocol.
 *
 * **Design decisions** (recorded here because the rendered code is the
 * specification):
 * * **(a) Direction.** A channel has a **direction**: [dir_one_way] (data
 *   flows one way) or [dir_two_way] (half-duplex — one direction at a
 *   time, arbitrated by a direction control line).
 * * **(b) Data width.** The **data width** [ch_width] is the number of data
 *   bits carried per cycle. A [size]-bit transfer takes
 *   [data_cycles size (ch_width ch) = ceil(size / ch_width)] data cycles
 *   (assuming the width is positive).
 * * **(c) Connectors.** Each end of the channel has a **connector** state
 *   machine: a **transmitter** ([tx_state]: idle → start → data → stop) that
 *   drives the data and control lines, and a **receiver** ([rx_state]: idle →
 *   data → done) that detects start/stop and captures the data. On a two-way
 *   channel each end can both transmit and receive (half-duplex).
 * * **(d) Transfer protocol.** The transfer protocol is: assert **start**
 *   (cycle 0) → drive the data over [ceil(size / width)] cycles (cycles
 *   [1 .. dc]) → assert **stop** (cycle [dc + 1]). The total cycle count is
 *   [transfer_cycles ch size = 2 + data_cycles size (ch_width ch)] (handshake
 *   overhead: start + stop, plus the data cycles).
 * * **(e) Data correctness.** The data chunks tile the bits of the value
 *   without overlap, and the receiver reconstructs the original value
 *   ([transfer_correct]).
 * * **(f) Positive width.** The data width is assumed **positive** (the
 *   degenerate [width = 0] case is not handled); lemmas that need it carry a
 *   [ch_width ch > 0] hypothesis.
 * * **(g) Channel FSMs.** The transmitter and receiver are real finite-state
 *   machines — instances of the [Rtl.Mealy] primitive — that refine the
 *   closed-form transfer protocol ([tx_signals] / [rx_reconstruct]), with
 *   proved cycle-accurate conformance ([tx_fsm_conformance] /
 *   [rx_fsm_conformance]). The cycle-alignment decision (D-cycle) and the
 *   receiver-is-Mealy decision (D-rx) are recorded in the Channel-FSMs
 *   section.
 * *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Rtl.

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
(** ** Channel *)

(** This section defines the **channel abstraction** — a communication link
    between two components. A channel is not just a width parameter: it has a
    **direction** (one-way, or two-way *half-duplex* — one direction at a
    time, arbitrated by a direction control line), a **data width** (bits per
    cycle), **connectors** (a transmitter and a receiver state machine at each
    end), and the **transfer protocol** (assert start → drive data over
    [ceil(size / width)] cycles → assert stop).

    **Direction** ([chan_dir]). [dir_one_way] (data flows one way) or
    [dir_two_way] (half-duplex — one direction at a time).

    **Data width** ([ch_width]). The number of data bits carried per cycle. A
    [size]-bit transfer takes [data_cycles size (ch_width ch) =
    ceil(size / ch_width)] data cycles (assuming the width is positive).

    **Connectors.** Each end of the channel has a **connector** state machine:
    a **transmitter** ([tx_state]: idle → start → data → stop) that drives the
    data and control lines, and a **receiver** ([rx_state]: idle → data → done)
    that detects start/stop and captures the data. On a two-way channel each
    end can both transmit and receive (half-duplex).

    **Transfer protocol.** The transfer protocol is: assert **start** (cycle
    0) → drive the data over [ceil(size / width)] cycles (cycles [1 .. dc],
    where [dc = data_cycles size (ch_width ch)]) → assert **stop** (cycle
    [dc + 1]). The total cycle count is [transfer_cycles ch size = 2 +
    data_cycles size (ch_width ch)] (handshake overhead: start + stop, plus
    the data cycles).

    **Data correctness.** The data chunks tile the bits of the value without
    overlap, and the receiver reconstructs the original value
    ([transfer_correct]).

    **Positive width.** The data width is assumed **positive** (the degenerate
    [width = 0] case is not handled); lemmas that need it carry a
    [ch_width ch > 0] hypothesis. *)

(** [chan_dir] is the **direction** of a channel: [dir_one_way] (data flows
    one way) or [dir_two_way] (half-duplex — one direction at a time,
    arbitrated by a direction control line). *)
Inductive chan_dir : Type :=
    | dir_one_way
    | dir_two_way.

(** [Channel] is a **communication link** between two components. It carries:
    * [ch_dir] — the direction (one-way / two-way half-duplex);
    * [ch_width] — the **data width** (bits/cycle). *)
Record Channel := mkChannel {
  ch_dir : chan_dir;
  ch_width : nat
}.

(** [data_cycles size width] is the **number of data cycles** for a
    [size]-bit transfer over a [width]-bit channel: [ceil(size / width)] for
    [width > 0]. A [size]-bit value is split into [data_cycles size width]
    chunks of at most [width] bits each. *)
Definition data_cycles (size width : nat) : nat := (size + width - 1) / width.

(** [transfer_cycles ch size] is the **total number of cycles** for a
    [size]-bit transfer over the channel [ch]: [2 + data_cycles size
    (ch_width ch)] — the handshake overhead (start + stop) plus the data
    cycles. *)
Definition transfer_cycles (ch : Channel) (size : nat) : nat :=
  2 + data_cycles size (ch_width ch).

(** [Signals] is the **signal bundle** driven in a cycle: the data chunk
    ([sig_data]) plus the start/stop control lines ([sig_start], [sig_stop]). *)
Record Signals := mkSignals {
  sig_data : nat;
  sig_start : bool;
  sig_stop : bool
}.

(** [tx_signals ch size v k] is the **signal bundle driven in cycle [k]** of a
    transfer of [size] bits of value [v] over the channel [ch]:
    * cycle 0 asserts **start** ([sig_start = true], [sig_stop = false]);
    * cycles [1 .. dc] drive the **data chunks** (start/stop deasserted), where
      [dc = data_cycles size (ch_width ch)];
    * cycle [dc + 1] asserts **stop** ([sig_stop = true], [sig_start = false]);
    * cycles beyond [dc + 1] are **idle** (all signals deasserted). *)
Definition tx_signals (ch : Channel) (size : nat) (v : nat) (k : nat) : Signals :=
  let w := ch_width ch in
  let dc := data_cycles size w in
  match k with
  | 0 => mkSignals 0 true false
  | S k' =>
    if k' <? dc then
      mkSignals ((v / 2 ^ (k' * w)) mod 2 ^ (min w (size - k' * w))) false false
    else if k' =? dc then
      mkSignals 0 false true
    else
      mkSignals 0 false false
    end.

(** [rx_reconstruct_rec w size v k] is the **value reconstructed by the
    receiver** from the data chunks, accumulated over [k] data cycles: it
    collects the low [min size (k * w)] bits of [v]. *)
Fixpoint rx_reconstruct_rec (w size : nat) (v : nat) (k : nat) : nat :=
  match k with
  | 0 => 0
  | S k' =>
    let dc := data_cycles size w in
    if k' <? dc then
      let chunk := (v / 2 ^ (k' * w)) mod 2 ^ (min w (size - k' * w)) in
      chunk * 2 ^ (k' * w) + (rx_reconstruct_rec w size v k')
    else
      rx_reconstruct_rec w size v k'
    end.

(** [rx_reconstruct ch size v] is the **value reconstructed by the receiver**
    from a [size]-bit transfer of value [v] over the channel [ch]: it collects
    all [data_cycles size (ch_width ch)] data chunks. When [v < 2 ^ size], the
    reconstruction equals [v] ([transfer_correct]). *)
Definition rx_reconstruct (ch : Channel) (size : nat) (v : nat) : nat :=
  rx_reconstruct_rec (ch_width ch) size v (data_cycles size (ch_width ch)).

(** [tx_state] is the **transmitter** state machine: idle → start → data →
    stop. The transmitter drives the data and control lines of the channel.
    (The constructors are prefixed [txs_] to keep the names [tx_start] and
    [tx_stop] free for the lemmas about the start/stop cycles of the
    transfer protocol.) *)
Inductive tx_state : Type :=
    | txs_idle
    | txs_start
    | txs_data
    | txs_stop.

(** [rx_state] is the **receiver** state machine: idle → data → done. The
    receiver detects start/stop and captures the data. On a two-way channel
    each end can both transmit and receive (half-duplex). *)
Inductive rx_state : Type :=
    | rx_idle
    | rx_data
    | rx_done.

(**************************************************************************)
(** ** Chunk algebra *)

(* ------------------------------------------------------------------ *)
(* The **chunk algebra**: standard facts about Euclidean division and powers
   of two, used to discharge the obligations in [data_cycles_sane] and
   [transfer_correct] below. These are **public** (not [Local]): the machine
   will chunk memory words the same way, so they are part of the module's
   public API. *)

(* [div_mul_le]: the quotient times the divisor is at most the dividend
   (Euclidean division: [n = (n/d)*d + n%d] with [n%d >= 0]). *)
Lemma div_mul_le (n d : nat) : d > 0 -> (n / d) * d <= n.
Proof.
  intros Hd.
  (* Euclidean division: [n = d*(n/d) + n mod d], so [(n/d)*d = n - n mod d
     <= n]. *)
  assert (Hdiv : n = d * (n / d) + n mod d).
  { exact (Nat.div_mod_eq n d). }
  lia.
Qed.

(* [kw_lt_size]: if [k' < data_cycles size w] (with [w > 0]), then
   [k' * w < size]. This is what makes the [k'-th] data chunk non-degenerate
   (there are still bits left to send). Follows from
   [data_cycles size w * w < size + w] and [k' < data_cycles size w]. *)
Lemma kw_lt_size (w size k' : nat) :
  w > 0 -> k' < data_cycles size w -> k' * w < size.
Proof.
  intros Hw Hk.
  set (dc := data_cycles size w).
  change (k' < dc) in Hk.
  (* [dc * w <= size + w - 1] (Euclidean division: [dc = (size + w - 1) / w],
     so [dc * w <= size + w - 1] by [div_mul_le]). *)
  assert (Hdcw : dc * w <= size + w - 1).
  { unfold dc.
    apply (div_mul_le (size + w - 1) w).
    lia. }
  (* [k' < dc] gives [S k' <= dc], hence [S k' * w <= dc * w <= size + w - 1]. *)
  assert (Hsk : S k' <= dc).
  { lia. }
  assert (Hskw : S k' * w <= dc * w).
  { apply Nat.mul_le_mono_r.
    assumption. }
  assert (Hskw' : S k' * w <= size + w - 1).
  { exact (Nat.le_trans _ (dc * w) _ Hskw Hdcw). }
  (* [S k' * w = k' * w + w] (distributivity), so
     [k' * w + w <= size + w - 1 < size + w]. *)
  assert (Hsmul : S k' * w = k' * w + w).
  { exact (Nat.mul_succ_l k' w). }
  rewrite Hsmul in Hskw'.
  (* Cancel [w]: [k' * w + w <= size + w - 1] gives [k' * w < size]. *)
  lia.
Qed.

(* [pow2_pos]: [2 ^ n > 0] for all [n]. (lia cannot prove this directly.) *)
Lemma pow2_pos (n : nat) : 2 ^ n > 0.
Proof.
  induction n as [| n IH].
  - simpl.
    lia.
  - simpl.
    lia.
Qed.

(* [no_carry]: if [chunk < 2^cb] and [lo < 2^sh], then
   [chunk * 2^sh + lo < 2^(sh + cb)] — the shifted chunk and the low part
   occupy disjoint bit ranges, so their sum has no carry out of bit
   [sh + cb - 1]. This is the "chunks tile the bits without overlap" fact. *)
Lemma no_carry (chunk lo sh cb : nat) :
  chunk < 2 ^ cb -> lo < 2 ^ sh -> chunk * 2 ^ sh + lo < 2 ^ (sh + cb).
Proof.
  intros Hchunk Hlo.
  (* chunk * 2^sh + lo < chunk * 2^sh + 2^sh (from lo < 2^sh). *)
  assert (H1 : chunk * 2 ^ sh + lo < chunk * 2 ^ sh + 2 ^ sh).
  { lia. }
  (* chunk * 2^sh + 2^sh = (chunk + 1) * 2^sh (distributivity; [lia] cannot
     handle the product, so use [Nat.mul_add_distr_r]). *)
  assert (H2 : chunk * 2 ^ sh + 2 ^ sh = (chunk + 1) * 2 ^ sh).
  { symmetry.
    rewrite Nat.mul_add_distr_r.
    rewrite Nat.mul_1_l.
    reflexivity. }
  rewrite H2 in H1.
  (* chunk + 1 <= 2^cb (from chunk < 2^cb). *)
  assert (H3 : chunk + 1 <= 2 ^ cb).
  { lia. }
  (* (chunk + 1) * 2^sh <= 2^cb * 2^sh. *)
  assert (H4 : (chunk + 1) * 2 ^ sh <= 2 ^ cb * 2 ^ sh).
  { apply Nat.mul_le_mono_r.
    assumption. }
  (* chunk * 2^sh + lo < 2^cb * 2^sh. *)
  assert (H5 : chunk * 2 ^ sh + lo < 2 ^ cb * 2 ^ sh).
  { apply (Nat.lt_le_trans _ _ _ H1).
    exact H4. }
  (* 2^cb * 2^sh = 2^(cb + sh) = 2^(sh + cb). *)
  rewrite <- (Nat.pow_add_r 2 cb sh) in H5.
  rewrite <- (Nat.add_comm sh cb) in H5.
  exact H5.
Qed.

(* [min_identity]: for [k' < data_cycles size w] (so [k' * w < size]),
   [min size (k' * w + w) = k' * w + min w (size - k' * w)] — the next
   reconstruction level [k' * w + w] splits into the [k' * w] bits already
   sent plus the remaining [min w (size - k' * w)] bits. This is what lets the
   partial-reconstruction invariant step from [k'] to [S k']. *)
Lemma min_identity (w size k' : nat) :
  w > 0 -> k' < data_cycles size w ->
  min size (k' * w + w) = k' * w + min w (size - k' * w).
Proof.
  intros Hw Hk.
  set (a := k' * w).
  change (min size (a + w) = a + min w (size - a)).
  (* a < size (from kw_lt_size). *)
  assert (Ha : a < size).
  { change (k' * w < size).
    apply (kw_lt_size w size k').
    - assumption.
    - assumption. }
  destruct (Nat.leb size (a + w)) eqn:Hle.
  - (* size <= a + w. *)
    assert (Hle' : size <= a + w).
    { apply Nat.leb_le.
      assumption. }
    assert (Hmin1 : min size (a + w) = size).
    { apply Nat.min_l.
      assumption. }
    assert (Hsub : size - a <= w).
    { lia. }
    assert (Hmin2 : min w (size - a) = size - a).
    { apply Nat.min_r.
      assumption. }
    rewrite Hmin1, Hmin2.
    lia.
  - (* a + w < size. *)
    assert (Hlt : a + w < size).
    { apply (proj1 (Nat.leb_gt size (a + w))).
      assumption. }
    assert (Hmin1 : min size (a + w) = a + w).
    { apply Nat.min_r.
      lia. }
    assert (Hmin2 : min w (size - a) = w).
    { apply Nat.min_l.
      lia. }
    rewrite Hmin1, Hmin2.
    lia.
Qed.

(* [mod_split]: splitting a remainder at a power-of-two boundary:
   [v mod 2^(a + b) = (v mod 2^a) + 2^a * ((v / 2^a) mod 2^b)] — the low
   [a] bits of [v] plus the next [b] bits shifted up by [a]. This is the
   algebraic core of the receiver reconstruction: each data chunk extends
   the partial reconstruction by exactly its own bit range. *)
Lemma mod_split (v a b : nat) :
  v mod 2 ^ (a + b) = v mod 2 ^ a + 2 ^ a * ((v / 2 ^ a) mod 2 ^ b).
Proof.
  set (lo := v mod 2 ^ a).
  set (hi := v / 2 ^ a).
  set (chunk := hi mod 2 ^ b).
  set (q := hi / 2 ^ b).
  (* v = 2^a * hi + lo (Euclidean division by 2^a). *)
  assert (Hv : v = 2 ^ a * hi + lo).
  { change (v = 2 ^ a * (v / 2 ^ a) + v mod 2 ^ a).
    exact (Nat.div_mod_eq v (2 ^ a)). }
  (* hi = 2^b * q + chunk (Euclidean division by 2^b). *)
  assert (Hhi : hi = 2 ^ b * q + chunk).
  { change (v / 2 ^ a = 2 ^ b * ((v / 2 ^ a) / 2 ^ b) + (v / 2 ^ a) mod 2 ^ b).
    exact (Nat.div_mod_eq (v / 2 ^ a) (2 ^ b)). }
  rewrite Hhi in Hv.
  (* v = 2^a * (2^b * q + chunk) + lo
       = (2^a * 2^b) * q + 2^a * chunk + lo
       = 2^(a + b) * q + 2^a * chunk + lo. *)
  rewrite Nat.mul_add_distr_l in Hv.
  rewrite Nat.mul_assoc in Hv.
  rewrite <- (Nat.pow_add_r 2 a b) in Hv.
  set (M := 2 ^ (a + b)).
  set (R := 2 ^ a * chunk + lo).
  change (v mod M = lo + 2 ^ a * chunk).
  (* chunk < 2^b and lo < 2^a (remainders below their divisors). *)
  assert (Hchunk : chunk < 2 ^ b).
  { exact (proj2 (Nat.mod_bound_pos hi (2 ^ b) (Nat.le_0_l hi) (pow2_pos b))). }
  assert (Hlo : lo < 2 ^ a).
  { exact (proj2 (Nat.mod_bound_pos v (2 ^ a) (Nat.le_0_l v) (pow2_pos a))). }
  (* R < M (the shifted chunk and the low part occupy disjoint bit ranges). *)
  assert (HR : R < M).
  { change (2 ^ a * chunk + lo < 2 ^ (a + b)).
    replace (2 ^ a * chunk) with (chunk * 2 ^ a) by (exact (eq_sym (Nat.mul_comm (2 ^ a) chunk))).
    apply (no_carry chunk lo a b).
    - assumption.
    - assumption. }
  (* M <> 0 (a power of two is positive). *)
  assert (HMc0 : M <> 0).
  { change (2 ^ (a + b) <> 0).
    pose proof (pow2_pos (a + b)) as Hp.
    lia. }
  (* v = M * q + R, so v mod M = (R + q * M) mod M = R mod M = R
     (the [q * M] term vanishes modulo [M], and [R < M]). *)
  rewrite Hv.
  replace (2 ^ (a + b) * q + 2 ^ a * chunk + lo) with (R + q * M) by lia.
  rewrite (Nat.mod_add R q M HMc0).
  rewrite (Nat.mod_small R M HR).
  lia.
Qed.

(* [rx_reconstruct_inv]: the partial-reconstruction invariant: for
   [k <= data_cycles size w] (with [w > 0]),
   [rx_reconstruct_rec w size v k = v mod 2 ^ (min size (k * w))] — after
   [k] data cycles the receiver has collected exactly the low
   [min size (k * w)] bits of [v]. Each step appends one chunk: the
   [k'-th] chunk occupies [min w (size - k' * w)] consecutive bits
   starting at bit [k' * w], which is exactly what [mod_split] says
   about the remainder. *)
Lemma rx_reconstruct_inv (w size v : nat) (k : nat) :
  w > 0 -> k <= data_cycles size w ->
  rx_reconstruct_rec w size v k = v mod 2 ^ (min size (k * w)).
Proof.
  intros Hw Hk.
  induction k as [| k' IH].
  - (* k = 0: both sides are 0 ([min size 0 = 0], [2^0 = 1], [v mod 1 = 0]). *)
    simpl.
    rewrite (Nat.min_r size 0 (Nat.le_0_l size)).
    simpl.
    reflexivity.
  - (* k = S k'. *)
    assert (Hk' : k' < data_cycles size w).
    { lia. }
    simpl.
    destruct (k' <? data_cycles size w) eqn:Hlt.
    + (* k' < dc: the step appends the k'-th chunk at bit offset k' * w. *)
      set (a := k' * w).
      set (b := min w (size - a)).
      set (chunk := (v / 2 ^ a) mod 2 ^ b).
      (* a < size (from kw_lt_size), so min size a = a. *)
      assert (Ha : a < size).
      { change (k' * w < size).
        apply (kw_lt_size w size k').
        - assumption.
        - assumption. }
      assert (Hmina : min size a = a).
      { apply Nat.min_r.
        lia. }
      (* IH: the partial reconstruction is v mod 2^a. *)
      assert (Hk'le : k' <= data_cycles size w).
      { lia. }
      rewrite (IH Hk'le).
      (* Normalize the goal to use [a] and [a + w] ([Nat.mul (S p) m =
         m + mul p m], so the RHS arrived as [w + a]). *)
      change (chunk * 2 ^ a + v mod 2 ^ (min size a) = v mod 2 ^ (min size (w + a))).
      rewrite (Nat.add_comm w a).
      rewrite Hmina.
      (* min size (a + w) = a + b (from min_identity). *)
      assert (Hmin : min size (a + w) = a + b).
      { apply (min_identity w size k').
        - assumption.
        - assumption. }
      rewrite Hmin.
      (* mod_split: v mod 2^(a + b) = v mod 2^a + 2^a * chunk. *)
      rewrite (mod_split v a b).
      rewrite (Nat.mul_comm chunk (2 ^ a)).
      lia.
    + (* k' >= dc: unreachable, since k' < dc. *)
      apply (proj2 (Nat.ltb_lt k' (data_cycles size w))) in Hk'.
      rewrite Hk' in Hlt.
      inversion Hlt.
Qed.

(**************************************************************************)
(** ** Lemmas *)

(** [data_cycles_sane]: for [width > 0], the number of data cycles
    [dc = data_cycles size width] satisfies [size <= dc * width < size +
    width] — the chunks of at most [width] bits cover the [size]-bit value
    with at most [width - 1] spare bits. This is the defining property of
    the ceiling [dc = ceil(size / width)]: it is the smallest number of
    [width]-bit chunks that covers [size] bits. *)
Lemma data_cycles_sane (width size : nat) :
  width > 0 -> size <= data_cycles size width * width /\ data_cycles size width * width < size + width.
Proof.
  intros Hw.
  set (N := size + width - 1).
  set (r := N mod width).
  (* Euclidean division: N = (N / width) * width + r. *)
  assert (Hdiv : N = width * (N / width) + r).
  { exact (Nat.div_mod_eq N width). }
  rewrite Nat.mul_comm in Hdiv.
  (* 0 <= r < width (remainder below the divisor). *)
  assert (Hr : r < width).
  { change (N mod width < width).
    exact (proj2 (Nat.mod_bound_pos N width (Nat.le_0_l N) Hw)). }
  (* data_cycles size width = N / width. *)
  change (size <= (N / width) * width /\ (N / width) * width < size + width).
  split.
  - (* size <= (N/width) * width: (N/width) * width = N - r =
       size + width - 1 - r, and r < width leaves at least [size] bits. *)
    assert (Hsub' : N - r = (N / width) * width + r - r).
    { f_equal.
      exact Hdiv. }
    assert (Hsub : (N / width) * width = N - r).
    { symmetry.
      rewrite Hsub'.
      lia. }
    rewrite Hsub.
    lia.
  - (* (N/width) * width < size + width: (N/width) * width <= N =
       size + width - 1. *)
    assert (Hle : (N / width) * width <= N).
    { apply (div_mul_le N width).
      assumption. }
    lia.
Qed.

(** [tx_start]: cycle 0 of a transfer asserts **start** and deasserts
    **stop** (the data lines carry 0; the value is not driven yet). *)
Lemma tx_start (ch : Channel) (size v : nat) :
  ch_width ch > 0 -> sig_start (tx_signals ch size v 0) = true /\ sig_stop (tx_signals ch size v 0) = false.
Proof.
  intros _.
  simpl.
  split; reflexivity.
Qed.

(** [tx_stop]: cycle [dc + 1] of a transfer (where [dc = data_cycles size
    (ch_width ch)]) asserts **stop** and deasserts **start** — the transfer
    is complete. *)
Lemma tx_stop (ch : Channel) (size v : nat) :
  ch_width ch > 0 -> sig_stop (tx_signals ch size v (data_cycles size (ch_width ch) + 1)) = true /\ sig_start (tx_signals ch size v (data_cycles size (ch_width ch) + 1)) = false.
Proof.
  intros _.
  (* dc + 1 = S dc (so the match in tx_signals reduces to the S branch). *)
  rewrite (Nat.add_1_r (data_cycles size (ch_width ch))).
  unfold tx_signals.
  simpl.
  (* dc <? dc = false (< is irreflexive). *)
  assert (Hlt : (data_cycles size (ch_width ch) <? data_cycles size (ch_width ch)) = false).
  { destruct (data_cycles size (ch_width ch) <? data_cycles size (ch_width ch)) eqn:H.
    + (* = true would give dc < dc. *)
      apply (proj1 (Nat.ltb_lt _ _)) in H.
      exfalso.
      exact (Nat.lt_irrefl _ H).
    + reflexivity. }
  rewrite Hlt.
  (* dc =? dc = true (= is reflexive). *)
  assert (Heq : (data_cycles size (ch_width ch) =? data_cycles size (ch_width ch)) = true).
  { apply (proj2 (Nat.eqb_eq _ _)).
    reflexivity. }
  rewrite Heq.
  simpl.
  split; reflexivity.
Qed.

(** [tx_data_quiet]: during a data cycle [S k] with [k < dc] (where [dc =
    data_cycles size (ch_width ch)]), both **start** and **stop** are
    deasserted — only the data lines carry the [k]-th chunk. *)
Lemma tx_data_quiet (ch : Channel) (size v : nat) (k : nat) :
  ch_width ch > 0 -> k < data_cycles size (ch_width ch) -> sig_start (tx_signals ch size v (S k)) = false /\ sig_stop (tx_signals ch size v (S k)) = false.
Proof.
  intros Hw Hk.
  simpl.
  (* k <? dc = true (from k < dc). *)
  assert (Hlt : (k <? data_cycles size (ch_width ch)) = true).
  { apply (proj2 (Nat.ltb_lt k (data_cycles size (ch_width ch)))).
    exact Hk. }
  rewrite Hlt.
  simpl.
  split; reflexivity.
Qed.

(** [transfer_correct]: the receiver reconstructs the original value: for
    [v < 2 ^ size] (the value fits in [size] bits),
    [rx_reconstruct ch size v = v]. The data chunks tile the bits of [v]
    without overlap (each chunk [k] occupies [min w (size - k * w)]
    consecutive bits starting at bit [k * w]), and the
    partial-reconstruction invariant ([rx_reconstruct_inv]) collects
    exactly the low [min size (k * w)] bits after [k] data cycles; at
    [k = dc] all [size] bits are collected (by [data_cycles_sane],
    [size <= dc * w]). *)
Lemma transfer_correct (ch : Channel) (size v : nat) :
  ch_width ch > 0 -> v < 2 ^ size -> rx_reconstruct ch size v = v.
Proof.
  intros Hw Hv.
  set (w := ch_width ch).
  set (dc := data_cycles size w).
  change (rx_reconstruct_rec w size v dc = v).
  (* Partial-reconstruction invariant at k = dc. *)
  assert (Hinv : rx_reconstruct_rec w size v dc = v mod 2 ^ (min size (dc * w))).
  { apply (rx_reconstruct_inv w size v dc).
    - assumption.
    - lia. }
  rewrite Hinv.
  (* size <= dc * w (from data_cycles_sane), so min size (dc * w) = size. *)
  assert (Hsane : size <= data_cycles size w * w /\ data_cycles size w * w < size + w).
  { apply (data_cycles_sane w size).
    assumption. }
  assert (Hmin : min size (dc * w) = size).
  { apply Nat.min_l.
    apply (proj1 Hsane). }
  rewrite Hmin.
  (* v < 2^size, so v mod 2^size = v. *)
  rewrite (Nat.mod_small v (2 ^ size) Hv).
  reflexivity.
Qed.

(** [transfer_cycles_sane]: the total cycle count of a [size]-bit transfer
    over the channel [ch] is [2 + data_cycles size (ch_width ch)] — the
    handshake overhead (one start cycle + one stop cycle) plus the data
    cycles. This is the definition of [transfer_cycles], stated as a lemma
    so that the cycle budget can be referenced by name. *)
Lemma transfer_cycles_sane (ch : Channel) (size : nat) :
  ch_width ch > 0 -> transfer_cycles ch size = 2 + data_cycles size (ch_width ch).
Proof.
  intros _.
  reflexivity.
Qed.

(** [chan_dir_cases]: the direction of a channel is either [dir_one_way] or
    [dir_two_way] — the direction is a two-valued signal. *)
Lemma chan_dir_cases (ch : Channel) :
  ch_dir ch = dir_one_way \/ ch_dir ch = dir_two_way.
Proof.
  destruct (ch_dir ch); [left | right]; reflexivity.
Qed.

(**************************************************************************)
(** ** Channel FSMs *)

(** The **channel FSMs**: the transmitter and receiver as real finite-state
    machines — instances of the [Rtl.Mealy] primitive (hub #33) — that refine
    the closed-form transfer protocol ([tx_signals] / [rx_reconstruct]). The
    bare [tx_state] / [rx_state] inductives above become the *phase fields* of
    the state records below (nothing deleted, nothing orphaned).

    **Cycle alignment (D-cycle).** The request cycle *is* the start cycle: the
    Mealy output at the accepting (idle, [Some (size, v)]) transition is the
    start signal. The state at tick [t] reflects the inputs up to [t - 1]
    (post-update, per [Rtl.fsm_at]); a Mealy output at tick [t] may depend on
    the input at [t].

    **The receiver is a Mealy instance (D-rx).** The reconstructed value is
    emitted exactly at the stop cycle (the output depends on the current input
    = the stop signal). [rx_done] is absorbing (the value is held); the machine
    re-instantiates the receiver for the next transfer (components are waveform
    transformers). *)

(** [TxState] is the **transmitter** state:
    * [txs_phase] — the phase (the [tx_state] inductive: idle → start → data →
      stop);
    * [txs_size] — the size (bits) of the transfer in flight;
    * [txs_v] — the value being transmitted;
    * [txs_k] — the data-cycle counter (the index of the next data chunk).

    The transmitter is **autonomous**: a request is accepted only in
    [txs_idle] (ignored otherwise), runs start → data → stop, and returns to
    [txs_idle]. *)
Record TxState := mkTxState {
  txs_phase : tx_state;
  txs_size : nat;
  txs_v : nat;
  txs_k : nat
}.

(** [RxState] is the **receiver** state:
    * [rxs_phase] — the phase (the [rx_state] inductive: idle → data → done);
    * [rxs_acc] — the accumulator: the value reconstructed so far (the data
      chunks collected, each shifted to its bit range);
    * [rxs_k] — the data-cycle counter (the number of data cycles captured). *)
Record RxState := mkRxState {
  rxs_phase : rx_state;
  rxs_acc : nat;
  rxs_k : nat
}.

(** [tx_next ch st req] is the **transmitter next-state function** (pure and
    time-free — A1): the state after one cycle, given the current state [st]
    and the request [req] (a [Some (size, v)] asks to transmit [size] bits of
    value [v]). A request is accepted only in [txs_idle] (ignored otherwise);
    the run is start → data → stop, returning to [txs_idle]. The [dc = 0]
    (no data cycles) and [dc = 1] (one data cycle) edge cases are handled by
    the [txs_idle] / [txs_start] transitions skipping straight to [txs_stop]. *)
Definition tx_next (ch : Channel) (st : TxState) (req : option (nat * nat)) : TxState :=
  let w := ch_width ch in
  match st.(txs_phase) with
  | txs_idle =>
    match req with
    | Some (size, v) =>
      if data_cycles size w =? 0 then mkTxState txs_stop size v 0
      else mkTxState txs_start size v 0
    | None => mkTxState txs_idle 0 0 0
    end
  | txs_start =>
    if data_cycles st.(txs_size) w =? 1 then mkTxState txs_stop st.(txs_size) st.(txs_v) 1
    else mkTxState txs_data st.(txs_size) st.(txs_v) 1
  | txs_data =>
    if S st.(txs_k) =? data_cycles st.(txs_size) w then mkTxState txs_stop st.(txs_size) st.(txs_v) (data_cycles st.(txs_size) w)
    else mkTxState txs_data st.(txs_size) st.(txs_v) (S st.(txs_k))
  | txs_stop => mkTxState txs_idle 0 0 0
  end.

(** [tx_out ch st req] is the **transmitter output function** (pure and
    time-free — A1): the signal bundle driven in the cycle, given the current
    state [st] and the request [req]. The [txs_k] counter is the data-cycle
    index: [txs_start] outputs chunk 0, [txs_data k] outputs chunk [k],
    [txs_stop] outputs the stop signal. The data chunk at index [k] is
    [(v / 2 ^ (k * w)) mod 2 ^ (min w (size - k * w))] — the same chunk the
    closed form [tx_signals] drives. *)
Definition tx_out (ch : Channel) (st : TxState) (req : option (nat * nat)) : Signals :=
  let w := ch_width ch in
  let chunk k := (st.(txs_v) / 2 ^ (k * w)) mod 2 ^ (min w (st.(txs_size) - k * w)) in
  match st.(txs_phase) with
  | txs_idle => match req with Some _ => mkSignals 0 true false | None => mkSignals 0 false false end
  | txs_start => mkSignals (chunk 0) false false
  | txs_data => mkSignals (chunk st.(txs_k)) false false
  | txs_stop => mkSignals 0 false true
  end.

(** [tx_fsm ch] is the **transmitter** as a [Rtl.Mealy] machine: the
    autonomous FSM that drives the channel's signals for a transfer. It starts
    in [txs_idle]; a request [Some (size, v)] accepted in [txs_idle] launches
    the transfer (start → data → stop) and the machine returns to [txs_idle].
    The Mealy output at the accepting transition is the start signal (D-cycle). *)
Definition tx_fsm (ch : Channel) : Mealy TxState (option (nat * nat)) Signals :=
  mkMealy (mkFsm (mkTxState txs_idle 0 0 0) (tx_next ch)) (tx_out ch).

(** [rx_next ch st s] is the **receiver next-state function** (pure and
    time-free — A1): the state after one cycle, given the current state [st]
    and the signal bundle [s]. The receiver is **signal-driven**: it enters
    [rx_data] on a start, captures each data chunk into [rxs_acc] (shifted to
    its bit range), and moves to [rx_done] on a stop. [rx_done] is absorbing
    (the value is held) and re-instantiates on a new start (D-rx). *)
Definition rx_next (ch : Channel) (st : RxState) (s : Signals) : RxState :=
  let w := ch_width ch in
  match st.(rxs_phase) with
  | rx_idle => if s.(sig_start) then mkRxState rx_data 0 0 else mkRxState rx_idle 0 0
  | rx_data =>
    if s.(sig_stop) then mkRxState rx_done st.(rxs_acc) st.(rxs_k)
    else mkRxState rx_data (s.(sig_data) * 2 ^ (st.(rxs_k) * w) + st.(rxs_acc)) (S st.(rxs_k))
  | rx_done => if s.(sig_start) then mkRxState rx_data 0 0 else mkRxState rx_done st.(rxs_acc) st.(rxs_k)
  end.

(** [rx_out ch st s] is the **receiver output function** (pure and time-free
    — A1): the reconstructed value, given the current state [st] and the
    signal bundle [s]. The value is emitted **exactly at the stop cycle** (the
    output depends on the current input = the stop signal — D-rx): in
    [rx_data] it is [Some rxs_acc] iff [sig_stop] is true; in [rx_done] it is
    [Some rxs_acc] (the value is held). *)
Definition rx_out (ch : Channel) (st : RxState) (s : Signals) : option nat :=
  match st.(rxs_phase) with
  | rx_idle => None
  | rx_data => if s.(sig_stop) then Some st.(rxs_acc) else None
  | rx_done => Some st.(rxs_acc)
  end.

(** [rx_fsm ch] is the **receiver** as a [Rtl.Mealy] machine: the
    signal-driven FSM that reconstructs the transmitted value. It starts in
    [rx_idle]; on a start it enters [rx_data] and captures the data chunks,
    and on a stop it emits the reconstructed value ([Some rxs_acc]) and moves
    to [rx_done] (absorbing, value held — D-rx). *)
Definition rx_fsm (ch : Channel) : Mealy RxState Signals (option nat) :=
  mkMealy (mkFsm (mkRxState rx_idle 0 0) (rx_next ch)) (rx_out ch).

(**************************************************************************)
(** ** Channel-FSM conformance *)

(** The **channel-FSM conformance**: the transmitter and receiver FSMs refine
    the closed-form transfer protocol. The per-phase output lemmas below are
    the building blocks; the conformance lemmas ([tx_fsm_conformance],
    [rx_fsm_conformance]) tie the FSM trajectories to the closed forms
    ([tx_signals] / [rx_reconstruct]). *)

(** [tx_out_start]: in [txs_start], the transmitter output is the first data
    chunk ([v mod 2 ^ (min w size)], start/stop deasserted). The request is
    irrelevant in this phase. *)
Lemma tx_out_start (ch : Channel) (size v : nat) (req : option (nat * nat)) :
  tx_out ch (mkTxState txs_start size v 0) req = mkSignals (v mod 2 ^ (min (ch_width ch) size)) false false.
Proof.
  intros.
  (* chunk 0 = (v / 2^(0*w)) mod 2^(min w (size - 0*w)) = v mod 2^(min w
     size). Reduce the match and inline the [let chunk] / [let w] with
     [cbv beta iota zeta] (which leaves the [Nat.div] / [Nat.pow] fixpoints
     untouched), then discharge the arithmetic by [rewrite] ([2^(0*w) = 1],
     [size - 0*w = size], [Nat.div_1_r]). [simpl] is avoided: it mis-reduces
     [v / 1] to [v / 0] for a variable dividend. *)
  unfold tx_out.
  change (txs_phase (mkTxState txs_start size v 0)) with (txs_start).
  cbv beta iota zeta.
  change (txs_v (mkTxState txs_start size v 0)) with v.
  change (txs_size (mkTxState txs_start size v 0)) with size.
  assert (H1 : 2 ^ (0 * ch_width ch) = 1). { simpl. reflexivity. }
  assert (H2 : size - 0 * ch_width ch = size). { simpl. exact (Nat.sub_0_r size). }
  rewrite H1, H2.
  rewrite Nat.div_1_r.
  reflexivity.
Qed.

(** [tx_out_data]: in [txs_data k], the transmitter output is the [k]-th data
    chunk ([(v / 2^(k*w)) mod 2^(min w (size - k*w))], start/stop
    deasserted). The request is irrelevant in this phase. *)
Lemma tx_out_data (ch : Channel) (size v k : nat) :
  tx_out ch (mkTxState txs_data size v k) None = mkSignals ((v / 2 ^ (k * ch_width ch)) mod 2 ^ (min (ch_width ch) (size - k * ch_width ch))) false false.
Proof.
  simpl.
  reflexivity.
Qed.

(** [tx_out_stop]: in [txs_stop], the transmitter output is the stop signal
    (data 0, start deasserted, stop asserted). The request is irrelevant in
    this phase. *)
Lemma tx_out_stop (ch : Channel) (size v k : nat) :
  tx_out ch (mkTxState txs_stop size v k) None = mkSignals 0 false true.
Proof.
  simpl.
  reflexivity.
Qed.

(** [tx_out_idle]: in [txs_idle], the transmitter output is the start signal
    (on a request) or the idle signal (no request). *)
Lemma tx_out_idle (ch : Channel) (req : option (nat * nat)) :
  tx_out ch (mkTxState txs_idle 0 0 0) req = match req with Some _ => mkSignals 0 true false | None => mkSignals 0 false false end.
Proof.
  simpl.
  reflexivity.
Qed.

(** [rx_out_emit]: in [rx_data], the receiver output is [Some rxs_acc] iff the
    input asserts stop (the value is emitted exactly at the stop cycle —
    D-rx); otherwise [None]. *)
Lemma rx_out_emit (ch : Channel) (acc k : nat) (s : Signals) :
  rx_out ch (mkRxState rx_data acc k) s = if s.(sig_stop) then Some acc else None.
Proof.
  simpl.
  reflexivity.
Qed.

(** [rx_out_done]: in [rx_done], the receiver output is [Some rxs_acc] (the
    value is held — D-rx). The input is irrelevant in this phase. *)
Lemma rx_out_done (ch : Channel) (acc k : nat) (s : Signals) :
  rx_out ch (mkRxState rx_done acc k) s = Some acc.
Proof.
  simpl.
  reflexivity.
Qed.

(**************************************************************************)
(** ** Conformance: the request waveform *)

(** The conformance lemmas drive the FSMs by a **single-request waveform**:
    the request (or signal) is active at exactly one global cycle [t0] and
    idle everywhere else. The lemmas below characterize that waveform and the
    FSM state trajectory it induces, and are the building blocks of
    [tx_fsm_conformance] / [rx_fsm_conformance]. *)

(** [add_eqb_l]: [a + b = a] (decided by [=]) holds iff [b = 0] (decided by
    [=]). Used to relocate the request's single active cycle from [t0] to the
    offset [j] in [req_at]. *)
Lemma add_eqb_l (a b : nat) : (a + b =? a) = (b =? 0).
Proof.
  destruct (b =? 0) eqn:Hb.
  - apply (proj1 (Nat.eqb_eq _ _)) in Hb.
    subst b.
    rewrite Nat.add_0_r.
    assert (Heq : (a =? a) = true). { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
    rewrite Heq.
    reflexivity.
  - assert (Hne0 : b <> 0).
    { intro H.
      apply (proj2 (Nat.eqb_eq _ _)) in H.
      rewrite H in Hb.
      inversion Hb. }
    assert (Hne : a + b <> a).
    { intro H.
      rewrite <- Nat.add_0_r in H.
      apply Nat.add_cancel_l in H.
      exact (Hne0 H). }
    destruct (a + b =? a) eqn:Hdec.
    + apply (proj1 (Nat.eqb_eq _ _)) in Hdec.
      exfalso.
      exact (Hne Hdec).
    + reflexivity.
Qed.

(** [req_at]: the single-request waveform [fun t => if t =? t0 then
    Some (size, v) else None] is [Some (size, v)] at offset [0] from [t0] and
    [None] at every other offset. *)
Definition tx_req (size v t0 : nat) : sig (option (nat * nat)) :=
  fun t => if t =? t0 then Some (size, v) else None.

Lemma req_at (size v t0 j : nat) :
  tx_req size v t0 (t0 + j) = if j =? 0 then Some (size, v) else None.
Proof.
  unfold tx_req.
  rewrite (add_eqb_l t0 j).
  reflexivity.
Qed.

(** [tx_idle_up_to]: the transmitter is in [txs_idle] at every cycle [t <=
    t0] when driven by the single-request waveform [tx_req size v t0] — every
    cycle before [t0] carries no request, and the idle state is stable under a
    [None] request. In particular, the machine is idle at [t0] (take [t =
    t0]). *)
Lemma tx_idle_up_to (ch : Channel) (size v t0 t : nat) :
  t <= t0 -> fsm_at (mealy_fsm (tx_fsm ch)) (tx_req size v t0) t = mkTxState txs_idle 0 0 0.
Proof.
  induction t as [| t' IHt]; intros Hle.
  - (* [t = 0]: the state at cycle 0 is the initial state. *)
    rewrite (@fsm_at_0 _ _ (mealy_fsm (tx_fsm ch)) (tx_req size v t0)).
    reflexivity.
  - (* [t = S t']: the state at [S t'] is the next state of the state at [t']
       under the request at [t']; both are idle. *)
    assert (Hlt : t' < t0). { lia. }
    assert (Hreq : (tx_req size v t0) t' = None).
    { unfold tx_req.
      destruct (t' =? t0) eqn:Hdec.
      + apply (proj1 (Nat.eqb_eq _ _)) in Hdec.
        exfalso.
        lia.
      + reflexivity. }
    rewrite (@fsm_at_step _ _ (mealy_fsm (tx_fsm ch)) (tx_req size v t0) t').
    assert (Hle' : t' <= t0). { lia. }
    rewrite (IHt Hle').
    rewrite Hreq.
    simpl.
    reflexivity.
Qed.

(** **Expected TX state.** [tx_exp_st ch size v j] is the closed-form
    description of the TX FSM state at offset [j] into a transfer of [size]
    bits of value [v] on channel [ch]:
    - [j = 0]: idle (before the request arrives).
    - [j = 1]: stop (if [dc = 0]) or start (if [dc >= 1]).
    - [j = S k], [1 <= k < dc]: data phase [k].
    - [j = dc + 1]: stop.
    - [j >= dc + 2]: idle. *)
Definition tx_exp_st (ch : Channel) (size v : nat) (j : nat) : TxState :=
  let w := ch_width ch in
  let dc := data_cycles size w in
  match j with
  | 0 => mkTxState txs_idle 0 0 0
  | S k =>
    if k =? 0 then
      (if dc =? 0 then mkTxState txs_stop size v 0 else mkTxState txs_start size v 0)
    else if k <? dc then
      mkTxState txs_data size v k
    else if k =? dc then
      mkTxState txs_stop size v dc
    else
      mkTxState txs_idle 0 0 0
    end.

(** [a =? b = false -> a <> b]: the boolean test is sound. *)
Lemma eqb_false_ne (a b : nat) : a =? b = false -> a <> b.
Proof.
  intros H Heq.
  assert (Heqb : (a =? b) = true). { apply (proj2 (Nat.eqb_eq _ _)). exact Heq. }
  rewrite Heqb in H.
  inversion H.
Qed.

(** After the transfer is complete ([k > dc]), the expected state is idle. *)
Lemma tx_exp_st_idle_after (ch : Channel) (size v k : nat) :
  k > data_cycles size (ch_width ch) -> tx_exp_st ch size v (S k) = mkTxState txs_idle 0 0 0.
Proof.
  intros Hgt.
  unfold tx_exp_st. simpl.
  assert (Hk0 : (k =? 0) = false).
  { destruct (k =? 0) eqn:H.
    + apply (proj1 (Nat.eqb_eq _ _)) in H.
      exfalso.
      lia.
    + reflexivity. }
  rewrite Hk0. simpl.
  assert (Hlt : (k <? data_cycles size (ch_width ch)) = false).
  { destruct (k <? data_cycles size (ch_width ch)) eqn:H.
    + apply (proj1 (Nat.ltb_lt _ _)) in H.
      exfalso.
      lia.
    + reflexivity. }
  rewrite Hlt. simpl.
  assert (Hneq : k <> data_cycles size (ch_width ch)).
  { intro Heq. subst. lia. }
  assert (Heq : (k =? data_cycles size (ch_width ch)) = false).
  { destruct (k =? data_cycles size (ch_width ch)) eqn:H.
    + apply (proj1 (Nat.eqb_eq _ _)) in H.
      exfalso.
      exact (Hneq H).
    + reflexivity. }
  rewrite Heq. simpl.
  reflexivity.
Qed.

(** Phase-transition lemmas: [tx_next] from a concrete phase equals
    [tx_exp_st] at the next offset. *)

Lemma tx_step_from_idle (ch : Channel) (size v : nat) :
  tx_next ch (mkTxState txs_idle 0 0 0) (Some (size, v)) = tx_exp_st ch size v 1.
Proof.
  simpl.
  reflexivity.
Qed.

Lemma tx_step_from_stop (ch : Channel) (size v k : nat) :
  tx_next ch (mkTxState txs_stop size v k) None = mkTxState txs_idle 0 0 0.
Proof.
  simpl.
  reflexivity.
Qed.

Lemma tx_step_from_start (ch : Channel) (size v : nat) :
  data_cycles size (ch_width ch) >= 1 ->
  tx_next ch (mkTxState txs_start size v 0) None = tx_exp_st ch size v 2.
Proof.
  intros Hdc.
  unfold tx_next, tx_exp_st.
  change (txs_phase (mkTxState txs_start size v 0)) with (txs_start).
  change (txs_size (mkTxState txs_start size v 0)) with (size).
  change (txs_v (mkTxState txs_start size v 0)) with (v).
  cbv beta iota zeta.
  assert (H10 : (1 =? 0) = false). { reflexivity. }
  rewrite H10.
  cbv beta iota zeta.
  destruct (data_cycles size (ch_width ch) =? 1) eqn:Hd1.
  - (* dc = 1: LHS reduces to stop 1 *)
    apply (proj1 (Nat.eqb_eq _ _)) in Hd1.
    rewrite Hd1.
    simpl.
    reflexivity.
  - (* dc <> 1 and dc >= 1, so dc >= 2: LHS reduces to data 1, 1 < dc *)
    assert (Hlt : (1 <? data_cycles size (ch_width ch)) = true).
    { apply (proj2 (Nat.ltb_lt _ _)).
      apply (eqb_false_ne _ _) in Hd1.
      lia. }
    rewrite Hlt.
    cbv beta iota zeta.
    reflexivity.
Qed.

Lemma tx_step_from_data (ch : Channel) (size v k : nat) :
  k < data_cycles size (ch_width ch) ->
  tx_next ch (mkTxState txs_data size v k) None = tx_exp_st ch size v (S (S k)).
Proof.
  intros Hk.
  unfold tx_next, tx_exp_st.
  change (txs_phase (mkTxState txs_data size v k)) with (txs_data).
  change (txs_k (mkTxState txs_data size v k)) with (k).
  change (txs_size (mkTxState txs_data size v k)) with (size).
  change (txs_v (mkTxState txs_data size v k)) with (v).
  cbv beta iota zeta.
  assert (Hs0 : (S k =? 0) = false).
  { destruct (S k =? 0) eqn:H.
    + apply (proj1 (Nat.eqb_eq _ _)) in H.
      exfalso.
      lia.
    + reflexivity. }
  rewrite Hs0.
  cbv beta iota zeta.
  destruct (S k =? data_cycles size (ch_width ch)) eqn:Hd.
  - (* S k = dc *)
    destruct (S k <? data_cycles size (ch_width ch)) eqn:Hlt.
    + (* S k < dc: contradicts S k = dc *)
      apply (proj1 (Nat.ltb_lt _ _)) in Hlt.
      apply (proj1 (Nat.eqb_eq _ _)) in Hd.
      exfalso.
      lia.
    + (* S k <? dc = false: both sides reduce to stop dc *)
      reflexivity.
  - (* S k <> dc, and k < dc, so S k < dc *)
    assert (Hlt : (S k <? data_cycles size (ch_width ch)) = true).
    { apply (proj2 (Nat.ltb_lt _ _)).
      apply (eqb_false_ne (S k) (data_cycles size (ch_width ch))) in Hd.
      lia. }
    rewrite Hlt.
    cbv beta iota zeta.
    reflexivity.
Qed.

(** [tx_step]: one step of the TX FSM from the expected state at offset [j]
    yields the expected state at offset [S j], under the request waveform. *)
Lemma tx_step (ch : Channel) (size v : nat) (j : nat) :
  tx_next ch (tx_exp_st ch size v j) (if j =? 0 then Some (size, v) else None) = tx_exp_st ch size v (S j).
Proof.
  (* [simpl] is avoided on the main goal: it delta-unfolds [tx_exp_st ch size
     v (S k)] (whose last argument is a constructor), which would break the
     [rewrite]s below. Only the request is reduced, via [assert] + [rewrite]. *)
  destruct j as [| k].
  - (* j = 0: state = idle, req = Some *)
    change (tx_exp_st ch size v 0) with (mkTxState txs_idle 0 0 0).
    assert (Hreq : (if 0 =? 0 then Some (size, v) else None) = Some (size, v)).
    { reflexivity. }
    rewrite Hreq.
    rewrite tx_step_from_idle.
    reflexivity.
  - (* j = S k: req = None *)
    assert (Hreq : (if S k =? 0 then Some (size, v) else None) = None).
    { destruct (S k =? 0) eqn:H.
      + apply (proj1 (Nat.eqb_eq _ _)) in H.
        exfalso.
        lia.
      + reflexivity. }
    rewrite Hreq.
    destruct k as [| k'].
    + (* k = 0, j = 1 *)
      destruct (data_cycles size (ch_width ch) =? 0) eqn:Hdc0.
      * (* dc = 0: state = stop(0), next = idle *)
        assert (Hst : tx_exp_st ch size v 1 = mkTxState txs_stop size v 0).
        { unfold tx_exp_st. simpl. rewrite Hdc0. simpl. reflexivity. }
        assert (Hrhs : tx_exp_st ch size v 2 = mkTxState txs_idle 0 0 0).
        { apply (tx_exp_st_idle_after ch size v 1).
          apply (proj1 (Nat.eqb_eq _ _)) in Hdc0.
          lia. }
        rewrite Hst.
        rewrite tx_step_from_stop.
        rewrite Hrhs.
        reflexivity.
      * (* dc >= 1: state = start(0), next = tx_exp_st 2 *)
        assert (Hst : tx_exp_st ch size v 1 = mkTxState txs_start size v 0).
        { unfold tx_exp_st. simpl. rewrite Hdc0. simpl. reflexivity. }
        assert (Hdc1 : data_cycles size (ch_width ch) >= 1).
        { apply (eqb_false_ne _ _) in Hdc0.
          lia. }
        rewrite Hst.
        rewrite (tx_step_from_start ch size v Hdc1).
        reflexivity.
    + (* k = S k', j = S (S k') *)
      destruct (S k' <? data_cycles size (ch_width ch)) eqn:Hlt.
      * (* S k' < dc: state = data(S k'), next = tx_exp_st (S(S(S k'))) *)
        assert (Hst : tx_exp_st ch size v (S (S k')) = mkTxState txs_data size v (S k')).
        { unfold tx_exp_st.
          cbv beta iota zeta.
          assert (Hs0 : (S k' =? 0) = false).
          { destruct (S k' =? 0) eqn:H.
            + apply (proj1 (Nat.eqb_eq _ _)) in H. exfalso. lia.
            + reflexivity. }
          rewrite Hs0. cbv beta iota zeta.
          rewrite Hlt. cbv beta iota zeta.
          reflexivity. }
        assert (Hlt' : S k' < data_cycles size (ch_width ch)).
        { exact (proj1 (Nat.ltb_lt _ _) Hlt). }
        rewrite Hst.
        rewrite (tx_step_from_data ch size v (S k') Hlt').
        reflexivity.
      * (* S k' >= dc *)
        destruct (S k' =? data_cycles size (ch_width ch)) eqn:Heq.
        ** (* S k' = dc: state = stop(dc), next = idle *)
          assert (Hst : tx_exp_st ch size v (S (S k')) = mkTxState txs_stop size v (data_cycles size (ch_width ch))).
          { unfold tx_exp_st.
            cbv beta iota zeta.
            assert (Hs0 : (S k' =? 0) = false).
            { destruct (S k' =? 0) eqn:H.
              + apply (proj1 (Nat.eqb_eq _ _)) in H. exfalso. lia.
              + reflexivity. }
            rewrite Hs0. cbv beta iota zeta.
            rewrite Hlt. cbv beta iota zeta.
            rewrite Heq. cbv beta iota zeta.
            reflexivity. }
          assert (Hrhs : tx_exp_st ch size v (S (S (S k'))) = mkTxState txs_idle 0 0 0).
          { apply (tx_exp_st_idle_after ch size v (S (S k'))).
            apply (proj1 (Nat.eqb_eq _ _)) in Heq.
            lia. }
          rewrite Hst.
          rewrite tx_step_from_stop.
          rewrite Hrhs.
          reflexivity.
        ** (* S k' > dc: state = idle, next = idle *)
          assert (Hst : tx_exp_st ch size v (S (S k')) = mkTxState txs_idle 0 0 0).
          { unfold tx_exp_st.
            cbv beta iota zeta.
            assert (Hs0 : (S k' =? 0) = false).
            { destruct (S k' =? 0) eqn:H.
              + apply (proj1 (Nat.eqb_eq _ _)) in H. exfalso. lia.
              + reflexivity. }
            rewrite Hs0. cbv beta iota zeta.
            rewrite Hlt. cbv beta iota zeta.
            rewrite Heq. cbv beta iota zeta.
            reflexivity. }
          assert (Hrhs : tx_exp_st ch size v (S (S (S k'))) = mkTxState txs_idle 0 0 0).
          { apply (tx_exp_st_idle_after ch size v (S (S k'))).
            assert (Hlt2 : ~(S k' < data_cycles size (ch_width ch))).
            { intro H.
              assert (Htrue : (S k' <? data_cycles size (ch_width ch)) = true).
              { apply (proj2 (Nat.ltb_lt _ _)). exact H. }
              rewrite Htrue in Hlt.
              inversion Hlt. }
            apply (eqb_false_ne _ _) in Heq.
            lia. }
          rewrite Hst.
          rewrite Hrhs.
          simpl.
          reflexivity.
Qed.

(** [tx_traj]: the TX FSM state at absolute time [t0 + j], driven by the
    single-request waveform [tx_req size v t0], equals the expected state
    [tx_exp_st ch size v j]. By induction on the offset [j]: the base uses
    [tx_idle_up_to] (idle at [t0]); the step uses [fsm_at_step] + [req_at] +
    [tx_step]. *)
Lemma tx_traj (ch : Channel) (size v t0 j : nat) :
  fsm_at (mealy_fsm (tx_fsm ch)) (tx_req size v t0) (t0 + j) = tx_exp_st ch size v j.
Proof.
  induction j as [| j' IHj].
  - (* j = 0: state at t0 is idle *)
    rewrite Nat.add_0_r.
    rewrite (tx_idle_up_to ch size v t0 t0 (Nat.le_refl t0)).
    change (tx_exp_st ch size v 0) with (mkTxState txs_idle 0 0 0).
    reflexivity.
  - (* j = S j' *)
    rewrite Nat.add_succ_r.
    rewrite (@fsm_at_step _ _ (mealy_fsm (tx_fsm ch)) (tx_req size v t0) (t0 + j')).
    rewrite IHj.
    rewrite (req_at size v t0 j').
    change (fsm_next (mealy_fsm (tx_fsm ch))) with (tx_next ch).
    rewrite (tx_step ch size v j').
    reflexivity.
Qed.

(** [tx_out_exp_st]: the Mealy output of the TX FSM in the expected state at
    offset [j], under the request waveform, equals the protocol signal
    [tx_signals ch size v j]. By case analysis on [j] and the phase, each
    branch applies the corresponding per-phase output lemma and reduces
    [tx_signals] to the matching [mkSignals] term. *)
Lemma tx_out_exp_st (ch : Channel) (size v j : nat) :
  ch_width ch > 0 -> v < 2 ^ size ->
  tx_out ch (tx_exp_st ch size v j) (if j =? 0 then Some (size, v) else None) = tx_signals ch size v j.
Proof.
  intros Hw Hv.
  destruct j as [| k'].
  - (* j = 0: state = idle, req = Some *)
    change (tx_exp_st ch size v 0) with (mkTxState txs_idle 0 0 0).
    assert (Hreq : (if 0 =? 0 then Some (size, v) else None) = Some (size, v)).
    { reflexivity. }
    rewrite Hreq.
    rewrite (tx_out_idle ch (Some (size, v))).
    simpl.
    reflexivity.
  - (* j = S k': reduce req to None *)
    assert (Hreq : (if S k' =? 0 then Some (size, v) else None) = None).
    { destruct (S k' =? 0) eqn:H.
      + apply (proj1 (Nat.eqb_eq _ _)) in H. exfalso. lia.
      + reflexivity. }
    rewrite Hreq.
    destruct k' as [| k''].
    + (* k' = 0, j = 1 *)
      destruct (data_cycles size (ch_width ch) =? 0) eqn:Hdc0.
      * (* dc = 0: state = stop *)
        assert (Hst : tx_exp_st ch size v 1 = mkTxState txs_stop size v 0).
        { unfold tx_exp_st. simpl. rewrite Hdc0. simpl. reflexivity. }
        rewrite Hst.
        rewrite (tx_out_stop ch size v 0).
        unfold tx_signals. cbv beta iota zeta.
        apply (proj1 (Nat.eqb_eq _ _)) in Hdc0.
        rewrite Hdc0.
        cbv beta iota zeta.
        reflexivity.
      * (* dc >= 1: state = start *)
        assert (Hst : tx_exp_st ch size v 1 = mkTxState txs_start size v 0).
        { unfold tx_exp_st. simpl. rewrite Hdc0. simpl. reflexivity. }
        rewrite Hst.
        rewrite (tx_out_start ch size v None).
        unfold tx_signals. cbv beta iota zeta.
        assert (H0lt : (0 <? data_cycles size (ch_width ch)) = true).
        { apply (proj2 (Nat.ltb_lt _ _)).
          apply (eqb_false_ne _ _) in Hdc0.
          lia. }
        rewrite H0lt. cbv beta iota zeta.
        assert (H1 : 2 ^ (0 * ch_width ch) = 1). { simpl. reflexivity. }
        assert (H2 : size - 0 * ch_width ch = size). { simpl. exact (Nat.sub_0_r size). }
        rewrite H1, H2.
        rewrite Nat.div_1_r.
        reflexivity.
    + (* k' = S k'', j = S (S k'') *)
      destruct (S k'' <? data_cycles size (ch_width ch)) eqn:Hlt.
      * (* S k'' < dc: state = data *)
        assert (Hst : tx_exp_st ch size v (S (S k'')) = mkTxState txs_data size v (S k'')).
        { unfold tx_exp_st.
          cbv beta iota zeta.
          assert (Hs0 : (S k'' =? 0) = false).
          { destruct (S k'' =? 0) eqn:H.
            + apply (proj1 (Nat.eqb_eq _ _)) in H. exfalso. lia.
            + reflexivity. }
          rewrite Hs0. cbv beta iota zeta.
          rewrite Hlt. cbv beta iota zeta.
          reflexivity. }
        rewrite Hst.
        rewrite (tx_out_data ch size v (S k'')).
        unfold tx_signals. cbv beta iota zeta.
        rewrite Hlt. cbv beta iota zeta.
        reflexivity.
      * (* S k'' >= dc *)
        destruct (S k'' =? data_cycles size (ch_width ch)) eqn:Heq.
        ** (* S k'' = dc: state = stop *)
          assert (Hst : tx_exp_st ch size v (S (S k'')) = mkTxState txs_stop size v (data_cycles size (ch_width ch))).
          { unfold tx_exp_st.
            cbv beta iota zeta.
            assert (Hs0 : (S k'' =? 0) = false).
            { destruct (S k'' =? 0) eqn:H.
              + apply (proj1 (Nat.eqb_eq _ _)) in H. exfalso. lia.
              + reflexivity. }
            rewrite Hs0. cbv beta iota zeta.
            rewrite Hlt. cbv beta iota zeta.
            rewrite Heq. cbv beta iota zeta.
            reflexivity. }
          rewrite Hst.
          rewrite (tx_out_stop ch size v (data_cycles size (ch_width ch))).
          unfold tx_signals. cbv beta iota zeta.
          rewrite Hlt. cbv beta iota zeta.
          rewrite Heq. cbv beta iota zeta.
          reflexivity.
        ** (* S k'' > dc: state = idle *)
          assert (Hst : tx_exp_st ch size v (S (S k'')) = mkTxState txs_idle 0 0 0).
          { unfold tx_exp_st.
            cbv beta iota zeta.
            assert (Hs0 : (S k'' =? 0) = false).
            { destruct (S k'' =? 0) eqn:H.
              + apply (proj1 (Nat.eqb_eq _ _)) in H. exfalso. lia.
              + reflexivity. }
            rewrite Hs0. cbv beta iota zeta.
            rewrite Hlt. cbv beta iota zeta.
            rewrite Heq. cbv beta iota zeta.
            reflexivity. }
          rewrite Hst.
          rewrite (tx_out_idle ch None).
          unfold tx_signals. cbv beta iota zeta.
          rewrite Hlt. cbv beta iota zeta.
          rewrite Heq. cbv beta iota zeta.
          reflexivity.
Qed.

(** [tx_fsm_conformance]: the TX FSM, driven by the single-request waveform
    [tx_req size v t0], produces exactly the protocol signal [tx_signals ch
    size v j] at every offset [j] from [t0]. This is the cycle-accurate
    conformance of the transmitter. *)
Lemma tx_fsm_conformance (ch : Channel) (size v t0 j : nat) :
  ch_width ch > 0 -> v < 2 ^ size ->
  snd (mealy_at (tx_fsm ch) (tx_req size v t0) (t0 + j)) = tx_signals ch size v j.
Proof.
  intros Hw Hv.
  rewrite (@mealy_at_out _ _ _ (tx_fsm ch) (tx_req size v t0) (t0 + j)).
  change ((tx_fsm ch).(mealy_out)) with (tx_out ch).
  rewrite (@mealy_at_state _ _ _ (tx_fsm ch) (tx_req size v t0) (t0 + j)).
  rewrite (tx_traj ch size v t0 j).
  rewrite (req_at size v t0 j).
  rewrite (tx_out_exp_st ch size v j Hw Hv).
  reflexivity.
Qed.

(** [rx_in ch size v t0] is the **receiver input waveform**: idle signals
    before [t0], and the TX protocol signals [tx_signals ch size v (t - t0)]
    from [t0] onward. This is exactly what the receiver sees on the channel
    when the transmitter starts a transfer at [t0]. *)
Definition rx_in (ch : Channel) (size v t0 : nat) : sig Signals :=
  fun t => if t <? t0 then mkSignals 0 false false else tx_signals ch size v (t - t0).

(** [rx_idle_up_to]: the receiver is in [rx_idle] at every cycle [t <= t0]
    when driven by [rx_in] — every cycle before [t0] carries an idle signal,
    and the idle state is stable under an idle signal. *)
Lemma rx_idle_up_to (ch : Channel) (size v t0 t : nat) :
  t <= t0 -> fsm_at (mealy_fsm (rx_fsm ch)) (rx_in ch size v t0) t = mkRxState rx_idle 0 0.
Proof.
  induction t as [| t' IHt]; intros Hle.
  - rewrite (@fsm_at_0 _ _ (mealy_fsm (rx_fsm ch)) (rx_in ch size v t0)).
    reflexivity.
  - assert (Hlt : t' < t0). { lia. }
    assert (Hreq : (rx_in ch size v t0) t' = mkSignals 0 false false).
    { unfold rx_in.
      assert (Hltb : (t' <? t0) = true).
      { apply (proj2 (Nat.ltb_lt _ _)). exact Hlt. }
      rewrite Hltb. cbv beta iota zeta.
      reflexivity. }
    rewrite (@fsm_at_step _ _ (mealy_fsm (rx_fsm ch)) (rx_in ch size v t0) t').
    assert (Hle' : t' <= t0). { lia. }
    rewrite (IHt Hle').
    rewrite Hreq.
    simpl.
    reflexivity.
Qed.

(** [rx_traj]: after the start cycle and [k] data cycles, the receiver is in
    [rx_data] with accumulator [rx_reconstruct_rec w size v k] and counter
    [k]. This is the accumulator invariant for the RX FSM. *)
Lemma rx_traj (ch : Channel) (size v t0 k : nat) :
  ch_width ch > 0 -> v < 2 ^ size ->
  k <= data_cycles size (ch_width ch) ->
  fsm_at (mealy_fsm (rx_fsm ch)) (rx_in ch size v t0) (t0 + 1 + k) =
    mkRxState rx_data (rx_reconstruct_rec (ch_width ch) size v k) k.
Proof.
  intros Hw Hv Hk.
  induction k as [| k' IHk].
  - (* k = 0: state at t0+1 = next rx_idle (start) = rx_data 0 0 *)
    rewrite Nat.add_0_r, Nat.add_1_r.
    rewrite (@fsm_at_step _ _ (mealy_fsm (rx_fsm ch)) (rx_in ch size v t0) t0).
    rewrite (rx_idle_up_to ch size v t0 t0 (Nat.le_refl t0)).
    assert (Hin : (rx_in ch size v t0) t0 = mkSignals 0 true false).
    { unfold rx_in.
      assert (Hge : (t0 <? t0) = false).
      { destruct (t0 <? t0) eqn:H.
        + apply (proj1 (Nat.ltb_lt _ _)) in H. exfalso. exact (Nat.lt_irrefl _ H).
        + reflexivity. }
      rewrite Hge. cbv beta iota zeta.
      rewrite Nat.sub_diag.
      simpl.
      reflexivity. }
    rewrite Hin.
    simpl.
    reflexivity.
  - (* k = S k' *)
    assert (Hklt : k' < data_cycles size (ch_width ch)). { lia. }
    rewrite Nat.add_succ_r.
    change (S (t0 + 1 + k')) with (S (t0 + 1 + k')).
    rewrite (@fsm_at_step _ _ (mealy_fsm (rx_fsm ch)) (rx_in ch size v t0) (t0 + 1 + k')).
    assert (Hkle : k' <= data_cycles size (ch_width ch)). { lia. }
    rewrite (IHk Hkle).
    assert (Hin : (rx_in ch size v t0) (t0 + 1 + k') =
      mkSignals ((v / 2 ^ (k' * ch_width ch)) mod 2 ^ (min (ch_width ch) (size - k' * ch_width ch))) false false).
    { unfold rx_in.
      assert (Hge : ((t0 + 1 + k') <? t0) = false).
      { destruct (t0 + 1 + k' <? t0) eqn:H.
        + apply (proj1 (Nat.ltb_lt _ _)) in H. exfalso. lia.
        + reflexivity. }
      rewrite Hge. cbv beta iota zeta.
      assert (Hsub : (t0 + 1 + k') - t0 = S k').
      { simpl. lia. }
      rewrite Hsub.
      unfold tx_signals. cbv beta iota zeta.
      assert (Hltb : (k' <? data_cycles size (ch_width ch)) = true).
      { apply (proj2 (Nat.ltb_lt _ _)). exact Hklt. }
      rewrite Hltb. cbv beta iota zeta.
      reflexivity. }
    rewrite Hin.
    simpl.
    unfold rx_reconstruct_rec.
    cbv beta iota zeta.
    assert (Hltb : (k' <? data_cycles size (ch_width ch)) = true).
    { apply (proj2 (Nat.ltb_lt _ _)). exact Hklt. }
    rewrite Hltb. cbv beta iota zeta.
    reflexivity.
Qed.

(** [rx_fsm_conformance]: the RX FSM, driven by the TX protocol signals
    starting at [t0], emits [Some v] at the stop cycle [t0 + dc + 1]. This is
    the cycle-accurate conformance of the receiver: the reconstructed value
    equals the transmitted value. *)
Lemma rx_fsm_conformance (ch : Channel) (size v t0 : nat) :
  ch_width ch > 0 -> v < 2 ^ size ->
  snd (mealy_at (rx_fsm ch) (rx_in ch size v t0) (t0 + data_cycles size (ch_width ch) + 1)) = Some v.
Proof.
  intros Hw Hv.
  rewrite (@mealy_at_out _ _ _ (rx_fsm ch) (rx_in ch size v t0) (t0 + data_cycles size (ch_width ch) + 1)).
  change ((rx_fsm ch).(mealy_out)) with (rx_out ch).
  rewrite (@mealy_at_state _ _ _ (rx_fsm ch) (rx_in ch size v t0) (t0 + data_cycles size (ch_width ch) + 1)).
  assert (Htime : t0 + data_cycles size (ch_width ch) + 1 = t0 + 1 + data_cycles size (ch_width ch)).
  { lia. }
  rewrite Htime.
  assert (Hdcle : data_cycles size (ch_width ch) <= data_cycles size (ch_width ch)). { lia. }
  rewrite (rx_traj ch size v t0 (data_cycles size (ch_width ch)) Hw Hv Hdcle).
  assert (Hacc : rx_reconstruct_rec (ch_width ch) size v (data_cycles size (ch_width ch)) = v).
  { assert (H1 : rx_reconstruct ch size v = rx_reconstruct_rec (ch_width ch) size v (data_cycles size (ch_width ch))).
    { reflexivity. }
    rewrite <- H1.
    rewrite (transfer_correct ch size v Hw Hv).
    reflexivity. }
  rewrite Hacc.
  assert (Hin : (rx_in ch size v t0) (t0 + 1 + data_cycles size (ch_width ch)) = mkSignals 0 false true).
  { unfold rx_in.
    assert (Hge : ((t0 + 1 + data_cycles size (ch_width ch)) <? t0) = false).
    { destruct (t0 + 1 + data_cycles size (ch_width ch) <? t0) eqn:H.
      + apply (proj1 (Nat.ltb_lt _ _)) in H. exfalso. lia.
      + reflexivity. }
    rewrite Hge. cbv beta iota zeta.
    assert (Hsub : (t0 + 1 + data_cycles size (ch_width ch)) - t0 = 1 + data_cycles size (ch_width ch)).
    { lia. }
    rewrite Hsub.
    rewrite Nat.add_1_l.
    unfold tx_signals. cbv beta iota zeta.
    assert (Hlt : (data_cycles size (ch_width ch) <? data_cycles size (ch_width ch)) = false).
    { destruct (data_cycles size (ch_width ch) <? data_cycles size (ch_width ch)) eqn:H.
      + apply (proj1 (Nat.ltb_lt _ _)) in H. exfalso. exact (Nat.lt_irrefl _ H).
      + reflexivity. }
    rewrite Hlt. cbv beta iota zeta.
    assert (Heq : (data_cycles size (ch_width ch) =? data_cycles size (ch_width ch)) = true).
    { apply (proj2 (Nat.eqb_eq _ _)). reflexivity. }
    rewrite Heq. cbv beta iota zeta.
    reflexivity. }
  rewrite Hin.
  simpl.
  reflexivity.
Qed.
