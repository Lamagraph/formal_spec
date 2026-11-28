(**
 * Datapath — the datapath layer of the co-processor.
 *
 * This is the **datapath layer** module of the [Arch] layer: it models the
 * co-processor's **channel abstraction** — a communication link between two
 * components, with a direction, a data width, a parameterized set of control
 * lines, connectors (transmitter/receiver state machines), and the transfer
 * protocol. It depends **only on Stdlib** (never on [Memory], [Bram], or
 * [INet]): the channel is a standalone datapath element.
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
 * * **(c) Control lines.** The **control lines** are signals alongside the
 *   data lines that manage the protocol. Their state in a cycle is a function
 *   [ctrl_lines = nat -> bool]: index 0 = **start**, index 1 = **stop**, and
 *   indices [2 ..] are **extensible** (handshake lines like ready/valid/ack).
 *   Making the control-line set a parameter (the count [ch_nctrl]) means
 *   adding handshake lines does not require redesign.
 * * **(d) Connectors.** Each end of the channel has a **connector** state
 *   machine: a **transmitter** ([tx_state]: idle → start → data → stop) that
 *   drives the data and control lines, and a **receiver** ([rx_state]: idle →
 *   data → done) that detects start/stop and captures the data. On a two-way
 *   channel each end can both transmit and receive (half-duplex).
 * * **(e) Transfer protocol.** The transfer protocol is: assert **start**
 *   (cycle 0) → drive the data over [ceil(size / width)] cycles (cycles
 *   [1 .. dc]) → assert **stop** (cycle [dc + 1]). The total cycle count is
 *   [transfer_cycles ch size = 2 + data_cycles size (ch_width ch)] (handshake
 *   overhead: start + stop, plus the data cycles).
 * * **(f) Data correctness.** The data chunks tile the bits of the value
 *   without overlap, and the receiver reconstructs the original value
 *   ([transfer_correct]).
 * * **(g) Positive width.** The data width is assumed **positive** (the
 *   degenerate [width = 0] case is not handled); lemmas that need it carry a
 *   [ch_width ch > 0] hypothesis.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.micromega.Lia.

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
    cycle), a **parameterized set of control lines** (core start/stop, with the
    set a parameter so handshake lines can be added without redesign),
    **connectors** (a transmitter and a receiver state machine at each end),
    and the **transfer protocol** (assert start → drive data over
    [ceil(size / width)] cycles → assert stop).

    **Direction** ([chan_dir]). [dir_one_way] (data flows one way) or
    [dir_two_way] (half-duplex — one direction at a time).

    **Data width** ([ch_width]). The number of data bits carried per cycle. A
    [size]-bit transfer takes [data_cycles size (ch_width ch) =
    ceil(size / ch_width)] data cycles (assuming the width is positive).

    **Control lines** ([ctrl_lines]). The control-line state in a cycle is a
    function [nat -> bool]: index 0 = **start**, index 1 = **stop**, and
    indices [2 ..] are **extensible** (handshake lines like ready/valid/ack).
    Making the control-line set a parameter (the count [ch_nctrl] of the
    [Channel]) means adding handshake lines does not require redesign.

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
    * [ch_width] — the **data width** (bits/cycle);
    * [ch_nctrl] — the **number of control lines** (index 0 = start, index 1 =
      stop, indices [2 ..] = extensible). *)
Record Channel := mkChannel {
  ch_dir : chan_dir;
  ch_width : nat;
  ch_nctrl : nat
}.

(** [ctrl_lines] is the **control-line state** in a cycle: a function from
    control-line index to bool. Index 0 = **start**, index 1 = **stop**, and
    indices [2 ..] are **extensible** (handshake lines like ready/valid/ack).
    Making the control-line set a parameter (the count [ch_nctrl] of the
    [Channel]) means adding handshake lines does not require redesign. *)
Definition ctrl_lines := nat -> bool.

(** [ctrl_start c] is the **start** control line (index 0) of [c]. *)
Definition ctrl_start (c : ctrl_lines) : bool := c 0.

(** [ctrl_stop c] is the **stop** control line (index 1) of [c]. *)
Definition ctrl_stop (c : ctrl_lines) : bool := c 1.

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
(** ** Properties of the channel *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers. These are standard facts about Euclidean division
   and powers of two, used only to discharge the obligations in
   [data_cycles_sane] and [transfer_correct] below. They are [Local] because
   they are proof scaffolding, not part of the module's public API. *)

(* [div_mul_le]: the quotient times the divisor is at most the dividend
   (Euclidean division: [n = (n/d)*d + n%d] with [n%d >= 0]). *)
Local Lemma div_mul_le (n d : nat) : d > 0 -> (n / d) * d <= n.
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
Local Lemma kw_lt_size (w size k' : nat) :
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
Local Lemma pow2_pos (n : nat) : 2 ^ n > 0.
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
Local Lemma no_carry (chunk lo sh cb : nat) :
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
Local Lemma min_identity (w size k' : nat) :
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
Local Lemma mod_split (v a b : nat) :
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
Local Lemma rx_reconstruct_inv (w size v : nat) (k : nat) :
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
