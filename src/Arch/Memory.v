(**
 * Memory — the RTL memory layout for the co-processor.
 *
 * This is the **RTL memory layout** module of the [Arch] layer: it models the
 * co-processor's on-chip memory — the interaction-net (IN) region, the
 * active-pairs stack, the wires region, and the isolated-agent-types table —
 * as a collection of [Bram.mem] instances, together with the bit-level
 * encoding of the IN region and the memory managers (allocators) for each
 * region.
 *
 * This module sits in the [Arch] layer of the {@ docs/design.md} layout: it
 * depends on [LamaGraph.Arch.Bram] (same layer) and Stdlib, and **never on
 * [INet]** (the dependency direction is acyclic and points downward).
 *
 * **The bit primitives** that the agent-encoding field layout builds on: the
 * IN region is viewed as a stream of bits grouped into [W]-bit words, and
 * [mem_bit] / [bits_get] read individual bits and runs of bits from that
 * stream, while [set_stream_bit] / [bits_set] write them back. [bits_set] is
 * the **inverse** of [bits_get] (see [bits_set_get]).
 *
 * **Design decisions** (recorded here because the rendered code is the
 * specification):
 * * **(a) Bit-stream view of the IN region.** The IN region is a [mem nat] of
 *   [W]-bit words. A *stream bit index* [i] addresses word [i / W], bit
 *   [i mod W] within that word (see [mem_bit]). Bits are ordered **LSB-first**:
 *   bit 0 is the least significant.
 * * **(b) Read and write primitives.** The read primitives ([mem_bit],
 *   [bits_get]) recover bits and runs of bits from the IN region (type
 *   recovery); the write primitives ([set_stream_bit], [bits_set]) place bits
 *   and runs of bits back. [bits_set] is the inverse of [bits_get]: writing a
 *   run and reading it back yields the written value masked to the run's
 *   length. The bit-level writer [bits_set] is defined here (rather than in
 *   the converter) because the reducer needs it to write agents and rewire
 *   port fields. The higher-level writers [agent_write] (write a whole agent:
 *   its payload and port fields) and [pf_rewrite] (rewrite a single port field
 *   in place) are built on [bits_set] and change only the IN region, leaving
 *   the allocator state (and every other memory field) untouched.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Bram.

(* [Stdlib.Arith.PeanoNat] opens [nat_scope], and [Stdlib.micromega.Lia] opens
   [Z_scope]. We reopen [nat_scope] explicitly, *after* the imports, so that the
   scope handling is self-documenting and consistent with the sibling [Arch]
   modules: the infix operators denote natural-number operations throughout
   this module (later-opened scopes win, so the final [Open Scope nat_scope]
   keeps them as natural-number operations despite [Z_scope] being open). The
   [lia] tactic discharges the small linear-arithmetic obligations in the
   proofs below. [Stdlib.Lists.List] provides the list operations ([length],
   [NoDup], [In], the append [++], …) used by the memory-layout definitions;
   lists are built with [::] and [nil] (the [x; y; …] literal notation is not
   used in this module). *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Bit stream *)

(** [mem_bit m W i] is the **stream bit** at index [i] of the IN region [m],
    where the region is a [mem nat] of [W]-bit words. Stream bit [i] lies in
    word [i / W], at bit position [i % W] within that word (bit 0 = least
    significant, i.e. the **LSB-first** ordering). Thus [mem_bit m W i] is bit
    [i % W] of the word [m (i / W)].

    This is the read primitive that the agent-encoding field layout (S2)
    builds on: a field occupying stream bits [start .. start+len-1] is read by
    [bits_get m W start len]. *)
Definition mem_bit (m : mem nat) (W : nat) (i : nat) : bool :=
  Nat.testbit (m (i / W)) (i mod W).

(** [bits_get m W start len] extracts the **run of [len] stream bits** starting
    at stream index [start] from the IN region [m] (a [mem nat] of [W]-bit
    words), returning them as a [nat] **LSB-first**: the result's bit [l] (for
    [l < len]) is the stream bit at index [start + l] (i.e. [mem_bit m W
    (start + l)]). Consequently the result satisfies [bits_get m W start len <
    2 ^ len] (see [bits_get_range]).

    The construction is by induction on [len]: [bits_get m W start 0 = 0], and
    [bits_get m W start (S l) = bits_get m W start l + (if mem_bit m W (start +
    l) then 2 ^ l else 0)] — the [l]-th bit of the result is stream bit
    [start + l], shifted up by [2 ^ l].

    [bits_set] (below) is the **inverse** of [bits_get]: it writes a run of
    bits back into the region, and [bits_get (bits_set m W start len v) W start
    len = v mod 2 ^ len] (see [bits_set_get]). *)
Fixpoint bits_get (m : mem nat) (W : nat) (start : nat) (len : nat) : nat :=
  match len with
  | O => O
  | S l => bits_get m W start l + (if mem_bit m W (start + l) then 2 ^ l else O)
  end.

(** [set_stream_bit m W i b] is the memory obtained from [m] by setting the
    **single stream bit** at index [i] to [b]: stream bit [i] (bit [i mod W]
    of word [i / W]) becomes [b], and every other stream bit is unchanged. It
    is the single-bit building block that [bits_set] composes. The word update
    is a [mem_update] of word [i / W] with bit [i mod W] set (when [b = true])
    or cleared (when [b = false]) via [Nat.setbit] / [Nat.clearbit]. *)
Definition set_stream_bit (m : mem nat) (W : nat) (i : nat) (b : bool) : mem nat :=
  mem_update nat m (i / W)
    (if b then Nat.setbit (m (i / W)) (i mod W)
     else Nat.clearbit (m (i / W)) (i mod W)).

(** [bits_set m W start len v] is the memory obtained from [m] by writing the
    **run of [len] stream bits** starting at stream index [start] to the bits
    of [v], **LSB-first**: for each [l < len], stream bit [start + l] is set to
    bit [l] of [v] ([Nat.testbit v l]), and every stream bit outside
    [start .. start+len-1] is unchanged. It is the **inverse** of [bits_get]:
    reading back the written run yields the written value masked to [len] bits
    ([bits_set_get]).

    The construction mirrors [bits_get] by induction on [len]:
    [bits_set m W start 0 v = m], and [bits_set m W start (S l) v] first sets
    the top stream bit [start + l] to [Nat.testbit v l] (via [set_stream_bit]),
    then writes the low [l] bits ([v mod 2 ^ l]) into the run
    [start .. start+l-1] (the recursive call). Thus the set of stream bits
    modified is exactly [start .. start+len-1].

    The word width [W] is assumed **positive** ([W > 0]) in the lemmas that
    divide by [W] (the stream-bit-to-word/bit decomposition is well-defined
    only then); the definition itself is total for any [W]. *)
Fixpoint bits_set (m : mem nat) (W : nat) (start : nat) (len : nat) (v : nat) : mem nat :=
  match len with
  | O => m
  | S l => bits_set (set_stream_bit m W (start + l) (Nat.testbit v l)) W start l (v mod 2 ^ l)
  end.

(**************************************************************************)
(** ** Properties of the bit primitives *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers. These are standard facts about [Nat.testbit]
   (number-first, index-second), [Nat.setbit] / [Nat.clearbit], and powers of
   two, used only to discharge the obligations in the bit-primitive lemmas
   below ([bits_get_range] / [bits_get_bit] / [bits_set_get] /
   [bits_set_outside] / [bits_set_idem] / [bits_set_range]). They are [Local]
   because they are proof scaffolding, not part of the module's public API. *)

(* [div2_lt]: halving a number strictly below [2*b] lands strictly below [b].
   Steps the [testbit_lt] / [testbit_add_pow] inductions down one bit. *)
Local Lemma div2_lt (a b : nat) : a < 2 * b -> Nat.div2 a < b.
Proof.
  intros H.
  destruct (Nat.Even_Odd_dec a) as [He | Ho].
  { (* [a] even: [a = 2 * (Nat.div2 a)]. *)
    rewrite (proj1 (proj1 (Nat.Even_Odd_double a)) He) in H.
    lia. }
  { (* [a] odd: [a = 2 * (Nat.div2 a) + 1]. *)
    rewrite (proj1 (proj2 (Nat.Even_Odd_double a)) Ho) in H.
    lia. }
Qed.

(* [div2_add_double]: halving [a + 2*b] is [Nat.div2 a + b] (the even summand
   [2*b] shifts entirely into the quotient). Used to step
   [testbit_add_pow] / [testbit_add_pow_low] down one bit. *)
Local Lemma div2_add_double (a b : nat) : Nat.div2 (a + 2 * b) = Nat.div2 a + b.
Proof.
  induction a as [|a' IHa'].
  { (* [a = 0]: [Nat.div2 (2*b) = b]. [change] keeps [2*b] unreduced so it
       matches [Nat.div2_double]. *)
    change (Nat.div2 (2 * b) = b).
    rewrite Nat.div2_double.
    reflexivity. }
  { (* [a = S a']: [S a' + 2*b = S (a' + 2*b)]; step on the parity of [a']. *)
    change (Nat.div2 (S (a' + 2 * b)) = Nat.div2 (S a') + b).
    destruct (Nat.Even_Odd_dec a') as [He | Ho].
    { (* [a'] even: [a' + 2*b] even, and [Nat.div2 (S x) = Nat.div2 x] for
         even [x] ([Nat.Even_div2]). *)
      assert (Hex : Nat.Even (a' + 2 * b)).
      { apply Nat.Even_Even_add.
        - assumption.
        - exists b.
          reflexivity. }
      rewrite <- (Nat.Even_div2 (a' + 2 * b) Hex).
      rewrite <- (Nat.Even_div2 a' He).
      exact IHa'. }
    { (* [a'] odd: [a' + 2*b] odd, and [Nat.div2 (S x) = S (Nat.div2 x)] for
         odd [x] ([Nat.Odd_div2]). *)
      assert (Hox : Nat.Odd (a' + 2 * b)).
      { apply Nat.Odd_add_l.
        - assumption.
        - exists b.
          reflexivity. }
      rewrite <- (Nat.Odd_div2 (a' + 2 * b) Hox).
      rewrite <- (Nat.Odd_div2 a' Ho).
      change (S (Nat.div2 (a' + 2 * b)) = S (Nat.div2 a' + b)).
      f_equal.
      exact IHa'. } }
Qed.

(* [odd_double_false]: [Nat.odd (2*n) = false] — an even number has its
   least-significant bit clear. Used by [testbit_add_pow_low] for the
   [l = 0] (parity) case. *)
Local Lemma odd_double_false (n : nat) : Nat.odd (2 * n) = false.
Proof.
  assert (He : Nat.even (2 * n) = true).
  { rewrite (Nat.even_mul 2 n).
    assert (He2 : Nat.even 2 = true).
    { apply (proj2 (Nat.even_spec 2)).
      exists 1.
      reflexivity. }
    rewrite He2.
    simpl.
    reflexivity. }
  (* [Nat.odd x = negb (Nat.even x)]; expose [Nat.even (2*n)] for the rewrite. *)
  change (negb (Nat.even (2 * n)) = false).
  rewrite He.
  simpl.
  reflexivity.
Qed.

(* [testbit_lt]: a number strictly below [2^l] has its [l]-th bit clear. *)
Local Lemma testbit_lt (a l : nat) : a < 2 ^ l -> Nat.testbit a l = false.
Proof.
  revert a.
  induction l as [|l IHl]; intros a H.
  { (* [l = 0]: [a < 2^0 = 1], so [a = 0]; bit 0 of 0 is clear. *)
    destruct a as [|a'].
    - simpl. reflexivity.
    - simpl in H.
      exfalso. lia. }
  { (* [l = S l]: [a < 2^(S l) = 2 * 2^l]; step down one bit. *)
    simpl.
    (* Goal: [Nat.testbit (Nat.div2 a) l = false]. *)
    change (a < 2 * 2 ^ l) in H.
    assert (Hdiv : Nat.div2 a < 2 ^ l) by (apply div2_lt; assumption).
    apply (IHl (Nat.div2 a)).
    assumption. }
Qed.

(* [testbit_add_pow]: adding [2^l] to a number strictly below [2^l] sets its
   [l]-th bit. *)
Local Lemma testbit_add_pow (a l : nat) : a < 2 ^ l -> Nat.testbit (a + 2 ^ l) l = true.
Proof.
  revert a.
  induction l as [|l IHl]; intros a H.
  { (* [l = 0]: [a < 2^0 = 1], so [a = 0]; bit 0 of [0 + 1 = 1] is set. *)
    destruct a as [|a'].
    - simpl. reflexivity.
    - simpl in H.
      exfalso. lia. }
  { (* [l = S l]: [H : a < 2^(S l)]; step down one bit. *)
    simpl.
    (* [simpl] expands [2^(S l)] to [2^l + (2^l + 0)]; restore the compact
       form so the [div2_add_double] subterm matches. *)
    change (Nat.testbit (Nat.div2 (a + 2 * 2 ^ l)) l = true).
    (* [Nat.div2 (a + 2 * 2^l) = Nat.div2 a + 2^l] by [div2_add_double]. *)
    assert (Hdiv : Nat.div2 (a + 2 * 2 ^ l) = Nat.div2 a + 2 ^ l).
    { now rewrite (div2_add_double a (2 ^ l)). }
    rewrite Hdiv.
    (* Goal: [Nat.testbit (Nat.div2 a + 2^l) l = true]. *)
    (* [Nat.div2 a < 2^l]: from [a < 2^(S l) = 2 * 2^l] by [div2_lt]. *)
    assert (Hdivlt : Nat.div2 a < 2 ^ l).
    { change (a < 2 * 2 ^ l) in H.
      apply div2_lt.
      assumption. }
    apply (IHl (Nat.div2 a)).
    assumption. }
Qed.

(* [testbit_add_pow_low]: adding [2^k] to a number strictly below [2^k] leaves
   every bit *below* [k] unchanged (no carry propagates downward). This is the
   "no carry into lower bits" fact that [bits_get_bit] uses when the extracted
   run's top bit is set but the queried bit is lower. *)
Local Lemma testbit_add_pow_low (a k l : nat) :
  a < 2 ^ k -> l < k -> Nat.testbit (a + 2 ^ k) l = Nat.testbit a l.
Proof.
  revert a l.
  induction k as [|k IHk]; intros a l H Hlk.
  { (* [k = 0]: [l < 0] is impossible. *)
    exfalso. lia. }
  { (* [k = S k]. *)
    destruct l as [|l'].
    { (* [l = 0]: [0 < S k]. Bit 0 is parity; [2^(S k) = 2 * 2^k] is even, so
         adding it does not change parity. *)
      (* [Nat.testbit n 0 = Nat.odd n]; keep [2^(S k)] compact so the
         [Nat.odd_add] subterm matches. *)
      change (Nat.odd (a + 2 ^ (S k)) = Nat.odd a).
      rewrite (Nat.odd_add a (2 ^ (S k))).
      (* Goal: [xorb (Nat.odd a) (Nat.odd (2^(S k))) = Nat.odd a]. *)
      assert (Hpar : Nat.odd (2 ^ (S k)) = false).
      { change (Nat.odd (2 * 2 ^ k) = false).
        exact (odd_double_false (2 ^ k)). }
      rewrite Hpar.
      (* [xorb b false = b]; [xorb] is stuck on [Nat.odd a], so case-split. *)
      destruct (Nat.odd a).
      - simpl. reflexivity.
      - simpl. reflexivity. }
    { (* [l = S l']: [S l' < S k]. Step down one bit. *)
      simpl.
      (* [simpl] expands [2^(S k)] to [2^k + (2^k + 0)]; restore the compact
         form so the [div2_add_double] subterm matches. *)
      change (Nat.testbit (Nat.div2 (a + 2 * 2 ^ k)) l' = Nat.testbit (Nat.div2 a) l').
      (* [Nat.div2 (a + 2 * 2^k) = Nat.div2 a + 2^k] by [div2_add_double]. *)
      assert (Hdiv : Nat.div2 (a + 2 * 2 ^ k) = Nat.div2 a + 2 ^ k).
      { now rewrite (div2_add_double a (2 ^ k)). }
      rewrite Hdiv.
      (* Goal: [Nat.testbit (Nat.div2 a + 2^k) l' = Nat.testbit (Nat.div2 a) l']. *)
      (* Apply the IH with [a' = Nat.div2 a], [k' = k], [l' = l']. *)
      apply (IHk (Nat.div2 a) l').
      { (* [Nat.div2 a < 2^k]: from [a < 2^(S k) = 2 * 2^k]. *)
        change (a < 2 * 2 ^ k) in H.
        apply div2_lt.
        assumption. }
      { (* [l' < k]: from [S l' < S k]. *)
        lia. } }
  }
Qed.

(* [pow2_pos]: [2^n] is strictly positive for every [n]. Discharges the
    [c <> 0] side-conditions of [Nat.mod_add] / [Nat.div_add] /
    [Nat.mod_mul_r] when the modulus or divisor is a power of two. Shared by
    the bit-primitive lemmas below and the agent-encoding lemmas further
    down (hoisted here so both sections can reuse it). *)
Local Lemma pow2_pos (n : nat) : 0 < 2 ^ n.
Proof.
  induction n.
  - simpl. lia.
  - assert (Hp : 2 ^ S n = 2 * 2 ^ n) by (apply Nat.pow_succ_r; lia).
    rewrite Hp.
    apply Nat.mul_pos_pos; [lia | assumption].
Qed.

(* [pow2_neq_0]: [2^n <> 0] — the [c <> 0] side-condition form of
    [pow2_pos]. *)
Local Lemma pow2_neq_0 (n : nat) : 2 ^ n <> 0.
Proof.
  intro H0.
  assert (Hpos : 0 < 2 ^ n) by apply pow2_pos.
  rewrite H0 in Hpos.
  lia.
Qed.

(* ------------------------------------------------------------------ *)

(** Extracting zero bits yields zero: [bits_get m W start 0 = 0]. *)
Lemma bits_get_zero (m : mem nat) (W start : nat) : bits_get m W start 0 = 0.
Proof.
  simpl. reflexivity.
Qed.

(** The extracted value is bounded by the number of bits:
    [bits_get m W start len < 2 ^ len]. This is the range guarantee that makes
    the LSB-first extraction well-defined (the result fits in [len] bits). *)
Lemma bits_get_range (m : mem nat) (W start len : nat) : bits_get m W start len < 2 ^ len.
Proof.
  induction len as [|l IHl]; simpl.
  { (* [len = 0]: [0 < 2^0 = 1]. *)
    lia. }
  { (* [len = S l]: [bits_get ... (S l) = bits_get ... l + (if _ then 2^l else 0)]. *)
    destruct (mem_bit m W (start + l)) eqn:Hb.
    { (* Top bit set: [bits_get ... l + 2^l < 2^l + 2^l = 2^(S l)]. *)
      lia. }
    { (* Top bit clear: [bits_get ... l + 0 = bits_get ... l < 2^l <= 2^(S l)]. *)
      lia. } }
Qed.

(** The **LSB-first extraction** property: for [l < len], the [l]-th bit of
    [bits_get m W start len] is exactly the stream bit at index [start + l]:
    [Nat.testbit (bits_get m W start len) l = mem_bit m W (start + l)].
    Together with [bits_get_range] this characterizes [bits_get] as the unique
    [len]-bit value whose bits are the stream bits [start .. start+len-1]. *)
Lemma bits_get_bit (m : mem nat) (W start len l : nat) :
  l < len -> Nat.testbit (bits_get m W start len) l = mem_bit m W (start + l).
Proof.
  induction len as [|l' IHlen]; intros Hll.
  { (* [len = 0]: [l < 0] is impossible. *)
    exfalso. lia. }
  { (* [len = S l']: [Hll : l < S l']. *)
    simpl.
    (* Goal: [testbit (bits_get ... l' + (if Hb then 2^l' else 0)) l =
               mem_bit m W (start + l)], where [Hb = mem_bit m W (start + l')]. *)
    destruct (mem_bit m W (start + l')) eqn:Hb.
    { (* [Hb = true]: the top bit of the run is set. *)
      (* Goal: [testbit (bits_get ... l' + 2^l') l = mem_bit m W (start + l)]. *)
      assert (Hle : l <= l') by lia.
      destruct (Nat.eqb l l') eqn:Heq.
      { (* [l = l']: the queried bit is the top bit. *)
        apply Nat.eqb_eq in Heq.
        subst l.
        (* Goal: [testbit (bits_get ... l' + 2^l') l' = mem_bit m W (start + l')]. *)
        assert (Hrange : bits_get m W start l' < 2 ^ l') by apply bits_get_range.
        rewrite (testbit_add_pow _ _ Hrange).
        (* Goal: [true = mem_bit m W (start + l')]. *)
        rewrite Hb.
        reflexivity. }
      { (* [l <> l']; with [l <= l'] this gives [l < l']. *)
        assert (Hne : l <> l').
        { intros Hlm.
          apply (proj2 (Nat.eqb_eq l l')) in Hlm.
          rewrite Hlm in Heq.
          discriminate. }
        assert (Hlt : l < l') by lia.
        (* The top bit [2^l'] does not affect the lower bit [l] (no carry
           downward), since [bits_get ... l' < 2^l']. *)
        assert (Hrange : bits_get m W start l' < 2 ^ l') by apply bits_get_range.
        rewrite (testbit_add_pow_low _ _ _ Hrange Hlt).
        (* Goal: [testbit (bits_get ... l') l = mem_bit m W (start + l)]. *)
        exact (IHlen Hlt). } }
    { (* [Hb = false]: the top bit of the run is clear. *)
      (* Goal: [testbit (bits_get ... l' + 0) l = mem_bit m W (start + l)]. *)
      (* [simpl] cannot reduce [x + 0] (variable first arg); use the lemma. *)
      rewrite Nat.add_0_r.
      (* Goal: [testbit (bits_get ... l') l = mem_bit m W (start + l)]. *)
      assert (Hle : l <= l') by lia.
      destruct (Nat.eqb l l') eqn:Heq.
      { (* [l = l']: the queried bit is the top bit, which is clear. *)
        apply Nat.eqb_eq in Heq.
        subst l.
        (* Goal: [testbit (bits_get ... l') l' = mem_bit m W (start + l')]. *)
        assert (Hrange : bits_get m W start l' < 2 ^ l') by apply bits_get_range.
        rewrite (testbit_lt _ _ Hrange).
        (* Goal: [false = mem_bit m W (start + l')]. *)
        rewrite Hb.
        reflexivity. }
      { (* [l <> l']; with [l <= l'] this gives [l < l']. *)
        assert (Hne : l <> l').
        { intros Hlm.
          apply (proj2 (Nat.eqb_eq l l')) in Hlm.
          rewrite Hlm in Heq.
          discriminate. }
        assert (Hlt : l < l') by lia.
        (* The clear top bit adds 0, so the lower bit [l] is unchanged. *)
        exact (IHlen Hlt). } }
  }
Qed.

(* ------------------------------------------------------------------ *)
(* Local proof helpers for the bit-level writer [bits_set]. Standard facts
   about [Nat.setbit] / [Nat.clearbit] / [Nat.testbit] used only to discharge
   the obligations of the [bits_set_*] lemmas below. [Local]: proof
   scaffolding, not part of the module's public API. *)

(* [set_stream_bit_target]: setting stream bit [i] to [b] makes stream bit
   [i] equal to [b]. *)
Local Lemma set_stream_bit_target (m : mem nat) (W i : nat) (b : bool) :
  mem_bit (set_stream_bit m W i b) W i = b.
Proof.
  unfold set_stream_bit, mem_bit, mem_update.
  destruct b.
  { (* [b = true]. Reduce the [mem_update]'s [if] (its guard is
       [Nat.eqb (i / W) (i / W) = true]) so the [Nat.setbit] subterm is exposed. *)
    assert (Heq : Nat.eqb (i / W) (i / W) = true).
    { now (apply (proj2 (Nat.eqb_eq _ _)); reflexivity). }
    rewrite Heq.
    simpl.
    rewrite (Nat.setbit_eqb (m (i / W)) (i mod W) (i mod W)).
    assert (Heq2 : (i mod W =? i mod W) = true).
    { now (apply (proj2 (Nat.eqb_eq _ _)); reflexivity). }
    rewrite Heq2.
    simpl.
    reflexivity. }
  { (* [b = false]. *)
    assert (Heq : Nat.eqb (i / W) (i / W) = true).
    { now (apply (proj2 (Nat.eqb_eq _ _)); reflexivity). }
    rewrite Heq.
    simpl.
    rewrite (Nat.clearbit_eqb (m (i / W)) (i mod W) (i mod W)).
    assert (Heq2 : (i mod W =? i mod W) = true).
    { now (apply (proj2 (Nat.eqb_eq _ _)); reflexivity). }
    rewrite Heq2.
    simpl.
    (* Goal: [X && false = false]; [simpl] leaves [X && false] stuck on [X],
       so case-split on it. *)
    destruct (Nat.testbit (m (i / W)) (i mod W)).
    - simpl. reflexivity.
    - simpl. reflexivity. }
Qed.

(* [set_stream_bit_other]: setting stream bit [i] leaves every other stream
   bit [j <> i] unchanged. *)
Local Lemma set_stream_bit_other (m : mem nat) (W i j : nat) (b : bool) :
  j <> i -> mem_bit (set_stream_bit m W i b) W j = mem_bit m W j.
Proof.
  intros Hne.
  unfold set_stream_bit, mem_bit, mem_update.
  (* [simpl] beta-reduces the [mem_update] lambda so the [Nat.eqb (j / W)
     (i / W)] guard is a direct subterm of the goal. *)
  simpl.
  destruct (Nat.eqb (j / W) (i / W)) eqn:Hword.
  { (* [Hword = true]: same word, [j / W = i / W]. Then [j mod W <> i mod W]
       (else [j = i], contradicting [Hne]). *)
    assert (Hword_eq : j / W = i / W).
    { exact (proj1 (Nat.eqb_eq (j / W) (i / W)) Hword). }
    assert (Hbit : j mod W <> i mod W).
    { intros Hbm.
      assert (Heqj : j = W * (j / W) + j mod W) by exact (Nat.div_mod_eq j W).
      assert (Heqi : i = W * (i / W) + i mod W) by exact (Nat.div_mod_eq i W).
      rewrite Hword_eq in Heqj.
      rewrite Hbm in Heqj.
      rewrite <- Heqi in Heqj.
      apply Hne in Heqj.
      exact Heqj. }
    destruct b.
    { (* [b = true]. *)
      simpl.
      rewrite (Nat.setbit_eqb (m (i / W)) (i mod W) (j mod W)).
      assert (Hneq : (i mod W =? j mod W) = false).
      { destruct (Nat.eqb (i mod W) (j mod W)) eqn:Hqb.
        - apply (proj1 (Nat.eqb_eq (i mod W) (j mod W))) in Hqb.
          symmetry in Hqb.
          apply Hbit in Hqb.
          exfalso.
          exact Hqb.
        - reflexivity. }
      rewrite Hneq.
      simpl.
      rewrite Hword_eq.
      reflexivity. }
    { (* [b = false]. *)
      simpl.
      rewrite (Nat.clearbit_eqb (m (i / W)) (i mod W) (j mod W)).
      assert (Hneq : (i mod W =? j mod W) = false).
      { destruct (Nat.eqb (i mod W) (j mod W)) eqn:Hqb.
        - apply (proj1 (Nat.eqb_eq (i mod W) (j mod W))) in Hqb.
          symmetry in Hqb.
          apply Hbit in Hqb.
          exfalso.
          exact Hqb.
        - reflexivity. }
      rewrite Hneq.
      simpl.
      rewrite Hword_eq.
      (* Goal: [X = X && true]; [simpl] leaves [X && true] stuck on [X], so
         case-split on it. *)
      destruct (Nat.testbit (m (i / W)) (j mod W)).
      - simpl. reflexivity.
      - simpl. reflexivity. } }
  { (* [Hword = false]: different words, the [else] branch [m (j / W)]; the
       bit is unchanged. *)
    simpl.
    reflexivity. }
Qed.

(* [mod_pow_succ]: [v mod 2^(S l)] splits into the low [l] bits ([v mod 2^l])
   plus the [l]-th bit of [v] shifted up by [2^l]:
   [v mod (2 * 2^l) = v mod 2^l + (if testbit v l then 2^l else 0)]. The
   [l]-th bit of [v] is the parity of [v / 2^l]. Closes the [bits_set_get]
   round-trip. *)
Local Lemma mod_pow_succ (v l : nat) :
  v mod (2 * 2 ^ l) = v mod 2 ^ l + (if Nat.testbit v l then 2 ^ l else 0).
Proof.
  rewrite <- Nat.mul_comm.
  assert (H2 : 2 <> 0) by lia.
  rewrite (Nat.mod_mul_r v (2 ^ l) 2 (pow2_neq_0 l) H2).
  rewrite <- (Nat.testbit_spec' v l).
  destruct (Nat.testbit v l).
  { (* [testbit v l = true]: the [l]-th bit contributes [2^l]. *)
    simpl.
    rewrite Nat.mul_1_r.
    reflexivity. }
  { (* [testbit v l = false]: the [l]-th bit contributes [0]. *)
    simpl.
    rewrite Nat.mul_0_r.
    reflexivity. }
Qed.

 (* [pow2_le]: powers of two are monotone in the exponent:
    [a <= b -> 2^a <= 2^b]. Stdlib has no pow-monotonicity lemma, so this
    small fact is proved locally. *)
 Local Lemma pow2_ge_1 (k : nat) : 1 <= 2 ^ k.
Proof.
  induction k as [|k IHk]; simpl.
  { lia. }
  { (* [2^(S k) = 2 * 2^k >= 2^k >= 1]. *)
    change (2 ^ (S k)) with (2 * 2 ^ k).
    assert (H1 : 2 ^ k <= 2 * 2 ^ k) by lia.
    apply (Nat.le_trans 1 (2 ^ k) (2 * 2 ^ k)).
    - exact IHk.
    - exact H1. }
Qed.

Local Lemma pow2_le (a b : nat) : a <= b -> 2 ^ a <= 2 ^ b.
Proof.
  intro Hab.
  (* [b = a + (b - a)], so [2^b = 2^a * 2^(b - a)] with [2^(b - a) >= 1]. *)
  assert (Hb : b = a + (b - a)).
  { lia. }
  rewrite Hb.
  rewrite (Nat.pow_add_r 2 a (b - a)).
  (* Goal: [2^a <= 2^a * 2^(b - a)]; since [2^(b - a) >= 1],
     [2^a * 2^(b - a) >= 2^a * 1 = 2^a]. *)
  assert (H1 : 1 <= 2 ^ (b - a)) by (apply pow2_ge_1).
  assert (H2 : 1 * 2 ^ a <= 2 ^ (b - a) * 2 ^ a).
  { exact (Nat.mul_le_mono_r 1 (2 ^ (b - a)) (2 ^ a) H1). }
  rewrite Nat.mul_1_l in H2.
  rewrite <- Nat.mul_comm in H2.
  exact H2.
Qed.

 (* [testbit_ge_lt]: a number below [2^W] has no bits at or above [W]:
    [a < 2^W -> W <= j -> testbit a j = false]. Generalizes [testbit_lt]
    from the single position [W] to all positions [j >= W]. *)
 Local Lemma testbit_ge_lt (a W j : nat) :
   a < 2 ^ W -> W <= j -> Nat.testbit a j = false.
 Proof.
   intros Hlt Hle.
   apply testbit_lt.
   exact (Nat.lt_le_trans a (2 ^ W) (2 ^ j) Hlt (pow2_le W j Hle)).
 Qed.

  (* [lt_pow2_testbit]: the converse of [testbit_ge_lt]: if every bit of [n]
     at or above [W] is clear, then [n < 2^W]. For [n <> 0] this is
     [Nat.log2_lt_pow2] plus the observation that [log2 n < W]: if
     [W <= log2 n], then bit [log2 n] of [n] is both true
     ([Nat.bit_log2]) and false ([Hhigh]). *)
  Local Lemma lt_pow2_testbit (n W : nat) :
    (forall j : nat, W <= j -> Nat.testbit n j = false) -> n < 2 ^ W.
  Proof.
    intros Hhigh.
    destruct (Nat.eqb n 0) eqn:Hq.
    { (* [n = 0]: [0 < 2^W]. *)
      apply (proj1 (Nat.eqb_eq n 0)) in Hq.
      subst n.
      exact (pow2_pos W). }
    { (* [n <> 0]. *)
      assert (Hne : n <> 0).
      { intro H.
        assert (Ht : (n =? 0) = true).
        { apply (proj2 (Nat.eqb_eq n 0)).
          exact H. }
        rewrite Ht in Hq.
        discriminate Hq. }
      assert (Hpos : 0 < n) by lia.
      apply (proj2 (Nat.log2_lt_pow2 n W Hpos)).
      destruct (Nat.log2 n <? W) eqn:Hq2.
      { (* [log2 n < W]: done. *)
        apply (proj1 (Nat.ltb_lt (Nat.log2 n) W)).
        exact Hq2. }
      { (* [W <= log2 n]: bit [log2 n] of [n] is both true and false. *)
        assert (Hle : W <= Nat.log2 n).
        { apply (proj1 (Nat.ltb_ge (Nat.log2 n) W)).
          exact Hq2. }
        assert (Hb : Nat.testbit n (Nat.log2 n) = true).
        { apply Nat.bit_log2.
          exact Hne. }
        specialize (Hhigh (Nat.log2 n) Hle).
        rewrite Hhigh in Hb.
        discriminate Hb. } }
  Qed.

(* [mod_lt]: the remainder of [a mod b] is bounded by [b]. *)
Local Lemma mod_lt (a b : nat) : 0 < b -> a mod b < b.
Proof.
  intro Hb.
  assert (H : 0 <= a mod b < b) by (apply Nat.mod_bound_pos; [apply Nat.le_0_l | assumption]).
  exact (proj2 H).
Qed.

(* [bits_set_agree]: two memories that agree outside the write region
   [start .. start+l-1] produce [bits_set] results that agree everywhere.
   The "extensionality" step for [bits_set_idem]: writing the same value [v1]
   into the same region of two memories that match outside the region yields
   memories that match everywhere (inside the region both hold [v1]'s bits,
   outside both are unchanged). *)
Local Lemma bits_set_agree (m1 m2 : mem nat) (W start l : nat) (v1 : nat) :
  (forall i, i < start \/ i >= start + l -> mem_bit m1 W i = mem_bit m2 W i) ->
  forall i, mem_bit (bits_set m1 W start l v1) W i = mem_bit (bits_set m2 W start l v1) W i.
Proof.
  revert v1 m2 m1.
  induction l as [|l' IHl']; intros v1 m2 m1 Hagree i.
  { (* [l = 0]: [bits_set m W start 0 v1 = m]; the premise covers all [i]
       (since [i < start \/ i >= start] is a tautology). *)
    simpl.
    destruct (Nat.lt_ge_cases i start) as [Hlt | Hge].
    { exact (Hagree i (or_introl Hlt)). }
    { exact (Hagree i (ltac:(lia))). } }
  { (* [l = S l']. *)
    simpl.
    set (m1' := set_stream_bit m1 W (start + l') (Nat.testbit v1 l')).
    set (m2' := set_stream_bit m2 W (start + l') (Nat.testbit v1 l')).
    change (mem_bit (bits_set m1' W start l' (v1 mod 2 ^ l')) W i
          = mem_bit (bits_set m2' W start l' (v1 mod 2 ^ l')) W i).
    (* [m1'] and [m2'] agree outside [start .. start+l'-1]. *)
    assert (Hagree' : forall j, j < start \/ j >= start + l' -> mem_bit m1' W j = mem_bit m2' W j).
    { intros j Hout.
      change (mem_bit (set_stream_bit m1 W (start + l') (Nat.testbit v1 l')) W j
            = mem_bit (set_stream_bit m2 W (start + l') (Nat.testbit v1 l')) W j).
      destruct Hout as [Hlt | Hge].
      { (* [j < start]: [j <> start + l']; both sides reduce to [m1]/[m2]. *)
        assert (Hne : j <> start + l').
        { intros Heq.
          rewrite Heq in Hlt.
          lia. }
        rewrite (set_stream_bit_other _ _ _ _ _ Hne).
        rewrite (set_stream_bit_other _ _ _ _ _ Hne).
        exact (Hagree j (or_introl Hlt)). }
      { (* [j >= start + l']. *)
        destruct (Nat.eqb j (start + l')) eqn:Heq.
        { (* [j = start + l']: both sides are [testbit v1 l']. *)
          apply (proj1 (Nat.eqb_eq j (start + l'))) in Heq.
          subst j.
          rewrite (set_stream_bit_target _ _ _ _).
          rewrite (set_stream_bit_target _ _ _ _).
          reflexivity. }
        { (* [j <> start + l']. *)
          assert (Hne : j <> start + l').
          { intros Heqj.
            assert (Ht : (j =? start + l') = true).
            { apply (proj2 (Nat.eqb_eq j (start + l'))).
              exact Heqj. }
            rewrite Ht in Heq.
            discriminate Heq. }
          rewrite (set_stream_bit_other _ _ _ _ _ Hne).
          rewrite (set_stream_bit_other _ _ _ _ _ Hne).
          (* [j >= start + l'] and [j <> start + l'] give [j >= start + S l']. *)
          assert (Hge' : j >= start + S l').
          { rewrite Nat.add_succ_r.
            apply (proj2 (Nat.le_neq (start + l') j)).
            split.
            - exact Hge.
            - exact (Nat.neq_sym j (start + l') Hne). }
          exact (Hagree j (or_intror Hge')). } } }
    apply (IHl' (v1 mod 2 ^ l') m2' m1' Hagree').
  }
Qed.

(* [setbit_lt_pow2]: setting a bit below [W] of a word below [2^W] keeps it
   below [2^W] (the set bit is within the word width, so no bit at or above
   position [W] is introduced). *)
Local Lemma setbit_lt_pow2 (a n W : nat) :
  a < 2 ^ W -> n < W -> Nat.setbit a n < 2 ^ W.
Proof.
  intros Ha Hn.
  apply lt_pow2_testbit.
  intros j HjW.
  rewrite (Nat.setbit_eqb a n j).
  (* [(n =? j) = false] since [n < W <= j]. *)
  assert (Hne : (n =? j) = false).
  { destruct (Nat.eqb n j) eqn:Hq.
    { apply (proj1 (Nat.eqb_eq n j)) in Hq.
      exfalso.
      lia. }
    { reflexivity. } }
  rewrite Hne.
  (* [Nat.testbit a j = false] by [testbit_ge_lt]. *)
  rewrite (testbit_ge_lt a W j Ha HjW).
  simpl.
  reflexivity.
Qed.

(* [clearbit_lt_pow2]: clearing a bit of a word below [2^W] keeps it below
   [2^W] (clearing a bit can only clear bits, never set a high one). *)
Local Lemma clearbit_lt_pow2 (a n W : nat) :
  a < 2 ^ W -> n < W -> Nat.clearbit a n < 2 ^ W.
Proof.
  intros Ha Hn.
  apply lt_pow2_testbit.
  intros j HjW.
  rewrite (Nat.clearbit_eqb a n j).
  (* [(n =? j) = false] since [n < W <= j], so [negb (n =? j) = true]. *)
  assert (Hne : (n =? j) = false).
  { destruct (Nat.eqb n j) eqn:Hq.
    { apply (proj1 (Nat.eqb_eq n j)) in Hq.
      exfalso.
      lia. }
    { reflexivity. } }
  rewrite Hne.
  (* [Nat.testbit a j = false] by [testbit_ge_lt]; [false && true = false]. *)
  rewrite (testbit_ge_lt a W j Ha HjW).
  simpl.
  reflexivity.
Qed.

(* [set_stream_bit_range]: a single-bit write preserves the word-width bound:
   if every word of [m] is below [2^W], so is every word of
   [set_stream_bit m W i b] (only bit [i mod W < W] of word [i / W] is
   flipped). *)
Local Lemma set_stream_bit_range (m : mem nat) (W i : nat) (b : bool) :
  0 < W -> (forall w, m w < 2 ^ W) -> forall w, (set_stream_bit m W i b) w < 2 ^ W.
Proof.
  intros HW Hbound w.
  unfold set_stream_bit, mem_update.
  simpl.
  destruct (Nat.eqb w (i / W)) eqn:Hword.
  { (* [w = i / W]: the word is updated; only bit [i mod W < W] is flipped. *)
    apply (proj1 (Nat.eqb_eq w (i / W))) in Hword.
    subst w.
    assert (Hbit : i mod W < W).
    { apply mod_lt.
      assumption. }
    destruct b.
    { (* [b = true]: [Nat.setbit (m (i/W)) (i mod W) < 2^W]. *)
      apply (setbit_lt_pow2 (m (i / W)) (i mod W) W).
      { exact (Hbound (i / W)). }
      { assumption. } }
    { (* [b = false]: [Nat.clearbit (m (i/W)) (i mod W) < 2^W]. *)
      apply (clearbit_lt_pow2 (m (i / W)) (i mod W) W).
      { exact (Hbound (i / W)). }
      { assumption. } } }
  { (* [w <> i / W]: the word is untouched. *)
    exact (Hbound w). }
Qed.

(* ------------------------------------------------------------------ *)

(** Writing a run never touches a stream bit outside the run: if
    [i < start] or [i >= start + len], then
    [mem_bit (bits_set m W start len v) W i = mem_bit m W i]. This is the
    "no side effects outside the write region" guarantee that makes
    [bits_set] a localized update. *)
Lemma bits_set_outside (m : mem nat) (W start len i : nat) (v : nat) :
  (i < start \/ i >= start + len) -> mem_bit (bits_set m W start len v) W i = mem_bit m W i.
Proof.
  revert v.
  revert m.
  induction len as [|l IHl]; intros m v Hout.
  { (* [len = 0]: [bits_set m W start 0 v = m]. *)
    simpl.
    reflexivity. }
  { (* [len = S l]: [bits_set m W start (S l) v = bits_set m' W start l v']
       with [m' = set_stream_bit m W (start+l) (testbit v l)],
       [v' = v mod 2^l]. *)
    simpl.
    set (m' := set_stream_bit m W (start + l) (Nat.testbit v l)).
    set (v' := v mod 2 ^ l).
    change (mem_bit (bits_set m' W start l v') W i = mem_bit m W i).
    destruct Hout as [Hlt | Hge].
    { (* [i < start]: IH applies to [m']/[v'] (premise [i < start]);
         [i <> start + l]. *)
      assert (Hne : i <> start + l).
      { intros Heq.
        rewrite Heq in Hlt.
        lia. }
      rewrite (IHl m' v' (or_introl Hlt)).
      change (mem_bit (set_stream_bit m W (start + l) (Nat.testbit v l)) W i
            = mem_bit m W i).
      rewrite (set_stream_bit_other _ _ _ _ _ Hne).
      reflexivity. }
    { (* [i >= start + S l]: IH applies (premise [i >= start + l]);
         [i <> start + l]. *)
      assert (Hge' : i >= start + l) by lia.
      assert (Hne : i <> start + l).
      { intros Heq.
        rewrite Heq in Hge.
        lia. }
      rewrite (IHl m' v' (or_intror Hge')).
      change (mem_bit (set_stream_bit m W (start + l) (Nat.testbit v l)) W i
            = mem_bit m W i).
      rewrite (set_stream_bit_other _ _ _ _ _ Hne).
      reflexivity. } }
Qed.

(** Reading back a written run yields the written value masked to the run's
    length: [bits_get (bits_set m W start len v) W start len = v mod 2^len].
    This is the **round-trip** (inverse) property: [bits_set] is the inverse
    of [bits_get] on the written region. *)
Lemma bits_set_get (m : mem nat) (W start len : nat) (v : nat) :
  bits_get (bits_set m W start len v) W start len = v mod 2 ^ len.
Proof.
  revert v.
  revert m.
  induction len as [|l IHl]; intros m v.
  { (* [len = 0]: both sides [0] ([2^0 = 1], [v mod 1 = 0]). *)
    rewrite (Nat.pow_0_r 2).
    rewrite Nat.mod_1_r.
    simpl.
    reflexivity. }
  { (* [len = S l]: [bits_set m W start (S l) v = bits_set m' W start l v']
       with [m' = set_stream_bit m W (start+l) (testbit v l)],
       [v' = v mod 2^l]. *)
    simpl.
    (* LOW part: [bits_get (bits_set m' W start l v') W start l = v' mod 2^l]
       by IH. *)
    rewrite (IHl (set_stream_bit m W (start + l) (Nat.testbit v l)) (v mod 2 ^ l)).
    (* [(v mod 2^l) mod 2^l = v mod 2^l] since [v mod 2^l < 2^l]. *)
    rewrite (Nat.mod_small (v mod 2 ^ l) (2 ^ l)
                 (mod_lt v (2 ^ l) (pow2_pos l))).
    (* TOP part: the recursive [bits_set m' W start l v'] writes into
       [start .. start+l-1], which excludes [start+l]; so the top bit is
       unchanged by the recursion. *)
    rewrite (bits_set_outside (set_stream_bit m W (start + l) (Nat.testbit v l)) W start l (start + l) (v mod 2 ^ l) (ltac:(lia))).
    (* [mem_bit (set_stream_bit m W (start+l) (testbit v l)) W (start+l) =
       testbit v l]. *)
    rewrite (set_stream_bit_target m W (start + l) (Nat.testbit v l)).
    (* Goal: [v mod 2^l + (if testbit v l then 2^l else 0) = v mod 2^(S l)];
       [simpl] reduced the RHS to [v mod (2^l + (2^l + 0))], which is
       convertible to [v mod (2 * 2^l)]. *)
    change (v mod 2 ^ l + (if Nat.testbit v l then 2 ^ l else 0)
          = v mod (2 * 2 ^ l)).
    (* [v mod (2 * 2^l) = v mod 2^l + (if testbit v l then 2^l else 0)] by
       [mod_pow_succ]. *)
    rewrite (mod_pow_succ v l).
    reflexivity. }
Qed.

(** Writing the same run twice is idempotent, pointwise: for every stream bit
    [i], [mem_bit (bits_set (bits_set m W start len v) W start len v) W i =
    mem_bit (bits_set m W start len v) W i]. Writing a run is a fixed point:
    the second write changes nothing. This is the form consumed by the
    reducer-correctness proofs (which reason about decoded bits, not memory
    identity). *)
Lemma bits_set_idem (m : mem nat) (W start len i : nat) (v : nat) :
  mem_bit (bits_set (bits_set m W start len v) W start len v) W i = mem_bit (bits_set m W start len v) W i.
Proof.
  induction len as [|l IHl].
  { (* [len = 0]: [bits_set m W start 0 v = m]. *)
    intros.
    simpl.
    reflexivity. }
  { (* [len = S l]. *)
    simpl.
    set (m1 := set_stream_bit m W (start + l) (Nat.testbit v l)).
    set (v1 := v mod 2 ^ l).
    set (m2 := bits_set m1 W start l v1).
    set (m3 := set_stream_bit m2 W (start + l) (Nat.testbit v l)).
    (* [bits_set m W start (S l) v = m2] and
       [bits_set m2 W start (S l) v = bits_set m3 W start l v1]. *)
    change (mem_bit (bits_set m3 W start l v1) W i = mem_bit m2 W i).
    (* [m3] and [m1] agree outside [start .. start+l-1]. *)
    assert (Hagree : forall j, j < start \/ j >= start + l -> mem_bit m3 W j = mem_bit m1 W j).
    { intros j Hout.
      change (mem_bit (set_stream_bit m2 W (start + l) (Nat.testbit v l)) W j
            = mem_bit (set_stream_bit m W (start + l) (Nat.testbit v l)) W j).
      destruct Hout as [Hlt | Hge].
      { (* [j < start]: [j <> start + l]. *)
        assert (Hne : j <> start + l).
        { intros Heq.
          rewrite Heq in Hlt.
          lia. }
        (* [mem_bit m3 W j = mem_bit m2 W j]. *)
        rewrite (set_stream_bit_other _ _ _ _ _ Hne).
        (* [mem_bit m2 W j = mem_bit m1 W j] by [bits_set_outside] on [m2]. *)
        change (mem_bit (bits_set m1 W start l v1) W j = mem_bit m1 W j).
        rewrite (bits_set_outside m1 W start l j v1 (or_introl Hlt)).
        (* [mem_bit m1 W j = mem_bit m1 W j]. *)
        reflexivity. }
      { (* [j >= start + l]. *)
        destruct (Nat.eqb j (start + l)) eqn:Heq.
        { (* [j = start + l]: both sides are [testbit v l]. *)
          apply (proj1 (Nat.eqb_eq j (start + l))) in Heq.
          subst j.
          rewrite (set_stream_bit_target _ _ _ _).
          rewrite (set_stream_bit_target _ _ _ _).
          reflexivity. }
        { (* [j <> start + l]. *)
          assert (Hne : j <> start + l).
          { intros Heqj.
            assert (Ht : (j =? start + l) = true).
            { apply (proj2 (Nat.eqb_eq j (start + l))).
              exact Heqj. }
            rewrite Ht in Heq.
            discriminate Heq. }
          (* [mem_bit m3 W j = mem_bit m2 W j]. *)
          rewrite (set_stream_bit_other _ _ _ _ _ Hne).
          (* [mem_bit m2 W j = mem_bit m1 W j] by [bits_set_outside] on [m2]. *)
          change (mem_bit (bits_set m1 W start l v1) W j = mem_bit m1 W j).
          rewrite (bits_set_outside m1 W start l j v1 (or_intror Hge)).
          (* [mem_bit m1 W j = mem_bit m1 W j]. *)
          reflexivity. } } }
    (* [bits_set_agree]: [m3] and [m1] agree outside the region, so the
       [bits_set] results agree everywhere. *)
    apply (bits_set_agree m3 m1 W start l v1 Hagree).
  }
Qed.

(** Writing bits never overflows the word width: if [0 < W], [v < 2^len], and
    every word of [m] is below [2^W], then every word of
    [bits_set m W start len v] is below [2^W]. Only bits at positions [< W]
    within each word are flipped, so no word gains a bit at or above position
    [W]. *)
Lemma bits_set_range (m : mem nat) (W start len : nat) (v : nat) :
  0 < W -> v < 2 ^ len -> (forall w, m w < 2 ^ W) -> forall w, (bits_set m W start len v) w < 2 ^ W.
Proof.
  revert v.
  revert m.
  induction len as [|l IHl]; intros m v HW Hv Hbound w.
  { (* [len = 0]: [bits_set m W start 0 v = m]. *)
    simpl.
    exact (Hbound w). }
  { (* [len = S l]. *)
    simpl.
    (* [set_stream_bit m W (start+l) (testbit v l)] preserves the bound. *)
    assert (Hsbr : forall w, (set_stream_bit m W (start + l) (Nat.testbit v l)) w < 2 ^ W).
    { apply (set_stream_bit_range m W (start + l) (Nat.testbit v l)).
      { assumption. }
      { assumption. } }
    (* The recursive [bits_set ... l (v mod 2^l)] preserves the bound by IH;
       its value premise [v mod 2^l < 2^l] follows from [mod_lt]. *)
    assert (Hvl : v mod 2 ^ l < 2 ^ l).
    { apply mod_lt.
      apply pow2_pos. }
    apply (IHl (set_stream_bit m W (start + l) (Nat.testbit v l)) (v mod 2 ^ l)).
    { assumption. }
    { exact Hvl. }
    { exact Hsbr. } }
Qed.

(**************************************************************************)
(** ** Agent encoding *)

(** This section formalizes the **agent encoding** of the co-processor's
    interaction-net (IN) region: the bit layout of a *port field* and the
    way an agent is packed into whole [W]-bit words of the IN region.

    **The encoding.** An agent of arity [r] is a [k]-bit **payload**
    followed by [r+1] **port fields**, each [b = 1 + n + l + p] bits, laid
    out **LSB-first** as
    [[connected-flag (1) | agent-type (n) | agent-addr (l) | port-number (p)]]:
    the connected-flag at bit 0, the referenced agent's type at bits
    [1 .. 1+n-1], its virtual address at bits [1+n .. 1+n+l-1], and the port
    number at bits [1+n+l .. 1+n+l+p-1]. The fields after the flag are
    meaningful only when the port is connected ([pf_flag = true]). The
    agent's type is **not stored in the agent**: it is recovered from a
    *connected* port field that references it ([ref_type]); isolated agents
    (referenced by no other) carry their type in the external
    isolated-agent-types table (S5).

    **Parameters** ([EncParams]). The encoding is parametrized by three bit
    widths:
    * [ep_n] — the **agent-type** width [n] (bits);
    * [ep_p] — the **port-number** width [p] (bits);
    * [ep_l] — the **virtual-address** width [l] (bits).
    The port-field width [b] is **derived** from these as [b = 1 + n + l + p]
    (see [ep_b]) — one flag bit plus the three numeric fields. The **payload**
    width [k] is deliberately **not** a parameter of [EncParams]: it depends
    on the agent *type*, so it is supplied by the caller as an argument to
    the size and reader functions ([agent_bits], [agent_words],
    [agent_payload], [agent_pf], [valid_payload]).

    **Port fields** ([port_field], [pack_pf], [unpack_pf]). The four fields
    tile the [b] bits exactly ([pf_offsets_sane]). [pack_pf] places each
    field in its bit range and [unpack_pf] extracts them; under [valid_pf]
    (each field fits its range) they are mutual inverses ([unpack_pack_pf] /
    [pack_unpack_pf]).

    **Agent size** ([agent_bits], [agent_words]). An agent with a [k]-bit
    payload and arity [r] is [agent_bits P k r = k + (r+1) * b] bits — the
    size depends on the pair ([k], [r]), since the payload width [k] varies
    with the agent type. It is stored **word-aligned** in the IN region,
    occupying [agent_words P W k r = ceil(agent_bits P k r / W)] whole
    [W]-bit words (up to [W-1] bits wasted — Design Note 1). The
    word-aligned readers [agent_payload] / [agent_pf] recover the payload
    and the [j]-th port field of the agent at word [a] (whose first stream
    bit is [a * W]). *)

(** [EncParams] carries the three bit-width parameters of the agent encoding
    that are uniform over all agent types: [ep_n] (type width [n]), [ep_p]
    (port-number width [p]), [ep_l] (virtual-address width [l]). The
    port-field width [b] is derived from these (see [ep_b]). The **payload**
    width [k] is deliberately **not** a field: it depends on the agent type,
    so it is supplied by the caller as an argument to the size and reader
    functions ([agent_bits], [agent_words], [agent_payload], [agent_pf],
    [valid_payload]). *)
Record EncParams := mkEncParams {
  ep_n : nat;
  ep_p : nat;
  ep_l : nat
}.

(** [ep_b P] is the width [b] of a port field in bits: [b = 1 + n + l + p]
    (one flag bit + [n] type bits + [l] address bits + [p] port-number
    bits). This is the derived parameter of the agent encoding. *)
Definition ep_b (P : EncParams) : nat := 1 + ep_n P + ep_l P + ep_p P.

(** [port_field P] is one port field of the agent encoding:
    * [pf_flag] — the connected-flag (1 bit);
    * [pf_type] — the referenced agent's type ([n] bits);
    * [pf_addr] — the referenced agent's virtual address ([l] bits);
    * [pf_port] — the port number ([p] bits).
    The fields after the flag are meaningful only when [pf_flag = true]. *)
Record port_field (P : EncParams) := mkPortField {
  pf_flag : bool;
  pf_type : nat;
  pf_addr : nat;
  pf_port : nat
}.

(* [P] is recoverable from a [port_field] (through [pf_type], [pf_addr],
   [pf_port]), so make it implicit in the projections and the constructor:
   [pf_flag pf], [pf_type pf], …, and [mkPortField flag type addr port] read
   naturally. *)
Arguments pf_flag {P} _.
Arguments pf_type {P} _.
Arguments pf_addr {P} _.
Arguments pf_port {P} _.
Arguments mkPortField {P} _ _ _ _.

(** [valid_pf P pf] holds when every numeric field of [pf] fits its allotted
    bit width: [pf_type < 2^n], [pf_addr < 2^l], [pf_port < 2^p]. This is the
    range predicate that makes [pack_pf] / [unpack_pf] inverses (no field
    overflows into the next field's bit range). *)
Definition valid_pf (P : EncParams) (pf : port_field P) : Prop :=
  pf_type pf < 2 ^ ep_n P /\ pf_addr pf < 2 ^ ep_l P /\ pf_port pf < 2 ^ ep_p P.

(* Field offsets (LSB-first, within a [b]-bit port field). The four fields
   tile the [b] bits exactly (see [pf_offsets_sane]). *)

(** [pf_flag_off] — the offset (in bits) of the flag field: bit 0 (1 bit). *)
Definition pf_flag_off (P : EncParams) : nat := 0.

(** [pf_type_off] — the offset (in bits) of the type field: bit 1 ([n] bits). *)
Definition pf_type_off (P : EncParams) : nat := 1.

(** [pf_addr_off] — the offset (in bits) of the address field: bit [1 + n]
    ([l] bits). *)
Definition pf_addr_off (P : EncParams) : nat := 1 + ep_n P.

(** [pf_port_off] — the offset (in bits) of the port-number field: bit
    [1 + n + l] ([p] bits). *)
Definition pf_port_off (P : EncParams) : nat := 1 + ep_n P + ep_l P.

(** [unpack_pf P v] decodes the [b]-bit value [v] into a [port_field P] by
    extracting each field's bit range (LSB-first):
    * flag = bit 0 of [v] ([Nat.testbit v 0]);
    * type = bits [1 .. 1+n-1] = [(v / 2^1) mod 2^n];
    * addr = bits [1+n .. 1+n+l-1] = [(v / 2^(1+n)) mod 2^l];
    * port = bits [1+n+l .. 1+n+l+p-1] = [(v / 2^(1+n+l)) mod 2^p]. *)
Definition unpack_pf (P : EncParams) (v : nat) : port_field P :=
  mkPortField
    (Nat.testbit v 0)
    ((v / 2 ^ 1) mod 2 ^ ep_n P)
    ((v / 2 ^ (1 + ep_n P)) mod 2 ^ ep_l P)
    ((v / 2 ^ (1 + ep_n P + ep_l P)) mod 2 ^ ep_p P).

(** [pack_pf P pf] encodes a [port_field P] into a [b]-bit value by placing
    each field in its bit range (LSB-first): the flag at bit 0, the type at
    bits [1 .. 1+n-1], the address at bits [1+n .. 1+n+l-1], and the port
    number at bits [1+n+l .. 1+n+l+p-1]. Under [valid_pf P pf] (each field
    fits its range) this is the inverse of [unpack_pf] (see
    [unpack_pack_pf]). *)
Definition pack_pf (P : EncParams) (pf : port_field P) : nat :=
  (if pf_flag pf then 1 else 0) + 2 ^ 1 * pf_type pf
  + 2 ^ (1 + ep_n P) * pf_addr pf + 2 ^ (1 + ep_n P + ep_l P) * pf_port pf.

(** [valid_payload P k pl] holds when the [k]-bit payload [pl] fits its width:
    [pl < 2^k]. The width [k] is the per-type payload width, supplied by the
    caller. *)
Definition valid_payload (P : EncParams) (k pl : nat) : Prop := pl < 2 ^ k.

(** [agent_bits P k r] is the number of bits an agent with a [k]-bit payload
    and arity [r] occupies: the [k]-bit payload followed by [r+1] port fields
    of [b] bits each, i.e. [k + (r+1) * b]. The size depends on the pair
    ([k], [r]) — the payload width [k] varies with the agent type and is
    supplied by the caller. *)
Definition agent_bits (P : EncParams) (k r : nat) : nat := k + (r + 1) * ep_b P.

(** [agent_words P W k r] is the number of **whole [W]-bit words** an agent
    with a [k]-bit payload and arity [r] occupies:
    [ceil(agent_bits P k r / W)] = [(agent_bits P k r + W - 1) / W]. The
    agent is **word-aligned** (it starts at a word boundary), so up to [W-1]
    bits are wasted (Design Note 1). *)
Definition agent_words (P : EncParams) (W k r : nat) : nat :=
  (agent_bits P k r + W - 1) / W.

(** [agent_payload m W P k a] reads the [k]-bit payload of the agent at word
    [a] (whose first stream bit is [a * W]): [bits_get m W (a * W) k]. The
    width [k] is the per-type payload width, supplied by the caller. *)
Definition agent_payload (m : mem nat) (W : nat) (P : EncParams) (k a : nat) : nat :=
  bits_get m W (a * W) k.

(** [agent_pf m W P k a j] reads the [j]-th port field of the agent at word
    [a]: the [b]-bit run starting at stream bit [a * W + k + j * b], decoded
    by [unpack_pf]. The payload width [k] (which determines where the port
    fields begin) is the per-type payload width, supplied by the caller. *)
Definition agent_pf (m : mem nat) (W : nat) (P : EncParams) (k a j : nat) : port_field P :=
  unpack_pf P (bits_get m W (a * W + k + j * ep_b P) (ep_b P)).

(** [ref_type P pf] recovers the referenced agent's type from a port field
    [pf]: [Some (pf_type pf)] when the field is connected ([pf_flag pf =
    true]), else [None]. This is the type-recovery primitive: the type of
    the agent a *connected* port field references. Isolated agents
    (referenced by no other) carry their type in the external
    isolated-agent-types table (S5). *)
Definition ref_type (P : EncParams) (pf : port_field P) : option nat :=
  if pf_flag pf then Some (pf_type pf) else None.

(**************************************************************************)
(** ** Properties of the agent encoding *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers. Standard facts about division / modulo by powers
    of two, about packing a port field into its bit ranges, and about the
    parity of the packed value; used only to discharge the obligations in
    the lemmas below. They are [Local] because they are proof scaffolding,
    not part of the module's public API. *)

(* [mul_lt_mono]: strict monotonicity of multiplication in the right
    argument (positive multiplier). *)
Local Lemma mul_lt_mono (p x y : nat) : 0 < p -> x < y -> p * x < p * y.
Proof.
  intros Hp Hxy.
  assert (H1 : x + 1 <= y).
  { lia. }
  assert (H2 : p * (x + 1) <= p * y).
  { apply Nat.mul_le_mono_l.
    assumption. }
  rewrite Nat.mul_add_distr_l in H2.
  rewrite Nat.mul_1_r in H2.
  lia.
Qed.

(* [mul_lt_cancel]: cancellation of a positive multiplier in a strict
    inequality. *)
Local Lemma mul_lt_cancel (b x y : nat) : 0 < b -> b * x < b * y -> x < y.
Proof.
  intros Hb H.
  destruct (Nat.leb_spec y x) as [Hle | Hlt].
  { (* y <= x: b*y <= b*x, contradicting b*x < b*y. *)
    exfalso.
    assert (H2 : b * y <= b * x).
    { apply Nat.mul_le_mono_l.
      assumption. }
    lia. }
  { (* x < y. *)
    exact Hlt. }
Qed.

(* [div_lt_mul]: if [a < b * c] then [a / b < c] (positive divisor). *)
Local Lemma div_lt_mul (a b c : nat) : 0 < b -> a < b * c -> a / b < c.
Proof.
  intros Hb Ha.
  assert (Hd : a = b * (a / b) + a mod b).
  { apply Nat.div_mod_eq. }
  assert (H1 : b * (a / b) < b * c).
  { (* b*(a/b) <= a < b*c. *)
    assert (H2 : b * (a / b) <= a).
    { lia. }
    lia. }
  apply (mul_lt_cancel b (a / b) c).
  { assumption. }
  { assumption. }
Qed.

(* [add_mul_lt]: if [a < A] and [b < B] then [a + A * b < A * B]
    (positive [A]): [b] copies of [A] plus a low part below [A] cannot
    reach [B] copies of [A]. *)
Local Lemma add_mul_lt (a A b B : nat) : 0 < A -> a < A -> b < B -> a + A * b < A * B.
Proof.
  intros HA Ha Hb.
  assert (Hb1 : b + 1 <= B).
  { lia. }
  assert (H1 : a + A * b < A + A * b).
  { lia. }
  assert (H2 : A + A * b = A * (b + 1)).
  { rewrite Nat.mul_add_distr_l.
    rewrite Nat.mul_1_r.
    rewrite Nat.add_comm.
    reflexivity. }
  rewrite H2 in H1.
  assert (H3 : A * (b + 1) <= A * B).
  { apply Nat.mul_le_mono_l.
    assumption. }
  lia.
Qed.

(* [mod_pow_add]: masking [a + 2^l*port] with [2^l] yields [a] when
    [a < 2^l] ([2^l*port] is a multiple of [2^l]). The "keep the low [l]
    bits" step for the address field. *)
Local Lemma mod_pow_add (a l : nat) (port : nat) :
  a < 2 ^ l -> (a + 2 ^ l * port) mod 2 ^ l = a.
Proof.
  intro H.
  rewrite (Nat.mul_comm (2 ^ l) port).
  rewrite (Nat.mod_add a port (2 ^ l) (pow2_neq_0 l)).
  exact (Nat.mod_small a (2 ^ l) H).
Qed.

(* [mod_pow_add2]: masking [a + 2^n*addr + 2^(n+l)*port] with [2^n] yields
    [a] when [a < 2^n] (both [2^n*addr] and [2^(n+l)*port] are multiples of
    [2^n]). The "keep the low [n] bits" step for the type field. *)
Local Lemma mod_pow_add2 (a n l : nat) (addr port : nat) :
  a < 2 ^ n -> (a + 2 ^ n * addr + 2 ^ (n + l) * port) mod 2 ^ n = a.
Proof.
  intro H.
  assert (Hr : 2 ^ (n + l) * port = (2 ^ l * port) * 2 ^ n).
  { rewrite (Nat.pow_add_r 2 n l).
    rewrite <- Nat.mul_assoc.
    apply Nat.mul_comm. }
  rewrite Hr.
  rewrite (Nat.mod_add (a + 2 ^ n * addr) (2 ^ l * port) (2 ^ n) (pow2_neq_0 n)).
  rewrite (Nat.mul_comm (2 ^ n) addr).
  rewrite (Nat.mod_add a addr (2 ^ n) (pow2_neq_0 n)).
  exact (Nat.mod_small a (2 ^ n) H).
Qed.

(* [pack_form]: the packed port-field value
    [f + 2*type + 2^(1+n)*addr + 2^(1+n+l)*port] is
    [f + (type + 2^n*addr + 2^(n+l)*port) * 2] — i.e. the even tail is two
    times the "shifted-down" value. Used to expose the [Nat.div_add] form
    for the type field. *)
Local Lemma pack_form (f type addr port n l : nat) :
  f + 2 * type + 2 ^ (1 + n) * addr + 2 ^ (1 + n + l) * port
  = f + (type + 2 ^ n * addr + 2 ^ (n + l) * port) * 2.
Proof.
  change (2 ^ (1 + n)) with (2 * 2 ^ n).
  change (2 ^ (1 + n + l)) with (2 * 2 ^ (n + l)).
  rewrite (Nat.mul_add_distr_r (type + 2 ^ n * addr) (2 ^ (n + l) * port) 2).
  rewrite (Nat.mul_add_distr_r type (2 ^ n * addr) 2).
  rewrite (Nat.mul_comm type 2).
  rewrite (Nat.mul_comm (2 ^ n * addr) 2).
  rewrite (Nat.mul_comm (2 ^ (n + l) * port) 2).
  rewrite (Nat.mul_assoc 2 (2 ^ n) addr).
  rewrite (Nat.mul_assoc 2 (2 ^ (n + l)) port).
  rewrite (Nat.add_assoc f (2 * type + 2 * 2 ^ n * addr) (2 * 2 ^ (n + l) * port)).
  rewrite (Nat.add_assoc f (2 * type) (2 * 2 ^ n * addr)).
  reflexivity.
Qed.

(* [pack_form2]: the packed port-field value
    [f + 2*type + 2^(1+n)*addr + 2^(1+n+l)*port] is
    [f + 2*type + 2^(1+n) * (addr + 2^l*port)] — i.e. shifted right by
    [1+n] bits it is [addr + 2^l*port] (plus the low [1+n] bits). Used to
    expose the [Nat.div_add] form for the addr field. *)
Local Lemma pack_form2 (f type addr port n l : nat) :
  f + 2 * type + 2 ^ (1 + n) * addr + 2 ^ (1 + n + l) * port
  = f + 2 * type + 2 ^ (1 + n) * (addr + 2 ^ l * port).
Proof.
  assert (Hp : 2 ^ (1 + n + l) = 2 ^ (1 + n) * 2 ^ l) by (apply Nat.pow_add_r).
  assert (Hr : 2 ^ (1 + n + l) * port = 2 ^ (1 + n) * (2 ^ l * port)).
  { rewrite Hp.
    rewrite <- Nat.mul_assoc.
    reflexivity. }
  rewrite Hr.
  rewrite <- (Nat.add_assoc (f + 2 * type) (2 ^ (1 + n) * addr) (2 ^ (1 + n) * (2 ^ l * port))).
  rewrite <- (Nat.mul_add_distr_l (2 ^ (1 + n)) addr (2 ^ l * port)).
  reflexivity.
Qed.

(* [xorb_false_r]: [xorb b false = b] — dropping the redundant [false]
    operand of an exclusive-or. The Stdlib ships no such lemma. *)
Local Lemma xorb_false_r (b : bool) : xorb b false = b.
Proof.
  destruct b; simpl; reflexivity.
Qed.

(* [even_2_1pn]: [2^(1+n)] is even (it is [2 * 2^n]). *)
Local Lemma even_2_1pn (n : nat) : Nat.even (2 ^ (1 + n)) = true.
Proof.
  change (2 ^ (1 + n)) with (2 * 2 ^ n).
  rewrite (Nat.even_mul 2 (2 ^ n)).
  simpl.
  reflexivity.
Qed.

(* [even_2_1pnl]: [2^(1+n+l)] is even (it is [2 * 2^(n+l)]). *)
Local Lemma even_2_1pnl (n l : nat) : Nat.even (2 ^ (1 + n + l)) = true.
Proof.
  change (2 ^ (1 + n + l)) with (2 * 2 ^ (n + l)).
  rewrite (Nat.even_mul 2 (2 ^ (n + l))).
  simpl.
  reflexivity.
Qed.

(* [mod2_testbit]: the remainder modulo 2 is the flag bit:
    [v mod 2 = (if Nat.testbit v 0 then 1 else 0)]. *)
Local Lemma mod2_testbit (v : nat) : v mod 2 = (if Nat.testbit v 0 then 1 else 0).
Proof.
  remember (v mod 2) as r.
  destruct r as [| m].
  { (* r = 0: v = 2*(v/2), even, so testbit v 0 = false. *)
    assert (Hd0 : v = 2 * (v / 2) + v mod 2) by (apply Nat.div_mod_eq).
    rewrite <- Heqr in Hd0.
    rewrite Nat.add_0_r in Hd0.
    assert (He : Nat.even v = true).
    { rewrite Hd0.
      rewrite (Nat.even_mul 2 (v / 2)).
      simpl.
      reflexivity. }
    simpl.
    unfold Nat.odd.
    rewrite He.
    simpl.
    reflexivity. }
  { (* r = S m, S m < 2, so m = 0 and v mod 2 = 1. *)
    assert (Hb : v mod 2 < 2).
    { apply mod_lt.
      lia. }
    rewrite <- Heqr in Hb.
    assert (Hm : m = 0).
    { lia. }
    subst m.
    assert (Hd0 : v = 2 * (v / 2) + v mod 2) by (apply Nat.div_mod_eq).
    rewrite <- Heqr in Hd0.
    assert (He : Nat.even v = false).
    { rewrite Hd0.
      rewrite (Nat.even_add (2 * (v / 2)) 1).
      rewrite (Nat.even_mul 2 (v / 2)).
      simpl.
      reflexivity. }
    simpl.
    unfold Nat.odd.
    rewrite He.
    simpl.
    reflexivity. }
Qed.

(* [testbit0_of_pack]: bit 0 of the packed value
    [(if flag then 1 else 0) + 2*type + 2^(1+n)*addr + 2^(1+n+l)*port] is
    exactly [flag] — the flag term decides the parity and the even tail
    does not affect bit 0. This is the flag-field half of the round-trip. *)
Local Lemma testbit0_of_pack (flag : bool) (type addr port n l : nat) :
  Nat.testbit ((if flag then 1 else 0) + 2 * type + 2 ^ (1 + n) * addr + 2 ^ (1 + n + l) * port) 0 = flag.
Proof.
  change (Nat.testbit ((if flag then 1 else 0) + 2 * type + 2 ^ (1 + n) * addr + 2 ^ (1 + n + l) * port) 0)
    with (Nat.odd ((if flag then 1 else 0) + 2 * type + 2 ^ (1 + n) * addr + 2 ^ (1 + n + l) * port)).
  rewrite <- (Nat.add_assoc ((if flag then 1 else 0) + 2 * type) (2 ^ (1 + n) * addr) (2 ^ (1 + n + l) * port)).
  rewrite (Nat.odd_add ((if flag then 1 else 0) + 2 * type) (2 ^ (1 + n) * addr + 2 ^ (1 + n + l) * port)).
  assert (H1 : Nat.odd (2 ^ (1 + n) * addr + 2 ^ (1 + n + l) * port) = false).
  { (* the tail is a sum of even terms, hence even. *)
    unfold Nat.odd.
    rewrite (Nat.even_add (2 ^ (1 + n) * addr) (2 ^ (1 + n + l) * port)).
    rewrite (Nat.even_mul (2 ^ (1 + n)) addr).
    rewrite (Nat.even_mul (2 ^ (1 + n + l)) port).
    rewrite (even_2_1pn n).
    rewrite (even_2_1pnl n l).
    simpl.
    reflexivity. }
  rewrite H1.
  rewrite (xorb_false_r (Nat.odd ((if flag then 1 else 0) + 2 * type))).
  rewrite (Nat.odd_add (if flag then 1 else 0) (2 * type)).
  assert (H2 : Nat.odd (2 * type) = false).
  { (* 2*type is even. *)
    unfold Nat.odd.
    rewrite (Nat.even_mul 2 type).
    simpl.
    reflexivity. }
  rewrite H2.
  rewrite (xorb_false_r (Nat.odd (if flag then 1 else 0))).
  destruct flag.
  - simpl. reflexivity.
  - simpl. reflexivity.
Qed.

(* [agent_bits_pos]: an agent with a [k]-bit payload and arity [r] occupies
    at least one bit ([1 <= agent_bits P k r]) — the [r+1] port fields alone
    contribute [(r+1) * b >= b >= 1] bits, independently of [k]. Used to
    show the word count is positive. *)
Local Lemma agent_bits_pos (P : EncParams) (k r : nat) : 1 <= agent_bits P k r.
Proof.
  unfold agent_bits.
  assert (Hm : 1 <= (r + 1) * ep_b P).
  { apply Nat.le_trans with (1 * ep_b P).
    - rewrite Nat.mul_1_l. unfold ep_b. lia.
    - apply Nat.mul_le_mono_r. lia. }
  lia.
Qed.

(* [mod_mod_pow2]: masking twice by powers of two collapses to the smaller
    mask: when [b <= c], [(a mod 2^c) mod 2^b = a mod 2^b] (the low [b] bits
    are unchanged by the larger [2^c] mask). The "a remainder is stable under
    a coarser mask" step for the unpack round-trip. *)
Local Lemma mod_mod_pow2 (a b c : nat) : b <= c -> (a mod 2 ^ c) mod 2 ^ b = a mod 2 ^ b.
Proof.
  intro Hbc.
  assert (Hc : c = b + (c - b)).
  { lia. }
  assert (Hpow : 2 ^ c = 2 ^ b * 2 ^ (c - b)).
  { rewrite Hc at 1.
    rewrite (Nat.pow_add_r 2 b (c - b)).
    reflexivity. }
  assert (Hmult : 2 ^ c * (a / 2 ^ c) = 2 ^ b * (2 ^ (c - b) * (a / 2 ^ c))).
  { rewrite Hpow.
    rewrite <- Nat.mul_assoc.
    reflexivity. }
  assert (Hdm : a = 2 ^ c * (a / 2 ^ c) + a mod 2 ^ c) by (apply Nat.div_mod_eq).
  rewrite Hdm at 2.
  rewrite Hmult.
  rewrite <- (Nat.mul_comm (2 ^ (c - b) * (a / 2 ^ c)) (2 ^ b)).
  rewrite (Nat.add_comm (2 ^ (c - b) * (a / 2 ^ c) * 2 ^ b) (a mod 2 ^ c)).
  rewrite (Nat.mod_add (a mod 2 ^ c) (2 ^ (c - b) * (a / 2 ^ c)) (2 ^ b) (pow2_neq_0 b)).
  reflexivity.
Qed.

(* [div_mod_shift]: shifting a masked value down by [a] bits and re-masking
    with [2^b] equals masking the original value by [2^(a+b)] and shifting
    down by [a] bits: [(v mod 2^(a+b)) / 2^a = (v / 2^a) mod 2^b]. This is
    the "extract a bit range" identity underlying [unpack_pf]. *)
Local Lemma div_mod_shift (v a b : nat) :
  (v mod 2 ^ (a + b)) / 2 ^ a = (v / 2 ^ a) mod 2 ^ b.
Proof.
  assert (Hdiv : v / 2 ^ a = 2 ^ b * (v / 2 ^ (a + b)) + (v mod 2 ^ (a + b)) / 2 ^ a).
  { assert (Hdm : v = 2 ^ (a + b) * (v / 2 ^ (a + b)) + v mod 2 ^ (a + b)) by (apply Nat.div_mod_eq).
    rewrite Hdm at 1.
    rewrite (Nat.pow_add_r 2 a b) at 1.
    rewrite <- Nat.mul_assoc.
    rewrite (Nat.add_comm (2 ^ a * (2 ^ b * (v / 2 ^ (a + b)))) (v mod 2 ^ (a + b))).
    rewrite <- (Nat.mul_comm (2 ^ b * (v / 2 ^ (a + b))) (2 ^ a)).
    rewrite (Nat.div_add (v mod 2 ^ (a + b)) (2 ^ b * (v / 2 ^ (a + b))) (2 ^ a) (pow2_neq_0 a)).
    rewrite Nat.add_comm.
    reflexivity. }
  rewrite Hdiv.
  rewrite (Nat.add_comm (2 ^ b * (v / 2 ^ (a + b))) ((v mod 2 ^ (a + b)) / 2 ^ a)).
  rewrite <- (Nat.mul_comm (v / 2 ^ (a + b)) (2 ^ b)).
  rewrite (Nat.mod_add ((v mod 2 ^ (a + b)) / 2 ^ a) (v / 2 ^ (a + b)) (2 ^ b) (pow2_neq_0 b)).
  assert (Hr : v mod 2 ^ (a + b) < 2 ^ (a + b)) by (apply Nat.mod_bound_pos; [lia | apply pow2_pos]).
  assert (Hr2 : (v mod 2 ^ (a + b)) / 2 ^ a < 2 ^ b).
  { apply div_lt_mul.
    { apply pow2_pos. }
    { rewrite <- (Nat.pow_add_r 2 a b).
      exact Hr. } }
  rewrite (Nat.mod_small ((v mod 2 ^ (a + b)) / 2 ^ a) (2 ^ b) Hr2).
  reflexivity.
Qed.

(**************************************************************************)
(** ** Round-trip and sizing properties *)

(* ------------------------------------------------------------------ *)
(* Public lemmas about the agent encoding. These are the properties the
    rest of the specification relies on: the port-field offsets tile the
    [b] bits exactly, [pack_pf] / [unpack_pf] are mutual inverses under
    their range predicates, an arity-[r] agent occupies a whole number of
    words, and [ref_type] recovers the type of a connected port field. *)

(** The four port-field offsets tile the [b] bits exactly: the port-number
    field ends exactly at the end of the field ([pf_port_off P + ep_p P =
    ep_b P]). *)
Lemma pf_offsets_sane (P : EncParams) : pf_port_off P + ep_p P = ep_b P.
Proof.
  simpl. reflexivity.
Qed.

(** Packing then unpacking a valid port field is the identity: under
    [valid_pf P pf] (each field fits its bit range),
    [unpack_pf P (pack_pf P pf) = pf]. The "encode then decode" half of the
    round-trip — each field is recovered from its own bit range because the
    other fields sit in disjoint higher ranges. *)
Lemma unpack_pack_pf (P : EncParams) (pf : port_field P) :
  valid_pf P pf -> unpack_pf P (pack_pf P pf) = pf.
Proof.
  intro Hv.
  destruct Hv as [Hty [Had Hpo]].
  set (V := pack_pf P pf).
  set (U := unpack_pf P V).
  assert (Hf2 : (if pf_flag pf then 1 else 0) < 2).
  { destruct (pf_flag pf); simpl; lia. }
  assert (Hf : pf_flag U = pf_flag pf).
  { (* flag = bit 0 of the packed value. *)
    change (pf_flag U) with (Nat.testbit V 0).
    change V with (pack_pf P pf).
    unfold pack_pf.
    change (2 ^ 1) with 2.
    apply testbit0_of_pack. }
  assert (Ht : pf_type U = pf_type pf).
  { (* type = bits [1 .. 1+n-1]: shift right by 1, mask with [2^n]. *)
    change (pf_type U) with ((V / 2) mod 2 ^ ep_n P).
    change V with (pack_pf P pf).
    unfold pack_pf.
    change (2 ^ 1) with 2.
    rewrite (pack_form (if pf_flag pf then 1 else 0) (pf_type pf) (pf_addr pf) (pf_port pf) (ep_n P) (ep_l P)).
    set (B := pf_type pf + 2 ^ ep_n P * pf_addr pf + 2 ^ (ep_n P + ep_l P) * pf_port pf).
    rewrite (Nat.div_add (if pf_flag pf then 1 else 0) B 2 (pow2_neq_0 1)).
    rewrite (Nat.div_small (if pf_flag pf then 1 else 0) 2 Hf2).
    rewrite Nat.add_0_l.
    exact (mod_pow_add2 (pf_type pf) (ep_n P) (ep_l P) (pf_addr pf) (pf_port pf) Hty). }
  assert (Ha : pf_addr U = pf_addr pf).
  { (* addr = bits [1+n .. 1+n+l-1]: shift right by [1+n], mask with [2^l]. *)
    change (pf_addr U) with ((V / 2 ^ (1 + ep_n P)) mod 2 ^ ep_l P).
    change V with (pack_pf P pf).
    unfold pack_pf.
    change (2 ^ 1) with 2.
    rewrite (pack_form2 (if pf_flag pf then 1 else 0) (pf_type pf) (pf_addr pf) (pf_port pf) (ep_n P) (ep_l P)).
    set (A := (if pf_flag pf then 1 else 0) + 2 * pf_type pf).
    set (C := pf_addr pf + 2 ^ ep_l P * pf_port pf).
    rewrite (Nat.mul_comm (2 ^ (1 + ep_n P)) C).
    rewrite (Nat.div_add A C (2 ^ (1 + ep_n P)) (pow2_neq_0 (1 + ep_n P))).
    assert (HA0 : A / 2 ^ (1 + ep_n P) = 0).
    { (* the low [1+n] bits (flag + type) vanish on the shift. *)
      apply Nat.div_small.
      change A with ((if pf_flag pf then 1 else 0) + 2 * pf_type pf).
      exact (add_mul_lt (if pf_flag pf then 1 else 0) 2 (pf_type pf) (2 ^ ep_n P) (pow2_pos 1) Hf2 Hty). }
    rewrite HA0.
    rewrite Nat.add_0_l.
    exact (mod_pow_add (pf_addr pf) (ep_l P) (pf_port pf) Had). }
  assert (Hp : pf_port U = pf_port pf).
  { (* port = bits [1+n+l .. 1+n+l+p-1]: shift right by [1+n+l], mask with
         [2^p]. *)
    change (pf_port U) with ((V / 2 ^ (1 + ep_n P + ep_l P)) mod 2 ^ ep_p P).
    change V with (pack_pf P pf).
    unfold pack_pf.
    change (2 ^ 1) with 2.
    set (A := (if pf_flag pf then 1 else 0) + 2 * pf_type pf + 2 ^ (1 + ep_n P) * pf_addr pf).
    set (D := 2 ^ (1 + ep_n P + ep_l P)).
    rewrite (Nat.mul_comm D (pf_port pf)).
    rewrite (Nat.div_add A (pf_port pf) D (pow2_neq_0 (1 + ep_n P + ep_l P))).
    assert (HA0 : A / D = 0).
    { (* the low [1+n+l] bits (flag + type + addr) vanish on the shift. *)
      apply Nat.div_small.
      assert (HB : A < 2 ^ (1 + ep_n P) * 2 ^ ep_l P).
      { exact (add_mul_lt ((if pf_flag pf then 1 else 0) + 2 * pf_type pf) (2 ^ (1 + ep_n P)) (pf_addr pf) (2 ^ ep_l P)
             (pow2_pos (1 + ep_n P))
             (add_mul_lt (if pf_flag pf then 1 else 0) 2 (pf_type pf) (2 ^ ep_n P) (pow2_pos 1) Hf2 Hty)
             Had). }
      rewrite <- (Nat.pow_add_r 2 (1 + ep_n P) (ep_l P)) in HB.
      exact HB. }
    rewrite HA0.
    rewrite Nat.add_0_l.
    exact (Nat.mod_small (pf_port pf) (2 ^ ep_p P) Hpo). }
  destruct U as [uf ut ua up].
  destruct pf as [fl tl al pl].
  simpl in Hf, Ht, Ha, Hp.
  rewrite Hf, Ht, Ha, Hp.
  reflexivity.
Qed.

(** Unpacking then packing a [b]-bit value is the identity: when [v < 2^b]
    (the value fits the field), [pack_pf P (unpack_pf P v) = v]. The "decode
    then encode" half of the round-trip — [v] decomposes uniquely into its
    four bit-range digits, and repacking them reconstructs [v]. *)
Lemma pack_unpack_pf (P : EncParams) (v : nat) :
  v < 2 ^ ep_b P -> pack_pf P (unpack_pf P v) = v.
Proof.
  intro Hv.
  set (n := ep_n P).
  set (l := ep_l P).
  set (p := ep_p P).
  set (d0 := v mod 2).
  set (d1 := (v / 2) mod 2 ^ n).
  set (d2 := (v / 2 ^ (1 + n)) mod 2 ^ l).
  set (d3 := (v / 2 ^ (1 + n + l)) mod 2 ^ p).
  (* [v] decomposes into its four bit-range digits:
       v = 2^(1+n+l)*d3 + 2^(1+n)*d2 + 2*d1 + d0. *)
  assert (Hdecomp : v = 2 ^ (1 + n + l) * d3 + 2 ^ (1 + n) * d2 + 2 * d1 + d0).
  { assert (Hvd : v = 2 ^ (1 + n + l) * (v / 2 ^ (1 + n + l)) + v mod 2 ^ (1 + n + l)) by (apply Nat.div_mod_eq).
    assert (Hq3 : v / 2 ^ (1 + n + l) < 2 ^ p).
    { (* v < 2^(1+n+l+p) = 2^(1+n+l) * 2^p, so the quotient is < 2^p. *)
      apply div_lt_mul.
      { apply pow2_pos. }
      { rewrite <- (Nat.pow_add_r 2 (1 + n + l) p).
        change (2 ^ (1 + n + l + p)) with (2 ^ ep_b P).
        assumption. } }
    assert (Hd3 : d3 = v / 2 ^ (1 + n + l)).
    { change d3 with ((v / 2 ^ (1 + n + l)) mod 2 ^ p).
      apply Nat.mod_small.
      assumption. }
    rewrite <- Hd3 in Hvd.
    assert (Hr1 : v mod 2 ^ (1 + n + l) = 2 ^ (1 + n) * d2 + v mod 2 ^ (1 + n)).
    { (* split the remainder at the [1+n] boundary. *)
      assert (Hdm : v mod 2 ^ (1 + n + l) = 2 ^ (1 + n) * ((v mod 2 ^ (1 + n + l)) / 2 ^ (1 + n)) + (v mod 2 ^ (1 + n + l)) mod 2 ^ (1 + n)) by (apply Nat.div_mod_eq).
      rewrite Hdm.
      assert (Hq2 : (v mod 2 ^ (1 + n + l)) / 2 ^ (1 + n) = d2).
      { change d2 with ((v / 2 ^ (1 + n)) mod 2 ^ l).
        rewrite (div_mod_shift v (1 + n) l).
        reflexivity. }
      rewrite Hq2.
      assert (Hr2 : (v mod 2 ^ (1 + n + l)) mod 2 ^ (1 + n) = v mod 2 ^ (1 + n)).
      { apply (mod_mod_pow2 v (1 + n) (1 + n + l)).
        lia. }
      rewrite Hr2.
      reflexivity. }
    rewrite Hr1 in Hvd.
    assert (Hr3 : v mod 2 ^ (1 + n) = 2 * d1 + d0).
    { (* split the low remainder at the 1-bit boundary. *)
      assert (Hdm : v mod 2 ^ (1 + n) = 2 * ((v mod 2 ^ (1 + n)) / 2) + (v mod 2 ^ (1 + n)) mod 2) by (apply Nat.div_mod_eq).
      rewrite Hdm.
      assert (Hq1 : (v mod 2 ^ (1 + n)) / 2 = d1).
      { change d1 with ((v / 2) mod 2 ^ n).
        exact (div_mod_shift v 1 n). }
      rewrite Hq1.
      assert (Hr4 : (v mod 2 ^ (1 + n)) mod 2 = d0).
      { change d0 with (v mod 2).
        apply (mod_mod_pow2 v 1 (1 + n)).
        lia. }
      rewrite Hr4.
      reflexivity. }
    rewrite Hr3 in Hvd.
    repeat rewrite Nat.add_assoc in Hvd.
    exact Hvd. }
  unfold pack_pf.
  change (pf_flag (unpack_pf P v)) with (Nat.testbit v 0).
  change (pf_type (unpack_pf P v)) with ((v / 2) mod 2 ^ n).
  change (pf_addr (unpack_pf P v)) with ((v / 2 ^ (1 + n)) mod 2 ^ l).
  change (pf_port (unpack_pf P v)) with ((v / 2 ^ (1 + n + l)) mod 2 ^ p).
  change (2 ^ 1) with 2.
  change (2 ^ (1 + ep_n P)) with (2 ^ (1 + n)).
  change (2 ^ (1 + ep_n P + ep_l P)) with (2 ^ (1 + n + l)).
  rewrite <- mod2_testbit.
  change (v mod 2) with d0.
  change ((v / 2) mod 2 ^ n) with d1.
  change ((v / 2 ^ (1 + n)) mod 2 ^ l) with d2.
  change ((v / 2 ^ (1 + n + l)) mod 2 ^ p) with d3.
  rewrite Hdecomp.
  lia.
Qed.

(**************************************************************************)
(** ** Agent-level write primitives *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers for the agent-level write primitives. These are
    facts about [bits_get] / [bits_set] locality and [pack_pf] range,
    used only to discharge the obligations in the lemmas below. They are
    [Local] because they are proof scaffolding, not part of the module's
    public API. *)

(* [bits_get_ext]: [bits_get] is determined by the stream bits in the range:
    if [m] and [m'] agree on every stream bit in [start .. start+len-1],
    then [bits_get m W start len = bits_get m' W start len]. This is the
    extensionality principle that lets us reason about [bits_get] in terms
    of individual stream bits. *)
Local Lemma bits_get_ext (m m' : mem nat) (W start len : nat) :
  (forall l, l < len -> mem_bit m W (start + l) = mem_bit m' W (start + l)) ->
  bits_get m W start len = bits_get m' W start len.
Proof.
  intro Hagree.
  induction len as [|l IHl]; intros.
  { simpl. reflexivity. }
  { simpl.
    rewrite (Hagree l (ltac:(lia))).
    rewrite (IHl (fun l' Hl' => Hagree l' (ltac:(lia)))).
    reflexivity. }
Qed.

(* [bits_set_outside_get]: writing a run [start2 .. start2+len2-1] leaves
    [bits_get] of a disjoint run [start1 .. start1+len1-1] unchanged: if
    [start1 + len1 <= start2] or [start2 + len2 <= start1], then
    [bits_get (bits_set m W start2 len2 v) W start1 len1 = bits_get m W
    start1 len1]. This is the "no side effects outside the write region"
    guarantee lifted from [mem_bit] to [bits_get]. *)
Local Lemma bits_set_outside_get (m : mem nat) (W start1 len1 start2 len2 : nat) (v : nat) :
  (start1 + len1 <= start2 \/ start2 + len2 <= start1) ->
  bits_get (bits_set m W start2 len2 v) W start1 len1 = bits_get m W start1 len1.
Proof.
  intro Hdisj.
  assert (Hagree : forall l, l < len1 -> mem_bit (bits_set m W start2 len2 v) W (start1 + l) = mem_bit m W (start1 + l)).
  { intros l Hl.
    destruct Hdisj as [Hbefore | Hafter].
    { assert (Hlt : start1 + l < start2) by lia.
      rewrite (bits_set_outside m W start2 len2 (start1 + l) v (or_introl Hlt)).
      reflexivity. }
    { assert (Hge : start1 + l >= start2 + len2) by lia.
      rewrite (bits_set_outside m W start2 len2 (start1 + l) v (or_intror Hge)).
      reflexivity. } }
  apply bits_get_ext.
  exact Hagree.
Qed.

(* [pack_pf_range]: under [valid_pf P pf], the packed value fits the [b]
    bits: [pack_pf P pf < 2 ^ ep_b P]. This makes the [mod 2^ep_b] in the
    read-back lemmas a no-op. *)
Local Lemma pack_pf_range (P : EncParams) (pf : port_field P) :
  valid_pf P pf -> pack_pf P pf < 2 ^ ep_b P.
Proof.
  intro Hv.
  destruct Hv as [Hty [Had Hpo]].
  unfold pack_pf, ep_b.
  rewrite (Nat.pow_add_r 2 (1 + ep_n P + ep_l P) (ep_p P)).
  apply add_mul_lt.
  { apply pow2_pos. }
  { (* low + addr < 2^(1+n+l). *)
    rewrite (Nat.pow_add_r 2 (1 + ep_n P) (ep_l P)).
    apply add_mul_lt.
    { apply pow2_pos. }
    { (* (if flag then 1 else 0) + 2*type < 2^(1+n). *)
      assert (Hle : (if pf_flag pf then 1 else 0) + 2 * pf_type pf <= 1 + 2 * pf_type pf).
      { destruct (pf_flag pf); simpl; lia. }
      assert (Ht1 : pf_type pf + 1 <= 2 ^ ep_n P).
      { lia. }
      assert (H1 : 1 + 2 * pf_type pf < 2 * (pf_type pf + 1)).
      { lia. }
      assert (H2 : 2 * (pf_type pf + 1) <= 2 * 2 ^ ep_n P).
      { apply Nat.mul_le_mono_l.
        exact Ht1. }
      assert (H3 : 2 * 2 ^ ep_n P = 2 ^ (1 + ep_n P)).
      { change (2 ^ (1 + ep_n P)) with (2 * 2 ^ ep_n P).
        reflexivity. }
      rewrite H3 in H2.
      apply Nat.le_lt_trans with (1 + 2 * pf_type pf).
      { exact Hle. }
      { apply Nat.lt_le_trans with (2 * (pf_type pf + 1)).
        { exact H1. }
        { exact H2. } } }
    { exact Had. } }
  { exact Hpo. }
Qed.

(* [write_pfs_from]: the fold that writes the port fields of an agent.
    [write_pfs_from m W base P j pfs] writes the port fields in [pfs]
    starting at index [j]: the first element of [pfs] is written at stream
    offset [base + j * ep_b P], the second at [base + (S j) * ep_b P], and
    so on. This is the building block of [agent_write]. *)
Local Fixpoint write_pfs_from (m : mem nat) (W : nat) (base : nat)
    (P : EncParams) (j : nat) (pfs : list (port_field P)) : mem nat :=
  match pfs with
  | nil => m
  | pf :: rest =>
      write_pfs_from (bits_set m W (base + j * ep_b P) (ep_b P) (pack_pf P pf))
                     W base P (S j) rest
  end.

(* [write_pfs_from_outside]: the fold [write_pfs_from m W base P j pfs]
    does not affect a stream run that ends before the first port-field
    write: if [start1 + len1 <= base + j * ep_b P], then
    [bits_get (write_pfs_from m W base P j pfs) W start1 len1 = bits_get
    m W start1 len1]. *)
Local Lemma write_pfs_from_outside (m : mem nat) (W base : nat)
    (P : EncParams) (j : nat) (pfs : list (port_field P)) (start1 len1 : nat) :
  start1 + len1 <= base + j * ep_b P ->
  bits_get (write_pfs_from m W base P j pfs) W start1 len1 = bits_get m W start1 len1.
Proof.
  revert m j start1 len1.
  induction pfs as [|pf0 rest IHPF]; intros m j start1 len1 Hbound.
  { simpl. reflexivity. }
  { change (bits_get (write_pfs_from (bits_set m W (base + j * ep_b P) (ep_b P) (pack_pf P pf0)) W base P (S j) rest) W start1 len1
          = bits_get m W start1 len1).
    assert (Hih : start1 + len1 <= base + (S j) * ep_b P).
    { lia. }
    rewrite (IHPF (bits_set m W (base + j * ep_b P) (ep_b P) (pack_pf P pf0)) (S j) start1 len1 Hih).
    rewrite (bits_set_outside_get m W start1 len1 (base + j * ep_b P) (ep_b P) (pack_pf P pf0) (or_introl Hbound)).
    reflexivity. }
Qed.

(* [write_pfs_from_get_j]: the fold [write_pfs_from m W base P j0 pfs]
    writes the [j]-th port field of [pfs] (for [j < length pfs]) at stream
    offset [base + (j0 + j) * ep_b P]: reading back that run yields
    [pack_pf P (nth j pfs default) mod 2^ep_b P]. *)
Local Lemma write_pfs_from_get_j (m : mem nat) (W base : nat)
    (P : EncParams) (j0 : nat) (j : nat) (pfs : list (port_field P)) :
  j < length pfs ->
  bits_get (write_pfs_from m W base P j0 pfs) W (base + (j0 + j) * ep_b P) (ep_b P)
  = pack_pf P (nth j pfs (mkPortField false 0 0 0)) mod 2 ^ ep_b P.
Proof.
  revert m j0 j.
  induction pfs as [|pf0 rest IHPF]; intros m j0 j Hj.
  { inversion Hj. }
  { destruct j as [|j'].
    { change (bits_get (write_pfs_from m W base P j0 (pf0 :: rest)) W (base + (j0 + 0) * ep_b P) (ep_b P)
             = pack_pf P (nth 0 (pf0 :: rest) (mkPortField false 0 0 0)) mod 2 ^ ep_b P)
             with (bits_get (write_pfs_from (bits_set m W (base + j0 * ep_b P) (ep_b P) (pack_pf P pf0)) W base P (S j0) rest) W (base + (j0 + 0) * ep_b P) (ep_b P)
             = pack_pf P pf0 mod 2 ^ ep_b P).
      rewrite Nat.add_0_r.
      assert (Hout : base + j0 * ep_b P + ep_b P <= base + (S j0) * ep_b P).
      { rewrite <- Nat.add_assoc.
        apply Nat.add_le_mono_l.
        simpl.
        rewrite Nat.add_comm.
        reflexivity. }
      assert (Hstep : bits_get (write_pfs_from (bits_set m W (base + j0 * ep_b P) (ep_b P) (pack_pf P pf0)) W base P (S j0) rest) W (base + j0 * ep_b P) (ep_b P)
               = bits_get (bits_set m W (base + j0 * ep_b P) (ep_b P) (pack_pf P pf0)) W (base + j0 * ep_b P) (ep_b P)).
      { exact (write_pfs_from_outside (bits_set m W (base + j0 * ep_b P) (ep_b P) (pack_pf P pf0)) W base P (S j0) rest (base + j0 * ep_b P) (ep_b P) Hout). }
      rewrite Hstep.
      rewrite (bits_set_get m W (base + j0 * ep_b P) (ep_b P) (pack_pf P pf0)).
      reflexivity. }
    { change (bits_get (write_pfs_from m W base P j0 (pf0 :: rest)) W (base + (j0 + S j') * ep_b P) (ep_b P)
             = pack_pf P (nth (S j') (pf0 :: rest) (mkPortField false 0 0 0)) mod 2 ^ ep_b P)
             with (bits_get (write_pfs_from (bits_set m W (base + j0 * ep_b P) (ep_b P) (pack_pf P pf0)) W base P (S j0) rest) W (base + (j0 + S j') * ep_b P) (ep_b P)
             = pack_pf P (nth j' rest (mkPortField false 0 0 0)) mod 2 ^ ep_b P).
      assert (Heq : base + (j0 + S j') * ep_b P = base + (S j0 + j') * ep_b P).
      { f_equal.
        f_equal.
        rewrite Nat.add_succ_r.
        rewrite <- Nat.add_succ_l.
        reflexivity. }
      rewrite Heq.
      assert (Hj' : j' < length rest).
      { simpl in Hj. lia. }
      rewrite (IHPF (bits_set m W (base + j0 * ep_b P) (ep_b P) (pack_pf P pf0)) (S j0) j' Hj').
      reflexivity. } }
Qed.

(* [pos_before]: if [j' + 1 <= j] then the [j']-th port-field slot
    [base + j' * e .. base + j' * e + e) ends before the [j]-th slot
    [base + j * e]: [base + j' * e + e <= base + j * e]. This is the
    disjointness direction used to show that rewriting one port field does
    not disturb an earlier one. *)
Local Lemma pos_before (base j j' e : nat) :
  j' + 1 <= j -> base + j' * e + e <= base + j * e.
Proof.
  intro H.
  assert (H1 : (j' + 1) * e <= j * e).
  { apply Nat.mul_le_mono_r.
    exact H. }
  assert (H2 : j' * e + e = (j' + 1) * e).
  { rewrite Nat.add_1_r.
    change ((S j') * e) with (e + j' * e).
    rewrite Nat.add_comm.
    reflexivity. }
  rewrite <- Nat.add_assoc.
  rewrite H2.
  apply Nat.add_le_mono_l.
  exact H1.
Qed.

(** If [ref_type P pf] yields [Some t], then the port field is connected and
    [t] is its type: [ref_type P pf = Some t -> pf_flag pf = true /\
    pf_type pf = t]. *)
Lemma ref_type_sound (P : EncParams) (pf : port_field P) (t : nat) :
  ref_type P pf = Some t -> pf_flag pf = true /\ pf_type pf = t.
Proof.
  intro H.
  destruct pf as [flag ty ad po].
  simpl in H.
  destruct flag.
  - (* flag = true: ref_type = Some ty. *)
    simpl in H.
    injection H.
    intro Hty.
    split; [reflexivity | assumption].
  - (* flag = false: ref_type = None, contradicting Some t. *)
    simpl in H.
    discriminate H.
Qed.

(** The [agent_words] whole words cover the agent's bits: for a positive word
    width [W], [agent_bits P k r <= agent_words P W k r * W]. The ceiling
    division rounds [agent_bits P k r / W] up, so the allocated words span at
    least the agent's bits. *)
Lemma agent_words_ge (P : EncParams) (W k r : nat) :
  0 < W -> agent_bits P k r <= agent_words P W k r * W.
Proof.
  intro HW.
  unfold agent_words.
  set (N := agent_bits P k r).
  set (q := (N + W - 1) / W).
  set (rem := (N + W - 1) mod W).
  (* q * W = N + W - 1 - rem, by the division identity. *)
  assert (Hqw : q * W = N + W - 1 - rem).
  { assert (Hdm : N + W - 1 = W * q + rem) by (apply Nat.div_mod_eq).
    rewrite Hdm.
    rewrite (Nat.mul_comm q W).
    lia. }
  rewrite Hqw.
  assert (Hrem : rem < W) by (apply Nat.mod_bound_pos; [lia | assumption]).
  lia.
Qed.

(** At most one partial word is wasted: for a positive word width [W],
    [agent_words P W k r * W < agent_bits P k r + W]. The ceiling division
    overshoots by less than one word. *)
Lemma agent_words_lt (P : EncParams) (W k r : nat) :
  0 < W -> agent_words P W k r * W < agent_bits P k r + W.
Proof.
  intro HW.
  unfold agent_words.
  set (N := agent_bits P k r).
  set (q := (N + W - 1) / W).
  set (rem := (N + W - 1) mod W).
  (* q * W = N + W - 1 - rem, by the division identity. *)
  assert (Hqw : q * W = N + W - 1 - rem).
  { assert (Hdm : N + W - 1 = W * q + rem) by (apply Nat.div_mod_eq).
    rewrite Hdm.
    rewrite (Nat.mul_comm q W).
    lia. }
  rewrite Hqw.
  assert (Hrem : rem < W) by (apply Nat.mod_bound_pos; [lia | assumption]).
  lia.
Qed.

(** A positive word width gives a positive word count: [W > 0 ->
    agent_words P W k r > 0]. An agent occupies at least one bit, so it
    needs at least one word. *)
Lemma agent_words_pos (P : EncParams) (W k r : nat) :
  W > 0 -> agent_words P W k r > 0.
Proof.
  intro HW.
  unfold agent_words.
  set (N := agent_bits P k r).
  set (q := (N + W - 1) / W).
  set (rem := (N + W - 1) mod W).
  assert (HN : 1 <= N) by apply agent_bits_pos.
  assert (HNW : W <= N + W - 1).
  { lia. }
  assert (Hdm : N + W - 1 = W * q + rem) by (apply Nat.div_mod_eq).
  assert (Hrem : rem < W) by (apply Nat.mod_bound_pos; [lia | assumption]).
  (* q <> 0: if q = 0 then N + W - 1 = rem < W, contradicting W <= N + W - 1. *)
  assert (Hq : q <> 0).
  { intro Hq0.
    rewrite Hq0 in Hdm.
    rewrite Nat.mul_0_r in Hdm.
    simpl in Hdm.
    rewrite <- Hdm in Hrem.
    lia. }
  lia.
Qed.

(**************************************************************************)
(** ** Memory layout *)

(** This section fixes the **memory layout** of the co-processor: the four
    on-chip memory regions (the interaction-net (IN) region, the
    active-pairs stack, the wires region, and the isolated-agent-types
    table), their sizes, and the [Memory] bundle that ties them together
    with the allocator state.

    **The four regions** ([Layout]). Each region is a separate [Bram.mem]
    instance (real hardware uses separate BRAMs), and [Layout] records
    their sizes:
    * **IN region** — [in_depth] words of [in_word_width]-bit words. The IN
      region stores the agents (word-aligned, see the agent encoding). Its
      first [status_words] words form a **reserved status prefix**
      [0 .. status_words-1] (its content is defined by the control logic);
      the remaining words [status_words .. in_depth-1] form the **agent
      area**, of length [in_area_len = in_depth - status_words].
    * **Active-pairs region** — [ap_depth] words. It is a **stack** (LIFO)
      of active-pair records; word 0 is a **reserved head cell** (excluded
      from the stack), so the stack uses words [1 .. ap_depth-1] and has
      capacity [ap_capacity = ap_depth - 1].
    * **Wires region** — [wires_depth] slots, each holding a [wire_entry].
    * **Types region** — [types_depth] slots, each holding a [type_entry].

    **Word types.** The non-IN regions have their own word types:
    [ap_cell] (an active-pair record: two virtual addresses + a type hint),
    [wire_entry] (a wire: two endpoints), and [type_entry] (an
    isolated-agent type: an address + a type). Each carries a validity
    predicate ([valid_ap_cell], [wire_entry_canonical], [valid_type_entry])
    stating that its fields fit their bit widths.

    **The [Memory] bundle.** [Memory P L] packages the four [Bram.mem]
    instances together with the **allocator state**: [in_alloc] (the
    allocated agents, as (start_word, k, arity) triples), [in_free] (the free
    word runs, as (start_word, num_words) pairs), [wires_free] (the free
    wires slots), [types_free] (the free types slots), and [ap_height] (the
    current active-pairs stack height). Bundling them into one record makes
    the allocators (the later subtasks) functional updates over a single
    object.

    **Initial state** ([fresh_memory]). [fresh_memory P L] is the empty
    initial state: no agents, one free word run covering the whole agent
    area, all wires/types slots free, and an empty active-pairs stack. *)

(** [Layout] records the sizes of the four memory regions and the IN word
    width:
    * [in_depth] — the IN region depth (number of words);
    * [in_word_width] — the IN word width [W] (bits per word);
    * [status_words] — the reserved status word-prefix length (the IN words
      [0 .. status_words-1] are reserved for status; the agent area is the
      word range [status_words .. in_depth-1]);
    * [ap_depth] — the active-pairs region depth (words, **including** the
      reserved head word 0);
    * [wires_depth] — the wires region depth (number of slots);
    * [types_depth] — the types region depth (number of slots). *)
Record Layout := mkLayout {
  in_depth : nat;
  in_word_width : nat;
  status_words : nat;
  ap_depth : nat;
  wires_depth : nat;
  types_depth : nat
}.

(** [in_area_len L] is the length (in words) of the IN **agent area**: the
    IN region minus the reserved status prefix, i.e. [in_depth L -
    status_words L]. The agent area is the word range
    [status_words L .. in_depth L - 1]. *)
Definition in_area_len (L : Layout) : nat := in_depth L - status_words L.

(** [ap_cell P] is one **active-pair record**: two virtual addresses
    ([ap_va1], [ap_va2]) and a type hint ([ap_hint]). The active-pairs
    region is a stack of these records. *)
Record ap_cell (P : EncParams) := mkApCell {
  ap_va1 : nat;
  ap_va2 : nat;
  ap_hint : nat
}.

(* [P] is recoverable from an [ap_cell] (through its type), so make it
   implicit in the projections and the constructor: [ap_va1 c], [ap_va2 c],
   [ap_hint c], and [mkApCell va1 va2 hint] read naturally. *)
Arguments ap_va1 {P} _.
Arguments ap_va2 {P} _.
Arguments ap_hint {P} _.
Arguments mkApCell {P} _ _ _.

(** [valid_ap_cell P c] holds when the fields of the active-pair record [c]
    fit their bit widths: [ap_va1 < 2^l], [ap_va2 < 2^l], [ap_hint < 2^n]
    (where [l] and [n] are the virtual-address and type widths of [P]). *)
Definition valid_ap_cell (P : EncParams) (c : ap_cell P) : Prop :=
  ap_va1 c < 2 ^ ep_l P /\ ap_va2 c < 2 ^ ep_l P /\ ap_hint c < 2 ^ ep_n P.

(** [wire_entry P] is one **wire**: two endpoints ([we_a], [we_b]). The
    wires region holds the normalized wire list (each entry canonical and
    the endpoints forming a matching). *)
Record wire_entry (P : EncParams) := mkWireEntry {
  we_a : nat;
  we_b : nat
}.

(* [P] is recoverable from a [wire_entry] (through its type), so make it
   implicit in the projections and the constructor: [we_a e], [we_b e], and
   [mkWireEntry a b] read naturally. *)
Arguments we_a {P} _.
Arguments we_b {P} _.
Arguments mkWireEntry {P} _ _.

(** [wire_entry_canonical P e] holds when the wire [e] is **canonical**
    (its endpoints are ordered, [we_a < we_b]) and both endpoints fit the
    virtual-address width ([we_a < 2^l], [we_b < 2^l]). *)
Definition wire_entry_canonical (P : EncParams) (e : wire_entry P) : Prop :=
  we_a e < we_b e /\ we_a e < 2 ^ ep_l P /\ we_b e < 2 ^ ep_l P.

(** [type_entry P] is one **isolated-agent type** record: an agent virtual
    address ([te_addr]) and its type ([te_type]). The types region is the
    external table that carries the type of isolated agents (agents
    referenced by no other). *)
Record type_entry (P : EncParams) := mkTypeEntry {
  te_addr : nat;
  te_type : nat
}.

(* [P] is recoverable from a [type_entry] (through its type), so make it
   implicit in the projections and the constructor: [te_addr e], [te_type
   e], and [mkTypeEntry addr type] read naturally. *)
Arguments te_addr {P} _.
Arguments te_type {P} _.
Arguments mkTypeEntry {P} _ _.

(** [valid_type_entry P e] holds when the fields of the type record [e] fit
    their bit widths: [te_addr < 2^l], [te_type < 2^n]. *)
Definition valid_type_entry (P : EncParams) (e : type_entry P) : Prop :=
  te_addr e < 2 ^ ep_l P /\ te_type e < 2 ^ ep_n P.

(** [Memory P L] is the **memory bundle**: the four [Bram.mem] instances
    (one per region) together with the allocator state.
    * [mem_in] — the IN region (a [mem nat] of [W]-bit words);
    * [mem_ap] — the active-pairs region (a [mem] of [ap_cell P]);
    * [mem_wires] — the wires region (a [mem] of [wire_entry P]);
    * [mem_types] — the types region (a [mem] of [type_entry P]);
    * [in_alloc] — the allocated agents, as (start_word, k, arity) triples;
    * [in_free] — the free word runs, as (start_word, num_words) pairs;
    * [wires_free] — the free slots in the wires region;
    * [types_free] — the free slots in the types region;
    * [ap_height] — the current active-pairs stack height.

    Bundling the four memories and the allocator state into one record makes
    the allocators (the later subtasks) functional updates over a single
    object. *)
Record Memory (P : EncParams) (L : Layout) := mkMemory {
  mem_in : mem nat;
  mem_ap : mem (ap_cell P);
  mem_wires : mem (wire_entry P);
  mem_types : mem (type_entry P);
  in_alloc : list (nat * nat * nat); (* allocated agents: (start_word, k, arity) *)
  in_free : list (nat * nat);
  wires_free : list nat;
  types_free : list nat;
  ap_height : nat
}.

(* [P] and [L] are recoverable from a [Memory] (through its type), so make
   them implicit in the projections and the constructor: [in_alloc M],
   [in_free M], …, and [mkMemory …] read naturally. *)
Arguments mem_in {P} {L} _.
Arguments mem_ap {P} {L} _.
Arguments mem_wires {P} {L} _.
Arguments mem_types {P} {L} _.
Arguments in_alloc {P} {L} _.
Arguments in_free {P} {L} _.
Arguments wires_free {P} {L} _.
Arguments types_free {P} {L} _.
Arguments ap_height {P} {L} _.
Arguments mkMemory {P} {L} _ _ _ _ _ _ _ _ _.

(**************************************************************************)
(** ** Agent-level write primitives *)

(** [agent_write M s k r pl pfs] writes an **agent** into the IN region of
    [M]: the [k]-bit payload [pl] at stream offset [s * W] and the port
    fields [pfs] (one per element, the [j]-th at stream offset
    [s * W + k + j * ep_b P]) into the word run starting at word [s]. It
    changes only [mem_in]; the allocator state ([in_alloc], [in_free], …)
    is untouched. The number of port fields written is [length pfs] (the
    caller supplies [pfs] of length [r + 1]). The writes are to disjoint
    stream ranges, so the order does not matter. *)
Definition agent_write {P : EncParams} {L : Layout} (M : Memory P L)
    (s : nat) (k r : nat) (pl : nat) (pfs : list (port_field P)) : Memory P L :=
  let W := in_word_width L in
  let m1 := bits_set (mem_in M) W (s * W) k pl in
  let m2 := write_pfs_from m1 W (s * W + k) P 0 pfs in
  mkMemory m2 (mem_ap M) (mem_wires M) (mem_types M)
           (in_alloc M) (in_free M) (wires_free M) (types_free M) (ap_height M).

(** [pf_rewrite M s k r j pf] rewrites the [j]-th port field of the agent
    at word [s] in the IN region of [M] to [pf]: it writes [pack_pf P pf]
    at stream offset [s * W + k + j * ep_b P] (a read-modify-write at the
    bit level). It changes only [mem_in]; the allocator state is
    untouched. *)
Definition pf_rewrite {P : EncParams} {L : Layout} (M : Memory P L)
    (s : nat) (k r : nat) (j : nat) (pf : port_field P) : Memory P L :=
  let W := in_word_width L in
  let m1 := bits_set (mem_in M) W (s * W + k + j * ep_b P) (ep_b P) (pack_pf P pf) in
  mkMemory m1 (mem_ap M) (mem_wires M) (mem_types M)
           (in_alloc M) (in_free M) (wires_free M) (types_free M) (ap_height M).

(* ------------------------------------------------------------------ *)
(* Public lemmas about the agent-level write primitives. These are the
    properties the rest of the specification relies on: the read-back
    round-trips (writing then reading yields the written value), the
    locality (writes do not affect other fields), and the [in_wf]
    preservation (the writes do not touch the allocator state). *)

(** Reading back the payload after [agent_write] yields the written payload
    masked to [k] bits: [agent_payload (mem_in (agent_write M s k r pl pfs))
    W P k s = pl mod 2^k]. The port-field writes are to stream ranges after
    the payload range, so they do not affect the payload read-back. *)
Lemma agent_write_read_payload {P : EncParams} {L : Layout} (M : Memory P L)
    (s k r : nat) (pl : nat) (pfs : list (port_field P)) :
  agent_payload (mem_in (agent_write M s k r pl pfs)) (in_word_width L) P k s
  = pl mod 2 ^ k.
Proof.
  set (W := in_word_width L).
  change (agent_payload (mem_in (agent_write M s k r pl pfs)) W P k s) with
         (bits_get (write_pfs_from (bits_set (mem_in M) W (s * W) k pl) W (s * W + k) P 0 pfs) W (s * W) k).
  assert (Hout : s * W + k <= s * W + k + 0 * ep_b P).
  { lia. }
  rewrite (write_pfs_from_outside (bits_set (mem_in M) W (s * W) k pl) W (s * W + k) P 0 pfs (s * W) k Hout).
  rewrite (bits_set_get (mem_in M) W (s * W) k pl).
  reflexivity.
Qed.

(** Reading back the [j]-th port field after [agent_write] yields the
    written port field: [agent_pf (mem_in (agent_write M s k r pl pfs)) W P
    k s j = unpack_pf P (pack_pf P (nth j pfs default))] for [j < r+1]
    (under [length pfs = r+1] and [valid_pf]). *)
Lemma agent_write_read_pf {P : EncParams} {L : Layout} (M : Memory P L)
    (s k r : nat) (pl : nat) (pfs : list (port_field P)) (j : nat) :
  length pfs = r + 1 -> j < r + 1 ->
  valid_pf P (nth j pfs (mkPortField false 0 0 0)) ->
  agent_pf (mem_in (agent_write M s k r pl pfs)) (in_word_width L) P k s j
  = unpack_pf P (pack_pf P (nth j pfs (mkPortField false 0 0 0))).
Proof.
  intros Hlen Hj Hv.
  set (W := in_word_width L).
  set (m1 := bits_set (mem_in M) W (s * W) k pl).
  set (pfj := nth j pfs (mkPortField false 0 0 0)).
  change (agent_pf (mem_in (agent_write M s k r pl pfs)) W P k s j) with
         (unpack_pf P (bits_get (write_pfs_from m1 W (s * W + k) P 0 pfs) W (s * W + k + j * ep_b P) (ep_b P))).
  assert (Hjl : j < length pfs).
  { rewrite Hlen. exact Hj. }
  assert (Hget : bits_get (write_pfs_from m1 W (s * W + k) P 0 pfs) W (s * W + k + j * ep_b P) (ep_b P)
           = pack_pf P pfj mod 2 ^ ep_b P).
  { exact (write_pfs_from_get_j m1 W (s * W + k) P 0 j pfs Hjl). }
  rewrite Hget.
  assert (Hrange : pack_pf P pfj < 2 ^ ep_b P).
  { exact (pack_pf_range P pfj Hv). }
  assert (Hmod : pack_pf P pfj mod 2 ^ ep_b P = pack_pf P pfj).
  { exact (Nat.mod_small (pack_pf P pfj) (2 ^ ep_b P) Hrange). }
  rewrite Hmod.
  reflexivity.
Qed.

(** Reading back the rewritten port field after [pf_rewrite] yields the
    written port field: [agent_pf (mem_in (pf_rewrite M s k r j pf)) W P k s
    j = unpack_pf P (pack_pf P pf)] under [valid_pf]. *)
Lemma pf_rewrite_read {P : EncParams} {L : Layout} (M : Memory P L)
    (s k r : nat) (j : nat) (pf : port_field P) :
  valid_pf P pf ->
  agent_pf (mem_in (pf_rewrite M s k r j pf)) (in_word_width L) P k s j
  = unpack_pf P (pack_pf P pf).
Proof.
  intro Hv.
  set (W := in_word_width L).
  change (agent_pf (mem_in (pf_rewrite M s k r j pf)) W P k s j) with
         (unpack_pf P (bits_get (bits_set (mem_in M) W (s * W + k + j * ep_b P) (ep_b P) (pack_pf P pf)) W (s * W + k + j * ep_b P) (ep_b P))).
  rewrite (bits_set_get (mem_in M) W (s * W + k + j * ep_b P) (ep_b P) (pack_pf P pf)).
  assert (Hrange : pack_pf P pf < 2 ^ ep_b P).
  { exact (pack_pf_range P pf Hv). }
  assert (Hmod : pack_pf P pf mod 2 ^ ep_b P = pack_pf P pf).
  { exact (Nat.mod_small (pack_pf P pf) (2 ^ ep_b P) Hrange). }
  rewrite Hmod.
  reflexivity.
Qed.

(** Rewriting port field [j] leaves every other port field unchanged: for
    [j' <> j], [agent_pf (mem_in (pf_rewrite M s k r j pf)) W P k s j' =
    agent_pf (mem_in M) W P k s j']. The write is to a disjoint stream
    range. *)
Lemma pf_rewrite_other {P : EncParams} {L : Layout} (M : Memory P L)
    (s k r : nat) (j j' : nat) (pf : port_field P) :
  j' <> j ->
  agent_pf (mem_in (pf_rewrite M s k r j pf)) (in_word_width L) P k s j'
  = agent_pf (mem_in M) (in_word_width L) P k s j'.
Proof.
  intro Hneq.
  set (W := in_word_width L).
  change (agent_pf (mem_in (pf_rewrite M s k r j pf)) W P k s j') with
         (unpack_pf P (bits_get (bits_set (mem_in M) W (s * W + k + j * ep_b P) (ep_b P) (pack_pf P pf)) W (s * W + k + j' * ep_b P) (ep_b P))).
  change (agent_pf (mem_in M) W P k s j') with
         (unpack_pf P (bits_get (mem_in M) W (s * W + k + j' * ep_b P) (ep_b P))).
  assert (Hdisj : s * W + k + j' * ep_b P + ep_b P <= s * W + k + j * ep_b P
          \/ s * W + k + j * ep_b P + ep_b P <= s * W + k + j' * ep_b P).
  { destruct (Nat.ltb j' j) eqn:H.
    { left.
      rewrite (Nat.ltb_lt j' j) in H.
      assert (H1 : j' + 1 <= j).
      { lia. }
      exact (pos_before (s * W + k) j j' (ep_b P) H1). }
    { right.
      rewrite (Nat.ltb_ge j' j) in H.
      assert (Hlt' : j < j').
      { lia. }
      assert (H1 : j + 1 <= j').
      { lia. }
      exact (pos_before (s * W + k) j' j (ep_b P) H1). } }
  rewrite (bits_set_outside_get (mem_in M) W (s * W + k + j' * ep_b P) (ep_b P) (s * W + k + j * ep_b P) (ep_b P) (pack_pf P pf) Hdisj).
  reflexivity.
Qed.

(** Rewriting a port field leaves the payload unchanged:
    [agent_payload (mem_in (pf_rewrite M s k r j pf)) W P k s = agent_payload
    (mem_in M) W P k s]. The write is to a stream range after the payload
    range. *)
Lemma pf_rewrite_payload {P : EncParams} {L : Layout} (M : Memory P L)
    (s k r : nat) (j : nat) (pf : port_field P) :
  agent_payload (mem_in (pf_rewrite M s k r j pf)) (in_word_width L) P k s
  = agent_payload (mem_in M) (in_word_width L) P k s.
Proof.
  set (W := in_word_width L).
  change (agent_payload (mem_in (pf_rewrite M s k r j pf)) W P k s) with
         (bits_get (bits_set (mem_in M) W (s * W + k + j * ep_b P) (ep_b P) (pack_pf P pf)) W (s * W) k).
  change (agent_payload (mem_in M) W P k s) with
         (bits_get (mem_in M) W (s * W) k).
  assert (Hdisj : s * W + k <= s * W + k + j * ep_b P).
  { lia. }
  rewrite (bits_set_outside_get (mem_in M) W (s * W) k (s * W + k + j * ep_b P) (ep_b P) (pack_pf P pf) (or_introl Hdisj)).
  reflexivity.
Qed.

(** [ap_capacity L] is the **capacity** of the active-pairs stack: the
    number of stack words, excluding the reserved head word 0, i.e.
    [ap_depth L - 1]. The stack uses words [1 .. ap_depth L - 1]. *)
Definition ap_capacity (L : Layout) : nat := ap_depth L - 1.

(** [range_lt n] is the list of the naturals strictly below [n], in
    ascending order ([range_lt 0] is empty, [range_lt 1] is the singleton
    list containing 0, and so on). This is the [0 ..< n] range helper used
    to initialize the free-slot lists. *)
Fixpoint range_lt (n : nat) : list nat :=
  match n with
  | O => nil
  | S m => range_lt m ++ m :: nil
  end.

(** [fresh_memory P L] is the **empty initial state** of the memory:
    * the four regions hold a fixed default word (all-zero fields);
    * [in_alloc] is empty (no agents allocated);
    * [in_free] is the singleton list [(status_words L, in_area_len L)]
      (one free word run covering the whole agent area);
    * [wires_free = range_lt (wires_depth L)] (all wires slots free);
    * [types_free = range_lt (types_depth L)] (all types slots free);
    * [ap_height = 0] (empty active-pairs stack). *)
Definition fresh_memory (P : EncParams) (L : Layout) : Memory P L :=
  mkMemory
    (fun _ => 0)
    (fun _ => mkApCell 0 0 0)
    (fun _ => mkWireEntry 0 0)
    (fun _ => mkTypeEntry 0 0)
    nil
    ((status_words L, in_area_len L) :: nil)
    (range_lt (wires_depth L))
    (range_lt (types_depth L))
    0.

(**************************************************************************)
(** ** Properties of the memory layout *)

(* ------------------------------------------------------------------ *)
(* Public lemmas about the memory layout. These are the properties the
    rest of the specification relies on: the agent area (starting at
    [status_words] with length [in_area_len]) exactly reaches [in_depth],
    the active-pairs capacity is [ap_depth - 1], and [fresh_memory] is the
    empty initial state (no agents, one free run tiling the agent area,
    all wires/types slots free, empty stack). *)

(** The **agent-area sanity** fact: when the status prefix fits in the IN
    region ([status_words L <= in_depth L]), the agent area — starting at
    [status_words L] with length [in_area_len L] — exactly reaches
    [in_depth L]: [status_words L + in_area_len L = in_depth L]. This is the
    key coverage fact the IN allocator builds on: the single free run
    [status_words .. in_depth) tiles the whole agent area. *)
Lemma in_area_sane (L : Layout) :
  status_words L <= in_depth L -> status_words L + in_area_len L = in_depth L.
Proof.
  intro H.
  unfold in_area_len.
  lia.
Qed.

(** The active-pairs capacity is the depth minus the reserved head word:
    [ap_capacity L = ap_depth L - 1] (under the intended precondition
    [ap_depth L >= 1], so the subtraction is exact). *)
Lemma ap_capacity_sane (L : Layout) : ap_depth L >= 1 -> ap_capacity L = ap_depth L - 1.
Proof.
  intros.
  reflexivity.
Qed.

(** The initial state is empty: [fresh_memory P L] has no allocated agents
    ([in_alloc] is empty), one free word run covering the whole agent area
    ([in_free] is the singleton list [(status_words L, in_area_len L)]), and
    that run exactly fills the agent area
    ([status_words L + in_area_len L = in_depth L]). The tiling is stated
    directly here (the IN well-formedness invariant [in_wf] is defined by
    the IN-allocator subtask, which reuses this fact). *)
Lemma fresh_memory_wf0 (P : EncParams) (L : Layout) :
  status_words L <= in_depth L ->
  in_alloc (fresh_memory P L) = nil
  /\ in_free (fresh_memory P L) = (status_words L, in_area_len L) :: nil
  /\ status_words L + in_area_len L = in_depth L.
Proof.
  intro H.
  split.
  { (* [in_alloc = nil]. *)
    simpl. reflexivity. }
  { split.
    { (* [in_free = (status_words, in_area_len) :: nil]. *)
      simpl. reflexivity. }
    { (* [status_words + in_area_len = in_depth]. *)
      exact (in_area_sane L H). } }
Qed.

(** The initial active-pairs stack is within capacity:
    [ap_height (fresh_memory P L) <= ap_capacity L] (the stack is empty,
    [ap_height = 0]). *)
Lemma fresh_ap_sane (P : EncParams) (L : Layout) :
  ap_depth L >= 1 -> ap_height (fresh_memory P L) <= ap_capacity L.
Proof.
  intros.
  simpl.
  lia.
Qed.

(** [range_lt n] has [n] elements: [length (range_lt n) = n]. *)
Lemma range_lt_length (n : nat) : length (range_lt n) = n.
Proof.
  induction n as [|n' IH].
  { simpl. reflexivity. }
  { simpl.
    rewrite length_app.
    rewrite IH.
    simpl.
    lia. }
Qed.

(** Every element of [range_lt n] is strictly below [n]:
    [forall s, In s (range_lt n) -> s < n]. *)
Lemma range_lt_bound (n : nat) : forall s, In s (range_lt n) -> s < n.
Proof.
  induction n as [|n' IH]; intros s H.
  { (* [n = 0]: [range_lt 0 = []], so [In s []] is impossible. *)
    simpl in H.
    exfalso.
    exact H. }
  { (* [n = S n']: [range_lt (S n') = range_lt n' ++ [n']]. *)
    simpl in H.
    apply in_app_or in H.
    destruct H as [H1 | H2].
    - (* [s] in [range_lt n']: by the IH, [s < n' < S n']. *)
      apply IH in H1.
      lia.
    - (* [s] in [[n']]: [s = n'] (the [In s []] branch is impossible). *)
      simpl in H2.
      destruct H2 as [Heq | Hnil].
      { subst s.
        lia. }
      { exfalso.
        exact Hnil. } }
Qed.

(** [range_lt n] has no duplicates: [NoDup (range_lt n)]. *)
Lemma range_lt_nodup (n : nat) : NoDup (range_lt n).
Proof.
  induction n as [|n' IH].
  { simpl. apply NoDup_nil. }
  { (* [n = S n']: [range_lt (S n') = range_lt n' ++ [n']]. *)
    simpl.
    apply NoDup_app.
    - (* [NoDup (range_lt n')]: the IH. *)
      assumption.
    - (* [NoDup [n']]. *)
      simpl.
      apply NoDup_cons.
      { intros H. exfalso. exact H. }
      { apply NoDup_nil. }
    - (* [forall a, In a (range_lt n') -> ~ In a [n']]: an element of
          [range_lt n'] is [a < n'], hence [a <> n'], so it is not in
          [[n']]. *)
      intros a Ha.
      apply range_lt_bound in Ha.
      intros Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hnil].
      { subst a. lia. }
      { exfalso. exact Hnil. } }
Qed.

(** The initial wires free-list is well-formed: [NoDup] and every slot is
    in range ([s < wires_depth L]). *)
Lemma fresh_wires_sane (P : EncParams) (L : Layout) :
  NoDup (wires_free (fresh_memory P L))
  /\ forall s, In s (wires_free (fresh_memory P L)) -> s < wires_depth L.
Proof.
  split.
  { simpl. apply range_lt_nodup. }
  { simpl. apply range_lt_bound. }
Qed.

(** The initial types free-list is well-formed: [NoDup] and every slot is
    in range ([s < types_depth L]). *)
Lemma fresh_types_sane (P : EncParams) (L : Layout) :
  NoDup (types_free (fresh_memory P L))
  /\ forall s, In s (types_free (fresh_memory P L)) -> s < types_depth L.
Proof.
  split.
  { simpl. apply range_lt_nodup. }
  { simpl. apply range_lt_bound. }
Qed.

(**************************************************************************)
(** ** IN word-run allocator *)

(** This section implements the **IN word-run allocator**: a first-fit
    free-list allocator over the word runs of the IN agent area, together with
    the well-formedness invariant [in_wf] and the **no-spurious-OOM** property
    [oom_in_iff_full].

    **State.** The allocator state is the pair [in_alloc] (the allocated
    agents, as (start_word, k, arity) triples) and [in_free] (the free word
    runs, as (start_word, num_words) pairs), both fields of the [Memory]
    bundle. An allocated agent with payload width [k] and arity [r] at word
    [s] occupies the word range [(s, agent_words P (in_word_width L) k r)]
    (see [in_alloc_ranges]); a free run [(s, nw)] is the contiguous word
    range [s .. s+nw-1].

    **Well-formedness** ([in_wf]). [in_wf M] holds when the allocated ranges
    and the free runs together **tile the agent area exactly**: every range is
    in-range ([in_range]), the ranges are pairwise disjoint
    ([ranges_disjoint]), and their word lengths sum to the agent-area length
    ([ranges_sum rs = in_area_len L]). The **coverage** clause (the sum) is
    essential: without it, free words belonging to neither an allocated range
    nor a free run ("holes") would cause spurious OOMs — the allocator would
    report "full" even though free words exist. With coverage, "full"
    coincides with "no contiguous free word run of the required length", the
    correct notion for variable-size allocation.

    **Allocation** ([alloc_in]). [alloc_in M k r] is a **first-fit** search
    over [in_free M]: it finds the first free run [(s, nw)] with
    [nw >= agent_words P (in_word_width L) k r], allocates the agent at word
    [s] (recording [(s, k, r)] in [in_alloc]), and, if [nw > agent_words P
    (in_word_width L) k r], splits the remainder [(s + agent_words P
    (in_word_width L) k r, nw - agent_words P (in_word_width L) k r)] back
    into [in_free]. If no run is long enough it returns [None] (the OOM
    signal). The payload width [k] is supplied by the caller (the interface
    loader computes it from the agent type).

    **Deallocation** ([dealloc_in]). [dealloc_in M s k r] is **guarded** by
    the allocation [(s, k, r)] being present in [in_alloc M]; it removes it
    and returns its words [(s, agent_words P (in_word_width L) k r)] to
    [in_free]. There is **no coalescing** of adjacent free runs on
    deallocation: the returned run is simply prepended to [in_free].
    Fragmentation is acceptable, because "full" means "no contiguous free
    word run of the required length" (see [in_full]), which is the correct
    notion for variable-size allocation.

    **No spurious OOM** ([oom_in_iff_full]). [alloc_in M k r = None] **iff**
    [in_full M k r] (no free run is long enough for an agent with payload
    width [k] and arity [r]). This is the IN no-spurious-OOM property: the
    allocator reports OOM exactly when the region is genuinely full for that
    ([k], [r]) pair. It holds **without** [in_wf] and **without** a
    positivity assumption on the word width — it is a direct consequence of
    the exhaustive first-fit search. *)

(** [in_alloc_ranges M] is the list of **word ranges** occupied by the
    allocated agents of [M]: each allocated agent [(o, k, r)] (start word
    [o], payload width [k], arity [r]) occupies the word range
    [(o, agent_words P (in_word_width L) k r)]. This is the form in which the
    allocated blocks participate in the [in_wf] invariant (alongside the free
    runs). *)
Definition in_alloc_ranges {P : EncParams} {L : Layout} (M : Memory P L) : list (nat * nat) :=
  map (fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))) (in_alloc M).

(** [in_range L s l] holds when the word range [s .. s+l-1] lies within the IN
    agent area: it starts at or after the reserved status prefix
    ([status_words L <= s]) and ends at or before the end of the IN region
    ([s + l <= in_depth L]). *)
Definition in_range (L : Layout) (s l : nat) : Prop :=
  status_words L <= s /\ s + l <= in_depth L.

(** [overlap s1 l1 s2 l2] holds when the half-open word intervals
    [[s1, s1+l1)) and [[s2, s2+l2)) intersect: [s1 < s2 + l2 /\ s2 < s1 + l1].
    (A zero-length interval overlaps nothing.) *)
Definition overlap (s1 l1 s2 l2 : nat) : Prop :=
  s1 < s2 + l2 /\ s2 < s1 + l1.

(** [ranges_disjoint rs] holds when the word ranges in [rs] are **pairwise
    non-overlapping**: no two *distinct* ranges [(s1, l1)] and [(s2, l2)] in
    [rs] overlap (in the sense of [overlap]). It is defined recursively — the
    head is disjoint from every element of the tail, and the tail is itself
    pairwise disjoint — so a range is never compared against itself (a
    positive-length interval would otherwise "overlap" itself). *)
Fixpoint ranges_disjoint (rs : list (nat * nat)) : Prop :=
  match rs with
  | nil => True
  | (s1, l1) :: rest =>
      (forall s2 l2, In (s2, l2) rest -> ~overlap s1 l1 s2 l2)
      /\ ranges_disjoint rest
  end.

(** [ranges_sum rs] is the total number of words covered by the ranges in
    [rs]: the sum of their lengths. *)
Fixpoint ranges_sum (rs : list (nat * nat)) : nat :=
  match rs with
  | nil => 0
  | h :: rest => snd h + ranges_sum rest
  end.

(** [in_wf M] is the **well-formedness invariant** of the IN allocator state
    of [M]: the allocated ranges ([in_alloc_ranges M]) and the free runs
    ([in_free M]) together **tile the agent area exactly**. Formally, letting
    [rs = in_alloc_ranges M ++ in_free M]:
    * **in-range** — every range in [rs] lies within the agent area
      ([in_range L]);
    * **disjoint** — the ranges in [rs] are pairwise non-overlapping
      ([ranges_disjoint rs]);
    * **coverage** — the word lengths of the ranges in [rs] sum to the
      agent-area length ([ranges_sum rs = in_area_len L]).

    The **coverage** clause is what makes the no-spurious-OOM property
    meaningful: together with in-range and disjointness it forces [rs] to be
    an exact tiling of the agent area (no free word is left in neither an
    allocated range nor a free run). Without it, such "holes" would cause
    spurious OOMs — the allocator would report "full" although free words
    exist. Coverage is cheap to preserve: allocation and deallocation both
    conserve the total word count. *)
Definition in_wf {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  let rs := in_alloc_ranges M ++ in_free M in
  (forall s l, In (s, l) rs -> in_range L s l)
  /\ ranges_disjoint rs
  /\ ranges_sum rs = in_area_len L.

(** Writing an agent within an allocated run preserves [in_wf]: the write
    touches only [mem_in], and [in_wf] depends only on the allocator state
    ([in_alloc], [in_free]), which is untouched. *)
Lemma agent_write_wf {P : EncParams} {L : Layout} (M : Memory P L)
    (s k r : nat) (pl : nat) (pfs : list (port_field P)) :
  in_wf M -> in_wf (agent_write M s k r pl pfs).
Proof.
  intros H.
  change (in_wf (agent_write M s k r pl pfs)) with (in_wf M).
  exact H.
Qed.

(** Rewriting a port field preserves [in_wf]: the write touches only
    [mem_in], and [in_wf] depends only on the allocator state ([in_alloc],
    [in_free]), which is untouched. *)
Lemma pf_rewrite_wf {P : EncParams} {L : Layout} (M : Memory P L)
    (s k r : nat) (j : nat) (pf : port_field P) :
  in_wf M -> in_wf (pf_rewrite M s k r j pf).
Proof.
  intros H.
  change (in_wf (pf_rewrite M s k r j pf)) with (in_wf M).
  exact H.
Qed.

(** [in_full M k r] holds when the IN region of [M] is **full for the
    ([k], [r]) pair**: no free word run is long enough to hold an agent with
    payload width [k] and arity [r], i.e. every free run [(s, nw)] has
    [nw < agent_words P (in_word_width L) k r]. This is the "genuinely full"
    notion that the no-spurious-OOM property ([oom_in_iff_full]) equates with
    the allocator's OOM signal. *)
Definition in_full {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) : Prop :=
  forall s nw, In (s, nw) (in_free M) ->
    nw < agent_words P (in_word_width L) k r.

(* ------------------------------------------------------------------ *)
(* List primitives and proof helpers for the allocator. [list_elemb] (a
    boolean membership test) and [list_remove] (a first-match removal) are
    **public** — [dealloc_in] calls them — while the facts about them
    ([list_elemb_pair], [list_remove_In], [map_list_remove_sum]) are [Local]
    proof scaffolding, not part of the module's public API. *)

(* [list_elemb P l] is the boolean "some element of [l] satisfies [P]". The
    elements are (start_word, k, arity) triples — the elements of [in_alloc]. *)
Fixpoint list_elemb (P : nat * nat * nat -> bool) (l : list (nat * nat * nat)) : bool :=
  match l with
  | nil => false
  | h :: t => P h || list_elemb P t
  end.

(* [list_remove P l] removes the **first** element of [l] satisfying the
   predicate [P] (all other elements are preserved in order). This is the
   removal primitive [dealloc_in] uses to drop the deallocated allocation
   from [in_alloc]. (The Stdlib [remove] removes *all* equal occurrences and
   requires an explicit [eq_dec]; a first-match predicate removal is the
   cleaner fit here.) *)
Fixpoint list_remove (P : nat * nat * nat -> bool) (l : list (nat * nat * nat)) : list (nat * nat * nat) :=
  match l with
  | nil => nil
  | h :: t => if P h then t else h :: list_remove P t
  end.

(* [list_elemb_pair]: the boolean membership test for the triple [(s, k, r)]
   reflects [In (s, k, r) l]. *)
Local Lemma list_elemb_pair (l : list (nat * nat * nat)) (s k r : nat) :
  list_elemb (fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r) l = true <-> In (s, k, r) l.
Proof.
  split.
  - induction l as [|h t IH]; simpl.
    { intros H. discriminate H. }
    { intros H.
      destruct (Nat.eqb (fst (fst h)) s && Nat.eqb (snd (fst h)) k && Nat.eqb (snd h) r) eqn:He.
      { (* [He : true]: [fst (fst h) = s], [snd (fst h) = k] and [snd h = r],
           so [h = (s, k, r)]. *)
        destruct h as [[hs hk] hr].
        simpl in He.
        apply (proj1 (Bool.andb_true_iff _ _)) in He.
        destruct He as [He1 He3].
        apply (proj1 (Bool.andb_true_iff _ _)) in He1.
        destruct He1 as [He1a He1b].
        apply Nat.eqb_eq in He1a.
        apply Nat.eqb_eq in He1b.
        apply Nat.eqb_eq in He3.
        subst hs hk hr.
        left.
        reflexivity. }
      { (* [He : false]: by the IH. *)
        apply IH in H.
        right.
        assumption. } }
  - induction l as [|h t IH]; simpl.
    { intros H. exfalso. exact H. }
    { intros H.
      destruct H as [Hh | Ht].
      { (* [h = (s, k, r)]: the test is [true] at the head. *)
        subst h.
        simpl.
        assert (Hss : Nat.eqb s s = true) by (apply (proj2 (Nat.eqb_eq s s)); reflexivity).
        assert (Hkk : Nat.eqb k k = true) by (apply (proj2 (Nat.eqb_eq k k)); reflexivity).
        assert (Hrr : Nat.eqb r r = true) by (apply (proj2 (Nat.eqb_eq r r)); reflexivity).
        rewrite Hss, Hkk, Hrr.
        simpl.
        reflexivity. }
      { (* [(s, k, r)] in [t]: by the IH, the test is [true] on the tail. *)
        apply IH in Ht.
        rewrite Ht.
        (* Goal: [(Nat.eqb (fst (fst h)) s && Nat.eqb (snd (fst h)) k &&
                  Nat.eqb (snd h) r) || true = true]. *)
        destruct (Nat.eqb (fst (fst h)) s && Nat.eqb (snd (fst h)) k && Nat.eqb (snd h) r); simpl; reflexivity. } }
Qed.

(* [list_remove_In]: an element of [list_remove P l] is an element of [l]
   (removal only drops elements, never adds them). *)
Local Lemma list_remove_In (P : nat * nat * nat -> bool) (l : list (nat * nat * nat)) (x : nat * nat * nat) :
  In x (list_remove P l) -> In x l.
Proof.
  induction l as [|h t IH]; intros Hx.
  { simpl in Hx. exfalso. exact Hx. }
  { simpl in Hx.
    destruct (P h) eqn:Hp.
    { (* [P h = true]: [h] is removed, so [x] is in [t]. *)
      right.
      assumption. }
    { (* [P h = false]: [h] is kept. *)
      destruct Hx as [Hh | Ht].
      { (* [x = h]: [h] is in [h :: t]. *)
        subst x.
        left.
        reflexivity. }
      { (* [x] in [list_remove P t]: by the IH. *)
        apply IH in Ht.
        right.
        assumption. } } }
Qed.

(* [map_list_remove_sum]: the word-sum of [map f l] is [snd (f x)] plus the
   word-sum of [map f (list_remove P l)], when [x] is the unique element of
   [l] satisfying [P]. This is the coverage-conservation step for
   [dealloc_in_pres_wf]: removing the deallocated allocation removes exactly
   its word range from the allocated word-sum. *)
Local Lemma map_list_remove_sum (f : nat * nat * nat -> nat * nat) (P : nat * nat * nat -> bool)
    (l : list (nat * nat * nat)) (x : nat * nat * nat) :
  P x = true -> In x l -> (forall y, In y l -> P y = true -> y = x) ->
  ranges_sum (map f l) = snd (f x) + ranges_sum (map f (list_remove P l)).
Proof.
  induction l as [|h t IH]; intros Hpx Hin Huniq.
  { (* [l = nil]: [Hin : In x nil] is absurd. *)
    exfalso.
    exact Hin. }
  { destruct (P h) eqn:Hp.
    { (* [P h = true]: [h] is the unique match, so [h = x]; it is removed. *)
      assert (Hhx : h = x).
      { apply Huniq.
        left.
        reflexivity.
        assumption. }
      subst h.
      (* [list_remove P (x :: t) = t] since [P x = true] ([Hp]). *)
      assert (Hlr : list_remove P (x :: t) = t).
      { simpl.
        rewrite Hp.
        simpl.
        reflexivity. }
      rewrite Hlr.
      simpl.
      reflexivity. }
    { (* [P h = false]: [h] is kept. *)
      destruct Hin as [Hh | Ht].
      { (* [x = h]: but [P h = false] contradicts [P x = true]. *)
        subst x.
        rewrite Hp in Hpx.
        discriminate Hpx. }
      { (* [x] in [t]: by the IH. *)
        (* [P h = false]: [list_remove P (h :: t) = h :: list_remove P t]. *)
        assert (Hlr : list_remove P (h :: t) = h :: list_remove P t).
        { simpl.
          rewrite Hp.
          simpl.
          reflexivity. }
        (* Unfold the LHS sum. *)
        change (ranges_sum (map f (h :: t))) with (snd (f h) + ranges_sum (map f t)).
        (* Rewrite the RHS's [list_remove] using [Hlr]. *)
        rewrite Hlr.
        simpl.
        (* Apply the IH. *)
        assert (HIHeq : ranges_sum (map f t) = snd (f x) + ranges_sum (map f (list_remove P t))).
        exact (IH Hpx Ht (fun y Hy HyP => Huniq y (in_cons h y t Hy) HyP)).
        rewrite HIHeq.
        simpl.
        (* Commutativity of [+] on the two kept lengths. *)
        now lia. } } }
Qed.

(* ------------------------------------------------------------------ *)

(** [alloc_search M k r free] is the **first-fit search** over the free word
    runs [free] for a run long enough to hold an agent with payload width
    [k] and arity [r] (i.e. with [num_words >= agent_words P (in_word_width
    L) k r]). It returns a pair:
    * the first component is [Some (s, r)] when a suitable run [(s, nw)] is
      found (at word [s]), else [None];
    * the second component is the **updated free list**: the chosen run is
      removed, and if [nw > agent_words P (in_word_width L) k r] its
      remainder [(s + agent_words P (in_word_width L) k r, nw - agent_words P
      (in_word_width L) k r)] is inserted; runs examined before the chosen
      one (too small) are re-inserted, preserving order.

    The search is **first-fit**: it scans [free] in order and stops at the
    first suitable run. (Worked example: with [free = (0,1) :: (2,3) ::
    (5,2) :: nil] and an agent needing 2 words, the run [(0,1)] is too small,
    the run [(2,3)] is chosen, and the result is [(Some (2, r), (0,1) ::
    (4,1) :: (5,2) :: nil)] — the too-small run [(0,1)] is re-prepended during
    the recursive unwind, the remainder [(4,1)] is inserted, and [(5,2)] is
    preserved.) *)
Fixpoint alloc_search {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) (free : list (nat * nat))
    : option (nat * nat) * list (nat * nat) :=
  match free with
  | nil => (None, nil)
  | (s, nw) :: rest =>
      let aw := agent_words P (in_word_width L) k r in
      if Nat.leb aw nw then
        let split_rem := if Nat.ltb aw nw then (s + aw, nw - aw) :: rest else rest in
        (Some (s, r), split_rem)
      else
        let res' := alloc_search M k r rest in
        (fst res', (s, nw) :: snd res')
  end.

(** [alloc_in M k r] **allocates** an agent with payload width [k] and arity
    [r] in the IN region of [M] by a first-fit search over the free word runs
    ([alloc_search]). On success it returns [Some M'] where [M'] is [M] with
    the allocated agent [(s, k, r)] prepended to [in_alloc] and the updated
    free list (the chosen run removed, its remainder split back in if any)
    stored in [in_free]. On failure (no free run long enough) it returns
    [None] (the OOM signal). The payload width [k] is supplied by the caller
    (the interface loader computes it from the agent type). *)
Definition alloc_in {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) : option (Memory P L) :=
  match alloc_search M k r (in_free M) with
  | (None, _) => None
  | (Some (s, r'), nf) =>
      Some (mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M)
                    ((s, k, r') :: (in_alloc M)) nf (wires_free M) (types_free M) (ap_height M))
  end.

(** [dealloc_in M s k r] **deallocates** the agent with payload width [k] and
    arity [r] at word [s] in the IN region of [M]. It is **guarded** by the
    allocation [(s, k, r)] being present in [in_alloc M]: if so, it returns
    [Some M'] where [M'] is [M] with [(s, k, r)] removed from [in_alloc] and
    its word range [(s, agent_words P (in_word_width L) k r)] returned to
    [in_free]; otherwise it returns [None]. There is **no coalescing** of
    adjacent free runs: the returned run is simply prepended to [in_free]
    (fragmentation is acceptable — see [in_full]). *)
Definition dealloc_in {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) : option (Memory P L) :=
  let aw := agent_words P (in_word_width L) k r in
  let pred := fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r in
  if list_elemb pred (in_alloc M) then
    Some (mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M)
                  (list_remove pred (in_alloc M))
                  ((s, aw) :: (in_free M)) (wires_free M) (types_free M) (ap_height M))
  else None.

(* ------------------------------------------------------------------ *)
(* Local proof helpers for the no-spurious-OOM property. *)

(* [alloc_search_None]: the first-fit search [alloc_search M k r free]
   reports [None] (no suitable run) **exactly** when no free run in [free]
   is long enough for an agent with payload width [k] and arity [r]. This is
   the exhaustive-search fact that the no-spurious-OOM property
   ([oom_in_iff_full]) rests on. It holds for an arbitrary free list [free]
   (no well-formedness assumption). *)
Local Lemma alloc_search_None {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat)
    (free : list (nat * nat)) :
  fst (alloc_search M k r free) = None <->
  forall s nw, In (s, nw) free -> nw < agent_words P (in_word_width L) k r.
Proof.
  set (aw := agent_words P (in_word_width L) k r).
  induction free as [| (s, nw) rest IH]; simpl.
  { (* [free = nil]: [fst = None] and the universal is vacuous. *)
    split.
    - intros H s' nw' Hin. inversion Hin.
    - reflexivity. }
  { (* [free = (s, nw) :: rest]. Destruct the very [Nat.leb] term that the
       unfolded search contains, so that the case analysis rewrites it in
       place (in [H] and in the goal). *)
    split.
    - (* Forward: [fst = None] implies every run is too small. *)
      intros H.
      simpl in H.
      destruct (Nat.leb (agent_words P (in_word_width L) k r) nw) eqn:Hleb.
      { (* [aw <= nw]: the search stops here with [Some (s, r)]. *)
        simpl in H.
        discriminate H. }
      { (* [nw < aw]: the search continues on [rest]. *)
        simpl in H.
        pose proof (proj1 IH H) as Hsmall.
        intros s' nw' Hin.
        destruct Hin as [Hh | Ht].
        { inversion Hh.
          subst s' nw'.
          assert (Hnot : ~((agent_words P (in_word_width L) k r) <= nw)).
          { intros Hawle.
            apply (Nat.leb_le (agent_words P (in_word_width L) k r) nw) in Hawle.
            rewrite Hawle in Hleb.
            discriminate Hleb. }
          now lia. }
        { apply (Hsmall s' nw'). assumption. } }
    - (* Backward: every run too small implies [fst = None]. *)
      intros Hfull.
      simpl.
      destruct (Nat.leb (agent_words P (in_word_width L) k r) nw) eqn:Hleb.
      { (* [aw <= nw]: the run [(s, nw)] itself contradicts [Hfull], so the
           goal follows ex falso. *)
        exfalso.
        assert (Hlt : nw < aw).
        { apply (Hfull s nw).
          left.
          reflexivity. }
        apply (proj1 (Nat.leb_le (agent_words P (in_word_width L) k r) nw)) in Hleb.
        now lia. }
      { (* [nw < aw]: the search continues on [rest]; apply the IH. *)
        simpl.
        apply IH.
        intros s' nw' Hin.
        apply (Hfull s' nw').
        right.
        assumption. } }
Qed.

(* [alloc_in_None_iff]: the allocator's OOM signal ([alloc_in M k r = None])
   is **exactly** the search reporting no suitable run
   ([fst (alloc_search M k r (in_free M)) = None]). This is a direct
   unfolding of [alloc_in]: the [None] arm of the match fires precisely when
   the search result is [None], and the [Some] arm yields [Some _] (which is
   never [None]). It is the bridge that lets [oom_in_iff_full] reduce to
   [alloc_search_None]. *)
Local Lemma alloc_in_None_iff {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) :
  alloc_in M k r = None <-> fst (alloc_search M k r (in_free M)) = None.
Proof.
  split.
  - (* [alloc_in M k r = None] implies the search found no run. *)
    intros H.
    unfold alloc_in in H.
    destruct (alloc_search M k r (in_free M)) as [res nf].
    destruct res.
    { (* [res = Some p] (note: [destruct] yields the [Some] arm first in
         this toolchain). Destruct [p] to reduce the let in [H] to
         [Some _ = None]. *)
      destruct p as [s r'].
      simpl in H.
      discriminate H. }
    { (* [res = None]: the goal is [None = None]. *)
      simpl.
      reflexivity. }
  - (* The search found no run implies [alloc_in M k r = None]. *)
    intros H.
    unfold alloc_in.
    destruct (alloc_search M k r (in_free M)) as [res nf].
    destruct res.
    { (* [res = Some _] ([destruct] yields the [Some] arm first here):
         [H] is [Some _ = None]. *)
      simpl.
      discriminate H. }
    { (* [res = None]: the goal reduces to [None = None]. *)
      simpl.
      reflexivity. }
Qed.

(** [oom_in_iff_full] is the **IN no-spurious-OOM property**: the allocator
    [alloc_in M k r] reports OOM (returns [None]) **exactly** when the IN
    region is genuinely full for the ([k], [r]) pair ([in_full M k r] — no
    free word run is long enough for an agent with payload width [k] and
    arity [r]). This is a direct consequence of the exhaustive first-fit
    search ([alloc_search_None]): it holds **without** the well-formedness
    invariant [in_wf] and **without** any positivity assumption on the word
    width. *)
Lemma oom_in_iff_full {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) :
  alloc_in M k r = None <-> in_full M k r.
Proof.
  rewrite alloc_in_None_iff.
  exact (alloc_search_None M k r (in_free M)).
Qed.

(* ------------------------------------------------------------------ *)
(* Local proof helpers for the well-formedness-preservation and
    soundness lemmas. These are facts about the first-fit search
    ([alloc_search]) and about range containment / list counting, used
    only to discharge the obligations in the lemmas below. They are
    [Local] because they are proof scaffolding, not part of the module's
    public API. *)

(* [overlap_subrange]: a sub-range of a range that is disjoint from a third
    range is itself disjoint from that third range. If [A = (s2, l2)] lies
    within [B = (s1, l1)] ([s2 >= s1] and [s2 + l2 <= s1 + l1]) and [B] is
    disjoint from [C = (s3, l3)], then [A] is disjoint from [C]. This is the
    key step showing the split remainder of an allocated run stays disjoint
    from every other run. *)
Local Lemma overlap_subrange (s1 l1 s2 l2 s3 l3 : nat) :
  s2 >= s1 -> s2 + l2 <= s1 + l1 -> ~overlap s1 l1 s3 l3 -> ~overlap s2 l2 s3 l3.
Proof.
  intros Hsub1 Hsub2 Hdisj Ho.
  destruct Ho as [Ho1 Ho2].
  assert (H1 : s1 < s3 + l3). { lia. }
  assert (H2 : s3 < s1 + l1). { lia. }
  apply Hdisj.
  split; assumption.
Qed.

(* [in_range_subrange]: a sub-range of an in-range range is in-range. If
    [(s2, l2)] lies within [(s1, l1)] and [(s1, l1)] is in-range, then
    [(s2, l2)] is in-range. This shows the split remainder of an allocated
    run stays within the agent area. *)
Local Lemma in_range_subrange (L : Layout) (s1 l1 s2 l2 : nat) :
  s2 >= s1 -> s2 + l2 <= s1 + l1 -> in_range L s1 l1 -> in_range L s2 l2.
Proof.
  intros Hsub1 Hsub2 Hir.
  unfold in_range in *.
  destruct Hir as [Hir1 Hir2].
  split.
  { lia. }
  { lia. }
Qed.

(* [alloc_search_arity]: when the first-fit search [alloc_search M k r free]
    succeeds, the arity it reports is the requested arity [r] (not the word
    count of the chosen run). *)
Local Lemma alloc_search_arity {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat)
    (free : list (nat * nat)) (s r' : nat) :
  fst (alloc_search M k r free) = Some (s, r') -> r' = r.
Proof.
  induction free as [| (s0, nw) rest IH]; simpl.
  { (* [free = nil]: [fst = None], so [Some (s, r') = None] is absurd. *)
    intros H. inversion H. }
  { (* [free = (s0, nw) :: rest]. Destruct the literal [leb] term so the
       [if] in [H] is rewritten in place. *)
    intros H.
    destruct (Nat.leb (agent_words P (in_word_width L) k r) nw) eqn:Hleb.
    { (* [aw <= nw]: the search stops here with [Some (s0, r)]. *)
      simpl in H.
      inversion H.
      subst.
      reflexivity. }
    { (* [nw < aw]: the search continues on [rest]. *)
      simpl in H.
      apply IH in H.
      exact H. } }
Qed.

(* [alloc_search_nf_props]: the **characterization** of the updated free list
    [nf] returned by a successful first-fit search. When
    [alloc_search M k r free = (Some (s, r), nf)] and [free] is pairwise
    disjoint, there is a word count [nw] such that:
    * the chosen run [(s, nw)] is in [free] and is long enough
      ([agent_words P (in_word_width L) k r <= nw]);
    * the chosen run itself is **not** in [nf] (it was consumed);
    * every element of [nf] is either a run of [free] or the split
      remainder [(s + aw, nw - aw)] (where [aw = agent_words P
      (in_word_width L) k r]);
    * every run of [free] is either the chosen run [(s, nw)] or an element
      of [nf] (nothing is lost except the consumed run);
    * the word sum is conserved up to the allocated amount:
      [ranges_sum free = aw + ranges_sum nf].

    This is the single fact the well-formedness-preservation and soundness
    lemmas about [alloc_in] are built on. *)
Local Lemma alloc_search_nf_props {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat)
    (free : list (nat * nat)) (s : nat) (nf : list (nat * nat)) :
  0 < in_word_width L ->
  ranges_disjoint free ->
  alloc_search M k r free = (Some (s, r), nf) ->
  exists nw,
    In (s, nw) free /\
    agent_words P (in_word_width L) k r <= nw /\
    ~ In (s, nw) nf /\
    (forall s' nw', In (s', nw') nf ->
       In (s', nw') free \/
       (s', nw') = (s + agent_words P (in_word_width L) k r,
                   nw - agent_words P (in_word_width L) k r)) /\
    (forall s' nw', In (s', nw') free ->
       (s', nw') = (s, nw) \/ In (s', nw') nf) /\
    ranges_sum free = agent_words P (in_word_width L) k r + ranges_sum nf.
Proof.
  set (aw := agent_words P (in_word_width L) k r).
  revert nf s.
  (* Induct on [free] with [nf] and [s] generalized, via the explicit
     [list_ind] principle (the plain [induction] tactic refuses because
     [free] occurs in the conclusion). [Pfree free] is the goal with [nf]
     and [s] universally quantified. *)
  set (Pfree := fun free =>
    forall nf s,
      0 < in_word_width L ->
      ranges_disjoint free ->
      alloc_search M k r free = (Some (s, r), nf) ->
      exists nw,
        In (s, nw) free /\
        aw <= nw /\
        ~ In (s, nw) nf /\
        (forall s' nw', In (s', nw') nf ->
           In (s', nw') free \/ (s', nw') = (s + aw, nw - aw)) /\
        (forall s' nw', In (s', nw') free ->
           (s', nw') = (s, nw) \/ In (s', nw') nf) /\
        ranges_sum free = aw + ranges_sum nf).
  refine (list_ind Pfree _ _ free).
  { (* [free = nil]: [alloc_search = (None, nil)], so [H] is absurd. *)
    intros nf s _ _ H. inversion H. }
  { (* [free = (s0, nw0) :: rest]. Destruct the literal [leb] term so the
       [if] in [H] is rewritten in place. *)
    intros a rest IHrest.
    destruct a as [s0 nw0].
    simpl.
    intros nf s HW Hrd H.
    pose proof (agent_words_pos P (in_word_width L) k r HW) as Hawpos.
    destruct (Nat.leb (agent_words P (in_word_width L) k r) nw0) eqn:Hleb.
    { (* [aw <= nw0]: the search stops here; [nf] is the split remainder
         (if any) followed by [rest]. *)
      simpl in H.
      rewrite Hleb in H.
      pose proof (f_equal fst H) as Hopt.
      pose proof (f_equal snd H) as Hnf.
      inversion Hopt.
      subst s0.
      simpl in Hnf.
      rewrite <- Hnf.
      (* [nf := if Nat.ltb ... then (s + aw, nw0 - aw) :: rest else rest].
         Destruct the literal [ltb] term to split the [if]. *)
      destruct (Nat.ltb (agent_words P (in_word_width L) k r) nw0) eqn:Hltb.
      { (* [aw < nw0]: [nf = (s + aw, nw0 - aw) :: rest]. *)
        exists nw0.
        split.
        { left. reflexivity. }
        { apply (proj1 (Nat.leb_le aw nw0)) in Hleb.
          repeat split.
          - exact Hleb.
          - (* [~ In (s, nw0) nf]: the remainder differs from [(s, nw0)]
               (its start is [s + aw > s], since [aw > 0]); and [(s, nw0)]
               is not in [rest] (it would overlap the head of the disjoint
               [free]). *)
            intros Hin.
            destruct Hin as [Hh | Ht].
            { (* [(s, nw0) = (s + aw, nw0 - aw)] forces [aw = 0]. *)
              inversion Hh.
              lia. }
            { (* [(s, nw0)] in [rest]: contradicts [ranges_disjoint free]. *)
              destruct Hrd as [Hhead _].
              apply Hhead in Ht.
              apply Ht.
              split.
              { lia. }
              { lia. } }
          - (* [nf -> free \/ remainder]. *)
            intros s' nw' Hin.
            destruct Hin as [Hh | Ht].
            { right. rewrite <- Hh. reflexivity. }
            { left. right. assumption. }
          - (* [free -> chosen \/ nf]. *)
            intros s' nw' Hin.
            destruct Hin as [Hh | Ht].
            { left. rewrite Hh. reflexivity. }
            { right. right. assumption. }
          - (* [ranges_sum free = aw + ranges_sum nf]: with
               [aw <= nw0], [aw + (nw0 - aw) = nw0]. *)
            simpl.
            now lia. } }
      { (* [aw = nw0]: [nf = rest]. *)
        exists nw0.
        split.
        { left. reflexivity. }
        { apply (proj1 (Nat.leb_le aw nw0)) in Hleb.
          repeat split.
          - exact Hleb.
          - (* [~ In (s, nw0) nf = ~ In (s, nw0) rest]: [(s, nw0)] would
               overlap the head of the disjoint [free]. *)
            intros Ht.
            destruct Hrd as [Hhead _].
            apply Hhead in Ht.
            apply Ht.
            split.
            { lia. }
            { lia. }
          - (* [nf -> free \/ remainder]. *)
            intros s' nw' Hin.
            left. right. assumption.
          - (* [free -> chosen \/ nf]. *)
            intros s' nw' Hin.
            destruct Hin as [Hh | Ht].
            { left. rewrite Hh. reflexivity. }
            { right. assumption. }
          - (* [ranges_sum free = aw + ranges_sum nf], with [aw = nw0]
               (from [aw <= nw0] and [~ aw < nw0]). *)
            simpl.
            assert (Hlt : ~ aw < nw0).
            { intros Hlt.
              pose proof (proj2 (Nat.ltb_lt aw nw0) Hlt) as Htrue.
              change (aw <? nw0 = false) in Hltb.
              rewrite Htrue in Hltb.
              discriminate Hltb. }
            now lia. } } }
    { (* [nw0 < aw]: the search continues on [rest];
         [nf = (s0, nw0) :: nf'] where [nf'] is the recursive result. *)
      simpl in H.
      rewrite Hleb in H.
      destruct (alloc_search M k r rest) as [res nf'] eqn:Hsearch.
      simpl in H.
      destruct res.
      { (* [res = Some p] ([destruct] yields the [Some] arm first here). *)
        destruct p as [s1 r1].
        simpl in H.
        pose proof (f_equal fst H) as Hopt.
        pose proof (f_equal snd H) as Hnf.
        inversion Hopt.
        subst s1 r1.
        simpl in Hnf.
        rewrite <- Hnf.
        (* [nf := (s0, nw0) :: nf']. *)
        destruct Hrd as [Hhead Hrdt].
        pose proof (IHrest nf' s HW Hrdt Hsearch) as Hprops.
        destruct Hprops as [nw Hnw].
        destruct Hnw as [Hfree [Hawle [Hnotnf [Hnf1 [Hnf2 Hsum]]]]].
        exists nw.
        repeat split.
        { right. exact Hfree. }
        { exact Hawle. }
        { (* [~ In (s, nw) ((s0, nw0) :: nf')]. *)
          intros Hin.
          destruct Hin as [Hh | Ht].
          { (* [(s, nw) = (s0, nw0)]: but [nw0 < aw <= nw], impossible. *)
            inversion Hh.
            subst s0 nw0.
            apply (proj1 (Nat.leb_nle aw nw)) in Hleb.
            now lia. }
          { apply Hnotnf in Ht.
            exact Ht. } }
        { (* [nf -> free \/ remainder]. *)
          intros s' nw' Hin.
          destruct Hin as [Hh | Ht].
          { inversion Hh.
            subst s' nw'.
            left. left. reflexivity. }
          { apply Hnf1 in Ht.
            destruct Ht as [Ht1 | Ht2].
            { left. right. assumption. }
            { right. assumption. } } }
        { (* [free -> chosen \/ nf]. *)
          intros s' nw' Hin.
          destruct Hin as [Hh | Ht].
          { inversion Hh.
            subst s' nw'.
            right. left. reflexivity. }
          { apply Hnf2 in Ht.
            destruct Ht as [Ht1 | Ht2].
            { left. assumption. }
            { right. right. assumption. } } }
        { (* [ranges_sum ((s0, nw0) :: rest) = aw + ranges_sum ((s0, nw0) :: nf')]. *)
          simpl.
          rewrite Hsum.
          now lia. } }
      { (* [res = None]: [H] is [(None, _) = (Some (s, r), nf)], absurd. *)
        inversion H. } } }
Qed.

(* ------------------------------------------------------------------ *)
(* Local proof helpers for the well-formedness-preservation and
    soundness lemmas about [alloc_in] and [dealloc_in]. These unpack the
    [in_wf] invariant and reason about the list/range structure of the
    allocator state. They are [Local] because they are proof scaffolding,
    not part of the module's public API. *)

(* [in_wf_range]: the in-range clause of [in_wf]. *)
Local Lemma in_wf_range {P : EncParams} {L : Layout} (M : Memory P L) :
  in_wf M -> forall s l, In (s, l) (in_alloc_ranges M ++ in_free M) -> in_range L s l.
Proof.
  intros Hwf s l Hin.
  unfold in_wf in Hwf.
  simpl in Hwf.
  exact (proj1 Hwf s l Hin).
Qed.

(* [in_wf_disjoint]: the disjointness clause of [in_wf]. *)
Local Lemma in_wf_disjoint {P : EncParams} {L : Layout} (M : Memory P L) :
  in_wf M -> ranges_disjoint (in_alloc_ranges M ++ in_free M).
Proof.
  intros Hwf.
  unfold in_wf in Hwf.
  simpl in Hwf.
  exact (proj1 (proj2 Hwf)).
Qed.

(* [in_wf_cov]: the coverage clause of [in_wf]. *)
Local Lemma in_wf_cov {P : EncParams} {L : Layout} (M : Memory P L) :
  in_wf M -> ranges_sum (in_alloc_ranges M ++ in_free M) = in_area_len L.
Proof.
  intros Hwf.
  unfold in_wf in Hwf.
  simpl in Hwf.
  exact (proj2 (proj2 Hwf)).
Qed.

(* [In_decomp_app]: membership in an append decomposes to one of the parts. *)
Local Lemma In_decomp_app (l1 l2 : list (nat * nat)) (x : nat * nat) :
  In x (l1 ++ l2) -> In x l1 \/ In x l2.
Proof.
  induction l1 as [|h t IH]; simpl.
  { right. assumption. }
  { intros H.
    destruct H as [Hh | Ht].
    { left. left. exact Hh. }
    { destruct (IH Ht) as [Ht1 | Ht2].
      { left. right. assumption. }
      { right. assumption. } } }
Qed.

(* [In_app]: membership in the left list implies membership in the append. *)
Local Lemma In_app (l1 l2 : list (nat * nat)) (x : nat * nat) :
  In x l1 -> In x (l1 ++ l2).
Proof.
  induction l1 as [|h t IH]; simpl.
  { intros H. exfalso. exact H. }
  { intros H.
    destruct H as [Hh | Ht].
    { left. exact Hh. }
    { right. apply IH. assumption. } }
Qed.

(* [In_app2]: membership in the right list implies membership in the append. *)
Local Lemma In_app2 (l1 l2 : list (nat * nat)) (x : nat * nat) :
  In x l2 -> In x (l1 ++ l2).
Proof.
  intros H.
  induction l1 as [|h t IH]; simpl.
  { assumption. }
  { right. exact IH. }
Qed.

(* [ranges_disjoint_app_split]: a disjoint append is disjoint in each part and
    across the parts. From [ranges_disjoint (l1 ++ l2)] we recover
    [ranges_disjoint l1], [ranges_disjoint l2], and the cross-disjointness. *)
Local Lemma ranges_disjoint_app_split (l1 l2 : list (nat * nat)) :
  ranges_disjoint (l1 ++ l2) ->
  ranges_disjoint l1 /\ ranges_disjoint l2 /\
  (forall x y, In x l1 -> In y l2 -> ~overlap (fst x) (snd x) (fst y) (snd y)).
Proof.
  induction l1 as [|h t IH]; simpl.
  { (* [l1 = nil]: [ranges_disjoint l2] is the whole hypothesis. *)
    intros H.
    split.
    { constructor. }
    { split.
      { assumption. }
      { intros x y Hx _. exfalso. exact Hx. } } }
  { (* [l1 = h :: t]. Destruct the head pair so the [ranges_disjoint]
       fixpoint on [(h :: t) ++ l2] reduces. *)
    intros H.
    destruct h as [s1 l1].
    simpl in H.
    destruct H as [Hhead Hrest].
    pose proof (IH Hrest) as IHt.
    destruct IHt as [Htd [Hld Hcross]].
    split.
    { (* [ranges_disjoint ((s1, l1) :: t)]. *)
      simpl.
      split.
      { (* head [(s1, l1)] disjoint from [t]. *)
        intros s2 l3 Hx.
        apply Hhead.
        apply (In_app t l2 (s2, l3)).
        assumption. }
      { assumption. } }
    { (* [ranges_disjoint l2 /\ cross]. *)
      split.
      { (* [ranges_disjoint l2]. *)
        assumption. }
      { (* cross [((s1, l1) :: t)] vs [l2]. *)
        intros x y Hx Hy.
        destruct y as [sy ly].
        destruct Hx as [Hxh | Hxt].
        { (* [x = (s1, l1)]. *)
          subst x.
          apply Hhead.
          apply (In_app2 t l2 (sy, ly)).
          assumption. }
        { (* [x] in [t]. *)
          apply Hcross.
          assumption.
          assumption. } } } }
Qed.

(* [ranges_disjoint_app]: an append is disjoint when each part is disjoint and
    the parts are cross-disjoint. *)
Local Lemma ranges_disjoint_app (l1 l2 : list (nat * nat)) :
  ranges_disjoint l1 -> ranges_disjoint l2 ->
  (forall x y, In x l1 -> In y l2 -> ~overlap (fst x) (snd x) (fst y) (snd y)) ->
  ranges_disjoint (l1 ++ l2).
Proof.
  induction l1 as [|h t IH]; simpl.
  { (* [l1 = nil]. *)
    intros _ H2 _.
    assumption. }
  { (* [l1 = h :: t]. Destruct the head pair so the [ranges_disjoint]
       fixpoint on [(h :: t)] reduces. *)
    intros H1 H2 Hcross.
    destruct h as [s1 l1].
    simpl in H1.
    destruct H1 as [H1head H1t].
    simpl.
    split.
    { (* head [(s1, l1)] disjoint from [t ++ l2]. *)
      intros s2 l3 Hx.
      pose proof (In_decomp_app t l2 (s2, l3) Hx) as Hdec.
      destruct Hdec as [Ht | Hl2].
      { (* [(s2, l3)] in [t]. *)
        apply H1head.
        assumption. }
      { (* [(s2, l3)] in [l2]. *)
        apply (Hcross (s1, l1) (s2, l3)).
        { left. reflexivity. }
        { assumption. } } }
    { (* [ranges_disjoint (t ++ l2)]. *)
      apply IH.
      { assumption. }
      { assumption. }
      { intros x y Hx Hy.
        apply Hcross.
        { right. assumption. }
        { assumption. } } } }
Qed.

(* [overlap_sym]: overlap is symmetric. *)
Local Lemma overlap_sym (s1 l1 s2 l2 : nat) :
  overlap s1 l1 s2 l2 -> overlap s2 l2 s1 l1.
Proof.
  intros Ho.
  destruct Ho as [Ho1 Ho2].
  split.
  { assumption. }
  { assumption. }
Qed.

(* [ranges_disjoint_In]: a pairwise-disjoint list has no two **distinct**
    elements that overlap. This is the derived "any two elements" form of the
    recursive [ranges_disjoint] definition (which only compares the head
    against the tail). *)
Local Lemma ranges_disjoint_In (l : list (nat * nat)) :
  ranges_disjoint l ->
  forall x y, In x l -> In y l -> x <> y -> ~overlap (fst x) (snd x) (fst y) (snd y).
Proof.
  induction l as [|h t IH]; intros Hrd x y Hx Hy Hneq.
  { (* [l = nil]. *)
    inversion Hx. }
  { (* [l = h :: t]. Destruct the head pair so [ranges_disjoint] reduces. *)
    destruct h as [s1 l1].
    destruct Hrd as [Hhead Htail].
    destruct Hx as [Hxh | Hxt].
    { (* [x = h]. *)
      destruct Hy as [Hyh | Hyt].
      { (* [y = h]: [x = y], contradicting [Hneq]. *)
        exfalso.
        apply Hneq.
        rewrite <- Hxh.
        rewrite <- Hyh.
        reflexivity. }
      { (* [y] in [t]: the head is disjoint from the tail. *)
        rewrite <- Hxh.
        destruct y as [s2 l2].
        apply Hhead.
        assumption. } }
    { (* [x] in [t]. *)
      destruct Hy as [Hyh | Hyt].
      { (* [y = h]: the head is disjoint from the tail (symmetry). *)
        destruct x as [sx lx].
        destruct y as [sy ly].
        apply Hhead in Hxt.
        intros Ho.
        rewrite <- Hyh in Ho.
        apply Hxt.
        apply (overlap_sym sx lx s1 l1).
        assumption. }
      { (* both in [t]: by the IH. *)
        exact (IH Htail x y Hxt Hyt Hneq). } } }
Qed.

(* [ranges_sum_app]: the word-sum of an append is the sum of the parts. *)
Local Lemma ranges_sum_app (l1 l2 : list (nat * nat)) :
  ranges_sum (l1 ++ l2) = ranges_sum l1 + ranges_sum l2.
Proof.
  induction l1 as [|h t IH]; simpl.
  { reflexivity. }
  { simpl.
    rewrite IH.
    now lia. }
Qed.

(* [list_remove_self_later]: if [x] (with [P x = true]) is the **unique**
    [P]-match of [l] and yet [x] survives [list_remove P l], then [l] has the
    shape [l1 ++ (x :: l2)] with [x] occurring again in [l2]: the first
    [P]-match (which is [x] itself, by uniqueness) was dropped, and a later
    copy of [x] remained. *)
Local Lemma list_remove_self_later (P : nat * nat * nat -> bool) (l : list (nat * nat * nat)) (x : nat * nat * nat) :
  P x = true -> (forall y, In y l -> P y = true -> y = x) -> In x (list_remove P l) ->
  exists l1 l2, l = l1 ++ (x :: l2) /\ In x l2.
Proof.
  induction l as [|h t IH]; intros Hpx Huniq Hx.
  { (* [l = nil]. *)
    inversion Hx. }
  { (* [l = h :: t]. *)
    destruct (P h) eqn:Hp.
    { (* [P h = true]: [h] is the unique match, so [h = x]; it is removed. *)
      assert (Hhx : h = x).
      { apply Huniq.
        left.
        reflexivity.
        assumption. }
      subst h.
      (* [list_remove P (x :: t) = t] since [P x = true]. *)
      simpl in Hx.
      rewrite Hp in Hx.
      simpl in Hx.
      exists nil.
      exists t.
      split.
      { reflexivity. }
      { assumption. } }
    { (* [P h = false]: [h] is kept. *)
      simpl in Hx.
      rewrite Hp in Hx.
      simpl in Hx.
      (* [Hx : In x (h :: list_remove P t)]. *)
      destruct Hx as [Hxh | Hxt].
      { (* [x = h]: but [P x = true] and [P h = false]. *)
        subst x.
        rewrite Hp in Hpx.
        discriminate Hpx. }
      { (* [x] in [list_remove P t]: by the IH. *)
        pose proof (IH Hpx (fun y Hy HyP => Huniq y (or_intror Hy) HyP) Hxt) as Hih.
        destruct Hih as [l1 [l2 [Heq Hl2]]].
        exists (h :: l1).
        exists l2.
        split.
        { rewrite Heq.
          reflexivity. }
        { assumption. } } } }
Qed.

(* [dealloc_removed_range_absent]: the allocation [(s, k, r)] **does not
    survive** its own removal by [dealloc_in]'s guard predicate: if
    [(s, k, r)] is present in [in_alloc M] and the memory is well-formed with
    a positive word width, then [list_remove] of the first [(s, k, r)]-shaped
    element leaves no [(s, k, r)] behind. A surviving copy would mean
    [(s, k, r)] occurred twice ([list_remove_self_later]), i.e. the same
    positive-length range appeared twice in [in_alloc_ranges M] —
    contradicting [ranges_disjoint]. This is what makes
    [dealloc_in_sound]'s "the range is no longer allocated" clause hold. *)
Local Lemma dealloc_removed_range_absent {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) :
  in_wf M -> 0 < in_word_width L ->
  In (s, k, r) (in_alloc M) ->
  ~ In (s, k, r) (list_remove (fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r) (in_alloc M)).
Proof.
  intros Hwf HW Helem Hsurv.
  set (pred := fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r).
  set (f := fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))).
  set (aw := agent_words P (in_word_width L) k r).
  assert (Hpr : pred (s, k, r) = true).
  { unfold pred.
    simpl.
    assert (Hss : Nat.eqb s s = true). { apply (proj2 (Nat.eqb_eq s s)). reflexivity. }
    assert (Hkk : Nat.eqb k k = true). { apply (proj2 (Nat.eqb_eq k k)). reflexivity. }
    assert (Hrr : Nat.eqb r r = true). { apply (proj2 (Nat.eqb_eq r r)). reflexivity. }
    rewrite Hss, Hkk, Hrr.
    simpl.
    reflexivity. }
  (* Every [pred]-match is [(s, k, r)] itself. *)
  assert (Huniq : forall y, In y (in_alloc M) -> pred y = true -> y = (s, k, r)).
  { intros y Hy HyP.
    destruct y as [[ys yk] yr].
    simpl in HyP.
    apply (proj1 (Bool.andb_true_iff _ _)) in HyP.
    destruct HyP as [HyP1 HyP3].
    apply (proj1 (Bool.andb_true_iff _ _)) in HyP1.
    destruct HyP1 as [HyP1a HyP1b].
    apply (proj1 (Nat.eqb_eq ys s)) in HyP1a.
    apply (proj1 (Nat.eqb_eq yk k)) in HyP1b.
    apply (proj1 (Nat.eqb_eq yr r)) in HyP3.
    subst ys yk yr.
    reflexivity. }
  pose proof (list_remove_self_later pred (in_alloc M) (s, k, r) Hpr Huniq Hsurv) as Hdec.
  destruct Hdec as [l1 [l2 [Heq Hl2]]].
  (* [in_alloc M = l1 ++ ((s, k, r) :: l2)] and [(s, k, r)] occurs again in
     [l2]: two copies of the same positive-length range. *)
  pose proof (in_wf_disjoint M Hwf) as Hwd.
  pose proof (ranges_disjoint_app_split (in_alloc_ranges M) (in_free M) Hwd) as Hsp.
  destruct Hsp as [Hda _].
  change (ranges_disjoint (map f (in_alloc M))) in Hda.
  rewrite Heq in Hda.
  pose proof (map_app f l1 ((s, k, r) :: l2)) as Hma.
  rewrite Hma in Hda.
  simpl in Hda.
  pose proof (ranges_disjoint_app_split (map f l1) ((s, aw) :: map f l2) Hda) as Hsp2.
  destruct Hsp2 as [_ Hcross2].
  destruct Hcross2 as [Hhead3 _].
  simpl in Hhead3.
  destruct Hhead3 as [Hhead3a _].
  pose proof (in_map f l2 (s, k, r) Hl2) as Hl2m.
  pose proof (Hhead3a s aw Hl2m) as Hself.
  apply Hself.
  unfold overlap.
  split.
  { pose proof (agent_words_pos P (in_word_width L) k r HW) as Hawpos.
    lia. }
  { pose proof (agent_words_pos P (in_word_width L) k r HW) as Hawpos.
    lia. }
Qed.

(* [map_list_remove_disjoint_aw]: removing an element from the allocation
    list preserves the pairwise disjointness of the word ranges
    ([in_alloc_ranges]): the kept head's range was disjoint from every range
    of the tail, hence from every range of [list_remove Q t] (each of which
    is the range of an element of [t]); the tail is disjoint by the IH.
    (The map is the specific agent-words map, whose images are pair
    constructors, so [ranges_disjoint] reduces on it.) *)
Local Lemma map_list_remove_disjoint_aw {P : EncParams} {L : Layout} (Q : nat * nat * nat -> bool) (l : list (nat * nat * nat)) :
  ranges_disjoint (map (fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))) l) ->
  ranges_disjoint (map (fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))) (list_remove Q l)).
Proof.
  set (f := fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))).
  induction l as [|h t IH]; intros Hrd.
  { simpl.
    trivial. }
  { simpl.
    destruct (Q h) eqn:HQ.
    { (* [Q h = true]: [list_remove Q (h :: t) = t]; the tail-disjointness
         is the second conjunct of [Hrd]. *)
      simpl in Hrd.
      destruct Hrd as [_ Htail].
      exact Htail. }
    { (* [Q h = false]: [h] is kept. *)
      simpl in Hrd.
      destruct Hrd as [Hhead Htail].
      simpl.
      split.
      { (* The kept head's range is disjoint from the tail. *)
        intros s2 l2 Hx.
        pose proof (proj1 (in_map_iff f (list_remove Q t) (s2, l2)) Hx) as Hdecomp.
        destruct Hdecomp as [x [Hfeq Hx']].
        pose proof (list_remove_In Q t x Hx') as Hxt.
        pose proof (in_map f t x Hxt) as Hxtm.
        pose proof (Hhead (fst (f x)) (snd (f x)) Hxtm) as Hdisj.
        pose proof (f_equal fst Hfeq) as Hfs.
        pose proof (f_equal snd Hfeq) as Hls.
        rewrite Hfs, Hls in Hdisj.
        exact Hdisj. }
      { exact (IH Htail). } } }
Qed.

(* [alloc_search_nf_subrange]: every run in the updated free list [nf] returned
    by a **successful** [alloc_search] is a subrange of some run of the
    original free list: the too-small runs are re-inserted unchanged, the
    chosen run's remainder is a subrange of the chosen run, and the runs after
    the chosen one are preserved. *)
Local Lemma alloc_search_nf_subrange {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) (free : list (nat * nat)) (s : nat) :
  fst (alloc_search M k r free) = Some (s, r) ->
  forall s' l', In (s', l') (snd (alloc_search M k r free)) ->
  exists s'' l'', In (s'', l'') free /\ s' >= s'' /\ s' + l' <= s'' + l''.
Proof.
  set (aw := agent_words P (in_word_width L) k r).
  induction free as [| (s0, nw0) rest IH]; simpl.
  { (* [free = nil]: the search cannot succeed. *)
    intros H.
    inversion H. }
  { (* [free = (s0, nw0) :: rest]. Destruct the **literal** [leb] term so
       the [eqn] matches the one inside the reduced [alloc_search]. *)
    intros H s' l' Hnf.
    destruct (Nat.leb (agent_words P (in_word_width L) k r) nw0) eqn:Hleb.
    { (* [aw <= nw0]: the head run is chosen; [Hnf] is already resolved to
         the split remainder. *)
      destruct (Nat.ltb (agent_words P (in_word_width L) k r) nw0) eqn:Hltb.
      { (* [aw < nw0]: nf = (s0 + aw, nw0 - aw) :: rest. *)
        destruct Hnf as [Hnfh | Hnft].
        { (* The remainder: a subrange of the chosen run. *)
          inversion Hnfh.
          subst s' l'.
          exists s0.
          exists nw0.
          split.
          { left.
            reflexivity. }
          { split.
            { lia. }
            { apply (proj1 (Nat.leb_le aw nw0)) in Hleb.
              assert (Hsub : agent_words P (in_word_width L) k r + (nw0 - agent_words P (in_word_width L) k r) = nw0).
              { rewrite Nat.add_comm.
                apply Nat.sub_add.
                  assumption. }
              rewrite <- Nat.add_assoc.
              rewrite Hsub.
              lia. } } }
        { (* An element of [rest]: unchanged. *)
          exists s'.
          exists l'.
          split.
          { right.
            assumption. }
          { split.
            { lia. }
            { lia. } } } }
      { (* [aw = nw0]: nf = rest. *)
        exists s'.
        exists l'.
        split.
        { right.
          assumption. }
        { split.
          { lia. }
          { lia. } } } }
    { (* [aw > nw0]: the head run is too small; [Hnf] is already resolved to
         [(s0, nw0) :: nf_rest]. *)
      destruct Hnf as [Hnfh | Hnft].
      { (* The too-small head run, re-inserted unchanged. *)
        inversion Hnfh.
        subst s' l'.
        exists s0.
        exists nw0.
        split.
        { left.
          reflexivity. }
        { split.
          { lia. }
          { lia. } } }
      { (* An element of the recursive nf: by the IH. *)
        pose proof (IH H s' l' Hnft) as Hih.
        destruct Hih as [s'' [l'' [Hin'' [Hge Hle]]]].
        exists s''.
        exists l''.
        split.
        { right.
          assumption. }
        { split.
          { assumption. }
          { assumption. } } } } }
Qed.

(* [alloc_search_nf_disjoint]: the updated free list [nf] returned by a
    **successful** [alloc_search] is still pairwise disjoint: the too-small
    runs keep their mutual disjointness, the chosen run's remainder is a
    subrange of the chosen run (hence disjoint from every other run), and the
    runs after the chosen one are preserved. *)
Local Lemma alloc_search_nf_disjoint {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) (free : list (nat * nat)) (s : nat) :
  ranges_disjoint free ->
  fst (alloc_search M k r free) = Some (s, r) ->
  ranges_disjoint (snd (alloc_search M k r free)).
Proof.
  set (aw := agent_words P (in_word_width L) k r).
  induction free as [| (s0, nw0) rest IH]; simpl.
  { (* [free = nil]: the search cannot succeed. *)
    intros _ H.
    inversion H. }
  { (* [free = (s0, nw0) :: rest]. *)
    intros Hrd H.
    destruct (Nat.leb (agent_words P (in_word_width L) k r) nw0) eqn:Hleb.
    { (* [aw <= nw0]: the head run is chosen. *)
      simpl in Hrd.
      destruct Hrd as [Hhead Htail].
      destruct (Nat.ltb (agent_words P (in_word_width L) k r) nw0) eqn:Hltb.
      { (* [aw < nw0]: nf = (s0 + aw, nw0 - aw) :: rest. *)
        simpl.
        split.
        { (* The remainder is a subrange of the chosen run, which is
             disjoint from the tail. *)
          intros s2 l2 Hx.
          apply (proj1 (Nat.leb_le aw nw0)) in Hleb.
          apply (overlap_subrange s0 nw0 (s0 + aw) (nw0 - aw) s2 l2).
          { lia. }
          { lia. }
          { exact (Hhead s2 l2 Hx). } }
        { exact Htail. } }
      { (* [aw = nw0]: nf = rest. *)
        exact Htail. } }
    { (* [aw > nw0]: nf = (s0, nw0) :: nf_rest. *)
      simpl in Hrd.
      destruct Hrd as [Hhead Htail].
      simpl.
      split.
      { (* The too-small head run is disjoint from the recursive nf: every
           element of the recursive nf is a subrange of some free run other
           than the head, and the head is disjoint from all of them. *)
        intros s2 l2 Hx.
        pose proof (alloc_search_nf_subrange M k r rest s H s2 l2 Hx) as Hsub.
        destruct Hsub as [s'' [l'' [Hin'' [Hge Hle]]]].
        pose proof (Hhead s'' l'' Hin'') as Hdisj.
        intros Ho.
        destruct Ho as [Ho1 Ho2].
        apply Hdisj.
        unfold overlap.
        split.
        { lia. }
        { lia. } }
      { exact (IH Htail H). } } }
Qed.

(* [alloc_range_unique_aux]: under a positive word width and pairwise
    disjointness of the [f]-images of [al] (together with the free runs), the
    allocation [(s, k, r)] is the **unique** element of [al] whose start word
    is [s] and whose word count equals that of [(s, k, r)]: any other such
    element would place the same positive-length range twice in [map f al],
    contradicting [ranges_disjoint]. *)
Local Lemma alloc_range_unique_aux {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) (al : list (nat * nat * nat)) :
  0 < in_word_width L ->
  ranges_disjoint (map (fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))) al ++ in_free M) ->
  In (s, k, r) al ->
  forall p', In p' al -> fst (fst p') = s ->
  agent_words P (in_word_width L) (snd (fst p')) (snd p') = agent_words P (in_word_width L) k r ->
  p' = (s, k, r).
Proof.
  set (f := fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))).
  set (awr := agent_words P (in_word_width L) k r).
  induction al as [|h t IHal]; intros HW Hda Hguard p' Hp' Hfp' Haweq.
  { (* [al = nil]: [(s, k, r)] is not in the empty list. *)
    inversion Hguard. }
  { (* [al = h :: t]. *)
    destruct h as [[sh kh] rh].
    destruct (Nat.eqb sh s) eqn:Hsh.
    { (* [sh = s]. *)
      apply (proj1 (Nat.eqb_eq sh s)) in Hsh.
      subst sh.
      destruct (Nat.eqb kh k && Nat.eqb rh r) eqn:Hkr.
      { (* [h = (s, k, r)]. *)
        apply (proj1 (Bool.andb_true_iff _ _)) in Hkr.
        destruct Hkr as [Hkh Hrh].
        apply (proj1 (Nat.eqb_eq kh k)) in Hkh.
        subst kh.
        apply (proj1 (Nat.eqb_eq rh r)) in Hrh.
        subst rh.
        destruct Hp' as [Hph | Hpt].
        { (* [p' = h = (s, k, r)]: done. *)
          subst p'.
          reflexivity. }
        { (* [p' in tail]: its range is (s, awr), overlapping the head. *)
          unfold f in Hda.
          simpl in Hda.
          destruct Hda as [Hhead _].
          pose proof (in_map f t p' Hpt) as Hptm.
          assert (Hfpeq : f p' = (s, awr)).
          { unfold f.
            destruct p' as [[ps ks] pr].
            simpl.
            simpl in Hfp'.
            simpl in Haweq.
            rewrite Hfp'.
            rewrite Haweq.
            reflexivity. }
          rewrite Hfpeq in Hptm.
          pose proof (In_app (map f t) (in_free M) (s, awr) Hptm) as Hptm2.
          apply Hhead in Hptm2.
          exfalso.
          apply Hptm2.
          pose proof (agent_words_pos P (in_word_width L) k r HW) as Hawpos.
          unfold overlap.
          split.
          { lia. }
          { lia. } } }
      { (* [sh = s, (kh, rh) <> (k, r)]. *)
        assert (Hkrneq : ~(k = kh /\ r = rh)).
        { intros H.
          destruct H as [Hkh Hrh].
          assert (Hkhb : Nat.eqb kh k = true).
          { apply (proj2 (Nat.eqb_eq kh k)). symmetry. exact Hkh. }
          assert (Hrhb : Nat.eqb rh r = true).
          { apply (proj2 (Nat.eqb_eq rh r)). symmetry. exact Hrh. }
          rewrite Hkhb, Hrhb in Hkr.
          simpl in Hkr.
          discriminate. }
        destruct Hp' as [Hph | Hpt].
        { (* [p' = h = (s, kh, rh)]. *)
          destruct Hguard as [Hgh | Hgt].
          { (* [(s, k, r) = h = (s, kh, rh)]: forces (kh, rh) = (k, r),
               contradicting Hkrneq. *)
            exfalso.
            apply Hkrneq.
            pose proof (f_equal (fun q => snd (fst q)) Hgh) as Hkh.
            simpl in Hkh.
            pose proof (f_equal snd Hgh) as Hrh.
            simpl in Hrh.
            split.
            { symmetry. exact Hkh. }
            { symmetry. exact Hrh. } }
          { (* [(s, k, r) in tail]: its range (s, awr) overlaps the head
               (s, aw (kh, rh)). *)
            unfold f in Hda.
            simpl in Hda.
            destruct Hda as [Hhead _].
            pose proof (in_map f t (s, k, r) Hgt) as Hgtm.
            pose proof (In_app (map f t) (in_free M) (s, awr) Hgtm) as Hgtm2.
            apply Hhead in Hgtm2.
            exfalso.
            apply Hgtm2.
            pose proof (agent_words_pos P (in_word_width L) k r HW) as Hawpos.
            pose proof (agent_words_pos P (in_word_width L) kh rh HW) as Hawposh.
            unfold overlap.
            split.
            { lia. }
            { lia. } } }
        { (* [p' in tail]: IH. *)
          unfold f in Hda.
          simpl in Hda.
          destruct Hda as [_ Htail].
          destruct Hguard as [Hgh | Hgt].
          { (* [(s, k, r) = (s, kh, rh)]: forces (kh, rh) = (k, r),
               contradicting Hkrneq. *)
            exfalso.
            apply Hkrneq.
            pose proof (f_equal (fun q => snd (fst q)) Hgh) as Hkh.
            simpl in Hkh.
            pose proof (f_equal snd Hgh) as Hrh.
            simpl in Hrh.
            split.
            { symmetry. exact Hkh. }
            { symmetry. exact Hrh. } }
          { (* [(s, k, r) in tail]: IH. *)
            exact (IHal HW Htail Hgt p' Hpt Hfp' Haweq). } } } }
    { (* [sh <> s]. *)
      assert (Hshneq : sh <> s).
      { intros Heq.
        apply (proj2 (Nat.eqb_eq sh s)) in Heq.
        rewrite Hsh in Heq.
        discriminate. }
      destruct Hp' as [Hph | Hpt].
      { (* [p' = h = (sh, kh, rh)], but fst (fst p') = s and sh <> s. *)
        exfalso.
        apply Hshneq.
        pose proof (f_equal (fun q => fst (fst q)) Hph) as Hphfst.
        simpl in Hphfst.
        rewrite Hfp' in Hphfst.
        exact Hphfst. }
      { (* [p' in tail]. *)
        destruct Hguard as [Hgh | Hgt].
        { (* [(s, k, r) = h = (sh, kh, rh)], but sh <> s. *)
          exfalso.
          apply Hshneq.
          pose proof (f_equal (fun q => fst (fst q)) Hgh) as Hghfst.
          simpl in Hghfst.
          exact Hghfst. }
        { (* [(s, k, r) in tail]: IH. *)
          unfold f in Hda.
          simpl in Hda.
          destruct Hda as [_ Htail].
          exact (IHal HW Htail Hgt p' Hpt Hfp' Haweq). } } } }
Qed.

(* [alloc_range_unique]: under [in_wf] and a positive word width, the
    allocation [(s, k, r)] is the **unique** element of [in_alloc M] whose
    start word is [s] and whose word count equals that of [(s, k, r)]: two
    distinct such elements would place the same positive-length range twice in
    [in_alloc_ranges M], contradicting the pairwise disjointness that
    [in_wf] guarantees. *)
Local Lemma alloc_range_unique {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) :
  in_wf M -> 0 < in_word_width L -> In (s, k, r) (in_alloc M) ->
  forall p', In p' (in_alloc M) -> fst (fst p') = s ->
  agent_words P (in_word_width L) (snd (fst p')) (snd p') = agent_words P (in_word_width L) k r ->
  p' = (s, k, r).
Proof.
  intros Hwf HW Hguard p' Hp' Hfp' Haweq.
  pose proof (in_wf_disjoint M Hwf) as Hdisj.
  exact (alloc_range_unique_aux M s k r (in_alloc M) HW Hdisj Hguard p' Hp' Hfp' Haweq).
Qed.

(** ** Well-formedness preservation and soundness of the IN allocator ** *)

(** [alloc_in_pres_wf]: allocating an agent with payload width [k] and arity
    [r] preserves well-formedness. The new allocation [(s, k, r)] occupies the
    word range [(s, aw)] where [aw = agent_words P (in_word_width L) k r];
    this range is a subrange of the chosen free run [(s, nw)] (so it is
    in-range and disjoint from every other allocated range), and the updated
    free list [nf] is still pairwise disjoint and covers exactly the words not
    occupied by allocations. The coverage is preserved because the search
    removes [aw] words from the free list ([ranges_sum free = aw +
    ranges_sum nf]) and the allocation adds exactly [aw] words. *)
Lemma alloc_in_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) (M' : Memory P L) :
  in_wf M -> 0 < in_word_width L -> alloc_in M k r = Some M' -> in_wf M'.
Proof.
  set (f := fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))).
  set (aw := agent_words P (in_word_width L) k r).
  intros Hwf HW Halloc.
  unfold alloc_in in Halloc.
  destruct (alloc_search M k r (in_free M)) as [o nf] eqn:Hsearchdef.
  destruct o as [p | ].
  { (* [o = Some (s, r')]: the allocation succeeds at word [s]. *)
    destruct p as [s r'].
    cbn in Halloc.
    inversion Halloc.
    subst M'.
    pose proof (f_equal fst Hsearchdef) as Hfst.
    pose proof (alloc_search_arity M k r (in_free M) s r' Hfst) as Hr'r.
    subst r'.
    pose proof (in_wf_range M Hwf) as Hwr.
    pose proof (in_wf_disjoint M Hwf) as Hwd.
    pose proof (ranges_disjoint_app_split (in_alloc_ranges M) (in_free M) Hwd) as Hsp.
    destruct Hsp as [Hdal [Hdfree Hcross]].
    pose proof (alloc_search_nf_props M k r (in_free M) s nf HW Hdfree Hsearchdef) as Hprops.
    destruct Hprops as [nw [Hinfree [Hawle [Hnotinnf [Hnf2free [Hfree2nf Hsum]]]]]].
    unfold in_wf.
    simpl.
    split.
    { (* In-range: the new range (s, aw) and the remainder (s+aw, nw-aw) are
         subranges of the chosen free run (s, nw); everything else was in-range. *)
      intros s2 l2 Hx.
      pose proof (In_decomp_app ((s, aw) :: in_alloc_ranges M) nf (s2, l2) Hx) as Hdec.
      destruct Hdec as [Hx1 | Hx2].
      { (* (s2, l2) in (s, aw) :: in_alloc_ranges M. *)
        destruct Hx1 as [Hxh | Hxt].
        { (* (s2, l2) = (s, aw): the new allocation, a subrange of (s, nw). *)
          pose proof (f_equal fst Hxh) as Hxhs.
          simpl in Hxhs.
          subst s2.
          pose proof (f_equal snd Hxh) as Hxhl.
          simpl in Hxhl.
          subst l2.
          pose proof (Hwr s nw (In_app2 (in_alloc_ranges M) (in_free M) (s, nw) Hinfree)) as Hir.
          apply (in_range_subrange L s nw s aw).
          { lia. }
          { lia. }
          { assumption. } }
        { (* (s2, l2) in in_alloc_ranges M: was in-range before. *)
          pose proof (Hwr s2 l2 (In_app (in_alloc_ranges M) (in_free M) (s2, l2) Hxt)) as Hir.
          exact Hir. } }
      { (* (s2, l2) in nf: a free run or the remainder. *)
        pose proof (Hnf2free s2 l2 Hx2) as Hfree.
        destruct Hfree as [Hfree0 | Hrem].
        { (* (s2, l2) is a free run: in-range by Hwr. *)
          pose proof (Hwr s2 l2 (In_app2 (in_alloc_ranges M) (in_free M) (s2, l2) Hfree0)) as Hir.
          exact Hir. }
        { (* (s2, l2) = (s + aw, nw - aw): the remainder, a subrange of (s, nw). *)
          pose proof (f_equal fst Hrem) as Hrems.
          simpl in Hrems.
          subst s2.
          pose proof (f_equal snd Hrem) as Hreml.
          simpl in Hreml.
          subst l2.
          pose proof (Hwr s nw (In_app2 (in_alloc_ranges M) (in_free M) (s, nw) Hinfree)) as Hir.
          apply (in_range_subrange L s nw (s + aw) (nw - aw)).
          { lia. }
          { lia. }
          { assumption. } } } }
    split.
    { (* Disjoint: (s, aw) is disjoint from every other range, and the tail
         (in_alloc_ranges M ++ nf) is pairwise disjoint. *)
      simpl.
      split.
      { (* (s, aw) vs every element of in_alloc_ranges M ++ nf. *)
        intros s2 l2 Hx.
        pose proof (In_decomp_app (in_alloc_ranges M) nf (s2, l2) Hx) as Hdec.
        destruct Hdec as [Hx1 | Hx2].
        { (* (s2, l2) in in_alloc_ranges M. *)
          pose proof (Hcross (s2, l2) (s, nw) Hx1 Hinfree) as Hdisj.
          apply (overlap_subrange s nw s aw s2 l2).
          { lia. }
          { lia. }
          { intros Ho.
            apply Hdisj.
            apply (overlap_sym s nw s2 l2).
            exact Ho. } }
        { (* (s2, l2) in nf. *)
          pose proof (Hnf2free s2 l2 Hx2) as Hfree.
          destruct Hfree as [Hfree0 | Hrem].
          { (* (s2, l2) is a free run, disjoint from (s, nw). *)
            assert (Hneq : (s, nw) <> (s2, l2)).
            { intros Heq.
              apply Hnotinnf.
              rewrite <- Heq in Hx2.
              exact Hx2. }
            pose proof (ranges_disjoint_In (in_free M) Hdfree (s, nw) (s2, l2) Hinfree Hfree0 Hneq) as Hdisj.
            apply (overlap_subrange s nw s aw s2 l2).
            { lia. }
            { lia. }
            { exact Hdisj. } }
          { (* (s2, l2) = (s + aw, nw - aw): does not overlap (s, aw). *)
            pose proof (f_equal fst Hrem) as Hrems.
            simpl in Hrems.
            subst s2.
            pose proof (f_equal snd Hrem) as Hreml.
            simpl in Hreml.
            subst l2.
            unfold overlap.
            intros Ho.
            destruct Ho as [Ho1 Ho2].
            lia. } } }
      { (* Tail: in_alloc_ranges M ++ nf is pairwise disjoint. *)
        apply (ranges_disjoint_app (in_alloc_ranges M) nf).
        { exact Hdal. }
        { pose proof (alloc_search_nf_disjoint M k r (in_free M) s Hdfree Hfst) as Hnfdisj.
          rewrite (f_equal snd Hsearchdef) in Hnfdisj.
          exact Hnfdisj. }
        { (* Cross: every allocated range is disjoint from every nf run. *)
          intros x y Hx Hy.
          destruct y as [ys yl].
          pose proof (Hnf2free ys yl Hy) as Hynf.
          destruct Hynf as [Hyfree | Hyrem].
          { (* (ys, yl) is a free run: cross-disjoint from x. *)
            exact (Hcross x (ys, yl) Hx Hyfree). }
          { (* (ys, yl) = (s + aw, nw - aw): a subrange of (s, nw), disjoint from x. *)
            pose proof (f_equal fst Hyrem) as Hyrems.
            simpl in Hyrems.
            subst ys.
            pose proof (f_equal snd Hyrem) as Hyreml.
            simpl in Hyreml.
            subst yl.
            intros Ho.
            pose proof (overlap_sym (fst x) (snd x) (s + aw) (nw - aw) Ho) as Hosym.
            pose proof (Hcross x (s, nw) Hx Hinfree) as Hdisj.
            assert (Hdisj2 : ~overlap s nw (fst x) (snd x)).
            { intros Ho2.
              apply Hdisj.
              apply (overlap_sym s nw (fst x) (snd x)).
              exact Ho2. }
            assert (Hcontra : ~overlap (s + aw) (nw - aw) (fst x) (snd x)).
            { apply (overlap_subrange s nw (s + aw) (nw - aw) (fst x) (snd x)).
              { lia. }
              { lia. }
              { exact Hdisj2. } }
            exact (Hcontra Hosym). } } } }
    { (* Coverage: the search removes [aw] words from the free list and the
         allocation adds exactly [aw] words, so the total is preserved. *)
      cbn.
      pose proof (in_wf_cov M Hwf) as Hwc.
      rewrite <- Hwc.
      rewrite (ranges_sum_app (map (fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))) (in_alloc M)) nf).
      rewrite (ranges_sum_app (in_alloc_ranges M) (in_free M)).
      rewrite Hsum.
      change (aw + (ranges_sum (map f (in_alloc M)) + ranges_sum nf) = ranges_sum (map f (in_alloc M)) + (aw + ranges_sum nf)).
      lia. } }
  { (* [o = None]: the allocation fails, contradicting [Halloc]. *)
    simpl in Halloc.
    inversion Halloc. }
Qed.

(** [alloc_in_sound]: a successful allocation of an agent with payload width
    [k] and arity [r] places the agent's word range [(s, aw)] (where
    [aw = agent_words P (in_word_width L) k r]) in the allocated-ranges list
    and keeps it in-range. Disjointness from every other allocated range
    follows from [alloc_in_pres_wf] (the updated state is well-formed). *)
Lemma alloc_in_sound {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) (M' : Memory P L) :
  in_wf M -> 0 < in_word_width L -> alloc_in M k r = Some M' ->
  exists s, In (s, agent_words P (in_word_width L) k r) (in_alloc_ranges M') /\ in_range L s (agent_words P (in_word_width L) k r).
Proof.
  set (f := fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))).
  set (aw := agent_words P (in_word_width L) k r).
  intros Hwf HW Halloc.
  unfold alloc_in in Halloc.
  destruct (alloc_search M k r (in_free M)) as [o nf] eqn:Hsearchdef.
  destruct o as [p | ].
  { (* [o = Some (s, r')]: the allocation succeeds at word [s]. *)
    destruct p as [s r'].
    cbn in Halloc.
    inversion Halloc.
    subst M'.
    pose proof (f_equal fst Hsearchdef) as Hfst.
    pose proof (alloc_search_arity M k r (in_free M) s r' Hfst) as Hr'r.
    subst r'.
    pose proof (in_wf_range M Hwf) as Hwr.
    pose proof (in_wf_disjoint M Hwf) as Hwd.
    pose proof (ranges_disjoint_app_split (in_alloc_ranges M) (in_free M) Hwd) as Hsp.
    destruct Hsp as [Hdal [Hdfree Hcross]].
    pose proof (alloc_search_nf_props M k r (in_free M) s nf HW Hdfree Hsearchdef) as Hprops.
    destruct Hprops as [nw [Hinfree [Hawle _]]].
    exists s.
    split.
    { (* (s, aw) is the head of in_alloc_ranges M'. *)
      simpl.
      left.
      reflexivity. }
    { (* (s, aw) is a subrange of the chosen free run (s, nw), which is in-range. *)
      pose proof (Hwr s nw (In_app2 (in_alloc_ranges M) (in_free M) (s, nw) Hinfree)) as Hir.
      apply (in_range_subrange L s nw s aw).
      { lia. }
      { lia. }
      { assumption. } } }
  { (* [o = None]: the allocation fails, contradicting [Halloc]. *)
    simpl in Halloc.
    inversion Halloc. }
Qed.

(** [dealloc_in_pres_wf]: deallocating an allocation [(s, k, r)] preserves
    well-formedness. The deallocated word range [(s, aw)] (where
    [aw = agent_words P (in_word_width L) k r]) is returned to the free list;
    the surviving allocations remain pairwise disjoint (removing an element
    from a disjoint list preserves disjointness), and coverage is preserved
    because the removed allocation contributed exactly [aw] words. *)
Lemma dealloc_in_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) (M' : Memory P L) :
  in_wf M -> 0 < in_word_width L -> dealloc_in M s k r = Some M' -> in_wf M'.
Proof.
  set (f := fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))).
  set (aw := agent_words P (in_word_width L) k r).
  set (pred := fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r).
  intros Hwf HW Hdealloc.
  unfold dealloc_in in Hdealloc.
  cbn in Hdealloc.
  destruct (list_elemb (fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r) (in_alloc M)) eqn:Helem.
  { (* [list_elemb pred (in_alloc M) = true]: (s, k, r) is allocated. *)
    inversion Hdealloc.
    subst M'.
    pose proof (proj1 (list_elemb_pair (in_alloc M) s k r) Helem) as HelemIn.
    pose proof (in_wf_range M Hwf) as Hwr.
    pose proof (in_wf_disjoint M Hwf) as Hwd.
    pose proof (ranges_disjoint_app_split (in_alloc_ranges M) (in_free M) Hwd) as Hsp.
    destruct Hsp as [Hdal [Hdfree Hcross]].
    unfold in_wf.
    simpl.
    split.
    { (* In-range: surviving allocations were in-range; (s, aw) was allocated;
         free runs were in-range. *)
      intros s2 l2 Hx.
      pose proof (In_decomp_app (map f (list_remove pred (in_alloc M))) ((s, aw) :: in_free M) (s2, l2) Hx) as Hdec.
      destruct Hdec as [Hx1 | Hx2].
      { (* (s2, l2) is a surviving allocation. *)
        pose proof (proj1 (in_map_iff f (list_remove pred (in_alloc M)) (s2, l2)) Hx1) as Hdecomp.
        destruct Hdecomp as [p [Hfeq Hp']].
        pose proof (list_remove_In pred (in_alloc M) p Hp') as HpM.
        pose proof (Hwr (fst (fst p)) (snd (f p)) (In_app (in_alloc_ranges M) (in_free M) (f p) (in_map f (in_alloc M) p HpM))) as Hir.
        pose proof (f_equal fst Hfeq) as Hfps.
        simpl in Hfps.
        pose proof (f_equal snd Hfeq) as Hfsl.
        rewrite Hfps in Hir.
        rewrite Hfsl in Hir.
        exact Hir. }
      { (* (s2, l2) is in (s, aw) :: in_free M. *)
        destruct Hx2 as [Hxh | Hxt].
        { (* (s, aw) = (s2, l2): the deallocated range, was allocated. *)
          pose proof (f_equal fst Hxh) as Hxhs.
          simpl in Hxhs.
          pose proof (f_equal snd Hxh) as Hxhl.
          simpl in Hxhl.
          rewrite <- Hxhs.
          rewrite <- Hxhl.
          pose proof (Hwr s aw (In_app (in_alloc_ranges M) (in_free M) (s, aw) (in_map f (in_alloc M) (s, k, r) HelemIn))) as Hir.
          exact Hir. }
        { (* (s2, l2) is a free run: in-range. *)
          pose proof (Hwr s2 l2 (In_app2 (in_alloc_ranges M) (in_free M) (s2, l2) Hxt)) as Hir.
          exact Hir. } } }
    split.
    { (* Disjoint: surviving allocations are disjoint; (s, aw) :: in_free M is
         disjoint; and they are cross-disjoint. *)
      apply (ranges_disjoint_app (map f (list_remove pred (in_alloc M))) ((s, aw) :: in_free M)).
      { exact (map_list_remove_disjoint_aw pred (in_alloc M) Hdal). }
      { (* (s, aw) :: in_free M is pairwise disjoint. *)
        simpl.
        split.
        { (* (s, aw) vs every free run. *)
          intros s2 l2 Hx.
          exact (Hcross (s, aw) (s2, l2) (in_map f (in_alloc M) (s, k, r) HelemIn) Hx). }
        { exact Hdfree. } }
      { (* Cross: every surviving allocation is disjoint from (s, aw) :: in_free M. *)
        intros x y Hx Hy.
        pose proof (proj1 (in_map_iff f (list_remove pred (in_alloc M)) x) Hx) as Hdecomp.
        destruct Hdecomp as [p [Hfeq Hp']].
        pose proof (list_remove_In pred (in_alloc M) p Hp') as HpM.
        destruct Hy as [Hyh | Hyt].
        { (* y = (s, aw): the deallocated range. *)
          assert (Hfpneq : f p <> (s, aw)).
          { intros Hfpeq.
            pose proof (f_equal fst Hfpeq) as Hfps.
            simpl in Hfps.
            pose proof (f_equal snd Hfpeq) as Hfaw.
            pose proof (alloc_range_unique M s k r Hwf HW HelemIn p HpM Hfps Hfaw) as Huniq.
            subst p.
            pose proof (dealloc_removed_range_absent M s k r Hwf HW HelemIn) as Habs.
            exfalso.
            apply Habs.
            exact Hp'. }
          pose proof (ranges_disjoint_In (in_alloc_ranges M) Hdal (f p) (s, aw) (in_map f (in_alloc M) p HpM) (in_map f (in_alloc M) (s, k, r) HelemIn) Hfpneq) as Hdisj.
          rewrite <- Hfeq.
          rewrite <- Hyh.
          simpl.
          exact Hdisj. }
        { (* y is a free run. *)
          rewrite <- Hfeq.
          exact (Hcross (f p) y (in_map f (in_alloc M) p HpM) Hyt). } } }
    { (* Coverage: the removed allocation contributed exactly [aw] words. *)
      assert (Hsum : ranges_sum (map f (in_alloc M)) = aw + ranges_sum (map f (list_remove pred (in_alloc M)))).
      { apply (map_list_remove_sum f pred (in_alloc M) (s, k, r)).
        { change (Nat.eqb s s && Nat.eqb k k && Nat.eqb r r = true).
          assert (Hss : Nat.eqb s s = true).
          { apply (proj2 (Nat.eqb_eq s s)).
            reflexivity. }
          assert (Hkk : Nat.eqb k k = true).
          { apply (proj2 (Nat.eqb_eq k k)).
            reflexivity. }
          assert (Hrr : Nat.eqb r r = true).
          { apply (proj2 (Nat.eqb_eq r r)).
            reflexivity. }
          rewrite Hss, Hkk, Hrr.
          simpl.
          reflexivity. }
        { exact HelemIn. }
        { intros y Hy HyP.
          destruct y as [[ys yk] yr].
          simpl in HyP.
          apply (proj1 (Bool.andb_true_iff _ _)) in HyP.
          destruct HyP as [HyP1 HyP3].
          apply (proj1 (Bool.andb_true_iff _ _)) in HyP1.
          destruct HyP1 as [HyP1a HyP1b].
          apply (proj1 (Nat.eqb_eq ys s)) in HyP1a.
          apply (proj1 (Nat.eqb_eq yk k)) in HyP1b.
          apply (proj1 (Nat.eqb_eq yr r)) in HyP3.
          subst ys yk yr.
          reflexivity. } }
      change (ranges_sum (map f (list_remove pred (in_alloc M)) ++ (s, aw) :: in_free M) = in_area_len L).
      rewrite (ranges_sum_app (map f (list_remove pred (in_alloc M))) ((s, aw) :: in_free M)).
      simpl.
      pose proof (in_wf_cov M Hwf) as Hwc.
      rewrite (ranges_sum_app (in_alloc_ranges M) (in_free M)) in Hwc.
      change (ranges_sum (map f (in_alloc M)) + ranges_sum (in_free M) = in_area_len L) in Hwc.
      rewrite Hsum in Hwc.
      rewrite <- Hwc.
      lia. } }
  { (* [list_elemb pred (in_alloc M) = false]: (s, k, r) is not allocated. *)
    simpl in Hdealloc.
    inversion Hdealloc. }
Qed.

(** [dealloc_in_sound]: a successful deallocation removes the agent's word range
    [(s, aw)] (where [aw = agent_words P (in_word_width L) k r]) from the
    allocated-ranges list and returns it to the free list. The "no longer
    allocated" clause relies on the uniqueness of the allocation at word [s]
    spanning [aw] words (under [in_wf] and a positive word width) together with
    the fact that [list_remove] drops the first [(s, k, r)]-shaped element,
    leaving no copy of [(s, k, r)] behind. *)
Lemma dealloc_in_sound {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) (M' : Memory P L) :
  in_wf M -> 0 < in_word_width L -> dealloc_in M s k r = Some M' ->
  ~ In (s, agent_words P (in_word_width L) k r) (in_alloc_ranges M') /\ In (s, agent_words P (in_word_width L) k r) (in_free M').
Proof.
  set (f := fun (p : nat * nat * nat) => (fst (fst p), agent_words P (in_word_width L) (snd (fst p)) (snd p))).
  set (aw := agent_words P (in_word_width L) k r).
  set (pred := fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r).
  intros Hwf HW Hdealloc.
  unfold dealloc_in in Hdealloc.
  cbn in Hdealloc.
  destruct (list_elemb (fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r) (in_alloc M)) eqn:Helem.
  { (* [list_elemb pred (in_alloc M) = true]: (s, k, r) is allocated. *)
    inversion Hdealloc.
    subst M'.
    pose proof (proj1 (list_elemb_pair (in_alloc M) s k r) Helem) as HelemIn.
    split.
    { (* (s, aw) is no longer allocated. *)
      intros Hbad.
      pose proof (proj1 (in_map_iff f (list_remove pred (in_alloc M)) (s, aw)) Hbad) as Hdecomp.
      destruct Hdecomp as [p' [Hfeq' Hp']].
      pose proof (list_remove_In pred (in_alloc M) p' Hp') as Hp'M.
      pose proof (f_equal fst Hfeq') as Hfp's.
      simpl in Hfp's.
      pose proof (f_equal snd Hfeq') as Hfp'aw.
      pose proof (alloc_range_unique M s k r Hwf HW HelemIn p' Hp'M Hfp's Hfp'aw) as Huniq.
      subst p'.
      pose proof (dealloc_removed_range_absent M s k r Hwf HW HelemIn) as Habs.
      exfalso.
      apply Habs.
      exact Hp'. }
    { (* (s, aw) is in the free list. *)
      simpl.
      left.
      reflexivity. } }
  { (* [list_elemb pred (in_alloc M) = false]: (s, k, r) is not allocated. *)
    simpl in Hdealloc.
    inversion Hdealloc. }
Qed.

(**************************************************************************)
(** ** Auxiliary regions: wires and types allocators, and type recovery *)

(** This section implements the **wires** and **types** allocators — the two
    fixed-size auxiliary regions of the memory — together with the
    **type-recovery** machinery that reads an agent's type back out of the
    memory.

    **Fixed-size regions.** Unlike the IN region (a variable-size,
    word-granular first-fit allocator), the wires and types regions are
    **fixed-size**: the wires region has [wires_depth L] slots and the types
    region has [types_depth L] slots, each slot holding one entry. Each
    region is managed by a **free-slot list** ([wires_free] / [types_free]):
    the list of slots that are currently unoccupied. The well-formedness
    invariant ([wires_wf] / [types_wf]) requires the free list to have no
    duplicates ([NoDup]) and every slot to be in range ([s < depth]).

    **Allocation** ([alloc_wires] / [alloc_types]). Allocating a slot pops
    the **head** of the free list: if the free list is non-empty, the head
    slot is removed and the updated memory is returned ([Some]); if the free
    list is empty, the region is full and [None] is returned (the OOM
    signal).

    **Deallocation** ([dealloc_wires] / [dealloc_types]). Deallocating a
    slot [s] returns it to the free list (consing [s] onto the front). It is
    **guarded** against two errors: [s] must not already be free (no
    double-free) and [s] must be in range ([s < depth]). If either guard
    fails, [None] is returned.

    **Full** ([wires_full] / [types_full]). A region is **full** exactly
    when its free list is empty. The no-spurious-OOM properties
    ([oom_wires_iff_full] / [oom_types_iff_full]) state that the allocator
    reports OOM ([None]) **iff** the region is full — a direct consequence
    of the pop-on-alloc definition.

    **Type recovery.** The agent's type is **not stored in the agent** (see
    the agent encoding): it is recovered from the memory by [agent_type].
    [agent_type M a] recovers the type of the agent at virtual address [a]:
    * **Common case** — a *connected* port field that references [a]: the
      type is the [pf_type] of the first such port field among all allocated
      agents' port fields ([in_port_fields]).
    * **Isolated agents** — an agent referenced by no other port field: its
      type is carried in the **external isolated-agent-types table** (the
      types region), looked up by [type_table_lookup] (a scan of the
      allocated type entries for one whose [te_addr] is [a]).
    [agent_type] tries the port-field route first and falls back to the type
    table. *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers. *)

(* [inb_nat s l] is the boolean "is [s] a member of [l]" test over a
   [list nat]. It is the boolean counterpart of [In s l] used to guard the
   fixed-size deallocators (which must decide, computationally, whether a
   slot is already free). *)
Fixpoint inb_nat (s : nat) (l : list nat) : bool :=
  match l with
  | nil => false
  | h :: t => Nat.eqb h s || inb_nat s t
  end.

(** [inb_nat_In]: the boolean membership test reflects [In] (no [NoDup]
   precondition — unlike the Stdlib [list_elemb_eq]). *)
Lemma inb_nat_In (s : nat) (l : list nat) : inb_nat s l = true <-> In s l.
Proof.
  induction l as [|h t IH]; simpl.
  { split.
    - intros H. discriminate H.
    - intros H. exfalso. exact H. }
  { split.
    - intros H.
      destruct (Nat.eqb h s) eqn:Heq.
      { apply (proj1 (Nat.eqb_eq h s)) in Heq.
        subst h.
        left.
        reflexivity. }
      { simpl in H.
        right.
        apply IH in H.
        assumption. }
    - intros H.
      destruct H as [Hh | Ht].
      { (* [Hh : h = s]. *)
        assert (Heq : Nat.eqb h s = true).
        { apply (proj2 (Nat.eqb_eq h s)).
          exact Hh. }
        rewrite Heq.
        simpl.
        reflexivity. }
      { (* [Ht : In s t]. *)
        apply IH in Ht.
        destruct (Nat.eqb h s) eqn:Heq.
        { simpl. reflexivity. }
        { simpl. assumption. } } }
Qed.

(* ------------------------------------------------------------------ *)
(* Wires allocator. *)

(** [wires_wf M] is the **well-formedness invariant** of the wires
    free-slot list of [M]: the list has no duplicates ([NoDup]) and every
    slot in it is in range ([s < wires_depth L]). *)
Definition wires_wf {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  NoDup (wires_free M) /\ forall s, In s (wires_free M) -> s < wires_depth L.

(** [wires_full M] holds when the wires region of [M] is **full**: its
    free-slot list is empty (no slot is left to hand out). *)
Definition wires_full {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  wires_free M = nil.

(** [alloc_wires M] **allocates** one wires slot in [M]: it pops the head
    of the free list. If [wires_free M] is non-empty ([s :: rest]), it
    returns [Some M'] where [M'] is [M] with [wires_free] set to [rest];
    otherwise (the free list is empty, i.e. the region is full) it returns
    [None] (the OOM signal). *)
Definition alloc_wires {P : EncParams} {L : Layout} (M : Memory P L) : option (Memory P L) :=
  match wires_free M with
  | s :: rest =>
      Some (mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M)
                     (in_alloc M) (in_free M) rest (types_free M) (ap_height M))
  | nil => None
  end.

(** [dealloc_wires M s] **deallocates** the wires slot [s] in [M],
    returning it to the free list (consing [s] onto the front). It is
    **guarded** against two errors: [s] must not already be free (no
    double-free, tested by [~ In s (wires_free M)]) and [s] must be in range
    ([s < wires_depth L]). If both guards hold it returns [Some M'] where
    [M'] is [M] with [wires_free] set to [s :: wires_free M]; otherwise it
    returns [None]. *)
Definition dealloc_wires {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) : option (Memory P L) :=
  if negb (inb_nat s (wires_free M)) && Nat.ltb s (wires_depth L) then
    Some (mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M)
                   (in_alloc M) (in_free M) (s :: wires_free M) (types_free M) (ap_height M))
  else None.

(* ------------------------------------------------------------------ *)
(* Types allocator (mirrors the wires allocator over the types region). *)

(** [types_wf M] is the **well-formedness invariant** of the types
    free-slot list of [M]: the list has no duplicates ([NoDup]) and every
    slot in it is in range ([s < types_depth L]). *)
Definition types_wf {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  NoDup (types_free M) /\ forall s, In s (types_free M) -> s < types_depth L.

(** [types_full M] holds when the types region of [M] is **full**: its
    free-slot list is empty. *)
Definition types_full {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  types_free M = nil.

(** [alloc_types M] **allocates** one types slot in [M]: it pops the head
    of the free list. If [types_free M] is non-empty ([s :: rest]), it
    returns [Some M'] where [M'] is [M] with [types_free] set to [rest];
    otherwise it returns [None] (the OOM signal). *)
Definition alloc_types {P : EncParams} {L : Layout} (M : Memory P L) : option (Memory P L) :=
  match types_free M with
  | s :: rest =>
      Some (mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M)
                     (in_alloc M) (in_free M) (wires_free M) rest (ap_height M))
  | nil => None
  end.

(** [dealloc_types M s] **deallocates** the types slot [s] in [M],
    returning it to the free list. It is **guarded** by [s] not already
    being free ([~ In s (types_free M)]) and [s] being in range
    ([s < types_depth L]); if both hold it returns [Some M'] with
    [types_free] set to [s :: types_free M], else [None]. *)
Definition dealloc_types {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) : option (Memory P L) :=
  if negb (inb_nat s (types_free M)) && Nat.ltb s (types_depth L) then
    Some (mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M)
                   (in_alloc M) (in_free M) (wires_free M) (s :: types_free M) (ap_height M))
  else None.

(* ------------------------------------------------------------------ *)
(* Type recovery. *)

(** [type_table_scan M a s] scans the types-region slots [0 .. s-1] in
    **ascending slot order** and returns the [te_type] of the **first**
    (lowest-index) **allocated** slot whose [te_addr] is [a]; a slot is
    *allocated* when it is not in the free list ([~ In slot (types_free
    M)]). If no such slot exists it returns [None]. This is the scan that
    [type_table_lookup] runs over the whole region ([s = types_depth L]). *)
(* [type_slot_check M a m] inspects a **single** types-region slot [m]: it
   returns [Some (te_type (mem_types M m))] when the slot is **allocated**
   (not in the free list) and its [te_addr] is [a], else [None]. This is the
   per-slot step that [type_table_scan] composes over the slot range. *)
Definition type_slot_check {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) (m : nat) : option nat :=
  if inb_nat m (types_free M) then None
  else if Nat.eqb (te_addr (mem_types M m)) a then Some (te_type (mem_types M m))
  else None.

Fixpoint type_table_scan {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) (s : nat) : option nat :=
  match s with
  | O => None
  | S m =>
      match type_table_scan M a m with
      | Some t => Some t
      | None => type_slot_check M a m
      end
  end.

(** [type_table_lookup M a] looks up the type of the isolated agent at
    virtual address [a] in the **external isolated-agent-types table** (the
    types region): it scans the allocated type entries (those slots not in
    [types_free M]) in ascending slot order and returns the [te_type] of
    the first entry whose [te_addr] is [a], else [None]. This is the
    fallback route of type recovery for **isolated** agents (agents
    referenced by no other port field). *)
Definition type_table_lookup {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) : option nat :=
  type_table_scan M a (types_depth L).

(** [in_port_fields M] is the list of **every port field of every allocated
    agent** in [M]: for each allocated agent [(o, k, r)] (start word [o],
    payload width [k], arity [r]) in [in_alloc M], and for each port index
    [j] in [0 .. r] (i.e. [range_lt (r + 1)]), the port field
    [agent_pf (mem_in M) (in_word_width L) P k o j]. It is a [flat_map] over
    [in_alloc M]. This is the pool of port fields that [agent_type] searches
    for a connected reference to a given address. *)
Definition in_port_fields {P : EncParams} {L : Layout} (M : Memory P L) : list (port_field P) :=
  flat_map (fun (p : nat * nat * nat) =>
    let o := fst (fst p) in
    let k := snd (fst p) in
    let r := snd p in
    map (fun j => agent_pf (mem_in M) (in_word_width L) P k o j) (range_lt (r + 1)))
    (in_alloc M).

(** [agent_type_search pfs a] scans the port-field list [pfs] and returns
    the [pf_type] of the **first** port field that is **connected**
    ([pf_flag = true]) and references address [a] ([pf_addr = a]); if no
    such port field exists it returns [None]. This is the search that
    [agent_type] runs over [in_port_fields M]. *)
Fixpoint agent_type_search (P : EncParams) (pfs : list (port_field P)) (a : nat) : option nat :=
  match pfs with
  | nil => None
  | pf :: rest =>
      if pf_flag pf && Nat.eqb (pf_addr pf) a then
        Some (pf_type pf)
      else
        agent_type_search P rest a
      end.

(** [agent_type M a] **recovers the type** of the agent at virtual address
    [a] from the memory [M]. It tries the two routes in order:
    * **port-field route** (the common case): the [pf_type] of the first
      *connected* port field among all allocated agents' port fields
      ([in_port_fields M]) that references [a] — an agent that is referenced
      by some other agent's port field;
    * **type-table route** (isolated agents): if no connected port field
      references [a], the type is looked up in the external
      isolated-agent-types table ([type_table_lookup M a]).
    The result is [Some t] when a type is recovered by either route, else
    [None]. *)
Definition agent_type {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) : option nat :=
  match agent_type_search P (in_port_fields M) a with
  | Some t => Some t
  | None => type_table_lookup M a
  end.

(**************************************************************************)
(** ** Properties of the auxiliary-region allocators and type recovery *)

(* ------------------------------------------------------------------ *)
(* Well-formedness preservation for the fixed-size allocators. *)

(** [alloc_wires_pres_wf]: allocating a wires slot preserves the
    well-formedness invariant. Popping the head of a [NoDup], in-range free
    list leaves a [NoDup], in-range list. *)
Lemma alloc_wires_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (M' : Memory P L) :
  wires_wf M -> alloc_wires M = Some M' -> wires_wf M'.
Proof.
  intros Hwf Halloc.
  unfold wires_wf in Hwf.
  destruct Hwf as [Hnd Hir].
  unfold alloc_wires in Halloc.
  destruct (wires_free M) as [| sw rest].
  { (* [wires_free M = nil]: [alloc_wires M = None], contradicting [Halloc]. *)
    cbn in Halloc.
    inversion Halloc. }
  { (* [wires_free M = sw :: rest]: the allocation succeeds. *)
    cbn in Halloc.
    injection Halloc as Hm.
    subst M'.
    inversion Hnd.
    unfold wires_wf.
    split.
    { (* [NoDup rest]: the tail of a [NoDup] cons is [NoDup]. *)
      exact H2. }
    { (* every slot of [rest] is in range. *)
      intros s Hins.
      exact (Hir s (or_intror Hins)). } }
Qed.

(** [dealloc_wires_pres_wf]: deallocating a wires slot (under the guard)
    preserves the well-formedness invariant. Consing a slot that is not
    already free and is in range onto a [NoDup], in-range list leaves a
    [NoDup], in-range list. *)
Lemma dealloc_wires_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (M' : Memory P L) :
  wires_wf M -> dealloc_wires M s = Some M' -> wires_wf M'.
Proof.
  intros Hwf Hdealloc.
  unfold wires_wf in Hwf.
  destruct Hwf as [Hnd Hir].
  unfold dealloc_wires in Hdealloc.
  destruct (negb (inb_nat s (wires_free M)) && Nat.ltb s (wires_depth L)) eqn:Hguard.
  { (* guard = true: the deallocation succeeds. *)
    cbn in Hdealloc.
    pose proof (f_equal (fun o => match o with Some z => z | None => M end) Hdealloc) as Hm.
    simpl in Hm.
    subst M'.
    pose proof (proj1 (Bool.andb_true_iff (negb (inb_nat s (wires_free M))) (Nat.ltb s (wires_depth L))) Hguard) as Hparts.
    destruct Hparts as [Hnotfree Hlt].
    apply (proj1 (Bool.negb_true_iff (inb_nat s (wires_free M)))) in Hnotfree.
    apply (proj1 (Nat.ltb_lt s (wires_depth L))) in Hlt.
    assert (Hnotin : ~ In s (wires_free M)).
    { intros Hin.
      apply (proj2 (inb_nat_In s (wires_free M))) in Hin.
      rewrite Hnotfree in Hin.
      discriminate Hin. }
    unfold wires_wf.
    split.
    { (* [NoDup (s :: wires_free M)]: [s] is not already free, and the tail
          is [NoDup]. *)
      apply NoDup_cons.
      { exact Hnotin. }
      { exact Hnd. } }
    { (* every slot of [s :: wires_free M] is in range. *)
      intros s0 Hins.
      destruct Hins as [Hh | Ht].
      { (* [s0 = s]: in range by the guard. *)
        subst s0.
        exact Hlt. }
      { (* [s0] in [wires_free M]: in range by the invariant. *)
        exact (Hir s0 Ht). } } }
  { (* guard = false: [dealloc_wires M s = None], contradicting [Hdealloc]. *)
    cbn in Hdealloc.
    discriminate Hdealloc. }
Qed.

(** [alloc_types_pres_wf]: allocating a types slot preserves the
    well-formedness invariant (mirror of [alloc_wires_pres_wf]). *)
Lemma alloc_types_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (M' : Memory P L) :
  types_wf M -> alloc_types M = Some M' -> types_wf M'.
Proof.
  intros Hwf Halloc.
  unfold types_wf in Hwf.
  destruct Hwf as [Hnd Hir].
  unfold alloc_types in Halloc.
  destruct (types_free M) as [| sw rest].
  { (* [types_free M = nil]: [alloc_types M = None], contradicting [Halloc]. *)
    cbn in Halloc.
    inversion Halloc. }
  { (* [types_free M = sw :: rest]: the allocation succeeds. *)
    cbn in Halloc.
    injection Halloc as Hm.
    subst M'.
    inversion Hnd.
    unfold types_wf.
    split.
    { (* [NoDup rest]: the tail of a [NoDup] cons is [NoDup]. *)
      exact H2. }
    { (* every slot of [rest] is in range. *)
      intros s Hins.
      exact (Hir s (or_intror Hins)). } }
Qed.

(** [dealloc_types_pres_wf]: deallocating a types slot (under the guard)
    preserves the well-formedness invariant (mirror of
    [dealloc_wires_pres_wf]). *)
Lemma dealloc_types_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (M' : Memory P L) :
  types_wf M -> dealloc_types M s = Some M' -> types_wf M'.
Proof.
  intros Hwf Hdealloc.
  unfold types_wf in Hwf.
  destruct Hwf as [Hnd Hir].
  unfold dealloc_types in Hdealloc.
  destruct (negb (inb_nat s (types_free M)) && Nat.ltb s (types_depth L)) eqn:Hguard.
  { (* guard = true: the deallocation succeeds. *)
    cbn in Hdealloc.
    pose proof (f_equal (fun o => match o with Some z => z | None => M end) Hdealloc) as Hm.
    simpl in Hm.
    subst M'.
    pose proof (proj1 (Bool.andb_true_iff (negb (inb_nat s (types_free M))) (Nat.ltb s (types_depth L))) Hguard) as Hparts.
    destruct Hparts as [Hnotfree Hlt].
    apply (proj1 (Bool.negb_true_iff (inb_nat s (types_free M)))) in Hnotfree.
    apply (proj1 (Nat.ltb_lt s (types_depth L))) in Hlt.
    assert (Hnotin : ~ In s (types_free M)).
    { intros Hin.
      apply (proj2 (inb_nat_In s (types_free M))) in Hin.
      rewrite Hnotfree in Hin.
      discriminate Hin. }
    unfold types_wf.
    split.
    { (* [NoDup (s :: types_free M)]: [s] is not already free, and the tail
          is [NoDup]. *)
      apply NoDup_cons.
      { exact Hnotin. }
      { exact Hnd. } }
    { (* every slot of [s :: types_free M] is in range. *)
      intros s0 Hins.
      destruct Hins as [Hh | Ht].
      { (* [s0 = s]: in range by the guard. *)
        subst s0.
        exact Hlt. }
      { (* [s0] in [types_free M]: in range by the invariant. *)
        exact (Hir s0 Ht). } } }
  { (* guard = false: [dealloc_types M s = None], contradicting [Hdealloc]. *)
    cbn in Hdealloc.
    discriminate Hdealloc. }
Qed.

(* ------------------------------------------------------------------ *)
(* No-spurious-OOM for the fixed-size allocators. *)

(** [oom_wires_iff_full]: the wires allocator reports OOM ([alloc_wires M =
    None]) **iff** the wires region is full ([wires_full M] — the free list
    is empty). A direct consequence of the pop-on-alloc definition. *)
Lemma oom_wires_iff_full {P : EncParams} {L : Layout} (M : Memory P L) :
  alloc_wires M = None <-> wires_full M.
Proof.
  split.
  { (* [alloc_wires M = None] implies the free list is empty. *)
    intros H.
    unfold wires_full.
    unfold alloc_wires in H.
    destruct (wires_free M) as [| sw rest].
    { (* [wires_free M = nil]: the goal [wires_free M = nil] is trivial. *)
      reflexivity. }
    { (* [wires_free M = sw :: rest]: [alloc_wires M = Some ...], contradicting [H]. *)
      cbn in H.
      discriminate H. } }
  { (* the free list is empty implies [alloc_wires M = None]. *)
    intros H.
    unfold wires_full in H.
    unfold alloc_wires.
    rewrite H.
    simpl.
    reflexivity. }
Qed.

(** [oom_types_iff_full]: the types allocator reports OOM
    ([alloc_types M = None]) **iff** the types region is full
    ([types_full M] — the free list is empty). A direct consequence of the
    pop-on-alloc definition. *)
Lemma oom_types_iff_full {P : EncParams} {L : Layout} (M : Memory P L) :
  alloc_types M = None <-> types_full M.
Proof.
  split.
  { (* [alloc_types M = None] implies the free list is empty. *)
    intros H.
    unfold types_full.
    unfold alloc_types in H.
    destruct (types_free M) as [| sw rest].
    { (* [types_free M = nil]: the goal [types_free M = nil] is trivial. *)
      reflexivity. }
    { (* [types_free M = sw :: rest]: [alloc_types M = Some ...], contradicting [H]. *)
      cbn in H.
      discriminate H. } }
  { (* the free list is empty implies [alloc_types M = None]. *)
    intros H.
    unfold types_full in H.
    unfold alloc_types.
    rewrite H.
    simpl.
    reflexivity. }
Qed.

(**************************************************************************)
(** ** Soundness of type recovery *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers for type recovery. *)

(* [type_table_scan_sound]: if the scan of the types-region slots
   [0 .. s-1] returns [Some t], then there is a slot [m < s] that is
   **allocated** (not in the free list), whose [te_addr] is [a] and whose
   [te_type] is [t]. This is the induction that [type_table_lookup_sound]
   runs over the whole region. *)
Local Lemma type_table_scan_sound {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) (s : nat) (t : nat) :
  type_table_scan M a s = Some t ->
  exists m, m < s /\ ~ In m (types_free M) /\ te_addr (mem_types M m) = a /\ te_type (mem_types M m) = t.
Proof.
  induction s as [| m IH]; intros H.
  { (* [s = 0]: [type_table_scan M a 0 = None]. *)
    simpl in H.
    discriminate H. }
  { (* [s = S m]. *)
    simpl in H.
    destruct (type_table_scan M a m) as [t' | ] eqn:Hscan.
    { (* [type_table_scan M a m = Some t']: the result came from a smaller slot. *)
      apply IH in H.
      destruct H as [m' Hm'].
      destruct Hm' as [Hlt Hrest].
      destruct Hrest as [Hnotfree Haddr].
      destruct Haddr as [Haddr Hty].
      exists m'.
      split.
      { (* [m' < S m] from [m' < m]. *)
        lia. }
      { split.
        { exact Hnotfree. }
        { split.
          { exact Haddr. }
          { exact Hty. } } } }
    { (* [type_table_scan M a m = None]: the result came from slot [m] itself. *)
      unfold type_slot_check in H.
      destruct (inb_nat m (types_free M)) eqn:Hfree.
      { (* slot [m] is free: [type_slot_check = None], contradicting [H]. *)
        cbn in H.
        discriminate H. }
      { (* slot [m] is allocated. *)
        destruct (Nat.eqb (te_addr (mem_types M m)) a) eqn:Haddrb.
        { (* [te_addr (mem_types M m) = a]: [type_slot_check = Some (te_type ...)]. *)
          cbn in H.
          injection H as Ht.
          subst t.
          exists m.
          split.
          { (* [m < S m]. *)
            lia. }
          { split.
            { (* [~ In m (types_free M)] from [Hfree = false]. *)
              intros Hin.
              apply (proj2 (inb_nat_In m (types_free M))) in Hin.
              rewrite Hfree in Hin.
              discriminate Hin. }
            { split.
              { (* [te_addr (mem_types M m) = a] from [Haddrb = true]. *)
                apply (proj1 (Nat.eqb_eq (te_addr (mem_types M m)) a)) in Haddrb.
                exact Haddrb. }
              { (* [te_type (mem_types M m) = t]: by [subst t]. *)
                reflexivity. } } } }
        { (* [te_addr (mem_types M m) <> a]: [type_slot_check = None], contradicting [H]. *)
          cbn in H.
          discriminate H. } } } }
Qed.

(* [agent_type_search_sound]: if the port-field search returns [Some t],
   then there is a port field [pf] in the list that is **connected**
   ([pf_flag = true]), references address [a] ([pf_addr = a]), and has
   type [t] ([pf_type = t]). This is the induction that [agent_type_ref]
   runs over [in_port_fields M]. *)
Local Lemma agent_type_search_sound {P : EncParams} (pfs : list (port_field P)) (a : nat) (t : nat) :
  agent_type_search P pfs a = Some t ->
  exists pf, In pf pfs /\ pf_flag pf = true /\ pf_addr pf = a /\ pf_type pf = t.
Proof.
  induction pfs as [| pf rest IH]; intros H.
  { (* [pfs = nil]: [agent_type_search P nil a = None]. *)
    simpl in H.
    discriminate H. }
  { (* [pfs = pf :: rest]. *)
    simpl in H.
    destruct (pf_flag pf && Nat.eqb (pf_addr pf) a) eqn:Hguard.
    { (* guard = true: the result is [pf_type pf]. *)
      injection H as Ht.
      subst t.
      pose proof (proj1 (Bool.andb_true_iff (pf_flag pf) (Nat.eqb (pf_addr pf) a)) Hguard) as Hparts.
      destruct Hparts as [Hflag Haddrb].
      exists pf.
      split.
      { (* [In pf (pf :: rest)]. *)
        left.
        reflexivity. }
      { split.
        { exact Hflag. }
        { split.
          { (* [pf_addr pf = a] from [Haddrb = true]. *)
            apply (proj1 (Nat.eqb_eq (pf_addr pf) a)) in Haddrb.
            exact Haddrb. }
          { (* [pf_type pf = t]: by [subst t]. *)
            reflexivity. } } } }
    { (* guard = false: the result came from [rest]. *)
      apply IH in H.
      destruct H as [pf' Hpf'].
      destruct Hpf' as [Hin Hrest].
      destruct Hrest as [Hflag Haddr].
      destruct Haddr as [Haddr Hty].
      exists pf'.
      split.
      { (* [In pf' (pf :: rest)] from [In pf' rest]. *)
        right.
        exact Hin. }
      { split.
        { exact Hflag. }
        { split.
          { exact Haddr. }
          { exact Hty. } } } } }
Qed.

(* ------------------------------------------------------------------ *)
(* Public soundness properties for type recovery. *)

(** [type_table_lookup_sound]: if the isolated-agent-types table lookup
    returns [Some t] for address [a], then there is an **allocated**
    types-region slot [s] (not in the free list, in range) whose
    [te_addr] is [a] and whose [te_type] is [t]. This certifies that the
    type [t] recovered from the table genuinely belongs to the isolated
    agent at [a]. *)
Lemma type_table_lookup_sound {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) (t : nat) :
  type_table_lookup M a = Some t ->
  exists s, ~ In s (types_free M) /\ s < types_depth L /\ te_addr (mem_types M s) = a /\ te_type (mem_types M s) = t.
Proof.
  intros H.
  unfold type_table_lookup in H.
  apply type_table_scan_sound in H.
  destruct H as [s Hs].
  destruct Hs as [Hlt Hrest].
  destruct Hrest as [Hnotfree Haddr].
  destruct Haddr as [Haddr Hty].
  exists s.
  split.
  { exact Hnotfree. }
  { split.
    { exact Hlt. }
    { split.
      { exact Haddr. }
      { exact Hty. } } }
Qed.

(** [agent_type_ref]: if [agent_type M a] recovers a type [Some t] for the
    agent at address [a], then the type was recovered by one of the two
    routes:
    * **port-field route** — there is a **connected** port field
      ([pf_flag = true]) among all allocated agents' port fields
      ([in_port_fields M]) that references [a] ([pf_addr = a]) and has type
      [t] ([pf_type = t]); or
    * **type-table route** — the isolated-agent-types table lookup
      ([type_table_lookup M a]) returns [Some t].
    This certifies that the recovered type is grounded in the memory. *)
Lemma agent_type_ref {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) (t : nat) :
  agent_type M a = Some t ->
  (exists pf, In pf (in_port_fields M) /\ pf_flag pf = true /\ pf_addr pf = a /\ pf_type pf = t)
  \/ type_table_lookup M a = Some t.
Proof.
  intros H.
  unfold agent_type in H.
  destruct (agent_type_search P (in_port_fields M) a) as [t' | ] eqn:Hsearch.
  { (* port-field route: [agent_type M a = Some t']. *)
    simpl in H.
    injection H as Ht.
    subst t.
    left.
    apply agent_type_search_sound in Hsearch.
    exact Hsearch. }
  { (* type-table route: [agent_type M a = type_table_lookup M a]. *)
    simpl in H.
    right.
    exact H. }
Qed.

(**************************************************************************)
(** ** Active-pairs OOM-detecting unit *)

(** This section defines the **active-pairs OOM-detecting unit** for the
    active-pairs stack.

    **The active-pairs region.** The active-pairs region is a **stack**
    (LIFO) of active-pair records ([ap_cell]) over the words
    [1 .. ap_depth L - 1]. Word 0 is a **reserved head cell** that is
    **excluded** from the stack (it is not a stack slot). The stack's
    **capacity** is therefore the number of usable words, [ap_capacity L =
    ap_depth L - 1] (see [ap_capacity]; the exactness of this subtraction
    under the intended precondition [ap_depth L >= 1] is [ap_capacity_sane]).
    The current **stack height** is the field [ap_height M] of the [Memory]
    bundle (the number of records currently on the stack).

    **Full** ([ap_full]). The stack is **full** exactly when its height
    reaches the capacity: [ap_full M] holds when [ap_height M =
    ap_capacity L].

    **OOM-detecting unit** ([oom_ap]). [oom_ap M] is the **computational**
    OOM-detecting unit for the active-pairs region: it is the boolean
    [Nat.eqb (ap_height M) (ap_capacity L)], which is [true] exactly when
    the stack height reaches the capacity (i.e. when [ap_full M] holds).
    The reflection [oom_ap_iff_full] states this equivalence.

    **Height invariant** ([ap_height_sane]). [ap_height_sane M] holds when
    the stack height is within the capacity: [ap_height M <= ap_capacity
    L]. This is the invariant that the stack's push and pop operations
    maintain.

    **Scope.** This subtask (B1) provides only the OOM-detecting unit
    ([oom_ap]), the capacity ([ap_capacity]), and the height invariant
    ([ap_height_sane]). The actual **push** and **pop** operations on the
    stack are the control logic (B2); they are not defined here. *)

(** [ap_full M] holds when the active-pairs stack of [M] is **full**: its
    height [ap_height M] has reached the capacity [ap_capacity L] (the
    number of usable stack words, excluding the reserved head word 0). *)
Definition ap_full {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  ap_height M = ap_capacity L.

(** [oom_ap M] is the **active-pairs OOM-detecting unit**: the boolean
    [Nat.eqb (ap_height M) (ap_capacity L)], which is [true] exactly when
    the stack height reaches the capacity (i.e. when [ap_full M] holds).
    This is the computational OOM signal for the active-pairs region. *)
Definition oom_ap {P : EncParams} {L : Layout} (M : Memory P L) : bool :=
  Nat.eqb (ap_height M) (ap_capacity L).

(** [ap_height_sane M] is the **height invariant** of the active-pairs
    stack of [M]: the stack height is within the capacity, [ap_height M <=
    ap_capacity L]. This is the invariant that the stack's push and pop
    operations (the control logic, B2) maintain. *)
Definition ap_height_sane {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  ap_height M <= ap_capacity L.

(**************************************************************************)
(** ** Properties of the active-pairs OOM-detecting unit *)

(** [oom_ap_iff_full]: the active-pairs OOM-detecting unit [oom_ap M] is
    [true] **iff** the stack is full ([ap_full M] — the height reaches the
    capacity). This is the reflection of [Nat.eqb] (near-trivial). *)
Lemma oom_ap_iff_full {P : EncParams} {L : Layout} (M : Memory P L) :
  oom_ap M = true <-> ap_full M.
Proof.
  unfold oom_ap, ap_full.
  exact (Nat.eqb_eq (ap_height M) (ap_capacity L)).
Qed.

(**************************************************************************)
(** ** Wires-region normalization *)

(** This section defines the **wires-region normalization invariant**
    [wires_region_wf] and proves its preservation under the [wires_write]
    operation.

    **The invariant.** The wires region holds the **normalized** wire list:
    every allocated entry is **canonical** (its endpoints are ordered,
    [we_a < we_b], and both fit the virtual-address width), and the endpoints
    form a **matching** — no endpoint is shared by two wires, i.e. the
    flattened list of all endpoints has no duplicates. A matching is the
    **normal form** of a wire list: it has no wire-chains (a wire-chain is a
    sequence of wires in which the end of one is the start of the next; a
    matching admits no such chain because no endpoint is shared).

    **The writer.** [wires_write] writes a single entry into a slot. The
    preservation lemma [wires_write_pres_wf] states that writing a canonical,
    in-range entry whose two endpoints are **fresh** (not already among the
    region's endpoints) preserves the invariant. The converter (B4) applies
    the transitive reduction before writing, so the region always holds the
    normalized (transitively reduced) list.

    **Relation to the math model.** [wires_region_wf] states the same two
    properties that the math model of interaction nets expresses as
    *canonicality* (every wire [a, b] satisfies [a < b]) and the
    *wire-matching invariant* (the flattened list of wire ends has no
    duplicates). The lemma [wires_region_wf_matches_math] makes this
    connection explicit: the region's wire list, viewed as a list of
    [(a, b)] pairs, satisfies [a < b] (canonicality) and [NoDup] of the
    flattened ends (matching). *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers. *)

(* [wires_region_entries_aux M s] is the list of entries in the **allocated**
   wires slots [0 .. s-1] (in ascending slot order), skipping free slots. A
   slot [m] is *allocated* when it is not in the free list ([~ In m
   (wires_free M)]). This is the scan that [wires_region_entries] runs over
   the whole region ([s = wires_depth L]). *)
Local Fixpoint wires_region_entries_aux {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) : list (wire_entry P) :=
  match s with
  | O => nil
  | S m =>
      let rest := wires_region_entries_aux M m in
      if inb_nat m (wires_free M) then rest
      else rest ++ (mem_wires M m) :: nil
  end.

(** [wires_region_entries M] is the list of entries in the **allocated** wires
    slots of [M] (those slots [s] with [~ In s (wires_free M)] and [s <
    wires_depth L]), in ascending slot order. Free slots are skipped. This is
    the wire list that the normalization invariant [wires_region_wf]
    constrains. *)
Definition wires_region_entries {P : EncParams} {L : Layout} (M : Memory P L) : list (wire_entry P) :=
  wires_region_entries_aux M (wires_depth L).

(* [wires_region_ends M] is the **flattened list of endpoints** of the
   allocated wires entries of [M]: for each entry [e] in [wires_region_entries
   M], the two endpoints [we_a e] and [we_b e] are appended. This is the list
   whose [NoDup] is the matching clause of [wires_region_wf]. *)
Definition wires_region_ends {P : EncParams} {L : Layout} (M : Memory P L) : list nat :=
  concat (map (fun e => we_a e :: we_b e :: nil) (wires_region_entries M)).

(** [wires_region_wf M] is the **wires-region normalization invariant**:
    * **canonical** — every allocated entry is canonical ([wire_entry_canonical
      P e]: [we_a e < we_b e] and both endpoints fit the virtual-address
      width);
    * **matching** — the flattened list of endpoints ([wires_region_ends M])
      has no duplicates ([NoDup]), i.e. no endpoint is shared by two wires.
    A matching is the **normal form** of a wire list: it has no wire-chains. *)
Definition wires_region_wf {P : EncParams} {L : Layout} (M : Memory P L) : Prop :=
  (forall e, In e (wires_region_entries M) -> wire_entry_canonical P e)
  /\ NoDup (wires_region_ends M).

(** [wires_write M s e] is the memory obtained from [M] by writing the entry
    [e] into wires slot [s] (a single-cell write of the wires region, via
    [mem_update]). The other regions and the allocator state are unchanged.
    This is the primitive the converter (B4) uses to install a normalized wire
    into the region. *)
Definition wires_write {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) : Memory P L :=
  mkMemory (mem_in M) (mem_ap M) (mem_update (wire_entry P) (mem_wires M) s e)
           (mem_types M) (in_alloc M) (in_free M) (wires_free M) (types_free M) (ap_height M).

(* [wires_write_mem]: [wires_write] changes only the wires region, and only at
   slot [s]: the cell at [s] now holds [e], every other cell is unchanged, and
   the free list (and every other field) is untouched. *)
Local Lemma wires_write_mem {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) (m : nat) :
  mem_wires (wires_write M s e) m = (if Nat.eqb m s then e else mem_wires M m)
  /\ wires_free (wires_write M s e) = wires_free M.
Proof.
  split.
  { unfold wires_write.
    unfold mem_update.
    simpl.
    reflexivity. }
  { unfold wires_write.
    simpl.
    reflexivity. }
Qed.

(* [wires_region_entries_aux_write_prefix]: writing into slot [s] does not
   affect the scan of the slots strictly below [s]: for [k <= s], the entry
   list of the first [k] slots is unchanged by [wires_write M s e]. This is
   the "the write is invisible below [s]" fact the structural lemmas below
   build on. *)
Local Lemma wires_region_entries_aux_write_prefix {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) (k : nat) :
  k <= s -> wires_region_entries_aux (wires_write M s e) k = wires_region_entries_aux M k.
Proof.
  induction k as [|m IH]; intros Hk.
  { (* [k = 0]. *)
    simpl.
    reflexivity. }
  { (* [k = S m], [S m <= s]. [simpl] normalizes the free list (unchanged by
        the write); [unfold mem_update; simpl] normalizes the cell at [m] to
        [if Nat.eqb m s then e else mem_wires M m]. Both sides then test the
        same [inb_nat m (wires_free M)]; destruct it to resolve both ifs at
        once. *)
    simpl.
    unfold mem_update.
    simpl.
    destruct (inb_nat m (wires_free M)) eqn:Hfree.
    { (* [m] is free: both sides are the scan of the first [m] slots. *)
      apply IH.
      lia. }
    { (* [m] is allocated. [m < s] (since [S m <= s]), so the write at [s]
          does not touch slot [m]. *)
      assert (Hmne : m <> s).
      { intros Hms.
        subst s.
        lia. }
      destruct (Nat.eqb m s) eqn:Hmsb.
      { exfalso.
        apply Hmne.
        apply (proj1 (Nat.eqb_eq m s)) in Hmsb.
        exact Hmsb. }
      { assert (Hih : wires_region_entries_aux (wires_write M s e) m = wires_region_entries_aux M m).
        { apply IH.
          lia. }
        rewrite Hih.
        reflexivity. } } }
Qed.

(* [wires_region_entries_aux_write]: when slot [s] is **allocated**
   ([~ In s (wires_free M)]) and lies below the scan bound ([s < k]), writing
   [e] into slot [s] replaces exactly the entry [mem_wires M s] by [e] in the
   scanned entry list: both lists share the same prefix [l1] and suffix [l2],
   differing only in the middle element. This is the structural fact the
   preservation lemma is built on. *)
Local Lemma wires_region_entries_aux_write {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) (k : nat) :
  s < k -> ~ In s (wires_free M) ->
  exists l1 l2,
    wires_region_entries_aux M k = l1 ++ (mem_wires M s) :: l2 /\
    wires_region_entries_aux (wires_write M s e) k = l1 ++ e :: l2.
Proof.
  induction k as [|m IH]; intros Hks Hsalloc.
  { (* [k = 0]: [s < 0] is impossible. *)
    exfalso.
    lia. }
  { (* [k = S m]. [simpl] normalizes the free list (unchanged by the write);
        [unfold mem_update; simpl] normalizes the cell at [m] to
        [if Nat.eqb m s then e else mem_wires M m]. Both sides then test the
        same [inb_nat m (wires_free M)]; destruct it to resolve both ifs at
        once. *)
    simpl.
    unfold mem_update.
    simpl.
    destruct (inb_nat m (wires_free M)) eqn:Hfree.
    { (* [m] is free: the scan of the first [S m] slots is the scan of the
          first [m] slots. [s < m] (since [s < S m] and [s <> m]: [m] is free,
          [s] is allocated). *)
      assert (Hsm : s < m).
      { assert (Hsne : s <> m).
        { intros Hsm_eq.
          subst m.
          apply (proj1 (inb_nat_In s (wires_free M))) in Hfree.
          apply Hsalloc.
          exact Hfree. }
        lia. }
      pose proof (IH Hsm Hsalloc) as HIH.
      destruct HIH as [l1 [l2 [Heq1 Heq2]]].
      exists l1.
      exists l2.
      split.
      { exact Heq1. }
      { exact Heq2. } }
    { (* [m] is allocated. *)
      destruct (Nat.eqb m s) eqn:Hms.
      { (* [m = s]: the scanned slot is the written slot. The scan of the
            first [m] slots is unchanged by the write (prefix lemma), so the
            lists share the prefix [wires_region_entries_aux M m] and the
            empty suffix. *)
        assert (Hmse : m = s).
        { apply (proj1 (Nat.eqb_eq m s)).
          exact Hms. }
        exists (wires_region_entries_aux M m).
        exists nil.
        split.
        { (* [entries_aux M (S m) = (entries_aux M m) ++ (mem_wires M s) :: nil]:
              slot [m] is allocated, so the scan appends it; and [m = s]. *)
          rewrite Hmse.
          reflexivity. }
        { (* [entries_aux (wires_write M s e) (S m) = (entries_aux M m) ++ e :: nil]:
              the write replaces the cell at [m] (= [s]) by [e] and leaves the
              prefix scan unchanged. *)
          assert (Hrest : wires_region_entries_aux (wires_write M s e) m = wires_region_entries_aux M m).
          { apply wires_region_entries_aux_write_prefix.
            rewrite Hmse.
            lia. }
          rewrite Hrest.
          reflexivity. } }
      { (* [m <> s]: the scanned slot is not the written slot; the write does
            not touch it, and the structural fact holds for the scan of the
            first [m] slots (by the IH, since [s < m]). *)
        assert (Hmne : m <> s).
        { intros Heq.
          subst s.
          assert (Htt : Nat.eqb m m = true).
          { apply (proj2 (Nat.eqb_eq m m)).
            reflexivity. }
          rewrite Htt in Hms.
          discriminate Hms. }
        assert (Hsm : s < m).
        { lia. }
        pose proof (IH Hsm Hsalloc) as HIH.
        destruct HIH as [l1 [l2 [Heq1 Heq2]]].
        exists l1.
        exists (l2 ++ (mem_wires M m) :: nil).
        split.
        { rewrite Heq1.
          rewrite <- app_assoc.
          rewrite <- app_comm_cons.
          reflexivity. }
        { rewrite Heq2.
          rewrite <- app_assoc.
          rewrite <- app_comm_cons.
          reflexivity. } } } }
Qed.

(* [wires_region_entries_aux_write_free]: when slot [s] is **free**, writing
   into it does not change the scanned entry list at **any** bound [k] (the
   slot is skipped by the scan, and the write touches only slot [s]). *)
Local Lemma wires_region_entries_aux_write_free {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) (k : nat) :
  In s (wires_free M) -> wires_region_entries_aux (wires_write M s e) k = wires_region_entries_aux M k.
Proof.
  intro Hsfree.
  induction k as [|m IH]; simpl.
  { (* [k = 0]. *)
    reflexivity. }
  { (* [k = S m]. [simpl] (from the induction line) normalizes the free list
        (unchanged by the write); [unfold mem_update; simpl] normalizes the
        cell at [m] to [if Nat.eqb m s then e else mem_wires M m]. Both sides
        then test the same [inb_nat m (wires_free M)]; destruct it to resolve
        both ifs at once. *)
    unfold mem_update.
    simpl.
    destruct (inb_nat m (wires_free M)) eqn:Hfree.
    { (* [m] is free: both sides are the scan of the first [m] slots. *)
      rewrite IH.
      reflexivity. }
    { (* [m] is allocated. [m <> s] ([m] allocated, [s] free), so the write
          does not touch slot [m]. *)
      assert (Hmne : m <> s).
      { intros Hms.
        subst s.
        (* Now [Hsfree : In m (wires_free M)], but [m] is allocated
           ([inb_nat m (wires_free M) = false]). *)
        assert (Hmnot : ~ In m (wires_free M)).
        { intros Hin.
          apply (proj2 (inb_nat_In m (wires_free M))) in Hin.
          rewrite Hfree in Hin.
          discriminate Hin. }
        apply Hmnot.
        exact Hsfree. }
      destruct (Nat.eqb m s) eqn:Hmsb.
      { exfalso.
        apply Hmne.
        apply (proj1 (Nat.eqb_eq m s)) in Hmsb.
        exact Hmsb. }
      { rewrite IH.
        reflexivity. } } }
Qed.

(* [wires_region_entries_write_free]: when slot [s] is **free**, writing into
   it does not change the entry list at all (the slot is skipped by the
   scan). *)
Local Lemma wires_region_entries_write_free {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) :
  In s (wires_free M) -> wires_region_entries (wires_write M s e) = wires_region_entries M.
Proof.
  intro Hsfree.
  unfold wires_region_entries.
  apply wires_region_entries_aux_write_free.
  assumption.
Qed.

(* [wires_region_entries_aux_same_below]: when [k <= s] and the two memories
   agree on the wires cells and differ only in that [s] is free in [M] and
   allocated in [M1] ([wires_free M = s :: wires_free M1]), the scan of the
   first [k] slots is the same in [M] and in [wires_write M1 s e]: the write
   at [s] is outside the scanned range, and for slots below [s] the free
   lists of [M] and [M1] coincide. *)
Local Lemma wires_region_entries_aux_same_below {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) (M1 : Memory P L) (k : nat) :
  wires_free M = s :: wires_free M1 ->
  k <= s ->
  mem_wires M = mem_wires M1 ->
  wires_region_entries_aux M k = wires_region_entries_aux (wires_write M1 s e) k.
Proof.
  induction k as [|m IH]; intros Hfree Hk Hmem.
  { (* [k = 0]. *)
    simpl.
    reflexivity. }
  { (* [k = S m], [S m <= s], so [m < s]. *)
    simpl.
    (* [inb_nat m (wires_free M) = inb_nat m (wires_free M1)] (since [m < s]). *)
    assert (Hfree_eq : inb_nat m (wires_free M) = inb_nat m (wires_free M1)).
    { rewrite Hfree.
      simpl.
      destruct (Nat.eqb s m) eqn:Hms.
      { exfalso.
        apply (proj1 (Nat.eqb_eq s m)) in Hms.
        subst s.
        lia. }
      { simpl.
        reflexivity. } }
    destruct (inb_nat m (wires_free M)) eqn:Hfree_M.
    { (* [m] is free (in [M], hence in [M1]). *)
      assert (Hfree1 : inb_nat m (wires_free M1) = true).
      { rewrite <- Hfree_eq. reflexivity. }
      rewrite Hfree1.
      simpl.
      apply IH.
      - assumption.
      - lia.
      - assumption. }
    { (* [m] is allocated (in [M], hence in [M1]). *)
      assert (Hfree1 : inb_nat m (wires_free M1) = false).
      { rewrite <- Hfree_eq. reflexivity. }
      rewrite Hfree1.
      simpl.
      (* [simpl] unfolds [wires_write] and the [mem_wires] projection but stops
           at [mem_update]; force the full reduction of the cell at [m] to an
           [if] so the write-at-[s] test is exposed. *)
      unfold mem_update.
      simpl.
      (* Both sides append the entry at slot [m]; the cells agree, and the
           write at [s] (with [m < s]) does not touch slot [m]. *)
      assert (Hms_false : Nat.eqb m s = false).
      { destruct (Nat.eqb m s) eqn:Hb.
        { exfalso.
          apply (proj1 (Nat.eqb_eq m s)) in Hb.
          subst s.
          lia. }
        { reflexivity. } }
      rewrite Hms_false.
      simpl.
      assert (Hmem_m2 : mem_wires M m = mem_wires M1 m).
      { apply (f_equal (fun f => f m)) in Hmem.
        exact Hmem. }
      rewrite Hmem_m2.
      assert (Hmle : m <= s). { lia. }
      rewrite (IH Hfree Hmle Hmem).
      reflexivity. } }
Qed.

(** [wires_region_entries_alloc_write]: when slot [s] is **free** in [M]
    ([wires_free M = s :: wires_free M1]) and **allocated** in [M1]
    ([~ In s (wires_free M1)]), and the two memories agree on the wires
    cells ([mem_wires M = mem_wires M1]), scanning the whole region of [M]
    yields [l1 ++ l2] (slot [s] is skipped), while scanning the whole region
    of [wires_write M1 s e] yields [l1 ++ e :: l2] (slot [s] is included,
    with entry [e]). This is the structural fact the [alloc_wires_mint_pres_wf]
    lemma is built on: popping [s] from the free list and then writing a fresh
    entry [e] into it inserts exactly [e] into the entry list. *)
Lemma wires_region_entries_alloc_write {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) (M1 : Memory P L) :
  wires_free M = s :: wires_free M1 ->
  ~ In s (wires_free M1) ->
  s < wires_depth L ->
  mem_wires M = mem_wires M1 ->
  exists l1 l2,
    wires_region_entries M = l1 ++ l2 /\
    wires_region_entries (wires_write M1 s e) = l1 ++ e :: l2.
Proof.
  intros Hfree Hsalloc Hsdepth Hmem.
  (* Induct on the scan bound [k]; instantiate [k = wires_depth L] at the end. *)
  assert (Haux : forall k, s < k ->
    exists l1 l2,
      wires_region_entries_aux M k = l1 ++ l2 /\
      wires_region_entries_aux (wires_write M1 s e) k = l1 ++ e :: l2).
  { intros k Hsk.
    induction k as [|m IH].
    { (* [k = 0]: [s < 0] is impossible. *)
      exfalso.
      lia. }
    { (* [k = S m], [s < S m]. *)
      simpl.
      destruct (Nat.eqb m s) eqn:Hms.
      { (* [m = s]: the scanned slot is the written slot. In [M] it is free
            (skipped); in [wires_write M1 s e] it is allocated (included, with
            entry [e]). The scan of the first [m] slots is the same in [M] and
            in [wires_write M1 s e] (the write at [s = m] is outside the range
            [0 .. m-1], and for slots below [s] the free lists coincide). *)
        assert (Hmse : m = s).
        { apply (proj1 (Nat.eqb_eq m s)). exact Hms. }
        subst m.
        assert (Hsfree_M : inb_nat s (wires_free M) = true).
        { rewrite Hfree. simpl.
          assert (H : Nat.eqb s s = true) by (apply (proj2 (Nat.eqb_eq s s)); reflexivity).
          rewrite H. simpl. reflexivity. }
        assert (Hsalloc_M1 : inb_nat s (wires_free M1) = false).
        { destruct (inb_nat s (wires_free M1)) eqn:Hb.
          { exfalso.
            apply (proj1 (inb_nat_In s (wires_free M1))) in Hb.
            apply Hsalloc.
            exact Hb. }
          { reflexivity. } }
        rewrite Hsfree_M.
        rewrite Hsalloc_M1.
        simpl.
        assert (Hbelow : wires_region_entries_aux M s = wires_region_entries_aux (wires_write M1 s e) s).
        { apply wires_region_entries_aux_same_below.
          - assumption.
          - lia.
          - assumption. }
        exists (wires_region_entries_aux M s).
        exists nil.
        split.
        { rewrite app_nil_r. reflexivity. }
        { (* [simpl] unfolded [wires_write] + the [mem_wires] projection but
              stopped at [mem_update]; force the cell at [s] to reduce to [e]
              (the write test [Nat.eqb s s] is [true]), then the two sides agree
              by [Hbelow]. *)
          unfold mem_update.
          simpl.
          assert (Hss : Nat.eqb s s = true) by (apply (proj2 (Nat.eqb_eq s s)); reflexivity).
          rewrite Hss.
          simpl.
          rewrite <- Hbelow.
          reflexivity. } }
      { (* [m <> s]: the scanned slot is not the written slot. *)
        assert (Hmne : m <> s).
        { intros H.
          apply (proj2 (Nat.eqb_eq m s)) in H.
          rewrite H in Hms.
          discriminate Hms. }
        (* [inb_nat m (wires_free M) = inb_nat m (wires_free M1)] (since [m <> s]). *)
        assert (Hfree_eq : inb_nat m (wires_free M) = inb_nat m (wires_free M1)).
        { rewrite Hfree.
          simpl.
          destruct (Nat.eqb s m) eqn:Hms2.
          { exfalso.
            apply Hmne.
            apply (proj1 (Nat.eqb_eq s m)) in Hms2.
            symmetry.
            exact Hms2. }
          { simpl.
            reflexivity. } }
        destruct (inb_nat m (wires_free M1)) eqn:Hfree1.
        { (* [m] is free (in both [M] and [M1]): both sides are the scan of
              the first [m] slots. The [destruct eqn] above already rewrote the
              goal's [inb_nat m (wires_free M1)] to [true] and [Hfree_eq] to
              [inb_nat m (wires_free M) = true]; [rewrite Hfree_eq] + [simpl]
              collapse both [if]s to the [m]-scan. *)
          rewrite Hfree_eq.
          simpl.
          destruct (Nat.ltb s m) eqn:Hslt.
          { (* [s < m]: by the IH. *)
            assert (Hsk_m : s < m).
            { apply (proj1 (Nat.ltb_lt s m)) in Hslt. exact Hslt. }
            pose proof (IH Hsk_m) as HIH.
            destruct HIH as [l1 [l2 [Heq1 Heq2]]].
            exists l1.
            exists l2.
            split.
            { exact Heq1. }
            { exact Heq2. } }
          { (* [s >= m] is impossible: [Hsk : s < S m] gives [s <= m] and
                [m <> s] gives [s < m], contradicting [s >= m]. *)
            exfalso.
            apply Nat.ltb_ge in Hslt.
            lia. } }
        { (* [m] is allocated (in both [M] and [M1]): both sides append the
              entry at slot [m] (the write at [s] does not touch slot [m] since
              [m <> s]). As above, the [destruct eqn] already rewrote the goal's
              [inb_nat m (wires_free M1)] to [false] and [Hfree_eq] to
              [inb_nat m (wires_free M) = false]. [simpl] reduced the cell
              [mem_wires (wires_write M1 s e) m] to
              [mem_update (wire_entry P) (mem_wires M1) s e m] (the projection
              on [wires_write]); [unfold mem_update; simpl] then exposes the
              write test [if Nat.eqb m s then e else mem_wires M1 m]. Since
              [m <> s] the test is [false], so the cell is
              [mem_wires M1 m = mem_wires M m]. *)
          rewrite Hfree_eq.
          simpl.
          unfold mem_update.
          simpl.
          assert (Hms_false : Nat.eqb m s = false).
          { destruct (Nat.eqb m s) eqn:Hb.
            { exfalso.
              apply Hmne.
              apply (proj1 (Nat.eqb_eq m s)) in Hb.
              exact Hb. }
            { reflexivity. } }
          rewrite Hms_false.
          simpl.
          assert (Hmem_m1 : mem_wires M1 m = mem_wires M m).
          { apply (f_equal (fun f => f m)) in Hmem. symmetry. exact Hmem. }
          rewrite Hmem_m1.
          destruct (Nat.ltb s m) eqn:Hslt.
          { (* [s < m]: by the IH. *)
            assert (Hsk_m : s < m).
            { apply (proj1 (Nat.ltb_lt s m)) in Hslt. exact Hslt. }
            pose proof (IH Hsk_m) as HIH.
            destruct HIH as [l1 [l2 [Heq1 Heq2]]].
            exists l1.
            exists (l2 ++ (mem_wires M m) :: nil).
            split.
            { rewrite Heq1.
              rewrite <- app_assoc.
              reflexivity. }
            { rewrite Heq2.
              rewrite app_comm_cons.
              rewrite <- app_assoc.
              reflexivity. } }
          { (* [s >= m] is impossible: [Hsk : s < S m] gives [s <= m] and
                [m <> s] gives [s < m], contradicting [s >= m]. *)
            exfalso.
            apply Nat.ltb_ge in Hslt.
            lia. } } } } }
  pose proof (Haux (wires_depth L) Hsdepth) as Hstruct.
  destruct Hstruct as [l1 [l2 [Heq1 Heq2]]].
  exists l1.
  exists l2.
  split.
  { unfold wires_region_entries.
    exact Heq1. }
  { unfold wires_region_entries.
    exact Heq2. }
Qed.

(** [wires_region_entries_same_state]: the wires-region entry list depends
    only on the wires cells ([mem_wires]) and the free list ([wires_free]):
    two memories that agree on those two fields have the same entry list.
    This is the workhorse for showing that operations touching only other
    regions (the IN region, the AP region, ...) leave the wires-region
    normalization invariant [wires_region_wf] intact. *)
Lemma wires_region_entries_same_state {P : EncParams} {L : Layout} (M M' : Memory P L) :
  mem_wires M = mem_wires M' -> wires_free M = wires_free M' ->
  wires_region_entries M = wires_region_entries M'.
Proof.
  intros Hmem Hfree.
  unfold wires_region_entries in *.
  set (d := wires_depth L).
  change (wires_region_entries_aux M d = wires_region_entries_aux M' d).
  induction d as [| m IH]; simpl.
  { (* [d = 0]: both scans are empty. *)
    reflexivity. }
  { (* [d = S m]. *)
    destruct (inb_nat m (wires_free M)) eqn:Hb.
    { (* [m] is free in [M]: free in [M'] too; both scans skip it. *)
      simpl.
      rewrite Hfree in Hb.
      rewrite Hb.
      simpl.
      rewrite IH.
      reflexivity. }
    { (* [m] is allocated in [M]: allocated in [M'] too; both scans append
          the agreeing cell at [m]. *)
      simpl.
      rewrite Hfree in Hb.
      rewrite Hb.
      simpl.
      rewrite IH.
      assert (Hmem_m : mem_wires M m = mem_wires M' m).
      { apply (f_equal (fun f => f m)) in Hmem. exact Hmem. }
      rewrite Hmem_m.
      reflexivity. } }
Qed.

(* ------------------------------------------------------------------ *)
(* Main lemmas. *)

(* [range_lt_In]: the converse of [range_lt_bound]: every [s < n] is an
   element of [range_lt n]. *)
Local Lemma range_lt_In (n : nat) (s : nat) : s < n -> In s (range_lt n).
Proof.
  induction n as [|n' IH]; intros Hs.
  { exfalso. lia. }
  { simpl.
    assert (Hcases : s < n' \/ s = n').
    { lia. }
    destruct Hcases as [Hlt | Hse].
    { apply in_or_app. left.
      apply IH.
      assumption. }
    { subst s.
      apply in_or_app. right.
      simpl.
      left.
      reflexivity. } }
Qed.

(* [wires_region_entries_aux_free_scan]: if every slot below [k] is free
   ([inb_nat m (wires_free M) = true] for all [m < k]), the scan of the first
   [k] slots is empty. *)
Local Lemma wires_region_entries_aux_free_scan {P : EncParams} {L : Layout} (M : Memory P L) (k : nat) :
  (forall m, m < k -> inb_nat m (wires_free M) = true) -> wires_region_entries_aux M k = nil.
Proof.
  induction k as [|m IH]; intros Hfree_all; simpl.
  { reflexivity. }
  { assert (Hm : inb_nat m (wires_free M) = true) by (apply Hfree_all; lia).
    rewrite Hm.
    simpl.
    refine (IH _).
    intros mm Hmm.
    apply Hfree_all; lia. }
Qed.

(* [fresh_wires_entries_nil]: in the initial state, every wires slot is free,
   so the entry list is empty. *)
Local Lemma fresh_wires_entries_nil (P : EncParams) (L : Layout) :
  wires_region_entries (fresh_memory P L) = nil.
Proof.
  unfold wires_region_entries.
  apply wires_region_entries_aux_free_scan.
  intros m Hm.
  simpl.
  apply (proj2 (inb_nat_In m (range_lt (wires_depth L)))).
  apply range_lt_In.
  assumption.
Qed.

(* [NoDup_app_disjoint]: a consequence of [NoDup (l1 ++ l2)]: no element of
   [l1] occurs in [l2] (otherwise it would appear at least twice in the
   concatenation). *)
Local Lemma NoDup_app_disjoint (l1 l2 : list nat) :
  NoDup (l1 ++ l2) -> forall x, In x l1 -> ~ In x l2.
Proof.
  intros H.
  revert H.
  induction l1 as [|h l1 IH]; intros H x Hx Hy.
  { (* [l1 = nil]: [In x nil] is impossible. *)
    exfalso.
    exact Hx. }
  { (* [l1 = h :: l1]. *)
    rewrite <- app_comm_cons in H.
    destruct Hx as [Hxh | Hxt].
    { (* [x = h]: [NoDup (h :: (l1 ++ l2))] gives [~ In h (l1 ++ l2)]. *)
      subst x.
      apply (proj1 (NoDup_cons_iff h (l1 ++ l2))) in H as [Hnot _].
      apply Hnot.
      apply in_or_app.
      right.
      assumption. }
    { (* [In x l1]: by the IH, with [NoDup (l1 ++ l2)] extracted from
          [NoDup (h :: (l1 ++ l2))]. *)
      apply (proj1 (NoDup_cons_iff h (l1 ++ l2))) in H as [_ Hnd_l1l2].
      apply (IH Hnd_l1l2) in Hxt.
      apply Hxt.
      assumption. } }
Qed.

(** [wires_region_wf_init]: the initial state satisfies the wires-region
    normalization invariant (vacuously: there are no allocated wires slots). *)
Lemma wires_region_wf_init (P : EncParams) (L : Layout) :
  wires_region_wf (fresh_memory P L).
Proof.
  unfold wires_region_wf.
  split.
  { (* canonicality: vacuous (no allocated entries). *)
    intros e He.
    rewrite fresh_wires_entries_nil in He.
    exfalso.
    exact He. }
  { (* matching: [NoDup nil]. *)
    unfold wires_region_ends.
    rewrite fresh_wires_entries_nil.
    simpl.
    apply NoDup_nil. }
Qed.

(** [wires_write_pres_wf]: writing a canonical entry [e] whose two endpoints
    are **fresh** (not already among the region's endpoints) into slot [s]
    preserves the wires-region normalization invariant. The slot [s] need not
    be freshly allocated: if [s] is free, the write is invisible to the entry
    list; if [s] is allocated and in range, the write replaces the entry at
    [s] (the old entry's endpoints are discarded and the new entry's fresh
    endpoints take their place); if [s] is out of range, the write is outside
    the scanned region and the entry list is unchanged. *)
Lemma wires_write_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) :
  wires_region_wf M ->
  wire_entry_canonical P e ->
  ~ In (we_a e) (wires_region_ends M) ->
  ~ In (we_b e) (wires_region_ends M) ->
  wires_region_wf (wires_write M s e).
Proof.
  intros Hwf Hcan Hna Hnb.
  unfold wires_region_wf in Hwf.
  unfold wires_region_wf.
  destruct (inb_nat s (wires_free M)) eqn:Hsfree_bool.
  { (* [s] is free: the entry list is unchanged by the write. *)
    assert (Hsfree : In s (wires_free M)).
    { apply (proj1 (inb_nat_In s (wires_free M))) in Hsfree_bool.
      exact Hsfree_bool. }
    split.
    { intros e' He'.
      apply (proj1 Hwf).
      rewrite (wires_region_entries_write_free M s e Hsfree) in He'.
      exact He'. }
    { unfold wires_region_ends.
      rewrite (wires_region_entries_write_free M s e Hsfree).
      exact (proj2 Hwf). } }
  { (* [s] is allocated. *)
    assert (Hsalloc : ~ In s (wires_free M)).
    { intros Hin.
      apply (proj2 (inb_nat_In s (wires_free M))) in Hin.
      rewrite Hsfree_bool in Hin.
      discriminate Hin. }
    destruct (Nat.leb (S s) (wires_depth L)) eqn:Hleb.
    { (* [S s <= wires_depth L], i.e. [s < wires_depth L]: the write
          replaces the entry at slot [s]. *)
      assert (Hsdepth : s < wires_depth L).
      { apply (proj1 (Nat.leb_le (S s) (wires_depth L))) in Hleb. lia. }
      pose proof (wires_region_entries_aux_write M s e (wires_depth L) Hsdepth Hsalloc) as Hstruct.
      destruct Hstruct as [l1 [l2 [Heq1 Heq2]]].
      split.
      { (* canonicality: every entry in the new list is canonical. *)
        intros e' He'.
        unfold wires_region_entries in He'.
        rewrite Heq2 in He'.
        apply in_app_or in He'.
        destruct He' as [He'l1 | He'rest].
        { (* [e' in l1]: [e'] is in the old entry list. *)
          apply (proj1 Hwf).
          unfold wires_region_entries.
          rewrite Heq1.
          apply in_or_app.
          left.
          assumption. }
        { (* [e' in e :: l2]. *)
          destruct He'rest as [He'eq | He'l2].
          { (* [e' = e]: canonical by hypothesis. *)
            subst e'.
            exact Hcan. }
          { (* [e' in l2]: [e'] is in the old entry list. *)
            apply (proj1 Hwf).
            unfold wires_region_entries.
            rewrite Heq1.
            apply in_or_app.
            right.
            right.
            assumption. } } }
      { (* matching: [NoDup] of the new ends list. *)
        set (f := fun (e' : wire_entry P) => we_a e' :: we_b e' :: nil).
        set (A := concat (map f l1)).
        set (C := concat (map f l2)).
        set (B' := we_a e :: we_b e :: nil).
        set (B := we_a (mem_wires M s) :: we_b (mem_wires M s) :: nil).
        unfold wires_region_ends.
        unfold wires_region_entries.
        rewrite Heq2.
        change (NoDup (concat (map f (l1 ++ e :: l2)))).
        (* Goal: NoDup (concat (map f (l1 ++ e :: l2))). *)
        assert (Hends : concat (map f (l1 ++ e :: l2)) = A ++ B' ++ C).
        { rewrite map_app.
          rewrite map_cons.
          rewrite concat_app.
          rewrite concat_cons.
          cbn [A B' C f].
          reflexivity. }
        rewrite Hends.
        (* Goal: NoDup (A ++ B' ++ C) = NoDup (A ++ (B' ++ C)). *)
        (* Establish the old ends equation. *)
        assert (Hends_old : wires_region_ends M = A ++ B ++ C).
        { unfold wires_region_ends.
          unfold wires_region_entries.
          rewrite Heq1.
          change (concat (map f (l1 ++ (mem_wires M s) :: l2)) = A ++ B ++ C).
          rewrite map_app.
          rewrite map_cons.
          rewrite concat_app.
          rewrite concat_cons.
          cbn [A B C f].
          reflexivity. }
        (* Extract the old NoDup fact. *)
        assert (Hnd : NoDup (A ++ B ++ C)).
        { rewrite <- Hends_old.
          exact (proj2 Hwf). }
        (* Prove NoDup (A ++ (B' ++ C)) by NoDup_app. *)
        apply NoDup_app.
        { (* NoDup A. *)
          apply NoDup_app_remove_r in Hnd.
          exact Hnd. }
        { (* NoDup (B' ++ C). *)
          apply NoDup_app.
          { (* NoDup B'. *)
            apply NoDup_cons.
            { (* we_a e notin (we_b e :: nil). *)
              intros H.
              destruct H as [Heq | Hnil].
              { exfalso.
                assert (Hlt : we_a e < we_b e).
                { exact (proj1 Hcan). }
                rewrite <- Heq in Hlt.
                lia. }
              { exfalso.
                exact Hnil. } }
            { (* NoDup (we_b e :: nil). *)
              apply NoDup_cons.
              { intros H. exfalso. exact H. }
              { apply NoDup_nil. } } }
          { (* NoDup C. *)
            apply NoDup_app_remove_l in Hnd.
            apply NoDup_app_remove_l in Hnd.
            exact Hnd. }
          { (* forall a, In a B' -> ~ In a C: the new endpoints are fresh. *)
            intros x Hx Hx'.
            destruct Hx as [Hx1 | Hx2].
            { (* x = we_a e. *)
              subst x.
              apply Hna.
              rewrite Hends_old.
              apply in_or_app.
              right.
              apply in_or_app.
              right.
              exact Hx'. }
            { (* x in (we_b e :: nil). *)
              destruct Hx2 as [Hx2a | Hx2b].
              { (* x = we_b e. *)
                subst x.
                apply Hnb.
                rewrite Hends_old.
                apply in_or_app.
                right.
                apply in_or_app.
                right.
                exact Hx'. }
              { (* x in nil: impossible. *)
                exfalso.
                exact Hx2b. } } } }
        { (* forall a, In a A -> ~ In a (B' ++ C). *)
          intros x Hx Hy.
          apply in_app_or in Hy.
          destruct Hy as [HyB | HyC].
          { (* y in B': the new endpoints are fresh. *)
            destruct HyB as [HyB1 | HyB2].
            { (* y = we_a e. *)
              apply Hna.
              rewrite Hends_old.
              apply in_or_app.
              left.
              (* Goal: In (we_a e) A; HyB1 : we_a e = x *)
              rewrite HyB1.
              exact Hx. }
            { (* y in (we_b e :: nil). *)
              destruct HyB2 as [HyB2a | HyB2b].
              { (* y = we_b e. *)
                apply Hnb.
                rewrite Hends_old.
                apply in_or_app.
                left.
                (* Goal: In (we_b e) A; HyB2a : we_b e = x *)
                rewrite HyB2a.
                exact Hx. }
              { (* y in nil: impossible. *)
                exfalso.
                exact HyB2b. } } }
          { (* y in C: A and C are disjoint (old NoDup). *)
            pose proof (NoDup_app_disjoint A (B ++ C) Hnd x Hx) as Hcontra.
            (* Hcontra : ~ In x (B ++ C) *)
            apply Hcontra.
            (* Goal: In x (B ++ C) *)
            apply in_or_app.
            right.
            exact HyC. } } } }
    { (* [S s > wires_depth L], i.e. [s >= wires_depth L]: the write is
          outside the scanned region; the entry list is unchanged. *)
      assert (Hsdepth : wires_depth L <= s).
      { assert (Hnot : ~ (S s <= wires_depth L)).
        { intro H.
          pose proof (eq_trans (eq_sym (proj2 (Nat.leb_le (S s) (wires_depth L)) H)) Hleb) as Hcontra.
          discriminate Hcontra. }
        lia. }
      split.
      { intros e' He'.
        apply (proj1 Hwf).
        unfold wires_region_entries in *.
        rewrite (wires_region_entries_aux_write_prefix M s e (wires_depth L) Hsdepth) in He'.
        exact He'. }
      { unfold wires_region_ends, wires_region_entries.
        assert (Haux : wires_region_entries_aux (wires_write M s e) (wires_depth L)
                   = wires_region_entries_aux M (wires_depth L)).
        { exact (wires_region_entries_aux_write_prefix M s e (wires_depth L) Hsdepth). }
        rewrite Haux.
        exact (proj2 Hwf). } } }
Qed.

(* [wires_region_entries_aux_alloc_subset]: when [wires_free M = s ::
   wires_free M1] (so [wires_free M1] is a tail of [wires_free M]) and the two
   memories agree on the wires cells, every entry scanned in [M] up to slot
   [k] is also scanned in [M1] up to slot [k]. Slot [s] is free in [M]
   (skipped) but allocated in [M1] (included); every other slot has the same
   free/allocated status and the same cell in both. This is the monotonicity
   of the entry scan under allocating a slot. *)
Local Lemma wires_region_entries_aux_alloc_subset {P : EncParams} {L : Layout} (M : Memory P L) (M1 : Memory P L) (s : nat) (k : nat) (e : wire_entry P) :
  wires_free M = s :: wires_free M1 ->
  ~ In s (wires_free M1) ->
  mem_wires M = mem_wires M1 ->
  In e (wires_region_entries_aux M k) -> In e (wires_region_entries_aux M1 k).
Proof.
  induction k as [|m IH]; intros Hfree Hsalloc Hmem He.
  { (* [k = 0]: the scan is empty. *)
    simpl in He.
    exfalso.
    exact He. }
  { (* [k = S m]. *)
    simpl in He.
    simpl.
    destruct (inb_nat m (wires_free M)) eqn:Hfree_m.
    { (* [m] is free in [M]: [In m (wires_free M)]. *)
      apply (proj1 (inb_nat_In m (wires_free M))) in Hfree_m.
      rewrite Hfree in Hfree_m.
      simpl in Hfree_m.
      destruct Hfree_m as [Hms | Hmfree_M1].
      { (* [m = s]: [s] is free in [M] (the scan skips it) but allocated in
            [M1] (the scan appends the cell at [s]). The [m]-prefix scan is
            the same in both (by the IH). *)
        subst m.
        assert (Hsalloc_bool : inb_nat s (wires_free M1) = false).
        { destruct (inb_nat s (wires_free M1)) eqn:Hb.
          { exfalso.
            apply (proj1 (inb_nat_In s (wires_free M1))) in Hb.
            apply Hsalloc.
            exact Hb. }
          { reflexivity. } }
        simpl in He.
        rewrite Hsalloc_bool.
        simpl.
        apply in_or_app.
        left.
        exact (IH Hfree Hsalloc Hmem He). }
      { (* [m <> s] and [In m (wires_free M1)]: [m] is free in both, so both
            scans skip it and reduce to the [m]-prefix scan. *)
        assert (Hmfree_M1_bool : inb_nat m (wires_free M1) = true).
        { apply (proj2 (inb_nat_In m (wires_free M1))).
          exact Hmfree_M1. }
        simpl in He.
        rewrite Hmfree_M1_bool.
        simpl.
        exact (IH Hfree Hsalloc Hmem He). } }
    { (* [m] is allocated in [M]: [~ In m (wires_free M)], and since
          [wires_free M1] is a tail of [wires_free M], [m] is allocated in
          [M1] too. Both scans append the cell at [m] (which agrees). *)
      assert (Hmalloc_M : ~ In m (wires_free M)).
      { intros Hin.
        apply (proj2 (inb_nat_In m (wires_free M))) in Hin.
        rewrite Hin in Hfree_m.
        discriminate Hfree_m. }
      assert (Hmalloc_M1 : inb_nat m (wires_free M1) = false).
      { destruct (inb_nat m (wires_free M1)) eqn:Hb.
        { exfalso.
          apply (proj1 (inb_nat_In m (wires_free M1))) in Hb.
          apply Hmalloc_M.
          rewrite Hfree.
          right.
          exact Hb. }
        { reflexivity. } }
      simpl in He.
      rewrite Hmalloc_M1.
      simpl.
      apply in_app_or in He.
      destruct He as [He_rest | He_cell].
      { (* [e] is in the [m]-prefix scan. *)
        apply in_or_app.
        left.
        exact (IH Hfree Hsalloc Hmem He_rest). }
      { (* [e] is in [(mem_wires M m) :: nil]: [e = mem_wires M m], and the
              cell agrees, so [e = mem_wires M1 m]. *)
        destruct He_cell as [He_cell_eq | Hnil].
        { (* [e = mem_wires M m]: the cell agrees, so [e = mem_wires M1 m]. *)
          assert (Hmem_m : mem_wires M m = mem_wires M1 m).
          { apply (f_equal (fun f => f m)) in Hmem. exact Hmem. }
          subst e.
          rewrite Hmem_m.
          apply in_or_app.
          right.
          left.
          reflexivity. }
        { (* [In e nil]: impossible. *)
          exfalso.
          exact Hnil. } } } }
Qed.

(* [wires_region_ends_alloc_subset]: when [wires_free M = s :: wires_free M1]
   and the two memories agree on the wires cells, every endpoint that appears
   in [M]'s region-ends list also appears in [M1]'s: [M1] has all of [M]'s
   allocated slots (plus the freshly-allocated [s]), with the same cells. This
   lets a freshness premise stated w.r.t. [wires_region_ends M1] be used w.r.t.
   [wires_region_ends M]. *)
Local Lemma wires_region_ends_alloc_subset {P : EncParams} {L : Layout} (M : Memory P L) (M1 : Memory P L) (s : nat) :
  wires_free M = s :: wires_free M1 ->
  ~ In s (wires_free M1) ->
  mem_wires M = mem_wires M1 ->
  forall x, In x (wires_region_ends M) -> In x (wires_region_ends M1).
Proof.
  intros Hfree Hsalloc Hmem x Hx.
  set (f := fun (e : wire_entry P) => we_a e :: we_b e :: nil).
  unfold wires_region_ends in Hx.
  unfold wires_region_ends.
  change (In x (concat (map f (wires_region_entries M1)))).
  apply (proj1 (in_concat (map f (wires_region_entries M)) x)) in Hx.
  destruct Hx as [l' [Hl' Hxl']].
  apply (proj1 (in_map_iff f (wires_region_entries M) l')) in Hl'.
  destruct Hl' as [e' [He'in Hl'eq]].
  subst l'.
  unfold wires_region_entries in Hl'eq.
  pose proof (wires_region_entries_aux_alloc_subset M M1 s (wires_depth L) e' Hfree Hsalloc Hmem) as Hsub.
  apply Hsub in Hl'eq.
  apply (proj2 (in_concat (map f (wires_region_entries M1)) x)).
  exists (f e').
  split.
  { apply (proj2 (in_map_iff f (wires_region_entries M1) (f e'))).
    exists e'.
    split.
    { reflexivity. }
    { exact Hl'eq. } }
  { exact Hxl'. }
Qed.

(** [alloc_wires_mint_pres_wf]: allocating a wires slot ([alloc_wires]) and
    then writing a fresh canonical entry [e] into the freshly-allocated slot
    [s] preserves the wires-region normalization invariant. [M1] is the memory
    obtained from [M] by popping [s] off the free list ([wires_free M = s ::
    wires_free M1]); [e]'s endpoints are fresh w.r.t. [M1]'s region-ends (which
    include the old garbage entry at [s], so they are a fortiori fresh w.r.t.
    [M]'s region-ends). The minted entry [e] is canonical and its endpoints do
    not collide with any existing endpoint, so the region stays normalized. *)
Lemma alloc_wires_mint_pres_wf {P : EncParams} {L : Layout} (M : Memory P L) (M1 : Memory P L) (s : nat) (e : wire_entry P) :
  alloc_wires M = Some M1 ->
  wires_free M = s :: wires_free M1 ->
  wires_wf M ->
  wires_region_wf M ->
  wire_entry_canonical P e ->
  ~ In (we_a e) (wires_region_ends M1) ->
  ~ In (we_b e) (wires_region_ends M1) ->
  wires_region_wf (wires_write M1 s e).
Proof.
  intros Halloc Hfree Hwf Hregwf Hcan Hna Hnb.
  (* Extract [mem_wires M = mem_wires M1] from [Halloc]. *)
  unfold alloc_wires in Halloc.
  rewrite Hfree in Halloc.
  cbn in Halloc.
  injection Halloc as Hm.
  pose proof (f_equal mem_wires Hm) as Hmem.
  simpl in Hmem.
  (* Derive [~ In s (wires_free M1)] and [s < wires_depth L] from [wires_wf M]. *)
  unfold wires_wf in Hwf.
  destruct Hwf as [Hnd Hir].
  assert (Hsalloc : ~ In s (wires_free M1)).
  { rewrite Hfree in Hnd.
    inversion Hnd.
    exact H1. }
  assert (Hsdepth : s < wires_depth L).
  { apply (Hir s).
    rewrite Hfree.
    left.
    reflexivity. }
  (* Structural fact: the entry list of [wires_write M1 s e] is [l1 ++ e :: l2]
        where the entry list of [M] is [l1 ++ l2]. *)
  pose proof (wires_region_entries_alloc_write M s e M1 Hfree Hsalloc Hsdepth Hmem) as Hstruct.
  destruct Hstruct as [l1 [l2 [Heq1 Heq2]]].
  (* Freshness of [e]'s endpoints w.r.t. [M]'s region-ends (from the premises
        w.r.t. [M1]'s, via the subset). *)
  set (f := fun (e' : wire_entry P) => we_a e' :: we_b e' :: nil).
  set (A := concat (map f l1)).
  set (C := concat (map f l2)).
  set (B' := we_a e :: we_b e :: nil).
  assert (Hna_M : ~ In (we_a e) (wires_region_ends M)).
  { intros Hin.
    apply Hna.
    exact (wires_region_ends_alloc_subset M M1 s Hfree Hsalloc Hmem (we_a e) Hin). }
  assert (Hnb_M : ~ In (we_b e) (wires_region_ends M)).
  { intros Hin.
    apply Hnb.
    exact (wires_region_ends_alloc_subset M M1 s Hfree Hsalloc Hmem (we_b e) Hin). }
  (* [wires_region_ends M = A ++ C] and [wires_region_ends (wires_write M1 s e)
        = A ++ B' ++ C]. *)
  assert (Hends_M : wires_region_ends M = A ++ C).
  { unfold wires_region_ends.
    rewrite Heq1.
    rewrite map_app.
    rewrite concat_app.
    cbn [A C f].
    reflexivity. }
  assert (Hends_new : wires_region_ends (wires_write M1 s e) = A ++ B' ++ C).
  { unfold wires_region_ends.
    rewrite Heq2.
    rewrite map_app.
    rewrite map_cons.
    rewrite concat_app.
    rewrite concat_cons.
    cbn [A B' C f].
    reflexivity. }
  (* Extract the old NoDup fact. *)
  assert (HndAC : NoDup (A ++ C)).
  { rewrite <- Hends_M.
    exact (proj2 Hregwf). }
  (* Canonicality: every entry in [l1 ++ e :: l2] is canonical. *)
  unfold wires_region_wf.
  split.
  { intros e' He'.
    rewrite Heq2 in He'.
    apply in_app_or in He'.
    destruct He' as [He'l1 | He'rest].
    { (* [e' in l1]: in the old entry list. *)
      apply (proj1 Hregwf).
      rewrite Heq1.
      apply in_or_app.
      left.
      exact He'l1. }
    { (* [e' in e :: l2]. *)
      destruct He'rest as [He'eq | He'l2].
      { (* [e' = e]: canonical by hypothesis. *)
        subst e'.
        exact Hcan. }
      { (* [e' in l2]: in the old entry list. *)
        apply (proj1 Hregwf).
        rewrite Heq1.
        apply in_or_app.
        right.
        exact He'l2. } } }
  { (* Matching: [NoDup (A ++ B' ++ C)]. *)
    rewrite Hends_new.
    rewrite app_assoc.
    apply NoDup_app.
    { (* NoDup (A ++ B'). *)
      apply NoDup_app.
      { (* NoDup A. *)
        apply NoDup_app_remove_r in HndAC.
        exact HndAC. }
      { (* NoDup B'. *)
        apply NoDup_cons.
        { (* we_a e notin (we_b e :: nil). *)
          intros H.
          destruct H as [Heq | Hnil].
          { exfalso.
            assert (Hlt : we_a e < we_b e).
            { exact (proj1 Hcan). }
            rewrite <- Heq in Hlt.
            lia. }
          { exfalso.
            exact Hnil. } }
        { (* NoDup (we_b e :: nil). *)
          apply NoDup_cons.
          { intros H. exfalso. exact H. }
          { apply NoDup_nil. } } }
      { (* forall x, In x A -> ~ In x B': [e]'s endpoints are fresh w.r.t. [M]. *)
        intros x Hx Hx'.
        destruct Hx' as [Hx'a | Hx'b].
        { (* x = we_a e. *)
          subst x.
          apply Hna_M.
          rewrite Hends_M.
          apply in_or_app.
          left.
          exact Hx. }
        { (* x in (we_b e :: nil). *)
          destruct Hx'b as [Hx'b_eq | Hx'b_nil].
          { (* x = we_b e. *)
            subst x.
            apply Hnb_M.
            rewrite Hends_M.
            apply in_or_app.
            left.
            exact Hx. }
          { (* x in nil: impossible. *)
            exfalso.
            exact Hx'b_nil. } } } }
    { (* NoDup C. *)
      apply NoDup_app_remove_l in HndAC.
      exact HndAC. }
    { (* forall x, In x (A ++ B') -> ~ In x C. *)
      intros x Hx Hy.
      apply in_app_or in Hx.
      destruct Hx as [HxA | HxB'].
      { (* x in A: A and C are disjoint (old NoDup). *)
        pose proof (NoDup_app_disjoint A C HndAC x HxA) as Hcontra.
        apply Hcontra.
        exact Hy. }
      { (* x in B': [e]'s endpoints are fresh w.r.t. [M]. *)
        destruct HxB' as [HxB1 | HxB2].
        { (* x = we_a e. *)
          subst x.
          apply Hna_M.
          rewrite Hends_M.
          apply in_or_app.
          right.
          exact Hy. }
        { (* x in (we_b e :: nil). *)
          destruct HxB2 as [HxB2a | HxB2b].
          { (* x = we_b e. *)
            subst x.
            apply Hnb_M.
            rewrite Hends_M.
            apply in_or_app.
            right.
            exact Hy. }
          { (* x in nil: impossible. *)
            exfalso.
            exact HxB2b. } } } } }
Qed.

(** [wires_region_wf_matches_math]: the wires-region normalization invariant
    states the same two properties that the math model of interaction nets
    expresses as *canonicality* and the *wire-matching invariant*: the
    region's wire list, viewed as a list of [(a, b)] pairs, satisfies [a < b]
    for every pair (canonicality) and the flattened list of wire ends has no
    duplicates (matching). *)
Lemma wires_region_wf_matches_math {P : EncParams} {L : Layout} (M : Memory P L) :
  wires_region_wf M ->
  let ws := map (fun e => (we_a e, we_b e)) (wires_region_entries M) in
  (forall a b, In (a, b) ws -> a < b)
  /\ NoDup (concat (map (fun p => fst p :: snd p :: nil) ws)).
Proof.
  intro Hwf.
  unfold wires_region_wf in Hwf.
  set (ws := map (fun e => (we_a e, we_b e)) (wires_region_entries M)).
  change ((forall a b, In (a, b) ws -> a < b) /\ NoDup (concat (map (fun p => fst p :: snd p :: nil) ws))).
  split.
  { (* canonicality: [a < b] for each pair in [ws]. *)
    intros a b Hpair.
    apply (proj1 (in_map_iff _ _ _)) in Hpair.
    destruct Hpair as [e [Heq Hin]].
    (* [Heq : (we_a e, we_b e) = (a, b)], [Hin : In e (wires_region_entries M)]. *)
    assert (Hcan : wire_entry_canonical P e).
    { apply (proj1 Hwf). assumption. }
    pose proof (proj1 Hcan) as Hlt.
    pose proof (f_equal fst Heq) as Ha.
    pose proof (f_equal snd Heq) as Hb.
    simpl in Ha, Hb.
    rewrite Ha, Hb in Hlt.
    exact Hlt. }
  { (* matching: [NoDup] of the flattened ends. *)
    assert (Hends : concat (map (fun p => fst p :: snd p :: nil) ws) = wires_region_ends M).
    { unfold wires_region_ends, ws.
      f_equal.
      exact (eq_trans (map_map _ _ _)
                      (map_ext _ _ (fun e => eq_refl) _)). }
    rewrite Hends.
    exact (proj2 Hwf). }
Qed.
