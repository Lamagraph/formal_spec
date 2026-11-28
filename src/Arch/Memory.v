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
 * **This subtask (S1) contributes the read-only bit primitives** that the
 * section-6 field encoding (S2) builds on: the IN region is viewed as a
 * stream of bits grouped into [W]-bit words, and [mem_bit] / [bits_get] read
 * individual bits and runs of bits from that stream. Writing bits back
 * ([bits_set]) is **deferred to the converter (B4)** — B1 only *reads* the IN
 * region (type recovery).
 *
 * **Design decisions** (recorded here because the rendered code is the
 * specification):
 * * **(a) Bit-stream view of the IN region.** The IN region is a [mem nat] of
 *   [W]-bit words. A *stream bit index* [i] addresses word [i / W], bit
 *   [i % W] within that word (see [mem_bit]). Bits are ordered **LSB-first**:
 *   bit 0 is the least significant.
 * * **(b) Read-only in B1.** B1 defines only the read primitives
 *   ([mem_bit], [bits_get]); the writer ([bits_set]) is the converter's (B4)
 *   job, since B1's use of the IN region is type recovery (reading).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Bram.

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
(** ** Bit stream *)

(** [mem_bit m W i] is the **stream bit** at index [i] of the IN region [m],
    where the region is a [mem nat] of [W]-bit words. Stream bit [i] lies in
    word [i / W], at bit position [i % W] within that word (bit 0 = least
    significant, i.e. the **LSB-first** ordering). Thus [mem_bit m W i] is bit
    [i % W] of the word [m (i / W)].

    This is the read primitive that the section-6 field encoding (S2) builds
    on: a field occupying stream bits [start .. start+len-1] is read by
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

    **Writing** a run of bits back into the region ([bits_set]) is **deferred
    to the converter (B4)**: B1 only *reads* the IN region (type recovery). *)
Fixpoint bits_get (m : mem nat) (W : nat) (start : nat) (len : nat) : nat :=
  match len with
  | O => O
  | S l => bits_get m W start l + (if mem_bit m W (start + l) then 2 ^ l else O)
  end.

(**************************************************************************)
(** ** Properties of the bit primitives *)

(* ------------------------------------------------------------------ *)
(* Local proof helpers. These are standard facts about [Nat.testbit]
   (number-first, index-second) and powers of two, used only to discharge the
   obligations in [bits_get_range] / [bits_get_bit] below. They are [Local]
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
