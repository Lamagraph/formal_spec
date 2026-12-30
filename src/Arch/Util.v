(**
 * Util — shared generic nat / bit / list facts for the [Arch] layer.
 *
 * This module collects the **generic** (domain-independent) arithmetic,
 * bit-level, and list facts that the [Arch] modules rely on. It exists so
 * that a single shared copy of each fact lives in one place, instead of
 * being re-proved (sometimes duplicated) in each consumer.
 *
 * **Layering.** [Util] sits at the **bottom** of the [Arch] layer, below
 * every other [Arch] module. It is **Stdlib-only** — it [Require Import]s
 * Rocq Stdlib ([PeanoNat], [Bool], [Lists], [micromega.Lia]) but **no**
 * project module ([LamaGraph.*]). This keeps it reusable by any [Arch]
 * module without creating a dependency cycle.
 *
 * **Consolidation policy**:
 * * **Moved here (Group A):** the generic nat/bit/list helpers that were
 *   scattered (and sometimes duplicated) across earlier [Arch] modules — the
 *   bit-arithmetic facts ([div2_lt],
 *   [testbit_*], [no_carry], [add_mul_lt], [mod_mod_pow2], [div_mod_shift]),
 *   the list primitives and their facts ([range_lt], [inb_nat], [list_elemb],
 *   [list_remove], [NoDup_app_disjoint]), and the prefix-sum / list-sum facts
 *   ([transfer_start] and its lemmas). Each is moved **verbatim** (statement
 *   and proof) and made public.
 * * **Deleted in favour of Stdlib (Group B):** home-brewed lemmas that merely
 *   re-prove a Stdlib fact ([pow2_pos] -> [Nat.pow_lower_bound], [mod_lt] ->
 *   [Nat.mod_upper_bound], [In_app]/[In_app2] -> [in_or_app], [mod2_testbit] ->
 *   [Nat.bit0_mod], [rep_pf] -> [List.repeat], and so on). Their use sites are
 *   rewritten to the Stdlib lemma directly.
 * * **Kept local (Group C):** the domain-specific facts that depend on [Arch]
 *   definitions ([pack_form], [agent_bits_pos], the interval-lemma family,
 *   [map_list_remove_sum], ...) stay in their home modules.
 *
 * After this consolidation, a repo-wide search for any moved or deleted name
 * finds it in exactly one place (here) or nowhere: no duplicate generic
 * fact remains in the [Arch] layer.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.

Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** Bit-arithmetic facts *)

(* [div2_lt]: halving a number strictly below [2*b] lands strictly below [b].
   Steps the [testbit_lt] / [testbit_add_pow] inductions down one bit. *)
Lemma div2_lt (a b : nat) : a < 2 * b -> Nat.div2 a < b.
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
Lemma div2_add_double (a b : nat) : Nat.div2 (a + 2 * b) = Nat.div2 a + b.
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

(* [testbit_lt]: a number strictly below [2^l] has its [l]-th bit clear. *)
Lemma testbit_lt (a l : nat) : a < 2 ^ l -> Nat.testbit a l = false.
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
Lemma testbit_add_pow (a l : nat) : a < 2 ^ l -> Nat.testbit (a + 2 ^ l) l = true.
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
Lemma testbit_add_pow_low (a k l : nat) :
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
      { (* [Nat.odd (2 * 2^k) = false]: [2 * 2^k] is even, so its parity bit
           is clear. [Nat.odd n = negb (Nat.even n)], and [Nat.even (2*m)]
           follows from [Nat.even 2] ([Nat.even_mul]). *)
        change (Nat.odd (2 * 2 ^ k) = false).
        change (negb (Nat.even (2 * 2 ^ k)) = false).
        rewrite (Nat.even_mul 2 (2 ^ k)).
        rewrite Nat.even_2.
        simpl.
        reflexivity. }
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

(* [add_mul_lt]: if [a < A] and [b < B] then [a + A * b < A * B]
   (positive [A]): [b] copies of [A] plus a low part below [A] cannot
   reach [B] copies of [A]. *)
Lemma add_mul_lt (a A b B : nat) : 0 < A -> a < A -> b < B -> a + A * b < A * B.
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

(* [mod_mod_pow2]: masking twice by powers of two collapses to the smaller
   mask: when [b <= c], [(a mod 2^c) mod 2^b = a mod 2^b] (the low [b] bits
   are unchanged by the larger [2^c] mask). The "a remainder is stable under
   a coarser mask" step for the unpack round-trip. *)
Lemma mod_mod_pow2 (a b c : nat) : b <= c -> (a mod 2 ^ c) mod 2 ^ b = a mod 2 ^ b.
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
  rewrite (Nat.Div0.mod_add (a mod 2 ^ c) (2 ^ (c - b) * (a / 2 ^ c)) (2 ^ b)).
  reflexivity.
Qed.

(* [div_mod_shift]: shifting a masked value down by [a] bits and re-masking
   with [2^b] equals masking the original value by [2^(a+b)] and shifting
   down by [a] bits: [(v mod 2^(a+b)) / 2^a = (v / 2^a) mod 2^b]. This is
   the "extract a bit range" identity underlying [unpack_pf]. *)
Lemma div_mod_shift (v a b : nat) :
  (v mod 2 ^ (a + b)) / 2 ^ a = (v / 2 ^ a) mod 2 ^ b.
Proof.
  assert (Hnza : 2 ^ a <> 0). { apply (Nat.pow_nonzero 2 a). lia. }
  assert (Hdiv : v / 2 ^ a = 2 ^ b * (v / 2 ^ (a + b)) + (v mod 2 ^ (a + b)) / 2 ^ a).
  { assert (Hdm : v = 2 ^ (a + b) * (v / 2 ^ (a + b)) + v mod 2 ^ (a + b)) by (apply Nat.div_mod_eq).
    rewrite Hdm at 1.
    rewrite (Nat.pow_add_r 2 a b) at 1.
    rewrite <- Nat.mul_assoc.
    rewrite (Nat.add_comm (2 ^ a * (2 ^ b * (v / 2 ^ (a + b)))) (v mod 2 ^ (a + b))).
    rewrite <- (Nat.mul_comm (2 ^ b * (v / 2 ^ (a + b))) (2 ^ a)).
    rewrite (Nat.div_add (v mod 2 ^ (a + b)) (2 ^ b * (v / 2 ^ (a + b))) (2 ^ a) Hnza).
    rewrite Nat.add_comm.
    reflexivity. }
  rewrite Hdiv.
  rewrite (Nat.add_comm (2 ^ b * (v / 2 ^ (a + b))) ((v mod 2 ^ (a + b)) / 2 ^ a)).
  rewrite <- (Nat.mul_comm (v / 2 ^ (a + b)) (2 ^ b)).
  rewrite (Nat.Div0.mod_add ((v mod 2 ^ (a + b)) / 2 ^ a) (v / 2 ^ (a + b)) (2 ^ b)).
  assert (Hr : v mod 2 ^ (a + b) < 2 ^ (a + b)).
  { apply Nat.mod_bound_pos.
    - lia.
    - apply (Nat.pow_lower_bound 2 (a + b)). lia. }
  assert (Hr2 : (v mod 2 ^ (a + b)) / 2 ^ a < 2 ^ b).
  { apply Nat.Div0.div_lt_upper_bound.
    rewrite <- (Nat.pow_add_r 2 a b).
    exact Hr. }
  rewrite (Nat.mod_small ((v mod 2 ^ (a + b)) / 2 ^ a) (2 ^ b) Hr2).
  reflexivity.
Qed.

(**************************************************************************)
(** ** List primitives and their facts *)

(** [range_lt n] is the list of the naturals strictly below [n], in
    ascending order ([range_lt 0] is empty, [range_lt 1] is the singleton
    list containing 0, and so on). This is the [0 ..< n] range helper used
    to initialize the free-slot lists. *)
Fixpoint range_lt (n : nat) : list nat :=
  match n with
  | O => nil
  | S m => range_lt m ++ m :: nil
  end.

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

(* [range_lt_In]: the converse of [range_lt_bound]: every [s < n] is an
   element of [range_lt n]. *)
Lemma range_lt_In (n : nat) (s : nat) : s < n -> In s (range_lt n).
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

(** [iter f n a] is the **n-fold iteration** of the state function [f] on the
    initial value [a]: [iter f 0 a = a] and [iter f (S n) a = iter f n (f a)].
    It is the per-cycle unfolding used by the machine [progress] laws
    ([iter step n s] is the state reached from [s] after [n] cycles). *)
Fixpoint iter {A : Type} (f : A -> A) (n : nat) (a : A) : A :=
  match n with
  | O => a
  | S n' => iter f n' (f a)
  end.

(** [iter_S]: [iter f (S n) a = iter f n (f a)] (the [iter] recursion law).
    Together with [iter_comm], normalizes [iter f (S n) a] to [f (iter f n a)]. *)
Lemma iter_S (A : Type) (f : A -> A) (n : nat) (a : A) :
  iter f (S n) a = iter f n (f a).
Proof.
  intros. reflexivity.
Qed.

(** [iter_comm]: [iter f k (f a) = f (iter f k a)] — commuting one [f] past
    [k] iterations of [f]. *)
Lemma iter_comm (A : Type) (f : A -> A) (k : nat) (a : A) :
  iter f k (f a) = f (iter f k a).
Proof.
  revert a. induction k; intros a; cbn; auto.
Qed.

(** [iter_add]: [iter f (m + n') a = iter f n' (iter f m a)] — splitting
    [m + n'] iterations of [f] into [m] iterations followed by [n']. *)
Lemma iter_add (A : Type) (f : A -> A) (m n' : nat) (a : A) :
  iter f (m + n') a = iter f n' (iter f m a).
Proof.
  revert a. induction m; intros a; cbn; auto.
Qed.

(** [iter_step]: the one-step law for an [iter] trajectory:
    [iter f (S n) a = f (iter f n a)] — stepping the trajectory once
    applies [f] to the state at [n] cycles. This is the single unfolding
    used by trajectory proofs: it is [iter_S] followed by [iter_comm],
    so a proof that steps a trajectory once should rewrite with
    [iter_step] instead of the [iter_S] / [iter_comm] pair. *)
Lemma iter_step (A : Type) (f : A -> A) (n : nat) (a : A) :
  iter f (S n) a = f (iter f n a).
Proof.
  intros. exact (eq_trans (iter_S A f n a) (iter_comm A f n a)).
Qed.

(** [iter_add2]: splitting [a + b + c] iterations of [f] into [a], then
    [b], then [c] iterations. The two-term form of the [iter_add] chain
    used when a bound decomposes into three phase bounds. *)
Lemma iter_add2 (A : Type) (f : A -> A) (a b c : nat) (x : A) :
  iter f ((a + b) + c) x = iter f c (iter f b (iter f a x)).
Proof.
  intros. rewrite (iter_add A f (a + b) c x).
  rewrite (iter_add A f a b x).
  reflexivity.
Qed.

(**
  [stay_scheme]: the ONE phase-parameterized stay lemma for the
  controller phases. While a phase's window predicate
  [win] stays [false] along the phase trajectory [traj] (from the
  entry protocol state [q0] and entry live part [live s]), the
  controller stays in phase [ph] and the protocol-local state stays
  [mkproto (fst (traj q0 (live s) j))] at every [iter step j s],
  [j <= k].

  The phase predicate is [ctl st = ph] (with protocol [proto st]);
  the per-phase window condition is [win (traj q0 (live s) j) = false].
  Everything phase-specific is a hypothesis, proved once per
  instance:

  - [Hdrive_ctl]: driving a state in [ph] keeps the phase;
  - [Hdrive_proto]: driving a state whose protocol/live parts match
    trajectory index [n] moves the protocol to index [S n];
  - [Hdone_false]: the phase completion predicate [done] is [false]
    on the driven state when the window is [false] at index [S n]
    (this is where the phase's wiring law / done unfolding lives);
  - [Hstep_false]: [step] on a non-completing driven state is the
    driven state itself (the [step_*_eval] law with [done = false]);
  - [Hwire]: while the stay conclusion holds up to [n], the live
    part and protocol of [iter step n s] match trajectory index [n]
    (the [joint_wiring_*] law for protocol phases, the
    [wiring_*] + [wiring_all_true_*] laws for [PLNone] phases).

  Instances: [get_stay_when_notloaded] ([PLGet] / [get_traj]),
  [prepare_stay_when_notdone] / [reduce_stay_when_notdone] /
  [apply_stay_when_notdone] ([PLNone] phases, trajectory
  [(tt, iter <part>.step j (part s))]), [alloc*_stay_when_waiting*]
  ([PLAlloc] / [alloc_traj]), and [free*_stay_when_pending]
  ([PLFree] / [free_traj]). Each instance keeps its original
  statement verbatim and discharges the five hypotheses above.
*)
Lemma stay_scheme {T Phase Proto Q L : Type}
  (step drive : T -> T) (ctl : T -> Phase) (proto : T -> Proto)
  (mkproto : Q -> Proto) (traj : Q -> L -> nat -> Q * L) (live : T -> L)
  (done : T -> bool) (win : Q * L -> bool)
  (s : T) (ph : Phase) (q0 : Q) (k : nat) :
  ctl s = ph ->
  proto s = mkproto q0 ->
  traj q0 (live s) 0 = (q0, live s) ->
  (forall j, j <= k -> win (traj q0 (live s) j) = false) ->
  (forall st q', ctl st = ph -> proto st = mkproto q' -> ctl (drive st) = ph) ->
  (forall st n, ctl st = ph ->
     proto st = mkproto (fst (traj q0 (live s) n)) ->
     live st = snd (traj q0 (live s) n) ->
     proto (drive st) = mkproto (fst (traj q0 (live s) (S n)))) ->
  (forall st n, ctl st = ph ->
     proto st = mkproto (fst (traj q0 (live s) n)) ->
     live st = snd (traj q0 (live s) n) ->
     win (traj q0 (live s) (S n)) = false ->
     done (drive st) = false) ->
  (forall st, ctl (drive st) = ph -> done (drive st) = false -> step st = drive st) ->
  (forall n, (forall j, j <= n ->
        ctl (iter step j s) = ph /\
        proto (iter step j s) = mkproto (fst (traj q0 (live s) j))) ->
        live (iter step n s) = snd (traj q0 (live s) n) /\
        proto (iter step n s) = mkproto (fst (traj q0 (live s) n))) ->
  forall j, j <= k ->
    ctl (iter step j s) = ph /\
    proto (iter step j s) = mkproto (fst (traj q0 (live s) j)).
Proof.
  intros Hctl0 Hproto0 Htraj0 Hwin Hdrive_ctl Hdrive_proto Hdone_false
         Hstep_false Hwire.
  induction k as [| k IH]; intros j Hj.
  - assert (Hj0 : j = 0) by lia. subst j. cbn [iter].
    split; [exact Hctl0|].
    rewrite Htraj0. cbn [fst]. exact Hproto0.
  - assert (Hwin_k : forall j, j <= k -> win (traj q0 (live s) j) = false)
      by (intros j0 Hj0; apply Hwin; lia).
    assert (Hj' : j <= k \/ j = S k) by lia.
    destruct Hj' as [Hj' | Hj'].
    + exact (IH Hwin_k j Hj').
    + subst j.
      destruct (IH Hwin_k k (le_n k)) as [Hctl_k Hproto_k].
      destruct (Hwire k (fun j0 Hj0 => IH Hwin_k j0 Hj0)) as [Hlive_k _].
      assert (Hdrive_ctl_k : ctl (drive (iter step k s)) = ph)
        by (apply (Hdrive_ctl _ _ Hctl_k Hproto_k)).
      assert (Hdone_k : done (drive (iter step k s)) = false)
        by (apply (Hdone_false _ k Hctl_k Hproto_k Hlive_k);
            apply Hwin; lia).
      assert (Hstep_eq : step (iter step k s) = drive (iter step k s))
        by (apply (Hstep_false _ Hdrive_ctl_k Hdone_k)).
      rewrite (iter_step T step k s).
      rewrite Hstep_eq.
      split; [exact Hdrive_ctl_k|].
      apply (Hdrive_proto _ k Hctl_k Hproto_k Hlive_k).
Qed.

(**
  Bounded first witness — the ONE first-witness search for the [Arch]
  layer. [first_true_or_all_false] scans [0 .. bound] with no
  monotonicity assumption: either [P] is [false] everywhere up to [bound],
  or there is a least [m <= bound] with [P m = true] and [P j = false] for
  every [j < m]. [bounded_first_witness] is the corollary the progress
  lemmas use: a single [P bound = true] (no monotonicity, no [P 0 = false]
  needed) yields that least witness. This replaces the former
  [InfraGet.first_true] (monotone + [P 0] hypothesis) and
  [InfraStayProg.first_true_or_all_false] / [first_true_dec] (the latter
  also took a redundant [P 0 = false] premise).

  Instances (all former [first_true] / [first_true_dec] call sites, now
  calling [bounded_first_witness] with only the bound-witness hypothesis):
  [InfraGet.get_progress] (twice, [pg_is_loaded] on [get_traj]),
  [InfraStayProg.prepare_progress] ([Loader.out] window, and the [Rhs]
  window via the former [first_true_dec]), [apply_to_free1] ([done] on
  [iter] trajectories),
  [InfraProgress.free1_progress] / [free2_progress] ([pf_is_pending2] /
  [pf_is_freed] on [free_traj]), and [CUReduce.reduce_progress_stay].
*)
Lemma first_true_or_all_false (P : nat -> bool) (bound : nat) :
  (forall j, j <= bound -> P j = false)
  \/ exists m, m <= bound /\ P m = true /\ (forall j, j < m -> P j = false).
Proof.
  induction bound as [| b IH].
  - destruct (P 0) eqn:H0.
    + right. exists 0. split; [lia|]. split; [exact H0|]. intros j Hj. lia.
    + left. intros j Hj. assert (j = 0) by lia. subst j. exact H0.
  - destruct IH as [Hall | [m [Hm [Hpm Hmin]]]].
    + destruct (P (S b)) eqn:Hsb.
      * right. exists (S b). split; [lia|]. split; [exact Hsb|].
        intros j Hj. assert (j <= b) by lia. apply Hall. assumption.
      * left. intros j Hj. destruct (Nat.eq_dec j (S b)) as [->|Hne].
        -- exact Hsb.
        -- assert (j <= b) by lia. apply Hall. assumption.
    + right. exists m. split; [lia|]. split; [exact Hpm|exact Hmin].
Qed.

Lemma bounded_first_witness (P : nat -> bool) (bound : nat) :
  P bound = true ->
  exists m, m <= bound /\ P m = true /\ (forall j, j < m -> P j = false).
Proof.
  intros HB.
  destruct (first_true_or_all_false P bound) as [Hall | Hex].
  - exfalso. specialize (Hall bound (le_n bound)). rewrite HB in Hall. discriminate Hall.
  - exact Hex.
Qed.

(**
  Trajectory monotonicity schemes — the ONE pair-trajectory lifting for
  the joint protocol trajectories ([get_traj] / [alloc_traj] /
  [free_traj] / [save_traj], all of the form
  [traj q0 live0 (S n) = let (q, l) := traj q0 live0 n in
   let (q', resp) := pstep q l in (q', rstep l resp)]). The one-step fact
  is a hypothesis; the scheme only does the trajectory unfolding.

  - [traj_fst_mono]: a predicate on the protocol state preserved by one
    [pstep] is preserved from step [n] to step [S n]. Instances:
    [InfraBridge.free_traj_pending2_mono], [free_traj_freed_mono] and
    [pf_is_pending2_mono_traj] (the three [free_traj] first-component
    monotonicity lemmas, whose former proofs re-did the [traj] destruct).
  - [traj_snd_mono]: a [nat] value of the live part that never increases
    under [rstep] is bounded by its entry value at every step [n].
    Instances: [InfraFree.free_traj_cb_decreasing],
    [InfraAlloc.alloc_traj_cb_decreasing] and
    [CUAlloc.pf_cycle_bound_alloc_traj_mono] (all [cycle_bound] values).
  - [leb_mono]: the threshold corollary of numeric monotonicity, used by
    the [InfraAlloc] threshold lemmas [pa_is_waiting2_mono] /
    [pa_is_ready_mono] over [pa_progress_mono]. The match-based
    one-step monos ([pg_is_loaded_mono], [pa_is_allocdone_mono],
    [pf_is_pending2_mono] / [pf_is_freed_mono], which have no numeric
    progress lemma) are not instances and keep their case analyses.
*)
Lemma traj_fst_mono {Q L R : Type}
  (traj : Q -> L -> nat -> Q * L)
  (pstep : Q -> L -> Q * R)
  (rstep : L -> R -> L)
  (Pred : Q -> Prop)
  (q0 : Q) (live0 : L) (n : nat) :
  (forall n', traj q0 live0 (S n') =
     let (q, l) := traj q0 live0 n' in
     let (q', resp) := pstep q l in
     (q', rstep l resp)) ->
  (forall q l, Pred q -> Pred (fst (pstep q l))) ->
  Pred (fst (traj q0 live0 n)) ->
  Pred (fst (traj q0 live0 (S n))).
Proof.
  intros HtrajS Hstep Hn.
  rewrite (HtrajS n).
  destruct (traj q0 live0 n) as [q l] eqn:E.
  cbn.
  assert (Hstep' : Pred (fst (pstep q l))).
  { apply (Hstep q l). cbn in Hn. exact Hn. }
  destruct (pstep q l) as [q' resp] eqn:Hp.
  cbn in Hstep'.
  cbn.
  exact Hstep'.
Qed.

Lemma traj_snd_mono {Q L R : Type}
  (traj : Q -> L -> nat -> Q * L)
  (pstep : Q -> L -> Q * R)
  (rstep : L -> R -> L)
  (val : L -> nat)
  (q0 : Q) (live0 : L) :
  traj q0 live0 0 = (q0, live0) ->
  (forall n', traj q0 live0 (S n') =
     let (q, l) := traj q0 live0 n' in
     let (q', resp) := pstep q l in
     (q', rstep l resp)) ->
  (forall l resp, val (rstep l resp) <= val l) ->
  forall n, val (snd (traj q0 live0 n)) <= val live0.
Proof.
  intros H0 HtrajS Hstep n.
  induction n as [| n IH].
  - rewrite H0. cbn. apply Nat.le_refl.
  - rewrite (HtrajS n).
    destruct (traj q0 live0 n) as [q l] eqn:E.
    cbn.
    apply Nat.le_trans with (val l).
    + destruct (pstep q l) as [q' resp] eqn:Hp.
      cbn. apply Hstep.
    + cbn in IH. exact IH.
Qed.

Lemma leb_mono (t a b : nat) : a <= b -> (t <=? a) = true -> (t <=? b) = true.
Proof.
  intros Hab H.
  apply Nat.leb_le.
  apply Nat.le_trans with a.
  - apply Nat.leb_le. exact H.
  - exact Hab.
Qed.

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
Lemma list_elemb_pair (l : list (nat * nat * nat)) (s k r : nat) :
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
Lemma list_remove_In (P : nat * nat * nat -> bool) (l : list (nat * nat * nat)) (x : nat * nat * nat) :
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

(* [list_remove_self_later]: if [x] (with [P x = true]) is the **unique**
   [P]-match of [l] and yet [x] survives [list_remove P l], then [l] has the
   shape [l1 ++ (x :: l2)] with [x] occurring again in [l2]: the first
   [P]-match (which is [x] itself, by uniqueness) was dropped, and a later
   copy of [x] remained. *)
Lemma list_remove_self_later (P : nat * nat * nat -> bool) (l : list (nat * nat * nat)) (x : nat * nat * nat) :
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

(* [NoDup_app_disjoint]: a consequence of [NoDup (l1 ++ l2)]: no element of
   [l1] occurs in [l2] (otherwise it would appear at least twice in the
   concatenation). *)
Lemma NoDup_app_disjoint (l1 l2 : list nat) :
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

(**************************************************************************)
(** ** Prefix-sum and list-sum facts *)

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

(* [Forall_map_pos]: if every [f x] is positive, then every element of
   [map f l] is positive. *)
Lemma Forall_map_pos {A} (f : A -> nat) (l : list A) (Hf : forall x, f x > 0) :
  Forall (fun x => x > 0) (map f l).
Proof.
  induction l as [|x l IHL]; simpl.
  - constructor.
  - constructor. apply Hf. apply IHL.
Qed.

(* [list_sum_firstn_le]: the sum of a prefix is at most the sum of the whole
   list. *)
Lemma list_sum_firstn_le (l : list nat) (i : nat) :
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
Lemma transfer_start_sum (l : list nat) (i : nat) :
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

(* [transfer_start_le_sum]: the prefix sum is at most the total sum. *)
Lemma transfer_start_le_sum (l : list nat) (i : nat) :
  transfer_start l i <= list_sum l.
Proof.
  rewrite transfer_start_sum.
  apply list_sum_firstn_le.
Qed.

(* [transfer_start_const]: past the end of the list, the prefix sum is the
   total. *)
Lemma transfer_start_const (l : list nat) (i : nat) :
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
Lemma transfer_start_step (l : list nat) (i : nat) :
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
Lemma nth_pos (l : list nat) (i : nat) (Hpos : Forall (fun x => x > 0) l) (Hil : i < length l) :
  nth i l 0 > 0.
Proof.
  rewrite (@Forall_nth nat (fun x => x > 0) l) in Hpos.
  apply Hpos.
  assumption.
Qed.

(* [transfer_start_strict]: within the list, the prefix sum is strictly
   increasing when all elements are positive. *)
Lemma transfer_start_strict (l : list nat) (i i' : nat)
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

(* [list_sum_map_app]: the sum of [map f] over a concatenation splits over the
   concatenation. *)
Lemma list_sum_map_app {A} (f : A -> nat) (l1 l2 : list A) :
  list_sum (map f (l1 ++ l2)) = list_sum (map f l1) + list_sum (map f l2).
Proof.
  rewrite map_app, list_sum_app.
  reflexivity.
Qed.

(**************************************************************************)
(** ** Reachable-state bound *)

(* [reachable_le]: the generic reachable-state cap. Given an abstract
   [state] with [init], [step] (over [step_inp] inputs) and [bound] (over
   [bound_inp] inputs), a [reachable] predicate with its induction
   principle [reachable_ind], and the two [cycle_bound] laws — the cap at
   [init] ([bound_init]) and monotonicity under one step
   ([bound_step_mono]) — every reachable state is capped at [cap] for all
   bound inputs. A plain lemma over [step] alone cannot do this: the
   induction must run over the specific [reachable] derivation, so the
   induction principle is taken as a hypothesis. Callers package their
   two-input [step]/[bound] as products (or, for an input-free bound,
   ignore the bound input) and supply [reachable_ind] by induction on
   their own [reachable] inductive. *)
Lemma reachable_le {state : Type} {init : state} {step_inp bound_inp : Type}
    {step : state -> step_inp -> state} {bound : state -> bound_inp -> nat}
    {cap : nat} {reachable : state -> Prop}
    (reachable_ind : forall P : state -> Prop, P init ->
       (forall s a, reachable s -> P s -> P (step s a)) ->
       forall s, reachable s -> P s)
    (bound_init : forall b, bound init b <= cap)
    (bound_step_mono : forall s a b, bound (step s a) b <= bound s b)
    : forall s, reachable s -> forall b, bound s b <= cap.
Proof.
  intros s Hr.
  refine (reachable_ind (fun s => forall b, bound s b <= cap) _ _ s Hr).
  - intros b. apply bound_init.
  - intros s' a _ IH b. eapply Nat.le_trans; [apply (bound_step_mono s' a b) | apply IH].
Qed.

(**************************************************************************)
(** ** Distribution over windows (forall / exists) *)

(** [forall_conj]: a pointwise conjunction under a single unguarded
    universal quantifier distributes over the conjunction. *)
Lemma forall_conj {A : Type} (P Q : A -> Prop) :
  (forall x, P x /\ Q x) <-> (forall x, P x) /\ (forall x, Q x).
Proof.
  split.
  - intros H. split; intros x; [exact (proj1 (H x)) | exact (proj2 (H x))].
  - intros [H1 H2] x. split; [exact (H1 x) | exact (H2 x)].
Qed.

(** [forall_window_conj]: a pointwise conjunction under a single
    window-guarded universal quantifier distributes over the conjunction.
    The guard [W] is the window (e.g. a successor step, or [k <= n]). *)
Lemma forall_window_conj {A : Type} (P Q : A -> Prop) (W : A -> Prop) :
  (forall x, W x -> P x /\ Q x) <-> (forall x, W x -> P x) /\ (forall x, W x -> Q x).
Proof.
  split.
  - intros H. split; intros x hx; [exact (proj1 (H x hx)) | exact (proj2 (H x hx))].
  - intros [H1 H2] x hx. split; [exact (H1 x hx) | exact (H2 x hx)].
Qed.

(** [forall_forall_window_conj]: a pointwise conjunction under a
    window-guarded outer universal quantifier and an inner universal
    quantifier distributes over the conjunction. *)
Lemma forall_forall_window_conj {A B : Type} (P Q : A -> B -> Prop) (W : A -> Prop) :
  (forall x, W x -> forall y, P x y /\ Q x y) <-> (forall x, W x -> forall y, P x y) /\ (forall x, W x -> forall y, Q x y).
Proof.
  split.
  - intros H. split; intros x hx y; [exact (proj1 (H x hx y)) | exact (proj2 (H x hx y))].
  - intros [H1 H2] x hx y. split; [exact (H1 x hx y) | exact (H2 x hx y)].
Qed.

(** [exists_window_disj]: a pointwise disjunction under a single
    window-guarded existential quantifier distributes over the disjunction.
    The guard [W] is the window (e.g. a successor step, or [k <= j]). *)
Lemma exists_window_disj {A : Type} (P Q : A -> Prop) (W : A -> Prop) :
  (exists x, W x /\ (P x \/ Q x)) <-> (exists x, W x /\ P x) \/ (exists x, W x /\ Q x).
Proof.
  split.
  - intros [x [hx Hdisj]]. destruct Hdisj as [Hp|Hq].
    + left. exists x. split; [exact hx | exact Hp].
    + right. exists x. split; [exact hx | exact Hq].
  - intros [[x [hx Hp]] | [x [hx Hq]]].
    + exists x. split; [exact hx | left; exact Hp].
    + exists x. split; [exact hx | right; exact Hq].
Qed.

(** [exists_exists_window_disj]: a pointwise disjunction under a
    window-guarded outer existential quantifier and an inner existential
    quantifier distributes over the disjunction. *)
Lemma exists_exists_window_disj {A B : Type} (P Q : A -> B -> Prop) (W : A -> Prop) :
  (exists x, W x /\ exists y, P x y \/ Q x y) <-> (exists x, W x /\ exists y, P x y) \/ (exists x, W x /\ exists y, Q x y).
Proof.
  split.
  - intros [x [hx [y Hdisj]]]. destruct Hdisj as [Hp|Hq].
    + left. exists x. split; [exact hx | exists y; exact Hp].
    + right. exists x. split; [exact hx | exists y; exact Hq].
  - intros [[x [hx [y Hp]]] | [x [hx [y Hq]]]].
    + exists x. split; [exact hx | exists y; left; exact Hp].
    + exists x. split; [exact hx | exists y; right; exact Hq].
Qed.
