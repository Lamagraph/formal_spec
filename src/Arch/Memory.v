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
 * agent-encoding field layout (S2) builds on: the IN region is viewed as a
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

    **Parameters** ([EncParams]). The encoding is parametrized by four bit
    widths:
    * [ep_k] — the **payload** width [k] (bits);
    * [ep_n] — the **agent-type** width [n] (bits);
    * [ep_p] — the **port-number** width [p] (bits);
    * [ep_l] — the **virtual-address** width [l] (bits).
    The port-field width [b] is **derived** from these as [b = 1 + n + l + p]
    (see [ep_b]) — one flag bit plus the three numeric fields.

    **Port fields** ([port_field], [pack_pf], [unpack_pf]). The four fields
    tile the [b] bits exactly ([pf_offsets_sane]). [pack_pf] places each
    field in its bit range and [unpack_pf] extracts them; under [valid_pf]
    (each field fits its range) they are mutual inverses ([unpack_pack_pf] /
    [pack_unpack_pf]).

    **Agent size** ([agent_bits], [agent_words]). An arity-[r] agent is
    [agent_bits r = k + (r+1) * b] bits. It is stored **word-aligned** in
    the IN region, occupying [agent_words r = ceil(agent_bits r / W)] whole
    [W]-bit words (up to [W-1] bits wasted — Design Note 1). The
    word-aligned readers [agent_payload] / [agent_pf] recover the payload
    and the [j]-th port field of the agent at word [a] (whose first stream
    bit is [a * W]). *)

(** [EncParams] carries the four bit-width parameters of the agent encoding:
    [ep_k] (payload width [k]), [ep_n] (type width [n]), [ep_p] (port-number
    width [p]), [ep_l] (virtual-address width [l]). The port-field width [b]
    is derived from these (see [ep_b]). *)
Record EncParams := mkEncParams {
  ep_k : nat;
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

(** [valid_payload P pl] holds when the [k]-bit payload [pl] fits its width:
    [pl < 2^k]. *)
Definition valid_payload (P : EncParams) (pl : nat) : Prop := pl < 2 ^ ep_k P.

(** [agent_bits P r] is the number of bits an arity-[r] agent occupies: a
    [k]-bit payload followed by [r+1] port fields of [b] bits each, i.e.
    [k + (r+1) * b]. *)
Definition agent_bits (P : EncParams) (r : nat) : nat := ep_k P + (r + 1) * ep_b P.

(** [agent_words P W r] is the number of **whole [W]-bit words** an
    arity-[r] agent occupies: [ceil(agent_bits r / W)] =
    [(agent_bits r + W - 1) / W]. The agent is **word-aligned** (it starts
    at a word boundary), so up to [W-1] bits are wasted (Design Note 1). *)
Definition agent_words (P : EncParams) (W : nat) (r : nat) : nat :=
  (agent_bits P r + W - 1) / W.

(** [agent_payload m W P a] reads the [k]-bit payload of the agent at word
    [a] (whose first stream bit is [a * W]): [bits_get m W (a * W) k]. *)
Definition agent_payload (m : mem nat) (W : nat) (P : EncParams) (a : nat) : nat :=
  bits_get m W (a * W) (ep_k P).

(** [agent_pf m W P a j] reads the [j]-th port field of the agent at word
    [a]: the [b]-bit run starting at stream bit [a * W + k + j * b], decoded
    by [unpack_pf]. *)
Definition agent_pf (m : mem nat) (W : nat) (P : EncParams) (a : nat) (j : nat) : port_field P :=
  unpack_pf P (bits_get m W (a * W + ep_k P + j * ep_b P) (ep_b P)).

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

(* [mod_lt]: the remainder of [a mod b] is bounded by [b]. *)
Local Lemma mod_lt (a b : nat) : 0 < b -> a mod b < b.
Proof.
  intro Hb.
  assert (H : 0 <= a mod b < b) by (apply Nat.mod_bound_pos; [apply Nat.le_0_l | assumption]).
  exact (proj2 H).
Qed.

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

(* [pow2_pos]: [2^n] is strictly positive for every [n]. Needed to discharge
    the [c <> 0] side-conditions of [Nat.mod_add] / [Nat.div_add] when the
    modulus / divisor is a power of two. *)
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

(* [agent_bits_pos]: an arity-[r] agent occupies at least one bit
    ([1 <= agent_bits r]) — the [r+1] port fields alone contribute
    [(r+1) * b >= b >= 1] bits. Used to show the word count is positive. *)
Local Lemma agent_bits_pos (P : EncParams) (r : nat) : 1 <= agent_bits P r.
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
    width [W], [agent_bits P r <= agent_words P W r * W]. The ceiling
    division rounds [agent_bits r / W] up, so the allocated words span at
    least the agent's bits. *)
Lemma agent_words_ge (P : EncParams) (W : nat) (r : nat) :
  0 < W -> agent_bits P r <= agent_words P W r * W.
Proof.
  intro HW.
  unfold agent_words.
  set (N := agent_bits P r).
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
    [agent_words P W r * W < agent_bits P r + W]. The ceiling division
    overshoots by less than one word. *)
Lemma agent_words_lt (P : EncParams) (W : nat) (r : nat) :
  0 < W -> agent_words P W r * W < agent_bits P r + W.
Proof.
  intro HW.
  unfold agent_words.
  set (N := agent_bits P r).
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
    agent_words P W r > 0]. An agent occupies at least one bit, so it needs
    at least one word. *)
Lemma agent_words_pos (P : EncParams) (W : nat) (r : nat) :
  W > 0 -> agent_words P W r > 0.
Proof.
  intro HW.
  unfold agent_words.
  set (N := agent_bits P r).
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
    allocated agents, as (start_word, arity) pairs), [in_free] (the free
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
    * [in_alloc] — the allocated agents, as (start_word, arity) pairs;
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
  in_alloc : list (nat * nat);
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
