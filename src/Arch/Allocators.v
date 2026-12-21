(** * Verified memory allocators

    This file defines a common functional allocator interface and two
    implementations: First-Fit for variable-sized blocks and Pool for
    fixed-sized blocks. A client can be instantiated with either module.

    Addresses and sizes are natural numbers measured in memory words.
    Allocators manage metadata only; they do not read, write, initialize,
    or erase the contents of the underlying memory.

    Operations return a new state on success and [None] on failure.
    The input state is immutable. A caller can keep it unchanged after
    a failed operation. The interface requires initialization and both
    successful state transitions to preserve an implementation-specific
    invariant. The implementation modules also provide more detailed
    conservation and failure properties.
*)


From Stdlib Require Import Arith.Arith Bool.Bool Lists.List micromega.Lia Sorting.Permutation.
Import ListNotations.
Open Scope nat_scope.

(** * Shared list operations

    [extract_first p xs] searches [xs] from left to right. On success
    it returns the first matching element and the list with that
    occurrence removed, keeping all other elements in their original
    order. It returns [None] if no element satisfies [p].

    This helper is used to find a suitable free block or a previously
    allocated block. In the worst case it traverses the entire list. *)
Fixpoint extract_first {A : Type} (p : A -> bool) (xs : list A)
  : option (A * list A) :=
  match xs with
  | [] => None
  | x :: tail =>
      if p x then Some (x, tail)
      else match extract_first p tail with
           | Some (y, rest) => Some (y, x :: rest)
           | None => None
           end
  end.

(** Successful extraction finds an element satisfying [p] and conserves
    all list elements, including their multiplicities. This permutation
    property is used in the allocator preservation proofs. *)
Lemma extract_first_ok {A : Type} (p : A -> bool) xs x rest :
  extract_first p xs = Some (x, rest) ->
  p x = true /\ Permutation (x :: rest) xs.
Proof.
  revert x rest.
  induction xs as [|h tail IH]; intros x rest H; simpl in H.
  - discriminate.
  - destruct (p h) eqn:E.
    + injection H as H1 H2. subst x. subst rest.
      split; [exact E | apply Permutation_refl].
    + destruct (extract_first p tail) as [[y ys]|] eqn:F;
        try discriminate.
      injection H as H1 H2. subst x. subst rest.
      assert (Hrec : p y = true /\ Permutation (y :: ys) tail).
      { apply IH. first [reflexivity | exact F]. }
      destruct Hrec as [Hy Hp].
      split; [exact Hy|].
      eapply Permutation_trans.
      * apply perm_swap.
      * apply perm_skip. exact Hp.
Qed.

(** Search failure is equivalent to every element failing the predicate.
    This supplies the completeness result needed for out-of-memory and
    invalid-deallocation properties. *)
Lemma extract_first_none {A : Type} (p : A -> bool) xs :
  extract_first p xs = None <-> Forall (fun x => p x = false) xs.
Proof.
  induction xs as [|h tail IH]; simpl.
  - split; intro H; [constructor | reflexivity].
  - destruct (p h) eqn:E.
    + split.
      * discriminate.
      * intro H. inversion H as [|x l Hx Hl].
        rewrite E in Hx. discriminate.
    + destruct (extract_first p tail) as [[y ys]|] eqn:F.
      * split.
        -- discriminate.
        -- intro H. inversion H as [|x l Hx Hl].
           apply (proj2 IH) in Hl.
           first [discriminate | rewrite F in Hl; discriminate].
      * split.
        -- intro H. constructor.
           ++ exact E.
           ++ apply (proj1 IH). first [reflexivity | exact F].
        -- intro H. reflexivity.
Qed.

(** Move one group of list elements past another without changing the
    multiset of elements. Both allocators use this when moving blocks
    between free and occupied lists. *)
Lemma move_prefix {A : Type} (x y z : list A) :
  Permutation ((x ++ y) ++ z) (y ++ (x ++ z)).
Proof.
  rewrite (app_assoc y x z).
  apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

(** * Common allocator interface

    Implementations choose their own state representation and invariant.
    The interface does not prescribe a search policy or metadata layout.
    Its proof obligations are stated as axioms in the module signature;
    the concrete implementations below supply lemmas with proofs. *)
Module Type ALLOCATOR.
  (** Internal metadata type of a particular allocator. *)
  Parameter State : Type.
  (** [init base capacity] constructs the initial state for a region
      starting at [base] and spanning [capacity] words. Implementations
      may impose their own allocation granularity. *)
  Parameter init : nat -> nat -> State.
  (** [allocate s n] requests [n] words. [Some (a,t)] returns the
      starting word address [a] and the updated state [t].
      [None] indicates an unsuccessful or unsupported request. *)
  Parameter allocate : State -> nat -> option (nat * State).
  (** [deallocate s a] releases the allocation whose starting address
      is [a]. It returns the updated state on success and [None] if the
      operation is rejected. The caller need not supply the block size. *)
  Parameter deallocate : State -> nat -> option State.
  (** Representation invariant. Its precise meaning is defined by each
      allocator; the signature alone does not impose a common model of
      occupancy, bounds, or allocation completeness. *)
  Parameter valid : State -> Prop.

  (** Every initialized state satisfies the implementation invariant. *)
  Axiom init_valid : forall base capacity, valid (init base capacity).
  (** A successful allocation preserves the invariant of a valid state. *)
  Axiom allocate_pres_valid : forall s n a t,
    valid s -> allocate s n = Some (a,t) -> valid t.
  (** A successful deallocation preserves the invariant of a valid state. *)
  Axiom deallocate_pres_valid : forall s a t,
    valid s -> deallocate s a = Some t -> valid t.
End ALLOCATOR.

(** * Word ranges and address accounting

    A block [(a,n)] represents the half-open interval of word addresses
    from [a] (inclusive) to [a+n] (exclusive). *)
Definition Block := (nat * nat)%type.
(** Enumerate the addresses represented by a block. A zero-length
    block contributes an empty list. *)
Definition block_addresses (b : Block) : list nat := seq (fst b) (snd b).
(** Flatten a list of blocks into its word addresses. Repeated addresses
    are retained so that overlaps can be detected with [NoDup]. *)
Fixpoint addresses (bs : list Block) : list nat :=
  match bs with
  | [] => []
  | b :: rest => block_addresses b ++ addresses rest
  end.

(** Reordering blocks preserves the multiset of represented words. *)
Lemma addresses_perm xs ys :
  Permutation xs ys -> Permutation (addresses xs) (addresses ys).
Proof.
  intro H. induction H as [|x l l' H IH|x y l|l l' l'' H1 IH1 H2 IH2].
  - constructor.
  - simpl. apply Permutation_app_head. exact IH.
  - simpl. repeat rewrite app_assoc.
    apply Permutation_app_tail. apply Permutation_app_comm.
  - eapply Permutation_trans; eassumption.
Qed.

(** Split a contiguous range after its first [n] words. The premise
    [n <= len] ensures that the prefix fits inside the original range. *)
Lemma seq_split a n len : n <= len ->
  seq a len = seq a n ++ seq (a + n) (len - n).
Proof.
  intro H. rewrite <- seq_app. f_equal. lia.
Qed.

(** * First-Fit allocator

    The allocator maintains lists of free and occupied variable-sized
    blocks. Each allocation scans the current free-list order and
    chooses the first block large enough for the request. A larger
    block is split, and its unused suffix is prepended to the remaining
    free list. The free list need not be sorted by address.

    Deallocation returns a block to the free list without merging
    adjacent ranges (coalescing). Consequently, fragmentation may
    prevent an allocation even when the total free capacity is sufficient.
    Allocation and deallocation use linear list searches. *)
Module FirstFit <: ALLOCATOR.
  (** Free and occupied ranges. The occupied list retains the actual
      allocated length so that deallocation only needs a starting
      address. *)
  Record AllocState : Type := mkState {
    (** Available ranges, in allocation search order. *)
    free_blocks : list Block;
    (** Currently allocated ranges. *)
    used_blocks : list Block
  }.
  (** Concrete representation of the abstract interface state. *)
  Definition State : Type := AllocState.

  (** Start with a single free range spanning the region and no used
      blocks. A region of zero capacity has no free blocks. *)
  Definition init (base capacity : nat) : State :=
    mkState (if capacity =? 0 then [] else [(base, capacity)]) [].

  (** Given a selected block of length [len] and a fitting request [n],
      retain the unused suffix [(a+n,len-n)] if it is nonempty.
      Exact fits remove the selected block without creating a zero-sized
      remainder. The caller ensures [n <= len]. *)
  Definition remainder (a len n : nat) (rest : list Block) : list Block :=
    if n =? len then rest else (a+n, len-n) :: rest.

  (** Reject zero-sized requests. Search for the first free block with
      at least [n] words, reserve its prefix, record [(a,n)] in the used
      list, and return [a] with the new state. Fail when no block fits. *)
  Definition allocate (s : State) (n : nat) : option (nat * State) :=
    if n =? 0 then None else
    match extract_first (fun b : Block => n <=? snd b) (free_blocks s) with
    | Some ((a,len), rest) =>
        Some (a, mkState (remainder a len n rest) ((a,n) :: used_blocks s))
    | None => None
    end.

  (** Find a used block by its starting address and move it to the
      front of the free list. Unknown addresses, including an already
      freed allocation in a reachable state, are rejected. No coalescing
      or memory-content changes are performed. *)
  Definition deallocate (s : State) (a : nat) : option State :=
    match extract_first (fun b : Block => fst b =? a) (used_blocks s) with
    | Some (b,rest) => Some (mkState (b :: free_blocks s) rest)
    | None => None
    end.

  (** ** First-Fit invariants and proofs

      The footprint enumerates the words represented by both lists.
      Its order depends on the internal list order. *)
  Definition footprint (s : State) : list nat :=
    addresses (free_blocks s) ++ addresses (used_blocks s).
  (** The footprint must contain no repeated word address. This
      excludes overlapping nonempty ranges across and within both lists.
      Validity alone does not assert region bounds, positive block sizes,
      or complete coverage. For states reached from [init], the separate
      footprint conservation lemmas establish coverage and bounds. *)
  Definition valid (s : State) : Prop := NoDup (footprint s).

  (** The remainder represents exactly the suffix addresses after the
      requested prefix, for the fitting requests used by [allocate]. *)
  Lemma remainder_addresses a len n rest :
    addresses (remainder a len n rest) =
    seq (a+n) (len-n) ++ addresses rest.
  Proof.
    unfold remainder. destruct (n =? len) eqn:E.
    - apply Nat.eqb_eq in E. subst len. rewrite Nat.sub_diag. reflexivity.
    - reflexivity.
  Qed.

  (** Initialization represents precisely the requested address range. *)
  Lemma init_footprint base capacity :
    footprint (init base capacity) = seq base capacity.
  Proof.
    unfold init. destruct (capacity =? 0) eqn:E.
    - apply Nat.eqb_eq in E. subst capacity. reflexivity.
    - unfold footprint; simpl. repeat rewrite app_nil_r. reflexivity.
  Qed.

  (** The initial address sequence has no duplicates. *)
  Lemma init_valid base capacity : valid (init base capacity).
  Proof. unfold valid. rewrite init_footprint. apply seq_NoDup. Qed.

  (** A successful allocation conserves every represented word, with
      multiplicity. Extracting a block and splitting it into its used
      prefix and free suffix changes only the order of these words. *)
  Lemma allocate_footprint s n a t :
    allocate s n = Some (a,t) -> Permutation (footprint s) (footprint t).
  Proof.
    destruct s as [fs us]. unfold allocate; simpl.
    destruct (n =? 0) eqn:Z; try discriminate.
    destruct (extract_first (fun b : Block => n <=? snd b) fs)
      as [[[b len] rest]|] eqn:E; try discriminate.
    intro H. injection H as H1 H2. subst a. subst t.
    destruct (@extract_first_ok Block (fun b : Block => n <=? snd b)
                fs (b,len) rest E) as [Hfit Hp].
    simpl in Hfit. apply Nat.leb_le in Hfit.
    change (Permutation (addresses fs ++ addresses us)
      (addresses (remainder b len n rest) ++ (seq b n ++ addresses us))).
    rewrite remainder_addresses.
    pose proof (addresses_perm _ _ (Permutation_sym Hp)) as Hwords.
    change (Permutation (addresses fs) (seq b len ++ addresses rest)) in Hwords.
    eapply Permutation_trans.
    - apply Permutation_app_tail. exact Hwords.
    - rewrite (seq_split b n len Hfit).
      rewrite <- (app_assoc (seq b n) (seq (b+n) (len-n)) (addresses rest)).
      apply move_prefix.
  Qed.

  (** A successful release moves a range from used to free while
      preserving the multiset of all represented word addresses. *)
  Lemma deallocate_footprint s a t :
    deallocate s a = Some t -> Permutation (footprint s) (footprint t).
  Proof.
    destruct s as [fs us]. unfold deallocate; simpl.
    destruct (extract_first (fun b : Block => fst b =? a) us)
      as [[b rest]|] eqn:E; try discriminate.
    intro H. injection H as Ht. subst t.
    destruct (@extract_first_ok Block (fun b : Block => fst b =? a)
                us b rest E) as [_ Hp].
    pose proof (addresses_perm _ _ (Permutation_sym Hp)) as Hwords.
    change (Permutation (addresses us) (block_addresses b ++ addresses rest)) in Hwords.
    change (Permutation (addresses fs ++ addresses us)
      ((block_addresses b ++ addresses fs) ++ addresses rest)).
    eapply Permutation_trans.
    - apply Permutation_app_head. exact Hwords.
    - apply Permutation_sym. apply move_prefix.
  Qed.

  (** Since permutations preserve [NoDup], successful allocation
      cannot introduce overlapping ranges from a valid state. *)
  Lemma allocate_pres_valid s n a t :
    valid s -> allocate s n = Some (a,t) -> valid t.
  Proof.
    unfold valid. intros Hvalid Halloc.
    eapply Permutation_NoDup; [eapply allocate_footprint; exact Halloc | exact Hvalid].
  Qed.

  (** The same conservation argument preserves [NoDup] on release. *)
  Lemma deallocate_pres_valid s a t :
    valid s -> deallocate s a = Some t -> valid t.
  Proof.
    unfold valid. intros Hvalid Hfree.
    eapply Permutation_NoDup; [eapply deallocate_footprint; exact Hfree | exact Hvalid].
  Qed.

  (** A successful allocation records a used range of exactly the
      requested length at the returned address. *)
  Lemma allocate_records s n a t :
    allocate s n = Some (a,t) -> In (a,n) (used_blocks t).
  Proof.
    unfold allocate. destruct (n =? 0); try discriminate.
    destruct (extract_first (fun b : Block => n <=? snd b) (free_blocks s))
      as [[[b len] rest]|]; try discriminate.
    intro H. injection H as H1 H2. subst a. subst t.
    simpl. left. reflexivity.
  Qed.

  (** For positive requests, [None] is equivalent to every listed free
      block being too small. This characterizes exhaustion relative to
      the free-list representation; adjacent unmerged blocks may still
      contain enough contiguous free words. *)
  Lemma oom_iff s n : 0 < n ->
    (allocate s n = None <->
      Forall (fun b : Block => snd b < n) (free_blocks s)).
  Proof.
    intro Hn. unfold allocate.
    assert (E : (n =? 0) = false) by (apply Nat.eqb_neq; lia).
    rewrite E.
    set (p := fun b : Block => n <=? snd b).
    assert (Hnone :
      (match extract_first p (free_blocks s) with
       | Some ((a,len),rest) =>
           Some (a, mkState (remainder a len n rest) ((a,n) :: used_blocks s))
       | None => None end) = None <->
      extract_first p (free_blocks s) = None).
    { destruct (extract_first p (free_blocks s)) as [[[b len] rest]|];
        split; intro H; try discriminate; reflexivity. }
    rewrite Hnone, extract_first_none.
    split; intro H; apply Forall_forall; intros b Hb;
      rewrite Forall_forall in H; specialize (H b Hb); unfold p in *.
    - apply Nat.leb_gt in H. exact H.
    - apply Nat.leb_gt. exact H.
  Qed.

  (** A starting address absent from the used list cannot be released. *)
  Lemma deallocate_unknown s a :
    (forall b, In b (used_blocks s) -> fst b <> a) ->
    deallocate s a = None.
  Proof.
    intro H. unfold deallocate.
    assert (E : extract_first (fun b : Block => fst b =? a) (used_blocks s) = None).
    { apply (proj2 (extract_first_none _ _)). apply Forall_forall.
      intros b Hb. apply Nat.eqb_neq. apply H. exact Hb. }
    rewrite E. reflexivity.
  Qed.
End FirstFit.

(** * Configurable Pool allocator

    A pool partitions the managed region into equally sized slots.
    The configuration is fixed for each module instance. Using a
    successor to encode the block size guarantees a positive divisor. *)
Module Type POOL_CONFIG.
  (** The configured block size minus one. For example, [3] specifies
      a block size of four words. *)
  Parameter extra_words : nat.
End POOL_CONFIG.

(** Instantiate the pool with a configuration satisfying [POOL_CONFIG].
    Allocation removes a free slot in constant list-operation count.
    Deallocation searches the used list by address and is linear in
    the number of used slots. Small requests occupy an entire slot,
    so internal fragmentation is possible. *)
Module MakePool (C : POOL_CONFIG) <: ALLOCATOR.
  (** Number of words in each slot; always at least one. *)
  Definition block_size : nat := S C.extra_words.

  (** Slot indices are relative to the beginning of the managed region.
      The two lists track availability without storing each word. *)
  Record AllocState : Type := mkState {
    (** Word address of the first slot. *)
    base_address : nat;
    (** Available slot indices, used as a LIFO free list. *)
    free_slots : list nat;
    (** Indices of reserved slots. *)
    used_slots : list nat
  }.
  (** Concrete representation of the abstract state. *)
  Definition State : Type := AllocState.

  (** Create [capacity / block_size] complete slots, numbered from zero.
      Any trailing words insufficient for a full slot are left unmanaged.
      Initially all complete slots are free. *)
  Definition init (base capacity : nat) : State :=
    mkState base (seq 0 (capacity / block_size)) [].

  (** Translate a slot index into its starting word address using the
      pool base and the fixed slot size. Distinct indices correspond
      to disjoint slots because [block_size] is positive. *)
  Definition slot_address (s : State) (i : nat) : nat :=
    base_address s + i * block_size.

  (** Accept requests in the interval [1,block_size]. Pop the first
      free slot, prepend it to the used list, and return its address.
      The entire slot is reserved regardless of the requested size.
      Return [None] on an invalid size or an empty free list. *)
  Definition allocate (s : State) (n : nat) : option (nat * State) :=
    if (0 <? n) && (n <=? block_size) then
      match free_slots s with
      | [] => None
      | i :: rest => Some (slot_address s i,
                           mkState (base_address s) rest (i :: used_slots s))
      end
    else None.

  (** Release the used slot whose starting word address equals [a].
      Return its index to the head of the free list. Reject addresses
      that do not identify a currently used slot. *)
  Definition deallocate (s : State) (a : nat) : option State :=
    match extract_first (fun i => slot_address s i =? a) (used_slots s) with
    | Some (i,rest) => Some (mkState (base_address s) (i :: free_slots s) rest)
    | None => None
    end.

  (** ** Pool invariants and proofs

      All tracked slot indices, regardless of occupancy. *)
  Definition slots (s : State) := free_slots s ++ used_slots s.
  (** Each slot occurs at most once in the combined lists. In particular,
      no slot may be both free and occupied. Bounds and complete coverage
      of the initialized slots follow for reachable states from slot
      conservation, rather than from [NoDup] alone. *)
  Definition valid (s : State) : Prop := NoDup (slots s).

  (** The initial sequence of slot indices is duplicate-free. *)
  Lemma init_valid base capacity : valid (init base capacity).
  Proof.
    unfold valid, slots, init. simpl. rewrite app_nil_r. apply seq_NoDup.
  Qed.

  (** Allocation moves one slot from free to used without changing the
      multiset of tracked indices. It also leaves the base unchanged
      by construction. *)
  Lemma allocate_slots s n a t :
    allocate s n = Some (a,t) -> Permutation (slots s) (slots t).
  Proof.
    destruct s as [base fs us]. unfold allocate; cbn [free_slots used_slots base_address].
    destruct ((0 <? n) && (n <=? block_size)); try discriminate.
    destruct fs as [|i rest]; try discriminate.
    intro H. injection H as H1 H2. subst a. subst t.
    change (Permutation ((i :: rest) ++ us) (rest ++ (i :: us))).
    exact (move_prefix [i] rest us).
  Qed.

  (** Deallocation moves one used slot back to free, conserving all
      slot indices. The pool base is left unchanged by construction. *)
  Lemma deallocate_slots s a t :
    deallocate s a = Some t -> Permutation (slots s) (slots t).
  Proof.
    unfold deallocate.
    destruct (extract_first (fun i => slot_address s i =? a) (used_slots s))
      as [[i rest]|] eqn:E; try discriminate.
    intro H. injection H as Ht. subst t.
    destruct (@extract_first_ok nat (fun i => slot_address s i =? a)
                (used_slots s) i rest E) as [_ Hp].
    change (Permutation (free_slots s ++ used_slots s)
      ((i :: free_slots s) ++ rest)).
    eapply Permutation_trans.
    - apply Permutation_app_head. apply Permutation_sym. exact Hp.
    - apply Permutation_sym. exact (move_prefix [i] (free_slots s) rest).
  Qed.

  (** Slot conservation preserves the duplicate-free invariant. *)
  Lemma allocate_pres_valid s n a t :
    valid s -> allocate s n = Some (a,t) -> valid t.
  Proof.
    unfold valid. intros Hvalid Halloc.
    eapply Permutation_NoDup; [eapply allocate_slots; exact Halloc | exact Hvalid].
  Qed.

  (** Releasing a slot preserves the invariant for valid input states. *)
  Lemma deallocate_pres_valid s a t :
    valid s -> deallocate s a = Some t -> valid t.
  Proof.
    unfold valid. intros Hvalid Hfree.
    eapply Permutation_NoDup; [eapply deallocate_slots; exact Hfree | exact Hvalid].
  Qed.

  (** A successful request is strictly positive and fits in one slot. *)
  Lemma allocate_size s n a t :
    allocate s n = Some (a,t) -> 0 < n <= block_size.
  Proof.
    unfold allocate. destruct ((0 <? n) && (n <=? block_size)) eqn:E;
      try discriminate.
    intro H. apply Bool.andb_true_iff in E. destruct E as [H1 H2].
    split; [apply Nat.ltb_lt | apply Nat.leb_le]; assumption.
  Qed.

  (** For admissible request sizes, allocation fails exactly when the
      free-slot list is empty. Unsupported sizes are excluded from this
      statement because they may fail even when slots remain free. *)
  Lemma oom_iff s n : 0 < n -> n <= block_size ->
    (allocate s n = None <-> free_slots s = []).
  Proof.
    intros Hn Hsize. unfold allocate.
    assert (E1 : (0 <? n) = true) by (apply Nat.ltb_lt; exact Hn).
    assert (E2 : (n <=? block_size) = true) by (apply Nat.leb_le; exact Hsize).
    rewrite E1, E2. simpl.
    destruct (free_slots s); split; intro H; try discriminate; reflexivity.
  Qed.

  (** Immediately releasing the address returned by a successful
      allocation restores the exact original state, including list
      order. This relies on popping and pushing the same slot at the
      heads of the two lists. *)
  Lemma alloc_free_roundtrip s n a t :
    allocate s n = Some (a,t) -> deallocate t a = Some s.
  Proof.
    destruct s as [base fs us]. unfold allocate; cbn [free_slots used_slots base_address].
    destruct ((0 <? n) && (n <=? block_size)); try discriminate.
    destruct fs as [|i rest]; try discriminate.
    intro H. injection H as H1 H2. subst a. subst t.
    unfold deallocate, slot_address.
    cbn [used_slots free_slots base_address extract_first].
    rewrite Nat.eqb_refl. reflexivity.
  Qed.

  (** Deallocation rejects an address that matches no used slot. *)
  Lemma deallocate_unknown s a :
    (forall i, In i (used_slots s) -> slot_address s i <> a) ->
    deallocate s a = None.
  Proof.
    intro H. unfold deallocate.
    assert (E : extract_first (fun i => slot_address s i =? a) (used_slots s) = None).
    { apply (proj2 (extract_first_none _ _)). apply Forall_forall.
      intros i Hi. apply Nat.eqb_neq. apply H. exact Hi. }
    rewrite E. reflexivity.
  Qed.
End MakePool.

(** Example configuration: four words per slot. The same functor can
    instantiate other positive block sizes without changing its code
    or invariant proofs. *)
Module FourWords <: POOL_CONFIG.
  Definition extra_words := 3.
End FourWords.
(** Concrete four-word Pool allocator used by the examples. *)
Module Pool := MakePool FourWords.

(** * Allocator-independent client

    [MemoryClient] depends only on the common module signature. It
    exposes the selected allocator operations without inspecting the
    concrete state. The two instantiations illustrate static selection
    of an allocator; integration with the full memory model is separate. *)
Module MemoryClient (A : ALLOCATOR).
  (** Initialize the selected allocator over the requested region. *)
  Definition initial_state (base capacity : nat) := A.init base capacity.
  (** Forward a reservation request to the selected implementation. *)
  Definition reserve := A.allocate.
  (** Forward a release request to the selected implementation. *)
  Definition release := A.deallocate.
End MemoryClient.
(** The same client instantiated with two interchangeable modules. *)
Module FirstFitClient := MemoryClient FirstFit.
Module PoolClient := MemoryClient Pool.

(** * Executable examples

    The following examples are equalities checked by reduction and
    reflexivity during compilation. They demonstrate concrete metadata
    transitions and rejection of an oversized request. *)
(** Reserve five words of the twelve-word region starting at word 4.
    The remaining free range starts at word 9 and spans seven words. *)
Example first_fit_example :
  FirstFit.allocate (FirstFit.init 4 12) 5 =
  Some (4, FirstFit.mkState [(9,7)] [(4,5)]).
Proof. reflexivity. Qed.

(** Release the five-word block. The adjacent free ranges are retained
    separately because First-Fit does not coalesce them. *)
Example first_fit_free_example :
  FirstFit.deallocate (FirstFit.mkState [(9,7)] [(4,5)]) 4 =
  Some (FirstFit.mkState [(4,5);(9,7)] []).
Proof. reflexivity. Qed.

(** A three-word request consumes the first complete four-word slot.
    Two slots remain free. *)
Example pool_example :
  Pool.allocate (Pool.init 4 12) 3 = Some (4, Pool.mkState 4 [1;2] [0]).
Proof. reflexivity. Qed.

(** A five-word request cannot fit in a four-word slot. *)
Example pool_too_large : Pool.allocate (Pool.init 4 12) 5 = None.
Proof. reflexivity. Qed.
