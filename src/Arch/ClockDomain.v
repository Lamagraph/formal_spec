(**
 * ClockDomain — the pure clock-domain time abstraction.
 *
 * This is the **pure clock-domain time abstraction** for the [Arch] layer. A
 * first-class [ClockDomain] is a strictly-increasing embedding of a domain's
 * local cycles into the global timeline: [cd_ticks dom k] is the global step
 * at which the domain's local cycle [k] occurs, and [cd_ticks] is strictly
 * increasing in [k]. The global timeline is the **explicit interleaving** of
 * all domains' ticks — every domain contributes a (sparse) subsequence of one
 * shared global [nat] timeline, and the interleaving is made explicit by
 * treating each domain's ticks as a function into that same global [nat].
 *
 * This module is **memory-agnostic** (it mentions no [mem] and no [PortOp])
 * and is **reusable** by later [Arch] components: the next subtask places each
 * actor's operations on the global timeline via [cd_local_at].
 *
 * This module sits in the [Arch] layer of the {@ docs/design.md} layout and
 * depends **only on Stdlib** — it never depends on [Bram] or [INet] (the
 * dependency direction is acyclic and points downward).
 *
 * **Design decision** (recorded here because the rendered code is the
 * specification): a domain's *frequency* is the **density** of its tick
 * function [cd_ticks] (how often it ticks relative to the global timeline),
 * and its *phase* is the **offset** of [cd_ticks] (where its ticks land).
 * "Several clock domains" is therefore just **several such embeddings into one
 * global [nat]** — no separate clock machinery is needed.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Logic.ClassicalDescription.
Require Import Stdlib.micromega.Lia.

(* [Stdlib.Arith.PeanoNat] opens [nat_scope], and [Stdlib.micromega.Lia] opens
   [Z_scope]. We reopen [nat_scope] explicitly, *after* the imports, so that the
   scope handling is self-documenting and consistent with the other modules:
   the infix [<=] and [<] denote [Nat.le] and [Nat.lt] throughout this module
   (later-opened scopes win, so the final [Open Scope nat_scope] keeps them as
   natural-number comparison despite [Z_scope] being open). The [lia] tactic
   discharges the small linear-arithmetic obligations in the proofs below. *)
Open Scope nat_scope.

(**************************************************************************)
(** ** The clock domain *)

(** A clock domain: a strictly-increasing embedding of the domain's local
    cycles into the global timeline.
    * [cd_ticks] — [cd_ticks dom k] is the global step at which the domain's
      local cycle [k] occurs;
    * [cd_mono] — [cd_ticks] is strictly increasing: a later local cycle
      occurs at a later global step.

    Strict monotonicity is what makes the embedding injective (see
    [cd_ticks_inj]) and bounds each local cycle by its global step (see
    [cd_ticks_ge]); that bound is in turn what makes the global-to-local
    search [cd_local_at] well-founded. *)
Record ClockDomain := mkClockDomain {
  cd_ticks : nat -> nat;
  cd_mono  : forall k k', k < k' -> cd_ticks k < cd_ticks k'
}.

(* Unlike the sibling modules, where a *recoverable type parameter* ([A] in
   [Agent], [D] in [Bram]) is made implicit in the projections, [dom] here is a
   *data* argument: it cannot be inferred from the other arguments, so it must
   stay explicit. The projections therefore keep their default (all-explicit)
   argument structure and read as [cd_ticks dom k], [cd_mono dom k k' H], with
   [cd_ticks dom] / [cd_mono dom] as partial applications; the constructor
   reads as [mkClockDomain ticks mono]. *)

(** [ClockCfg] packages the **clock domain** a machine runs in:
    [clk.dom : ClockDomain]. It is a **module type** (rather than a bare
    [ClockDomain] term) because the machine interfaces ([ReducerSig],
    [AllocatorSig]) are parameterized by it, and Rocq module-type parameters
    must be module types — a record such as [ClockDomain] cannot serve as a
    module-type parameter directly. This is what pins the clock domain on the
    interface (A4: clock domains are first-class parameters, never globals):
    every inhabitant of a machine interface is clock-parametrized. It is the
    same [ClockDomain] threaded through the [Rtl] sequential primitives
    (unfold, reg_init, fsm_at). A concrete configuration is a module providing
    the domain, e.g. [Module MyClk : ClockCfg. Definition dom := .... End
    MyClk.]. *)
Module Type ClockCfg.
  (** The clock domain the machine runs in. *)
  Parameter dom : ClockDomain.
End ClockCfg.

(**************************************************************************)
(** ** Basic properties of the embedding *)

(** Each local cycle occurs no earlier than its index: [k <= cd_ticks dom k].
    This bound is what makes the [cd_local_at] search well-founded — the
    candidate local cycles for a global step [g] are bounded above by [g]. *)
Lemma cd_ticks_ge (dom : ClockDomain) (k : nat) : k <= cd_ticks dom k.
Proof.
  induction k as [|k IH].
  - lia.
  - assert (H : cd_ticks dom k < cd_ticks dom (S k))
      by (apply (cd_mono dom k (S k)); lia).
    lia.
Qed.

(** The embedding is injective: two local cycles occur at the same global step
    only if they are the same cycle. Strict monotonicity implies injectivity. *)
Lemma cd_ticks_inj (dom : ClockDomain) (k k' : nat) :
  cd_ticks dom k = cd_ticks dom k' -> k = k'.
Proof.
  intros Heq.
  (* Neither [k' < k] nor [k < k'] can hold: each would, by strict
     monotonicity, make [cd_ticks] strictly smaller at one of the two cycles,
     contradicting [Heq]. Hence [k <= k'] and [k' <= k], so [k = k']. *)
  assert (H1 : ~ (k' < k)).
  { intro Hlt.
    assert (H : cd_ticks dom k' < cd_ticks dom k)
        by exact (cd_mono dom k' k Hlt).
    rewrite Heq in H. lia. }
  assert (H2 : ~ (k < k')).
  { intro Hlt.
    assert (H : cd_ticks dom k < cd_ticks dom k')
        by exact (cd_mono dom k k' Hlt).
    rewrite Heq in H. lia. }
  lia.
Qed.

(**************************************************************************)
(** ** The global-to-local inverse *)

(** If a local cycle [k <= g] with [cd_ticks dom k = g] exists, it is unique:
    [exists! k, k <= g /\ cd_ticks dom k = g]. This is the unique-existence
    proof that [cd_local_at] feeds to [constructive_definite_description] to
    extract the witness. *)
Lemma cd_tick_unique_exists (dom : ClockDomain) (g : nat)
      (Hleft : exists k, k <= g /\ cd_ticks dom k = g) :
  exists! k, k <= g /\ cd_ticks dom k = g.
Proof.
  destruct Hleft as [k [Hk Htk]].
  refine (ex_intro _ k _).
  split.
  - exact (conj Hk Htk).
  - intros k' Hk'.
    destruct Hk' as [_ Hk'tk].
    symmetry.
    apply (cd_ticks_inj dom k' k).
    rewrite Htk. exact Hk'tk.
Qed.

(** [cd_local_at dom g] is the unique local cycle [k <= g] with
    [cd_ticks dom k = g], or [None] if no such [k] exists (i.e. [g] is not a
    tick of [dom]).

    The search first decides classically whether such a [k] exists
    ([excluded_middle_informative], a [Type]-valued sum) over the bounded
    predicate [exists k, k <= g /\ cd_ticks dom k = g]. When it does, the
    witness is extracted via [constructive_definite_description] — the same
    [Type]-level mechanism as [net_iso_inv_map] in [LamaGraph.INet.NetIso] — fed
    by the unique-existence proof [cd_tick_unique_exists]. (The witness cannot
    be read off the existential directly: the left branch is a [Prop]-level
    [ex], and eliminating [ex] to build a [nat] is forbidden.) The bound
    [k <= g] (from [cd_ticks_ge]) is what makes the search well-founded, and
    the result is well-defined because the witness is unique (from
    [cd_ticks_inj]). *)
Definition cd_local_at (dom : ClockDomain) (g : nat) : option nat :=
  match excluded_middle_informative (exists k, k <= g /\ cd_ticks dom k = g) with
  | left Hleft =>
    Some (proj1_sig (constructive_definite_description
                     (fun k : nat => k <= g /\ cd_ticks dom k = g)
                     (cd_tick_unique_exists dom g Hleft)))
  | right _ => None
  end.

(** [cd_local_at dom g = Some k] iff [g] is exactly the global step of local
    cycle [k], i.e. [cd_ticks dom k = g]. The forward direction reads off the
    definite-description witness (which must be [k]); the backward direction
    uses [cd_ticks_ge] to obtain [k <= g], so [k] is a witness, and uses
    [cd_ticks_inj] to identify it with the definite-description witness. *)
Lemma cd_local_at_spec (dom : ClockDomain) (g k : nat) :
  cd_local_at dom g = Some k <-> cd_ticks dom k = g.
Proof.
  split.
  - (* Forward: the search found a witness, and it must be [k]. *)
    intros Heq.
    unfold cd_local_at in Heq.
    destruct (excluded_middle_informative
               (exists k0, k0 <= g /\ cd_ticks dom k0 = g))
      as [Hleft | Hnone].
    + (* Left: the match reduces to [Some (the unique witness [w])]. *)
      set (W := constructive_definite_description
                 (fun k0 : nat => k0 <= g /\ cd_ticks dom k0 = g)
                 (cd_tick_unique_exists dom g Hleft)).
      change (Some (proj1_sig W) = Some k) in Heq.
      injection Heq as Hwk.
      assert (Hw : cd_ticks dom (proj1_sig W) = g)
          by exact (proj2 (proj2_sig W)).
      rewrite <- Hwk. exact Hw.
    + (* Right: no witness, so the match reduces to [None], contradicting
         [None = Some k]. *)
      discriminate Heq.
  - (* Backward: [cd_ticks dom k = g] makes [k] a witness (with [k <= g] from
       [cd_ticks_ge]), so the search returns [Some k]. *)
    intros Htk.
    unfold cd_local_at.
    destruct (excluded_middle_informative
               (exists k0, k0 <= g /\ cd_ticks dom k0 = g))
      as [Hleft | Hnone].
    + (* Left: the match reduces to [Some (the unique witness [w])]; both [w]
         and [k] are witnesses, so [w = k] by injectivity. *)
      set (W := constructive_definite_description
                 (fun k0 : nat => k0 <= g /\ cd_ticks dom k0 = g)
                 (cd_tick_unique_exists dom g Hleft)).
      change (Some (proj1_sig W) = Some k).
      assert (Hw : cd_ticks dom (proj1_sig W) = g)
          by exact (proj2 (proj2_sig W)).
      rewrite <- (cd_ticks_inj dom (proj1_sig W) k
                   (eq_trans Hw (eq_sym Htk))).
      reflexivity.
    + (* Right: no witness, but [k] is one — contradiction. *)
      exfalso.
      apply Hnone.
      exists k.
      split.
      * assert (H : k <= cd_ticks dom k) by exact (cd_ticks_ge dom k).
        lia.
      * exact Htk.
Qed.

(**************************************************************************)
(** ** The uniform clock domain *)

(** [cd_uniform p phi Hp] is the concrete **uniform** clock domain with period
    [p >= 1] and phase [phi]: its ticks are [k ↦ p * k + phi]. The period [p]
    is the spacing between consecutive ticks, and the phase [phi] is where the
    first tick (local cycle [0]) lands on the global timeline. Strict
    monotonicity follows from [p >= 1]: a later local cycle [k'] > [k] ticks at
    [p * k' + phi > p * k + phi]. This is a precise embedding (A5) — a
    strictly-increasing tick function with a defined frequency (period [p]) and
    phase ([phi]). *)
Definition cd_uniform (p phi : nat) (Hp : 1 <= p) : ClockDomain.
Proof.
  refine (mkClockDomain (fun k => p * k + phi) _).
  intros k k' Hk.
  simpl.
  assert (Hsk : S k <= k') by lia.
  assert (Hmul : p * S k <= p * k') by (apply Nat.mul_le_mono_l; assumption).
  assert (Hexp : p * S k = p * k + p) by now (rewrite Nat.mul_succ_r; reflexivity).
  rewrite Hexp in Hmul.
  lia.
Defined.

(** The ticks of the uniform domain: [cd_ticks (cd_uniform p phi Hp) k =
    p * k + phi]. Unfolding [cd_uniform] and [cd_ticks]. *)
Lemma cd_uniform_ticks (p phi : nat) (Hp : 1 <= p) (k : nat) :
  cd_ticks (cd_uniform p phi Hp) k = p * k + phi.
Proof.
  reflexivity.
Qed.

(** The global step [g] is a tick of the uniform domain iff [g >= phi] and
    [(g - phi)] is a multiple of [p] (i.e. [(g - phi) mod p = 0]); in that case
    the local cycle is [(g - phi) / p]. This is the key spec of the uniform
    domain: it characterizes exactly which global steps are ticks, and which
    local cycle each tick corresponds to. *)
Lemma cd_uniform_local_at (p phi : nat) (Hp : 1 <= p) (g : nat) :
  cd_local_at (cd_uniform p phi Hp) g = Some ((g - phi) / p) <-> g >= phi /\ (g - phi) mod p = 0.
Proof.
  remember (g - phi) as n eqn:Heqn.
  split.
  - (* Forward: cd_local_at ... = Some (n / p) -> g >= phi /\ n mod p = 0 *)
    intro Hloc.
    assert (H : p * (n / p) + phi = g).
    { apply (proj1 (cd_local_at_spec (cd_uniform p phi Hp) g (n / p))) in Hloc.
      rewrite (cd_uniform_ticks p phi Hp (n / p)) in Hloc.
      exact Hloc. }
    assert (Hge : g >= phi).
    { rewrite <- H. apply (Nat.le_add_l phi (p * (n / p))). }
    split.
    + exact Hge.
    + (* n mod p = 0 *)
      assert (Hsub : n + phi = g).
      { rewrite Heqn. exact (Nat.sub_add phi g Hge). }
      assert (Heq : p * (n / p) + phi = n + phi).
      { rewrite <- Hsub in H. exact H. }
      assert (Hcancel : p * (n / p) = n).
      { apply (proj1 (Nat.add_cancel_r (p * (n / p)) n phi)) in Heq. exact Heq. }
      assert (Hdiv : p * (n / p) = p * (n / p) + n mod p).
      { exact (eq_trans Hcancel (Nat.div_mod_eq n p)). }
      assert (Hdiv0 : p * (n / p) + 0 = p * (n / p) + n mod p).
      { exact (eq_trans (Nat.add_0_r (p * (n / p))) Hdiv). }
      apply (proj1 (Nat.add_cancel_l 0 (n mod p) (p * (n / p)))) in Hdiv0.
      exact (eq_sym Hdiv0).
  - (* Backward: g >= phi /\ n mod p = 0 -> cd_local_at ... = Some (n / p) *)
    intros [Hge Hmod].
    apply (proj2 (cd_local_at_spec (cd_uniform p phi Hp) g (n / p))).
    rewrite (cd_uniform_ticks p phi Hp (n / p)).
    (* Goal: p * (n / p) + phi = g *)
    assert (Hdiv : n = p * (n / p) + n mod p).
    { exact (Nat.div_mod_eq n p). }
    rewrite Hmod in Hdiv.
    rewrite Nat.add_0_r in Hdiv.
    (* Hdiv : n = p * (n / p) *)
    assert (Hsub : n + phi = g).
    { rewrite Heqn. exact (Nat.sub_add phi g Hge). }
    rewrite Hdiv in Hsub.
    (* Hsub : p * (n / p) + phi = g *)
    exact Hsub.
Qed.
