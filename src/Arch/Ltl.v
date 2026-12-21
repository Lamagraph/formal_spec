(**
 * Ltl — a concrete Linear Temporal Logic layer over the [Rtl] waveform model.
 *
 * This module provides a **concrete LTL** (Linear Temporal Logic) layer for
 * reasoning about the **temporal properties** of the RTL-like co-processor
 * model. A **trace** is a waveform of states over the global timeline
 * ([Rtl.sig t] = [nat -> t]); the LTL operators are defined **concretely**
 * over [Rtl.sig (Prop)] (predicates over the timeline), so the standard LTL
 * equivalences are discharged by plain induction / case analysis on [nat] —
 * no abstract axiomatic system is needed.
 *
 * **Why a concrete LTL (and not an abstract one).** The RTL model is a
 * **total, deterministic, discrete-time** transition system: a per-cycle
 * [step : t -> t] over a [nat] timeline. LTL's native semantics is exactly
 * "predicates over an infinite [nat]-indexed trace", so the operators below
 * are defined directly on [Rtl.sig (Prop)] and their laws are cheap. This
 * contrasts with abstract/axiomatic LTL libraries (which prove formula
 * equivalences *in the logic itself*, over an abstract [next]/[until]); here
 * the **semantics is the model**, so the lemmas are trivial and the operators
 * double as a **specification language** for the hardware properties (safety,
 * bounded liveness, response).
 *
 * **Bounded fragment.** Hardware liveness is inherently **cycle-bounded** (a
 * circuit either responds within a bounded number of cycles or it is broken),
 * so this layer emphasizes the **bounded** operators ([BAlways], [BEven],
 * [BUntil], [LeadsTo]) alongside the unbounded ones. The bounded operators are
 * the ones the co-processor's [unit_progress] (bounded liveness) and
 * [inv_preservation] (safety) laws instantiate (see [LtlPoC]).
 *
 * **Layering.** [Ltl] sits in the **[Arch] layer**, directly above [Rtl] (the
 * waveform model it builds on) and [Util] (for [iter], the trace-of-a-step
 * helper). It depends on **no** [Arch] component above [Rtl] — it is a generic
 * temporal layer over any [Rtl.sig t] trace, reusable by any transition system
 * in the [Arch] layer (the compute unit, the datapath, the memory). The
 * compute-unit application (the trace, the predicate liftings, the
 * re-expressed laws) lives in [LtlPoC], which depends on this module.
 *
 * **Naming.** The waveform type is written [Rtl.sig] (qualified) throughout,
 * because the unqualified name [sig] is shadowed by the standard-library sigma
 * type [Corelib.Init.Specif.sig] in modules with a broad import closure (e.g.
 * [LtlPoC]); qualifying keeps this layer robust to its consumers' imports.
 *
 * **Scope.** This module is the **operator + law** layer only. It encodes no
 * specific transition system; the application to the compute unit is [LtlPoC].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Rtl.
Require Import Util.

Open Scope nat_scope.

 (**************************************************************************)
 (** ** Traces *)

 (** A **trace** of a state type [t] is a waveform of states over the global
     timeline: [tr k] is the state at global cycle [k]. It is [Rtl.sig t]
     (= [nat -> t]). *)
 Definition trace (t : Type) : Type := Rtl.sig t.

 (** [trace_of_step step s] is the **trace of the total deterministic system**
     [step : t -> t] starting from [s]: at cycle [k] it is [iter step k s]
     (the state reached from [s] after [k] cycles). This is the trace the
     co-processor's [unit_progress] / [inv_preservation] laws quantify over. *)
 Definition trace_of_step (t : Type) (step : t -> t) (s : t) : trace t :=
   fun k => iter step k s.

 (**************************************************************************)
 (** ** The LTL operators (concrete, over [Rtl.sig (Prop)]) *)

 (** [Next φ k = φ (S k)]: the **next** (◯) operator — [φ] shifted one cycle
     later. *)
 Definition Next (φ : Rtl.sig Prop) : Rtl.sig Prop := fun k => φ (S k).

 (** [Always φ]: the **always** (□) operator — [φ] holds at **every** cycle.
     The **safety** form: an invariant that must hold on the whole trace. *)
 Definition Always (φ : Rtl.sig Prop) : Prop := forall k, φ k.

 (** [Eventually φ]: the **eventually** (◇) operator — [φ] holds at **some**
     cycle. Unbounded liveness. *)
 Definition Eventually (φ : Rtl.sig Prop) : Prop := exists k, φ k.

 (** [BAlways n φ]: the **bounded always** — [φ] holds at every cycle in
     [0, n]. The bounded safety form. *)
 Definition BAlways (n : nat) (φ : Rtl.sig Prop) : Prop := forall k, k <= n -> φ k.

 (** [BEven n φ]: the **bounded eventually** — [φ] holds at some cycle in
     [0, n]. The **bounded liveness** form: the co-processor's [unit_progress]
     law is an instance of this (a reduction completes within
     [global_cycle_bound] cycles). *)
 Definition BEven (n : nat) (φ : Rtl.sig Prop) : Prop := exists k, k <= n /\ φ k.

 (** [Until φ ψ k]: the **until** (U) operator — from cycle [k], [φ] holds at
     every cycle up to (but not including) some [j >= k] at which [ψ] holds. *)
 Definition Until (φ ψ : Rtl.sig Prop) : Rtl.sig Prop :=
   fun k => exists j, k <= j /\ ψ j /\ forall i, k <= i < j -> φ i.

 (** [BUntil n φ ψ k]: the **bounded until** — as [Until], but the witnessing
     [j] is within [n] of [k] ([k <= j <= k + n]). *)
 Definition BUntil (n : nat) (φ ψ : Rtl.sig Prop) : Rtl.sig Prop :=
   fun k => exists j, k <= j <= k + n /\ ψ j /\ forall i, k <= i < j -> φ i.

 (** [LeadsTo n φ ψ]: the **bounded leads-to** (response) — whenever [φ] holds
     at a cycle [k], [ψ] holds within [n] further cycles (at some [j] with
     [k <= j <= k + n]). The bounded response form. *)
 Definition LeadsTo (n : nat) (φ ψ : Rtl.sig Prop) : Prop :=
   forall k, φ k -> exists j, k <= j <= k + n /\ ψ j.

 (**************************************************************************)
 (** ** LTL laws (concrete — discharged by induction / case analysis on [nat]) *)

 (** [φ 0 -> BEven 0 φ]: if [φ] holds now, it holds within [0] cycles. *)
 Lemma BEven_0 (φ : Rtl.sig Prop) : φ 0 -> BEven 0 φ.
 Proof.
   intro H. exists 0. split. lia. exact H.
 Qed.

 (** [BEven (S n) φ <-> BEven n φ \/ φ (S n)]: bounded eventually splits into
     "within [n]" or "exactly at [S n]". *)
 Lemma BEven_S_split (n : nat) (φ : Rtl.sig Prop) :
   BEven (S n) φ <-> BEven n φ \/ φ (S n).
 Proof.
   split.
   - intros [k [Hk Hφ]].
     assert (Hcase : k <= n \/ k = S n). { lia. }
     destruct Hcase as [Hkn|Hkeq].
     + left. exists k. split. exact Hkn. exact Hφ.
     + right. subst k. exact Hφ.
   - intros H.
     destruct H as [[k [Hk Hφ]]|HφS].
     + exists k. split. lia. exact Hφ.
     + exists (S n). split. lia. exact HφS.
 Qed.

 (** [~ BEven n φ <-> BAlways n (fun k => ~ φ k)]: bounded liveness and bounded
     safety are duals. *)
 Lemma BAlways_BEven_duality (n : nat) (φ : Rtl.sig Prop) :
   ~ BEven n φ <-> BAlways n (fun k => ~ φ k).
 Proof.
   split.
   - intros Hneg k Hk. intro Hφ. apply Hneg. exists k. split. exact Hk. exact Hφ.
   - intros Halways Hbeven.
     destruct Hbeven as [k [Hk Hφ]].
     exact (Halways k Hk Hφ).
 Qed.

 (** [Always φ -> BAlways n φ]: unbounded safety implies bounded safety. *)
 Lemma Always_BAlways (n : nat) (φ : Rtl.sig Prop) : Always φ -> BAlways n φ.
 Proof.
   intros H k Hk. exact (H k).
 Qed.

 (** [(forall n, BAlways n φ) -> Always φ]: if [φ] holds within every bound, it
     holds at every cycle. *)
 Lemma BAlways_Always (φ : Rtl.sig Prop) : (forall n, BAlways n φ) -> Always φ.
 Proof.
   intros H k. apply (H k k). lia.
 Qed.

 (** [BAlways n (fun k => φ k /\ ψ k) <-> BAlways n φ /\ BAlways n ψ]: bounded
     always distributes over conjunction. *)
 Lemma BAlways_conj (n : nat) (φ ψ : Rtl.sig Prop) :
   BAlways n (fun k => φ k /\ ψ k) <-> BAlways n φ /\ BAlways n ψ.
 Proof.
   split.
   - intros H. split.
     + intros k Hk. exact (proj1 (H k Hk)).
     + intros k Hk. exact (proj2 (H k Hk)).
   - intros [Hφ Hψ] k Hk. split. exact (Hφ k Hk). exact (Hψ k Hk).
 Qed.

 (** [BAlways (S n) φ <-> BAlways n φ /\ φ (S n)]: bounded always splits into
     "holds within [n]" or "holds exactly at [S n]". The induction step for a
     bounded-safety argument over a growing window. *)
 Lemma BAlways_S (n : nat) (φ : Rtl.sig Prop) :
   BAlways (S n) φ <-> BAlways n φ /\ φ (S n).
 Proof.
   split.
   - intros H. split.
     + intros k Hk. apply H. lia.
     + apply H. lia.
   - intros [Hn HSn] k Hk.
     destruct (Nat.leb k n) eqn:Hleb.
     + apply Hn. apply (Nat.leb_le k n). exact Hleb.
     + assert (Hnot : ~(k <= n)). {
         intro Hkn.
         apply Compare_dec.leb_correct in Hkn.
         rewrite Hkn in Hleb.
         discriminate Hleb.
       }
       assert (Heq : k = S n). { lia. }
       subst k. exact HSn.
 Qed.

 (** [n <= m -> BAlways m φ -> BAlways n φ]: bounded always weakens under a
     smaller bound (a property that holds up to [m] holds up to any [n <= m]). *)
 Lemma BAlways_weaken (n m : nat) (φ : Rtl.sig Prop) :
   n <= m -> BAlways m φ -> BAlways n φ.
 Proof.
   intros Hnm H k Hk. apply H. lia.
 Qed.

 (** [n <= m -> BEven n φ -> BEven m φ]: bounded eventually strengthens under a
     larger bound (a property that holds within [n] holds within any [m >= n]). *)
 Lemma BEven_monotone (n m : nat) (φ : Rtl.sig Prop) :
   n <= m -> BEven n φ -> BEven m φ.
 Proof.
   intros Hnm [k [Hk Hφ]]. exists k. split. lia. exact Hφ.
 Qed.

 (** [LeadsTo n φ ψ -> LeadsTo m ψ χ -> LeadsTo (n + m) φ χ]: bounded leads-to
     is transitive — the response-composition law (if [φ] responds with [ψ]
     within [n] and [ψ] responds with [χ] within [m], then [φ] responds with
     [χ] within [n + m]). *)
 Lemma LeadsTo_trans (n m : nat) (φ ψ χ : Rtl.sig Prop) :
   LeadsTo n φ ψ -> LeadsTo m ψ χ -> LeadsTo (n + m) φ χ.
 Proof.
   intros H1 H2 k Hφk.
   destruct (H1 k Hφk) as [j1 [[Hk_j1 Hj1_kn] Hψ_j1]].
   destruct (H2 j1 Hψ_j1) as [j2 [[Hj1_j2 Hj2_j1m] Hχ_j2]].
   exists j2. split.
   - split. lia. lia.
   - exact Hχ_j2.
 Qed.

 (** [Always φ -> Always (Next φ)]: if [φ] holds everywhere, it holds everywhere
     from the next cycle on. *)
 Lemma Next_Always (φ : Rtl.sig Prop) : Always φ -> Always (Next φ).
 Proof.
   intros H k. exact (H (S k)).
 Qed.

 (** [φ 0 -> Always (Next φ) -> Always φ]: [φ] at cycle 0 plus [φ] everywhere
     from the next cycle on gives [φ] everywhere. *)
 Lemma Always_Next (φ : Rtl.sig Prop) : φ 0 -> Always (Next φ) -> Always φ.
 Proof.
   intros H0 H k.
   destruct k as [| k].
   - exact H0.
   - exact (H k).
 Qed.

 (** [ψ k -> Until φ ψ k]: the until is satisfied immediately if [ψ] holds now. *)
 Lemma Until_now (φ ψ : Rtl.sig Prop) (k : nat) : ψ k -> Until φ ψ k.
 Proof.
   intro H. exists k. split. lia. split. exact H. intros i Hi. lia.
 Qed.

 (** [φ k -> Until φ ψ (S k) -> Until φ ψ k]: if [φ] holds now and the until
     holds from the next cycle, it holds now. *)
 Lemma Until_step (φ ψ : Rtl.sig Prop) (k : nat) :
   φ k -> Until φ ψ (S k) -> Until φ ψ k.
 Proof.
   intros Hφk Hus.
   destruct Hus as [j [Hkj [Hψj Hφuntil]]].
   exists j. split. lia. split. exact Hψj.
   intros i [Hki Hij].
   assert (Hcase : i = k \/ S k <= i). { lia. }
   destruct Hcase as [Hik|HSki].
   - subst i. exact Hφk.
   - exact (Hφuntil i (conj HSki Hij)).
 Qed.

 (** [LeadsTo n φ φ]: a signal leads to itself (within [n] cycles, at the same
     cycle). *)
 Lemma LeadsTo_refl (n : nat) (φ : Rtl.sig Prop) : LeadsTo n φ φ.
 Proof.
   intros k Hφk. exists k. split.
   - split. lia. lia.
   - exact Hφk.
 Qed.
