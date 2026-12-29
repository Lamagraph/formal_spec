(**
 * CtlStar — a concrete CTL* layer: branching-time path quantifiers over LTL
 * path formulas.
 *
 * This module provides a **concrete CTL\*** layer for reasoning about the
 * **branching-time** properties of a transition system. CTL\* generalizes
 * **both** the [Ctl] layer (branching-time state operators) and the [Ltl]
 * layer (linear-time path operators): it applies **path quantifiers**
 * ([A] = all paths, [E] = exists a path — from CTL) to **arbitrary LTL path
 * formulas** ([pX]/[pG]/[pF]/[pU] + the bounded [pBAlways]/[pBEven]/[pBUntil]
 * — from LTL), with **nesting**. CTL is the fragment where each path formula
 * is a *single* LTL operator ([AX = A(pX)], [AG = A(pG)], …); LTL is the
 * fragment with *no* path quantifiers (one path). The **embedding laws** below
 * pin the connection to the reference ([Ctl]).
 *
 * **Two-level representation.** CTL\* has two levels: **state formulas**
 * (about a state) and **path formulas** (about a path, at a position). Both
 * are plain function types, so the state↔path mutual recursion needs no
 * inductive:
 * {[
 *   StateFormula := State -> Prop
 *   PathFormula  := (nat -> State) -> (nat -> Prop)   (* given a path, a trace *)
 * {]}
 *
 * **Concrete, not axiomatic.** Like the concrete CTL and LTL, the **semantics
 * is the model**: the operators are defined directly over the transition
 * relation + paths, and the standard CTL* laws are discharged by plain path
 * reasoning (intros / exists / case analysis) — no abstract axiomatic system.
 * The operators double as a **specification language** for future Arch
 * branching-time properties.
 *
 * **Reuse, don't modify.** The path-formula operators [pX]/[pU]/[pBUntil]
 * **reuse** [Ltl.Next]/[Ltl.Until]/[Ltl.BUntil] (already trace-preserving);
 * [pG]/[pF]/[pBAlways]/[pBEven] are new **trace versions** (the [Ltl.Always]/
 * [Ltl.Eventually]/[Ltl.BAlways]/[Ltl.BEven] are *global* — evaluated at
 * position 0 — and so cannot be nested under a path quantifier). Neither
 * [Ctl] nor [Ltl] is modified. The [p] prefix marks the **path-formula**
 * operators (the LTL fragment that the path quantifiers range over); it also
 * avoids the [Ltl] notation symbol [U] (the [Ltl] until notation [φ 'U' ψ]
 * reserves the identifier [U], so a bare [Definition U] is unparseable).
 *
 * **No totality assumption.** The concrete setting has **no** "every state has
 * a successor" assumption, so the two **totality-reverse embedding directions**
 * are **excluded**: [A (pX (lift φ)) s -> AX φ s] and [EX φ s -> E (pX (lift
 * φ)) s] require extending a single step to an infinite path. The forward
 * directions ([emb_AX_fwd], [emb_EX_fwd]) are valid and included.
 *
 * **Constructive.** The law set is **fully constructive** (no [classic] /
 * [Classical_Prop]): the path-quantifier dualities and the bounded
 * [pBAlways]/[pBEven] duality are stated as **one-way implications** (the
 * reverse is not constructively valid — it yields [~~ φ], not [φ]).
 *
 * **Layering.** [CtlStar] sits in the **[Arch] layer**, beside [Ctl] and
 * [Ltl]. It depends on [Ctl] (for [path] + the CTL operators, for the
 * embedding laws) and [Ltl] (for [Next]/[Until]/[BUntil]), plus
 * [Stdlib.Arith.PeanoNat] + [Stdlib.micromega.Lia]. The proof automation over
 * the law set is [CtlStarTac]. Production code must not import [CtlStar] or
 * [Ctl]; the CTL layers are frozen to tactic and self-test use only.
 *
 * **Notation.** The [ctlstar_scope] (delimiter [ctlstars]) provides the
 * path-quantifier notations ['A' ψ] and ['E' ψ] (which bind the state); the
 * path-formula operators and [lift] are used by name. See the Notation
 * section for the parse-constraint rationale.
 *
 * **Scope.** This module is the **operator + law + notation** layer only. It
 * encodes no specific transition system; the proof automation over the law set
 * is [CtlStarTac].
 *)

Require Import LamaGraph.Arch.Ctl.
Require Import LamaGraph.Arch.Ltl.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.

Open Scope nat_scope.

  (**************************************************************************)
  (** ** The CTL* core (path formulas + path quantifiers + laws) *)

  Section CtlStarCore.
    Variable (State : Type) (step : State -> State -> Prop).

    (**************************************************************************)
    (** ** The two-level representation *)

    (** A **state formula** is a predicate on states. *)
    Definition StateFormula := State -> Prop.

    (** A **path formula** maps a path [f : nat -> State] to a trace over
        positions: given a path, a predicate on the position. Path formulas
        are the LTL fragment that the path quantifiers [A]/[E] range over. *)
    Definition PathFormula := (nat -> State) -> (nat -> Prop).

    (**************************************************************************)
    (** ** Path-formula operators (trace-preserving — they nest) *)

    (** [lift φ]: the **state-to-path lift** — the state formula [φ] viewed as
        a path formula (at each position [k], [φ] holds of the path's state). *)
    Definition lift (φ : StateFormula) : PathFormula :=
      fun f k => φ (f k).

    (** [pX ψ]: the **next** (◯) — [ψ] holds at the next position. Reuses
        [Ltl.Next] (already trace-preserving). *)
    Definition pX (ψ : PathFormula) : PathFormula :=
      fun f => Ltl.Next (ψ f).

    (** [pU ψ χ]: the **until** ([ψ U χ]) — [χ] holds at some position and [ψ]
        holds at every position before it. Reuses [Ltl.Until] (already
        trace-preserving). *)
    Definition pU (ψ χ : PathFormula) : PathFormula :=
      fun f => Ltl.Until (ψ f) (χ f).

    (** [pG ψ]: the **always** (□) — [ψ] holds at **every** position from now
        on. The **trace version** (the [Ltl.Always] is global, evaluated at
        position 0, and so cannot be nested under a path quantifier). *)
    Definition pG (ψ : PathFormula) : PathFormula :=
      fun f k => forall j, k <= j -> (ψ f) j.

    (** [pF ψ]: the **eventually** (◇) — [ψ] holds at **some** position from
        now on. The **trace version** (the [Ltl.Eventually] is global). *)
    Definition pF (ψ : PathFormula) : PathFormula :=
      fun f k => exists j, k <= j /\ (ψ f) j.

    (** [pBAlways n ψ]: the **bounded always** ([n □≤ ψ]) — [ψ] holds at every
        position in the window [k .. k + n]. The **trace version** (the
        [Ltl.BAlways] is global). *)
    Definition pBAlways (n : nat) (ψ : PathFormula) : PathFormula :=
      fun f k => forall j, k <= j <= k + n -> (ψ f) j.

    (** [pBEven n ψ]: the **bounded eventually** ([n ◇≤ ψ]) — [ψ] holds at some
        position in the window [k .. k + n]. The **trace version** (the
        [Ltl.BEven] is global). *)
    Definition pBEven (n : nat) (ψ : PathFormula) : PathFormula :=
      fun f k => exists j, k <= j <= k + n /\ (ψ f) j.

    (** [pBUntil n ψ χ]: the **bounded until** — [χ] holds at some position in
        the window [k .. k + n] and [ψ] holds at every position before it.
        Reuses [Ltl.BUntil] (already trace-preserving). *)
    Definition pBUntil (n : nat) (ψ χ : PathFormula) : PathFormula :=
      fun f => Ltl.BUntil n (ψ f) (χ f).

    (**************************************************************************)
    (** ** Path-formula connectives (for the duality / distribution laws) *)

    (** [pneg ψ]: pointwise **negation** of a path formula. *)
    Definition pneg (ψ : PathFormula) : PathFormula :=
      fun f k => ~ (ψ f) k.

    (** [pand ψ χ]: pointwise **conjunction** of path formulas. *)
    Definition pand (ψ χ : PathFormula) : PathFormula :=
      fun f k => (ψ f) k /\ (χ f) k.

    (** [por ψ χ]: pointwise **disjunction** of path formulas. *)
    Definition por (ψ χ : PathFormula) : PathFormula :=
      fun f k => (ψ f) k \/ (χ f) k.

    (**************************************************************************)
    (** ** Path quantifiers (path -> state, over [Ctl.path]) *)

    (** [A ψ s]: the **universal path quantifier** (A) — [ψ] holds at position
        0 of **every** path from [s]. *)
    Definition A (ψ : PathFormula) (s : State) : Prop :=
      forall f, path State step s f -> (ψ f) 0.

    (** [E ψ s]: the **existential path quantifier** (E) — [ψ] holds at
        position 0 of **some** path from [s]. *)
    Definition E (ψ : PathFormula) (s : State) : Prop :=
      exists f, path State step s f /\ (ψ f) 0.

    (**************************************************************************)
    (** ** CTL* laws (concrete — discharged by path reasoning) *)

    (**********************************************************************)
    (** ** Embedding (CTL* subsumes CTL — the equivalence anchor) *)

    (** [AG φ <-> A (pG (lift φ))]: the CTL universal-always is the CTL*
        universal path quantifier over the trace-always of the lifted formula.
        Equivalence (both directions are constructive). *)
    Lemma emb_AG (φ : StateFormula) (s : State) :
      AG State step φ s <-> A (pG (lift φ)) s.
    Proof.
      split.
      - intros H f Hpath j Hj. exact (H f Hpath j).
      - intros H f Hpath n. exact (H f Hpath n (le_0_n n)).
    Qed.

    (** [AF φ <-> A (pF (lift φ))]: the CTL universal-eventually is the CTL*
        universal path quantifier over the trace-eventually of the lifted
        formula. Equivalence. *)
    Lemma emb_AF (φ : StateFormula) (s : State) :
      AF State step φ s <-> A (pF (lift φ)) s.
    Proof.
      split.
      - intros H f Hpath. destruct (H f Hpath) as [n Hn].
        exists n. split. lia. exact Hn.
      - intros H f Hpath. destruct (H f Hpath) as [n [Hn Hφn]].
        exists n. exact Hφn.
    Qed.

    (** [AU φ ψ <-> A (pU (lift φ) (lift ψ))]: the CTL universal-until is the
        CTL* universal path quantifier over the trace-until of the lifted
        formulas. Equivalence. *)
    Lemma emb_AU (φ ψ : StateFormula) (s : State) :
      AU State step φ ψ s <-> A (pU (lift φ) (lift ψ)) s.
    Proof.
      split.
      - intros H f Hpath. destruct (H f Hpath) as [n [Hψn Hφbefore]].
        exists n. split. lia. split. exact Hψn.
        intros i [Hi0 Hij]. exact (Hφbefore i Hij).
      - intros H f Hpath. destruct (H f Hpath) as [n [Hn [Hψn Hφbefore]]].
        exists n. split. exact Hψn.
        intros m Hm. exact (Hφbefore m (conj (le_0_n m) Hm)).
    Qed.

    (** [AX φ -> A (pX (lift φ))]: the CTL universal-next implies the CTL*
        universal path quantifier over the next of the lifted formula.
        **One-way** — the reverse ([A (pX (lift φ)) s -> AX φ s]) requires
        extending a single step to an infinite path (a totality assumption the
        concrete setting lacks) and is **excluded**. *)
    Lemma emb_AX_fwd (φ : StateFormula) (s : State) :
      AX State step φ s -> A (pX (lift φ)) s.
    Proof.
      intros H f Hpath.
      pose proof (proj2 Hpath 0) as Hstep.
      rewrite (proj1 Hpath) in Hstep.
      replace (0 + 1) with 1 in Hstep by lia.
      exact (H (f 1) Hstep).
    Qed.

    (** [EG φ <-> E (pG (lift φ))]: the CTL existential-always is the CTL*
        existential path quantifier over the trace-always of the lifted
        formula. Equivalence. *)
    Lemma emb_EG (φ : StateFormula) (s : State) :
      EG State step φ s <-> E (pG (lift φ)) s.
    Proof.
      split.
      - intros [f [Hpath Hφall]]. exists f. split. exact Hpath.
        intros j Hj. exact (Hφall j).
      - intros [f [Hpath Hg]]. exists f. split. exact Hpath.
        intros n. exact (Hg n (le_0_n n)).
    Qed.

    (** [EF φ <-> E (pF (lift φ))]: the CTL existential-eventually is the CTL*
        existential path quantifier over the trace-eventually of the lifted
        formula. Equivalence. *)
    Lemma emb_EF (φ : StateFormula) (s : State) :
      EF State step φ s <-> E (pF (lift φ)) s.
    Proof.
      split.
      - intros [f [Hpath [n Hn]]]. exists f. split. exact Hpath.
        exists n. split. lia. exact Hn.
      - intros [f [Hpath [n [Hn Hφn]]]]. exists f. split. exact Hpath.
        exists n. exact Hφn.
    Qed.

    (** [E (pX (lift φ)) -> EX φ]: the CTL* existential path quantifier over the
        next of the lifted formula implies the CTL existential-next. **One-way**
        — the reverse ([EX φ s -> E (pX (lift φ)) s]) requires extending a single
        step to an infinite path (a totality assumption the concrete setting
        lacks) and is **excluded**. *)
    Lemma emb_EX_fwd (φ : StateFormula) (s : State) :
      E (pX (lift φ)) s -> EX State step φ s.
    Proof.
      intros [f [Hpath Hφ1]]. exists (f 1). split.
      - pose proof (proj2 Hpath 0) as Hstep.
        rewrite (proj1 Hpath) in Hstep.
        replace (0 + 1) with 1 in Hstep by lia.
        exact Hstep.
      - exact Hφ1.
    Qed.

    (** [EU φ ψ <-> E (pU (lift φ) (lift ψ))]: the CTL existential-until is the
        CTL* existential path quantifier over the trace-until of the lifted
        formulas. Equivalence. *)
    Lemma emb_EU (φ ψ : StateFormula) (s : State) :
      EU State step φ ψ s <-> E (pU (lift φ) (lift ψ)) s.
    Proof.
      split.
      - intros [f [Hpath [n [Hψn Hφbefore]]]]. exists f. split. exact Hpath.
        exists n. split. lia. split. exact Hψn.
        intros i [Hi0 Hij]. exact (Hφbefore i Hij).
      - intros [f [Hpath [n [Hn [Hψn Hφbefore]]]]]. exists f. split. exact Hpath.
        exists n. split. exact Hψn.
        intros m Hm. exact (Hφbefore m (conj (le_0_n m) Hm)).
    Qed.

    (**********************************************************************)
    (** ** Duality (one-way — constructive) *)

    (** [A ψ -> ~ E ~ψ]: the universal path quantifier implies the negation of
        the existential path quantifier of the negation. One-way: the reverse
        is not constructively valid (it yields [~~ ψ], not [ψ]). *)
    Lemma A_E_duality (ψ : PathFormula) (s : State) :
      A ψ s -> ~ E (pneg ψ) s.
    Proof.
      intros H [f [Hpath Hneg]]. exact (Hneg (H f Hpath)).
    Qed.

    (** [E ψ -> ~ A ~ψ]: the existential path quantifier implies the negation
        of the universal path quantifier of the negation. One-way. *)
    Lemma E_A_duality (ψ : PathFormula) (s : State) :
      E ψ s -> ~ A (pneg ψ) s.
    Proof.
      intros [f [Hpath Hψ0]] Hneg. exact (Hneg f Hpath Hψ0).
    Qed.

    (**********************************************************************)
    (** ** Distribution *)

    (* [distribute_conj]: the shared body of the [*_conj] distribution
       laws ([A_conj], [G_conj], [pBAlways_conj]). After [split], each
       direction introduces a single universal witness (a path for [A],
       a position for [pG]/[pBAlways]) and the goal is a pointwise
       conjunction, so the two projections / the two hypotheses close
       it directly. Local to this module: [CtlStar] does not import
       [Tactics]. *)
    Ltac distribute_conj :=
      split;
      [ intros H; split; intros x hx;
        [ exact (proj1 (H x hx)) | exact (proj2 (H x hx)) ]
      | intros [H1 H2] x hx; split;
        [ exact (H1 x hx) | exact (H2 x hx) ] ].

    (** [A (ψ /\ χ) <-> A ψ /\ A χ]: the universal path quantifier
        distributes over conjunction. *)
    Lemma A_conj (ψ χ : PathFormula) (s : State) :
      A (pand ψ χ) s <-> A ψ s /\ A χ s.
    Proof.
      distribute_conj.
    Qed.

    (** [E (ψ \/ χ) <-> E ψ \/ E χ]: the existential path quantifier
        distributes over disjunction. *)
    Lemma E_disj (ψ χ : PathFormula) (s : State) :
      E (por ψ χ) s <-> E ψ s \/ E χ s.
    Proof.
      split.
      - intros [f [Hpath Hdisj]]. destruct Hdisj as [Hψ|Hχ].
        + left. exists f. split. exact Hpath. exact Hψ.
        + right. exists f. split. exact Hpath. exact Hχ.
      - intros H. destruct H as [Hψ|Hχ].
        + destruct Hψ as [f [Hpath Hψ0]]. exists f. split. exact Hpath.
          left. exact Hψ0.
        + destruct Hχ as [f [Hpath Hχ0]]. exists f. split. exact Hpath.
          right. exact Hχ0.
    Qed.

    (**********************************************************************)
    (** ** LTL path-formula laws (over a fixed path [f] and position [k]) *)

    (** [pG ψ @ k -> ψ @ k]: the trace-always implies the formula now (at
        position [k]). *)
    Lemma G_now (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pG ψ f) k -> (ψ f) k.
    Proof.
      intros H. assert (Hkk : k <= k) by lia. exact (H k Hkk).
    Qed.

    (** [ψ @ k -> pF ψ @ k]: the formula now implies the trace-eventually
        (witness position [k]). *)
    Lemma now_F (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (ψ f) k -> (pF ψ f) k.
    Proof.
      intros H. exists k. split. lia. exact H.
    Qed.

    (** [pX ψ @ k -> pF ψ @ k]: the next implies the trace-eventually (witness
        position [S k]). *)
    Lemma X_F (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pX ψ f) k -> (pF ψ f) k.
    Proof.
      intros H. exists (S k). split. lia. exact H.
    Qed.

    (** [pU ψ χ @ k -> pF χ @ k]: the until implies the trace-eventually of the
        right-hand formula (the until witness position). *)
    Lemma U_F (ψ χ : PathFormula) (f : nat -> State) (k : nat) :
      (pU ψ χ f) k -> (pF χ f) k.
    Proof.
      intros H. destruct H as [j [Hkj [Hχj _]]]. exists j. split. exact Hkj.
      exact Hχj.
    Qed.

    (** [χ @ k -> pU ψ χ @ k]: the right-hand formula now implies the until
        (witness position [k], vacuous before). *)
    Lemma now_U (ψ χ : PathFormula) (f : nat -> State) (k : nat) :
      (χ f) k -> (pU ψ χ f) k.
    Proof.
      intros H. exists k. split. lia. split. exact H. intros i Hi. lia.
    Qed.

    (** [pG (ψ /\ χ) @ k <-> pG ψ @ k /\ pG χ @ k]: the trace-always
        distributes over conjunction. *)
    Lemma G_conj (ψ χ : PathFormula) (f : nat -> State) (k : nat) :
      (pG (pand ψ χ) f) k <-> (pG ψ f) k /\ (pG χ f) k.
    Proof.
      distribute_conj.
    Qed.

    (** [pF (ψ \/ χ) @ k <-> pF ψ @ k \/ pF χ @ k]: the trace-eventually
        distributes over disjunction. *)
    Lemma F_disj (ψ χ : PathFormula) (f : nat -> State) (k : nat) :
      (pF (por ψ χ) f) k <-> (pF ψ f) k \/ (pF χ f) k.
    Proof.
      split.
      - intros [j [Hkj Hdisj]]. destruct Hdisj as [Hψ|Hχ].
        + left. exists j. split. exact Hkj. exact Hψ.
        + right. exists j. split. exact Hkj. exact Hχ.
      - intros H. destruct H as [Hψ|Hχ].
        + destruct Hψ as [j [Hkj Hψj]]. exists j. split. exact Hkj.
          left. exact Hψj.
        + destruct Hχ as [j [Hkj Hχj]]. exists j. split. exact Hkj.
          right. exact Hχj.
    Qed.

    (** [pF ψ @ k -> ~ pG ~ψ @ k]: the trace-eventually implies the negation of
        the trace-always of the negation (one-way duality). *)
    Lemma F_not_Gneg (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pF ψ f) k -> ~ (pG (pneg ψ) f) k.
    Proof.
      intros [j [Hkj Hψj]] Hgneg. exact (Hgneg j Hkj Hψj).
    Qed.

    (** [pG ψ @ k -> ~ pF ~ψ @ k]: the trace-always implies the negation of the
        trace-eventually of the negation (one-way duality). *)
    Lemma G_not_Fneg (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pG ψ f) k -> ~ (pF (pneg ψ) f) k.
    Proof.
      intros Hg [j [Hkj Hnegj]]. exact (Hnegj (Hg j Hkj)).
    Qed.

    (**********************************************************************)
    (** ** Bounded path-formula laws (over a fixed path [f] and position [k]) *)

    (** [pBAlways 0 ψ @ k <-> ψ @ k]: the bounded-always with window 0 is the
        formula now. *)
    Lemma pBAlways_0 (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pBAlways 0 ψ f) k <-> (ψ f) k.
    Proof.
      split.
      - intros H. assert (Hcond : k <= k /\ k <= k + 0) by lia.
        exact (H k Hcond).
      - intros H j [Hkj Hjn].
        assert (Hk0 : k + 0 = k) by lia.
        rewrite Hk0 in Hjn.
        assert (Heq : j = k) by lia.
        subst. exact H.
    Qed.

    (** [pBAlways (S n) ψ @ k <-> ψ @ k /\ pBAlways n ψ @ (S k)]: the
        bounded-always with window [S n] splits into the formula now and the
        bounded-always with window [n] at the next position. *)
    Lemma pBAlways_S (n : nat) (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pBAlways (S n) ψ f) k <-> (ψ f) k /\ (pBAlways n ψ f) (S k).
    Proof.
      split.
      - intros H. split.
        + assert (Hcond : k <= k /\ k <= k + S n) by lia. exact (H k Hcond).
        + intros j Hj.
          assert (Hcond : k <= j /\ j <= k + S n) by lia.
          exact (H j Hcond).
      - intros [H0 Hrest] j [Hkj Hjn].
        assert (Hsplit : k = j \/ S k <= j) by lia.
        destruct Hsplit as [Heq | Hlt].
        + subst. exact H0.
        + apply Hrest. split. lia. lia.
    Qed.

    (** [pBEven 0 ψ @ k <-> ψ @ k]: the bounded-eventually with window 0 is the
        formula now. *)
    Lemma pBEven_0 (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pBEven 0 ψ f) k <-> (ψ f) k.
    Proof.
      split.
      - intros [j [[Hkj Hjn] Hψj]].
        assert (Hk0 : k + 0 = k) by lia.
        rewrite Hk0 in Hjn.
        assert (Heq : j = k) by lia.
        subst. exact Hψj.
      - intros H. exists k. split. lia. exact H.
    Qed.

    (** [pBEven (S n) ψ @ k <-> ψ @ k \/ pBEven n ψ @ (S k)]: the
        bounded-eventually with window [S n] splits into the formula now or the
        bounded-eventually with window [n] at the next position. *)
    Lemma pBEven_S_split (n : nat) (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pBEven (S n) ψ f) k <-> (ψ f) k \/ (pBEven n ψ f) (S k).
    Proof.
      split.
      - intros [j [[Hkj Hjn] Hψj]].
        assert (Hsplit : k = j \/ S k <= j) by lia.
        destruct Hsplit as [Heq | Hlt].
        + subst. left. exact Hψj.
        + right. exists j. split. split. lia. lia. exact Hψj.
      - intros H. destruct H as [H0|Hrest].
        + exists k. split. lia. exact H0.
        + destruct Hrest as [j [[Hkj Hjn] Hψj]]. exists j. split. lia.
          exact Hψj.
    Qed.

    (** [pBAlways n ψ @ k -> ~ pBEven n ~ψ @ k]: the bounded-always implies the
        negation of the bounded-eventually of the negation (one-way duality). *)
    Lemma pBAlways_pBEven_duality (n : nat) (ψ : PathFormula) (f : nat -> State) (k : nat) :
      (pBAlways n ψ f) k -> ~ (pBEven n (pneg ψ) f) k.
    Proof.
      intros H [j [[Hkj Hjn] Hnegj]]. exact (Hnegj (H j (conj Hkj Hjn))).
    Qed.

    (** [pBAlways n (ψ /\ χ) @ k <-> pBAlways n ψ @ k /\ pBAlways n χ @ k]: the
        bounded-always distributes over conjunction. *)
    Lemma pBAlways_conj (n : nat) (ψ χ : PathFormula) (f : nat -> State) (k : nat) :
      (pBAlways n (pand ψ χ) f) k <-> (pBAlways n ψ f) k /\ (pBAlways n χ f) k.
    Proof.
      distribute_conj.
    Qed.

    (** [pBUntil 0 ψ χ @ k <-> χ @ k]: the bounded-until with window 0 is the
        right-hand formula now. *)
    Lemma pBUntil_0 (ψ χ : PathFormula) (f : nat -> State) (k : nat) :
      (pBUntil 0 ψ χ f) k <-> (χ f) k.
    Proof.
      split.
      - intros [j [[Hkj Hjn] [Hχj Hψbefore]]].
        assert (Hk0 : k + 0 = k) by lia.
        rewrite Hk0 in Hjn.
        assert (Heq : j = k) by lia.
        subst. exact Hχj.
      - intros H. exists k. split. lia. split. exact H.
        intros i Hi. lia.
    Qed.

    (** [pBUntil (S n) ψ χ @ k <-> χ @ k \/ (ψ @ k /\ pBUntil n ψ χ @ (S k))]:
        the bounded-until with window [S n] splits into the right-hand formula
        now, or the left-hand formula now and the bounded-until with window [n]
        at the next position. *)
    Lemma pBUntil_S (n : nat) (ψ χ : PathFormula) (f : nat -> State) (k : nat) :
      (pBUntil (S n) ψ χ f) k <->
        (χ f) k \/ ((ψ f) k /\ (pBUntil n ψ χ f) (S k)).
    Proof.
      split.
      - intros [j [[Hkj Hjn] [Hχj Hψbefore]]].
        assert (Hsplit : k = j \/ S k <= j) by lia.
        destruct Hsplit as [Heq | Hlt].
        + subst. left. exact Hχj.
        + right. split.
          { assert (Hcond : k <= k /\ k < j) by lia.
            exact (Hψbefore k Hcond). }
          { exists j. split. lia. split. exact Hχj.
            intros i Hi. assert (Hcond2 : k <= i /\ i < j) by lia.
            exact (Hψbefore i Hcond2). }
      - intros H. destruct H as [H0|Hrest].
        + exists k. split. lia. split. exact H0.
          intros i Hi. lia.
        + destruct Hrest as [Hψ0 Hrest'].
          destruct Hrest' as [j [[Hkj Hjn] [Hχj Hψbefore]]].
          exists j. split. lia. split. exact Hχj.
          intros i Hi.
          assert (Hsplit : k = i \/ S k <= i) by lia.
          destruct Hsplit as [Heq | Hlt].
          { subst. exact Hψ0. }
          { assert (Hcond : S k <= i /\ i < j) by lia.
            exact (Hψbefore i Hcond). }
    Qed.

  End CtlStarCore.

  (**************************************************************************)
  (** ** Notation *)

  Declare Scope ctlstar_scope.
  Delimit Scope ctlstar_scope with ctlstars.

  Section CtlStarNotation.
    Variable (State : Type) (step : State -> State -> Prop) (s : State).

    (** The path-quantifier notations bind the state: ['A' ψ] is
        [A State step ψ s] (likewise [E]). The path-formula operators
        ([pX]/[pG]/[pF]/[pU]/[pBAlways]/[pBEven]/[pBUntil]) and [lift] are
        used **by name** (plain application): a single-quote-escaped
        identifier notation for them is either a no-op alias (the unary
        [pX]/[pG]/[pF] take no section variables) or **unparseable** (the
        multi-argument [pU]/[pBAlways]/[pBEven]/[pBUntil] have adjacent term
        holes with no separating symbol — the [Ltl] parse constraint, Rocq
        9.3). The single-quote escape is still needed for [A]/[E] (a bare
        letter is an identifier, not a symbol). *)

    (** The **universal path quantifier** (A): ['A' ψ] is [A State step ψ s]. *)
    Notation "'A' ψ" := (A State step ψ s)
      (at level 80, format "A ψ") : ctlstar_scope.

    (** The **existential path quantifier** (E): ['E' ψ] is [E State step ψ s]. *)
    Notation "'E' ψ" := (E State step ψ s)
      (at level 80, format "E ψ") : ctlstar_scope.
  End CtlStarNotation.
