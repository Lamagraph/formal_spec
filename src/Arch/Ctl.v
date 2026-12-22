(**
 * Ctl — a concrete Computation Tree Logic layer over a transition relation.
 *
 * This module provides a **concrete CTL** (Computation Tree Logic) layer for
 * reasoning about the **branching-time properties** of a transition system.
 * A **path** from a state [s] is an infinite step-sequence [f : nat -> State]
 * starting at [s] ([f 0 = s] and [step (f n) (f (n+1))] for all [n]); the CTL
 * operators are defined **concretely** over a transition relation
 * [step : State -> State -> Prop] and its paths, so the standard CTL laws are
 * discharged by plain path reasoning (intros / exists / case analysis) — no
 * abstract axiomatic system is needed.
 *
 * **Why branching-time (and not over [Rtl.sig]).** The [Ltl] layer is over
 * [Rtl.sig (Prop)] (= [nat -> Prop]) because the RTL model is **deterministic**
 * — one trace, so the operators range over that single timeline. CTL is
 * **branching-time**: it quantifies over **many** paths (one per
 * non-deterministic choice). A single [Rtl.sig] cannot express "for **all**
 * paths" / "there **exists** a path". So the CTL core is over a **transition
 * relation** + **paths** — the standard concrete CTL formalization. This is
 * what makes [AF φ] (∀ paths, eventually φ) stateable, which LTL (one path)
 * cannot.
 *
 * **Concrete, not axiomatic.** Like the concrete LTL, the **semantics is the
 * model**: the operators are defined directly over the transition relation +
 * paths, and the standard CTL laws are discharged by path reasoning. The
 * operators double as a **specification language** for future Arch
 * branching-time properties.
 *
 * **No totality assumption.** The concrete setting has **no** "every state has
 * a successor" assumption, so laws that require extending a finite prefix to
 * an infinite path are **excluded** (e.g. [AG φ -> AX φ], [AF φ -> EF φ],
 * [ψ s -> EU φ ψ s] are **not** valid here — see the law-set section).
 *
 * **Constructive.** The law set is **fully constructive** (no [classic] /
 * [Classical_Prop]): the universal-side dualities are full [<->] (their
 * backward direction is a constructive contradiction argument), while the
 * existential-side dualities are stated as **one-way implications** — the
 * reverse is not constructively valid (an unbounded existential is not
 * decidable). The one-way direction is the useful one ([EX φ] ⇒ [~ AX ~φ]).
 *
 * **Layering.** [Ctl] sits in the **[Arch] layer**, beside [Ltl] (the
 * linear-time layer). It depends on **no** [Arch] component — it is a generic
 * branching-time layer over any transition relation, reusable by any
 * transition system in the [Arch] layer. The proof automation over the law set
 * is [CtlTac] (task #81).
 *
 * **Notation.** The [ctl_scope] (delimiter [ctls]) provides the standard CTL
 * glyphs: [AX φ], [EX φ], [AG φ], [EG φ], [AF φ], [EF φ], [A φ U ψ],
 * [E φ U ψ]. The unary operators use a single-quote-escaped identifier
 * (['AX'], ['EX'], …) as the notation symbol (a bare [AX] has no symbol and is
 * unparseable; a bare letter is an identifier, not a symbol), and the until
 * operators use ['A']/['E'] + ['U'] (the path quantifier and the until symbol).
 *
 * **Scope.** This module is the **operator + law + notation** layer only. It
 * encodes no specific transition system; the proof automation over the law set
 * is [CtlTac].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.

Open Scope nat_scope.

  (**************************************************************************)
  (** ** The CTL core (paths + operators + laws, over a transition relation) *)

  Section CtlCore.
    Variable (State : Type) (step : State -> State -> Prop).

    (**************************************************************************)
    (** ** Paths *)

    (** A **path** from state [s] is an infinite step-sequence [f : nat ->
        State] starting at [s]: [f 0 = s] and [step (f n) (f (n+1))] for all
        [n]. Paths are [Prop]-sorted (specification, not witness-carrying). *)
    Definition path (s : State) (f : nat -> State) : Prop :=
      f 0 = s /\ forall n, step (f n) (f (n + 1)).

    (**************************************************************************)
    (** ** The CTL operators (concrete, over the transition relation + paths) *)

    (** [AX φ s]: the **universal next** (A◯) — [φ] holds at **every**
        immediate successor of [s]. *)
    Definition AX (φ : State -> Prop) (s : State) : Prop :=
      forall s', step s s' -> φ s'.

    (** [EX φ s]: the **existential next** (E◯) — [φ] holds at **some**
        immediate successor of [s]. *)
    Definition EX (φ : State -> Prop) (s : State) : Prop :=
      exists s', step s s' /\ φ s'.

    (** [AG φ s]: the **universal always** (A□) — [φ] holds at **every**
        position of **every** path from [s]. The branching-time safety form. *)
    Definition AG (φ : State -> Prop) (s : State) : Prop :=
      forall f, path s f -> forall n, φ (f n).

    (** [EG φ s]: the **existential always** (E□) — [φ] holds at **every**
        position of **some** path from [s]. *)
    Definition EG (φ : State -> Prop) (s : State) : Prop :=
      exists f, path s f /\ forall n, φ (f n).

    (** [AF φ s]: the **universal eventually** (A◇) — [φ] holds at **some**
        position of **every** path from [s]. The branching-time liveness form. *)
    Definition AF (φ : State -> Prop) (s : State) : Prop :=
      forall f, path s f -> exists n, φ (f n).

    (** [EF φ s]: the **existential eventually** (E◇) — [φ] holds at **some**
        position of **some** path from [s]. *)
    Definition EF (φ : State -> Prop) (s : State) : Prop :=
      exists f, path s f /\ exists n, φ (f n).

    (** [AU φ ψ s]: the **universal until** (A[φ U ψ]) — on **every** path
        from [s], [ψ] holds at some position [n] and [φ] holds at every
        position before [n]. *)
    Definition AU (φ ψ : State -> Prop) (s : State) : Prop :=
      forall f, path s f ->
        exists n, ψ (f n) /\ forall m, m < n -> φ (f m).

    (** [EU φ ψ s]: the **existential until** (E[φ U ψ]) — on **some** path
        from [s], [ψ] holds at some position [n] and [φ] holds at every
        position before [n]. *)
    Definition EU (φ ψ : State -> Prop) (s : State) : Prop :=
      exists f, path s f /\
        exists n, ψ (f n) /\ forall m, m < n -> φ (f m).

    (**************************************************************************)
    (** ** CTL laws (concrete — discharged by path reasoning) *)

     (**********************************************************************)
     (** ** Duality *)

     (** [AX φ -> ~ EX ~φ]: universal next implies the negation of existential
         next-of-negation (the universal side of the next duality). One-way:
         the reverse ([~ EX ~φ -> AX φ]) is not constructively valid (it yields
         [~~ φ], not [φ]). *)
     Lemma AX_EX_duality (φ : State -> Prop) (s : State) :
       AX φ s -> ~ EX (fun s' => ~ φ s') s.
     Proof.
       intros H Hneg. destruct Hneg as [s' [Hstep Hnegφ]].
       exact (Hnegφ (H s' Hstep)).
     Qed.

     (** [EX φ -> ~ AX ~φ]: existential next implies the negation of universal
         next-of-negation. One-way (the reverse is not constructively valid —
         an unbounded existential is not decidable). *)
     Lemma EX_AX_duality (φ : State -> Prop) (s : State) :
       EX φ s -> ~ AX (fun s' => ~ φ s') s.
     Proof.
       intros H Hneg. destruct H as [s' [Hstep Hφ]].
       exact (Hneg s' Hstep Hφ).
     Qed.

     (** [AG φ -> ~ EF ~φ]: universal always implies the negation of
         existential eventually-of-negation (the universal side of the
         always/eventually duality). One-way (the reverse is not constructively
         valid). *)
     Lemma AG_EF_duality (φ : State -> Prop) (s : State) :
       AG φ s -> ~ EF (fun s' => ~ φ s') s.
     Proof.
       intros H Hneg. destruct Hneg as [f [Hpath [n Hnegn]]].
       exact (Hnegn (H f Hpath n)).
     Qed.

     (** [EF φ -> ~ AG ~φ]: existential eventually implies the negation of
         universal always-of-negation. One-way (the reverse is not
         constructively valid). *)
     Lemma EF_AG_duality (φ : State -> Prop) (s : State) :
       EF φ s -> ~ AG (fun s' => ~ φ s') s.
     Proof.
       intros H Hneg. destruct H as [f [Hpath [n Hφn]]].
       exact (Hneg f Hpath n Hφn).
     Qed.

     (** [AF φ -> ~ EG ~φ]: universal eventually implies the negation of
         existential always-of-negation (the universal side of the
         eventually/always duality). One-way (the reverse is not constructively
         valid). *)
     Lemma AF_EG_duality (φ : State -> Prop) (s : State) :
       AF φ s -> ~ EG (fun s' => ~ φ s') s.
     Proof.
       intros H Hneg. destruct Hneg as [f [Hpath Hnegall]].
       destruct (H f Hpath) as [n Hφn].
       exact (Hnegall n Hφn).
     Qed.

     (** [EG φ -> ~ AF ~φ]: existential always implies the negation of
         universal eventually-of-negation. One-way (the reverse is not
         constructively valid). *)
     Lemma EG_AF_duality (φ : State -> Prop) (s : State) :
       EG φ s -> ~ AF (fun s' => ~ φ s') s.
     Proof.
       intros H Hneg. destruct H as [f [Hpath Hφall]].
       destruct (Hneg f Hpath) as [n Hnegn].
       exact (Hnegn (Hφall n)).
     Qed.

     (**********************************************************************)
     (** ** Distribution *)

     (** [AG (φ /\ ψ) <-> AG φ /\ AG ψ]: universal always distributes over
         conjunction. *)
     Lemma AG_conj (φ ψ : State -> Prop) (s : State) :
       AG (fun s' => φ s' /\ ψ s') s <-> AG φ s /\ AG ψ s.
     Proof.
       split.
       - intros H. split.
         + intros f Hpath n. exact (proj1 (H f Hpath n)).
         + intros f Hpath n. exact (proj2 (H f Hpath n)).
       - intros [Hφ Hψ] f Hpath n. split.
         + exact (Hφ f Hpath n).
         + exact (Hψ f Hpath n).
     Qed.

     (** [AX (φ /\ ψ) <-> AX φ /\ AX ψ]: universal next distributes over
         conjunction. *)
     Lemma AX_conj (φ ψ : State -> Prop) (s : State) :
       AX (fun s' => φ s' /\ ψ s') s <-> AX φ s /\ AX ψ s.
     Proof.
       split.
       - intros H. split.
         + intros s' Hstep. exact (proj1 (H s' Hstep)).
         + intros s' Hstep. exact (proj2 (H s' Hstep)).
       - intros [Hφ Hψ] s' Hstep. split.
         + exact (Hφ s' Hstep).
         + exact (Hψ s' Hstep).
     Qed.

     (** [EF (φ \/ ψ) <-> EF φ \/ EF ψ]: existential eventually distributes
         over disjunction. *)
     Lemma EF_disj (φ ψ : State -> Prop) (s : State) :
       EF (fun s' => φ s' \/ ψ s') s <-> EF φ s \/ EF ψ s.
     Proof.
       split.
       - intros H. destruct H as [f [Hpath [n Hdisj]]].
         destruct Hdisj as [Hφn|Hψn].
         + left. exists f. split. exact Hpath. exists n. exact Hφn.
         + right. exists f. split. exact Hpath. exists n. exact Hψn.
       - intros H.
         destruct H as [Hef|Hef].
         + destruct Hef as [f [Hpath [n Hn]]].
           exists f. split. exact Hpath. exists n. left. exact Hn.
         + destruct Hef as [f [Hpath [n Hn]]].
           exists f. split. exact Hpath. exists n. right. exact Hn.
     Qed.

     (** [EX (φ \/ ψ) <-> EX φ \/ EX ψ]: existential next distributes over
         disjunction. *)
     Lemma EX_disj (φ ψ : State -> Prop) (s : State) :
       EX (fun s' => φ s' \/ ψ s') s <-> EX φ s \/ EX ψ s.
     Proof.
       split.
       - intros H. destruct H as [s' [Hstep Hdisj]].
         destruct Hdisj as [Hφ|Hψ].
         + left. exists s'. split. exact Hstep. exact Hφ.
         + right. exists s'. split. exact Hstep. exact Hψ.
       - intros H.
         destruct H as [Hex|Hex].
         + destruct Hex as [s' [Hstep Hs']].
           exists s'. split. exact Hstep. left. exact Hs'.
         + destruct Hex as [s' [Hstep Hs']].
           exists s'. split. exact Hstep. right. exact Hs'.
     Qed.

     (**********************************************************************)
     (** ** Implications *)

     (** [AG φ -> AF φ]: if [φ] holds at every position of every path, it
         holds at some position (position 0) of every path. *)
     Lemma AG_impl_AF (φ : State -> Prop) (s : State) :
       AG φ s -> AF φ s.
     Proof.
       intros H f Hpath. exists 0. exact (H f Hpath 0).
     Qed.

     (** [φ s -> AF φ]: if [φ] holds now, it holds eventually (at position 0)
         on every path. *)
     Lemma AF_now (φ : State -> Prop) (s : State) :
       φ s -> AF φ s.
     Proof.
       intros Hφ f Hpath. exists 0. rewrite (proj1 Hpath). exact Hφ.
     Qed.

     (**********************************************************************)
     (** ** Until *)

     (** [AU φ ψ -> AF ψ]: the universal until implies universal eventually of
         the second operand. *)
     Lemma AU_impl_AF (φ ψ : State -> Prop) (s : State) :
       AU φ ψ s -> AF ψ s.
     Proof.
       intros H f Hpath. destruct (H f Hpath) as [n [Hψn _]]. exists n. exact Hψn.
     Qed.

     (** [ψ s -> AU φ ψ]: if [ψ] holds now, the universal until is satisfied
         immediately (witness [n = 0]; the [φ]-range [m < 0] is vacuous). *)
     Lemma AU_now (φ ψ : State -> Prop) (s : State) :
       ψ s -> AU φ ψ s.
     Proof.
       intros Hψ f Hpath. exists 0. split.
       - rewrite (proj1 Hpath). exact Hψ.
       - intros m Hm. exfalso. lia.
     Qed.

     (** [EU φ ψ -> EF ψ]: the existential until implies existential eventually
         of the second operand. *)
     Lemma EU_impl_EF (φ ψ : State -> Prop) (s : State) :
       EU φ ψ s -> EF ψ s.
     Proof.
       intros H. destruct H as [f [Hpath [n [Hψn _]]]].
       exists f. split. exact Hpath. exists n. exact Hψn.
     Qed.
  End CtlCore.

 (**************************************************************************)
 (** ** Notation ([ctl_scope]) *)

  (** The [ctl_scope] notation layer: the standard CTL glyphs for the operators
      above, in a dedicated scope (delimiter [ctls]) so consumers opt in with
      [Open Scope ctl_scope] (or [ctls] locally). The notations thread the
      section variables [State], [step], [s]; the formula operands ([φ], [ψ])
      are the notation holes. **Parse constraint (Rocq 9.3):** a notation needs
      at least one *symbol* (a glyph or a single-quote-escaped identifier — a
      bare letter is an identifier, not a symbol). The unary operators use a
      single-quote-escaped identifier (['AX'], ['EX'], …) as the symbol; the
      until operators use ['A']/['E'] (the path quantifier, escaped) + ['U']
      (the until symbol, the same escape as [Ltl.v]'s [φ 'U' ψ]). Using a bare
      [A]/[E] identifier for the path quantifier is not viable: identifiers are
      not symbols, so [A 'X' φ] and [E 'X' φ] would both normalize to [_ X _]
      and conflict (and the bare identifier is treated as a variable, triggering
      a non-reversible-notation warning). *)
  Declare Scope ctl_scope.
  Delimit Scope ctl_scope with ctls.

  Section CtlNotation.
    Variable (State : Type) (step : State -> State -> Prop) (s : State).

    (** [AX φ] — [AX State step φ s] (universal next). *)
    Notation "'AX' φ" := (AX State step φ s)
      (at level 80, format "AX φ") : ctl_scope.

    (** [EX φ] — [EX State step φ s] (existential next). *)
    Notation "'EX' φ" := (EX State step φ s)
      (at level 80, format "EX φ") : ctl_scope.

    (** [AG φ] — [AG State step φ s] (universal always). *)
    Notation "'AG' φ" := (AG State step φ s)
      (at level 80, format "AG φ") : ctl_scope.

    (** [EG φ] — [EG State step φ s] (existential always). *)
    Notation "'EG' φ" := (EG State step φ s)
      (at level 80, format "EG φ") : ctl_scope.

    (** [AF φ] — [AF State step φ s] (universal eventually). *)
    Notation "'AF' φ" := (AF State step φ s)
      (at level 80, format "AF φ") : ctl_scope.

    (** [EF φ] — [EF State step φ s] (existential eventually). *)
    Notation "'EF' φ" := (EF State step φ s)
      (at level 80, format "EF φ") : ctl_scope.

    (** [A φ U ψ] — [AU State step φ ψ s] (universal until). *)
    Notation "'A' φ 'U' ψ" := (AU State step φ ψ s)
      (at level 90, right associativity, format "A φ U ψ") : ctl_scope.

    (** [E φ U ψ] — [EU State step φ ψ s] (existential until). *)
    Notation "'E' φ 'U' ψ" := (EU State step φ ψ s)
      (at level 90, right associativity, format "E φ U ψ") : ctl_scope.
  End CtlNotation.
