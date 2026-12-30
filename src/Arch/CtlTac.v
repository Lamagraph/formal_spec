(**
 * CtlTac — proof automation over the [Ctl] law set.
 *
 * This module provides **tactics** for automating the mechanical
 * bookkeeping of CTL goals (the skeleton/residual separation, per D2). It
 * sits directly on [Ctl] (the operator + law + notation layer). It knows
 * **nothing** about any specific transition system (D3): the tactics
 * recognize temporal goal shapes and emit first-order residuals; the
 * residuals are discharged by the caller (or by [ctl_auto]'s cascade)
 * using the hint database [ctl_db] (seeded with the [Ctl] laws) plus
 * consumer-registered lemmas.
 *
 * **The tactics.**
 *  * [ctl_simpl] — normalize the goal: [unfold] the CTL operators to their
 *    core forms, then [cbn].
 *  * [ctl_ax] — recognize an [AX] goal (post-[ctl_simpl]), emit the
 *    [intros s' Hstep] skeleton, leave the [φ s'] residual.
 *  * [ctl_ag] — recognize an [AG] goal, emit the [intros f Hpath n]
 *    skeleton, leave the [φ (f n)] residual.
 *  * [ctl_af] — recognize an [AF] goal, emit the [intros f Hpath] skeleton,
 *    leave the [exists n, φ (f n)] residual.
 *  * [ctl_au] — recognize an [AU] goal, emit the [intros f Hpath] skeleton,
 *    leave the [exists n, ψ (f n) /\ forall m, m < n -> φ (f m)] residual.
 *  * [ctl_ex] / [ctl_eg] / [ctl_ef] / [ctl_eu] — the **existential**
 *    operators: the state/path **witness is content** (the caller supplies
 *    it); the tactic recognizes the unfolded form (post-[ctl_simpl]) and
 *    leaves the goal for the caller (an [idtac] no-op). The [ctl_auto]
 *    cascade omits these four tactics entirely — their witnesses are
 *    content, so there is no mechanical skeleton to emit.
 *  * [ctl_eexists] — for an [exists n : nat, _] residual, try the smallest
 *    witness [n = 0] (a [ctl_auto] cascade helper; closes the trivial
 *    [AF]/[AU] residuals that [eauto] alone cannot).
 *
 * **The key difference from [LtlTac].** CTL quantifies over **paths**
 * (functions [nat -> State]), so the universal-operator residuals
 * ([AG]/[AF]/[AU]) are about an **arbitrary path function** [f] — richer
 * than LTL's [nat]-timeline residuals. The existential-operator witnesses
 * (which path, why it exists) are content the caller supplies.
 *
 * **Design decisions.** Decision numbers are global, not per-file: the
 * absence of a number here (notably D1, D5, and D8) is a gap in the global
 * numbering, not an omission — do not renumber.
 *  * **D2 — Skeleton/residual separation.** Each skeleton tactic recognizes a
 *    temporal goal shape (post-normalization), emits the mechanical skeleton
 *    (intros), and leaves first-order residuals. A tactic that does not
 *    recognize the shape **fails with a message** — it never silently does
 *    nothing (the existential tactics are the exception: their "skeleton" is
 *    just the recognition, and the witness is content, so they [idtac]).
 *  * **D3 — Hint-DB contract.** [ctl_db] is created here and seeded with the
 *    [Ctl] laws. Consumers register their own lemmas. [ctl_auto]'s cascade
 *    uses [eauto with ctl_db].
 *  * **D7 — Recognition form follows the skeleton.** The universal-operator
 *    tactics ([ctl_ax] / [ctl_ag] / [ctl_af] / [ctl_au]) recognize the
 *    **unfolded** core form (post-[ctl_simpl] — their skeletons operate on
 *    the [forall] / [exists] structure). The existential-operator tactics
 *    ([ctl_ex] / [ctl_eg] / [ctl_ef] / [ctl_eu]) also recognize the unfolded
 *    form (their "skeleton" is just the recognition; the witness is content).
 *
 * **Honest limits.** This module is **not** a decision procedure or model
 * checker. It is **not** a substitute for the content: the existential
 * operator's **path witness** (which path, why it exists) is the
 * reachability/progress engineering, untouched. It is weakest for goals whose
 * universal residual needs a non-trivial path argument (the caller discharges
 * it).
 *
 * **Layering.** [CtlTac] sits in the **[Arch] layer**, directly above [Ctl]
 * (the temporal layer it automates). It depends on **no** [Arch] component
 * above [Ctl] — it is a generic automation layer over any [Ctl] goal,
 * reusable by any transition system in the [Arch] layer.
 *
 * **Implementation notes (Rocq 9.3 pitfalls).**
 *  * [cbn] does NOT delta-unfold constants applied to lambdas — so
 *    [ctl_simpl] uses [unfold] (driven by a [repeat match]), not bare [cbn].
 *    Multi-constant [unfold] is a syntax error in Rocq 9.3, hence the
 *    [repeat match] + single-[unfold] structure.
 *  * [Create HintDb] is one word; [eauto with <db>] takes databases.
 *  * The [Ctl] operators are section-dependent (defined in [Ctl]'s
 *    [CtlCore] section with [State] / [step] as variables); after the section
 *    closes they carry [State] / [step] as leading binders, so [unfold AX]
 *    and the [context [AX _ _ _ _]] patterns work on the 4-arg (unary) /
 *    5-arg (binary) applied forms.
 *)

Require Import LamaGraph.Arch.Ctl.
Require Import Stdlib.micromega.Lia.

 (**************************************************************************)
 (** ** The [ctl_db] hint database *)

  (** The [ctl_db] hint database: the [Ctl] laws, registered for [eauto with
      ctl_db] ([ctl_auto]'s cascade). Consumers register their own lemmas.
      [Create HintDb] is one word in Rocq 9.3; [eauto with <db>] (not
      [using]) takes databases. *)
  Create HintDb ctl_db.
  Hint Resolve AX_EX_duality EX_AX_duality AG_EF_duality EF_AG_duality
    AF_EG_duality EG_AF_duality AG_conj AX_conj EF_disj EX_disj
    AG_impl_AF AF_now AU_impl_AF AU_now EU_impl_EF : ctl_db.

 (**************************************************************************)
 (** ** The skeleton tactics *)

  (** [ctl_simpl] — normalize the goal: [unfold] the CTL operators to their
      core forms, then [cbn] (to clean up beta-redexes). After [ctl_simpl],
      the goal's temporal structure is visible to the skeleton recognizers.
      **Why [unfold], not bare [cbn]:** in Rocq 9.3, [cbn] does NOT
      delta-unfold constants applied to lambdas; [unfold] is purely
      syntactic and works regardless of the argument. The [repeat match] +
      single-[unfold] structure is required because multi-constant [unfold]
      is a syntax error in Rocq 9.3. The [context [Op _ …]] form matches
      [Op] anywhere in the conclusion (handling nested operators); the
      [repeat] terminates because each [unfold Op] removes all conclusion
      occurrences of [Op]. The unary operators take 4 args ([State], [step],
      [φ], [s]); the binary (until) operators take 5 ([State], [step], [φ],
      [ψ], [s]). *)
  Ltac ctl_simpl :=
    repeat match goal with
    | |- context [AX _ _ _ _]     => unfold AX
    | |- context [EX _ _ _ _]     => unfold EX
    | |- context [AG _ _ _ _]     => unfold AG
    | |- context [EG _ _ _ _]     => unfold EG
    | |- context [AF _ _ _ _]     => unfold AF
    | |- context [EF _ _ _ _]     => unfold EF
    | |- context [AU _ _ _ _ _]   => unfold AU
    | |- context [EU _ _ _ _ _]   => unfold EU
    end;
    cbn.

  (** [ctl_ax] — recognize an [AX] goal and emit the [intros] skeleton.
      Recognition (post-[ctl_simpl]): [|- forall s', step _ s' -> ?body].
      Skeleton: [intros s' Hstep]. Residual: [?body] with [Hstep : step _
      s'] (the caller discharges it). Fails with a message on a non-matching
      shape (D2). *)
  Ltac ctl_ax :=
    ctl_simpl;
    match goal with
    | |- forall s', ?rel _ s' -> ?body => intros s' Hstep
    | _ => fail 1 "ctl_ax: goal is not of the form 'forall s', step _ s' -> _'"
    end.

  (** [ctl_ag] — recognize an [AG] goal and emit the [intros] skeleton.
      Recognition (post-[ctl_simpl]): [|- forall f, path _ _ _ f -> forall n,
      ?body]. Skeleton: [intros f Hpath n]. Residual: [?body] with [Hpath :
      path _ _ _ f] (the caller discharges it — for a trivial predicate like
      [fun s' => s' = s'], by [reflexivity]). Fails with a message on a
      non-matching shape (D2). *)
  Ltac ctl_ag :=
    ctl_simpl;
    match goal with
    | |- forall f, path _ _ _ f -> forall n, ?body => intros f Hpath n
    | _ => fail 1 "ctl_ag: goal is not of the form 'forall f, path _ _ _ f -> forall n, _'"
    end.

  (** [ctl_af] — recognize an [AF] goal and emit the [intros] skeleton.
      Recognition (post-[ctl_simpl]): [|- forall f, path _ _ _ f -> exists n,
      ?body]. Skeleton: [intros f Hpath]. Residual: [exists n, ?body] with
      [Hpath : path _ _ _ f] (the caller supplies the witness [n]). Fails
      with a message on a non-matching shape (D2). *)
  Ltac ctl_af :=
    ctl_simpl;
    match goal with
    | |- forall f, path _ _ _ f -> exists n, ?body => intros f Hpath
    | _ => fail 1 "ctl_af: goal is not of the form 'forall f, path _ _ _ f -> exists n, _'"
    end.

  (** [ctl_au] — recognize an [AU] goal and emit the [intros] skeleton.
      Recognition (post-[ctl_simpl]): [|- forall f, path _ _ _ f -> exists n,
      ?b1 /\ forall m, m < n -> ?b2]. Skeleton: [intros f Hpath]. Residual:
      [exists n, ?b1 /\ forall m, m < n -> ?b2] with [Hpath : path _ _ _ f]
      (the caller supplies the witness [n]). Fails with a message on a
      non-matching shape (D2). *)
  Ltac ctl_au :=
    ctl_simpl;
    match goal with
    | |- forall f, path _ _ _ f -> exists n, ?b1 /\ forall m, m < n -> ?b2 => intros f Hpath
    | _ => fail 1 "ctl_au: goal is not of the form 'forall f, path _ _ _ f -> exists n, _'"
    end.

  (** [ctl_ex] — recognize an [EX] goal. The state **witness is content**
      (the caller supplies it); the tactic recognizes the unfolded form and
      leaves the goal unchanged ([idtac] no-op). Fails with a message on a
      non-matching shape (D2). *)
  Ltac ctl_ex :=
    ctl_simpl;
    match goal with
    | |- exists s', ?rel _ s' /\ ?body =>
        idtac "ctl_ex: witness is content; leaving goal for the caller"
    | _ => fail 1 "ctl_ex: goal is not of the form 'exists s', step _ s' /\\ _'"
    end.

  (** [ctl_eg] — recognize an [EG] goal. The path **witness is content**
      (the caller supplies it); the tactic recognizes the unfolded form and
      leaves the goal unchanged ([idtac] no-op). Fails with a message on a
      non-matching shape (D2). *)
  Ltac ctl_eg :=
    ctl_simpl;
    match goal with
    | |- exists f, path _ _ _ f /\ forall n, ?body =>
        idtac "ctl_eg: path witness is content; leaving goal for the caller"
    | _ => fail 1 "ctl_eg: goal is not of the form 'exists f, path _ _ _ f /\\ forall n, _'"
    end.

  (** [ctl_ef] — recognize an [EF] goal. The path **witness is content**
      (the caller supplies it); the tactic recognizes the unfolded form and
      leaves the goal unchanged ([idtac] no-op). Fails with a message on a
      non-matching shape (D2). *)
  Ltac ctl_ef :=
    ctl_simpl;
    match goal with
    | |- exists f, path _ _ _ f /\ exists n, ?body =>
        idtac "ctl_ef: path witness is content; leaving goal for the caller"
    | _ => fail 1 "ctl_ef: goal is not of the form 'exists f, path _ _ _ f /\\ exists n, _'"
    end.

  (** [ctl_eu] — recognize an [EU] goal. The path **witness is content**
      (the caller supplies it); the tactic recognizes the unfolded form and
      leaves the goal unchanged ([idtac] no-op). Fails with a message on a
      non-matching shape (D2). *)
  Ltac ctl_eu :=
    ctl_simpl;
    match goal with
    | |- exists f, path _ _ _ f /\ exists n, ?b1 /\ forall m, m < n -> ?b2 =>
        idtac "ctl_eu: path witness is content; leaving goal for the caller"
    | _ => fail 1 "ctl_eu: goal is not of the form 'exists f, path _ _ _ f /\\ exists n, _'"
    end.

 (**************************************************************************)
 (** ** The [ctl_auto] cascade driver *)

  (** [ctl_eexists] — for an [exists n : nat, ?body] residual, try the
      smallest witness [n = 0] and discharge the residual [?body[0/n]] via
      [eauto with ctl_db]. This closes the trivial [AF]/[AU] residuals
      ([exists n, True], [exists n, True /\ forall m, m < n -> True]) that
      [eauto] alone cannot (it finds no witness for [n]). Backtracks (the
      [eexists 0] is undone) if the residual is not closed, so the cascade
      tries the next branch on the original goal. A [ctl_auto] cascade
      helper. *)
  Ltac ctl_eexists :=
    match goal with
    | |- exists n : nat, ?body => eexists 0; (cbn; eauto with ctl_db)
    end.

  (** [ctl_auto] — the cascade driver (the entry point for CTL proof
      automation). Structure: [repeat first [ … ]] — the residual cascade:
      [assumption] / [lia] first (close goals already in context before any
      skeleton work); then [ctl_simpl; first [ ctl_au | ctl_af | ctl_ag |
      ctl_ax ]] — the **unfolded**-form skeletons, grouped so [ctl_simpl]
      backtracks as a unit when the skeleton fails; [ctl_au] before [ctl_af]
      before [ctl_ag] (most-specific-first: the [AU] shape [exists n, ?b1 /\
      forall m, m < n -> ?b2] is a subset of the [AF] shape [exists n,
      ?body], which is disjoint from the [AG] shape [forall n, ?body]; [ctl_ax]
      is the [forall s', ?rel _ s' -> _] shape, disjoint from the path shapes);
      then [ctl_eexists] — for an [exists n : nat, ?body] residual, try the
      smallest witness [n = 0] (closes the trivial [AF]/[AU] residuals that
      [eauto] alone cannot); then [(cbn; eauto with ctl_db)] /
      [(eauto with ctl_db)] — the residual discharge (closes trivial residuals
      like [s' = s'] / [True] and law-consequence residuals via the [ctl_db]
      hints).
      **Termination:** every branch either closes the goal, strictly reduces
      the temporal structure (intros / unfold), or fails — no no-op branch
      (the existential tactics are not in the cascade; their witnesses are
      content the caller supplies), so the [repeat] cannot spin. *)
  Ltac ctl_auto :=
    repeat first
    [ assumption
    | lia
    | ctl_simpl; first [ ctl_au | ctl_af | ctl_ag | ctl_ax ]
    | ctl_eexists
    | (cbn; eauto with ctl_db)
    | (eauto with ctl_db)
    ].
