(**
 * CtlStarTac — proof automation over the [CtlStar] law set.
 *
 * This module provides **tactics** for automating the mechanical
 * bookkeeping of CTL* goals (the skeleton/residual separation, per D2). It
 * sits directly on [CtlStar] (the operator + law + notation layer). It knows
 * **nothing** about any specific transition system (D3): the tactics
 * recognize temporal goal shapes and emit first-order residuals; the
 * residuals are discharged by the caller (or by [ctlstar_auto]'s cascade)
 * using the hint database [ctlstar_db] (seeded with the [CtlStar] laws)
 * plus consumer-registered lemmas.
 *
 * **The two-level structure.** CTL* has two levels, and the tactics operate
 * at both:
 *  * **Level 1 — path quantifier** ([A]/[E] over paths): [ctlstar_a] /
 *    [ctlstar_e].
 *  * **Level 2 — path formula** ([pX]/[pG]/[pF]/[pU] + the bounded
 *    [pBAlways]/[pBEven]/[pBUntil] over positions): [ctlstar_g] /
 *    [ctlstar_pbalways] (the universal operators) and [ctlstar_eexists]
 *    (the existential operators' position residuals).
 *
 * **The tactics.**
 *  * [ctlstar_simpl] — normalize the goal: [unfold] the CTL* operators to
 *    their core forms, then [cbn].
 *  * [ctlstar_a] — recognize an [A] goal (post-[ctlstar_simpl]), emit the
 *    [intros f Hpath] skeleton, leave the path-formula residual (at position
 *    0).
 *  * [ctlstar_e] — recognize an [E] goal. The path **witness is content**
 *    (the caller supplies it); the tactic recognizes the unfolded form and
 *    leaves the goal unchanged ([idtac] no-op).
 *  * [ctlstar_g] — recognize a [pG] residual (post-[ctlstar_simpl]), emit
 *    the [intros j Hj] skeleton, leave the [ψ f j] residual.
 *  * [ctlstar_pbalways] — recognize a [pBAlways] residual (post-
 *    [ctlstar_simpl]), emit the [intros j Hj] skeleton, leave the [ψ f j]
 *    residual (with [Hj : k <= j /\ j <= k + n]).
 *  * [ctlstar_eexists] — for an [exists j : nat, _] residual (left by the
 *    existential path-formula operators [pF]/[pU]/[pBEven]/[pBUntil]), try
 *    the smallest witness [j = 0] and discharge the residual via [eauto with
 *    ctlstar_db] (closes the trivial residuals that [eauto] alone cannot
 *    witness).
 *
 * **The key difference from [CtlTac].** [CtlTac] operates at a single level
 * (the CTL state operators). [CtlStarTac] operates at **two levels**: the
 * path quantifier ([A]/[E]) and the path formula ([pG]/[pBAlways]/…). A
 * typical goal is discharged by a level-1 tactic ([ctlstar_a]) followed by a
 * level-2 tactic ([ctlstar_g] / [ctlstar_pbalways] / [ctlstar_eexists]).
 *
 * **Design decisions.** Decision numbers are global, not per-file: the
 * absence of a number here (notably D1, D5, and D8) is a gap in the global
 * numbering, not an omission — do not renumber.
 *  * **D2 — Skeleton/residual separation.** Each skeleton tactic recognizes a
 *    temporal goal shape (post-normalization), emits the mechanical skeleton
 *    (intros), and leaves first-order residuals. A tactic that does not
 *    recognize the shape **fails with a message** — it never silently does
 *    nothing (the existential path-quantifier tactic [ctlstar_e] is the
 *    exception: its "skeleton" is just the recognition, and the path witness
 *    is content, so it [idtac]).
 *  * **D3 — Hint-DB contract.** [ctlstar_db] is created here and seeded with
 *    the [CtlStar] laws. Consumers register their own lemmas. [ctlstar_auto]'s
 *    cascade uses [eauto with ctlstar_db].
 *  * **D7 — Recognition form follows the skeleton.** The tactics recognize
 *    the **unfolded** core form (post-[ctlstar_simpl]) — their skeletons
 *    operate on the [forall] / [exists] structure.
 *
 * **Honest limits.** This module is **not** a decision procedure or model
 * checker. It is **not** a substitute for the content: the existential
 * path-quantifier's **path witness** (which path, why it exists) is the
 * reachability/progress engineering, untouched. It is weakest for goals whose
 * residual needs a non-trivial path or position argument (the caller
 * discharges it).
 *
 * **Layering.** [CtlStarTac] sits in the **[Arch] layer**, directly above
 * [CtlStar] (the temporal layer it automates). It depends on **no** [Arch]
 * component above [CtlStar] — it is a generic automation layer over any
 * [CtlStar] goal, reusable by any transition system in the [Arch] layer.
 *
 * **Implementation notes (Rocq 9.3 pitfalls).**
 *  * [cbn] does NOT delta-unfold constants applied to lambdas — so
 *    [ctlstar_simpl] uses [unfold] (driven by a [repeat match]), not bare
 *    [cbn]. Multi-constant [unfold] is a syntax error in Rocq 9.3, hence the
 *    [repeat match] + single-[unfold] structure.
 *  * [Create HintDb] is one word; [eauto with <db>] takes databases.
 *  * The [CtlStar] operators are section-dependent (defined in [CtlStar]'s
 *    [CtlStarCore] section with [State] / [step] as variables); after the
 *    section closes they carry their **used** section variables as leading
 *    binders: the path quantifiers [A]/[E] carry [State] / [step] (their
 *    bodies use [step] via [path]), while the path-formula operators carry
 *    only [State] (their bodies don't use [step]). So [unfold A] and the
 *    [context [A _ _ _ _]] patterns work on the applied forms.
 *)

Require Import LamaGraph.Arch.CtlStar.
Require Import LamaGraph.Arch.Ctl.
Require Import Stdlib.micromega.Lia.

  (**************************************************************************)
  (** ** The [ctlstar_db] hint database *)

  (** The [ctlstar_db] hint database: the [CtlStar] laws, registered for
      [eauto with ctlstar_db] ([ctlstar_auto]'s cascade). Consumers
      register their own lemmas. [Create HintDb] is one word in Rocq 9.3;
      [eauto with <db>] (not [using]) takes databases.
      **28 of the 29 laws** are registered: 8 embedding, 2 duality, 2
      distribution, 8 LTL path-formula, 8 bounded. [G_now] is **excluded**:
      its conclusion is a bare variable application [ψ f k] with no rigid
      constant anchor, which Rocq 9.3 cannot register as a hint ("cannot be
      used as a hint" — verified: a rigid conclusion like [pG ψ f k] registers
      fine; the proof style is irrelevant). It is still available by name for
      manual use. *)
  Create HintDb ctlstar_db.
  Hint Resolve emb_AG emb_AF emb_AU emb_AX_fwd emb_EG emb_EF emb_EX_fwd emb_EU
    A_E_duality E_A_duality A_conj E_disj
    now_F X_F U_F now_U G_conj F_disj F_not_Gneg G_not_Fneg
    pBAlways_0 pBAlways_S pBEven_0 pBEven_S_split pBAlways_pBEven_duality
    pBAlways_conj pBUntil_0 pBUntil_S : ctlstar_db.

  (**************************************************************************)
  (** ** The skeleton tactics *)

  (** [ctlstar_simpl] — normalize the goal: [unfold] the CTL* operators to
      their core forms, then [cbn] (to clean up beta-redexes). After
      [ctlstar_simpl], the goal's temporal structure is visible to the
      skeleton recognizers. **Why [unfold], not bare [cbn]:** in Rocq 9.3,
      [cbn] does NOT delta-unfold constants applied to lambdas; [unfold] is
      purely syntactic and works regardless of the argument. The [repeat
      match] + single-[unfold] structure is required because multi-constant
      [unfold] is a syntax error in Rocq 9.3. The [context [Op _ …]] form
      matches [Op] anywhere in the conclusion (handling nested operators);
      the [repeat] terminates because each [unfold Op] removes all conclusion
      occurrences of [Op]. The path quantifiers [A]/[E] take 4 args
      ([State], [step], [ψ], [s]); the unary path-formula operators
      ([pX]/[pG]/[pF]) take 2 ([State], [ψ]); the binary ([pU]) takes 3
      ([State], [ψ], [χ]); the bounded unary ([pBAlways]/[pBEven]) take 3
      ([State], [n], [ψ]); the bounded binary ([pBUntil]) takes 4 ([State],
      [n], [ψ], [χ]). The path-formula operators do **not** carry [step] as a
      leading binder (their bodies don't use it — only [State]); only the path
      quantifiers [A]/[E] do (via [path]). [pX]/[pU]/[pBUntil] delegate to
      [Ltl.Next]/[Ltl.Until]/[Ltl.BUntil] (trace operators, [Rtl.sig Prop ->
      …]), which are **also** unfolded — [cbn] does not delta-reduce them when
      applied to lambdas, so without the explicit [unfold] the [pX]/[pU]/
      [pBUntil] residuals stay in the [Ltl.Next …] / [Ltl.Until …] form (not
      the shifted-state / [exists] form the recognizers expect). The
      connectives ([pneg]/[pand]/[por]) and [lift] are **not** unfolded — they
      are the payload, and unfolding them would break the [ctlstar_db] hint
      matching (the laws are stated over the connective forms). *)
  Ltac ctlstar_simpl :=
    repeat match goal with
    | |- context [A _ _ _ _]        => unfold A
    | |- context [E _ _ _ _]        => unfold E
    | |- context [pX _ _]           => unfold pX
    | |- context [pU _ _ _]         => unfold pU
    | |- context [pG _ _]           => unfold pG
    | |- context [pF _ _]           => unfold pF
    | |- context [pBAlways _ _ _]   => unfold pBAlways
    | |- context [pBEven _ _ _]     => unfold pBEven
    | |- context [pBUntil _ _ _ _]  => unfold pBUntil
    | |- context [Ltl.Next _ _]        => unfold Ltl.Next
    | |- context [Ltl.Until _ _ _]     => unfold Ltl.Until
    | |- context [Ltl.BUntil _ _ _ _]  => unfold Ltl.BUntil
    end;
    cbn.

  (** [ctlstar_a] — recognize an [A] goal and emit the [intros] skeleton.
      Recognition (post-[ctlstar_simpl]): [|- forall f, path _ _ _ f ->
      ?body]. Skeleton: [intros f Hpath]. Residual: [?body] (the path formula
      at position 0) with [Hpath : path _ _ _ f] (the caller discharges it —
      for a trivial path formula like [fun f k => f k = f k], by
      [reflexivity]). Fails with a message on a non-matching shape (D2). *)
  Ltac ctlstar_a :=
    ctlstar_simpl;
    match goal with
    | |- forall f, path _ _ _ f -> ?body => intros f Hpath
    | _ => fail 1 "ctlstar_a: goal is not of the form 'forall f, path _ _ _ f -> _'"
    end.

  (** [ctlstar_e] — recognize an [E] goal. The path **witness is content**
      (the caller supplies it); the tactic recognizes the unfolded form and
      leaves the goal unchanged ([idtac] no-op). Fails with a message on a
      non-matching shape (D2). *)
  Ltac ctlstar_e :=
    ctlstar_simpl;
    match goal with
    | |- exists f, path _ _ _ f /\ ?body =>
        idtac "ctlstar_e: path witness is content; leaving goal for the caller"
    | _ => fail 1 "ctlstar_e: goal is not of the form 'exists f, path _ _ _ f /\\ _'"
    end.

  (** [ctlstar_g] — recognize a [pG] residual and emit the [intros] skeleton.
      Recognition (post-[ctlstar_simpl]): [|- forall j, ?k <= j -> ?body].
      Skeleton: [intros j Hj]. Residual: [?body] with [Hj : ?k <= j] (the
      caller discharges it). Fails with a message on a non-matching shape
      (D2). Disjoint from [ctlstar_pbalways] (whose antecedent is a
      conjunction, not a single [<=]). *)
  Ltac ctlstar_g :=
    ctlstar_simpl;
    match goal with
    | |- forall j, ?k <= j -> ?body => intros j Hj
    | _ => fail 1 "ctlstar_g: goal is not of the form 'forall j, _ <= j -> _'"
    end.

  (** [ctlstar_pbalways] — recognize a [pBAlways] residual and emit the
      [intros] skeleton. Recognition (post-[ctlstar_simpl]): [|- forall j,
      (?k <= j /\ j <= ?upper) -> ?body]. Skeleton: [intros j Hj]. Residual:
      [?body] with [Hj : ?k <= j /\ j <= ?upper] (the caller discharges it).
      Fails with a message on a non-matching shape (D2). Disjoint from
      [ctlstar_g] (whose antecedent is a single [<=], not a conjunction). *)
  Ltac ctlstar_pbalways :=
    ctlstar_simpl;
    match goal with
    | |- forall j, (?k <= j /\ j <= ?upper) -> ?body => intros j Hj
    | _ => fail 1 "ctlstar_pbalways: goal is not of the form 'forall j, _ <= j /\\ j <= _ -> _'"
    end.

  (**************************************************************************)
  (** ** The [ctlstar_eexists] residual helper *)

  (** [ctlstar_eexists] — for an [exists j : nat, ?body] residual (left by
      the existential path-formula operators [pF]/[pU]/[pBEven]/[pBUntil]),
      try the smallest witness [j = 0] and discharge the residual
      [?body[0/j]] via [eauto with ctlstar_db]. This closes the trivial
      residuals ([exists j, 0 <= j /\ True], …) that [eauto] alone cannot
      (it finds no witness for [j]). Backtracks (the [eexists 0] is undone)
      if the residual is not closed, so the caller can try another witness.
      Used by the self-tests and by [ctlstar_auto]'s cascade. *)
  Ltac ctlstar_eexists :=
    match goal with
    | |- exists j : nat, ?body => eexists 0; (cbn; eauto with ctlstar_db)
    end.

  (**************************************************************************)
  (** ** The [ctlstar_auto] cascade driver *)

  (** [ctlstar_auto] — the cascade driver (the entry point for CTL* proof
      automation). Structure: [repeat first [ … ]] — the residual cascade:
      [assumption] / [lia] first (close goals already in context before any
      skeleton work); then [ctlstar_simpl; first [ ctlstar_a |
      ctlstar_pbalways | ctlstar_g ]] — the **unfolded**-form skeletons,
      grouped so [ctlstar_simpl] backtracks as a unit when the skeleton fails;
      [ctlstar_a] (level 1, the path quantifier) before [ctlstar_pbalways]
      before [ctlstar_g] (level 2, the path formula; [ctlstar_pbalways] is more
      specific than [ctlstar_g] — its antecedent is a conjunction, [ctlstar_g]'s
      a single [<=]); then [ctlstar_eexists] — for an [exists j : nat, ?body]
      residual, try the smallest witness [j = 0] (closes the trivial
      [pF]/[pU]/[pBEven]/[pBUntil] residuals that [eauto] alone cannot); then
      [(cbn; eauto with ctlstar_db)] / [(eauto with ctlstar_db)] — the residual
      discharge (closes trivial residuals like [f 0 = f 0] / [True] and
      law-consequence residuals via the [ctlstar_db] hints).
      **Two-level structure:** a typical goal is discharged by a level-1 tactic
      ([ctlstar_a]) followed by a level-2 tactic ([ctlstar_g] /
      [ctlstar_pbalways] / [ctlstar_eexists]). The [repeat] re-tries the
      branches after each reduction, so the level-1 and level-2 skeletons
      compose. **Termination:** every branch either closes the goal, strictly
      reduces the temporal structure (intros / unfold / eexists), or fails — no
      no-op branch ([ctlstar_e] is not in the cascade; its path witness is
      content the caller supplies), so the [repeat] cannot spin. *)
  Ltac ctlstar_auto :=
    repeat first
    [ assumption
    | lia
    | ctlstar_simpl; first [ ctlstar_a | ctlstar_pbalways | ctlstar_g ]
    | ctlstar_eexists
    | (cbn; eauto with ctlstar_db)
    | (eauto with ctlstar_db)
    ].
