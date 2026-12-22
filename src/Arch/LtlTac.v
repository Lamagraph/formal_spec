(**
 * LtlTac — proof automation over the [Ltl] law set.
 *
 * This module provides **tactics** for automating the mechanical
 * bookkeeping of LTL goals (the skeleton/residual separation, per D2). It
 * sits directly on [Ltl] (the operator + law + notation layer) and below
 * [LtlCu] (the compute-unit application). It knows **nothing** about the
 * compute unit (D3): the tactics recognize temporal goal shapes and emit
 * first-order residuals; the residuals are discharged by the caller (or by
 * [ltl_auto]'s cascade, S3) using the hint database [ltl_db] (seeded with
 * the [Ltl] laws) plus consumer-registered lemmas.
 *
 * **The tactics.**
 *  * [ltl_simpl] — normalize the goal: [unfold] the LTL operators to their
 *    core forms, then [cbn].
 *  * [ltl_always] — recognize an [Always] goal, emit the induction skeleton,
 *    leave the base/step residuals.
 *  * [ltl_balways] — recognize a [BAlways] goal, emit the [intros] skeleton,
 *    leave the residual with [Hk : k <= n].
 *  * [ltl_beven] — recognize a [BEven] goal (the **folded** form), try
 *    [assumption] then a monotonicity step ([BEven_monotone] from a context
 *    [BEven] hypothesis with a smaller bound); leave the goal unchanged if
 *    neither applies (the witness is content — the caller supplies it).
 *  * [ltl_buntil] — recognize a [BUntil] goal (the **folded** form), case-split
 *    the bound via [BUntil_S] (successor) / [BUntil_0] (zero); the residual is
 *    a disjunction the caller branches on ([left] / [right]).
 *  * [ltl_leadsto] — recognize a [LeadsTo] goal (post-[ltl_simpl]), emit the
 *    [intros k Hphi; cbn] skeleton, leave the [exists j, …] residual.
 *
 * **Design decisions.**
 *  * **D2 — Skeleton/residual separation.** Each skeleton tactic recognizes a
 *    temporal goal shape (post-normalization), emits the mechanical skeleton
 *    (induction / intros), and leaves first-order residuals. A tactic that
 *    does not recognize the shape **fails with a message** — it never silently
 *    does nothing.
 *  * **D3 — Hint-DB contract.** [ltl_db] is created here and seeded with the
 *    [Ltl] laws. Consumers register their own lemmas (S4: [LtlCu] registers
 *    the compute-unit lemmas). [ltl_auto]'s cascade (S3) uses [eauto with
 *    ltl_db].
 *  * **D4 — Cascade order (S3).** The [eauto] branches do NOT rewrite via
 *    [Resolve] equality hints (verified FALSE by [dune build]) — the
 *    trace-step residual needs an explicit step-law rewrite (D6).
 *  * **D6 — Step-residual closing.** [ltl_always] is argument-free (pure
 *    skeleton/residual); the step residual is closed by the caller via an
 *    explicit rewrite (e.g. [rewrite (tr_S s k).]).
 *  * **D7 — Recognition form follows the skeleton.** Each tactic recognizes
 *    the form its *skeleton* needs: [ltl_always] / [ltl_balways] /
 *    [ltl_leadsto] recognize the **unfolded** core form (post-[ltl_simpl] —
 *    their skeletons operate on the [forall] / [exists] structure), while
 *    [ltl_beven] / [ltl_buntil] recognize the **folded** operator form (their
 *    skeletons apply the [Ltl] laws, which are stated on the folded form —
 *    [BEven_monotone], [BUntil_S], [BUntil_0]). Consequently [ltl_beven] /
 *    [ltl_buntil] do **not** call [ltl_simpl] (it would unfold the operator
 *    and break the law-rewrite); the S3 [ltl_auto] cascade must call them
 *    *before* a blanket [ltl_simpl].
 *
 * **Honest limits.** This module is **not** a decision procedure or model
 * checker. It is **not** a substitute for the content: the [BEven] witness
 * (which cycle, why the bound holds) is the rank/progress engineering,
 * untouched. It is weakest for unbounded liveness ([Eventually]), which needs
 * well-foundedness/rank, not a local rule.
 *
 * **Layering.** [LtlTac] sits in the **[Arch] layer**, directly above [Ltl]
 * (the temporal layer it automates) and below [LtlCu] (the compute-unit
 * application). It depends on **no** [Arch] component above [Ltl] — it is a
 * generic automation layer over any [Ltl] goal, reusable by any transition
 * system in the [Arch] layer.
 *
 * **Implementation notes (Rocq 9.3 pitfalls discovered while building
 * these).**
 *  * [cbn] does NOT delta-unfold constants applied to lambdas — so
 *    [ltl_simpl] uses [unfold] (driven by a [repeat match]), not bare [cbn].
 *    Multi-constant [unfold] ([unfold A B C] / [unfold [A B C]]) is a syntax
 *    error in Rocq 9.3, hence the [repeat match] + single-[unfold] structure.
 *  * [Create HintDb] is one word ([Create Hint Database] is a syntax error);
 *    [eauto with <db>] takes databases ([eauto using <db>] takes terms).
 *  * [eauto] does NOT rewrite non-equality goals via [Resolve] equality hints
 *    (verified FALSE by [dune build]) and does NOT close [exists] goals by
 *    context-witness search (only explicit [eexists w]).
 *  * A [fail 1] in a [match goal with] branch fires (it does not fall through
 *    to the next branch) — so the [ltl_always] BAlways guard is a plain
 *    ordered branch, no [tryif] wrapper needed.
 *  * [rewrite] does not match modulo conversion — the step residual needs
 *    [unfold tr; cbn] first to expose the [iter] form.
 *  * A hypothesis pattern in [match goal with] **requires** a conclusion
 *    ([H : <type> |- _]); a context-only pattern is a syntax error.
 *  * A pattern-bound metavariable is referenced in the action by its **bare**
 *    name ([w], not [?w] — [?w] introduces a *new* anonymous binder, which
 *    fails with "cannot be used in a binder"). The robust way to thread a
 *    bound / predicate into a law is a **hole-filled** term
 *    ([refine (BEven_monotone _ _ _ _ H)] / [rewrite (BUntil_S _ _ _ _)]),
 *    which Rocq fills by unification.
 *  * [match goal with] **backtracks** on RHS failure (and over hypotheses) —
 *    a clause whose pattern matches but whose RHS fails silently tries the
 *    next clause. Hence the [first [ … | idtac "…" ]] structure: the [idtac]
 *    fallback makes the [first] always succeed (leaving the goal unchanged)
 *    instead of falling through to a [fail 1].
 *  * Ltac does **not** beta-reduce in pattern matching — so a witness attempt
 *    ([H : ?φ ?w]) only fires for *constant* predicates, not the lambda
 *    waveforms ([fun k => P (tr k)]) that dominate the [Ltl] layer. The
 *    [ltl_beven] witness attempt is therefore dropped; the "leave unchanged"
 *    fallback delegates the witness to the caller.
 *  * Ltac hypothesis matching is **not** conversion-aware — a folded pattern
 *    ([H : BEven ?n ?φ]) does not match an unfolded hypothesis ([exists k, k
 *    <= n /\ φ k]), and vice versa. The hypothesis form must match the
 *    pattern form.
 *  * [cbn] does not reduce [k + 0] ([plus] recurses on its first argument,
 *    [k], a variable) — so a [BUntil] goal with a zero bound keeps the [k + 0]
 *    form; [BUntil_0] is matched by the law-rewrite, not by [cbn].
 *)

Require Import LamaGraph.Arch.Ltl.
Require Import Stdlib.micromega.Lia.

 (**************************************************************************)
 (** ** The [ltl_db] hint database *)

 (** The [ltl_db] hint database: the [Ltl] laws, registered for [eauto with
     ltl_db] (S3's [ltl_auto] cascade). Consumers register their own lemmas
     (S4: [LtlCu] registers the compute-unit lemmas). [Create HintDb] is one
     word in Rocq 9.3; [eauto with <db>] (not [using]) takes databases. *)
 Create HintDb ltl_db.
 Hint Resolve BEven_0 BEven_S_split BAlways_BEven_duality Always_BAlways
   BAlways_Always BAlways_conj BAlways_S BAlways_weaken BEven_monotone
   LeadsTo_trans Next_Always Always_Next Until_now Until_step LeadsTo_refl
   BUntil_0 BUntil_S Always_conj BEven_at : ltl_db.

 (**************************************************************************)
 (** ** The skeleton tactics *)

 (** [ltl_simpl] — normalize the goal: [unfold] the LTL operators to their
     core forms, then [cbn] (to clean up beta-redexes). After [ltl_simpl],
     the goal's temporal structure is visible to the skeleton recognizers
     ([ltl_always], [ltl_balways], and S2's [ltl_beven] / [ltl_buntil] /
     [ltl_leadsto]).
     **Why [unfold], not bare [cbn]:** in Rocq 9.3, [cbn] does NOT
     delta-unfold constants applied to lambdas (so [cbn] leaves [Always (fun
     k => …)] unchanged); [unfold] is purely syntactic and works regardless
     of the argument. The [repeat match] + single-[unfold] structure is
     required because multi-constant [unfold] is a syntax error in Rocq 9.3.
     The [context [Op _]] form matches [Op] anywhere in the conclusion
     (handling nested operators); the [repeat] terminates because each
     [unfold Op] removes all conclusion occurrences of [Op]. *)
 Ltac ltl_simpl :=
   repeat match goal with
   | |- context [Always _]     => unfold Always
   | |- context [BAlways _]    => unfold BAlways
   | |- context [BEven _]      => unfold BEven
   | |- context [BUntil _]     => unfold BUntil
   | |- context [LeadsTo _]    => unfold LeadsTo
   | |- context [Next _]       => unfold Next
   | |- context [Eventually _] => unfold Eventually
   | |- context [Until _]      => unfold Until
   end;
   cbn.

 (** [ltl_always] — recognize an [Always] goal and emit the induction
     skeleton. Recognition (post-[ltl_simpl]): [|- forall k, ?body] (ANY body
     — the [?φ k] application-pattern is too restrictive: it misses [P (tr
     k)], [exists], [/\], [\/] bodies), EXCLUDING the [BAlways] shape
     ([forall k, k <= n -> _]), which is guarded first with a distinct
     failure message routing to [ltl_balways]. Skeleton: [intro k; induction
     k as [| k IH]]. Residuals: base [?body[0/k]], step [?body[S k/k]] with
     [IH : ?body[k/k]] as a *hypothesis* (the caller closes the step residual
     — for a trace [tr k := iter step k s], via [unfold tr; cbn. rewrite
     (iter_comm step k s).], per D6). Fails with a message on a non-matching
     shape (D2). *)
 Ltac ltl_always :=
   ltl_simpl;
   match goal with
   | |- forall k, k <= ?n -> _ =>
       fail 1 "ltl_always: goal is BAlways-shaped (k <= n -> _), use ltl_balways"
   | |- forall k, ?body => intro k; induction k as [| k IH]
   | _ => fail 1 "ltl_always: goal is not of the form 'forall k, _'"
   end.

 (** [ltl_balways] — recognize a [BAlways] goal and emit the [intros]
     skeleton. Recognition (post-[ltl_simpl]): [|- forall k, k <= ?n ->
     ?body] (ANY body after the implication). Skeleton: [intros k Hk; cbn].
     Residual: [?body] with [Hk : k <= n] (the caller discharges it — for the
     S4 [ltl_alloc12_range] target, via [eauto with ltl_db] once
     [CU.ctl_alloc12_range] is registered). Fails with a message on a
     non-matching shape (D2). *)
 Ltac ltl_balways :=
   ltl_simpl;
   match goal with
   | |- forall k, k <= ?n -> ?body => intros k Hk; cbn
   | _ => fail 1 "ltl_balways: goal is not of the form 'forall k, k <= n -> _'"
   end.

  (** [ltl_beven] — recognize a [BEven] goal and try the ordered residual
      attempts. Recognition: [|- BEven ?n ?phi] (the **folded** form — per D7,
      the [BEven_monotone] law is stated on the folded form, so [ltl_beven]
      does **not** call [ltl_simpl]). Ordered attempts (the [first] backtracks
      on a failing attempt; the [idtac] fallback leaves the goal unchanged):
      (1) [assumption]; (2) **monotonicity** — a context hypothesis [H : BEven
      ?nb ?phi] (the *same* predicate [?phi], a smaller bound [?nb]) →
      [refine (BEven_monotone _ _ _ _ H); lia] (the hole-filled [refine]
      threads the bound / predicate by unification; [lia] closes [?nb <= ?n]).
      If neither applies, the goal is left unchanged (the [BEven] witness —
      which cycle, why the bound holds — is content: the caller supplies it).
      Fails with a message on a non-[BEven] shape (D2). *)
 Ltac ltl_beven :=
   match goal with
   | |- BEven ?n ?phi =>
       first
       [ assumption
       | match goal with
         | H : BEven ?nb ?phi |- _ =>
             refine (BEven_monotone _ _ _ _ H); lia
         end
       | idtac "ltl_beven: leaving goal for the caller"
       ]
   | _ => fail 1 "ltl_beven: goal is not of the form 'BEven n φ'"
   end.

  (** [ltl_buntil] — recognize a [BUntil] goal and case-split the bound.
      Recognition: [|- BUntil _ _ _ _] (the **folded** form — per D7, the
      [BUntil_S] / [BUntil_0] laws are stated on the folded form, so
      [ltl_buntil] does **not** call [ltl_simpl]). The bound case-split is done
      by **ordered hole-filled law-rewrites** (not a syntactic [n]-split — the
      bound is embedded in [k + n] and [cbn] does not reduce [k + 0]):
      [rewrite (BUntil_S _ _ _ _)] succeeds iff the bound is a successor [S n']
      (the goal becomes [?ψ ?k \/ (?φ ?k /\ BUntil ?n' ?φ ?ψ (S ?k))]); if that
      fails, [rewrite (BUntil_0 _ _ _)] succeeds iff the bound is [0] (the
      goal becomes [?ψ ?k]). The residual is a **disjunction goal** — the
      caller branches it with [left] (immediate [?ψ ?k]) or [right] (deferred
      [?φ ?k /\ BUntil ?n' ?φ ?ψ (S ?k)]). If the bound is not a concrete
      numeral (a variable), both rewrites fail and the [idtac] fallback leaves
      the goal unchanged. Fails with a message on a non-[BUntil] shape (D2). *)
 Ltac ltl_buntil :=
   match goal with
   | |- BUntil _ _ _ _ =>
       first
       [ rewrite (BUntil_S _ _ _ _)
       | rewrite (BUntil_0 _ _ _)
       | idtac "ltl_buntil: bound not a concrete numeral; leaving goal for the caller"
       ]
   | _ => fail 1 "ltl_buntil: goal is not of the form 'BUntil n φ ψ k'"
   end.

  (** [ltl_leadsto] — recognize a [LeadsTo] goal and emit the [intros]
      skeleton. Recognition (post-[ltl_simpl]): [|- forall k, ?body1 -> exists
      j, k <= j <= k + ?n /\ ?body2] (ANY body — the [?φ k] application-pattern
      is too restrictive: it misses [P (tr k)] bodies). Skeleton: [intros k
      Hphi; cbn]. Residual: [exists j, k <= j <= k + n /\ ?body2] with [Hphi :
      ?body1] (the caller supplies the witness [j] — for the reflexive case,
      [eexists k; split; [ lia | exact Hphi ]]). Fails with a message on a
      non-matching shape (D2). *)
 Ltac ltl_leadsto :=
   ltl_simpl;
   match goal with
   | |- forall k, ?body1 -> exists j, k <= j <= k + ?n /\ ?body2 =>
       intros k Hphi; cbn
   | _ => fail 1 "ltl_leadsto: goal is not of the form 'forall k, φ k -> exists j, k <= j <= k + n /\ ψ j'"
   end.
