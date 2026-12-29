(**
 * LtlTac — proof automation over the [Ltl] law set.
 *
 * This module provides **tactics** for automating the mechanical
 * bookkeeping of LTL goals (the skeleton/residual separation, per D2). It
 * sits directly on [Ltl] (the operator + law + notation layer). It knows
 * **nothing** about the compute unit: the tactics recognize temporal goal
 * shapes and emit first-order residuals; the residuals are discharged by
 * the caller (or by [ltl_auto]'s cascade) using the hint database [ltl_db]
 * (seeded with the [Ltl] laws) plus consumer-registered lemmas.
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
 *  * [ltl_progress] — the folded-[progress_sig] folding: [ltl_leadsto] at
 *    cycle 0, then destruct a caller-supplied unfolded progress law and
 *    fold its witness back through a caller-supplied [sig_state_iter]-style
 *    equation.
 *  * [ltl_beven_try] / [ltl_buntil_try] — the [ltl_beven] / [ltl_buntil]
 *    bodies WITHOUT the [idtac] no-op fallback: they **fail** (not no-op) on
 *    no-progress, so the [ltl_auto] cascade cannot shadow the [eauto] branches.
 *  * [ltl_auto] — the cascade driver (the entry point): folded-form tactics →
 *    [ltl_simpl] → the residual cascade ([assumption] / [lia] / the unfolded
 *    skeletons / [eauto with ltl_db]).
 *
 * **Design decisions.** Decision numbers are global, not per-file: the
 * absence of a number here (notably D1, D5, and D8) is a gap in the global
 * numbering, not an omission — do not renumber.
 *  * **D2 — Skeleton/residual separation.** Each skeleton tactic recognizes a
 *    temporal goal shape (post-normalization), emits the mechanical skeleton
 *    (induction / intros), and leaves first-order residuals. A tactic that
 *    does not recognize the shape **fails with a message** — it never silently
 *    does nothing.
 *  * **D3 — Hint-DB contract.** [ltl_db] is created here and seeded with the
 *    [Ltl] laws. Consumers register their own lemmas (the hint database is
 *    a contract they can extend). [ltl_auto]'s cascade uses
 *    [eauto with ltl_db].
 *  * **D4 — [eauto] does not rewrite via equality hints.** The [eauto]
 *    branches do NOT rewrite via
 *    [Resolve] equality hints — the trace-step residual needs an explicit
 *    step-law rewrite (D6).
 *  * **D6 — Step-residual closing.** [ltl_always] is argument-free (pure
 *    skeleton/residual); the step residual is closed by the caller via an
 *    explicit rewrite (e.g. the trace-step law, rewriting the trace at the
 *    successor cycle to [step] applied to the trace at the current cycle).
 *  * **D7 — Recognition form follows the skeleton.** Each tactic recognizes
 *    the form its *skeleton* needs: [ltl_always] / [ltl_balways] /
 *    [ltl_leadsto] recognize the **unfolded** core form (post-[ltl_simpl] —
 *    their skeletons operate on the [forall] / [exists] structure), while
 *    [ltl_beven] / [ltl_buntil] recognize the **folded** operator form (their
 *    skeletons apply the [Ltl] laws, which are stated on the folded form —
 *    [BEven_monotone], [BUntil_S], [BUntil_0]). Consequently [ltl_beven] /
 *    [ltl_buntil] do **not** call [ltl_simpl] (it would unfold the operator
 *    and break the law-rewrite); the [ltl_auto] cascade must call them
 *    *before* a blanket [ltl_simpl].
 *  * **D9 — Cascade order.** [ltl_auto] tries the folded-form tactics
 *    ([ltl_beven_try] / [ltl_buntil_try]) **before** any [ltl_simpl] (D7); the
 *    unfolded-form skeletons run after, with [ltl_leadsto] / [ltl_balways]
 *    **before** [ltl_always] (the [LeadsTo] / [BAlways] shapes are subsets of
 *    the [Always] shape [forall k, ?body] — [ltl_always] would otherwise grab
 *    them with the wrong [induction] skeleton; [ltl_always] carries a
 *    [LeadsTo] guard as defense-in-depth, mirroring its [BAlways] guard).
 *    [assumption] / [lia] run first in the [repeat] (close goals already in
 *    context before any skeleton work).
 *  * **D10 — [eauto] closes [exists] via the law set.** The [eauto with
 *    ltl_db] branch closes bounded-liveness ([BEven] / [exists]) goals via the
 *    [ltl_db] hints ([BEven_S_split] et al. — [eauto] reduces [BEven (S n) φ]
 *    to [BEven n φ \/ φ (S n)] repeatedly until it reaches a hypothesis), not
 *    by direct context-witness search. This corrects an earlier conflation:
 *    the Ltac pattern-matching limitation ([H : ?φ ?w] does not work for
 *    lambda waveforms) is a separate mechanism from [eauto]'s ability.
 *
 * **Honest limits.** This module is **not** a decision procedure or model
 * checker. It is **not** a substitute for the content: the [BEven] witness
 * (which cycle, why the bound holds) is the rank/progress engineering,
 * untouched. It is weakest for unbounded liveness ([Eventually]), which needs
 * well-foundedness/rank, not a local rule. The residual discharge
 * ([eauto with ltl_db]) is limited by [eauto]'s unification: it does not
 * reduce a top-level folded temporal operator or a reducible bound (e.g. a
 * definition like [global_cycle_bound s]) enough to apply a premise-carrying
 * hint whose conclusion is the unfolded form — so a goal that is *convertible*
 * to a registered lemma's conclusion may still need an explicit [exact]
 * (e.g. when a reducible bound blocks hint matching).
 *
 * **Layering.** [LtlTac] sits in the **[Arch] layer**, directly above [Ltl]
 * (the temporal layer it automates). It depends on **no** [Arch] component
 * above [Ltl] — it is a generic automation layer over any [Ltl] goal,
 * reusable by any transition system in the [Arch] layer.
 *
 * **Implementation notes (Rocq 9.3 pitfalls discovered while building
 * these).**
 *  * [cbn] does NOT delta-unfold constants applied to lambdas — so
 *    [ltl_simpl] uses [unfold] (driven by a [repeat match]), not bare [cbn].
 *    Multi-constant [unfold] ([unfold A B C] / [unfold [A B C]]) is a syntax
 *    error in Rocq 9.3, hence the [repeat match] + single-[unfold] structure.
 *  * [Create HintDb] is one word ([Create Hint Database] is a syntax error);
 *    [eauto with <db>] takes databases ([eauto using <db>] takes terms).
 *  * [eauto] does NOT rewrite non-equality goals via [Resolve] equality hints.
 *    It DOES close [exists] goals via the [ltl_db] hints ([BEven_S_split]
 *    et al.) — see D10. (The claim that "[eauto] does not close [exists] by
 *    witness search" conflated this with the Ltac pattern-matching limitation:
 *    [H : ?φ ?w] does not work for lambda waveforms — a separate mechanism.)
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
 *  * The [LeadsTo] shape ([forall k, φ k -> exists j, k <= j <= k + n /\ ψ
 *    j]) is a **subset** of the [Always] shape ([forall k, ?body]) — so
 *    [ltl_always] would grab a [LeadsTo] goal with the wrong [induction]
 *    skeleton. [ltl_always] carries a [LeadsTo] guard (mirroring its
 *    [BAlways] guard), and [ltl_auto] orders [ltl_leadsto] before
 *    [ltl_always] (D9).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import LamaGraph.Arch.Ltl.
Require Import LamaGraph.Arch.Rtl.
Require Import LamaGraph.Arch.Util.
Require Import Stdlib.micromega.Lia.

 (**************************************************************************)
 (** ** The [ltl_db] hint database *)

 (** The [ltl_db] hint database: the [Ltl] laws, registered for [eauto with
     ltl_db] ([ltl_auto]'s cascade). Consumers register their own lemmas.
     [Create HintDb] is one word in Rocq 9.3; [eauto with <db>] (not
     [using]) takes databases. *)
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
     ([ltl_always], [ltl_balways], and the [ltl_beven] / [ltl_buntil] /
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
     ([forall k, k <= n -> _]) and the [LeadsTo] shape ([forall k, ?body1 ->
     exists j, k <= j <= k + ?n /\ ?body2]) — both are subsets of the
     [Always] shape and are guarded first with distinct failure messages
     routing to [ltl_balways] / [ltl_leadsto] respectively (D9). Skeleton:
     [intro k; induction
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
   | |- forall k, ?body1 -> exists j, k <= j <= k + ?n /\ ?body2 =>
       fail 1 "ltl_always: goal is LeadsTo-shaped (_ -> exists j, _), use ltl_leadsto"
   | |- forall k, ?body => intro k; induction k as [| k IH]
   | _ => fail 1 "ltl_always: goal is not of the form 'forall k, _'"
   end.

 (** [ltl_balways] — recognize a [BAlways] goal and emit the [intros]
     skeleton. Recognition (post-[ltl_simpl]): [|- forall k, k <= ?n ->
     ?body] (ANY body after the implication). Skeleton: [intros k Hk; cbn].
     Residual: [?body] with [Hk : k <= n] (the caller discharges it — for the
     compute-unit alloc-range target, via [eauto with ltl_db] once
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

  (** [ltl_progress prog law] — fold an unfolded progress law into the
      [LeadsTo] form. [prog] is a term of the form [exists n, n <= ?bound /\
      ?P (?traj n)] (the unfolded [progress] / [progress_joint] law,
      instantiated by the caller); [law] is the waveform equation
      [?wave ?args k = ?traj k] ([sig_state_iter] / [joint_sig_state_iter])
      relating the goal's waveform to [?traj]. Skeleton: [ltl_leadsto], then
      the trigger at cycle 0 ([Hphi : k = 0] directly, or a conjunction
      whose first component is [k = 0]) is destructed; [prog] is destructed,
      the joint-form [0 + n] / [trajectory 0] redexes in its components are
      simplified (a no-op for the plain [iter] form), and the witness is
      supplied with the bound by [lia] (using the cycle-0 hypothesis in
      context) and the output by rewriting [law] and [exact]-ing the progress
      output. The caller still supplies [prog] and [law] — the *content*
      (which law, which waveform) stays at the call site; only the
      bookkeeping is shared. Fails when [prog]'s shape does not match.
      (All hypothesis references go through [match goal with] pattern
      binders: bare names do not elaborate inside an [Ltac] definition.) *)
 Ltac ltl_progress prog law :=
   ltl_leadsto;
   match goal with
   | Hphi : _ /\ _ |- _ => destruct Hphi as [Hk0 _]
   | _ => idtac
   end;
   destruct prog as [n [Hn Hout]];
   match goal with
   | Hn : ?n <= ?bound, Hout : _ |- exists j, _ <= j <= _ + ?bound /\ _ =>
       simpl in Hn; simpl in Hout;
       exists n; split; [lia|];
       rewrite law; exact Hout
   | _ => fail 1 "ltl_progress: destructed progress law does not match the LeadsTo goal"
   end.

  (** [ltl_beven_try] — the [ltl_beven] body WITHOUT the [idtac] no-op
      fallback. Recognition: [|- BEven ?n ?phi] (the **folded** form, per D7).
      Attempts: (1) [assumption]; (2) monotonicity — a context [H : BEven ?nb
      ?phi] (same predicate, smaller bound) → [refine (BEven_monotone _ _ _ _
      H); lia]. **Fails** (not no-op) when neither applies — required so the
      [ltl_auto] cascade cannot shadow the [eauto] branches on a [BEven] goal
      the caller must supply a witness for (a no-op that *succeeds* in [first]
      blocks later branches). *)
 Ltac ltl_beven_try :=
   match goal with
   | |- BEven ?n ?phi =>
       first
       [ assumption
       | match goal with
         | H : BEven ?nb ?phi |- _ =>
             refine (BEven_monotone _ _ _ _ H); lia
         end
       | fail 1
       ]
   | _ => fail 1
   end.

  (** [ltl_buntil_try] — the [ltl_buntil] body WITHOUT the [idtac] no-op
      fallback. Recognition: [|- BUntil _ _ _ _] (the **folded** form, per
      D7). Attempts: [rewrite (BUntil_S _ _ _ _)] (successor bound) then
      [rewrite (BUntil_0 _ _ _)] (zero bound). **Fails** (not no-op) when the
      bound is not a concrete numeral (a variable) — required so the [ltl_auto]
      cascade cannot shadow the [eauto] branches. *)
 Ltac ltl_buntil_try :=
   match goal with
   | |- BUntil _ _ _ _ =>
       first
       [ rewrite (BUntil_S _ _ _ _)
       | rewrite (BUntil_0 _ _ _)
       | fail 1
       ]
   | _ => fail 1
   end.

  (** [ltl_auto] — the cascade driver (the entry point for LTL proof
      automation). Structure: (1) [try first [ ltl_beven_try | ltl_buntil_try
      ]] — the **folded**-form tactics, tried **before** any [ltl_simpl]
      unfolds the goal (D7); they are dead code inside the [repeat] (after
      [ltl_simpl] unfolds, the folded form is gone), so they run once here.
      (2) [repeat first [ … ]] — the residual cascade: [assumption] / [lia]
      first (close goals already in context before any skeleton work); then
      [ltl_simpl; first [ ltl_leadsto | ltl_balways | ltl_always ]] — the
      **unfolded**-form skeletons, grouped so [ltl_simpl] backtracks as a unit
      when the skeleton fails (letting [eauto] still see the folded form for
      the [LeadsTo_refl] shortcut); [ltl_leadsto] before [ltl_always] (the
      [LeadsTo] shape is a subset of the [Always] shape — D9); then [(cbn;
      eauto with ltl_db)] / [(eauto with ltl_db)] — the residual discharge.
      **Termination:** every branch either closes the goal, strictly reduces
      the temporal structure (induction / intros / bound-rewrite), or fails —
      no no-op branch (the [*_try] variants [fail 1], not [idtac]), so the
      [repeat] cannot spin (Rocq 9.3 [repeat] also has no-op detection). *)
 Ltac ltl_auto :=
   try first [ ltl_beven_try | ltl_buntil_try ];
   repeat first
   [ assumption
   | lia
   | ltl_simpl; first [ ltl_leadsto | ltl_balways | ltl_always ]
   | (cbn; eauto with ltl_db)
   | (eauto with ltl_db)
   ].

 (**************************************************************************)
 (** ** Domain tactics *)

 (** The **content-equipped domain tactics** layered on [LtlTac] for
     phase-law proofs: thin combinators over [Ltl] / [Rtl]
     lemmas, never re-proofs. Each carries one piece of *content* the
     skeleton tactics deliberately leave to the caller (the enable fact, the
     preservation hypothesis, the witness) and fails with a message when
     that content is absent. *)

 (** [sticky_iter]: a predicate holding at cycle [k] on the [iter] trajectory
     and preserved by one [step] holds at every later cycle [k + n]. The
     [done_sticky] / [out_sticky] pattern, proved once by induction on [n]. *)
 Lemma sticky_iter (A : Type) (step : A -> A) (P : A -> Prop) (s : A)
     (k n : nat) :
   P (iter step k s) -> (forall x, P x -> P (step x)) ->
   P (iter step (k + n) s).
 Proof.
   intros HP Hpres. induction n as [|n IH].
   - rewrite Nat.add_0_r. exact HP.
   - replace (k + S n) with (S (k + n)) by lia.
     rewrite (iter_step _ step (k + n) s).
     apply Hpres. exact IH.
 Qed.

 (** [BEven_first]: from a bounded hit of a boolean predicate, extract the
     **first** hit (the witness with all earlier cycles [false]). The
     [first_true] / first-[Done] pattern, proved once by induction on the
     bound (shifting the predicate when cycle 0 is [false]). *)
 Lemma BEven_first (n : nat) (P : nat -> bool) :
   BEven n (fun k => P k = true) ->
   exists m, m <= n /\ P m = true /\ (forall j, j < m -> P j = false).
 Proof.
   revert P. induction n as [|n IH]; intros P H; unfold BEven in H.
   - destruct H as [k [Hk HP]]. assert (k = 0) by lia. subst k.
     exists 0. split; [lia|]. split; [exact HP|]. intros j Hj. lia.
   - destruct (P 0) eqn:HP0.
     + exists 0. split; [lia|]. split; [exact HP0|]. intros j Hj. lia.
     + assert (Hshift : BEven n (fun j => P (S j) = true)).
       { destruct H as [k [Hk HP]]. destruct k as [|k'];
         [rewrite HP0 in HP; discriminate|].
         exists k'. split; [lia|]. exact HP. }
       destruct (IH (fun j => P (S j)) Hshift) as [m [Hm [HPm Hfirst]]].
       exists (S m). split; [lia|]. split; [exact HPm|].
       intros j Hj. destruct j as [|j']; [exact HP0|]. apply Hfirst. lia.
 Qed.

 (** [ltl_enable] — phase-enable gating. Recognition: a [reg_en _ _ _ (S k)]
     in the goal. Skeleton: [rewrite reg_en_spec], then discharge the enable
     from a context hypothesis [en k = true] (take: the input [s k]) or
     [en k = false] (hold: the previous value). Fails when no enable fact
     is in context — the caller supplies it (the connector's enable lemma). *)
 Ltac ltl_enable :=
   match goal with
   | |- context [@reg_en ?A0 ?a0 ?en ?s (S ?k)] =>
       rewrite reg_en_spec;
       match goal with
       | H : en k = true |- _ => rewrite H
       | H : en k = false |- _ => rewrite H
       | _ => fail 1 "ltl_enable: no 'en k = true/false' hypothesis in context"
       end
   | _ => fail 1 "ltl_enable: goal has no reg_en _ _ _ (S _)"
   end.

 (** [ltl_sticky] — sticky/monotone propagation on an [iter] trajectory.
     Recognition: goal [?P (iter ?step ?k1 ?s0)] with a hypothesis
     [?P (iter ?step ?k0 ?s0)] and [?k0 <= ?k1] in context. Skeleton:
     [replace k1 with (k0 + (k1 - k0))], then [apply sticky_iter] and
     [assumption] for the preservation hypothesis. Fails when the start
     fact or the bound is absent. *)
 Ltac ltl_sticky :=
   match goal with
   | Hk : ?pr (@iter ?A0 ?st ?k0 ?s0), Hkj : ?k0 <= ?k1
     |- ?pr (@iter ?A0 ?st ?k1 ?s0) =>
       replace k1 with (k0 + (k1 - k0)) by lia;
       apply (sticky_iter A0 st pr s0 k0 (k1 - k0) Hk); assumption
   | _ => fail 1 "ltl_sticky: need Hk : P (iter step k s) and Hkj : k <= j, plus a preservation hypothesis"
   end.

 (** [ltl_first] — first-hit pinning. Recognition: a [BEven ?n (fun k =>
     ?P0 k = true)] hypothesis. Destructs it into the first witness
     [m] with [Hm : m <= n], [Hpm : P0 m = true], and
     [Hfirst : forall j, j < m -> P0 j = false] via [BEven_first]. Fails
     when no [BEven] hypothesis is in context. *)
 Ltac ltl_first :=
   match goal with
   | H : BEven ?n0 (fun k => ?P0 k = true) |- _ =>
       destruct (BEven_first n0 P0 H) as [m [Hm [Hpm Hfirst]]]
   | _ => fail 1 "ltl_first: no BEven hypothesis in context"
   end.
