(**
 * Tactics — shared lemmas and custom tactics for the [Arch] layer.
 *
 * Ltac2 references:
 * - API: https://rocq-prover.org/doc/V9.0.0/corelib/Ltac2.Ltac2.html
 * - Tutorial (programming + proof-state manipulation):
 *   https://github.com/yiyunliu/ltac2-tutorial
 *
 * Home for the recurring *mechanical* proof facts and the Ltac2 custom
 * tactics that remove boilerplate in the hot modules (e.g.
 * [ComputeUnitProto]). Stdlib + [LamaGraph.Basics] +
 * [LamaGraph.Arch.Util] only; layering-correct (required BY the hot modules, never the reverse).
 *
 * The shipped tactics (usable in proofs via their notations):
 * - [reduce_def c]         — unfold the constant [c] in the conclusion and simplify.
 * - [decide_eqb a b H]     — assert [H : Nat.eqb a b = true] (for convertible [a b]).
 * - [pair_proj_eq h Hf Hs] — from [h : (a, b) = (c, d)], add [Hf : a = c] and
 *                            [Hs : b = d] as fresh hypotheses.
 * - [wc_close s1 p1 … pN]  — close ONE open conjunct: [assumption], then the
 *                            preservation facts applied one at a time in any
 *                            order (chained rewrites handled; [assumption]
 *                            re-checked at every step), with an [unfold s1]
 *                            fallback. Drive it over all conjuncts with
 *                            [all: wc_close s1 p1 … pN] after [wc_reestablish]
 *                            (see the focus-semantics note below).
 * - [wc_reestablish s1 Hctl WC] — BEGIN the re-establishment of [WC s1]:
 *                            unfold [WC] (optionally a second predicate
 *                            [WC2] for a local alias), specialize via [Hctl],
 *                            [simpl], [repeat split]; leaves the conjuncts
 *                            open for [wc_close].
 * - [peel_last H] — peel the right-nested conjunctions of [H] (e.g. a
 *                            phase-specialized [well_configured]) down to
 *                            its last component, keeping [H] bound to it.
 *                            Stops at an opaque head constant such as
 *                            [parts_reachable]; do not replace it with
 *                            [repeat destruct], which unfolds that head.
 * - [peel_1 … peel_13 H H'] / [peel_pair H H1 H2] — fixed-depth
 *                            peels: discard N heads of a right-nested
 *                            conjunction and bind the tail to [H']
 *                            (possibly [H] itself); [peel_pair] splits
 *                            a two-component tail. Explicitly unrolled
 *                            (see the [wc_close_N] precedent).
 * - [conj_assume] — split a conjunction goal completely and close
 *                            every conjunct by [assumption]. Only for
 *                            goals whose conjuncts are all already in
 *                            context; sequential [split] ladders whose
 *                            intermediate goals need work are not this.
 * - [cu_step_eval] / [cu_step_carry] / [hrel_carry] / [hrel_carry_stay]
 *   / [stay_drive_ctl] / [stay_step_false] / [stay_drive_proto]
 *   / [stay_wire] (Ltac1, at the end of
 *   this file) — the [cu_step] phase-evaluation and projection-carry
 *   bookkeeping for the [Core] / [InfraBridge] step lemmas, and the
 *   mechanical [Util.stay_scheme] instance discharges.
 * - [unlet] / [unlet_in] / [cbn_unlet_cbn] / [cbn_unlet_in] (Ltac1,
 *   at the end of this file) — repeatedly rewrite [let_pair_eq] in
 *   the goal or a hypothesis, optionally bracketed by [cbn].
 *
 * [pq_unfold] is not shipped: targeting a single
 * [S k] occurrence of a [PQ] trajectory requires [Std.change] with a
 * [pattern], which is an opaque primitive type not constructible from a
 * [constr] in the raw Ltac2 API, so the tactic is not shipped.
 *
 * Cross-module design (the key subtlety, discovered while building these):
 * Ltac2 tactics are NOT visible from a proof that runs in the default
 * (Ltac1) proof mode, and [Ltac2 Notation]s do not export out of a module.
 * Switching a whole hot module to [Set Default Proof Mode "Ltac2"] breaks
 * existing Ltac1 proofs (e.g. [unfold] on a local [set] binding). So each
 * tactic is split in two:
 * - a **non-[Local] [Ltac2]** implementation ([*_impl]) holding the real
 *   logic; and
 * - a thin **Ltac1 [Tactic Notation]** bridge (the exported, user-facing
 *   name) that invokes the [*_impl] through the [ltac2:(…)] quotation,
 *   converting the captured arguments with [Ltac1.to_constr] /
 *   [Ltac1.to_ident]. The [Tactic Notation] exports across modules (via the
 *   [ltac.notations] import category) and runs in the caller's Ltac1 proof
 *   mode, so hot modules can use the tactics with no proof-mode change.
 *
 * Implementation notes (Ltac2 pitfalls discovered while building these):
 * - A tactic body with a parameter list may be an application; a body with
 *   NO parameter list must be a "syntactical value". Never wrap the body in
 *   [fun () => …] — that stores an uninvoked thunk (the "should have type
 *   unit but has type unit -> unit" warning) and the tactic silently does
 *   nothing.
 * - Sum-type constructors are space-separated: [Std.AssertValue hf proof],
 *   not [Std.AssertValue (hf, proof)].
 * - [Std.pose] does not type-check its argument, so a term built with
 *   [Constr.Unsafe.make] keeps unresolved evars; [Std.assert] does type-check
 *   and resolves them. [pair_proj_eq] therefore delegates the [f_equal]
 *   decomposition to Ltac1 via the [ltac1:(…)] quotation (which performs full
 *   type inference) and then [Std.rename]s the fixed intermediate names to
 *   the caller-chosen ones.
 * - In a [Tactic Notation] the entry type precedes the hole: [constr(c)],
 *   [ident(h)] — NOT [c(constr)].
 * - The [ltac2:(x1 … xn |- tac)] quotation binds [x1 … xn] as
 *   [Ltac2.Ltac1.t] values and yields an Ltac1 function of arity [n]; apply
 *   it to the captured arguments. Convert with [Ltac1.to_constr] /
 *   [Ltac1.to_ident] (wrapped in [Option.get]) to feed the [*_impl].
 *)
Require Import Ltac2.Ltac2.
From Stdlib Require Import Arith.
Require Import LamaGraph.Basics.
Require Import LamaGraph.Arch.Util.

(* ------------------------------------------------------------------ *)
(* Clause helpers.                                                    *)
(* ------------------------------------------------------------------ *)
Ltac2 concl : Std.clause :=
  { Std.on_hyps := None; Std.on_concl := Std.AllOccurrences }.

(* ------------------------------------------------------------------ *)
(* reduce_def c : unfold the constant [c] in the conclusion, then     *)
(* simplify. Replaces the recurring [unfold X. simpl.] /              *)
(* [cbv beta iota zeta] boilerplate.                                  *)
(* ------------------------------------------------------------------ *)
Ltac2 reduce_def_impl (c : constr) :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ =>
      Std.unfold [(Std.ConstRef k, Std.AllOccurrences)] concl;
      Std.simpl RedFlags.all None concl
  | _ => Control.assert_true false
  end.
Tactic Notation "reduce_def" constr(c) :=
  let f := ltac2:(cc |- reduce_def_impl (Option.get (Ltac1.to_constr cc))) in
  f c.

(* ------------------------------------------------------------------ *)
(* decide_eqb a b H : assert [H : Nat.eqb a b = true] when [a] and    *)
(* [b] are convertible (the [Nat.eqb X X] pattern). Replaces the      *)
(* recurring                                                          *)
(* [assert (H : Nat.eqb a b = true) by (apply (proj2 (Nat.eqb_eq _ _)); *)
(* reflexivity)] boilerplate.                                         *)
(* ------------------------------------------------------------------ *)
Ltac2 decide_eqb_impl (a : constr) (b : constr) (nm : ident) :=
  let ty :=
    Constr.Unsafe.make
      (Constr.Unsafe.App '(eq)
        [|Constr.Unsafe.make (Constr.Unsafe.App '(Nat.eqb) [|a; b|]);
          '(true)|]) in
  let ptac := fun () =>
      Std.apply false false
        [fun () =>
           (Constr.Unsafe.make
              (Constr.Unsafe.App '(Nat.eqb_refl) [|a|]),
            Std.NoBindings)] None in
  Std.assert
    (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier nm)))
       ty (Some ptac)).
Tactic Notation "decide_eqb" constr(a) constr(b) ident(nm) :=
  let f := ltac2:(aa bb nn |- decide_eqb_impl
      (Option.get (Ltac1.to_constr aa))
      (Option.get (Ltac1.to_constr bb))
      (Option.get (Ltac1.to_ident nn))) in
  f a b nm.

(* ------------------------------------------------------------------ *)
(* pair_proj_eq h Hf Hs : from [h : (a, b) = (c, d)], add             *)
(* [Hf : a = c] and [Hs : b = d] as fresh hypotheses. Replaces the    *)
(* recurring                                                          *)
(* [pose proof (f_equal fst h) as Hf.  pose proof (f_equal snd h) as Hs.] *)
(* boilerplate. The decomposition runs in Ltac1 (full type inference  *)
(* for [f_equal]); the fixed intermediate names [Hppf]/[Hpps] are     *)
(* renamed to the caller-chosen [Hf]/[Hs].                            *)
(* ------------------------------------------------------------------ *)
Ltac2 pair_proj_eq_impl (h : ident) (hf : ident) (hs : ident) :=
  ltac1:(h |- pose proof (f_equal fst h) as Hppf;
         pose proof (f_equal snd h) as Hpps) (Ltac1.of_ident h);
  let p1 := Ident.of_string "Hppf" in
  let p2 := Ident.of_string "Hpps" in
  match (p1, p2) with
  | (Some q1, Some q2) => Std.rename [(q1, hf); (q2, hs)]
  | _ => ()
  end.
Tactic Notation "pair_proj_eq" ident(h) ident(hf) ident(hs) :=
  let f := ltac2:(hh hf hs |- pair_proj_eq_impl
      (Option.get (Ltac1.to_ident hh))
      (Option.get (Ltac1.to_ident hf))
      (Option.get (Ltac1.to_ident hs))) in
  f h hf hs.

(* ------------------------------------------------------------------ *)
(* wc_close s1 p1 … pN : close ONE open conjunct. Try [assumption];   *)
(* then apply the preservation facts ONE AT A TIME in ANY ORDER —     *)
(* each [rewrite pi] is followed by retrying the closer on the        *)
(* REMAINING facts, so CHAINED rewrites (where pi's LHS only appears  *)
(* after pj has been applied) are handled; [assumption] is re-checked *)
(* at every step, so a fact is never applied once the goal already    *)
(* matches a hypothesis. An [unfold s1] fallback retries the whole    *)
(* search with [s1] unfolded — the sub-family where the preservation  *)
(* fact is stated with the [iter step n s] LHS and the goal's         *)
(* [part s1] must first be unfolded to match. Factors the             *)
(* per-conjunct boilerplate of the [well_configured] re-establishments*)
(* in [MakeComputeUnit].                                   *)
(*                                                                    *)
(* Rocq 9.3 focus semantics (why the call site is two lines):         *)
(* [wc_close] closes a SINGLE goal. It must be driven over every open *)
(* conjunct by the [all:] selector at the proof-script level:         *)
(*                                                                    *)
(*     wc_reestablish s1 Hctl WC.  all: wc_close s1 p1 … pN.        *)
(*                                                                    *)
(* No compound tactical ([repeat], [do], [;], or a [Ltac] definition)*)
(* can close multiple goals in Rocq 9.3: once a sub-tactic closes the*)
(* focused goal, the focus is dropped and the next sub-tactic has no *)
(* goal to act on (focus advances only at proof-script command       *)
(* boundaries). [all:] is a toplevel selector, so it cannot appear   *)
(* inside a [Tactic Notation] body — hence the two-line form.        *)
(*                                                                    *)
(* Why separate [constr] facts (not a [constr_list] or a Rocq list):  *)
(* a [constr_list] element cannot be used in [rewrite]/[exact] in    *)
(* Rocq 9.3 ("Must evaluate to a closed term"); a proper Rocq list    *)
(* requires homogeneous types, but the facts are heterogeneous       *)
(* equalities. Separate [constr] arguments (overloaded notations)    *)
(* sidestep both.                                                    *)
(* ------------------------------------------------------------------ *)
(* wc_close_N s1 p1 … pN : the per-goal closer for N facts. Each     *)
(* branch applies ONE fact [pi] and recurses on the OTHER N-1 facts  *)
(* ([wc_close_(N-1)]); [first] backtracks over the orderings, and    *)
(* [assumption] is re-checked at every node, so a fact is never      *)
(* applied once the goal already matches a hypothesis.              *)
Ltac wc_close_0 s1 := assumption.
Ltac wc_close_1 s1 p1 :=
  first [ assumption
        | rewrite p1; wc_close_0 s1
        | unfold s1; first [ assumption | rewrite p1; wc_close_0 s1 ] ].
Ltac wc_close_2 s1 p1 p2 :=
  first [ assumption
        | rewrite p1; wc_close_1 s1 p2
        | rewrite p2; wc_close_1 s1 p1
        | unfold s1; first [ assumption | rewrite p1; wc_close_1 s1 p2 | rewrite p2; wc_close_1 s1 p1 ] ].
Ltac wc_close_3 s1 p1 p2 p3 :=
  first [ assumption
        | rewrite p1; wc_close_2 s1 p2 p3
        | rewrite p2; wc_close_2 s1 p1 p3
        | rewrite p3; wc_close_2 s1 p1 p2
        | unfold s1; first [ assumption | rewrite p1; wc_close_2 s1 p2 p3 | rewrite p2; wc_close_2 s1 p1 p3 | rewrite p3; wc_close_2 s1 p1 p2 ] ].
Ltac wc_close_4 s1 p1 p2 p3 p4 :=
  first [ assumption
        | rewrite p1; wc_close_3 s1 p2 p3 p4
        | rewrite p2; wc_close_3 s1 p1 p3 p4
        | rewrite p3; wc_close_3 s1 p1 p2 p4
        | rewrite p4; wc_close_3 s1 p1 p2 p3
        | unfold s1; first [ assumption | rewrite p1; wc_close_3 s1 p2 p3 p4 | rewrite p2; wc_close_3 s1 p1 p3 p4 | rewrite p3; wc_close_3 s1 p1 p2 p4 | rewrite p4; wc_close_3 s1 p1 p2 p3 ] ].
Ltac wc_close_5 s1 p1 p2 p3 p4 p5 :=
  first [ assumption
        | rewrite p1; wc_close_4 s1 p2 p3 p4 p5
        | rewrite p2; wc_close_4 s1 p1 p3 p4 p5
        | rewrite p3; wc_close_4 s1 p1 p2 p4 p5
        | rewrite p4; wc_close_4 s1 p1 p2 p3 p5
        | rewrite p5; wc_close_4 s1 p1 p2 p3 p4
        | unfold s1; first [ assumption | rewrite p1; wc_close_4 s1 p2 p3 p4 p5 | rewrite p2; wc_close_4 s1 p1 p3 p4 p5 | rewrite p3; wc_close_4 s1 p1 p2 p4 p5 | rewrite p4; wc_close_4 s1 p1 p2 p3 p5 | rewrite p5; wc_close_4 s1 p1 p2 p3 p4 ] ].
Ltac wc_close_6 s1 p1 p2 p3 p4 p5 p6 :=
  first [ assumption
        | rewrite p1; wc_close_5 s1 p2 p3 p4 p5 p6
        | rewrite p2; wc_close_5 s1 p1 p3 p4 p5 p6
        | rewrite p3; wc_close_5 s1 p1 p2 p4 p5 p6
        | rewrite p4; wc_close_5 s1 p1 p2 p3 p5 p6
        | rewrite p5; wc_close_5 s1 p1 p2 p3 p4 p6
        | rewrite p6; wc_close_5 s1 p1 p2 p3 p4 p5
        | unfold s1; first [ assumption | rewrite p1; wc_close_5 s1 p2 p3 p4 p5 p6 | rewrite p2; wc_close_5 s1 p1 p3 p4 p5 p6 | rewrite p3; wc_close_5 s1 p1 p2 p4 p5 p6 | rewrite p4; wc_close_5 s1 p1 p2 p3 p5 p6 | rewrite p5; wc_close_5 s1 p1 p2 p3 p4 p6 | rewrite p6; wc_close_5 s1 p1 p2 p3 p4 p5 ] ].

(* Overloaded notations: [wc_close s1 p1 … pN] for N = 0..6 facts.
   Drive it with [all:] (see the focus-semantics note above). *)
Tactic Notation "wc_close" ident(s1) := wc_close_0 s1.
Tactic Notation "wc_close" ident(s1) constr(p1) := wc_close_1 s1 p1.
Tactic Notation "wc_close" ident(s1) constr(p1) constr(p2) := wc_close_2 s1 p1 p2.
Tactic Notation "wc_close" ident(s1) constr(p1) constr(p2) constr(p3) := wc_close_3 s1 p1 p2 p3.
Tactic Notation "wc_close" ident(s1) constr(p1) constr(p2) constr(p3) constr(p4) := wc_close_4 s1 p1 p2 p3 p4.
Tactic Notation "wc_close" ident(s1) constr(p1) constr(p2) constr(p3) constr(p4) constr(p5) := wc_close_5 s1 p1 p2 p3 p4 p5.
Tactic Notation "wc_close" ident(s1) constr(p1) constr(p2) constr(p3) constr(p4) constr(p5) constr(p6) := wc_close_6 s1 p1 p2 p3 p4 p5 p6.
Ltac wc_close_7 s1 p1 p2 p3 p4 p5 p6 p7 :=
  first [ assumption
        | rewrite p1; wc_close_6 s1 p2 p3 p4 p5 p6 p7
        | rewrite p2; wc_close_6 s1 p1 p3 p4 p5 p6 p7
        | rewrite p3; wc_close_6 s1 p1 p2 p4 p5 p6 p7
        | rewrite p4; wc_close_6 s1 p1 p2 p3 p5 p6 p7
        | rewrite p5; wc_close_6 s1 p1 p2 p3 p4 p6 p7
        | rewrite p6; wc_close_6 s1 p1 p2 p3 p4 p5 p7
        | rewrite p7; wc_close_6 s1 p1 p2 p3 p4 p5 p6
        | unfold s1; first [ assumption | rewrite p1; wc_close_6 s1 p2 p3 p4 p5 p6 p7 | rewrite p2; wc_close_6 s1 p1 p3 p4 p5 p6 p7 | rewrite p3; wc_close_6 s1 p1 p2 p4 p5 p6 p7 | rewrite p4; wc_close_6 s1 p1 p2 p3 p5 p6 p7 | rewrite p5; wc_close_6 s1 p1 p2 p3 p4 p6 p7 | rewrite p6; wc_close_6 s1 p1 p2 p3 p4 p5 p7 | rewrite p7; wc_close_6 s1 p1 p2 p3 p4 p5 p6 ] ].
Tactic Notation "wc_close" ident(s1) constr(p1) constr(p2) constr(p3) constr(p4) constr(p5) constr(p6) constr(p7) := wc_close_7 s1 p1 p2 p3 p4 p5 p6 p7.

(* ------------------------------------------------------------------ *)
(* wc_reestablish s1 Hctl WC [WC2] : BEGIN the re-establishment of    *)
(* [WC s1] (the [well_configured] predicate), unfolding [WC] (and an  *)
(* optional second predicate [WC2], for a local alias of the          *)
(* predicate), specializing to the next phase via [Hctl] (the          *)
(* [cu_ctl s1 = <next phase>] fact), simplifying, and splitting the    *)
(* conjunction into its conjunct goals. It leaves the conjuncts OPEN;  *)
(* the caller closes them with [all: wc_close s1 pres] (see the        *)
(* focus-semantics note above).                                        *)
(*                                                                    *)
(* The predicate is a [constr] argument, not a hard-coded name: this   *)
(* module imports only Stdlib + [LamaGraph.Arch.Util], so it cannot    *)
(* name [Inf.Core.well_configured] (the [Inf] parameter differs per    *)
(* functor). Callers pass e.g. [Inf.Core.well_configured]; a caller    *)
(* whose goal is stated through a local alias (as in                  *)
(* [MakeComputeUnit], where [well_configured] aliases                *)
(* [Inf.Core.well_configured]) passes both, alias first.               *)
(* ------------------------------------------------------------------ *)
Ltac wc_reestablish_rest s1 Hctl :=
  first [ rewrite Hctl | unfold s1; rewrite Hctl ];
  simpl;
  repeat split.
Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) constr(WC) :=
  unfold WC; wc_reestablish_rest s1 Hctl.
Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) constr(WC1) constr(WC2) :=
  unfold WC1, WC2; wc_reestablish_rest s1 Hctl.

(* ------------------------------------------------------------------ *)
(* peel_last H : peel the right-nested conjunctions of H down to     *)
(* its last component, keeping H bound to that component. The        *)
(* [match] only fires on a hypothesis whose type is syntactically   *)
(* a conjunction, so peeling stops at an opaque head constant       *)
(* (e.g. [parts_reachable] after a phase-specialized               *)
(* [well_configured]); [repeat destruct H as [_ H]] would unfold   *)
(* that head and peel one level too far.                            *)
(* ------------------------------------------------------------------ *)
Ltac peel_last H := repeat match goal with
  | H : _ /\ _ |- _ => destruct H as [_ H] end.

(* peel_N H H' : peel exactly N layers (conjunctions or [exists]
   binders) off H, binding the remaining tail to H'. The first
   N-1 steps rebind H; the last binds H', so H' may be H (peel in
   place) or a fresh name for the tail (e.g. [Hcons] to
   [Hforall]). Fixed depth: it fails if H is neither a conjunction
   nor an [exists] at any of the N steps, unlike [peel_last],
   which peels down to an opaque head. The family is explicit and
   unrolled, following the [wc_close_N] precedent: a single
   parameterized [do n] is rejected (constr-to-integer coercion),
   and a recursive [match n] fails ([Not an inductive definition]).
   Each step ([peel_step]) branches on [type of H] -- [match goal
   with] would match any hypothesis, not the argument -- destructs
   an [exists] with [?], keeping the witness under a generated
   name -- the tail may still mention it (e.g. [rep_inv_phase]'s
   phase witnesses), so [_] would fail to clear it -- and a
   conjunction with [_], clearing the head so no generated name
   can collide with a later [intro].
   [peel_pair H H1 H2] is the finisher for a two-component tail
   (e.g. [Hwr Hrd]) left by a [peel_N] chain. *)
Ltac peel_step H H' :=
  match type of H with
  | exists _, _ => destruct H as [? H']
  | _ /\ _ => destruct H as [_ H']
  end.
Ltac peel_1 H H' := peel_step H H'.
Ltac peel_2 H H' := peel_step H H; peel_step H H'.
Ltac peel_3 H H' := peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_4 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_5 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_6 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_7 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_8 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_9 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_10 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_11 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_12 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_13 H H' := peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H; peel_step H H'.
Ltac peel_pair H H1 H2 := destruct H as [H1 H2].

(* [conj_assume]: split a conjunction goal completely and close every
   conjunct by [assumption]. For goals whose conjuncts are all already
   in context; a sequential [split] ladder whose intermediate goals
   need work of their own is not this tactic. *)
Ltac conj_assume := repeat split; assumption.

(* NOTE: the self-tests live in [TacticsSelfTest.v] (a separate module).
   A [Tactic Notation] whose body invokes an [ltac2:(…)] quotation is not
   usable from the *same* file in which it is defined (a parser-registration
   quirk), but is fully available to modules that [Require Import] this one —
   which is exactly how the hot modules consume these tactics. *)

(* ------------------------------------------------------------------ *)
(* cu_step_eval / cu_step_carry / hrel_carry : the [cu_step] evaluation *)
(* and projection-carry bookkeeping for the compute-unit step lemmas   *)
(* ([Core] / [InfraBridge]). The constants ([step], [Ctrl.cu_step],    *)
(* [Ctrl.cu_ctl], [Ctrl.cu_drive], [Ctrl.cu_proto]) are only in scope  *)
(* at the call sites, so they are passed as [constr] arguments and     *)
(* the phase / done hypotheses are bound through [match goal with]     *)
(* patterns — bare names do not elaborate inside an [Ltac] definition. *)
(* [cu_step_eval stp mid cs ctl drive] unfolds [stp] (then, if needed, *)
(* the intermediate [mid] — [Core.step] in [InfraBridge], [stp] itself *)
(* in [Core], where the second unfold is a caught no-op), then [cs]. *)
(* ------------------------------------------------------------------ *)
Ltac cu_step_eval stp mid cs ctl drive :=
  intro Hph;
  try (intro Hdone);
  unfold stp;
  try (unfold mid);
  unfold cs;
  cbv zeta;
  match goal with | H : ctl (drive ?st) = ?ph |- _ => rewrite H end;
  try (match goal with | H : ?d (drive ?st) = true |- _ => rewrite H end);
  cbn; reflexivity.

(* [cu_step_eval_intros stp mid cs ctl drive]: the no-intro form of
   [cu_step_eval] for sites where the phase / done hypotheses are
   already introduced. It unfolds the step chain and [cbv zeta]s,
   then rewrites any already-present driven-phase / done fact (both
   rewrites are [try]ed: the phase fact may be stated on [st] rather
   than [drive st], in which case the caller rewrites it after
   converting with [cu_drive_ctl]). It stops before [cbn; reflexivity]
   so the caller keeps its phase-specific finish. *)
Ltac cu_step_eval_intros stp mid cs ctl drive :=
  unfold stp;
  try (unfold mid);
  try (unfold cs);
  cbv zeta;
  try (match goal with | H : ctl (drive ?st) = ?ph |- _ => rewrite H end);
  try (match goal with | H : ?d (drive ?st) = true |- _ => rewrite H end).

Ltac cu_step_carry stp cs ctl drive :=
  try intro Hdone;
  match goal with
  | |- ?proj (stp ?st) = ?proj (drive ?st) =>
      unfold stp; unfold cs; cbv zeta;
      destruct (ctl (drive st)) eqn:Hph;
      try (match goal with
           | Hdone : ?d (drive ?st') = false |- _ =>
               destruct (d (drive st')) eqn:Hd; try discriminate Hdone
           end);
      repeat (match goal with | |- context [if ?c then _ else _] => destruct c end);
      simpl; reflexivity
  | _ => fail 1 "cu_step_carry: goal is not a projection-carry equality"
  end.

Ltac hrel_carry ctl proto drive :=
  match goal with
  | |- ?proj (drive ?st) = _ =>
      destruct (ctl st) eqn:Hph;
      destruct (proto st) eqn:Hpr;
      simpl; unfold drive;
      match goal with
      | Hph : _ = _, Hpr : _ = _ |- _ =>
          rewrite Hph, Hpr; simpl; repeat (rewrite let_pair_eq); simpl; reflexivity
      | _ => fail 1 "hrel_carry: phase/protocol hypotheses not found"
      end
  | _ => fail 1 "hrel_carry: goal is not a cu_drive projection equality"
  end.

(* [hrel_carry_stay]: the pair-form analogue of [hrel_carry], for the
   [hrel_load_prepare] / [hrel_proc_apply] laws. The goal there is a
   pair of projections of [drive st] (not a single projection), and it
   is only valid under a phase-stay hypothesis, so the phase is not
   destructed: the stay hypothesis (already introduced, in the
   [ctl st = phase] form left by [set ... in *]) is matched, rewritten
   into the goal, and only [proto st] is destructed. As with
   [hrel_carry], the hypotheses are bound through [match goal with]
   patterns — bare names do not elaborate inside an [Ltac] definition. *)
Ltac hrel_carry_stay ctl proto drive :=
  match goal with
  | Hph : ctl ?st = ?ph |- _ =>
      rewrite Hph;
      destruct (proto st) eqn:Hpr;
      match goal with | Hph : _, Hpr : _ |- _ =>
        simpl; unfold drive; rewrite Hph, Hpr; simpl;
        repeat (rewrite let_pair_eq); simpl; reflexivity end
  end.

(* [stay_drive_ctl drive] / [stay_step_false eval]: the two fully
   mechanical discharges of a [Util.stay_scheme] instance. The goal in
   each case is the [Hdrive_ctl] / [Hstep_false] assert; only the
   [cu_drive] constant (resp. the per-phase [step_*_eval] lemma) varies
   between instances, so it is passed as a [constr] argument. The
   [let_pair_eq] sweep is a no-op on the [PLNone] instances (no
   [let]-pair in the driven state), so one body serves all instances. *)
Ltac stay_drive_ctl drive :=
  intros st q' Hc Hp;
  unfold drive; rewrite Hc, Hp; cbn;
  repeat (rewrite let_pair_eq); cbn; reflexivity.

Ltac stay_step_false eval :=
  intros st Hph Hd;
  rewrite (eval st Hph); rewrite Hd; cbn; reflexivity.

(* [unlet] / [unlet_in]: expand [let]-bound pairs in the goal (resp. in
   hypothesis [H]) by repeatedly rewriting with [let_pair_eq] ([Basics]).
   [cbn_unlet_cbn] / [cbn_unlet_in] wrap those sweeps in [cbn] before and
   after, for the common [cbn; repeat (rewrite let_pair_eq); cbn] shape. *)
Ltac unlet := repeat (rewrite let_pair_eq).
Ltac unlet_in H := repeat (rewrite let_pair_eq in H).
Ltac cbn_unlet_cbn := cbn; unlet; cbn.
Ltac cbn_unlet_in H := cbn in H; unlet_in H; cbn in H.

(* [stay_drive_proto drive traj traj_S]: the [Hdrive_proto] discharge of a
   [Util.stay_scheme] trajectory instance. [traj] is the trajectory
   constant ([get_traj] / [free_traj] / [alloc_traj]) and [traj_S] its
   one-step expansion law; both are [constr] arguments, so the
   [match goal] patterns bind the trajectory's entry state / live
   component / index from [Hp] instead of hard-coding a trajectory.
   The [eqn:] name from the [destruct] is re-bound by a second
   [match goal] before rewriting with it (a bare [rewrite HEq] does
   not elaborate inside an [Ltac] definition). Two drive shapes:
   (1) an abstract [Hdrive_free]-style hypothesis giving the driven
   protocol directly (the [free_stay_generic] instance), and
   (2) a concrete [drive] unfolded with [Hc]/[Hp]/[Hl]. The [Hp]
   match and [destruct] come first: matching the abstract-drive
   hypothesis first makes the nested pattern variables unusable in
   the [destruct]. *)
Ltac stay_drive_proto drive traj traj_S :=
  intros st n Hc Hp Hl;
  match goal with
  | Hp : ?proto ?st = ?pl (fst (?traj0 ?a ?b ?n0)) |- _ =>
      destruct (traj a b n0) as [q live] eqn:HEq;
      cbn in Hp, Hl;
      first
        [ match goal with
          | Hdf : forall x q0, ?ctl x = ?ph ->
                ?proto x = ?pl q0 ->
                ?ctl (?drv x) = ?ph /\
                ?proto (?drv x) = ?pl (fst (?pstep q0 (?live x))) |- _ =>
              assert (Hpr := proj2 (Hdf st q Hc Hp));
              rewrite Hl in Hpr;
              rewrite (traj_S a b n0);
              match goal with | HEq2 : traj a b n0 = (_, _) |- _ => rewrite HEq2 end;
              cbn [fst]; unlet; exact Hpr
          end
        | rewrite (traj_S a b n0);
          match goal with | HEq2 : traj a b n0 = (_, _) |- _ => rewrite HEq2 end;
          unlet;
          unfold drive; rewrite Hc, Hp, Hl; cbn;
          unlet; reflexivity ]
  end.

(* [stay_wire joint s0 entry]: the [Hwire] discharge of a
   [Util.stay_scheme] trajectory instance. [joint] is the phase's
   joint wiring law ([Core.joint_wiring_get] / [Core.joint_wiring_alloc]
   / the [Hjoint] hypothesis of [free_stay_generic]), partially
   applied only in the sense that [s0], [entry], [n], [Hctl] and
   [Hproto] are supplied by the tactic after [intros] (the call-site
   [n] is not in scope when the Ltac argument is elaborated, and
   [Hctl]/[Hproto] are re-bound by [match goal], as bare names do
   not elaborate inside an [Ltac] definition). The tactic supplies
   the stay-ctl premise from [Hstay]. The wiring law concludes
   protocol-then-live, while [Hwire] concludes live-then-protocol,
   so the two components are split in the opposite order. The
   [cu_sig] spelling of the wiring laws is definitionally the
   [iter step] spelling of [Hwire], so [exact] closes both parts. *)
Ltac stay_wire joint s0 entry :=
  intros n Hstay;
  match goal with
  | Hctl0 : ?ctl s0 = ?ph, Hproto0 : ?proto s0 = ?pl entry |- _ =>
      pose proof (joint s0 entry n Hctl0 Hproto0
        (fun kk Hkk => proj1 (Hstay kk Hkk))) as Hbridge;
      unlet_in Hbridge; cbn in Hbridge;
      destruct Hbridge as [Hproto' Hlive'];
      split; [exact Hlive' | exact Hproto']
  end.
